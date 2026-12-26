use super::Frame;
use crate::{Term, Ty};
use std::{fmt, ops::Deref, panic::Location};

/// Diagnostics are local to the proof author. The independent checker also
/// reports the certificate node and scope for malformed wire data.
#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub location: &'static Location<'static>,
    pub reason: String,
    pub context: Vec<String>,
    pub goal: String,
    pub branches: Vec<String>,
    pub notes: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ProofError(pub(super) Box<Diagnostic>);
pub type ProofResult<T> = std::result::Result<T, ProofError>;

impl Deref for ProofError {
    type Target = Diagnostic;
    fn deref(&self) -> &Diagnostic {
        &self.0
    }
}

impl fmt::Display for ProofError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "{}  {}", self.location, self.reason)?;
        if !self.branches.is_empty() {
            writeln!(f, "In {}", self.branches.join(" / "))?;
        }
        if !self.context.is_empty() {
            writeln!(f, "Context\n  {}", self.context.join("\n  "))?;
        }
        writeln!(f, "Goal\n  {}", self.goal)?;
        for note in &self.notes {
            writeln!(f, "{note}")?;
        }
        Ok(())
    }
}
impl std::error::Error for ProofError {}
impl From<ProofError> for String {
    fn from(e: ProofError) -> String {
        e.to_string()
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Prop => f.write_str("Prop"),
            Ty::Param(i) if *i < 26 => write!(f, "{}", (b'A' + *i as u8) as char),
            Ty::Param(i) => write!(f, "T{i}"),
            Ty::Con(id, ts) if ts.is_empty() => f.write_str(id),
            Ty::Con(id, ts) => write!(
                f,
                "{id}<{}>",
                ts.iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Ty::Arrow(a, b) if matches!(**a, Ty::Arrow(..)) => write!(f, "({a}) → {b}"),
            Ty::Arrow(a, b) => write!(f, "{a} → {b}"),
        }
    }
}

fn pretty(t: &Term, names: &[String], min: u8) -> String {
    let nest = |p, s: String| if p < min { format!("({s})") } else { s };
    let sub = |x, p| pretty(x, names, p);
    for (symbol, op, p) in [
        ("Imp", "→", 1),
        ("And", "∧", 2),
        ("Eq", "=", 3),
        ("Nat.le", "≤", 3),
        ("List.cons", "::", 4),
        ("List.append", "++", 5),
        ("Nat.add", "+", 6),
        ("Int.add", "+", 6),
        ("Nat.mul", "*", 7),
        ("Int.mul", "*", 7),
    ] {
        if let Ok((_, l, r)) = t.binary_args(symbol) {
            return nest(p, format!("{} {op} {}", sub(l, p + 1), sub(r, p + 1)));
        }
    }
    let binder = |symbol: &str, a: &Ty, b: &Term| {
        let x = super::unique_name("x", names.iter().map(String::as_str));
        let mut extended = vec![x.clone()];
        extended.extend_from_slice(names);
        nest(
            0,
            format!("{symbol} {x} : {a}, {}", pretty(b, &extended, 0)),
        )
    };
    if let Ok((a, b)) = t.bind("Forall") {
        return binder("∀", a, b);
    }
    if let Ok((a, b)) = t.bind("Exists") {
        return binder("∃", a, b);
    }
    match t {
        Term::Var(i) => names.get(*i).cloned().unwrap_or_else(|| "<unbound>".into()),
        Term::Const(id, _) => match id.as_str() {
            "Nat.zero" => "0".into(),
            "List.nil" => "[]".into(),
            _ => id.clone(),
        },
        Term::Lam(a, b) => binder("λ", a, b),
        Term::App(f, x) if **f == Term::symbol("Int.ofNat") => sub(x, min),
        Term::App(f, x) if **f == Term::symbol("Nat.succ") => {
            if let Ok(n) = sub(x, 0).parse::<u64>()
                && let Some(k) = n.checked_add(1)
            {
                return k.to_string();
            }
            format!("succ({})", sub(x, 0))
        }
        Term::App(..) => {
            let mut args = vec![];
            let mut head = t;
            while let Term::App(f, x) = head {
                args.push(sub(x, 0));
                head = f;
            }
            args.reverse();
            format!("{}({})", sub(head, 8), args.join(", "))
        }
    }
}

impl Frame {
    pub(super) fn display(&self, t: &Term) -> String {
        pretty(
            t,
            &self.vars.iter().map(|v| v.name.clone()).collect::<Vec<_>>(),
            0,
        )
    }
    #[track_caller]
    pub(super) fn error(&self, reason: impl Into<String>) -> ProofError {
        let mut context: Vec<String> = self
            .vars
            .iter()
            .rev()
            .map(|v| format!("{} : {}", v.name, v.ty))
            .collect();
        context.extend(
            self.facts
                .iter()
                .map(|h| format!("{} : {}", h.name, self.display(&h.statement))),
        );
        ProofError(Box::new(Diagnostic {
            location: Location::caller(),
            reason: reason.into(),
            context,
            goal: self.display(&self.goal),
            branches: self.branches.clone(),
            notes: self.notes.clone(),
        }))
    }
}
