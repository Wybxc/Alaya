//! Proof-producing context operations. A transformation from P to Q always
//! carries evidence for that entailment. The tree only guides rule selection.
use super::{Frame, Head, Parser, Result, Term, Ty};

#[derive(Clone)]
pub(super) struct Logic {
    pub carrier: Ty,
    pub model: Term,
}

impl Logic {
    pub fn goal(t: &Term) -> Option<(Self, &Term, &Term)> {
        let Term::App(f, q) = t else { return None };
        let ([ty], b, p) = f.binary_args("BI.entails").ok()? else {
            return None;
        };
        Some((
            Self {
                carrier: ty.clone(),
                model: b.clone(),
            },
            p,
            q,
        ))
    }
    pub fn op<'a>(&self, id: &str, t: &'a Term) -> Option<(&'a Term, &'a Term)> {
        let Term::App(f, q) = t else { return None };
        let ([ty], b, p) = f.binary_args(id).ok()? else {
            return None;
        };
        (ty == &self.carrier && b == &self.model).then_some((p, q))
    }
    pub fn term(&self, id: &str, xs: &[&Term]) -> Term {
        Term::poly(id, [self.carrier.clone()])
            .app(self.model.clone())
            .apps(xs.iter().map(|x| (*x).clone()))
    }
    pub fn sep(&self, p: &Term, q: &Term) -> Term {
        self.term("BI.sep", &[p, q])
    }
}

/// Leaves are occurrences, including when different leaves have equal assertions.
#[derive(Clone)]
pub(super) enum Tree {
    Leaf(String, Term),
    Pair(Box<Tree>, Box<Tree>),
}

impl Tree {
    pub fn pair(l: Self, r: Self) -> Self {
        Self::Pair(Box::new(l), Box::new(r))
    }
    pub fn term(&self, logic: &Logic) -> Term {
        match self {
            Self::Leaf(_, p) => p.clone(),
            Self::Pair(x, y) => logic.sep(&x.term(logic), &y.term(logic)),
        }
    }
    pub fn find(&self, name: &str) -> Option<&Term> {
        match self {
            Self::Leaf(n, p) => (name == n).then_some(p),
            Self::Pair(l, r) => l.find(name).or_else(|| r.find(name)),
        }
    }
    pub fn leaves<'a>(&'a self, out: &mut Vec<(&'a str, &'a Term)>) {
        match self {
            Self::Leaf(n, p) => out.push((n, p)),
            Self::Pair(l, r) => {
                l.leaves(out);
                r.leaves(out);
            }
        }
    }
}

pub(super) struct Proof {
    pub from: Term,
    pub to: Term,
    // Reflexivity can be omitted when composing. It is emitted if the proof
    // becomes the result or an explicit premise of another rule.
    node: Option<String>,
}

impl Proof {
    pub fn identity(p: &Term) -> Self {
        Self {
            from: p.clone(),
            to: p.clone(),
            node: None,
        }
    }
    pub fn checked(from: Term, to: Term, node: String) -> Self {
        Self {
            from,
            to,
            node: Some(node),
        }
    }
}

pub(super) struct Builder<'p, 'a> {
    pub logic: Logic,
    pub parser: Parser<'p, 'a>,
    pub frame: Frame<'a>,
}

impl Builder<'_, '_> {
    pub fn rule(&mut self, name: &str, args: &[&Term], inputs: Vec<String>) -> String {
        let head = Head::Rule(format!("BI.{name}"), vec![self.logic.carrier.clone()]);
        let base = self.parser.emit(&self.frame, None, head, vec![]);
        let values = std::iter::once(self.logic.model.clone())
            .chain(args.iter().map(|t| (*t).clone()))
            .collect();
        let mut result = self
            .parser
            .emit(&self.frame, None, Head::Specialize(values), vec![base]);
        for input in inputs {
            result = self
                .parser
                .emit(&self.frame, None, Head::ModusPonens, vec![result, input]);
        }
        result
    }

    pub fn finish(&mut self, proof: Proof) -> String {
        proof
            .node
            .unwrap_or_else(|| self.rule("refl", &[&proof.from], vec![]))
    }

    pub fn then(&mut self, a: Proof, b: Proof) -> Proof {
        debug_assert_eq!(a.to, b.from);
        let (Some(x), Some(y)) = (&a.node, &b.node) else {
            return if a.node.is_none() { b } else { a };
        };
        let n = self.rule(
            "trans",
            &[&a.from, &a.to, &b.to],
            vec![x.clone(), y.clone()],
        );
        Proof::checked(a.from, b.to, n)
    }

    pub fn mono(&mut self, a: Proof, b: Proof) -> Proof {
        let start = self.logic.sep(&a.from, &b.from);
        if a.node.is_none() && b.node.is_none() {
            return Proof::identity(&start);
        }
        let end = self.logic.sep(&a.to, &b.to);
        let args = [a.from.clone(), a.to.clone(), b.from.clone(), b.to.clone()];
        let premises = vec![self.finish(a), self.finish(b)];
        let n = self.rule("mono", &args.each_ref(), premises);
        Proof::checked(start, end, n)
    }

    // Extract a specified product, leaving all other occurrences with their
    // original relative order. A missing remainder is different from `emp`.
    pub fn take(&mut self, available: Tree, wanted: &Tree) -> Result<(Proof, Option<Tree>)> {
        match wanted {
            Tree::Leaf(n, p) => self.leaf(available, n, p),
            Tree::Pair(x, y) => {
                let (left, rest) = self.take(available, x)?;
                let (right, rest) = self.take(rest.ok_or("not enough spatial hypotheses")?, y)?;
                let p = x.term(&self.logic);
                let step = self.mono(Proof::identity(&p), right);
                let mut out = self.then(left, step);
                if let Some(r) = &rest {
                    let (q, t) = (y.term(&self.logic), r.term(&self.logic));
                    let n = self.rule("unassoc", &[&p, &q, &t], vec![]);
                    let to = self.logic.sep(&self.logic.sep(&p, &q), &t);
                    let end = Proof::checked(out.to.clone(), to, n);
                    out = self.then(out, end);
                }
                Ok((out, rest))
            }
        }
    }

    fn leaf(&mut self, tree: Tree, name: &str, h: &Term) -> Result<(Proof, Option<Tree>)> {
        let (l, r) = match tree {
            Tree::Leaf(n, p) if n == name => return Ok((Proof::identity(&p), None)),
            Tree::Leaf(..) => return Err(format!("missing spatial hypothesis `{name}`")),
            Tree::Pair(l, r) => (*l, *r),
        };
        if l.find(name).is_some() {
            let (left, rest) = self.leaf(l, name, h)?;
            let t = r.term(&self.logic);
            let out = self.mono(left, Proof::identity(&t));
            let Some(q) = rest else {
                return Ok((out, Some(r)));
            };
            let u = q.term(&self.logic);
            let n = self.rule("assoc", &[h, &u, &t], vec![]);
            let end = Proof::checked(
                out.to.clone(),
                self.logic.sep(h, &self.logic.sep(&u, &t)),
                n,
            );
            Ok((self.then(out, end), Some(Tree::pair(q, r))))
        } else {
            let (right, rest) = self.leaf(r, name, h)?;
            let t = l.term(&self.logic);
            let out = self.mono(Proof::identity(&t), right);
            let p = h;
            let (node, to, rest) = if let Some(q) = rest {
                let u = q.term(&self.logic);
                let n = self.rule("exchange", &[&t, p, &u], vec![]);
                (
                    n,
                    self.logic.sep(p, &self.logic.sep(&t, &u)),
                    Tree::pair(l, q),
                )
            } else {
                let n = self.rule("swap", &[&t, p], vec![]);
                (n, self.logic.sep(p, &t), l)
            };
            let end = Proof::checked(out.to.clone(), to, node);
            Ok((self.then(out, end), Some(rest)))
        }
    }
}
