//! Parse the ownership part of one call proof. The compiler resolves the
//! callee and places. No source name can grant a field or select an edge.
use crate::logic::{evidence_attributes, plain, unannotated_pat};
use std::collections::BTreeMap;
use syn::{Error, Expr, ExprCall, Pat, Result, Stmt};

#[derive(Debug)]
pub struct Call {
    pub places: Vec<Expr>,
    pub inputs: Vec<usize>,
    pub returned: Vec<usize>,
}

fn call<'a>(e: &'a Expr, op: &str) -> Option<&'a ExprCall> {
    if let Expr::Call(c) = e
        && let Expr::Path(p) = c.func.as_ref()
        && p.qself.is_none()
        && p.path.is_ident(op)
    {
        Some(c)
    } else {
        None
    }
}

pub(super) fn starts(s: &Stmt) -> bool {
    matches!(s, Stmt::Local(l) if l.init.as_ref().is_some_and(|i| call(&i.expr,"resources").is_some()))
}

fn binding<'a>(stmt: &'a Stmt, op: &str) -> Result<(Vec<&'a Pat>, &'a ExprCall)> {
    if let Stmt::Local(l) = stmt
        && l.attrs.is_empty()
        && let Some(init) = &l.init
        && init.diverge.is_none()
        && let Some(c) = call(&init.expr, op)
    {
        evidence_attributes(&init.expr).map_err(|e| Error::new_spanned(c, e))?;
        unannotated_pat(&l.pat).map_err(|e| Error::new_spanned(l, e))?;
        let pats = if let Pat::Tuple(t) = &l.pat {
            t.elems.iter().collect()
        } else {
            vec![&l.pat]
        };
        return Ok((pats, c));
    }
    Err(Error::new_spanned(
        stmt,
        format!("expected a spatial binding with {op}"),
    ))
}

struct Handles<'a> {
    names: BTreeMap<String, usize>,
    prior: &'a BTreeMap<String, usize>,
    used: Vec<bool>,
}

impl Handles<'_> {
    fn bind(&mut self, pat: &Pat) -> Result<()> {
        let name = plain(pat).map_err(|e| Error::new_spanned(pat, e))?;
        if self.prior.contains_key(&name)
            || self.names.insert(name.clone(), self.used.len()).is_some()
        {
            return Err(Error::new_spanned(
                pat,
                format!("duplicate spatial binding `{name}`"),
            ));
        }
        self.used.push(false);
        Ok(())
    }

    fn consume(&mut self, e: &Expr) -> Result<usize> {
        let Expr::Path(p) = e else {
            return Err(Error::new_spanned(e, "expected a spatial name"));
        };
        let id = p
            .path
            .get_ident()
            .filter(|_| p.qself.is_none() && p.attrs.is_empty())
            .ok_or_else(|| Error::new_spanned(e, "expected a spatial name"))?;
        let &index = self
            .names
            .get(&id.to_string())
            .ok_or_else(|| Error::new_spanned(id, format!("unknown spatial hypothesis `{id}`")))?;
        if std::mem::replace(&mut self.used[index], true) {
            return Err(Error::new_spanned(
                id,
                format!("spatial hypothesis `{id}` already consumed"),
            ));
        }
        Ok(index)
    }

    fn available(&self) -> String {
        self.names
            .iter()
            .filter_map(|(name, &i)| (!self.used[i]).then_some(name.as_str()))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

pub(super) fn parse(ss: &[Stmt], prior: &BTreeMap<String, usize>) -> Result<Call> {
    let (original, resources) = binding(&ss[0], "resources")?;
    if original.is_empty() || resources.args.len() != original.len() {
        return Err(Error::new_spanned(
            resources,
            "bind one spatial hypothesis per field",
        ));
    }
    let mut handles = Handles {
        names: BTreeMap::new(),
        prior,
        used: vec![],
    };
    for pat in original {
        handles.bind(pat)?;
    }
    let [_, invoke, finish] = ss else {
        return Err(Error::new_spanned(
            resources,
            format!("spatial [{}] ⊢ apply_spec then frame", handles.available()),
        ));
    };
    let (fresh, spec) = binding(invoke, "apply_spec")?;
    let mut args = spec.args.iter();
    if !matches!(args.next(),Some(Expr::Path(p)) if p.attrs.is_empty() && p.qself.is_none()
        && p.path.segments.iter().all(|s|s.arguments.is_empty()))
    {
        return Err(Error::new_spanned(
            spec,
            "apply_spec expects a Rust function path",
        ));
    }
    let mut inputs = vec![];
    for arg in args {
        inputs.push(handles.consume(arg)?);
    }
    if inputs.is_empty() || inputs.len() != fresh.len() {
        return Err(Error::new_spanned(
            spec,
            "bind one fresh hypothesis per lent field",
        ));
    }
    for pat in fresh {
        handles.bind(pat)?;
    }
    let Stmt::Expr(e, _) = finish else {
        return Err(Error::new_spanned(finish, "expected frame"));
    };
    let frame = call(e, "frame").ok_or_else(|| {
        Error::new_spanned(
            e,
            format!(
                "spatial [{}] ⊢ frame all returned and retained fields",
                handles.available()
            ),
        )
    })?;
    evidence_attributes(e).map_err(|e| Error::new_spanned(frame, e))?;
    let returned = if frame.args.is_empty() {
        handles
            .used
            .iter()
            .enumerate()
            .filter_map(|(i, &used)| (!used).then_some(i))
            .collect()
    } else {
        let ids = frame
            .args
            .iter()
            .map(|e| handles.consume(e))
            .collect::<Result<_>>()?;
        if handles.used.contains(&false) {
            return Err(Error::new_spanned(
                frame,
                format!("unrestored spatial hypotheses [{}]", handles.available()),
            ));
        }
        ids
    };
    Ok(Call {
        places: resources.args.iter().cloned().collect(),
        inputs,
        returned,
    })
}
