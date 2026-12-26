use crate::{
    Invocation, Law,
    logic::{Scope, error, path, unique},
};
use alaya::{Result, Ty};
use syn::{Expr, ExprCall, Path};

#[derive(Clone)]
pub(crate) struct Context<'a> {
    pub scope: Scope<'a>,
    pub laws: Vec<Law>,
    pub facts: Vec<String>,
    pub result: Option<Ty>,
    pub current: String,
}

fn bind_types(pattern: &Ty, ty: &Ty, values: &mut [Option<Ty>]) -> Result<()> {
    match (pattern, ty) {
        (Ty::Param(i), _) => {
            let entry = values.get_mut(*i).ok_or("invalid polymorphic argument")?;
            if entry.is_none() {
                *entry = Some(ty.clone())
            }
            if entry.as_ref() == Some(ty) {
                return Ok(());
            }
        }
        (Ty::Prop, Ty::Prop) => return Ok(()),
        (Ty::Con(f, xs), Ty::Con(g, ys)) if f == g && xs.len() == ys.len() => {
            return xs
                .iter()
                .zip(ys)
                .try_for_each(|(x, y)| bind_types(x, y, values));
        }
        (Ty::Arrow(a, b), Ty::Arrow(x, y)) => {
            bind_types(a, x, values)?;
            return bind_types(b, y, values);
        }
        _ => {}
    }
    Err(format!("incompatible argument {ty:?} for {pattern:?}"))
}

impl Context<'_> {
    pub fn rule_id(&self, p: &Path) -> Result<Option<String>> {
        let id = path(p)?;
        let namespaced = id.replace('.', "::");
        if let Some(law) = self
            .laws
            .iter()
            .rev()
            .find(|law| law.id == namespaced || law.id.rsplit("::").next() == Some(&id))
        {
            return Ok(Some(law.id.clone()));
        }
        unique(
            &id,
            self.scope
                .profile
                .catalog
                .rules
                .iter()
                .map(|r| r.id.as_str()),
        )
    }

    pub fn permission(&self, p: &Path) -> Result<String> {
        let id = path(p)?;
        if self.facts.contains(&id) {
            return Ok(id);
        }
        self.rule_id(p)?
            .ok_or_else(|| error(p, format!("using: unknown fact or theorem {id}")))
    }

    pub fn invoke(&self, c: &ExprCall) -> Result<Option<(Invocation, Option<Ty>)>> {
        crate::logic::unannotated(&c.func)?;
        let Expr::Path(f) = c.func.as_ref() else {
            return Ok(None);
        };
        if f.qself.is_some() {
            return Err(error(f, "qualified self is unsupported in proof calls"));
        }
        let Some(id) = self.rule_id(&f.path)? else {
            return Ok(None);
        };
        let (params, inputs, result) = if let Some(law) = self.laws.iter().find(|l| l.id == id) {
            (
                law.params,
                law.args.iter().map(|(_, t)| t.clone()).collect::<Vec<_>>(),
                law.result.clone(),
            )
        } else {
            let r = self.scope.profile.catalog.theorem(&id)?;
            let mut p = &r.statement;
            let mut args = vec![];
            while let Ok((t, body)) = p.bind("Forall") {
                args.push(t.clone());
                p = body;
            }
            while let Ok((_, _, rest)) = p.binary_args("Imp") {
                p = rest;
            }
            let witness = p.bind("Exists").ok().map(|(t, _)| t.clone());
            (r.params, args, witness)
        };
        if inputs.len() != c.args.len() {
            return Err(error(
                c,
                format!("arity: {id} expects {} arguments", inputs.len()),
            ));
        }
        let explicit = self.scope.type_args(&f.path)?;
        let mut subst: Vec<_> = if explicit.is_empty() {
            vec![None; params]
        } else if explicit.len() == params {
            explicit.into_iter().map(Some).collect()
        } else {
            return Err(error(c, format!("wrong type arity for {id}")));
        };
        let mut args = vec![];
        for (arg, dom) in c.args.iter().zip(&inputs) {
            let solved: Option<Vec<_>> = subst.iter().cloned().collect();
            let expected = solved.as_ref().map(|ts| dom.instantiate(ts)).transpose()?;
            let (ty, term) = self.scope.value(arg, expected.as_ref())?;
            bind_types(dom, &ty, &mut subst).map_err(|e| error(arg, e))?;
            args.push(term);
        }
        let ts: Option<Vec<_>> = subst.into_iter().collect();
        let ts = ts.ok_or_else(|| error(c, format!("supply explicit type arguments for {id}")))?;
        let returns = result.map(|t| t.instantiate(&ts)).transpose()?;
        Ok(Some((Invocation(id, ts, args), returns)))
    }
}
