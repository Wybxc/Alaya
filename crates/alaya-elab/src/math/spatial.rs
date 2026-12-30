//! Shared surface of resource assertions. Only the host resolves a place,
//! chooses its interpretation and checks that the requested access is legal.
use syn::{Error, Expr, Result};

pub enum Formula<'a> {
    Emp,
    Pure(&'a Expr),
    Own(&'a Expr),
    PointsTo(&'a Expr, &'a Expr),
    Sep(Box<Self>, Box<Self>),
    Either(Box<Self>, Box<Self>),
}

pub fn read(e: &Expr) -> Result<Option<Formula<'_>>> {
    use Formula::*;
    let call = match e {
        Expr::Paren(p) => return read(&p.expr),
        Expr::Group(g) => return read(&g.expr),
        Expr::Call(c) if c.attrs.is_empty() => c,
        _ => return Ok(None),
    };
    let Expr::Path(path) = &*call.func else {
        return Ok(None);
    };
    let Some(head) = path.path.get_ident().filter(|_| path.qself.is_none()) else {
        return Ok(None);
    };
    let args = call.args.iter().collect::<Vec<_>>();
    let sub = |arg| read(arg).map(|p| Box::new(p.unwrap_or(Pure(arg))));
    let formula = match (head.to_string().as_str(), args.as_slice()) {
        ("emp", []) => Emp,
        ("pure", [p]) => Pure(p),
        ("own", [x]) => Own(x),
        ("points_to", [x, v]) => PointsTo(x, v),
        ("either", [l, r]) => Either(sub(l)?, sub(r)?),
        ("sep", [prefix @ .., last]) if !prefix.is_empty() => {
            let mut rest = sub(last)?;
            for arg in prefix.iter().rev() {
                rest = Box::new(Sep(sub(arg)?, rest));
            }
            *rest
        }
        ("emp" | "pure" | "own" | "points_to" | "either" | "sep", _) => {
            return Err(Error::new_spanned(e, "wrong number of spatial operands"));
        }
        _ => return Ok(None),
    };
    Ok(Some(formula))
}
