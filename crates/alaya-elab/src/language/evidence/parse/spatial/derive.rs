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
    pub fn emp(&self) -> Term {
        self.term("BI.emp", &[])
    }

    pub fn sep(&self, p: &Term, q: &Term) -> Term {
        self.term("BI.sep", &[p, q])
    }
}

/// Leaves are occurrences, including when different leaves have equal assertions.
#[derive(Clone, PartialEq)]
pub(super) enum Tree {
    Unit,
    Leaf(String, Term),
    Pair(Box<Tree>, Box<Tree>),
}

impl Tree {
    pub fn pair(l: Self, r: Self) -> Self {
        Self::Pair(Box::new(l), Box::new(r))
    }
    pub fn term(&self, logic: &Logic) -> Term {
        match self {
            Self::Unit => logic.emp(),
            Self::Leaf(_, p) => p.clone(),
            Self::Pair(x, y) => logic.sep(&x.term(logic), &y.term(logic)),
        }
    }
    pub fn under_binder(&self) -> Result<Self> {
        Ok(match self {
            Self::Unit => Self::Unit,
            Self::Leaf(name, p) => Self::Leaf(name.clone(), p.shift(1)?),
            Self::Pair(l, r) => Self::pair(l.under_binder()?, r.under_binder()?),
        })
    }
    pub fn find(&self, name: &str) -> Option<&Term> {
        match self {
            Self::Unit => None,
            Self::Leaf(n, p) => (name == n).then_some(p),
            Self::Pair(l, r) => l.find(name).or_else(|| r.find(name)),
        }
    }
    pub fn leaves<'a>(&'a self, out: &mut Vec<(&'a str, &'a Term)>) {
        match self {
            Self::Unit => {}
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

pub(super) struct Builder<'b, 'p, 'a> {
    pub logic: Logic,
    pub parser: &'b mut Parser<'p, 'a>,
    pub frame: Frame<'a>,
}

impl Builder<'_, '_, '_> {
    pub fn rule(&mut self, name: &str, args: &[&Term], inputs: Vec<String>) -> String {
        self.instance(name, None, args, inputs)
    }

    pub fn instance(
        &mut self,
        name: &str,
        domain: Option<&Ty>,
        args: &[&Term],
        inputs: Vec<String>,
    ) -> String {
        let mut types = vec![self.logic.carrier.clone()];
        types.extend(domain.cloned());
        let head = Head::Rule(format!("BI.{name}"), types);
        let base = self.parser.emit(&self.frame, None, head, vec![]);
        let values = std::iter::once(self.logic.model.clone())
            .chain(args.iter().map(|t| (*t).clone()))
            .collect();
        let mut result = self
            .parser
            .emit(&self.frame, None, Head::Specialize(values), vec![base]);
        // Instantiating a predicate with a lambda creates beta redexes.
        // Normalize its premise before checking the supplied derivation.
        if domain.is_some() {
            result = self.parser.emit(
                &self.frame,
                None,
                Head::Normalize(crate::BETA_FUEL),
                vec![result],
            );
        }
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

    /// Close a complement consisting entirely of units. No general
    /// weakening rule is available in an arbitrary BI.
    fn units(&mut self, t: Tree) -> Option<Proof> {
        let emp = self.logic.emp();
        match t {
            Tree::Unit => Some(Proof::identity(&emp)),
            Tree::Leaf(_, p) => (p == emp).then(|| Proof::identity(&emp)),
            Tree::Pair(l, r) => {
                let left = self.units(*l)?;
                let right = self.units(*r)?;
                let pair = self.mono(left, right);
                let n = self.rule("remove_unit", &[&emp], vec![]);
                let step = Proof::checked(pair.to.clone(), emp, n);
                Some(self.then(pair, step))
            }
        }
    }

    pub fn close_units(&mut self, proof: Proof, p: &Term, rest: Tree) -> Option<Proof> {
        let q = self.units(rest)?;
        let n = self.rule("swap", &[p, &q.from], vec![]);
        let swap = Proof::checked(self.logic.sep(p, &q.from), self.logic.sep(&q.from, p), n);
        let erase = self.mono(q, Proof::identity(p));
        let n = self.rule("remove_unit", &[p], vec![]);
        let step = Proof::checked(erase.to.clone(), p.clone(), n);
        let finish = self.then(erase, step);
        let end = self.then(swap, finish);
        Some(self.then(proof, end))
    }

    /// Split exposes even an empty complement as an actual emp.
    pub fn partition(&mut self, tree: Tree, selected: &Tree) -> Result<(Proof, Tree)> {
        let (start, rest) = self.take(tree, selected)?;
        if let Some(rest) = rest {
            return Ok((start, rest));
        }
        let p = &start.to;
        let emp = self.logic.emp();
        let n = self.rule("add_unit", &[p], vec![]);
        let first = Proof::checked(p.clone(), self.logic.sep(&emp, p), n);
        let n = self.rule("swap", &[&emp, p], vec![]);
        let second = Proof::checked(first.to.clone(), self.logic.sep(p, &emp), n);
        let add = self.then(first, second);
        Ok((self.then(start, add), Tree::Unit))
    }

    // Extract a specified product, leaving all other occurrences with their
    // original relative order. A missing remainder is different from `emp`.
    pub fn take(&mut self, available: Tree, wanted: &Tree) -> Result<(Proof, Option<Tree>)> {
        if &available == wanted {
            return Ok((Proof::identity(&available.term(&self.logic)), None));
        }
        match wanted {
            Tree::Unit => {
                let p = available.term(&self.logic);
                let n = self.rule("add_unit", &[&p], vec![]);
                let to = self.logic.sep(&self.logic.emp(), &p);
                Ok((Proof::checked(p, to, n), Some(available)))
            }
            Tree::Leaf(n, p) => self.leaf(available, n, p),
            Tree::Pair(x, y) => {
                let (left, rest) = self.partition(available, x)?;
                let (right, rest) = self.take(rest, y)?;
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
            Tree::Unit | Tree::Leaf(..) => {
                return Err(format!("missing spatial hypothesis `{name}`"));
            }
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
