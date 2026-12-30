//! A resource proof is an ordinary Alaya evidence expression. The Rust side
//! suggests steps, the selected library and the kernel check every one.
mod context;
mod derive;
mod quantifier;
use super::{Frame, Head, Parser, Term, error, ident};
use crate::language::{Parameter, functions::Binding};
use crate::logic::unannotated;
use crate::{Result, Ty};
use context::{Names, matching};
use derive::{Builder, Logic, Proof, Tree};
use syn::{Expr, Local, Pat, Stmt};

fn command(e: &Expr) -> Result<(String, Vec<&Expr>)> {
    unannotated(e)?;
    let Expr::Call(c) = e else {
        return Err(error(e, "expected a proof mode command"));
    };
    Ok((ident(&c.func)?, c.args.iter().collect()))
}

fn binding(l: &Local) -> Result<(&Pat, &Expr)> {
    if l.attrs.is_empty()
        && let Some(init) = &l.init
        && init.diverge.is_none()
    {
        return Ok((&l.pat, &init.expr));
    }
    Err(error(l, "expected an immutable proof binding"))
}

impl<'a> Parser<'_, 'a> {
    /// Elaborate a closure against a BI judgment at *any* evidence position.
    /// An occurrence belongs only to this derivation. The result is reusable
    /// checked evidence for the entire entailment.
    pub(super) fn entailment(
        &mut self,
        f: &Frame<'a>,
        c: &syn::ExprClosure,
        preferred: Option<String>,
        expected: &Term,
    ) -> Result<Option<String>> {
        let goal = expected.normal()?;
        let Some((logic, p, q)) = Logic::goal(&goal) else {
            return Ok(None);
        };
        let mut b = Builder {
            logic,
            parser: self,
            frame: f.clone(),
        };
        let proof = b.branch(Names::default(), p, None, q, c)?;
        let node = b.finish(proof);
        Ok(Some(if preferred.is_none() && goal == *expected {
            node
        } else {
            self.emit(
                f,
                preferred,
                Head::Change(expected.clone(), crate::BETA_FUEL),
                vec![node],
            )
        }))
    }
}

impl Builder<'_, '_, '_> {
    /// Obtain the statement of an ordinary theorem application, then check its
    /// evidence in the same lexical environment as the spatial proof.
    fn ordinary(&mut self, e: &Expr) -> Result<(Term, String)> {
        let formula = self
            .parser
            .ctx
            .synthesize(&self.frame, e)?
            .ok_or_else(|| error(e, "expected a named proof or a theorem application"))?;
        let node = self.parser.check(&self.frame, e, None, Some(&formula))?;
        let normalized = formula.normal()?;
        let node = if formula == normalized {
            node
        } else {
            self.parser.emit(
                &self.frame,
                None,
                Head::Normalize(crate::BETA_FUEL),
                vec![node],
            )
        };
        Ok((normalized, node))
    }

    fn script(
        &mut self,
        mut names: Names,
        mut tree: Tree,
        goal: &Term,
        ss: &[Stmt],
    ) -> Result<Proof> {
        let mut chain = Proof::identity(&tree.term(&self.logic));
        for (i, s) in ss.iter().enumerate() {
            let rest = &ss[i + 1..];
            let Stmt::Local(l) = s else {
                let Stmt::Expr(e, None) = s else {
                    return Err(error(s, "expected a binding or a final spatial proof"));
                };
                if !rest.is_empty() {
                    return Err(error(e, "unexpected statement after spatial proof"));
                }
                let last = self.conclude(names, tree, goal, e)?;
                return Ok(self.then(chain, last));
            };
            let (pat, e) = binding(l)?;
            let (op, args) = command(e).unwrap_or_default();
            let (take, step) = match (op.as_str(), args.as_slice()) {
                ("intro_forall", []) => {
                    let proof = self.intro_forall(names, tree, goal, pat, rest)?;
                    return Ok(self.then(chain, proof));
                }
                ("learn", [h]) => {
                    let proof = self.learn(names, tree, goal, pat, h, rest)?;
                    return Ok(self.then(chain, proof));
                }
                ("specialize", [h, value]) => {
                    let take = names.select(&tree, &[h])?;
                    let step = self.specialize(take.term(&self.logic), value)?;
                    (take, step)
                }
                ("intro_wand", []) => {
                    let (q, r) = self
                        .logic
                        .op("BI.wand", goal)
                        .ok_or_else(|| error(e, "intro_wand requires a wand goal"))?;
                    let p = tree.term(&self.logic);
                    let arg = names.bind(self, pat, q)?;
                    let body = self.script(names, Tree::pair(tree, arg), r, rest)?;
                    let node = self.finish(body);
                    let n = self.rule("wand_intro", &[&p, q, r], vec![node]);
                    return Ok(self.then(chain, Proof::checked(p, goal.clone(), n)));
                }
                ("embed", [fact]) => {
                    let (phi, proof) = self.ordinary(fact)?;
                    let p = tree.term(&self.logic);
                    let fact = self.logic.term("BI.pure", &[&phi]);
                    let emp = self.logic.term("BI.emp", &[]);
                    let n = self.rule("add_unit", &[&p], vec![]);
                    let start = Proof::checked(p.clone(), self.logic.sep(&emp, &p), n);
                    let n = self.rule("pure_intro", &[&phi], vec![proof]);
                    let lifted =
                        self.mono(Proof::checked(emp, fact.clone(), n), Proof::identity(&p));
                    let step = self.then(start, lifted);
                    tree = Tree::pair(names.bind(self, pat, &fact)?, tree);
                    chain = self.then(chain, step);
                    continue;
                }
                ("destruct" | "unpack", [x]) => {
                    let take = names.select(&tree, &[x])?;
                    let step = Proof::identity(&take.term(&self.logic));
                    (take, step)
                }
                ("unfold", [h]) if ident(h).is_ok_and(|n| names.contains(&n)) => {
                    let take = names.select(&tree, &[h])?;
                    let source = take.term(&self.logic);
                    let (target, eq) = self
                        .parser
                        .compute(&self.frame, &source)
                        .map_err(|msg| error(e, msg))?;
                    (take, self.cast(source, target, eq))
                }
                ("rewrite", [equality, h]) => {
                    let take = names.select(&tree, &[h])?;
                    let source = take.term(&self.logic);
                    let (target, eq) = self.rewrite(&source, equality)?;
                    (take, self.cast(source, target, eq))
                }
                ("apply", [rule, inputs @ ..]) if !inputs.is_empty() => {
                    if let Ok(n) = ident(rule)
                        && names.contains(&n)
                    {
                        let w = tree.find(&n).ok_or_else(|| {
                            error(
                                rule,
                                format!("spatial hypothesis `{n}` is already consumed"),
                            )
                        })?;
                        let (p, q) = self.logic.op("BI.wand", w).ok_or_else(|| {
                            error(rule, format!("expected wand, found {}", self.show(w)))
                        })?;
                        let take = names.select(&tree, &args)?;
                        let n = self.rule("wand_elim", &[p, q], vec![]);
                        (take, Proof::checked(self.logic.sep(w, p), q.clone(), n))
                    } else {
                        let take = names.select(&tree, inputs)?;
                        let (claim, h) = self.ordinary(rule)?;
                        let (p, q) = self.logic.op("BI.entails", &claim).ok_or_else(|| {
                            error(rule, "expected an entailment in the current BI")
                        })?;
                        (take, Proof::checked(p.clone(), q.clone(), h))
                    }
                }
                _ => {
                    let ctx = self.parser.ctx;
                    let (name, formula, rhs) =
                        match ctx.read_binding_in(l, &self.frame.values, |e| {
                            ctx.synthesize(&self.frame, e)
                        })? {
                            Binding::Evidence(name, formula, rhs) => (name, formula, rhs),
                            Binding::Value(def) => {
                                let scope = &mut self.frame.values;
                                if names.contains(&def.name)
                                    || self.frame.names.facts.contains(&def.name)
                                    || ctx.facts.contains(&def.name)
                                    || ctx.local_function(&def.name)
                                    || scope.has_value(&def.name)
                                    || scope.profile.abbreviation(&def.name)
                                {
                                    return Err(error(
                                        pat,
                                        format!("duplicate local name {}", def.name),
                                    ));
                                }
                                scope
                                    .aliases
                                    .push((def.name, def.ty, scope.vars.len(), def.value));
                                let body = self.script(names, tree, goal, rest);
                                self.frame.values.aliases.pop();
                                return Ok(self.then(chain, body?));
                            }
                        };
                    let node = self.parser.check(&self.frame, &rhs, None, Some(&formula))?;
                    let p = tree.term(&self.logic);
                    let body = self.scoped(name, Parameter::Assume(formula), &names, |b| {
                        b.script(names.clone(), tree, goal, rest)
                    })?;
                    let n =
                        self.parser
                            .emit(&self.frame, None, Head::ModusPonens, vec![body, node]);
                    return Ok(self.then(chain, Proof::checked(p, goal.clone(), n)));
                }
            };
            let actual = take.term(&self.logic);
            if step.from != actual {
                return Err(error(
                    e,
                    format!(
                        "expected {}, selected {}. {}",
                        self.show(&step.from),
                        self.show(&actual),
                        self.display(&tree, goal)
                    ),
                ));
            }
            let output = step.to.clone();
            let (reorder, others) = self.take(tree, &take)?;
            chain = self.then(chain, reorder);
            let lifted = if let Some(tail) = &others {
                self.mono(step, Proof::identity(&tail.term(&self.logic)))
            } else {
                step
            };
            chain = self.then(chain, lifted);
            if op == "unpack"
                || (matches!(pat, Pat::Tuple(_))
                    && self.logic.quantified("BI.some_of", &output).is_some())
            {
                let proof = self.unpack(names, &output, others, goal, pat, rest)?;
                return Ok(self.then(chain, proof));
            }
            let new = names.bind(self, pat, &output)?;
            tree = match others {
                Some(tail) => Tree::pair(new, tail),
                None => new,
            };
        }
        Err(format!(
            "missing final proof. {}",
            self.display(&tree, goal)
        ))
    }

    fn cast(&mut self, source: Term, target: Term, equality: String) -> Proof {
        let n = self.rule("of_eq", &[&source, &target], vec![equality]);
        Proof::checked(source, target, n)
    }

    fn rewrite(&mut self, source: &Term, reason: &Expr) -> Result<(Term, String)> {
        let (formula, node) = self.ordinary(reason)?;
        let (_, x, y) = formula
            .equation()
            .map_err(|_| error(reason, "expected an equality proof"))?;
        self.parser
            .substitute(&self.frame, source, x, y, &node)?
            .ok_or_else(|| {
                error(
                    reason,
                    format!("equality does not rewrite {}", self.show(source)),
                )
            })
    }

    fn product(
        &mut self,
        names: Names,
        tree: Tree,
        goal: &Term,
        fields: &[&Expr],
        selected: Option<Tree>,
    ) -> Result<Proof> {
        let (&first, rest) = fields.split_first().ok_or("empty spatial product")?;
        if rest.is_empty() {
            return self.body(names, tree, goal, first);
        }
        let (p, q) = self
            .logic
            .op("BI.sep", goal)
            .ok_or_else(|| error(first, "split requires a separating conjunction"))?;
        let selected = selected.unwrap_or_else(|| context::mentioned(&tree, first));
        let (start, others) = self.partition(tree, &selected)?;
        let left = self.body(names.clone(), selected, p, first)?;
        let right = self.product(names, others, q, rest, None)?;
        let both = self.mono(left, right);
        Ok(self.then(start, both))
    }

    fn conclude(&mut self, names: Names, tree: Tree, goal: &Term, e: &Expr) -> Result<Proof> {
        let display = self.display(&tree, goal);
        if matches!(e, Expr::Infer(_)) {
            return Err(error(e, format!("proof hole. {display}")));
        }
        if let Expr::Tuple(t) = e
            && t.elems.len() > 1
            && !context::is_selection(e)
        {
            return self.product(names, tree, goal, &t.elems.iter().collect::<Vec<_>>(), None);
        }
        let (op, args) = match e {
            Expr::Path(_) | Expr::Tuple(_) => ("exact".into(), vec![e]),
            _ => command(e).unwrap_or_default(),
        };
        let wanted = match (op.as_str(), args.as_slice()) {
            ("fold", [body]) | ("rewrite", [_, body]) => {
                let (target, eq) = if op == "fold" {
                    self.parser
                        .compute(&self.frame, goal)
                        .map_err(|msg| error(e, msg))?
                } else {
                    self.rewrite(goal, args[0])?
                };
                let h = self.body(names, tree, &target, body)?;
                let sym = self.parser.emit(&self.frame, None, Head::Symm, vec![eq]);
                let last = self.cast(target, goal.clone(), sym);
                return Ok(self.then(h, last));
            }
            ("empty_by", [fact]) => {
                let (phi, proof) = self.ordinary(fact)?;
                let p = self.logic.term("BI.empty", &[&phi]);
                if p != *goal {
                    return Err(error(e, format!("empty fact mismatch. {display}")));
                }
                let unit = self.logic.emp();
                let prefix = self.conclude(names, tree, &unit, &syn::parse_quote!(frame()))?;
                let n = self.rule("empty_intro", &[&phi], vec![proof]);
                return Ok(self.then(prefix, Proof::checked(unit, p, n)));
            }
            ("frame", _) => {
                let selected = if args.is_empty() {
                    &tree
                } else {
                    &names.select(&tree, &args)?
                };
                let mut pool = vec![];
                selected.leaves(&mut pool);
                let wanted = matching(&self.logic, goal, &mut pool)
                    .ok_or_else(|| error(e, format!("cannot frame the goal. {display}")))?;
                if let Some((name, _)) = pool.into_iter().find(|(_, p)| **p != self.logic.emp()) {
                    return Err(error(
                        e,
                        format!("unused spatial hypothesis `{name}`. {display}"),
                    ));
                }
                wanted
            }
            ("exact", [h]) => {
                let x = names.select(&tree, &[h])?;
                if x.term(&self.logic) != *goal {
                    return Err(error(h, format!("exact mismatch. {display}")));
                }
                x
            }
            ("witness", [x, proof]) => return self.witness(names, tree, goal, x, proof),
            ("split", [left, l, r]) => {
                let selected = names.select(&tree, &[left])?;
                return self.product(names, tree, goal, &[l, r], Some(selected));
            }
            ("cases", [h, l, r]) => {
                let choice = names.select(&tree, &[h])?;
                let offered = choice.term(&self.logic);
                let (x, y) = self
                    .logic
                    .op("BI.either", &offered)
                    .ok_or_else(|| error(h, "expected either in cases"))?;
                let (mut start, others) = self.take(tree, &choice)?;
                if let Some(t) = &others {
                    let tail = t.term(&self.logic);
                    let n = self.rule("distribute", &[x, y, &tail], vec![]);
                    let to = self.logic.term(
                        "BI.either",
                        &[&self.logic.sep(x, &tail), &self.logic.sep(y, &tail)],
                    );
                    let step = Proof::checked(start.to.clone(), to, n);
                    start = self.then(start, step);
                }
                let (Expr::Closure(l), Expr::Closure(r)) = (l, r) else {
                    return Err(error(e, "expected cases closures"));
                };
                let left = self.branch(names.clone(), x, others.clone(), goal, l)?;
                let right = self.branch(names, y, others, goal, r)?;
                let (p, q) = (left.from.clone(), right.from.clone());
                let nodes = vec![self.finish(left), self.finish(right)];
                let n = self.rule("cases", &[&p, &q, goal], nodes);
                let step = Proof::checked(start.to.clone(), goal.clone(), n);
                return Ok(self.then(start, step));
            }
            _ => {
                // A theorem can prove the entire current judgment, including
                // all remaining occurrences. No structural rule is inserted.
                let p = tree.term(&self.logic);
                let target = self.logic.term("BI.entails", &[&p, goal]);
                let node = self.parser.check(&self.frame, e, None, Some(&target))?;
                return Ok(Proof::checked(p, goal.clone(), node));
            }
        };
        let (proof, rest) = self.take(tree, &wanted)?;
        if let Some(extra) = rest {
            let rest = self.display(&extra, goal);
            return self
                .close_units(proof, goal, extra)
                .ok_or_else(|| error(e, format!("unaccounted spatial inputs. {rest}")));
        }
        Ok(proof)
    }

    fn branch(
        &mut self,
        mut names: Names,
        p: &Term,
        rest: Option<Tree>,
        goal: &Term,
        c: &syn::ExprClosure,
    ) -> Result<Proof> {
        if c.inputs.len() != 1 || !super::binders::ordinary(c) {
            return Err(error(c, "expected a single spatial pattern"));
        }
        let introduced = names.bind(self, &c.inputs[0], p)?;
        let tree = if let Some(r) = rest {
            Tree::pair(introduced, r)
        } else {
            introduced
        };
        self.body(names, tree, goal, &c.body)
    }

    fn body(&mut self, names: Names, tree: Tree, goal: &Term, expr: &Expr) -> Result<Proof> {
        if let Expr::Block(b) = expr
            && b.label.is_none()
        {
            self.script(names, tree, goal, &b.block.stmts)
        } else {
            self.conclude(names, tree, goal, expr)
        }
    }
}
