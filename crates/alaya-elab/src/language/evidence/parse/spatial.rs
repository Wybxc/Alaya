//! A resource proof is an ordinary Alaya evidence expression. The Rust side
//! suggests steps, the selected library and the kernel check every one.
mod context;
mod derive;
mod quantifier;
use super::{Context, Frame, Head, Parser, Term, error, ident, parser, site};
use crate::language::{Access, Code, Hint};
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

pub(crate) fn proof_mode(ctx: &Context<'_>, ss: &[Stmt], default: &Hint) -> Result<Option<Code>> {
    let Some((Stmt::Local(l), rest)) = ss.split_first() else {
        return Ok(None);
    };
    if !matches!(&l.init, Some(init) if matches!(init.expr.as_ref(), Expr::Call(c)
        if matches!(c.func.as_ref(), Expr::Path(p) if p.path.is_ident("intro"))))
    {
        return Ok(None);
    }
    let raw = ctx.goal()?;
    if Logic::goal(&raw).is_none() {
        return Ok(None);
    }
    let goal = raw.normal()?;
    let (logic, p, q) = Logic::goal(&goal).ok_or("expected an entailment after normalization")?;
    let (pat, e) = binding(l)?;
    let (_, args) = command(e)?;
    if !args.is_empty() {
        return Err(error(e, "intro() takes no arguments"));
    }
    let (parser, frame) = parser(ctx, Default::default());
    let mut b = Builder {
        logic,
        parser,
        frame,
    };
    let mut names = Names::default();
    let tree = names.bind(&b, pat, p)?;
    let proof = b.script(names, tree, q, rest)?;
    let result = b.finish(proof);
    b.parser.proof.result = if goal == raw {
        result
    } else {
        b.parser.emit(
            &b.frame,
            None,
            Head::Change(raw, crate::BETA_FUEL),
            vec![result],
        )
    };
    let mut h = default.clone();
    h.1.get_or_insert(Access::Linked);
    h.4.extend(b.parser.holes.into_iter().map(|loc| (0, loc)));
    h.3.extend(b.parser.blocks);
    h.2.push(b.parser.proof);
    Ok(Some(Code::Ret(site(l), None, h)))
}

impl Builder<'_, '_> {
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
            let (op, args) = command(e)?;
            let (take, step) = match (op.as_str(), args.as_slice()) {
                ("intro_forall", []) => {
                    let proof = self.intro_forall(names, tree, goal, pat, rest)?;
                    return Ok(self.then(chain, proof));
                }
                ("learn", [h]) => {
                    let proof = self.learn(names, tree, goal, pat, h, rest)?;
                    return Ok(self.then(chain, proof));
                }
                ("unpack", [h]) => {
                    let proof = self.unpack(names, tree, goal, pat, h, rest)?;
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
                ("destruct", [x]) => {
                    let take = names.select(&tree, &[x])?;
                    let step = Proof::identity(&take.term(&self.logic));
                    (take, step)
                }
                ("apply", [rule, input]) => {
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
                        let take = names.select(&tree, &[rule, input])?;
                        let n = self.rule("wand_elim", &[p, q], vec![]);
                        (take, Proof::checked(self.logic.sep(w, p), q.clone(), n))
                    } else {
                        let take = names.select(&tree, &[input])?;
                        let (claim, h) = self.ordinary(rule)?;
                        let (p, q) = self.logic.op("BI.entails", &claim).ok_or_else(|| {
                            error(rule, "expected an entailment in the current BI")
                        })?;
                        (take, Proof::checked(p.clone(), q.clone(), h))
                    }
                }
                _ => {
                    return Err(error(
                        e,
                        "expected apply, destruct, embed, learn, intro_wand, intro_forall, specialize or unpack",
                    ));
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
            let new = names.bind(self, pat, &step.to)?;
            let (reorder, others) = self.take(tree, &take)?;
            chain = self.then(chain, reorder);
            if let Some(tail) = others {
                let lifted = self.mono(step, Proof::identity(&tail.term(&self.logic)));
                chain = self.then(chain, lifted);
                tree = Tree::pair(new, tail);
            } else {
                chain = self.then(chain, step);
                tree = new;
            }
        }
        Err(format!(
            "missing final proof. {}",
            self.display(&tree, goal)
        ))
    }

    fn conclude(&mut self, names: Names, tree: Tree, goal: &Term, e: &Expr) -> Result<Proof> {
        let display = self.display(&tree, goal);
        if matches!(e, Expr::Infer(_)) {
            return Err(error(e, format!("proof hole. {display}")));
        }
        let (op, args) = command(e)?;
        let wanted = match (op.as_str(), args.as_slice()) {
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
                let (p, q) = self
                    .logic
                    .op("BI.sep", goal)
                    .ok_or_else(|| error(e, "split requires a separating conjunction"))?;
                let selected = names.select(&tree, &[left])?;
                let (start, others) = self.partition(tree, &selected)?;
                let lhs = self.body(names.clone(), selected, p, l)?;
                let rhs = self.body(names, others, q, r)?;
                let both = self.mono(lhs, rhs);
                return Ok(self.then(start, both));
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
                let left = self.branch(names.clone(), x, others.clone(), goal, l)?;
                let right = self.branch(names, y, others, goal, r)?;
                let (p, q) = (left.from.clone(), right.from.clone());
                let nodes = vec![self.finish(left), self.finish(right)];
                let n = self.rule("cases", &[&p, &q, goal], nodes);
                let step = Proof::checked(start.to.clone(), goal.clone(), n);
                return Ok(self.then(start, step));
            }
            _ => {
                return Err(error(
                    e,
                    format!("expected frame, exact, witness, split or cases. {display}"),
                ));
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
        e: &Expr,
    ) -> Result<Proof> {
        let Expr::Closure(c) = e else {
            return Err(error(e, "expected a cases closure"));
        };
        if c.inputs.len() != 1
            || c.lifetimes.is_some()
            || c.constness.is_some()
            || c.movability.is_some()
            || c.asyncness.is_some()
            || c.capture.is_some()
            || !matches!(c.output, syn::ReturnType::Default)
        {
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
