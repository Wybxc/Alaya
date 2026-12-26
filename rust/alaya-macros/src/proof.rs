use super::*;
use math::{Hint, hint_ty};
use syn::{Block, Expr};

pub fn program(
    env: &Context,
    args: &[Ident],
    pre: &[Expr],
    post: &[Expr],
    result: Option<&Type>,
    b: &Block,
) -> Result<Tokens> {
    let mut ctx = env.clone();
    if let Some(a) = result {
        ctx.insert(&syn::parse_quote!(result), hint_ty(a));
    }
    let mut q = ctx.expr(&post[0], Hint::Prop)?;
    for e in &post[1..] {
        let t = ctx.expr(e, Hint::Prop)?;
        q = quote!(::alaya::call("And",[#q,#t]));
    }
    if let Some(a) = result {
        let ty = env.ty(a)?;
        q = quote!(::alaya::exists(#ty,|result| #q));
    }
    for e in pre.iter().rev() {
        let p = env.expr(e, Hint::Prop)?;
        q = quote!(::alaya::implies(#p,#q));
    }
    let body = body(env, args, pre, result, b)?;
    Ok(quote! {
        let __alaya_thm=__alaya_decl.theorem(&__alaya_db,#q)?;
        Ok(::alaya::ProofProgram{theorem:__alaya_thm,body:|__alaya_ctx| { #body }})
    })
}

use proc_macro2::TokenTree;
use syn::{ExprCall, Macro};

#[derive(Clone)]
struct Induction {
    earlier: Vec<Ident>,
    tail: Option<Ident>,
    later: usize,
}

#[derive(Clone)]
struct Author {
    env: Context,
    induction: Option<Induction>,
    result: Option<Hint>,
}

fn intros(xs: &[Ident]) -> Tokens {
    quote!(#(let #xs=__alaya_ctx.intro_named(stringify!(#xs))?;)*)
}

fn body(
    env: &Context,
    args: &[Ident],
    pre: &[Expr],
    result: Option<&Type>,
    b: &Block,
) -> Result<Tokens> {
    let author = Author {
        env: env.clone(),
        induction: None,
        result: result.map(hint_ty),
    };
    let assumptions: Tokens = (0..pre.len())
        .map(|i| {
            let id = quote::format_ident!("h{}", i + 1);
            quote!(let #id=__alaya_ctx.assume_named(stringify!(#id))?;)
        })
        .collect();
    if let [Stmt::Expr(Expr::Match(m), _)] = &b.stmts[..] {
        let Expr::Path(subject) = &*m.expr else {
            return Err(Error::new_spanned(
                &m.expr,
                "match a list parameter to perform induction",
            ));
        };
        let Some(index) = args.iter().position(|x| subject.path.is_ident(x)) else {
            return Err(Error::new_spanned(subject, "expected a list parameter"));
        };
        let xs = &args[index];
        if env.vars[&xs.to_string()] != Hint::List {
            return Err(Error::new_spanned(xs, "structural match expects a list"));
        }
        let before = intros(&args[..index]);
        let after = intros(&args[index + 1..]);
        let mut nil = None;
        let mut cons = None;
        for arm in &m.arms {
            if arm.guard.is_some() {
                return Err(Error::new_spanned(
                    arm,
                    "induction branches must be exhaustive",
                ));
            }
            match &arm.pat {
                Pat::Ident(x) if x.ident == "Nil" && nil.is_none() => {
                    let base = author.clone().arm(&arm.body)?;
                    nil = Some(quote! { |__alaya_ctx| {
                        let #xs=::alaya::nil();
                        #after #assumptions #base
                    }});
                }
                Pat::TupleStruct(p)
                    if p.path.is_ident("Cons") && p.elems.len() == 2 && cons.is_none() =>
                {
                    let field = |pat: &Pat, fallback: Ident| {
                        if matches!(pat, Pat::Wild(_)) {
                            Ok(fallback)
                        } else {
                            variable(pat)
                        }
                    };
                    let x = field(&p.elems[0], syn::parse_quote!(__alaya_head))?;
                    let tail = field(&p.elems[1], syn::parse_quote!(__alaya_tail))?;
                    if x == tail || args.contains(&x) || args.contains(&tail) {
                        return Err(Error::new_spanned(
                            p,
                            "choose fresh names for constructor fields",
                        ));
                    }
                    let mut step = author.clone();
                    step.induction = Some(Induction {
                        earlier: args[..index].to_vec(),
                        tail: Some(tail.clone()),
                        later: args.len() - index - 1,
                    });
                    step.env.insert(&x, Hint::Other);
                    step.env.insert(&tail, Hint::List);
                    let branch = step.arm(&arm.body)?;
                    cons = Some(quote! { |__alaya_ctx,#x,#tail,__alaya_ih| {
                        let #xs=::alaya::cons(#x,#tail);
                        #after #assumptions #branch
                    }});
                }
                _ => {
                    return Err(Error::new_spanned(
                        arm,
                        "expected one Nil and one Cons(head, tail) branch",
                    ));
                }
            }
        }
        let (Some(nil), Some(cons)) = (nil, cons) else {
            return Err(Error::new_spanned(
                m,
                "list induction requires Nil and Cons branches",
            ));
        };
        return Ok(quote! {#before __alaya_ctx.induction(#nil,#cons)});
    }
    let intro = intros(args);
    let steps = author.steps(&b.stmts)?;
    Ok(quote!(#intro #assumptions #steps))
}

impl Author {
    fn arm(self, e: &Expr) -> Result<Tokens> {
        match e {
            Expr::Block(b) => self.steps(&b.block.stmts),
            _ => self.steps(&[Stmt::Expr(e.clone(), None)]),
        }
    }

    fn steps(mut self, ss: &[Stmt]) -> Result<Tokens> {
        let mut out = Tokens::new();
        for (i, s) in ss.iter().enumerate() {
            let span = s.span();
            let part = match s {
                Stmt::Local(l) => {
                    let x = variable(&l.pat)?;
                    if self.env.vars.contains_key(&x.to_string()) {
                        return Err(Error::new_spanned(&x, "expected a fresh local name"));
                    }
                    let Some(init) = &l.init else {
                        return Err(Error::new_spanned(l, "give a mathematical value"));
                    };
                    if init.diverge.is_some() {
                        return Err(Error::new_spanned(
                            l,
                            "let-else is unavailable in this proof fragment",
                        ));
                    }
                    let t = self.env.expr(&init.expr, Hint::Other)?;
                    self.env.insert(&x, self.env.hint(&init.expr));
                    quote_spanned!(span=>let #x=#t;)
                }
                Stmt::Macro(m) => self.command(&m.mac)?,
                Stmt::Expr(Expr::Macro(m), _) => self.command(&m.mac)?,
                Stmt::Expr(Expr::Call(c), _) if matches!(&*c.func,Expr::Path(p) if p.path.is_ident("witness")) =>
                {
                    if c.args.len() != 1 {
                        return Err(Error::new_spanned(c, "witness takes one expression"));
                    }
                    let t = self.env.expr(&c.args[0], self.result.unwrap_or_default())?;
                    quote_spanned!(span=>__alaya_ctx.witness(#t)?;)
                }
                Stmt::Expr(Expr::If(case), _) if i + 1 == ss.len() => {
                    let Expr::Binary(test) = &*case.cond else {
                        return Err(Error::new_spanned(
                            &case.cond,
                            "expected an integer comparison",
                        ));
                    };
                    let (l, r) = match test.op {
                        syn::BinOp::Le(_) => (&test.left, &test.right),
                        syn::BinOp::Ge(_) => (&test.right, &test.left),
                        _ => {
                            return Err(Error::new_spanned(
                                &case.cond,
                                "this proof fragment supports <= and >= on Int",
                            ));
                        }
                    };
                    let Some((_, other)) = &case.else_branch else {
                        return Err(Error::new_spanned(
                            case,
                            "both symbolic branches are required",
                        ));
                    };
                    let a = self.env.expr(l, Hint::Int)?;
                    let b = self.env.expr(r, Hint::Int)?;
                    let yes = self.clone().steps(&case.then_branch.stmts)?;
                    let no = self.clone().arm(other)?;
                    quote_spanned! {span=> __alaya_ctx.split_by("Int.le_cases",[#a,#b],|__alaya_ctx,_|{#yes},|__alaya_ctx,_|{#no})?;}
                }
                Stmt::Expr(e, None) if self.result.is_some() && i + 1 == ss.len() => {
                    let t = self.env.expr(e, self.result.unwrap())?;
                    quote_spanned!(span=> __alaya_ctx.witness(#t)?;)
                }
                Stmt::Expr(Expr::Call(c), _) => {
                    let t = self.lemma(c)?;
                    quote_spanned!(span=> #t;)
                }
                _ => {
                    return Err(Error::new_spanned(
                        s,
                        "expected a local definition, lemma call, witness, have!, assert!, calc! or show!",
                    ));
                }
            };
            out.extend(part);
        }
        out.extend(quote!(if __alaya_ctx.is_closed() {
            Ok(())
        } else {
            __alaya_ctx.auto()
        }));
        Ok(out)
    }

    fn lemma(&self, c: &ExprCall) -> Result<Tokens> {
        let Expr::Path(f) = &*c.func else {
            return Err(Error::new_spanned(c, "expected a lemma name"));
        };
        let span = c.span();
        let mut input = c.args.iter();
        let (source, id) = if f.path.is_ident(&self.env.name) {
            let Some(ind) = &self.induction else {
                return Err(Error::new_spanned(
                    c,
                    "recursive use requires an induction hypothesis",
                ));
            };
            for name in &ind.earlier {
                if !matches!(input.next(),Some(Expr::Path(x)) if x.path.is_ident(name)) {
                    return Err(Error::new_spanned(
                        c,
                        "keep the parameters preceding the induction variable fixed",
                    ));
                }
            }
            if !matches!(input.next(),Some(Expr::Path(x)) if ind.tail.as_ref().is_some_and(|y| x.path.is_ident(y)))
                || input.len() != ind.later
            {
                return Err(Error::new_spanned(
                    c,
                    "recursive use must be on the immediate tail with the remaining arguments",
                ));
            }
            (quote!(__alaya_ih), "smaller".to_string())
        } else {
            let name = dotted(&f.path);
            (quote!(#name), name)
        };
        let xs = input
            .map(|e| self.env.expr(e, Hint::Other))
            .collect::<Result<Vec<_>>>()?;
        let n = xs.len();
        Ok(quote_spanned! {span=> {
            let __alaya_args:[::alaya::Expr; #n] = [#(#xs),*];
            __alaya_ctx.derive(#id,#source,__alaya_args)?
        }})
    }

    fn reason(&self, ts: Tokens) -> Result<Tokens> {
        if ts.is_empty() {
            return Ok(quote!(|__alaya_ctx| __alaya_ctx.auto()));
        }
        let mut tokens = ts.into_iter();
        let head = tokens.next().unwrap();
        let tail: Tokens = tokens.collect();
        let span = head.span();
        match head.to_string().as_str() {
            "using" => {
                let array = syn::parse2::<syn::ExprArray>(tail)?;
                let rules = array
                    .elems
                    .iter()
                    .map(reason_ref)
                    .collect::<Result<Vec<_>>>()?;
                let n = rules.len();
                Ok(quote_spanned!(span=> |__alaya_ctx| {
                    let __alaya_only:[::alaya::Rule<'_>;#n] = [#(#rules),*];
                    __alaya_ctx.using(__alaya_only)
                }))
            }
            "by" => {
                let expr = self.env.parse(tail)?;
                if let Expr::Block(b) = &expr {
                    let proof = self.clone().steps(&b.block.stmts)?;
                    return Ok(quote_spanned!(span=>|__alaya_ctx| {#proof}));
                }
                if let Expr::Call(c) = &expr
                    && !matches!(&*c.func,Expr::Path(p) if p.path.is_ident("rev"))
                {
                    if matches!(&*c.func,Expr::Path(p) if p.path.is_ident("tactic"))
                        && c.args.len() == 1
                        && let Expr::Path(f) = &c.args[0]
                    {
                        return Ok(quote_spanned!(span=> #f));
                    }
                    let lemma = self.lemma(c)?;
                    return Ok(quote_spanned!(span=> |__alaya_ctx| {
                        let __alaya_new=#lemma;
                        __alaya_ctx.using([__alaya_new])
                    }));
                }
                let r = reason_ref(&expr)?;
                Ok(quote_spanned!(span=> |__alaya_ctx| __alaya_ctx.using([#r])))
            }
            _ => Err(Error::new(span, "expected by or using")),
        }
    }

    fn command(&self, m: &Macro) -> Result<Tokens> {
        let span = m.span();
        if m.path.is_ident("calc") {
            let mut lines = vec![Tokens::new()];
            let mut it = m.tokens.clone().into_iter().peekable();
            while let Some(t) = it.next() {
                if matches!(&t,TokenTree::Punct(p) if p.as_char()=='=')
                    && matches!(it.peek(),Some(TokenTree::Punct(p)) if p.as_char()=='=')
                {
                    it.next();
                    lines.push(Tokens::new());
                } else {
                    lines.last_mut().unwrap().extend([t]);
                }
            }
            if lines.len() < 2 {
                return Err(Error::new_spanned(
                    m,
                    "a calculation needs at least one equality",
                ));
            }
            let start = self
                .env
                .expr(&self.env.parse(lines.remove(0))?, Hint::Other)?;
            let mut steps = Tokens::new();
            for line in lines {
                let (next, reason) = split_reason(line);
                let e = self.env.parse(next)?;
                let t = self.env.expr(&e, Hint::Other)?;
                let r = self.reason(reason)?;
                steps.extend(quote_spanned!(e.span()=> __alaya_line.step(#t,#r)?;));
            }
            return Ok(
                quote_spanned!(span=> __alaya_ctx.calc(#start,|__alaya_line| {#steps Ok(())})?;),
            );
        }
        let mut ts = m.tokens.clone().into_iter();
        let id = if m.path.is_ident("have") {
            let Some(TokenTree::Ident(id)) = ts.next() else {
                return Err(Error::new_spanned(m, "expected a fact name"));
            };
            if !matches!(ts.next(),Some(TokenTree::Punct(p)) if p.as_char()==':') {
                return Err(Error::new_spanned(
                    m,
                    "expected have! { name: proposition by reason }",
                ));
            }
            if self.env.vars.contains_key(&id.to_string()) {
                return Err(Error::new_spanned(
                    id,
                    "a fact cannot shadow a mathematical variable",
                ));
            }
            Some(id)
        } else {
            None
        };
        let (statement, why) = split_reason(ts.collect());
        let e = self.env.expr(&self.env.parse(statement)?, Hint::Prop)?;
        let proof = self.reason(why)?;
        if let Some(x) = id {
            Ok(quote_spanned!(span=>let #x=__alaya_ctx.have(stringify!(#x),#e,#proof)?;))
        } else if m.path.is_ident("assert") {
            Ok(quote_spanned!(span=> __alaya_ctx.have("assertion",#e,#proof)?;))
        } else if m.path.is_ident("show") {
            Ok(quote_spanned!(span=> __alaya_ctx.show(#e,#proof)?;))
        } else {
            Err(Error::new_spanned(m, "unsupported proof command"))
        }
    }
}

fn dotted(path: &syn::Path) -> String {
    path.segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join(".")
}

fn split_reason(ts: Tokens) -> (Tokens, Tokens) {
    let mut body = Tokens::new();
    let mut it = ts.into_iter().peekable();
    while it
        .peek()
        .is_some_and(|x| !matches!(x,TokenTree::Ident(id) if id=="by" || id=="using"))
    {
        body.extend([it.next().unwrap()]);
    }
    (body, it.collect())
}

fn reason_ref(e: &Expr) -> Result<Tokens> {
    let span = e.span();
    match e {
        Expr::Path(p) if p.path.get_ident().is_some() => {
            Ok(quote_spanned!(span=>::alaya::Rule::from(#p)))
        }
        Expr::Path(p) => {
            let name = dotted(&p.path);
            Ok(quote_spanned!(span=>::alaya::Rule::named(#name)))
        }
        Expr::Call(c)
            if matches!(&*c.func,Expr::Path(p) if p.path.is_ident("rev")) && c.args.len() == 1 =>
        {
            let r = reason_ref(&c.args[0])?;
            Ok(quote_spanned!(span=>::alaya::rev(#r)))
        }
        _ => Err(Error::new_spanned(
            e,
            "expected a local fact, a qualified theorem or rev(rule)",
        )),
    }
}
