//! Compare the information supplied by the author under a fixed statement,
//! set of permitted rules and verifier library. The induction principles,
//! helper lemmas and routine base cases can be shared across styles.
mod expressions;
mod lists;
pub use lists::composition_tactic;

use crate::{arithmetic, collections, expressions as model, lists as assoc, surface};
use alaya::{Catalog, Certificate, Claim, ProofResult, Result, Tactic, Ty, call, eq, int, prove};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    Calculation,
    Declarative,
    Program,
}
use Style::*;

pub const STYLES: [&str; 4] = ["tactic", "calculation", "declarative", "program"];

pub struct Row {
    pub name: &'static str,
    pub claim: Claim,
    pub proofs: [Certificate; 4],
}

fn compare(
    db: &Catalog,
    name: &'static str,
    (claim, tactic): (Claim, Certificate),
    proof: impl Fn(Style, &mut Tactic) -> ProofResult<()>,
) -> Result<Row> {
    let run = |style| prove(db, &claim, |p| proof(style, p));
    let proofs = [tactic, run(Calculation)?, run(Declarative)?, run(Program)?];
    Ok(Row {
        name,
        claim,
        proofs,
    })
}

fn even(style: Style, p: &mut alaya::Tactic) -> ProofResult<()> {
    let n = p.intro_named("n")?;
    let double = || call("Int.mul", [int(2), n.into()]);
    match style {
        Calculation => {
            p.witness(n)?;
            p.calc(double(), |line| line.to(double()))
        }
        Declarative => {
            let same = p.have("same", eq(double(), double()), |p| p.refl())?;
            p.witness(n)?;
            p.exact(same)
        }
        Program => {
            p.witness(n)?;
            p.auto()
        }
    }
}

pub fn rows() -> Result<Vec<Row>> {
    let db = &Catalog::standard();
    let expr = &model::catalog();
    let map_claim = Claim::from(surface::map_comp()?).using(&[
        "List.induction",
        "List.map_nil",
        "List.map_cons",
    ]);
    let reverse_append = collections::reverse_append()?;
    let arithmetic = arithmetic::double_even(Ty::int());
    let even_proof = arithmetic::prove_even(&arithmetic)?;
    let assoc = assoc::induction_claim();
    let assoc_proof = prove(db, &assoc, assoc::tactic)?;
    let composition = prove(db, &map_claim, lists::composition_tactic)?;
    Ok(vec![
        compare(db, "double_is_even", (arithmetic, even_proof), even)?,
        compare(
            db,
            "append_assoc",
            (assoc, assoc_proof),
            |style, p| match style {
                Calculation => assoc::calculation(p),
                Declarative => assoc::declarative(p),
                Program => assoc::program(p),
            },
        )?,
        compare(
            db,
            "map_comp",
            (map_claim, composition),
            |style, p| match style {
                Program => lists::composition_program(p),
                _ => lists::composition(style, p),
            },
        )?,
        compare(
            db,
            "reverse_reverse",
            collections::involution(db)?,
            |style, p| lists::involution(style, p, &reverse_append),
        )?,
        compare(
            db,
            "filter_length_le",
            collections::filter_bound(db)?,
            lists::filter,
        )?,
        compare(
            expr,
            "simplify_sound",
            model::simplification()?,
            expressions::simplify,
        )?,
        compare(
            expr,
            "eval_subst",
            model::substitution()?,
            expressions::substitute,
        )?,
    ])
}
