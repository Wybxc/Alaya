use alaya::*;

#[test]
fn witness_search_respects_opacity() {
    let mut claim = alaya_examples::arithmetic::double_even(Ty::int());
    claim.definitions[0].transparency = Transparency::Opaque;
    let mut ctx = Tactic::new(&claim).unwrap();
    let n = ctx.intro().unwrap();
    let err = ctx.witness(n).unwrap_err();
    assert!(err.reason.contains("opaque"), "{err}");
    ctx.unfold("even").unwrap();
    ctx.exists(n).unwrap();
    ctx.refl().unwrap();
    ctx.finish().unwrap();
}
