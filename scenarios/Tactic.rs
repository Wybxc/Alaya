#[proof]
fn prove(goal: Goal, db: &Theorems) -> Certificate {
    let thm = db.lookup("List.append_assoc").unwrap();
    thm.instantiate([Ty::nat()]).apply_to(goal)
}
