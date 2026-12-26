#[svr_proof::module]
pub mod trees {
    #[theorem]
    #[decreases(t)]
    #[ensures(mirror(mirror(t)) == t)]
    pub fn mirror_twice<A>(t: Tree<A>) {
        match t {
            Leaf(_) => {}
            Node(l, r) => {
                mirror_twice(l);
                mirror_twice(r);
            }
        }
    }

    #[theorem]
    #[decreases(t)]
    #[ensures(size(mirror(t)) == size(t))]
    pub fn mirror_size<A>(t: Tree<A>) {
        match t {
            Leaf(_) => {}
            Node(l, r) => {
                mirror_size(l);
                mirror_size(r);
                Nat::add_comm(size(r), size(l));
            }
        }
    }
}
