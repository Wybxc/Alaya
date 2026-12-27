#[alaya::module]
pub mod trees {
    #[decreases(t)]
    pub fn mirror_twice<A>(t: Tree<A>) -> proof!(mirror(mirror(t)) == t) {
        match t {
            Leaf(_) => auto(),
            Node(l, r) => {
                let left = mirror_twice(l);
                let right = mirror_twice(r);
                auto()
            }
        }
    }

    #[decreases(t)]
    pub fn mirror_size<A>(t: Tree<A>) -> proof!(size(mirror(t)) == size(t)) {
        match t {
            Leaf(_) => auto(),
            Node(l, r) => {
                let left = mirror_size(l);
                let right = mirror_size(r);
                let swap = Nat::add_comm(size(r), size(l));
                auto()
            }
        }
    }
}
