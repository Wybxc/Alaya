#[svr_proof::module]
pub mod quoted{
    proof!( "consumer_laws::three/next/assert" , {
        let p0 = premise( 0 ) ;
        let p1 = And::right( p0 ) ;
        let p2 = And::left( p1 ) ;
        p2 });
    proof!( "consumer_laws::three/next/next/assert" , {
        let p0 = premise( 0 ) ;
        let p1 = And::right( p0 ) ;
        let p2 = And::right( p1 ) ;
        p2 });
    proof!( "consumer_laws::three/next/next/next/next/assert" , {
        let p0 = premise( 0 ) ;
        let p1 = And::right( p0 ) ;
        let p2 = And::left( p1 ) ;
        p2 });
    proof!( "consumer_laws::three/next/next/next/next/next/assert" , {
        let p0 = premise( 0 ) ;
        let p1 = And::right( p0 ) ;
        let p2 = And::right( p1 ) ;
        p2 });
    proof!( "consumer_laws::three/next/next/next/next/next/next/assert" , {
        let p0 = rule( "limits::through" ) ;
        let p1 = specialize( p0 , x4 , x3 , x1 , x0 ) ;
        let p2 = premise( 8 ) ;
        let p3 = modus_ponens( p1 , p2 ) ;
        let p4 = premise( 7 ) ;
        let p5 = modus_ponens( p3 , p4 ) ;
        let p6 = premise( 1 ) ;
        let p7 = modus_ponens( p5 , p6 ) ;
        p7 });
    proof!( "consumer_laws::three/next/next/next/next/next/next/next/assert" , {
        let p0 = rule( "Int.le_trans" ) ;
        let p1 = specialize( p0 , x3 , x1 , x0 ) ;
        let p2 = premise( 8 ) ;
        let p3 = modus_ponens( p1 , p2 ) ;
        let p4 = premise( 2 ) ;
        let p5 = modus_ponens( p3 , p4 ) ;
        p5 });
    proof!( "consumer_laws::three/next/next/next/next/next/next/next/next/assert" , {
        let p0 = rule( "limits::through" ) ;
        let p1 = specialize( p0 , x3 , x2 , x0 , x0 ) ;
        let p2 = premise( 0 ) ;
        let p3 = modus_ponens( p1 , p2 ) ;
        let p4 = premise( 2 ) ;
        let p5 = modus_ponens( p3 , p4 ) ;
        let p6 = rule( "Int.le_refl" ) ;
        let p7 = specialize( p6 , x0 ) ;
        let p8 = modus_ponens( p5 , p7 ) ;
        p8 });
    proof!( "consumer_laws::three/next/next/next/next/next/next/next/next/next/return" , {
        let p0 = premise( 2 ) ;
        let p1 = premise( 0 ) ;
        let p2 = And::intro( p0 , p1 ) ;
        p2 });
    proof!( "consumer_laws::upper_pair/assert" , {
        let p0 = rule( "Int.le_refl" ) ;
        let p1 = specialize( p0 , x0 ) ;
        p1 });
    proof!( "consumer_laws::upper_pair/next/post" , {
        let p0 = rule( "limits::through" ) ;
        let p1 = specialize( p0 , x1 , x0 , x0 , x0 ) ;
        let p2 = premise( 1 ) ;
        let p3 = modus_ponens( p1 , p2 ) ;
        let p4 = premise( 0 ) ;
        let p5 = modus_ponens( p3 , p4 ) ;
        let p6 = premise( 0 ) ;
        let p7 = modus_ponens( p5 , p6 ) ;
        p7 });
    }
