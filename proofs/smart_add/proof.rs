#[svr_proof::module]
pub mod quoted{
    proof!( "addition::value_sum/case0/§block_10_59/line0" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = premise( 0 ) ;
        let p2 = Eq::congr( p0 , p1 ) ;
        let p3 = Eq::refl( x0 ) ;
        let p4 = Eq::congr( p2 , p3 ) ;
        p4 });
    proof!( "addition::value_sum/case0/§block_10_59/line1" , {
        let p0 = rule( "Expr.eval_const" ) ;
        let p1 = specialize( p0 , ( symbol!( "Int.ofNat" ) )( symbol!( "Nat.zero" ) ) , x0 ) ;
        p1 });
    proof!( "addition::value_sum/case0/next/assert" , {
        let p0 = premise( 1 ) ;
        p0 });
    proof!( "addition::value_sum/case0/next/next/§block_14_13/line0" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = Eq::refl( ( symbol!( "Expr.smartAdd" ) )( x2 ) ) ;
        let p2 = premise( 1 ) ;
        let p3 = Eq::congr( p1 , p2 ) ;
        let p4 = Eq::congr( p0 , p3 ) ;
        let p5 = Eq::refl( x0 ) ;
        let p6 = Eq::congr( p4 , p5 ) ;
        p6 });
    proof!( "addition::value_sum/case0/next/next/§block_14_13/line1" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = rule( "Expr.drop_zero" ) ;
        let p2 = specialize( p1 , x2 ) ;
        let p3 = Eq::congr( p0 , p2 ) ;
        let p4 = Eq::refl( x0 ) ;
        let p5 = Eq::congr( p3 , p4 ) ;
        p5 });
    proof!( "addition::value_sum/case0/next/next/§block_14_13/line2" , {
        let p0 = rule( "Int.add_zero" ) ;
        let p1 = specialize( p0 , ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) ;
        let p2 = Eq::symm( p1 ) ;
        p2 });
    proof!( "addition::value_sum/case0/next/next/§block_14_13/line3" , {
        let p0 = Eq::refl( ( symbol!( "Int.add" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) ) ;
        let p1 = premise( 0 ) ;
        let p2 = Eq::symm( p1 ) ;
        let p3 = Eq::congr( p0 , p2 ) ;
        p3 });
    proof!( "addition::value_sum/case0/next/next/next/post" , {
        let p0 = premise( 2 ) ;
        p0 });
    proof!( "addition::value_sum/case1/§block_22_13/line0" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = rule( "Expr.keep_add" ) ;
        let p2 = specialize( p1 , x2 , x1 ) ;
        let p3 = premise( 0 ) ;
        let p4 = modus_ponens( p2 , p3 ) ;
        let p5 = Eq::congr( p0 , p4 ) ;
        let p6 = Eq::refl( x0 ) ;
        let p7 = Eq::congr( p5 , p6 ) ;
        p7 });
    proof!( "addition::value_sum/case1/§block_22_13/line1" , {
        let p0 = rule( "Expr.eval_add" ) ;
        let p1 = specialize( p0 , x2 , x1 , x0 ) ;
        p1 });
    proof!( "addition::value_sum/case1/next/post" , {
        let p0 = premise( 1 ) ;
        p0 });
    }
