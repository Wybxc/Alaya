#[svr_proof::module]
pub mod quoted{
    proof!( "simplification::eval_simplify/Const/post" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = rule( "Expr.simplify_const" ) ;
        let p2 = specialize( p1 , x1 ) ;
        let p3 = Eq::congr( p0 , p2 ) ;
        let p4 = Eq::refl( x0 ) ;
        let p5 = Eq::congr( p3 , p4 ) ;
        p5 });
    proof!( "simplification::eval_simplify/Var/post" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = rule( "Expr.simplify_var" ) ;
        let p2 = specialize( p1 , x1 ) ;
        let p3 = Eq::congr( p0 , p2 ) ;
        let p4 = Eq::refl( x0 ) ;
        let p5 = Eq::congr( p3 , p4 ) ;
        p5 });
    proof!( "simplification::eval_simplify/Add/next/next/§block_15_17/§block_21_37/next/post" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "simplification::eval_simplify/Add/next/next/§block_15_17/next/§block_21_60/next/post" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "simplification::eval_simplify/Add/next/next/§block_15_17/next/next/line0" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = rule( "Expr.simplify_add" ) ;
        let p2 = specialize( p1 , x2 , x1 ) ;
        let p3 = Eq::congr( p0 , p2 ) ;
        let p4 = Eq::refl( x0 ) ;
        let p5 = Eq::congr( p3 , p4 ) ;
        p5 });
    proof!( "simplification::eval_simplify/Add/next/next/§block_15_17/next/next/line1" , {
        let p0 = rule( "Expr.eval_smartAdd" ) ;
        let p1 = specialize( p0 , ( symbol!( "Expr.simplify" ) )( x2 ) , ( symbol!( "Expr.simplify" ) )( x1 ) , x0 ) ;
        p1 });
    proof!( "simplification::eval_simplify/Add/next/next/§block_15_17/next/next/line2" , {
        let p0 = Eq::refl( symbol!( "Int.add" ) ) ;
        let p1 = premise( 1 ) ;
        let p2 = Eq::congr( p0 , p1 ) ;
        let p3 = premise( 0 ) ;
        let p4 = Eq::congr( p2 , p3 ) ;
        p4 });
    proof!( "simplification::eval_simplify/Add/next/next/§block_15_17/next/next/line3" , {
        let p0 = rule( "Expr.eval_add" ) ;
        let p1 = specialize( p0 , x2 , x1 , x0 ) ;
        let p2 = Eq::symm( p1 ) ;
        p2 });
    proof!( "simplification::eval_simplify/Add/next/next/next/post" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "simplification::eval_simplify/Mul/next/next/§block_28_17/§block_34_37/next/post" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "simplification::eval_simplify/Mul/next/next/§block_28_17/next/§block_34_60/next/post" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "simplification::eval_simplify/Mul/next/next/§block_28_17/next/next/line0" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = rule( "Expr.simplify_mul" ) ;
        let p2 = specialize( p1 , x2 , x1 ) ;
        let p3 = Eq::congr( p0 , p2 ) ;
        let p4 = Eq::refl( x0 ) ;
        let p5 = Eq::congr( p3 , p4 ) ;
        p5 });
    proof!( "simplification::eval_simplify/Mul/next/next/§block_28_17/next/next/line1" , {
        let p0 = rule( "Expr.eval_mul" ) ;
        let p1 = specialize( p0 , ( symbol!( "Expr.simplify" ) )( x2 ) , ( symbol!( "Expr.simplify" ) )( x1 ) , x0 ) ;
        p1 });
    proof!( "simplification::eval_simplify/Mul/next/next/§block_28_17/next/next/line2" , {
        let p0 = Eq::refl( symbol!( "Int.mul" ) ) ;
        let p1 = premise( 1 ) ;
        let p2 = Eq::congr( p0 , p1 ) ;
        let p3 = premise( 0 ) ;
        let p4 = Eq::congr( p2 , p3 ) ;
        p4 });
    proof!( "simplification::eval_simplify/Mul/next/next/§block_28_17/next/next/line3" , {
        let p0 = rule( "Expr.eval_mul" ) ;
        let p1 = specialize( p0 , x2 , x1 , x0 ) ;
        let p2 = Eq::symm( p1 ) ;
        p2 });
    proof!( "simplification::eval_simplify/Mul/next/next/next/post" , {
        let p0 = premise( 0 ) ;
        p0 });
    }
