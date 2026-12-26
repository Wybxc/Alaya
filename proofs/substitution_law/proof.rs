#[svr_proof::module]
pub mod quoted{
    proof!( "substitution::eval_with/Const/§block_12_25/line0" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = rule( "Expr.subst_const" ) ;
        let p2 = specialize( p1 , x2 , x3 ) ;
        let p3 = Eq::congr( p0 , p2 ) ;
        let p4 = Eq::refl( x1 ) ;
        let p5 = Eq::congr( p3 , p4 ) ;
        p5 });
    proof!( "substitution::eval_with/Const/§block_12_25/line1" , {
        let p0 = rule( "Expr.eval_const" ) ;
        let p1 = specialize( p0 , x3 , x1 ) ;
        p1 });
    proof!( "substitution::eval_with/Const/§block_12_25/line2" , {
        let p0 = rule( "Expr.eval_const" ) ;
        let p1 = specialize( p0 , x3 , x0 ) ;
        let p2 = Eq::symm( p1 ) ;
        p2 });
    proof!( "substitution::eval_with/Const/next/post" , {
        let p0 = premise( 1 ) ;
        p0 });
    proof!( "substitution::eval_with/Var/§block_17_23/line0" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = rule( "Expr.subst_var" ) ;
        let p2 = specialize( p1 , x2 , x3 ) ;
        let p3 = Eq::congr( p0 , p2 ) ;
        let p4 = Eq::refl( x1 ) ;
        let p5 = Eq::congr( p3 , p4 ) ;
        p5 });
    proof!( "substitution::eval_with/Var/§block_17_23/line1" , {
        let p0 = premise( 0 ) ;
        let p1 = specialize( p0 , x3 ) ;
        p1 });
    proof!( "substitution::eval_with/Var/§block_17_23/line2" , {
        let p0 = rule( "Expr.eval_var" ) ;
        let p1 = specialize( p0 , x3 , x0 ) ;
        let p2 = Eq::symm( p1 ) ;
        p2 });
    proof!( "substitution::eval_with/Var/next/post" , {
        let p0 = premise( 1 ) ;
        p0 });
    proof!( "substitution::eval_with/Add/next/next/§block_25_17/§block_31_29/pre0" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "substitution::eval_with/Add/next/next/§block_25_17/§block_31_29/next/post" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "substitution::eval_with/Add/next/next/§block_25_17/next/§block_32_29/pre0" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "substitution::eval_with/Add/next/next/§block_25_17/next/§block_32_29/next/post" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "substitution::eval_with/Add/next/next/§block_25_17/next/next/line0" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = rule( "Expr.subst_add" ) ;
        let p2 = specialize( p1 , x2 , x4 , x3 ) ;
        let p3 = Eq::congr( p0 , p2 ) ;
        let p4 = Eq::refl( x1 ) ;
        let p5 = Eq::congr( p3 , p4 ) ;
        p5 });
    proof!( "substitution::eval_with/Add/next/next/§block_25_17/next/next/line1" , {
        let p0 = rule( "Expr.eval_add" ) ;
        let p1 = specialize( p0 , ( ( symbol!( "Expr.subst" ) )( x2 ) )( x4 ) , ( ( symbol!( "Expr.subst" ) )( x2 ) )( x3 ) , x1 ) ;
        p1 });
    proof!( "substitution::eval_with/Add/next/next/§block_25_17/next/next/line2" , {
        let p0 = Eq::refl( symbol!( "Int.add" ) ) ;
        let p1 = premise( 2 ) ;
        let p2 = Eq::congr( p0 , p1 ) ;
        let p3 = premise( 1 ) ;
        let p4 = Eq::congr( p2 , p3 ) ;
        p4 });
    proof!( "substitution::eval_with/Add/next/next/§block_25_17/next/next/line3" , {
        let p0 = rule( "Expr.eval_add" ) ;
        let p1 = specialize( p0 , x4 , x3 , x0 ) ;
        let p2 = Eq::symm( p1 ) ;
        p2 });
    proof!( "substitution::eval_with/Add/next/next/next/post" , {
        let p0 = premise( 1 ) ;
        p0 });
    proof!( "substitution::eval_with/Mul/next/next/§block_40_17/§block_46_29/pre0" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "substitution::eval_with/Mul/next/next/§block_40_17/§block_46_29/next/post" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "substitution::eval_with/Mul/next/next/§block_40_17/next/§block_47_29/pre0" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "substitution::eval_with/Mul/next/next/§block_40_17/next/§block_47_29/next/post" , {
        let p0 = premise( 0 ) ;
        p0 });
    proof!( "substitution::eval_with/Mul/next/next/§block_40_17/next/next/line0" , {
        let p0 = Eq::refl( symbol!( "Expr.eval" ) ) ;
        let p1 = rule( "Expr.subst_mul" ) ;
        let p2 = specialize( p1 , x2 , x4 , x3 ) ;
        let p3 = Eq::congr( p0 , p2 ) ;
        let p4 = Eq::refl( x1 ) ;
        let p5 = Eq::congr( p3 , p4 ) ;
        p5 });
    proof!( "substitution::eval_with/Mul/next/next/§block_40_17/next/next/line1" , {
        let p0 = rule( "Expr.eval_mul" ) ;
        let p1 = specialize( p0 , ( ( symbol!( "Expr.subst" ) )( x2 ) )( x4 ) , ( ( symbol!( "Expr.subst" ) )( x2 ) )( x3 ) , x1 ) ;
        p1 });
    proof!( "substitution::eval_with/Mul/next/next/§block_40_17/next/next/line2" , {
        let p0 = Eq::refl( symbol!( "Int.mul" ) ) ;
        let p1 = premise( 2 ) ;
        let p2 = Eq::congr( p0 , p1 ) ;
        let p3 = premise( 1 ) ;
        let p4 = Eq::congr( p2 , p3 ) ;
        p4 });
    proof!( "substitution::eval_with/Mul/next/next/§block_40_17/next/next/line3" , {
        let p0 = rule( "Expr.eval_mul" ) ;
        let p1 = specialize( p0 , x4 , x3 , x0 ) ;
        let p2 = Eq::symm( p1 ) ;
        p2 });
    proof!( "substitution::eval_with/Mul/next/next/next/post" , {
        let p0 = premise( 1 ) ;
        p0 });
    proof!( "substitution::eval_subst/next/post" , {
        let s0 = arbitrary::< type_symbol!( "Nat" ) >() ;
        let p0 = rule( "substitution::eval_with" ) ;
        let p1 = specialize( p0 , x2 , x1 , x0 , | v0 : type_symbol!( "Nat" ) | ( ( symbol!( "Expr.eval" ) )( ( x1 )( v0 ) ) )( x0 ) ) ;
        let p2 = within( s0 , Eq::refl( ( ( symbol!( "Expr.eval" ) )( ( x1 )( s0 ) ) )( x0 ) ) ) ;
        let p3 = within( s0 , change( ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( x1 )( s0 ) ) )( x0 ) ) )( ( | v0 : type_symbol!( "Nat" ) | ( ( symbol!( "Expr.eval" ) )( ( x1 )( v0 ) ) )( x0 ) )( s0 ) ) , p2 , 4096 ) ) ;
        let p4 = intro( p3 ) ;
        let p5 = modus_ponens( p1 , p4 ) ;
        p5 });
    }
