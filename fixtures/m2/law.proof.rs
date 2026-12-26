#[svr_proof::module]
pub mod quoted{
    proof!( "simplification::eval_simplify/Const/post" , {
        let p0 = rule( "Expr.simplify_const" ) ;
        let p1 = specialize( p0 , x1 ) ;
        let p2 = rewrite( p1 , forward , [ function , argument , function , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( ( symbol!( "Expr.const" ) )( x1 ) ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.const" ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.const" ) )( x1 ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.const" ) )( x1 ) ) )( x0 ) ) ) ;
        let p3 = rule( "Expr.eval_const" ) ;
        let p4 = specialize( p3 , x1 , x0 ) ;
        let p5 = rewrite( p4 , forward , [ function , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.const" ) )( x1 ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.const" ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( x1 ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.const" ) )( x1 ) ) )( x0 ) ) ) ;
        let p6 = rule( "Expr.eval_const" ) ;
        let p7 = specialize( p6 , x1 , x0 ) ;
        let p8 = rewrite( p7 , forward , [ argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( x1 ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.const" ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( x1 ) )( x1 ) ) ;
        let p9 = Eq::trans( p5 , p8 ) ;
        let p10 = Eq::trans( p2 , p9 ) ;
        let p11 = Eq::refl( x1 ) ;
        let p12 = transport( p10 , p11 ) ;
        p12 });
    proof!( "simplification::eval_simplify/Var/post" , {
        let p0 = rule( "Expr.simplify_var" ) ;
        let p1 = specialize( p0 , x1 ) ;
        let p2 = rewrite( p1 , forward , [ function , argument , function , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( ( symbol!( "Expr.var" ) )( x1 ) ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.var" ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.var" ) )( x1 ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.var" ) )( x1 ) ) )( x0 ) ) ) ;
        let p3 = rule( "Expr.eval_var" ) ;
        let p4 = specialize( p3 , x1 , x0 ) ;
        let p5 = rewrite( p4 , forward , [ function , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.var" ) )( x1 ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.var" ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( x0 )( x1 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.var" ) )( x1 ) ) )( x0 ) ) ) ;
        let p6 = rule( "Expr.eval_var" ) ;
        let p7 = specialize( p6 , x1 , x0 ) ;
        let p8 = rewrite( p7 , forward , [ argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( x0 )( x1 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.var" ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( x0 )( x1 ) ) )( ( x0 )( x1 ) ) ) ;
        let p9 = Eq::trans( p5 , p8 ) ;
        let p10 = Eq::trans( p2 , p9 ) ;
        let p11 = Eq::refl( ( x0 )( x1 ) ) ;
        let p12 = transport( p10 , p11 ) ;
        p12 });
    proof!( "simplification::eval_simplify/Add/next/next/next/post" , {
        let p0 = premise( 2 ) ;
        let p1 = premise( 1 ) ;
        let p2 = premise( 0 ) ;
        let p3 = rule( "Expr.simplify_add" ) ;
        let p4 = specialize( p3 , x2 , x1 ) ;
        let p5 = rewrite( p4 , forward , [ function , argument , function , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( ( ( symbol!( "Expr.add" ) )( x2 ) )( x1 ) ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.add" ) )( x2 ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.smartAdd" ) )( ( symbol!( "Expr.simplify" ) )( x2 ) ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.add" ) )( x2 ) )( x1 ) ) )( x0 ) ) ) ;
        let p6 = rewrite( p2 , forward , [ function , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.smartAdd" ) )( ( symbol!( "Expr.simplify" ) )( x2 ) ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.add" ) )( x2 ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.add" ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x2 ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.add" ) )( x2 ) )( x1 ) ) )( x0 ) ) ) ;
        let p7 = rewrite( p0 , forward , [ function , argument , function , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.add" ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x2 ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.add" ) )( x2 ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.add" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.add" ) )( x2 ) )( x1 ) ) )( x0 ) ) ) ;
        let p8 = rewrite( p1 , forward , [ function , argument , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.add" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.add" ) )( x2 ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.add" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( x1 ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.add" ) )( x2 ) )( x1 ) ) )( x0 ) ) ) ;
        let p9 = rule( "Expr.eval_add" ) ;
        let p10 = specialize( p9 , x2 , x1 , x0 ) ;
        let p11 = rewrite( p10 , forward , [ argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.add" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( x1 ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.add" ) )( x2 ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.add" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( x1 ) )( x0 ) ) ) )( ( ( symbol!( "Int.add" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( x1 ) )( x0 ) ) ) ) ;
        let p12 = Eq::trans( p5 , p6 ) ;
        let p13 = Eq::trans( p8 , p11 ) ;
        let p14 = Eq::trans( p7 , p13 ) ;
        let p15 = Eq::trans( p12 , p14 ) ;
        let p16 = Eq::refl( ( ( symbol!( "Int.add" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( x1 ) )( x0 ) ) ) ;
        let p17 = transport( p15 , p16 ) ;
        p17 });
    proof!( "simplification::eval_simplify/Mul/next/next/post" , {
        let p0 = premise( 1 ) ;
        let p1 = premise( 0 ) ;
        let p2 = rule( "Expr.simplify_mul" ) ;
        let p3 = specialize( p2 , x2 , x1 ) ;
        let p4 = rewrite( p3 , forward , [ function , argument , function , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( ( ( symbol!( "Expr.mul" ) )( x2 ) )( x1 ) ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.mul" ) )( x2 ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.mul" ) )( ( symbol!( "Expr.simplify" ) )( x2 ) ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.mul" ) )( x2 ) )( x1 ) ) )( x0 ) ) ) ;
        let p5 = rule( "Expr.eval_mul" ) ;
        let p6 = specialize( p5 , ( symbol!( "Expr.simplify" ) )( x2 ) , ( symbol!( "Expr.simplify" ) )( x1 ) , x0 ) ;
        let p7 = rewrite( p6 , forward , [ function , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.mul" ) )( ( symbol!( "Expr.simplify" ) )( x2 ) ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.mul" ) )( x2 ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.mul" ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x2 ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.mul" ) )( x2 ) )( x1 ) ) )( x0 ) ) ) ;
        let p8 = rewrite( p0 , forward , [ function , argument , function , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.mul" ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x2 ) ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.mul" ) )( x2 ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.mul" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.mul" ) )( x2 ) )( x1 ) ) )( x0 ) ) ) ;
        let p9 = rewrite( p1 , forward , [ function , argument , argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.mul" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( ( symbol!( "Expr.simplify" ) )( x1 ) ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.mul" ) )( x2 ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.mul" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( x1 ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.mul" ) )( x2 ) )( x1 ) ) )( x0 ) ) ) ;
        let p10 = rule( "Expr.eval_mul" ) ;
        let p11 = specialize( p10 , x2 , x1 , x0 ) ;
        let p12 = rewrite( p11 , forward , [ argument ] , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.mul" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( x1 ) )( x0 ) ) ) )( ( ( symbol!( "Expr.eval" ) )( ( ( symbol!( "Expr.mul" ) )( x2 ) )( x1 ) ) )( x0 ) ) , ( ( symbol!( "Eq" , type_symbol!( "Int" ) ) )( ( ( symbol!( "Int.mul" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( x1 ) )( x0 ) ) ) )( ( ( symbol!( "Int.mul" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( x1 ) )( x0 ) ) ) ) ;
        let p13 = Eq::trans( p4 , p7 ) ;
        let p14 = Eq::trans( p9 , p12 ) ;
        let p15 = Eq::trans( p8 , p14 ) ;
        let p16 = Eq::trans( p13 , p15 ) ;
        let p17 = Eq::refl( ( ( symbol!( "Int.mul" ) )( ( ( symbol!( "Expr.eval" ) )( x2 ) )( x0 ) ) )( ( ( symbol!( "Expr.eval" ) )( x1 ) )( x0 ) ) ) ;
        let p18 = transport( p16 , p17 ) ;
        p18 });
    }
