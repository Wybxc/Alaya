import Alaya.Evidence.Expression

/-! Compatibility import. New code can use Alaya.Evidence directly. -/
namespace Svr.Evidence
export Alaya.Evidence (Parameter Binder Head Binding Expression resolve context elaborate)

namespace Parameter
export Alaya.Evidence.Parameter (arbitrary assume extension rec recOn casesOn)
end Parameter

namespace Binder
export Alaya.Evidence.Binder (mk name within parameter lower rec recOn casesOn)
end Binder

namespace Head
export Alaya.Evidence.Head (premise localFact rule lift introduce specialize modusPonens both
  left right witness eliminate refl symm trans congr funext rewrite transport change normalize
  unfold hole apply rec recOn casesOn)
end Head

namespace Binding
export Alaya.Evidence.Binding (mk name within head args lower rec recOn casesOn)
end Binding

namespace Expression
export Alaya.Evidence.Expression (mk binders lets result HoleFree header rec recOn casesOn)
end Expression
end Svr.Evidence
