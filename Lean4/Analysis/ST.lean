import Mathlib.Tactic

namespace CHAPTER3

/-! # Set Theory -/

universe u v

class ST where
  set: Type u
  obj: Type v
  mem: obj → set → Prop

variable [ST]

/--
**Definition** ({lean}`ST.objs_mem_sets`).
Define a set {lit}`A` to be any unordered collection of objects.
-/
instance ST.objs_mem_sets : Membership ST.obj ST.set where
  mem X x := ST.mem x X

end CHAPTER3
