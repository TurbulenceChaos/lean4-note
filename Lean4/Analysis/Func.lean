import Lean4.Analysis.ST
import Lean4.Analysis.Tools

namespace CHAPTER3

variable [SetTheory]

/-! # Functions -/

/--
**Definition** ({lean}`Function`).
Let {lit}`X, Y` be sets, {lit}`x ∈ X, y ∈ Y` be objects, and
{lit}`P(x, y)` be a property pertaining to {lit}`x, y` such that
there is exactly one {lit}`y` for which {lit}`P(x, y)` is true.
Define {lit}`f : X → Y` such that
{lit}`y = f(x) ↔ P(x, y) is true`.
-/
structure Function (X Y : SetTheory.Set) where
  mk ::
  P : X → Y → Prop
  unique : ∀ x : X, ∃! y : Y, P x y

noncomputable def Function.to_fn {X Y : SetTheory.Set} (f : Function X Y) : X → Y :=
  fun x => (f.unique x).choose

noncomputable instance Function.inst_coefn (X Y: SetTheory.Set) :
  CoeFun (Function X Y) (fun _ => (X → Y)) where
  coe := Function.to_fn

end CHAPTER3
