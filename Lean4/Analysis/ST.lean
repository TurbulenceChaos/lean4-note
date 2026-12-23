import Mathlib.Tactic

namespace CHAPTER3

/-! # Set Theory -/

universe u v

class ST where
  Set : Type u
  Object : Type v
  mem : Object → Set → Prop
  set_to_object : Set ↪ Object

variable [ST]

/--
**Definition** ({lean}`ST.objects_mem_Sets`).
Define a Set {lit}`A` to be any unordered collection of objects.
-/
instance ST.objects_mem_Sets : Membership ST.Object ST.Set where
  mem X x := ST.mem x X

example (X : ST.Set) (x : ST.Object) : x ∈ X ↔ ST.mem x X := by rfl

/--
**Axiom** ({lean}`ST.Sets_are_objects`).
If {lit}`A` is a Set, then {lit}`A` is also an object.
-/
instance ST.Sets_are_objects : Coe ST.Set ST.Object where
  coe X := ST.set_to_object X

example (X : ST.Set) : (X : ST.Object) = ST.set_to_object X := rfl

theorem ST.Set.coe_eq {X Y : ST.Set} (h : (X : ST.Object) = (Y : ST.Object)) : X = Y :=
  ST.set_to_object.inj' h

theorem ST.Set.coe_eq_iff {X Y : ST.Set} : (X : ST.Object) = (Y : ST.Object) ↔ X = Y := by
  apply Iff.intro
  . exact ST.Set.coe_eq
  . intro h
    rw [h]

end CHAPTER3
