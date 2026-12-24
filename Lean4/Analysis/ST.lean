import Mathlib.Tactic

namespace CHAPTER3

/-!
# Set Theory

- Which collections of objects are sets?
- Which sets are equal to other sets?
- How to define operations on sets, i.e. ∪ and ∩
-/

universe u v

class SetTheory where
  Set : Type u
  Object : Type v
  mem : Object → Set → Prop
  set_to_object : Set ↪ Object
  extensionality X Y : (∀ x, mem x X ↔ mem x Y) → X = Y
  emptyset : Set
  emptyset_mem x : ¬ mem x emptyset
  singleton : Object → Set
  singleton_axiom x y : mem x (singleton y) ↔ x = y
  union_pair : Set → Set → Set
  union_pair_axiom X Y x : mem x (union_pair X Y) ↔ (mem x X ∨ mem x Y)

variable [SetTheory]

/--
**Definition** ({lean}`SetTheory.objects_mem_sets`).
Define a set {lit}`A` to be any unordered collection of objects.
-/
instance SetTheory.objects_mem_sets :
  Membership SetTheory.Object SetTheory.Set where
  mem X x := SetTheory.mem x X

example (X : SetTheory.Set) (x : SetTheory.Object) :
  x ∈ X ↔ SetTheory.mem x X := by rfl

/--
**Axiom** ({lean}`SetTheory.sets_are_objects`).
If {lit}`A` is a Set, then {lit}`A` is also an object.
-/
instance SetTheory.sets_are_objects :
  Coe SetTheory.Set SetTheory.Object where
  coe X := SetTheory.set_to_object X

example (X : SetTheory.Set) :
  (X : SetTheory.Object) = SetTheory.set_to_object X := by rfl

theorem SetTheory.Set.coe_eq {X Y : SetTheory.Set}
  (h : (X : SetTheory.Object) = (Y : SetTheory.Object)) : X = Y :=
  SetTheory.set_to_object.inj' h

theorem SetTheory.Set.coe_eq_iff {X Y : SetTheory.Set} :
  (X : SetTheory.Object) = (Y : SetTheory.Object) ↔ X = Y := by
  apply Iff.intro
  . exact SetTheory.Set.coe_eq
  . intro h
    rw [h]

/--
**Axiom** ({lean}`SetTheory.Set.ext`).
Two sets {lit}`A = B` if and only if {lit}`x ∈ A ↔ x ∈ B`.
-/
theorem SetTheory.Set.ext {X Y : Set} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  SetTheory.extensionality _ _ h

instance SetTheory.Set.instEmpty : EmptyCollection Set where
  emptyCollection := SetTheory.emptyset

example : ∅ = SetTheory.emptyset := rfl

/--
**Axiom** ({lean}`SetTheory.Set.not_mem_empty`).
There exists an empty {lit}`∅` which contains no elements.
-/
theorem SetTheory.Set.not_mem_empty : ∀ x, x ∉ (∅ : SetTheory.Set) :=
  SetTheory.emptyset_mem

theorem SetTheory.Set.eq_empty_iff_forall_notMem {X : SetTheory.Set} : X = ∅ ↔ (∀ x, x ∉ X) := by
  apply Iff.intro
  . intro h
    rw [h]
    exact SetTheory.Set.not_mem_empty
  . intro h
    have h₁ : ∀ x, x ∉ (∅ : SetTheory.Set) := SetTheory.Set.not_mem_empty
    have h₂ : ∀ x, x ∈ X ↔ x ∈ (∅ : SetTheory.Set) := by
      intro x
      tauto
    exact SetTheory.Set.ext h₂

theorem SetTheory.Set.empty_unique : ∃! (X : SetTheory.Set), ∀ x, x ∉ X := by
  apply ExistsUnique.intro ∅
  . exact SetTheory.Set.not_mem_empty
  . intro X h
    rw [← SetTheory.Set.eq_empty_iff_forall_notMem] at h
    exact h

/--
**Lemma** ({lean}`SetTheory.Set.nonempty_def`).
Let {lit}`A` be a non-empty set.
Then there exists an object {lit}`x ∈ A`.

_Proof_.

Suppose for contradiction that {lit}`∀ x, x ∉ A`.

By Axiom ({lean}`SetTheory.Set.eq_empty_iff_forall_notMem`),
{lit}`A = ∅`.

Contradiction.

Thus there exists an object {lit}`x ∈ A`.
-/
lemma SetTheory.Set.nonempty_def {X : SetTheory.Set} {h : X ≠ ∅} : ∃ x, x ∈ X := by
  by_contra h'
  rw [not_exists] at h'
  rw [← SetTheory.Set.eq_empty_iff_forall_notMem] at h'
  contradiction

/--
**Proposition** ({lean}`SetTheory.Set.nonempty_of_inhabited`).
Let {lit}`A` be a set.
If there exists an object {lit}`x ∈ A`,
then {lit}`A ≠ ∅`.

_Proof_.

Suppose for contradiction that {lit}`A = ∅`.

By Axiom ({lean}`SetTheory.Set.instEmpty`),
{lit}`∀ x, x ∉ A`.

Contradiction.

Thus {lit}`A ≠ ∅`.
-/
theorem SetTheory.Set.nonempty_of_inhabited {X : SetTheory.Set} {x : Object} (h : x ∈ X) : X ≠ ∅ := by
  by_contra h'
  subst X
  have : x ∉ (∅ : SetTheory.Set) := SetTheory.Set.not_mem_empty _
  contradiction

/--
{lit}`{x}` notation for a single element set.
-/
instance SetTheory.Set.instSingleton : Singleton SetTheory.Object SetTheory.Set where
  singleton := SetTheory.singleton

example (x : SetTheory.Object) : {x} = SetTheory.singleton x := rfl

/--
**Axiom** ({lean}`SetTheory.Set.mem_singleton`).
If {lit}`a` is an object,
then there exists a set {lit}`{a}`.
-/
theorem SetTheory.Set.mem_singleton (x a : SetTheory.Object) :
  x ∈ ({a} : SetTheory.Set) ↔ x = a :=
  SetTheory.singleton_axiom _ _

/--
{lit}`X ∪ Y` notation for a union of two sets.
-/
instance SetTheory.Set.instUnion : Union SetTheory.Set where
  union := SetTheory.union_pair

example (X Y : SetTheory.Set) : X ∪ Y = SetTheory.union_pair X Y := rfl

/--
**Axiom** ({lean}`SetTheory.Set.mem_union`).
Let {lit}`A, B` be sets.
Then there exists a set {lit}`A ∪ B` such that
Then {lit}`x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B`.
-/
theorem SetTheory.Set.mem_union (x : SetTheory.Object) (X Y : SetTheory.Set) :
  x ∈ (X ∪ Y) ↔ (x ∈ X ∨ x ∈ Y) :=
  SetTheory.union_pair_axiom _ _ _

instance SetTheory.Set.instInsert : Insert SetTheory.Object SetTheory.Set where
  insert x X := {x} ∪ X

theorem SetTheory.Set.mem_insert (a b : Object) (X : Set) :
  a ∈ insert b X ↔ a = b ∨ a ∈ X := by
  simp only [insert]
  rw [SetTheory.Set.mem_union, SetTheory.Set.mem_singleton]

/--
**Axiom** ({lean}`SetTheory.Set.pair_eq`).
If {lit}`a, b` are objects,
then there exists a set {lit}`{a, b}`.
-/
theorem SetTheory.Set.pair_eq (a b : Object) : ({a, b} : SetTheory.Set) = {a} ∪ {b} := by rfl

theorem SetTheory.Set.mem_pair (x a b : Object) :
  x ∈ ({a,b} : Set) ↔ (x = a ∨ x = b) := by
  rw [SetTheory.Set.pair_eq, SetTheory.Set.mem_union]
  simp only [SetTheory.Set.mem_singleton]

theorem SetTheory.Set.mem_triple (x a b c : Object) :
  x ∈ ({a, b, c} : Set) ↔ (x = a ∨ x = b ∨ x = c) := by
  simp only [insert, SetTheory.Set.mem_union, SetTheory.Set.mem_singleton]

theorem SetTheory.Set.singleton_uniq (a : Object) : ∃! (X : Set), ∀ x, x ∈ X ↔ x = a := by
  apply ExistsUnique.intro {a}
  . intro x
    exact SetTheory.Set.mem_singleton _ _
  . intro X h
    apply SetTheory.Set.ext
    simp only [SetTheory.Set.mem_singleton]
    exact h

theorem SetTheory.Set.pair_uniq (a b : Object) : ∃! (X : Set), ∀ x, x ∈ X ↔ x = a ∨ x = b := by
  apply ExistsUnique.intro {a, b}
  . intro x
    exact SetTheory.Set.mem_pair _ _ _
  . intro X h
    apply SetTheory.Set.ext
    simp only [SetTheory.Set.mem_pair]
    exact h

end CHAPTER3
