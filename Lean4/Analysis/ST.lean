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
  Set                   : Type u
  Object                : Type v
  mem                   : Object → Set → Prop
  set_to_object         : Set ↪ Object
  extensionality X Y    : (∀ x, mem x X ↔ mem x Y) → X = Y
  emptyset              : Set
  emptyset_mem x        : ¬ mem x emptyset
  singleton             : Object → Set
  singleton_axiom x y   : mem x (singleton y) ↔ x = y
  union_pair            : Set → Set → Set
  union_pair_axiom X Y x: mem x (union_pair X Y) ↔ (mem x X ∨ mem x Y)

variable [SetTheory]

/--
**Definition** ({lean}`SetTheory.objects_mem_sets`).
A set is any unordered collection of objects.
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

theorem SetTheory.Set.ext_iff {X Y : Set} : (∀ x, x ∈ X ↔ x ∈ Y) ↔ X = Y := by
  apply Iff.intro
  . exact SetTheory.Set.ext
  . intro h x
    rw [h]

/-- {lit}`∅` notation for {lean}`SetTheory.emptyset`.-/
instance SetTheory.Set.instEmpty : EmptyCollection SetTheory.Set where
  emptyCollection := SetTheory.emptyset

example : ∅ = SetTheory.emptyset := by rfl

/--
**Axiom** ({lean}`SetTheory.Set.not_mem_empty`).
There exists an empty set {lit}`∅` which contains no elements.
-/
theorem SetTheory.Set.not_mem_empty : ∀ x, x ∉ (∅ : SetTheory.Set) :=
  SetTheory.emptyset_mem

theorem SetTheory.Set.eq_empty_iff_forall_notMem {X : SetTheory.Set} :
  X = ∅ ↔ (∀ x, x ∉ X) := by
  apply Iff.intro
  . intro h
    rw [h]
    exact SetTheory.Set.not_mem_empty
  . intro h
    apply SetTheory.Set.ext
    intro x
    rw [← not_iff_not]
    have : ∀ x, x ∉ ∅ := SetTheory.Set.not_mem_empty
    tauto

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
  by_contra! h'
  rw [← SetTheory.Set.eq_empty_iff_forall_notMem] at h'
  contradiction

/--
**Proposition** ({lean}`SetTheory.Set.nonempty_of_inhabited`).
Let {lit}`A` be a set.
If there exists an object {lit}`x ∈ A`,
then {lit}`A ≠ ∅`.

_Proof_.

By contrapose,
prove {lit}`A = ∅ → ∀ x, x ∉ A`.

By Axiom ({lean}`SetTheory.Set.eq_empty_iff_forall_notMem`),
{lit}`A = ∅ → ∀ x, x ∉ A`.
-/
theorem SetTheory.Set.nonempty_of_inhabited {X : SetTheory.Set} {x : Object} (h : x ∈ X) : X ≠ ∅ := by
  contrapose h
  rw [SetTheory.Set.eq_empty_iff_forall_notMem] at h
  exact h x

/-- {lit}`{x}` notation for a single element set. -/
instance SetTheory.Set.instSingleton : Singleton SetTheory.Object SetTheory.Set where
  singleton := SetTheory.singleton

example (x : SetTheory.Object) : {x} = SetTheory.singleton x := rfl

/--
**Axiom** ({lean}`SetTheory.Set.mem_singleton`).
Let {lit}`a` be an object.
Then there exists a singleton set {lit}`{a}` such that
{lit}`y ∈ {a}` if and only if {lit}`y = a`.
-/
theorem SetTheory.Set.mem_singleton (x a : SetTheory.Object) :
  x ∈ ({a} : SetTheory.Set) ↔ x = a :=
  SetTheory.singleton_axiom x a

/-- {lit}`X ∪ Y` notation for a union of two sets. -/
instance SetTheory.Set.instUnion : Union SetTheory.Set where
  union := SetTheory.union_pair

example (X Y : SetTheory.Set) : X ∪ Y = SetTheory.union_pair X Y := by rfl

/--
**Axiom** ({lean}`SetTheory.Set.mem_union`).
Let {lit}`A, B` be sets.
Then there exists a union set {lit}`A ∪ B` such that
{lit}`x ∈ (A ∪ B) ↔ (x ∈ A ∨ x ∈ B)`.
-/
theorem SetTheory.Set.mem_union (x : SetTheory.Object) (X Y : SetTheory.Set) :
  x ∈ (X ∪ Y) ↔ (x ∈ X ∨ x ∈ Y) :=
  SetTheory.union_pair_axiom _ _ _

/-- {lit}`{a, b}` notation for {lit}`insert a {b}`. -/
instance SetTheory.Set.instInsert : Insert SetTheory.Object SetTheory.Set where
  insert x X := {x} ∪ X

theorem SetTheory.Set.mem_insert (a b : Object) (X : SetTheory.Set) :
  a ∈ insert b X ↔ a = b ∨ a ∈ X := by
  simp only [insert]
  rw [SetTheory.Set.mem_union, SetTheory.Set.mem_singleton]

/--
**Axiom** ({lean}`SetTheory.Set.pair_eq`).
If {lit}`a, b` are objects,
then there exists a pair set {lit}`{a, b}` such that
{lit}`x ∈ {a, b} ↔ (x = a ∨ x = b)`.
-/
theorem SetTheory.Set.pair_eq (a b : SetTheory.Object) : ({a, b} : SetTheory.Set) = {a} ∪ {b} := by rfl

theorem SetTheory.Set.mem_pair (x a b : SetTheory.Object) :
  x ∈ ({a, b} : SetTheory.Set) ↔ (x = a ∨ x = b) := by
  rw [SetTheory.Set.pair_eq, SetTheory.Set.mem_union]
  simp only [SetTheory.Set.mem_singleton]

theorem SetTheory.Set.mem_triple (x a b c : SetTheory.Object) :
  x ∈ ({a, b, c} : SetTheory.Set) ↔ (x = a ∨ x = b ∨ x = c) := by
  simp only [insert, SetTheory.Set.mem_union, SetTheory.Set.mem_singleton]

/--
**Proposition** ({lean}`SetTheory.Set.singleton_uniq`).
Let {lit}`a` be an object.
Then there exists only one singleton set {lit}`X` for {lit}`a` such that
{lit}`x ∈ X ↔ x = a`.

_Proof_.

**Existence**:

Let {lit}`X = {a}`.

By Axiom ({lean}`SetTheory.Set.mem_singleton`),
{lit}`x ∈ {a} ↔ x = a`.

**Uniqueness**:

Let {lit}`x ∈ Y ↔ x = a`.

By Axiom ({lean}`SetTheory.Set.mem_singleton`),
{lit}`x ∈ {a} ↔ x = a`.

Then {lit}`x ∈ Y ↔ x ∈ {a}`.

By Axiom ({lean}`SetTheory.Set.ext`),
{lit}`Y = {a}`.
-/
theorem SetTheory.Set.singleton_uniq (a : SetTheory.Object) :
  ∃! (X : SetTheory.Set), ∀ x, x ∈ X ↔ x = a := by
  apply ExistsUnique.intro {a}
  . intro x
    exact SetTheory.Set.mem_singleton _ _
  . intro X h
    simp only [← SetTheory.Set.mem_singleton] at h -- {tactic}`simp_rw`
    exact SetTheory.Set.ext h

/--
**Proposition** ({lean}`SetTheory.Set.pair_uniq`).
Let {lit}`a, b` be objects.
Then there exists only one pair set formed by {lit}`a, b` such that
{lit}`x ∈ X ↔ x = a ∨ x = b`.

_Proof_.

**Existence**:

Let {lit}`X = {a, b}`.

By Axiom ({lean}`SetTheory.Set.mem_pair`),
{lit}`x ∈ {a, b} ↔ x = a ∨ x = b`.

**Uniqueness**:

Let {lit}`x ∈ Y ↔ x = a ∨ x = b`.

By Axiom ({lean}`SetTheory.Set.mem_pair`),
{lit}`x ∈ {a, b} ↔ x = a ∨ x = b`.

Then {lit}`x ∈ Y ↔ x ∈ {a, b}`.

By Axiom ({lean}`SetTheory.Set.ext`),
{lit}`Y = {a, b}`.
-/
theorem SetTheory.Set.pair_uniq (a b : SetTheory.Object) :
  ∃! (X : SetTheory.Set), ∀ x, x ∈ X ↔ x = a ∨ x = b := by
  apply ExistsUnique.intro {a, b}
  . intro x
    exact SetTheory.Set.mem_pair _ _ _
  . intro X h
    simp only [← SetTheory.Set.mem_pair] at h
    exact SetTheory.Set.ext h

/--
**Proposition** ({lean}`SetTheory.Set.pair_comm`).
Let {lit}`a, b` be objects.
Then {lit}`{a, b} = {b, a}`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext`),
{lit}`(x ∈ {a, b} ↔ x ∈ {b, a}) → {a, b} = {b, a}`.

Prove {lit}`x ∈ {a, b} ↔ x ∈ {b, a}`.

**Prove** {lit}`x ∈ {a, b} → x ∈ {b, a}`.

By Axiom ({lean}`SetTheory.Set.mem_pair`),
{lit}`x ∈ {a, b} → x = a ∨ x = b → x ∈ {b, a}`.

**Prove** {lit}`x ∈ {b, a} → x ∈ {a, b}`.

By Axiom ({lean}`SetTheory.Set.mem_pair`),
{lit}`x ∈ {b, a} → x = b ∨ x = a → x ∈ {a, b}`.
-/
theorem SetTheory.Set.pair_comm (a b : SetTheory.Object) :
  ({a,b} : SetTheory.Set) = {b, a} := by
  apply SetTheory.Set.ext
  intro x
  apply Iff.intro
  . intro h
    rw [SetTheory.Set.mem_pair, or_comm, ← SetTheory.Set.mem_pair] at h
    exact h
  . intro h
    rw [SetTheory.Set.mem_pair, or_comm, ← SetTheory.Set.mem_pair] at h
    exact h

/--
Proposition ({lean}`SetTheory.Set.pair_self`).
Let {lit}`a` be an object.
Then {lit}`{a, a} = {a}`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext`),
{lit}`(x ∈ {a, a} ↔ x ∈ {a}) → {a, a} = {a}`.

Prove {lit}`x ∈ {a, a} ↔ x ∈ {a}`.

**Prove** {lit}`x ∈ {a, a} → x ∈ {a}`.

By Axiom ({lean}`SetTheory.Set.mem_pair`) and Axiom ({lean}`SetTheory.Set.mem_singleton`),
{lit}`x ∈ {a, a} → x = a ∨ x = a → x ∈ {a}`.

**Prove** {lit}`x ∈ {a} → x ∈ {a, a}`.

By Axiom ({lean}`SetTheory.Set.mem_singleton`) and Axiom ({lean}`SetTheory.Set.mem_pair`),
{lit}`x ∈ {a} → x = a → x ∈ {a, a}`.
-/
theorem SetTheory.Set.pair_self (a : SetTheory.Object) : ({a , a} : SetTheory.Set) = {a} := by
  apply SetTheory.Set.ext
  intro x
  apply Iff.intro
  . intro h
    rw [SetTheory.Set.mem_pair, or_self, ← SetTheory.Set.mem_singleton] at h
    exact h
  . intro h
    rw [SetTheory.Set.mem_singleton, ← or_self (x = a), ← SetTheory.Set.mem_pair] at h
    exact h

/--
**Exercise** ({lean}`SetTheory.Set.pair_eq_pair`).
Let {lit}`a, b, c, d` be objects such that {lit}`{a, b} = {c, d}`.
Then at least one of {lit}`a = c ∧ b = d` and {lit}`a = d ∧ b = c` is true.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
{lit}`{a, b} = {c, d} → x ∈ {a, b} ↔ x ∈ {c, d}`.

By Axiom ({lean}`SetTheory.Set.mem_pair`),
{lit}`(x = a ∨ x = b) ↔ (x = c ∨ x = d)`.

Then
- {lit}`x = a → (a = c ∨ a = d)`
- {lit}`x = b → (b = c ∨ b = d)`
- {lit}`x = c → (c = a ∨ c = b)`
- {lit}`x = d → (d = a ∨ d = b)`
-/
theorem SetTheory.Set.pair_eq_pair {a b c d : SetTheory.Object} (h : ({a, b} : SetTheory.Set) = {c, d}) :
  (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [← SetTheory.Set.ext_iff] at h
  simp only [SetTheory.Set.mem_pair] at h
  have h₁ := h a
  have h₂ := h b
  have h₃ := h c
  have h₄ := h d
  simp at *
  tauto

end CHAPTER3
