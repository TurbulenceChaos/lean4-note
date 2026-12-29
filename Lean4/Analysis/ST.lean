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
  specify A (P : (Subtype (fun x => mem x A)) → Prop) : Set
  specification_axiom A (P : (Subtype (fun x => mem x A)) → Prop) :
    (∀ x, mem x (specify A P) → mem x A) ∧ (∀ x, mem x.val (specify A P) ↔ P x)
  replace A (P : (Subtype (fun x => mem x A)) → Object → Prop)
    (hP : ∀ x y y', P x y ∧ P x y' → y = y') : Set
  replacement_axiom A (P : (Subtype (fun x => mem x A)) → Object → Prop)
    (hP : ∀ x y y', P x y ∧ P x y' → y = y') : ∀ y, mem y (replace A P hP) ↔ ∃ x, P x y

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
theorem SetTheory.Set.nonempty_of_inhabited {X : SetTheory.Set} {x : Object}
  (h : x ∈ X) : X ≠ ∅ := by
  contrapose h
  rw [SetTheory.Set.eq_empty_iff_forall_notMem] at h
  exact h x

/-- {lit}`{x}` notation for a single element set. -/
instance SetTheory.Set.instSingleton :
  Singleton SetTheory.Object SetTheory.Set where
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
theorem SetTheory.Set.pair_eq (a b : SetTheory.Object) :
  ({a, b} : SetTheory.Set) = {a} ∪ {b} := by rfl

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

abbrev SetTheory.Set.empty : Set := ∅ -- abbrev for type alias and shorthand
abbrev SetTheory.Set.singleton_empty : Set := {(empty : Object)}
abbrev SetTheory.Set.pair_empty : Set := {(empty : Object), (singleton_empty: Object)}

/--
**Proposition** ({lean}`SetTheory.Set.emptyset_neq_singleton`).
Sets {lit}`∅, {∅}, {∅, {∅}}` are all distinct.

_Proof_.

**Prove** {lit}`∅ ≠ {∅}`.

By Axiom ({lean}`SetTheory.Set.mem_singleton`),
{lit}`∅ ∈ {∅}`.

By Proposition ({lean}`SetTheory.Set.nonempty_of_inhabited`),
{lit}`∅ ≠ {∅}`.

**Prove** {lit}`∅ ≠ {∅, {∅}}`.

By Axiom ({lean}`SetTheory.Set.mem_pair`),
{lit}`∅ ∈ {∅, {∅}}`.

By Proposition ({lean}`SetTheory.Set.nonempty_of_inhabited`),
{lit}`∅ ≠ {∅, {∅}}`.

**Prove** {lit}`{∅} ≠ {∅, {∅}}`.

Suppose for contradiction that {lit}`{∅} = {∅, {∅}}`.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
{lit}`x ∈ {∅} ↔ x ∈ {∅, {∅}}`.

By Axiom ({lean}`SetTheory.Set.mem_pair`),
{lit}`{∅} ∈ {∅, {∅}}`.

Then {lit}`{∅} ∈ {∅}`.

By Axiom ({lean}`SetTheory.Set.mem_singleton`),
{lit}`{∅} = ∅`.

Contradiction.

Thus {lit}`{∅} ≠ {∅, {∅}}`.
-/
theorem SetTheory.Set.emptyset_neq_singleton : empty ≠ singleton_empty := by
  have h : (empty : Object) ∈ singleton_empty := by
    rw [SetTheory.Set.mem_singleton]
  rw [ne_comm]
  exact SetTheory.Set.nonempty_of_inhabited h

theorem SetTheory.Set.emptyset_neq_pair : empty ≠ pair_empty := by
  have h : (empty : Object) ∈ pair_empty := by
    simp [SetTheory.Set.mem_pair]
  rw [ne_comm]
  exact SetTheory.Set.nonempty_of_inhabited h

theorem SetTheory.Set.singleton_empty_neq_pair : singleton_empty ≠ pair_empty := by
  by_contra h
  rw [← SetTheory.Set.ext_iff] at h
  have h₁ : (singleton_empty : Object) ∈ pair_empty := by
    simp [SetTheory.Set.mem_pair]
  rw [← h] at h₁
  rw [SetTheory.Set.mem_singleton] at h₁
  apply SetTheory.Set.coe_eq at h₁
  have h₂ : singleton_empty ≠ empty := SetTheory.Set.emptyset_neq_singleton.symm
  contradiction

/--
**Proposisiton** ({lean}`SetTheory.Set.union_congr_left`).
Let {lit}`A, B, A', B'` be sets such that {lit}`A = A'` and {lit}`B = B'`.
Then {lit}`A ∪ B = A' ∪ B` and {lit}`A ∪ B = A ∪ B'`.

_Proof_.

**Prove** {lit}`A ∪ B = A' ∪ B`.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ A ∪ B ↔ x ∈ A' ∪ B`.

By Axiom ({lean}`SetTheory.Set.mem_union`),
prove {lit}`(x ∈ A ∨ x ∈ B) ↔ (x ∈ A' ∨ x ∈ B)`

By Axiom ({lean}`SetTheory.Set.ext_iff`),
{lit}`x ∈ A ↔ x ∈ A'`.
-/
theorem SetTheory.Set.union_congr_left (A A' B : SetTheory.Set) (h : A = A') :
  A ∪ B = A' ∪ B := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_union]
  rw [← SetTheory.Set.ext_iff] at h
  simp [h]

theorem SetTheory.Set.union_congr_right (A B B' : SetTheory.Set) (h : B = B') :
  A ∪ B = A ∪ B' := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_union]
  rw [← SetTheory.Set.ext_iff] at h
  simp [h]

/--
**Lemma** ({lean}`SetTheory.Set.singleton_union_singleton`).
Let {lit}`a, b` be objects.
Then {lit}`{a, b} = {a} ∪ {b}`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ {a, b} ↔ x ∈ {a} ∪ {b}`.

By Axiom ({lean}`SetTheory.Set.mem_pair`),
Axiom ({lean}`SetTheory.Set.mem_union`),
Axiom ({lean}`SetTheory.Set.mem_singleton`),
prove {lit}`(x = a ∨ x = b) ↔ (x = a or x = b)`.
-/
theorem SetTheory.Set.singleton_union_singleton (a b : SetTheory.Object) :
  ({a} : SetTheory.Set) ∪ ({b} : SetTheory.Set) = {a, b} := by
  rw [← SetTheory.Set.ext_iff]
  intro x
  simp only [SetTheory.Set.mem_pair, SetTheory.Set.mem_union, SetTheory.Set.mem_singleton]

/--
**Lemma** ({lean}`SetTheory.Set.union_comm`).
Let {lit}`A, B, C` be sets.
Then {lit}`A ∪ B = B ∪ A`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ A ∪ B ↔ x ∈ B ∪ A`.

By Axiom ({lean}`SetTheory.Set.mem_union`),
prove {lit}`x ∈ A ∨ x ∈ B ↔ x ∈ B ∨ x ∈ A`.
-/
theorem SetTheory.Set.union_comm (A B : Set) : A ∪ B = B ∪ A := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_union]
  tauto

/--
**Lemma** ({lean}`SetTheory.Set.union_assoc`).
{lit}`(A ∪ B) ∪ C = A ∪ (B ∪ C)`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ (A ∪ B) ∪ C ↔ x ∈ A ∪ (B ∪ C)`.

By Axiom ({lean}`SetTheory.Set.mem_union`),
prove {lit}`(x ∈ A ∨ x ∈ B) ∨ x ∈ C ↔ x ∈ A ∨ (x ∈ B ∨ x ∈ C)`.
-/
theorem SetTheory.Set.union_assoc (A B C : Set) : (A ∪ B) ∪ C = A ∪ (B ∪ C) := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_union]
  tauto

/--
**Lemma** ({lean}`SetTheory.Set.union_self`).
{lit}`A ∪ A = A ∪ ∅ = ∅ ∪ A = A.`

_Proof_.

**Prove** {lit}`A ∪ A = A`.

By Axiom ({lean}`SetTheory.Set.ext_iff`) and Axiom ({lean}`SetTheory.Set.mem_union`),
prove {lit}`(x ∈ A ∨ x ∈ A) ↔ x ∈ A`.

**Prove** {lit}`A ∪ ∅ = A`.

By Axiom ({lean}`SetTheory.Set.ext_iff`) and Axiom ({lean}`SetTheory.Set.mem_union`),
prove {lit}`(x ∈ A ∨ x ∈ ∅) ↔ x ∈ A`.

**Prove** {lit}`∅ ∪ A = A`.

By Lemma ({lean}`SetTheory.Set.union_comm`),
{lit}`∅ ∪ A = A ∪ ∅`.
-/
theorem SetTheory.Set.union_self (A : Set) : A ∪ A = A := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_union]
  tauto

theorem SetTheory.Set.union_empty (A:Set) : A ∪ ∅ = A := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_union]
  have : ∀ x, x ∉ ∅ := SetTheory.Set.not_mem_empty
  tauto

theorem SetTheory.Set.empty_union (A:Set) : ∅ ∪ A = A := by
  rw [SetTheory.Set.union_comm]
  exact SetTheory.Set.union_empty _

theorem SetTheory.Set.triple_eq (a b c : Object) :
  {a, b, c} = ({a} : Set) ∪ {b, c} := by rfl

/--
**Example** ({lean}`SetTheory.Set.pair_union_pair`).
Let {lit}`a, b, c` be objects.
Then {lit}`{a, b} ∪ {b, c} = {a, b, c}`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
Axiom ({lean}`SetTheory.Set.mem_union`),
Axiom ({lean}`SetTheory.Set.mem_pair`),
and Axiom ({lean}`SetTheory.Set.mem_triple`),
prove {lit}`((x = a ∨ x = b) ∨ (x = b ∨ x = c)) ↔ (x = a ∨ x = b ∨ x = c)`.
-/
theorem SetTheory.Set.pair_union_pair (a b c:Object) :
  ({a, b} : Set) ∪ {b, c} = {a, b, c} := by
  rw [← SetTheory.Set.ext_iff]
  simp only [mem_union, mem_pair, mem_triple]
  tauto

/--
**Definition** ({lean}`SetTheory.Set.instSubset`).
Let {lit}`A, B` be sets.
Then {lit}`A ⊆ B` if and only if {lit}`x ∈ A → x ∈ B`.
{lit}`A ⊂ B` if {lit}`A ⊆ B` and {lit}`A ≠ B`.
-/
instance SetTheory.Set.instSubset : HasSubset Set where
  Subset X Y := ∀ x, x ∈ X → x ∈ Y

theorem SetTheory.Set.subset_def (X Y : Set) : X ⊆ Y ↔ ∀ x, x ∈ X → x ∈ Y := by rfl

instance SetTheory.Set.instSSubset : HasSSubset Set where
  SSubset X Y := X ⊆ Y ∧ X ≠ Y

theorem SetTheory.Set.ssubset_def (X Y : Set) : X ⊂ Y ↔ (X ⊆ Y ∧ X ≠ Y) := by rfl

/--
**Proposition** ({lean}`SetTheory.Set.subset_congr_left`).
Let {lit}`A, B, A'` be sets such that {lit}`A = A'` and {lit}`A ⊆ B`.
Then {lit}`A' ⊆ B`.

_Proof_.

By Definition ({lean}`SetTheory.Set.instSubset`),
{lit}`x ∈ A → x ∈ B`.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
{lit}`x ∈ A' → x ∈ B`.

By Definition ({lean}`SetTheory.Set.instSubset`),
{lit}`A' ⊆ B`.
-/
theorem SetTheory.Set.subset_congr_left {A A' B:Set}
  (hAA' : A = A') (hAB: A ⊆ B) : A' ⊆ B := by
  rw [SetTheory.Set.subset_def] at hAB
  rw [← SetTheory.Set.ext_iff] at hAA'
  simp only [hAA'] at hAB
  rw [← SetTheory.Set.subset_def] at hAB
  exact hAB

/--
**Proposition** ({lean}`SetTheory.Set.subset_self`).
{lit}`A ⊆ A`.

_Proof_.

By Definition ({lean}`SetTheory.Set.instSubset`),
prove {lit}`x ∈ A → x ∈ A`.
-/
theorem SetTheory.Set.subset_self (A:Set) : A ⊆ A := by
  rw [SetTheory.Set.subset_def]
  tauto

/--
**Proposition** ({lean}`SetTheory.Set.subset_self`).
{lit}`A ⊆ A`.

_Proof_.

By Definition ({lean}`SetTheory.Set.empty_subset`),
prove {lit}`x ∈ ∅ → x ∈ A`.

By contrapose,
prove {lit}`x ∉ A → x ∉ ∅`.

By Axiom ({lean}`SetTheory.Set.not_mem_empty`),
{lit}`x ∉ ∅`.
-/
theorem SetTheory.Set.empty_subset (A:Set) : ∅ ⊆ A := by
  rw [SetTheory.Set.subset_def]
  intro x h
  contrapose h
  exact SetTheory.Set.not_mem_empty _

/--
**Proposition** ({lean}`SetTheory.Set.subset_trans`).
Let {lit}`A, B, C` be sets.
If {lit}`A ⊆ B` and {lit}`B ⊆ C`,
then {lit}`A ⊆ C`.

_Proof_.

By Definition ({lean}`SetTheory.Set.instSubset`),
{lit}`x ∈ A → x ∈ B` and
{lit}`x ∈ B → x ∈ C`,
prove {lit}`x ∈ A → x ∈ C`.
-/
theorem SetTheory.Set.subset_trans {A B C : Set}
  (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  rw [SetTheory.Set.subset_def] at *
  tauto

/--
**Proposition** ({lean}`SetTheory.Set.subset_antisymm`).
Let {lit}`A, B, C` be sets.
If {lit}`A ⊆ B` and {lit}`B ⊆ A`,
then {lit}`A = B`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ A ↔ x ∈ B`.

By Definition ({lean}`SetTheory.Set.instSubset`),
{lit}`x ∈ A → x ∈ B` and
{lit}`x ∈ B → x ∈ A`.
-/
theorem SetTheory.Set.subset_antisymm
  (A B : Set) (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B := by
  rw [← SetTheory.Set.ext_iff]
  rw [SetTheory.Set.subset_def] at *
  tauto

/--
**Proposition** ({lean}`SetTheory.Set.ssubset_trans`).
Let {lit}`A, B, C` be sets.
If {lit}`A ⊂ B` and {lit}`B ⊂ C` then {lit}`A ⊂ C`.

_Proof_.

By Definition ({lean}`SetTheory.Set.instSSubset`),
{lit}`A ⊆ B ∧ A ≠ B` and
{lit}`B ⊆ C ∧ B ≠ C`,
prove {lit}`A ⊆ C ∧ A ≠ C`.

By Proposition ({lean}`SetTheory.Set.subset_trans`),
{lit}`A ⊆ C`.

Suppose for contradiction that {lit}`A = C`.

By Proposition ({lean}`SetTheory.Set.subset_congr_left`) and
Proposition ({lean}`SetTheory.Set.subset_antisymm`),
{lit}`C ⊆ B ∧ B ⊆ C → B = C`.

Contradiction.

Thus {lit}`A ≠ C`.

By Definition ({lean}`SetTheory.Set.instSSubset`),
{lit}`A ⊂ C`.
-/
theorem SetTheory.Set.ssubset_trans
  (A B C : Set) (hAB : A ⊂ B) (hBC : B ⊂ C) : A ⊂ C := by
  rw [SetTheory.Set.ssubset_def] at *
  obtain ⟨h₁, h₂⟩ := hAB
  obtain ⟨h₃, h₄⟩ := hBC
  apply And.intro
  . exact SetTheory.Set.subset_trans h₁ h₃
  . by_contra h
    apply SetTheory.Set.subset_congr_left h at h₁
    apply SetTheory.Set.subset_antisymm _ _ h₃ at h₁
    contradiction

/-- Use {lit}`⟨x : Object, hx : x ∈ A⟩` to produce an element of type {lit}`A.toSubtype`. -/
abbrev SetTheory.Set.toSubtype (A : Set) := Subtype (fun x => x ∈ A) -- {x // mem x A}

example (A : SetTheory.Set) (x : SetTheory.Object) (hx : x ∈ A) : A.toSubtype := ⟨x, hx⟩

/--
Convert set to type:
- {lit}`(x : A)` notation for {lit}`(x : A.toSubtype)`.
- {lit}`A → Prop` notation for {lit}`A.toSubtype → Prop`.
-/
instance : CoeSort (SetTheory.Set) (Type v) where
  coe A := A.toSubtype

lemma SetTheory.Set.subtype_property (A : Set) (x : A) : x.val ∈ A := x.property

lemma SetTheory.Set.subtype_coe (A : Set) (x : A) : x.val = x := by rfl

lemma SetTheory.Set.coe_inj (A : Set) (x y : A) : x.val = y.val ↔ x = y := Subtype.coe_inj

/-- Define set {lit}`A.specify P`. -/
abbrev SetTheory.Set.specify (A : Set) (P : A → Prop) : Set := SetTheory.specify A P

/--
**Axiom** ({lean}`SetTheory.Set.specification_axiom`).
Let {lit}`A` be a set and {lit}`P(x)` be a property pertaining to {lit}`x`.
Then there exists a set {lit}`{x ∈ A : P(x)}` such that
{lit}`y ∈ {x ∈ A : P(x)} ↔ y ∈ A ∧ P(y) is true`.
-/
theorem SetTheory.Set.specification_axiom
  {A : Set} {P : A → Prop} {x : Object} (h : x ∈ A.specify P) :
  x ∈ A := (SetTheory.specification_axiom A P).1 x h

theorem SetTheory.Set.specification_axiom' {A : Set} (P : A → Prop) (x : A) :
  x.val ∈ A.specify P ↔ P x := (SetTheory.specification_axiom A P).2 x

theorem SetTheory.Set.specification_axiom'' {A : Set} (P : A → Prop) (x : Object) :
  x ∈ A.specify P ↔ ∃ h : x ∈ A, P ⟨x, h⟩ := by
  apply Iff.intro
  . intro h₁
    have h₂ : x ∈ A := SetTheory.Set.specification_axiom h₁
    use h₂
    simp only [← SetTheory.Set.specification_axiom']
    exact h₁
  . intro h₁
    obtain ⟨h₂, h₃⟩ := h₁
    simp only [← SetTheory.Set.specification_axiom'] at h₃
    exact h₃

/--
**Proposition** ({lean}`SetTheory.Set.specify_subset`).
{lit}`{x ∈ A : P(x) is true} ⊆ A`.

_Proof_.

By Definition ({lean}`SetTheory.Set.instSubset`),
prove {lit}`x ∈ {x ∈ A : P(x) is true} → x ∈ A`.

By Axiom ({lean}`SetTheory.Set.specification_axiom`),
{lit}`x ∈ {x ∈ A : P(x) is true} → x ∈ A`.
-/
theorem SetTheory.Set.specify_subset {A : Set} (P : A → Prop) : A.specify P ⊆ A := by
  rw [SetTheory.Set.subset_def]
  apply SetTheory.Set.specification_axiom

/--
**Proposition** ({lean}`SetTheory.Set.specify_subset`).
If {lit}`A = A'`, then {lit}`{x ∈ A : P(x)} = {x ∈ A' : P(x)}`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
{lit}`x ∈ A ↔ x ∈ A'`,
prove {lit}`x ∈ {x ∈ A : P(x)} ↔ x ∈ {x ∈ A' : P(x)}`.

By Axiom ({lean}`SetTheory.Set.specification_axiom'`),
prove {lit}`x ∈ A ∧ P(x) ↔ x ∈ A' ∧ P(x)`.
-/
theorem SetTheory.Set.specify_congr {A A' : Set} (hAA' : A = A') {P : A → Prop} {P' : A' → Prop}
  (hPP': (x : Object) → (h : x ∈ A) → (h' : x ∈ A') → P ⟨x, h⟩ ↔ P' ⟨x, h'⟩) :
  A.specify P = A'.specify P' := by
  rw [← SetTheory.Set.ext_iff] at *
  simp only [← SetTheory.Set.specification_axiom'] at hPP'
  intro x
  apply Iff.intro
  . intro h₁
    have h₂ : x ∈ A := SetTheory.Set.specification_axiom h₁
    have h₃ : x ∈ A' := (hAA' x).mp h₂
    exact (hPP' x h₂ h₃).mp h₁
  . intro h₁
    have h₂ : x ∈ A' := SetTheory.Set.specification_axiom h₁
    have h₃ : x ∈ A := (hAA' x).mpr h₂
    exact (hPP' x h₃ h₂).mpr h₁

/--
**Definition** ({lean}`SetTheory.Set.instIntersection`).
Let {lit}`S₁, S₂` be sets.
Define {lit}`S₁ ∩ S₂ := {x ∈ S₁ : x ∈ S₂}` such that
{lit}`x ∈ S₁ ∩ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂`.
-/
instance SetTheory.Set.instIntersection : Inter Set where
  inter X Y := X.specify (fun x => x.val ∈ Y)

example (X Y : SetTheory.Set) : X ∩ Y = X.specify (fun x => x.val ∈ Y) := by rfl

theorem SetTheory.Set.mem_inter (x : Object) (X Y : Set) :
  x ∈ (X ∩ Y) ↔ (x ∈ X ∧ x ∈ Y) := by
  apply Iff.intro
  . intro h₁
    have h₂ : x ∈ X := SetTheory.Set.specification_axiom h₁
    have h₃ : x ∈ Y := (SetTheory.Set.specification_axiom' _ ⟨x, h₂⟩).mp h₁
    tauto
  . intro ⟨h₁, h₂⟩
    exact (SetTheory.Set.specification_axiom' _ ⟨x, h₁⟩).mpr h₂

/--
**Definition** ({lean}`SetTheory.Set.instSDiff`).
Let {lit}`S₁, S₂` be sets.
Define {lit}`A \ B := {x ∈ A : x ∉ B}`.
-/
instance SetTheory.Set.instSDiff : SDiff Set where
  sdiff X Y := X.specify (fun x => x.val ∉ Y)

example (X Y : SetTheory.Set) : X \ Y = X.specify (fun x => x.val ∉ Y) := by rfl

theorem SetTheory.Set.mem_sdiff (x : Object) (X Y : Set) :
  x ∈ (X \ Y) ↔ (x ∈ X ∧ x ∉ Y) := by
  apply Iff.intro
  . intro h₁
    have h₂ : x ∈ X := SetTheory.Set.specification_axiom h₁
    have h₃ : x ∉ Y := (SetTheory.Set.specification_axiom' _ ⟨x, h₂⟩).mp h₁
    tauto
  . intro ⟨h₁, h₂⟩
    exact (SetTheory.Set.specification_axiom' _ ⟨x, h₁⟩).mpr h₂

/--
**Proposition** ({lean}`SetTheory.Set.inter_comm`).
Let {lit}`A, B, C, X` be sets such that
{lit}`A ⊆ X ∧ B ⊆ X ∧ C ⊆ X`.
Then {lit}`A ∩ B = B ∩ A`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ (A ∩ B) ↔ x ∈ (B ∩ A)`.

By Definition ({lean}`SetTheory.Set.instIntersection`),
prove {lit}`(x ∈ A ∧ x ∈ B) ↔ (x ∈ B ∧ x ∈ A)`.
-/
theorem SetTheory.Set.inter_comm (A B : Set) : A ∩ B = B ∩ A := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_inter]
  tauto

/--
**Proposition** ({lean}`SetTheory.Set.subset_union`).
{lit}`A ∪ X = X`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ (A ∪ X) ↔ x ∈ X`.

By Axiom ({lean}`SetTheory.Set.mem_union`),
prove {lit}`(x ∈ A ∨ x ∈ X) ↔ x ∈ X`.

By Definition ({lean}`SetTheory.Set.subset_def`),
{lit}`x ∈ A → x ∈ X`.
-/
theorem SetTheory.Set.subset_union {A X : Set} (hAX : A ⊆ X) :
  A ∪ X = X := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_union]
  rw [SetTheory.Set.subset_def] at hAX
  tauto

theorem SetTheory.Set.union_subset {A X : Set} (hAX : A ⊆ X) :
  X ∪ A = X := by
  rw [← SetTheory.Set.union_comm]
  exact SetTheory.Set.subset_union hAX

/--
**Proposition** ({lean}`SetTheory.Set.inter_self`).
{lit}`A ∩ A = A`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ (A ∩ A) ↔ x ∈ A`.

By Definition ({lean}`SetTheory.Set.mem_inter`),
prove {lit}`(x ∈ A ∧ x ∈ A) ↔ x ∈ A`.
-/
theorem SetTheory.Set.inter_self (A : Set) : A ∩ A = A := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_inter]
  tauto

/--
**Proposition** ({lean}`SetTheory.Set.inter_assoc`).
{lit}`(A ∩ B) ∩ C = A ∩ (B ∩ C)`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ (A ∩ B) ∩ C ↔ x ∈ A ∩ (B ∩ C)`.

By Definition ({lean}`SetTheory.Set.mem_inter`),
prove {lit}`(x ∈ A ∧ x ∈ B ∧ x ∈ C) ↔ (x ∈ A ∧ x ∈ B ∧ x ∈ C)`.
-/
theorem SetTheory.Set.inter_assoc (A B C : Set) : (A ∩ B) ∩ C = A ∩ (B ∩ C) := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_inter]
  tauto

/--
**Proposition** ({lean}`SetTheory.Set.inter_union_distrib_left`).
{lit}`A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ A ∩ (B ∪ C) ↔ x ∈ (A ∩ B) ∪ (A ∩ C)`.

By Definition ({lean}`SetTheory.Set.mem_inter`) and
Axiom ({lean}`SetTheory.Set.mem_union`),
prove {lit}`(x ∈ A ∧ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C))`.
-/
theorem SetTheory.Set.inter_union_distrib_left (A B C : Set) :
  A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_inter, SetTheory.Set.mem_union]
  tauto

/--
**Proposition** ({lean}`SetTheory.Set.union_inter_distrib_left`).
{lit}`A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ A ∪ (B ∩ C) ↔ x ∈ (A ∪ B) ∩ (A ∪ C)`.

By Definition ({lean}`SetTheory.Set.mem_inter`) and
Axiom ({lean}`SetTheory.Set.mem_union`),
prove {lit}`(x ∈ A ∨ (x ∈ B ∧ x ∈ C)) ↔ ((x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∨ x ∈ C))`.
-/
theorem SetTheory.Set.union_inter_distrib_left (A B C:Set) :
  A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_inter, SetTheory.Set.mem_union]
  tauto

/--
**Proposition** ({lean}`SetTheory.Set.union_compl`).
{lit}`A ∪ (X \ A) = X`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ A ∪ (X \ A) ↔ x ∈ X`.

By Definition ({lean}`SetTheory.Set.mem_sdiff`) and
Axiom ({lean}`SetTheory.Set.mem_union`),
prove {lit}`(x ∈ A ∨ (x ∈ X ∧ x ∉ A)) ↔ x ∈ X`.

By Definition ({lean}`SetTheory.Set.subset_def`),
{lit}`x ∈ A → x ∈ X`.
-/
theorem SetTheory.Set.union_compl {A X : Set} (hAX : A ⊆ X) : A ∪ (X \ A) = X := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_sdiff, SetTheory.Set.mem_union]
  tauto

/--
**Proposition** ({lean}`SetTheory.Set.inter_compl`).
{lit}`A ∩ (X \ A) = ∅`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ A ∩ (X \ A) ↔ x ∈ ∅`.

By Definition ({lean}`SetTheory.Set.mem_sdiff`) and
Axiom ({lean}`SetTheory.Set.mem_inter`),
prove {lit}`(x ∈ A ∧ (x ∈ X ∧ x ∉ A)) ↔ x ∈ ∅`.
-/
theorem SetTheory.Set.inter_compl {A X : Set} : A ∩ (X \ A) = ∅ := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_sdiff, SetTheory.Set.mem_inter]
  intro x
  apply Iff.intro
  . intro ⟨h₁, h₂, h₃⟩
    tauto
  . intro h
    have : x ∉ ∅ := SetTheory.Set.not_mem_empty _
    tauto

/--
**Proposition** ({lean}`SetTheory.Set.compl_union`).
{lit}`X \ (A ∪ B) = (X \ A) ∩ (X \ B)`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ X \ (A ∪ B) ↔ x ∈ (X \ A) ∩ (X \ B)`.

By Definition ({lean}`SetTheory.Set.mem_sdiff`),
Definition ({lean}`SetTheory.Set.mem_inter`) and
Axiom ({lean}`SetTheory.Set.mem_union`),
prove {lit}`(x ∈ X ∧ (x ∉ A ∧ x ∉ B)) ↔ ((x ∈ X ∧ x ∉ A) ∧ (x ∈ X ∧ x ∉ B))`.
-/
theorem SetTheory.Set.compl_union {A B X : Set} : X \ (A ∪ B) = (X \ A) ∩ (X \ B) := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_sdiff, SetTheory.Set.mem_inter, SetTheory.Set.mem_union, not_or]
  tauto

/--
**Proposition** ({lean}`SetTheory.Set.compl_inter`).
{lit}`X \ (A ∩ B) = (X \ A) ∪ (X \ B)`.

_Proof_.

By Axiom ({lean}`SetTheory.Set.ext_iff`),
prove {lit}`x ∈ X \ (A ∩ B) ↔ x ∈ (X \ A) ∪ (X \ B)`.

By Definition ({lean}`SetTheory.Set.mem_sdiff`),
Definition ({lean}`SetTheory.Set.mem_inter`) and
Axiom ({lean}`SetTheory.Set.mem_union`),
prove {lit}`(x ∈ X ∧ (x ∉ A ∨ x ∉ B)) ↔ ((x ∈ X ∧ x ∉ A) ∨ (x ∈ X ∧ x ∉ B))`.
-/
theorem SetTheory.Set.compl_inter {A B X : Set} : X \ (A ∩ B) = (X \ A) ∪ (X \ B) := by
  rw [← SetTheory.Set.ext_iff]
  simp only [SetTheory.Set.mem_sdiff, SetTheory.Set.mem_inter, SetTheory.Set.mem_union, not_and_or]
  tauto

abbrev SetTheory.Set.replace (A : Set) {P : A → Object → Prop}
  (hP : ∀ x y y', P x y ∧ P x y' → y = y') : Set := SetTheory.replace A P hP

/--
**Definition** ({lean}`SetTheory.Set.replacement_axiom`).
Let {lit}`A` be set and {lit}`x ∈ A, y, z` be objects.
Suppose that {lit}`P(x, y)` is a property pertaining to {lit}`x, y` such that
{lit}`∀ x ∈ A, y y', P(x, y) ∧ P(x, y') → y = y'`.
Then there exists a set {lit}`{y : P(x, y) is true for some x ∈ A}` such that
{lit}`z ∈ {y : P(x, y) is true for some x ∈ A} ↔ P(x, z) is true for some x ∈ A`.
-/
theorem SetTheory.Set.replacement_axiom {A : Set} {P : A → Object → Prop}
  (hP: ∀ x y y', P x y ∧ P x y' → y = y') (y : Object) :
  y ∈ A.replace hP ↔ ∃ x, P x y := SetTheory.replacement_axiom A P hP y

end CHAPTER3
