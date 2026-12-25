/-!
# Introduction

References:
- [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/)
- [Theorem Proving in Lean](https://lean-lang.org/theorem_proving_in_lean4/)
- [Lean4 Reference](https://lean-lang.org/doc/reference/latest/)
-/

/-!
# Type Theory

Every expr has an associated type.

**Simple type theory**:
build new types out of others.

**Dependent type theory**:
types are objects.
-/

#check Nat → (Nat → Nat) -- func

#check Nat × Nat -- Cartesian prod

#check Type

/-!
# Def

{lit}`def`:
declare new named objects.
-/

def double : Nat → Nat :=
  fun (x : Nat) => x + x -- {lit}`fun` or {lit}`λ` create a func from an expr.

/-! # Inductive Types -/

namespace INDUCTIVE

inductive Nat where -- two constructors
  | zero : Nat
  | succ : Nat → Nat

def Nat.add (n m : Nat) : Nat :=
  match n with
  | Nat.zero   => m
  | Nat.succ k => Nat.succ (Nat.add k m)

instance : Add Nat where
  add := Nat.add

instance : Zero Nat where
  zero := Nat.zero

instance : One Nat where
  one := Nat.succ Nat.zero

theorem Nat.zero_add : (0 : Nat) + 1 = 1 := rfl

end INDUCTIVE

/-!
# Induction

Principle of mathematical induction:
1. Base case:
prove {lit}`P(0)`.
2. Inductive step:
Suppose that {lit}`P(n)` is true and
prove {lit}`P(n + 1)`.
-/

example : ∀ n : Nat, n = n := by
  intro n
  induction n with
  | zero      => rfl
  | succ n ih => rfl

/-!
# Structures

Structure defines a non-recursive inductive type
that contains only one constructor.
-/

namespace STRUCT

structure Point (α : Type u) where -- {lit}`polymorphism`: take types as arguments
  mk :: -- default constructor name
  x : α -- fields: accessor func
  y : α

def origin : Point Nat := Point.mk 0 0 -- { x := 0, y := 0 : Point Nat }

end STRUCT

/-!
# Type Classes

Type class:
collect overloadable operations.

Instance:
provide an implementation of an operation.
-/

namespace CLASSES

class Add (α : Type) where
  add : α → α → α -- overloadable operation

instance : Add Nat where
  add := Nat.add

#eval Add.add 0 1

end CLASSES

/-! # Propositions -/

variable (p q : Prop)

/-- {lit}`→` can be proved using λ func. -/
example (p q : Prop) : p → q → p :=
  fun hp: p =>
  fun _ : q => -- _ fill info automatically
  hp

/-!
## Logic

Logical connectives:
- True
- False
- And  : {lit}`A ∧ B`
- Or   : {lit}`A ∨ B`
- Not  : {lit}`¬A`
- imply: {lit}`A → B`
- Iff  : {lit}`A ↔ B`
-/

/-- conjunction -/
example (h : p ∧ q) : q ∧ p :=
  -- And.intro h.right h.left
  ⟨h.right, h.left⟩ -- anonymous constructor notation

/-- disjunction -/
example (h : p ∨ q) : q ∨ p :=
  h.elim (fun hp : p => Or.inr hp) (fun hq : q => Or.inl hq)

/-- negation -/
example (hpq : p → q) (hnq : ¬q) : ¬p := -- p → False
  fun hp : p =>
  show False from hnq (hpq hp)

/-- logical equivalence -/
example : p ∧ q ↔ q ∧ p :=
  Iff.intro
  (fun h : p ∧ q => And.intro h.right h.left)
  (fun h : q ∧ p => And.intro h.right h.left)

variable (h : p ∧ q ↔ q ∧ p)

#check h.mp

#check h.mpr

/-! ## Auxiliary Subgoals -/

example (h : p ∧ q) : q ∧ p :=
  have hp : p := h.left
  have hq : q := h.right
  And.intro hq hp

/-!
## Quantifiers

- {lit}`∀ x : α, P x` denotes {lit}`(x : α) → P x`.
- {lit}`∃ x : α, P x`.
 - {lean}`Exists.intro`
 - {lean}`Exists.elim`
-/

example (α : Type) (p q : α → Prop) :
  (∀ x : α, p x ∧ q x) → ∀ y : α, p y :=
  fun h : ∀ x : α, p x ∧ q x =>
  fun y : α =>
  (h y).left

example : ∃ x : Nat, x > 0 :=
  have h : 1 > 0 := Nat.zero_lt_succ 0
  ⟨1, h⟩ -- Exists.intro 1 h

example (α : Type) (p q : α → Prop) (h : ∃ x, p x ∧ q x) :
  ∃ x, q x ∧ p x :=
  Exists.elim h
  (fun w : α =>
  fun hw : p w ∧ q w =>
  ⟨w, hw.right, hw.left⟩) -- ⟨w, ⟨hw.right, hw.left⟩⟩

/-!
## Equality

- {lean}`Eq.refl _` or {lean}`rfl`
- {lean}`Eq.symm`
- {lean}`Eq.trans`
- {lean}`Eq.subst`
- {lean}`congrArg`
- {lean}`congrFun`
- {lean}`congr`
-/

example : 2 + 3 = 5 := rfl

example (α : Type) (a b c d : α)
  (hab : a = b) (hcb : c = b) (hcd : c = d) :
  a = d :=
  have hbc : b = c := hcb.symm
  have hac : a = c := hab.trans hbc
  hac.trans hcd

example (α : Type) (a b : α) (p : α → Prop)
  (h1 : a = b) (h2 : p a) : p b :=
  h1 ▸ h2 -- Eq.subst h1 h2

/-! ## Calculational Proofs -/

example (a b c d e : Nat)
  (h1 : a = b)
  (h2 : b = c + 1)
  (h3 : c = d)
  (h4 : e = 1 + d) :
  a = e :=
  calc
    a = b     := h1
    _ = c + 1 := h2
    _ = d + 1 := congrArg Nat.succ h3
    _ = 1 + d := Nat.add_comm d 1
    _ = e     := Eq.symm h4

/-!
## Tactics

- {tactic}`apply`  : apply an expr with zero or more argus and create new goals for remaining argus
- {tactic}`exact`  : variant of {tactic}`apply` which signals that expr should fill the goal exactly
- {tactic}`rw`     : rewrite goal
- {tactic}`simp`   : rewrite goal by applying given identities repeatedly or simplify using known theorem
 - {lit}`@[simp] theorem ...` declares theorem to have {lit}`[simp]` attribute
- {tactic}`intro`  : introduce hypothesis for →, ↔, ∧, ∨
- {tactic}`revert` : inverse of {tactic}`intro`
- {tactic}`show`   : declare type of goal to be solved or rewrite goal to something definitionally equivalent
- {tactic}`constructor` : apply unique constructor for conjunction for ∧, ↔
- {tactic}`obtain` : {lit}`obtain ⟨x, hx⟩ := h` extracts a witness {lit}`x` and a proof {lit}`hx : P x` from {lit}`h : ∃ x, P x`.
- {lit}`use` : construct witness
- {tactic}`funext` : two funcs are equal if they map equal inputs to equal outputs.

Tactics for inductive types:
- {tactic}`cases`  : decomposes elem according to each possible constructor
- {tactic}`injection` : inductive type constructors are injective and have disjoint ranges
-/

variable (p q : Prop)

/-- Tactics must be indented equally to stay in the same tactic block,
or use "." to structure the proof. -/
example : p ∧ q ↔ q ∧ p := by
  apply Iff.intro
  . intro ⟨hp, hq⟩
    exact ⟨hq, hp⟩
  . intro ⟨hq, hp⟩
    exact ⟨hp, hq⟩

example (x : Nat) : x = x := by
  revert x
  intro y
  rfl

example (n : Nat) : Nat.zero ≠ Nat.succ n := by -- Nat.zero = Nat.succ → False
  intro h
  injection h -- detect contradictions when different constructors are set to equal

example (n : Nat) : n ≠ n + 1 := by
  intro h
  cases h -- 1. n = Nat.zero, by contradiction 2. n = Nat.succ k, by simp

example (f : Nat → Nat) : f = f := by
  apply funext
  intro x
  rfl

/-!
# Tools

- {lit}`elan`: manager
- {lit}`lake`: compiler
-/
