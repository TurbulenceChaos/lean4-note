module
import Mathlib.Tactic

/-!
# Introduction

References:
- [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/)
- [Theorem Proving in Lean](https://lean-lang.org/theorem_proving_in_lean4/)
- [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/)
- [Lean4 Reference](https://lean-lang.org/doc/reference/latest/)
-/

/-!
# Simple Type Theory

Every expression in Lean must have a type.

- {lean}`Nat` is the default type for non-negative integer literals.
- {lean}`Int`
- {lean}`String`

Simple type theory can build new types out of others.
-/

#check Nat → Nat -- func

#check Nat × Nat -- Cartesian product

#check Nat → Nat → Nat

#check Nat → (Nat → Nat) -- arrows associate to the right

/-!
# Dependent Type Theory

Simple types themselves are objects.
-/

#check Nat

#check Type -- abbrev for Type 0

universe u

#check Type u

/-!
# Definitions

Definitions and functions are defined using the {lit}`def` keyword.
-/

namespace DEF

/-! ## Declare Objects -/

/-- declare new constant symbols -/
def n : Nat := 1

#check n

/-! ## Define Types -/

abbrev N : Type := Nat

#check (2 : N)

/-! ## Functions -/

def max (n m : Nat) : Nat :=
  if n <= m then
    m
  else n

#eval max 1 2

/-!
## Anonymous Functions

{lit}`fun` or {lit}`λ`.
-/

#eval (fun (x : Nat) => x + x) 1

/-!
## Local Definitions

Recursive let definitions must be indicated by {lit}`let rec`.
-/

#eval let f (x : Nat) : Nat := x + x; f 1

/-!
## Implicit Arguments

{lit}`_` fill information automatically
-/

/-!
## Polymorphism

Definitions take types as arguments.
-/

end DEF

/-!
# Inductive Types -/

namespace DATATYPES

inductive Nat where -- two constructors
  | zero : Nat
  | succ : Nat → Nat

/-- Define addition func add n m by recursion on n. -/
def Nat.add (n m : Nat) : Nat :=
  match n with
  | Nat.zero   => m
  | Nat.succ k => Nat.succ (Nat.add k m) -- recursive def

instance : Add Nat where
  add := Nat.add

theorem Nat.zero_add (m : Nat) : Nat.zero + m = m := rfl

theorem Nat.succ_add (n m : Nat) : n.succ + m = (n + m).succ := rfl

/-!
## Literal Numbers

Three type classes used to overload numeric literals:
- {name}`Zero`
- {name}`One`
- {name}`OfNat`
-/

instance : OfNat Nat 1 where
  ofNat := Nat.succ Nat.zero

#eval (1 : Nat)

end DATATYPES

/-!
# Induction

Principle of mathematical induction:
1. Base case: prove P(0).
2. Inductive step: assume P(n) is true and prove P(n + 1).
-/

namespace INDUCTION

example : ∀ n : Nat, n = n := by
  intro n
  induction n with
  | zero      => rfl -- 0 = 0
  | succ n ih => rfl -- n = n → n + 1 = n + 1

end INDUCTION

/-!
# Structures

A non-recursive inductive type that contains only one constructor is called structure.
-/

namespace STRUCTURES

structure Point where
  mk ::     -- default constructor name
  x : Float -- accessor func
  y : Float

#eval Point.x { x := 0.0, y := 0.0 }

structure Add (α : Type) where
  mk ::
  add : α → α → α

#check @Add.add -- @ denotes func with all arguments explicit

#eval Add.add { add := Nat.add } 1 2

#eval Add.add { add := Float.add } 1.0 2.0

end STRUCTURES

/-!
# Type Classes

A type class collects overloadable operations.

An instance provides an implementation of an operation.
-/

namespace CLASSES

class Add (α : Type) where
  add : α → α → α -- overloaded operation

#check @Add.add

/-- Overload Add for a particular type. -/
instance : Add Nat where
  add := Nat.add

instance : Add Float where
  add := Float.add

#eval Add.add 0 1

#eval Add.add 1.0 2.0

/-! ## Decidable Propositions -/

end CLASSES

/-! # Propositions

A proposition is a statement that can be true or false.
-/

namespace PROP

/-!
## Prop as Types

Proving the theorem is the same as defining an element of the associated type.
-/

variable (p q : Prop)

/-- Theorems involving only → can be proved using lambada function. -/
example : p → q → p :=
  fun hp : p =>
  fun _ : q =>
  show p from hp -- specify type explicitly

/-!
## Logic

Logical connectives:
- True
- False
- And   {lit}`A ∧ B`
- Or    {lit}`A ∨ B`
- Not   {lit}`¬A`
- imply {lit}`A → B`
- Iff   {lit}`A ↔ B`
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

- {lit}`apply`  : apply an expr with zero or more argus and create new goals for remaining argus
- {lit}`exact`  : variant of {lit}`apply` which signals that expr should fill the goal exactly
- {lit}`rw`     : rewrite goal
- {lit}`simp`   : rewrite goal by applying given identities repeatedly or simplify using known theorem
 - {lit}`@[simp] theorem ...` declares theorem to have {lit}`[simp]` attribute
- {lit}`intro`  : introduce hypothesis for →, ↔, ∧, ∨
- {lit}`revert` : inverse of {lit}`intro`
- {lit}`show`   : declare type of goal to be solved or rewrite goal to something definitionally equivalent
- {lit}`constructor` : apply unique constructor for conjunction for ∧, ↔
- {lit}`obtain ⟨x, hx⟩ := h` extracts a witness {lit}`x` and a proof {lit}`hx : P x` from {lit}`h : ∃ x, P x`.
- {lit}`use` : construct witness

Tactics for inductive types:
- {lit}`cases`  : decomposes elem according to each possible constructor
- {lit}`injection` : inductive type constructors are injective and have disjoint ranges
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

end PROP

/-! # Function Extensionality

{lit}`funext` : two functions are equal if they map equal inputs to equal outputs.
-/

namespace FUNC_EXT

example (f : Nat → Nat) : f = f := by
  apply funext
  intro x
  rfl

end FUNC_EXT

/-!
# Tools

- {lit}`elan`: manager
- {lit}`lake`: compiler
-/
