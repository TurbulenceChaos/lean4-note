module
import Mathlib.Tactic

/-!
# Introduction

References:
- [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/)
- [Theorem Proving in Lean](https://lean-lang.org/theorem_proving_in_lean4/)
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
  fun hq : q =>
  show p from hp -- specify type explicitly

/-!
## Logic

Logical connectives:
- True
- False
- And   {lit}`A ∧ B`
- Or    {lit}`A ∨ B`
- Not   {lit}`¬A` : A → False
- imply {lit}`A → B`
- Iff   {lit}`A ↔ B`
-/

/-- conjunction -/
example (hp : p) (hq : q) : p ∧ q :=
  And.intro hp hq

example (h : p ∧ q) : q ∧ p :=
  ⟨h.right, h.left⟩ -- anonymous constructor notation

/-- disjunction -/
example (hp : p) : p ∨ q := Or.inl hp

example (hq : q) : p ∨ q := Or.inr hq

example (h : p ∨ q) : q ∨ p :=
  h.elim (fun hp : p => Or.inr hp) (fun hq : q => Or.inl hq)

/-- negation -/
example (hpq : p → q) (hnq : ¬q) : ¬p :=
  fun hp : p =>
  show False from hnq (hpq hp)

/-!
## Quantifiers

- {lit}`∀ x : α, P x` denotes {lit}`(x : α) → P x`.
- {lit}`∃ x : α, P x` denotes {lit}`fun (x : α) => P x`.
-/

example : ∀ n : Nat, n = n := by
  intro n
  rfl

example : ∃ n : Nat, n = 2 := by
  use 2

/-- {lit}`∃! x : α, P x` denotes {lit}`∃ x : α, P x ∧ ∀ y, P y → y = x` -/
example : ∃! n : Nat, n = 2 := by
  use 2
  constructor
  -- existence
  . rfl
  -- uniqueness
  . intro y hy
    exact hy

example : ∃! n : Nat, n = 2 := by
  apply ExistsUnique.intro 2
  . rfl
  . intro y hy
    exact hy

/-!
## Tactics

- {lit}`apply` : create subgoals
- {lit}`exact` : close current goal
- {lit}`intro` : introduce hypothesis for →, ↔
- {lit}`constructor` : create subgoals for ∧, ↔
- {lit}`rw` : apply substitution to goals
- {lit}`show` : rewrite a goal
- {lit}`simp` : rewrite subterms in expr
- {lit}`revert` : inverse of {lit}`intro`
- {lit}`funext` : two funcs are equal if they map equal inputs to equal outputs.

{lit}`@[simp] theorem ...` declares theorem to have the {lit}`[simp]` attribute.
-/

variable (p q : Prop)

example : p ∧ q ↔ q ∧ p := by
  apply Iff.intro
  intro ⟨ hp, hq ⟩ -- ⟨⟩ for ∧, ∨
  exact And.intro hq hp
  intro ⟨ hq, hp ⟩
  exact And.intro hp hq

/-- Tactics must be indented equally to stay in the same tactic block,
or use "." to structure the proof. -/
example : p ∧ q ↔ q ∧ p := by
  constructor
  . intro h
    exact And.intro h.right h.left
  . intro h
    exact And.intro h.right h.left

example (n : Nat) : 1 + n = Nat.succ n := by
  rw [show 1 = Nat.succ 0 from rfl]
  rw [Nat.succ_add]
  rw [Nat.zero_add]

example (n : Nat) : n = n := by
  revert n
  intro n'
  rfl

end PROP

/-!
# Tools

- {lit}`elan`: manager
- {lit}`lake`: compiler
-/
