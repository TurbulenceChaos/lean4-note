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

/-! # Dependent Type Theory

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

/-! ## Anonymous Functions

{lit}`fun` or {lit}`λ`.
-/

#eval (fun (x : Nat) => x + x) 1

/-! ## Local Definitions

Recursive let definitions must be indicated by {lit}`let rec`.
-/

#eval let f (x : Nat) : Nat := x + x; f 1

end DEF

/-! # Structures -/
namespace STRUCTURES

structure Point where
  x : Float -- accessor function Point.x
  y : Float

/-- Provide values for structure field inside of curly braces. -/
def origin : Point := { x := 0.0, y := 0.0 }

/-- Positional structure arguments. -/
def p : Point := ⟨1, 0⟩

def distance (p1 p2 : Point) : Float :=
  Float.sqrt (p2.x - p1.x) ^ 2 + (p2.y - p1.y) ^ 2

#eval distance origin p

/-- Update structure. -/
def zeroX (p : Point) : Point :=
  {p with x := 0}

#eval zeroX p

/-! Default constructor name is {lit}`mk`. -/

#check Point.mk

/-- Override constructor name. -/
structure Point3D where
  point ::
  x : Float
  y : Float
  z : Float

#check Point3D.point

end STRUCTURES

/-! # Datatypes -/
namespace DATATYPES

/-- Unlike structure, inductive datatypes may have multiple constructors. -/
inductive Nat where
  | zero           : Nat -- constructor zero
  | succ (n : Nat) : Nat -- constructor succ takes an argument named n

def one : Nat := Nat.succ Nat.zero

def two : Nat := Nat.succ one

/-! ## Pattern Matching -/

/-- predecessor.-/
def pred (n : Nat) : Nat :=
  match n with
  | Nat.zero   => Nat.zero
  | Nat.succ k => k

#eval pred two

/-! ## Recursive Functions

Definitions that refer to the name being defined are recursive definitions.
-/

def plus (n k : Nat) : Nat :=
  match k with
  | Nat.zero    => n
  | Nat.succ k' => Nat.succ (plus n k')

#eval plus one two

end DATATYPES

/-!
# Polymorphism

Polymorphism refers to definitions that take types as arguments.
-/

namespace POLYMORPHISM

structure Point (α : Type) where
  x : α
  y : α

def origin : Point Nat := { x := 0, y := 0}

/-! ## Linked Lists -/

#check [1, 2, 3]

end POLYMORPHISM

/-! # Classes

A type class describes types that allow a collection of overloadable operations.

An instance provides an implementation of an operation.
-/

namespace CLASSES

class Plus (α : Type) where
  plus : α → α → α -- overloaded operation

/-- Overload plus for a particular type. -/
instance : Plus Nat where
  plus := Nat.add

#eval Plus.plus 1 1

/-! ## Positive Numbers -/

inductive Pos where
  | one  : Pos
  | succ : Pos → Pos

def two : Pos := Pos.succ Pos.one

def Pos.plus (n k : Pos) : Pos :=
  match n with
  | Pos.one     => Pos.succ k
  | Pos.succ n' => Pos.succ (Pos.plus n' k)

instance : Plus Pos where
  plus := Pos.plus

#eval Plus.plus two two

/-! ## Literal Numbers

Three type classes used to overload numeric literals:
- {name}`Zero`
- {name}`One`
- {name}`OfNat`
-/

instance : One Pos where
  one := Pos.one

#eval (1 : Pos)

instance : OfNat Pos 2 where
  ofNat := two

#eval (2 : Pos)

end CLASSES

/-! # Propositions

A proposition is a statement that can be true or false.
-/

namespace PROPOSITIONS

example : 1 + 1 = 2 := rfl

/-! ## Logic

Logical connectives:
- True
- False
- And   {lit}`A ∧ B`
- Or    {lit}`A ∨ B`
- Not   {lit}`¬A`
- imply {lit}`A → B`
- Iff   {lit}`A ↔ B`

Iff.mp A ↔ B => A → B
-/

/-! ## Quantifiers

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

end PROPOSITIONS

/-! # Induction

Principle of mathematical induction:
1. Base case: prove P(0).
2. Inductive step: assume P(n) is true and prove P(n + 1).
-/

namespace INDUCTION

example : ∀ n : Nat, n = n := by
  intro n
  induction n with
  | zero      => rfl -- 0 = 0
  | succ n ih => rfl -- n + 1 = n + 1

end INDUCTION

/-! # Function Extensionality

{lit}`funext` : two funcs are equal if they map equal inputs to equal outputs.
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
