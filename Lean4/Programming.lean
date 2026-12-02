/-!
# Introduction

[Lean](https://lean-lang.org/functional_programming_in_lean/)

Tools:
- {lit}`elan`: manager
- {lit}`lake`: compiler
-/

/-!
# Types

Every expression in Lean must have a type.

{lean}`Nat` is the default type for non-negative integer literals.
-/

#check Nat

#eval 1 - 2

#check Int

#eval (1 - 2 : Int)

#check Float

#check String

/-! # Definitions -/

def lean : String := "Lean"

#eval lean

/-! # Functions -/
namespace FUNCTIONS

def MyMax (n : Nat) (m : Nat) : Nat :=
  if n <= m then
    m
  else n

#eval MyMax 1 2

/-- Function arrows associate to the right. -/
example : Nat -> (Nat -> Nat) := MyMax

end FUNCTIONS

/-! # Define Types -/
namespace DEFINE_TYPES

abbrev N : Type := Nat

def two : N := 2

end DEFINE_TYPES

/-! # Structures -/
namespace STRUCTURES

structure Point where
  x : Float
  y : Float

def origin : Point := { x := 0.0, y := 0.0}

def distance (p1 p2 : Point) : Float :=
  Float.sqrt (p2.x - p1.x) ^ 2 + (p2.y - p1.y) ^ 2

#eval distance { x := 1, y := 0 : Point} { x := 2, y := 0 : Point}

/-- Update structure. -/
def zeroX (p : Point) : Point :=
  {p with x := 0}

#eval zeroX { x := 1, y:= 2 }

/-! ## Constructor. -/
#check Point.mk 1 2

end STRUCTURES

/-! # Datatypes -/
namespace DATATYPES

inductive Nat where
  | zero           : Nat
  | succ (n : Nat) : Nat

#eval Nat.zero

/-! ## Pattern Matching -/
def isZero (n : Nat) : Bool :=
  match n with
  | Nat.zero   => true
  | Nat.succ k => false

#eval isZero Nat.zero

#eval isZero (Nat.succ (Nat.succ Nat.zero))

def pred (n : Nat) : Nat :=
  match n with
  | Nat.zero   => Nat.zero
  | Nat.succ k => k

#eval pred (Nat.succ (Nat.succ Nat.zero))

/-! ## Recursive Functions -/
def even (n : Nat) : Bool :=
  match n with
  | Nat.zero   => true
  | Nat.succ k => not (even k)

def plus (n k : Nat) : Nat :=
  match k with
  | Nat.zero    => n
  | Nat.succ k' => Nat.succ (plus n k')

#eval plus (Nat.succ Nat.zero) Nat.zero

def times (n k : Nat) : Nat :=
  match k with
  | Nat.zero    => Nat.zero
  | Nat.succ k' => plus n (times n k')

def minus (n k : Nat) : Nat :=
  match k with
  | Nat.zero    => n
  | Nat.succ k' => pred (minus n k')

end DATATYPES

/-!
# Polymorphism

In functional programming, polymorphism refers to
data types and definitions that take types as arguments.
-/

namespace POLYMORPHISM

structure Point (α : Type) where
  x : α
  y : α

def origin : Point Nat := { x := 0, y := 0}

/-!
## Linked Lists

{name}`List` is a canonical linked list datatype.
-/

#eval [1, 2, 3]

#eval List.cons 1 (List.cons 2 (List.cons 3 List.nil))

#eval 1 :: 2 :: 3 :: []

/-! ## Implicit Arguments -/
def length {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length ys)

#eval length [1, 2, 3]

end POLYMORPHISM
