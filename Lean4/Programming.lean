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

#eval 1.0 - 2.0

#check String

#eval String.append "Hello" " Lean"

/-!
# Definitions

Definitions and functions are defined using the {lit}`def` keyword.
-/

namespace DEFINITIONS

/-! ## Functions -/

def max (n m : Nat) : Nat :=
  if n <= m then
    m
  else n

#eval max 1 2

/-- Function arrows associate to the right. -/
example : Nat -> (Nat -> Nat) := max

/-! ## Define Types -/
abbrev N : Type := Nat

#check (2 : N)

end DEFINITIONS

/-! # Structures -/
namespace STRUCTURES

structure Point where
  x : Float -- accessor function Point.x
  y : Float -- accessor function Point.y

/-- Provide values for structure field inside of curly braces. -/
def origin : Point := { x := 0.0, y := 0.0 }

def distance (p1 p2 : Point) : Float :=
  Float.sqrt (p2.x - p1.x) ^ 2 + (p2.y - p1.y) ^ 2

#eval distance { x := 1, y := 0 : Point} origin

/-- Update structure. -/
def zeroX (p : Point) : Point :=
  {p with x := 0}

#eval zeroX { x := 1, y:= 2 }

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
def isZero (n : Nat) : Bool :=
  match n with
  | Nat.zero   => true
  | Nat.succ k => false

#eval isZero Nat.zero

#eval isZero two

/-- predecessor.-/
def pred (n : Nat) : Nat :=
  match n with
  | Nat.zero   => Nat.zero
  | Nat.succ k => k

#eval pred two

/-! ## Recursive Functions

Definitions that refer to the name being defined are recursive definitions.
-/

def even (n : Nat) : Bool :=
  match n with
  | Nat.zero   => true
  | Nat.succ k => not (even k)

#eval even one

#eval even two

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
  | []      => 0
  | y :: ys => Nat.succ (length ys)

#eval length [1, 2, 3]

/-! ## Local Definitions -/

end POLYMORPHISM

/-! # Classes -/
namespace CLASSES

/-- Positive numbers. -/
inductive Pos : Type where
  | one  : Pos
  | succ : Pos → Pos

def one : Pos := Pos.succ Pos.one

class Plus (α : Type) where
  plus : α → α → α

instance : Plus Nat where
  plus := Nat.add

#eval Plus.plus 1 2

def Pos.plus : Pos → Pos → Pos
  | Pos.one,    k => Pos.succ k
  | Pos.succ n, k => Pos.succ (n.plus k)

instance : Plus Pos where
  plus := Pos.plus

#eval Plus.plus one one

/-! ## Literal Numbers

- {name}`Zero`
- {name}`One`
- {name}`OfNat`
-/

instance : OfNat Pos 1 where
  ofNat := Pos.one

instance : OfNat Pos (n + 1) where
  ofNat :=
    let rec natPlusOne : Nat → Pos
      | 0     => Pos.one
      | k + 1 => Pos.succ (natPlusOne k)
    natPlusOne n

#eval (2 : Pos)

end CLASSES
