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

def MyMax (n : Nat) (m : Nat) : Nat :=
  if n <= m then
    m
  else n

#eval MyMax 1 2

/-! Function arrows associate to the right. -/
example : Nat -> (Nat -> Nat) := MyMax

/-! # Define Types -/

abbrev N : Type := Nat

def two : N := 2

/-! # Structures -/

structure Point where
  x : Float
  y : Float

def origin : Point := { x := 0.0, y := 0.0}

def distance (p1 p2 : Point) : Float :=
  Float.sqrt (p2.x - p1.x) ^ 2 + (p2.y - p1.y) ^ 2

#eval distance { x := 1, y := 0 : Point} { x := 2, y := 0 : Point}
