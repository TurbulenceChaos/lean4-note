/-!
# Basic

Lean tools:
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
