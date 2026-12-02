-- module
-- import Mathlib.Tactic

/-!
# Introduction

[Analysis](https://github.com/teorth/analysis)
-/

/-! # Analysis I, Section 2.1: The Peano Axioms -/

namespace SEC_2_1

/-- Assumption 2.6 (Existence of natural numbers). -/
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat

/-- Axiom 2.1 (0 is a natural number) -/
instance Nat.Zero : Zero Nat := ⟨ zero ⟩ -- { zero := Nat.zero }

#check (0 : Nat)

end SEC_2_1
