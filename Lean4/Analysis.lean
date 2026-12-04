-- module
-- import Mathlib.Tactic

/-!
# Introduction

[Analysis](https://github.com/teorth/analysis)
-/

/-! # The Peano Axioms -/

namespace PEANO_AXIOMS

/-- Assumption 2.6 (Existence of natural numbers) -/
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat

/-- Axiom 2.1 (0 is a natural number) -/
instance : Zero Nat where
  zero := Nat.zero

#check (0 : Nat)

/-! Axiom 2.2 (Successor of a natural number is a natural number) -/
#check fun (n : Nat) => Nat.succ n

/-- Definition 2.1.3 (Definition of 0, 1, 2, etc.) -/
instance : OfNat Nat n where
  ofNat :=
    let rec nat (n : _root_.Nat) : Nat :=
      match n with
      | 0     => Nat.zero
      | k + 1 => Nat.succ (nat k)
    nat n

end PEANO_AXIOMS
