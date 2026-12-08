module
import Mathlib.Tactic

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
instance {n : _root_.Nat} : OfNat Nat n where
  ofNat :=
    let rec nat (n : _root_.Nat) : Nat :=
      match n with
      | 0     => Nat.zero
      | k + 1 => Nat.succ (nat k)
    nat n

/-! Proposition 2.1.4 (3 is a natural number) -/
#check (3 : Nat)

/-- Axiom 2.3 (0 is not the successor of any natural number) -/
theorem Nat.succ_ne (n : Nat) : Nat.succ n ≠ (0 : Nat) := by
  by_contra h
  injection h

/-- Proposition 2.1.6 (4 is not equal to 0) -/
theorem Nat.four_ne : (4 : Nat) ≠ (0 : Nat) := by
  change Nat.succ (3 : Nat) ≠ (0 : Nat)
  exact Nat.succ_ne _

/-- Axiom 2.4 (Different natural numbers have different successors) -/
theorem Nat.succ_cancel {n m : Nat} (h : Nat.succ n = Nat.succ m) : n = m := by
  injection h

theorem Nat.succ_ne_succ {n m : Nat} (h : n ≠ m) : Nat.succ n ≠ Nat.succ m := by
  contrapose h
  exact Nat.succ_cancel h

/-- Proposition 2.1.8 (Six is not equal to two) -/
theorem Nat.six_ne_two : (6 : Nat) ≠ (2 : Nat) := by
  change Nat.succ 5 ≠ Nat.succ 1
  apply Nat.succ_ne_succ
  change Nat.succ 4 ≠ Nat.succ 0
  apply Nat.succ_ne_succ
  exact Nat.four_ne

/-- Axiom 2.5 (Principle of mathematical induction) -/
theorem Nat.induction (P : Nat → Prop)
  (hbase : P 0)
  (hind : ∀ n, P n → P (Nat.succ n)) : -- (n : Nat) → P n → P n.succ
  ∀ n, P n := by
  intro n
  induction n with
  | zero      => exact hbase
  | succ n ih => exact hind n ih -- ih is P n

/-- Recursion. -/
abbrev Nat.recurse (f : Nat → Nat → Nat) (c : Nat) : Nat → Nat := fun n => match n with
  | 0          => c
  | Nat.succ k => f k (Nat.recurse f c k)

theorem Nat.recurse_zero (f : Nat → Nat → Nat) (c : Nat) :
  Nat.recurse f c 0 = c := by rfl

theorem Nat.recurse_succ (f : Nat → Nat → Nat) (c : Nat) (n : Nat) :
  Nat.recurse f c (Nat.succ n) = f n (Nat.recurse f c n) := by rfl

/-- Proposition 2.1.16 (recursive definitions) -/
theorem Nat.eq_recurse (f : Nat → Nat → Nat) (c : Nat) (a : Nat → Nat) :
  (a 0 = c ∧ ∀ n, a (Nat.succ n) = f n (a n)) ↔ a = Nat.recurse f c := by
  constructor
  . intro ⟨ h0, hsucc ⟩
    apply funext
    apply Nat.induction
    . exact h0
    . intro n ih
      rw [hsucc n]
      rw [Nat.recurse_succ]
      rw [ih]
  . intro h
    rw [h]
    constructor
    . exact Nat.recurse_zero f c
    . exact Nat.recurse_succ f c

theorem Nat.recurse_unique (f : Nat → Nat → Nat) (c : Nat) :
  ∃! (a : Nat → Nat), a 0 = c ∧ ∀ n, a (Nat.succ n) = f n (a n) := by
  apply ExistsUnique.intro (Nat.recurse f c)
  -- existence
  . constructor
    . exact Nat.recurse_zero f c
    . exact Nat.recurse_succ f c
  -- uniqueness
  intro a
  exact (Nat.eq_recurse f c a).mp

end PEANO_AXIOMS
