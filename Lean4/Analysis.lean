module
import Mathlib.Tactic

/-!
# Introduction

[Analysis](https://github.com/teorth/analysis)
-/

namespace CHAPTER2

/-! # The Peano Axioms -/

/-- Assumption 2.6 (Existence of Nat) -/
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat

/-- Axiom 2.1 (0 is Nat) -/
instance : Zero Nat where
  zero := Nat.zero

#check (0 : Nat)

postfix:100 "++" => Nat.succ

/-! Axiom 2.2 (Successor of Nat is Nat) -/
#check fun n : Nat => n++

/-- Definition 2.1.3 (Definition of 0, 1, 2, etc.) -/
def Nat.num (n : _root_.Nat) : Nat :=
  match n with
  | 0     => Nat.zero
  | k + 1 => (Nat.num k)++

instance {n : _root_.Nat} : OfNat Nat n where
  ofNat := Nat.num n

lemma Nat.zero_succ : 0++ = 1 := rfl

lemma Nat.one_succ : 1++ = 2 := rfl

/-! Proposition 2.1.4 (3 is a natural number) -/
lemma Nat.two_succ : 2++ = 3 := rfl

/-- Axiom 2.3 (0 is not the successor of any natural number) -/
theorem Nat.succ_ne_zero (n : Nat) : n++ ≠ 0 := by -- n++ = 0 → False
  intro h
  injection h

/-- Proposition 2.1.6 (4 is not equal to 0) -/
theorem Nat.four_ne : (4 : Nat) ≠ (0 : Nat) := by
  change Nat.succ (3 : Nat) ≠ (0 : Nat)
  exact Nat.succ_ne_zero _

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
def Nat.recurse (f : Nat → Nat → Nat) (c : Nat) : Nat → Nat := fun n => match n with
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

/-! # Addition -/

/-- Definition 2.2.1 (Addition of natural numbers) -/
def Nat.add (n m : Nat) : Nat := Nat.recurse (fun _ sum => Nat.succ sum) m n

instance : Add Nat where
  add := Nat.add

theorem Nat.zero_add (m : Nat) : 0 + m = m := rfl

theorem Nat.succ_add (n m : Nat) : (Nat.succ n) + m = Nat.succ (n + m) := rfl

theorem Nat.one_add (m : Nat) : 1 + m = Nat.succ m := rfl

theorem Nat.two_add (m : Nat) : 2 + m = Nat.succ (Nat.succ m) := rfl

/-- Lemma 2.2.2 (n + 0 = n) -/
lemma Nat.add_zero (n : Nat) : n + 0 = n := by
  revert n
  apply Nat.induction
  . exact Nat.zero_add 0
  . intro n ih
    rw [Nat.succ_add]
    rw [ih]

/-- Lemma 2.2.3 (n + (m++) = (n+m)++) -/
lemma Nat.add_succ (n m : Nat) : n + (Nat.succ m) = Nat.succ (n + m) := by
  revert n
  apply Nat.induction
  . rw [Nat.zero_add]
    rw [Nat.zero_add]
  . intro n ih
    rw [Nat.succ_add]
    rw [Nat.succ_add]
    rw [ih]

/-- n++ = n + 1 -/
theorem Nat.succ_eq_add_one (n : Nat) : Nat.succ n = n + 1 := by
  rw [show 1 = Nat.succ 0 from rfl]
  rw [Nat.add_succ]
  rw [Nat.add_zero]

/-- Proposition 2.2.4 (Addition is commutative) -/
theorem Nat.add_comm (n m : Nat) : n + m = m + n := by
  revert n
  apply Nat.induction
  . rw [Nat.zero_add]
    rw [Nat.add_zero]
  . intro n ih
    rw [Nat.succ_add]
    rw [Nat.add_succ]
    rw [ih]

/-- Proposition 2.2.5 (Addition is associative) -/
theorem Nat.add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  revert a
  apply Nat.induction
  . rw [Nat.zero_add]
    rw [Nat.zero_add]
  . intro n ih
    rw [Nat.succ_add]
    rw [Nat.succ_add]
    rw [Nat.succ_add]
    rw [ih]

/-- Proposition 2.2.6 (Cancellation law) -/
theorem Nat.add_left_cancel (a b c : Nat) (habc : a + b = a + c) : b = c := by
  revert a
  apply Nat.induction
  . intro hbc
    rw [Nat.zero_add] at hbc
    rw [Nat.zero_add] at hbc
    rw [hbc]
  . intro n ih hbc
    rw [Nat.succ_add] at hbc
    rw [Nat.succ_add] at hbc
    replace hbc := Nat.succ_cancel hbc
    exact ih hbc

/-- Definition 2.2.7 (Positive natural number) -/
def Nat.isPos (n : Nat) : Prop := n ≠ 0

theorem Nat.isPos_iff (n : Nat) : n.isPos ↔ n ≠ 0 := by rfl

/-- Proposition 2.2.8 (Positive plus natural number is positive) -/
theorem Nat.add_pos_left (a b : Nat) (ha : a.isPos) : (a + b).isPos := by
  revert b
  apply Nat.induction
  . rw [Nat.add_zero]
    exact ha
  . intro n ih
    rw [Nat.add_succ]
    exact Nat.succ_ne _

theorem Nat.add_pos_right (a b : Nat) (ha : a.isPos) : (b + a).isPos := by
  rw [add_comm]
  exact Nat.add_pos_left _ _ ha

/-- Proposition 2.2.9 (If sum vanish, then summands vanish) -/
theorem Nat.add_eq_zero (a b : Nat) (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  by_contra h
  simp only [not_and_or, ← ne_eq] at h
  obtain ha | hb := h
  . rw [← Nat.isPos_iff] at ha
    observe : (a + b).isPos -- have
    contradiction
  . rw [← Nat.isPos_iff] at hb
    observe : (a + b).isPos
    contradiction

end CHAPTER2
