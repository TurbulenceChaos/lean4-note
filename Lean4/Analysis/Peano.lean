import Mathlib.Tactic

namespace CHAPTER2

/-! # The Peano Axioms -/

/-- Assumption 2.6 (Existence of Nat) -/
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
deriving DecidableEq

/-- Axiom 2.1 (0 is Nat) -/
instance : Zero Nat where
  zero := Nat.zero

#check (0 : Nat)

postfix:100 "++" => Nat.succ -- tactic (n++)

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
  contradiction -- injection h

/-- Proposition 2.1.6 (4 is not equal to 0) -/
theorem Nat.four_ne_zero : (4 : Nat) ≠ (0 : Nat) := by
  show Nat.succ (3 : Nat) ≠ (0 : Nat)
  exact Nat.succ_ne_zero _

/-- Axiom 2.4 (Different natural numbers have different successors) -/
theorem Nat.succ_cancel {n m : Nat} (h : n++ = m++) : n = m := by
  injection h

theorem Nat.succ_ne_succ {n m : Nat} : n ≠ m → n++ ≠ m++ := by
  intro h h'
  exact h (Nat.succ_cancel h')

/-- Proposition 2.1.8 (6 ≠ 2) -/
theorem Nat.six_ne_two : (6 : Nat) ≠ (2 : Nat) := by
  show (5++) ≠ (1++)
  apply Nat.succ_ne_succ
  show (4++) ≠ (0++)
  apply Nat.succ_ne_succ
  exact Nat.four_ne_zero

theorem Nat.six_ne_two' : (6 : Nat) ≠ (2 : Nat) := by
  decide

/-- Axiom 2.5 (Principle of mathematical induction) -/
theorem Nat.induction (P : Nat → Prop)
  (hbase : P 0)
  (hind : ∀ n, P n → P (n++)) :
  ∀ n, P n := by
  intro n
  induction n with
  | zero      => exact hbase
  | succ n ih => exact hind n ih

/-- Recursion. -/
def Nat.recurse (f : Nat → Nat → Nat) (c : Nat) : Nat → Nat := fun n => match n with
  | 0   => c
  | k++ => f k (Nat.recurse f c k)

theorem Nat.recurse_zero (f : Nat → Nat → Nat) (c : Nat) :
  Nat.recurse f c 0 = c := rfl

theorem Nat.recurse_succ (f : Nat → Nat → Nat) (c : Nat) (n : Nat) :
  Nat.recurse f c (n++) = f n (Nat.recurse f c n) := rfl

/-- Proposition 2.1.16 (recursive definitions) -/
theorem Nat.eq_recurse (f : Nat → Nat → Nat) (c : Nat) (a : Nat → Nat) :
  (a 0 = c ∧ ∀ n, a (n++) = f n (a n)) ↔ a = Nat.recurse f c := by
  apply Iff.intro
  . intro ⟨h0, hsucc⟩
    apply funext
    apply Nat.induction
    . exact h0
    . intro n ih
      rw [hsucc]
      rw [Nat.recurse_succ]
      rw [ih]
  . intro h
    rw [h]
    apply And.intro
    . exact Nat.recurse_zero f c
    . exact Nat.recurse_succ f c

theorem Nat.recurse_unique (f : Nat → Nat → Nat) (c : Nat) :
  ∃! (a : Nat → Nat), a 0 = c ∧ ∀ n, a (n++) = f n (a n) := by
  apply ExistsUnique.intro (Nat.recurse f c)
  -- existence
  . apply And.intro
    . exact Nat.recurse_zero f c
    . exact Nat.recurse_succ f c
  -- uniqueness
  . intro a
    exact (Nat.eq_recurse f c a).mp

end CHAPTER2
