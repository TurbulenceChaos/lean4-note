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

/-! # Addition -/

/-- Definition 2.2.1 (Addition of natural numbers) -/
def Nat.add (n m : Nat) : Nat := Nat.recurse (fun _ sum => sum++) m n

/-- Allow {lit}`+` to be used for Nat addition. -/
instance : Add Nat where -- define + on Nat
  add := Nat.add

theorem Nat.zero_add (m : Nat) : 0 + m = m := rfl

theorem Nat.succ_add (n m : Nat) : (n++) + m = (n + m)++ := rfl

theorem Nat.one_add (m : Nat) : 1 + m = m++ := by
  rw [show 1 = 0++ from rfl]
  rw [Nat.succ_add]
  rw [Nat.zero_add]

theorem Nat.two_add (m : Nat) : 2 + m = (m++)++ := by
  rw [show 2 = 1++ from rfl]
  rw [Nat.succ_add]
  rw [Nat.one_add]

example : (2:Nat) + 3 = 5 := by
  rw [Nat.two_add]
  rw [show 3++ = 4 from rfl]
  rw [show 4++ = 5 from rfl]

/-! Sum of two Nat is Nat. -/
#check fun (n m : Nat) => n + m

/-- Lemma 2.2.2 (n + 0 = n) -/
lemma Nat.add_zero (n : Nat) : n + 0 = n := by
  revert n
  apply Nat.induction
  . exact Nat.zero_add 0
  . intro n ih
    rw [Nat.succ_add]
    rw [ih]

/-- Lemma 2.2.3 (n + (m++) = (n + m)++) -/
lemma Nat.add_succ (n m : Nat) : n + (m++) = (n + m)++ := by
  revert n
  apply Nat.induction
  . rw [Nat.zero_add]
    rw [Nat.zero_add]
  . intro n ih
    rw [Nat.succ_add]
    rw [Nat.succ_add]
    rw [ih]

/-- n++ = n + 1 -/
theorem Nat.succ_eq_add_one (n : Nat) : n++ = n + 1 := by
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
    have hbc' := Nat.succ_cancel hbc
    exact ih hbc'

/-- Definition 2.2.7 (Positive natural number) -/
def Nat.isPos (n : Nat) : Prop := n ≠ 0

theorem Nat.isPos_iff (n : Nat) : n.isPos ↔ n ≠ 0 := by rfl -- Iff.rfl

/-- Proposition 2.2.8 (Positive plus natural number is positive) -/
theorem Nat.add_pos_left (a b : Nat) (ha : a.isPos) : (a + b).isPos := by
  revert b
  apply Nat.induction
  . rw [Nat.add_zero]
    exact ha
  . intro n ih
    rw [Nat.add_succ]
    exact Nat.succ_ne_zero _

theorem Nat.add_pos_right (a b : Nat) (hb : b.isPos) : (a + b).isPos := by
  rw [add_comm]
  exact Nat.add_pos_left _ _ hb

/-- Proposition 2.2.9 (If sum vanish, then summands vanish) -/
theorem Nat.add_eq_zero (a b : Nat) (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  apply And.intro
  . by_contra ha
    rw [← ne_eq] at ha
    -- rw [← Nat.isPos_iff] at ha
    have : (a + b).isPos := Nat.add_pos_left a b ha
    contradiction
  . by_contra hb
    rw [← ne_eq] at hb
    -- rw [← Nat.isPos_iff] at hb
    have : (a + b).isPos := Nat.add_pos_right a b hb
    contradiction

lemma Nat.uniq_succ_eq (a : Nat) (ha : a.isPos) : ∃! b, b++ = a := by
  apply existsUnique_of_exists_of_unique
  -- existence
  . revert a
    apply Nat.induction
    . intro h0
      contradiction
    . intro n ih hn
      have h : n++ = n++ := rfl
      apply Exists.intro n h
  -- uniqueness
  . intro b b' hba hb'a
    have h : b++ = b'++ := hba.trans hb'a.symm
    exact Nat.succ_cancel h

/-- Definition 2.2.11 (Ordering of Nat) -/
instance : LE Nat where -- define ≤ on Nat
  le n m := ∃ a : Nat, m = n + a

instance : LT Nat where -- define < on Nat
  lt n m := n ≤ m ∧ n ≠ m

lemma Nat.le_iff (n m : Nat) : n ≤ m ↔ ∃ a : Nat, m = n + a := by rfl

lemma Nat.lt_iff (n m : Nat) : n < m ↔ (∃ a : Nat, m = n + a) ∧ n ≠ m := by rfl

lemma Nat.ge_iff_le (n m : Nat) : n ≥ m ↔ m ≤ n := by rfl

lemma Nat.gt_iff_lt (n m : Nat) : n > m ↔ m < n := by rfl

lemma Nat.le_of_lt {n m : Nat} (hnm : n < m) : n ≤ m := hnm.left

lemma Nat.le_iff_lt_or_eq (n m : Nat) : n ≤ m ↔ n < m ∨ n = m := by
  rw [Nat.le_iff]
  rw [Nat.lt_iff]
  by_cases h : n = m
  . simp [h]
    use 0
    rw [Nat.add_zero]
  . simp [h]

example : (8 : Nat) > 5 := by
  rw [Nat.gt_iff_lt]
  rw [Nat.lt_iff]
  apply And.intro
  . use 3
    rfl
  . decide

lemma Nat.succ_ne_self (n : Nat) : n++ ≠ n := by
  revert n
  apply Nat.induction
  . exact Nat.succ_ne_zero _
  . intro n ih
    exact Nat.succ_ne_succ ih

theorem Nat.succ_gt_self (n : Nat) : n++ > n := by
  rw [Nat.gt_iff_lt]
  rw [Nat.lt_iff]
  apply And.intro
  . use 1
    exact Nat.succ_eq_add_one _
  . exact (Nat.succ_ne_self n).symm

/-- Proposition 2.2.12 (Properties of oder for Nat)

(a) (Order is reflexive) -/
theorem Nat.ge_refl (a : Nat) : a ≥ a := by
  rw [Nat.ge_iff_le]
  rw [Nat.le_iff]
  use 0
  rw [Nat.add_zero]

@[refl] -- allow {lean}`rfl` tactic to work for inequalities
theorem Nat.le_refl (a : Nat) : a ≤ a := a.ge_refl

example (a b : Nat) : a + b ≥ a + b := by rfl

/-- (b) (Order is transitive) -/
theorem Nat.ge_trans {a b c : Nat} (hab : a ≥ b) (hbc : b ≥ c) : a ≥ c := by
  rw [Nat.ge_iff_le] at hab
  rw [Nat.ge_iff_le] at hbc
  rw [Nat.le_iff] at hab
  rw [Nat.le_iff] at hbc
  rw [Nat.ge_iff_le]
  rw [Nat.le_iff]
  obtain ⟨b', hb'⟩ := hab
  obtain ⟨c', hc'⟩ := hbc
  use c' + b'
  rw [hb']
  rw [hc']
  rw [Nat.add_assoc]

theorem Nat.le_trans {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := Nat.ge_trans hbc hab

/-- (c) (Order is anti-symmetric) -/
theorem Nat.ge_antisymm {a b : Nat} (hab : a ≥ b) (hba : b ≥ a) : a = b := by
  rw [Nat.ge_iff_le] at hab
  rw [Nat.ge_iff_le] at hba
  rw [Nat.le_iff] at hab
  rw [Nat.le_iff] at hba
  obtain ⟨a', ha'⟩ := hba
  obtain ⟨b', hb'⟩ := hab
  rw [ha'] at hb'
  rw [Nat.add_assoc] at hb'
  have h : 0 = a' + b' := by
    apply Nat.add_left_cancel a
    rw [Nat.add_zero]
    exact hb'
  have h' : a' = 0 := (Nat.add_eq_zero a' b' h.symm).left
  rw [ha']
  rw [h']
  rw [Nat.add_zero]

/-- (d) Addition preserves order -/
theorem Nat.add_ge_add_right (a b c : Nat) : a ≥ b ↔ a + c ≥ b + c := by
  simp only [Nat.ge_iff_le]
  simp only [Nat.le_iff]
  apply Iff.intro
  · intro h
    obtain ⟨b', hb'⟩ := h
    use b'
    rw [hb']
    rw [Nat.add_assoc, Nat.add_comm b', Nat.add_assoc]
  · intro h
    obtain ⟨b', hb'⟩ := h
    use b'
    rw [Nat.add_comm] at hb'
    rw [Nat.add_comm b] at hb'
    rw [Nat.add_assoc] at hb'
    exact Nat.add_left_cancel _ _ _ hb'

theorem Nat.add_ge_add_left (a b c:Nat) : a ≥ b ↔ c + a ≥ c + b := by
  simp only [Nat.add_comm]
  exact Nat.add_ge_add_right _ _ _

theorem Nat.add_le_add_right (a b c:Nat) : a ≤ b ↔ a + c ≤ b + c := Nat.add_ge_add_right _ _ _

theorem Nat.add_le_add_left (a b c:Nat) : a ≤ b ↔ c + a ≤ c + b := Nat.add_ge_add_left _ _ _

/-- (e) a < b iff a++ ≤ b -/
theorem Nat.lt_iff_succ_le (a b : Nat) : a < b ↔ a++ ≤ b := by
  rw [Nat.lt_iff]
  rw [Nat.le_iff]
  apply Iff.intro
  . intro ⟨h₁, h₂⟩
    obtain ⟨a', ha'⟩ := h₁
    have h : a' ≠ 0 := by
      by_contra h
      rw [h] at ha'
      rw [Nat.add_zero] at ha'
      exact h₂ ha'.symm
    have h' : ∃! c, c++ = a' := by
      apply Nat.uniq_succ_eq a' h
    obtain ⟨c, hc, _⟩ := h'
    rw [← hc] at ha'
    rw [Nat.add_succ] at ha'
    rw [← Nat.succ_add] at ha'
    use c
  . intro h
    obtain ⟨a', ha'⟩ := h
    rw [Nat.succ_add] at ha'
    rw [← Nat.add_succ] at ha'
    apply And.intro
    . use (a'++) -- placed inside ()
    . intro h
      rw [ha'] at h
      have h' : 0 = a'++ := by
        apply Nat.add_left_cancel a
        rw [Nat.add_zero]
        exact h
      contradiction -- injection h'

/-- a < b iff b = a + d for positive d -/
theorem Nat.lt_iff_add_pos (a b : Nat) : a < b ↔ ∃ d : Nat, d.isPos ∧ b = a + d := by
  rw [Nat.lt_iff]
  apply Iff.intro
  . intro ⟨h₁, h₂⟩
    obtain ⟨a', ha'⟩ := h₁
    have h : a' ≠ 0 := by
      intro h
      rw [h] at ha'
      rw [Nat.add_zero] at ha'
      exact h₂ ha'.symm
    use a'
    apply And.intro
    . exact h
    . exact ha'
  . intro h
    obtain ⟨d, h₁, h₂⟩ := h
    apply And.intro
    . use d
    . intro h'
      rw [h'] at h₂
      have h₃ : d = 0 := by
        apply Nat.add_left_cancel b
        rw [Nat.add_zero]
        exact h₂.symm
      exact h₁ h₃

/-- If a < b then a ≠ b. -/
theorem Nat.ne_of_lt (a b : Nat) : a < b → a ≠ b := by
  intro h
  exact h.2

/-- If a > b then a ≠ b. -/
theorem Nat.ne_of_gt (a b : Nat) : a > b → a ≠ b := by
  intro h
  exact h.2.symm

/-- If a > b and a < b, then contradiction. -/
theorem Nat.not_lt_of_gt (a b : Nat) : a < b ∧ a > b → False := by
  intro h
  have : a = b := Nat.ge_antisymm (Nat.le_of_lt h.2) (Nat.le_of_lt h.1)
  have : a ≠ b := Nat.ne_of_lt _ _ h.1
  contradiction

end CHAPTER2
