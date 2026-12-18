import Mathlib.Tactic

namespace CHAPTER2

/-! # The Peano Axioms -/

/--
**Assumption** ({lean}`Nat`).
There exists a number system {lit}`ℕ := {0, 1, 2, 3, …}`
whose elements are natural numbers.
-/
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
deriving DecidableEq

/--
**Axiom** ({lean}`Nat.zero`).
0 is Nat.
-/
instance : Zero Nat where
  zero := Nat.zero

#check (0 : Nat)

/--
**Axiom** ({lean}`Nat.succ`).
Successor of Nat is Nat
-/
postfix:100 "++" => Nat.succ

#check fun n : Nat => n++

/--
**Definition** ({lean}`Nat.instOfNat`).
{lit}`1 := 0++, 2 := 1++, 3 := 2++, …`.
-/
instance Nat.instOfNat {n : _root_.Nat} : OfNat Nat n where
  ofNat := _root_.Nat.rec 0 (fun _ k => k++) n

lemma Nat.zero_succ : 0++ = 1 := by rfl

#check (1 : Nat)

lemma Nat.one_succ : 1++ = 2 := by rfl

#check (2 : Nat)

/--
**Proposition** ({lean}`Nat.two_succ`).
3 is Nat.

_Proof_.

By Axiom ({lean}`Nat.zero`),
0 is Nat.

By Axiom ({lean}`Nat.succ`) and Definition ({lean}`Nat.instOfNat`),
{lit}`0++ = 1` is Nat.

By Axiom ({lean}`Nat.succ`) and Definition ({lean}`Nat.instOfNat`),
{lit}`1++ = 2` is Nat.

By Axiom ({lean}`Nat.succ`) and Definition ({lean}`Nat.instOfNat`),
{lit}`2++ = 3` is Nat.
-/
lemma Nat.two_succ : 2++ = 3 := by rfl

#check (3 : Nat)

/--
**Axiom** ({lean}`Nat.succ_ne_zero`).
0 is not the successor of any Nat.
-/
theorem Nat.succ_ne_zero (n : Nat) : n++ ≠ 0 := by -- n++ = 0 → False
  intro h
  contradiction -- injection h

/--
**Proposition** ({lean}`Nat.four_ne_zero`).
{lit}`4 ≠ 0`.

_Proof_.

By Definition ({lean}`Nat.instOfNat`),
{lit}`4 = 3++`.

By Proposition ({lean}`Nat.two_succ`),
3 is Nat.

By Axiom ({lean}`Nat.succ_ne_zero`),
{lit}`3++ ≠ 0`.
-/
theorem Nat.four_ne_zero : (4 : Nat) ≠ 0 := by
  change 3++ ≠ 0
  exact Nat.succ_ne_zero _

/--
**Axiom** ({lean}`Nat.succ_cancel`).
Different Nats have different successors.
If {lit}`n ≠ m`, then {lit}`n++ ≠ m++`.
Equivalently, if {lit}`n++ = m++`, then {lit}`n = m`.
-/
theorem Nat.succ_cancel {n m : Nat} : n++ = m++ → n = m := by
   intro h
   injection h

theorem Nat.succ_ne_succ {n m : Nat} : n ≠ m → n++ ≠ m++ := by
  contrapose
  exact Nat.succ_cancel

/--
**Proposition** ({lean}`Nat.six_ne_two`).

{lit}`6 ≠ 2`.

_Proof_.

By Definition ({lean}`Nat.instOfNat`),
{lit}`5++ ≠ 1++`.

By Axiom ({lean}`Nat.succ_ne_succ`),
{lit}`5 ≠ 1`.

By Definition ({lean}`Nat.instOfNat`),
{lit}`4++ ≠ 0++`.

By Axiom ({lean}`Nat.succ_ne_succ`),
{lit}`4 ≠ 0`.

By Proposition ({lean}`Nat.four_ne_zero`),
{lit}`4 ≠ 0`.
-/
theorem Nat.six_ne_two : (6 : Nat) ≠ 2 := by
  change (5++) ≠ (1++)
  apply Nat.succ_ne_succ
  change (4++) ≠ (0++)
  apply Nat.succ_ne_succ
  exact Nat.four_ne_zero

theorem Nat.six_ne_two' : (6 : Nat) ≠ (2 : Nat) := by
  decide

/--
**Axiom** ({lean}`Nat.induction`).
Let {lit}`P(n)` be any property pertaining to Nat {lit}`n`.
Suppose that {lit}`P(0)` is true and
whenever {lit}`P(n)` is true, {lit}`P(n++)` is also true.
Then {lit}`P(n)` is true for every Nat {lit}`n`.
-/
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
