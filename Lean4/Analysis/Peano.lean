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
**Definition** ({lean}`Nat.num`).
{lit}`1 := 0++, 2 := 1++, 3 := 2++, …`.
-/
def Nat.num (n : _root_.Nat) : Nat :=
  match n with
  | 0     => Nat.zero
  | k + 1 => Nat.succ (Nat.num k)

instance Nat.instOfNat {n : _root_.Nat} : OfNat Nat n where
  ofNat := Nat.num n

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

By Axiom ({lean}`Nat.succ`) and Definition ({lean}`Nat.num`),
{lit}`0++ = 1` is Nat.

By Axiom ({lean}`Nat.succ`) and Definition ({lean}`Nat.num`),
{lit}`1++ = 2` is Nat.

By Axiom ({lean}`Nat.succ`) and Definition ({lean}`Nat.num`),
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

For left-hand side:

By Definition ({lean}`Nat.num`),
{lit}`4 = 3++`.

By Proposition ({lean}`Nat.two_succ`),
3 is Nat.

By Axiom ({lean}`Nat.succ_ne_zero`),
{lit}`3++ ≠ 0`.

Thus {lit}`4 ≠ 0`.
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

Suppose for contradiction that {lit}`6 = 2`.

The original statement is equivalent to:

By Definition ({lean}`Nat.num`),
{lit}`5++ ≠ 1++`.

By Axiom ({lean}`Nat.succ_cancel`),
{lit}`5 = 1`.

By Definition ({lean}`Nat.num`),
{lit}`4++ = 0++`.

By Axiom ({lean}`Nat.succ_cancel`),
{lit}`4 = 0`.

By Proposition ({lean}`Nat.four_ne_zero`),
contradiction.

Thus {lit}`6 ≠ 2`.
-/
theorem Nat.six_ne_two : (6 : Nat) ≠ 2 := by
  by_contra h
  change 5++ = 1++ at h
  apply Nat.succ_cancel at h
  change 4++ = 0++ at h
  apply Nat.succ_cancel at h
  have := Nat.four_ne_zero
  contradiction

theorem Nat.six_ne_two' : (6 : Nat) ≠ 2 := by
  decide

/--
**Axiom** ({lean}`Nat.induction`).
Let {lit}`P(n)` be any property pertaining to Nat {lit}`n`.
Suppose that {lit}`P(0)` is true and
whenever {lit}`P(n)` is true, {lit}`P(n++)` is also true.
Then {lit}`P(n)` is true for every Nat {lit}`n`.
-/
theorem Nat.induction (P : Nat → Prop)
  (hbase : P 0) (hind : ∀ n, P n → P (n++)) :
  ∀ n, P n := by
  intro n
  induction n with
  | zero      => exact hbase
  | succ n ih => exact hind n ih

#help tactic induction

/--
**Proposition** ({lean}`Nat.recurse`).
Suppose {lit}`fn : ℕ → ℕ`.
Let {lit}`c` be Nat.
Then we can assign a unique Nat {lit}`an` to each Nat {lit}`n` such that
{lit}`a₀ = c` and {lit}`an = fn(an)`.

_Proof_.

Induct on {lit}`n`.

For base case {lit}`n = 0`,
prove {lit}`a₀ = c` is uniquely defined.

By Axiom ({lean}`Nat.succ_ne_zero`),
{lit}`a₀ = c` is uniquely defined.

Suppose inductively that {lit}`an` is uniquely defined.

Prove {lit}`an++ = fn(an)` is uniquely defined.

By induction hypothesis and Axiom ({lean}`Nat.succ_ne_succ`),
{lit}`an++ = fn(an)` is uniquely defined.
-/
def Nat.recurse (f : Nat → Nat → Nat) (c : Nat) :
  Nat → Nat := fun n : Nat =>
  match n with
  | 0   => c
  | k++ => f k (Nat.recurse f c k)

theorem Nat.recurse_zero (f : Nat → Nat → Nat) (c : Nat) :
  Nat.recurse f c 0 = c := by rfl

theorem Nat.recurse_succ (f : Nat → Nat → Nat) (c : Nat) (n : Nat) :
  Nat.recurse f c (n++) = f n (Nat.recurse f c n) := by rfl

theorem Nat.eq_recurse (f : Nat → Nat → Nat) (c : Nat) (a : Nat → Nat) :
  (a 0 = c ∧ ∀ n, a (n++) = f n (a n)) ↔ a = Nat.recurse f c := by
  apply Iff.intro
  . intro ⟨h0, hsucc⟩
    apply funext -- two funcs are equal
    apply Nat.induction
    . exact h0
    . intro n ih
      rw [hsucc]
      rw [Nat.recurse_succ]
      rw [ih]
  . intro h
    rw [h]
    apply And.intro
    . exact Nat.recurse_zero _ _
    . exact Nat.recurse_succ _ _

theorem Nat.recurse_unique (f : Nat → Nat → Nat) (c : Nat) :
  ∃! (a : Nat → Nat), a 0 = c ∧ ∀ n, a (n++) = f n (a n) := by
  apply ExistsUnique.intro (Nat.recurse f c) -- witness
  . apply And.intro -- existence
    . exact Nat.recurse_zero _ _
    . intro n
      exact Nat.recurse_succ _ _ n
  . intro a -- uniqueness
    exact (Nat.eq_recurse _ _ a).mp

end CHAPTER2
