import Lean4.Analysis.Peano

namespace CHAPTER2

/-! # Addition -/

/--
**Definition** ({lean}`Nat.add`).
Let {lit}`n, m` be Nats.
Define {lit}`0 + m := m` and {lit}`(n++) + m := (n + m)++`,
where {lit}`an = n + m` and {lit}`fn(an) = (an)++`.
-/
def Nat.add (n m : Nat) : Nat := Nat.recurse (fun _ sum => sum++) m n

/-- Allow {lit}`+` to be used for Nat add. -/
instance Nat.instAdd : Add Nat where
  add := Nat.add

theorem Nat.zero_add (m : Nat) : 0 + m = m :=
  Nat.recurse_zero (fun _ sum => sum++) _ -- by rfl

theorem Nat.succ_add (n m : Nat) : (n++) + m = (n + m)++ :=
  Nat.recurse_succ (fun _ sum => sum++) _ _ -- by rfl

/--
**Proposition** ({lean}`Nat.one_add`).
Let {lit}`m` be Nat. Then {lit}`1 + m = m++`.

_Proof_.

For left-hand side:

By Definition ({lean}`Nat.num`),
{lit}`1 + m = (0++) + m`.

By Definition ({lean}`Nat.add`),
{lit}`(0++) + m = (0 + m)++`.

By Definition ({lean}`Nat.add`),
{lit}`(0 + m)++ = m++`.

Thus {lit}`1 + m = m++`.
-/
theorem Nat.one_add (m : Nat) : 1 + m = m++ := by
  rw [show 1 = 0++ from rfl]
  rw [Nat.succ_add]
  rw [Nat.zero_add]

/--
**Proposition** ({lean}`Nat.two_add`).
Let {lit}`m` be Nat. Then {lit}`2 + m = (m++)++`.

_Proof_.

For left-hand side:

By Definition ({lean}`Nat.num`),
{lit}`2 + m = (1++) + m`.

By Definition ({lean}`Nat.add`),
{lit}`(1++) + m = (1 + m)++`.

By Proposition ({lean}`Nat.one_add`),
{lit}`(1 + m)++ = (m++)++`.

Thus {lit}`2 + m = (m++)++`.
-/
theorem Nat.two_add (m : Nat) : 2 + m = (m++)++ := by
  rw [show 2 = 1++ from rfl]
  rw [Nat.succ_add]
  rw [Nat.one_add]

/--
**Example**.
{lit}`2 + 3 = 5`.

_Proof_.

For left-hand side:

By Proposition ({lean}`Nat.two_add`),
{lit}`2 + 3 = (3++)++`.

By Definition ({lean}`Nat.num`),
{lit}`(3++)++ = 4++`.

By Definition ({lean}`Nat.num`),
{lit}`4++ = 5`.

Thus {lit}`2 + 3 = 5`.
-/

example : (2 : Nat) + 3 = 5 := by
  rw [Nat.two_add]
  rw [show 3++ = 4 from rfl]
  rw [show 4++ = 5 from rfl]

/-! Sum of two Nats is Nat. -/
#check fun (n m : Nat) => n + m

/--
**Lemma** ({lean}`Nat.add_zero`).
Let {lit}`n` be Nat. Then {lit}`n + 0 = n`.

_Proof_.

Induct on {lit}`n`.

For base case {lit}`n = 0`,
prove {lit}`0 + 0 = 0`.

By Definition ({lean}`Nat.add`),
{lit}`0 + 0 = 0`.

Suppose inductively that {lit}`n + 0 = n`.

Prove {lit}`(n++) + 0 = (n++)`.

By Definition ({lean}`Nat.add`),
{lit}`(n++) + 0 = (n + 0)++`.

By induction hypothesis,
{lit}`(n + 0)++ = n++`.

Thus {lit}`(n++) + 0 = (n++)`.

This closes the induction.
-/
lemma Nat.add_zero (n : Nat) : n + 0 = n := by
  induction n with
  | zero      => exact Nat.zero_add _
  | succ n ih =>
      rw [Nat.succ_add]
      rw [ih]

/--
**Lemma** ({lean}`Nat.add_succ`).
Let {lit}`n, m` be Nats.
Then {lit}`n + (m++) = (n + m)++`.

_Proof_.

Induct on {lit}`n`.

For base case {lit}`n = 0`,
prove {lit}`0 + (m++) = (0 + m)++`.

For left-hand side:

By Definition ({lean}`Nat.add`),
{lit}`0 + (m++) = m++`.

For right-hand side:

By Definition ({lean}`Nat.add`),
{lit}`(0 + m)++ = m++`.

Thus {lit}`0 + (m++) = (0 + m)++`.

Suppose inductively that {lit}`n + (m++) = (n + m)++`.

Prove {lit}`(n++) + (m++) = ((n++) + m)++`.

For left-hand-side:

By Definition ({lean}`Nat.add`),
{lit}`(n++) + (m++) = (n + (m++))++`.

By induction hypothesis,
{lit}`(n + (m++))++ = ((n + m)++)++`.

For right-hand side:

By Definition ({lean}`Nat.add`),
{lit}`((n++) + m)++ = ((n + m)++)++`.

Thus {lit}`(n++) + (m++) = ((n++) + m)++`.

This closes the induction.
-/
lemma Nat.add_succ (n m : Nat) : n + (m++) = (n + m)++ := by
  induction n with
  | zero =>
      rw [show Nat.zero = 0 from rfl]
      simp only [Nat.zero_add]
  | succ n ih =>
      simp only [Nat.succ_add]
      rw [ih]

/--
**Proposition** ({lean}`Nat.succ_eq_add_one`.
Let {lit}`n` be Nat.
Then {lit}`n++ = n + 1`.

_Proof_.

For right-hand side:

By Definition ({lean}`Nat.num`),
{lit}`n + 1 = n + (0++)`.

By Lemma ({lean}`Nat.add_succ`),
{lit}`n + (0++) = (n + 0)++`.

By Lemma ({lean}`Nat.add_zero`),
{lit}`(n + 0)++ = n++`.

Thus {lit}`n++ = n + 1`.
-/
theorem Nat.succ_eq_add_one (n : Nat) : n++ = n + 1 := by
  rw [show 1 = 0++ from rfl]
  rw [Nat.add_succ]
  rw [Nat.add_zero]

/--
**Proposition** ({lean}`Nat.add_comm`).
Let {lit}`n, m` be Nats.
Then {lit}`n + m = m + n`.

_Proof_.

Induct on {lit}`n`.

For base case {lit}`n = 0`,
prove {lit}`0 + m = m + 0`.

For left-hand side:

By Definition ({lean}`Nat.add`),
{lit}`0 + m = m`.

For right-hand side:

By Lemma ({lean}`Nat.add_zero`),
{lit}`m + 0 = m`.

Thus {lit}`0 + m = m + 0`.

Suppose inductively that {lit}`n + m = m + n`.

Prove {lit}`(n++) + m = m + (n++)`.

For left-hand side:

By Definition ({lean}`Nat.add`),
{lit}`(n++) + m = (n + m)++`.

By induction hypothesis,
{lit}`(n + m)++ = (m + n)++`.

For right-hand side:

By Lemma ({lean}`Nat.add_succ`),
{lit}`m + (n++) = (m + n)++`.

Thus {lit}`(n++) + m = m + (n++)`.

This closes the induction.
-/
theorem Nat.add_comm (n m : Nat) : n + m = m + n := by
  induction n with
  | zero =>
      rw [show Nat.zero = 0 from rfl]
      rw [Nat.zero_add]
      rw [Nat.add_zero]
  | succ n ih =>
      rw [Nat.succ_add]
      rw [Nat.add_succ]
      rw [ih]

/--
**Proposition** ({lean}`Nat.add_assoc`).
Let {lit}`a, b, c` be Nats.
Then {lit}`(a + b) + c = a + (b + c)`.

_Proof_.

Induct on {lit}`a`.

For base case {lit}`a = 0`,
prove {lit}`(0 + b) + c = 0 + (b + c)`.

For left-hand side:

By Definition ({lean}`Nat.add`),
{lit}`(0 + b) + c = b + c`.

For right-hand side:

By Definition ({lean}`Nat.add`),
{lit}`0 + (b + c) = b + c`.

Thus {lit}`(0 + b) + c = 0 + (b + c)`.

Suppose inductively that {lit}`(a + b) + c = a + (b + c)`.

Prove {lit}`((a++) + b) + c = (a++) + (b + c)`.

For left-hand side:

By Definition ({lean}`Nat.add`),
{lit}`((a++) + b) + c = ((a + b)++) + c`.

By Definition ({lean}`Nat.add`),
{lit}`((a + b)++) + c = ((a + b) + c)++`.

By induction hypothesis,
{lit}`((a + b) + c)++ = (a + (b + c))++`.

For right-hand side:

By Definition ({lean}`Nat.add`),
{lit}`(a++) + (b + c) = (a + (b + c))++`.

Thus {lit}`((a++) + b) + c = (a++) + (b + c)`.

This closes the induction.
-/
theorem Nat.add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction a with
  | zero =>
      rw [show Nat.zero = 0 from rfl]
      simp only [Nat.zero_add]
  | succ n ih =>
      simp only [Nat.succ_add]
      rw [ih]

/--
**Proposition** (Nat.add_left_cancel).
Let {lit}`a, b, c` be Nats such that {lit}`a + b = a + c`.
Then {lit}`b = c`.

_Proof_.

Induct on {lit}`a`.

For base case {lit}`a = 0`, {lit}`0 + b = 0 + c`,
prove {lit}`b = c`.

For left-hand side:

By Definition ({lean}`Nat.add`),
{lit}`0 + b = b`.

For right-hand side:

By Definition ({lean}`Nat.add`),
{lit}`0 + c = c`.

Thus {lit}`b = c`.

Suppose inductively that {lit}`a + b = a + c`, then {lit}`b = c`.

Prove {lit}`(a++) + b = (a++) + c`, then {lit}`b = c`.

For left-hand side:

By Definition ({lean}`Nat.add`),
{lit}`(a++) + b = (a + b)++`.

For right-hand side:

By Definition ({lean}`Nat.add`),
{lit}`(a++) + c = (a + c)++`.

Thus {lit}`(a + b)++ = (a + c)++`.

By Axiom ({lean}`Nat.succ_cancel`),
{lit}`a + b = a + c`.

By induction hypothesis,
{lit}`b = c`.

This closes the induction.
-/
theorem Nat.add_left_cancel (a b c : Nat) (habc : a + b = a + c) : b = c := by
  induction a with
  | zero =>
      rw [show Nat.zero = 0 from rfl] at habc
      simp only [Nat.zero_add] at habc
      exact habc
  | succ n ih =>
      simp only [Nat.succ_add] at habc
      apply Nat.succ_cancel at habc
      exact ih habc

/--
**Definition** ({lean}`Nat.isPos`)
Nat {lit}`n` is positive if and only if {lit}`n ≠ 0`.
-/
def Nat.isPos (n : Nat) : Prop := n ≠ 0

theorem Nat.isPos_iff (n : Nat) : n.isPos ↔ n ≠ 0 := by rfl -- Iff.rfl

/-- **Proposition** ({lean}`Nat.add_pos_left`)
If {lit}`a` is positive Nat and {lit}`b` is Nat.
Then {lit}`a + b` or {lit}`b + a` is positive.

_Proof_.

Induct on {lit}`b`.

For base case {lit}`b = 0`,
prove {lit}`a + 0` is positive.

By Lemma ({lean}`Nat.add_zero`),
{lit}`a + 0 = a` is positive.

Suppose inductively that {lit}`a + b` is positive.

Prove {lit}`a + (b++)` is positive.

By Lemma ({lean}`Nat.add_succ`),
{lit}`a + (b++) = (a + b)++`.

By Axiom ({lean}`Nat.succ_ne_zero`),
{lit}`(a + b)++ ≠ 0`.

Thus {lit}`a + (b++)` is positive.

This closes the induction.
-/
theorem Nat.add_pos_left (a b : Nat) (ha : a.isPos) : (a + b).isPos := by
  induction b with
  | zero =>
      rw [show Nat.zero = 0 from rfl]
      rw [Nat.add_zero]
      exact ha
  | succ n ih =>
      rw [Nat.add_succ]
      exact Nat.succ_ne_zero _

theorem Nat.add_pos_right (a b : Nat) (ha : a.isPos) : (b + a).isPos := by
  rw [add_comm]
  exact Nat.add_pos_left _ _ ha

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

theorem Nat.not_lt_self {a : Nat} (h : a < a) : False := by
  have : a ≠ a := h.2
  contradiction

theorem Nat.le_of_le_of_lt {a b c : Nat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have hac : a ≤ c := Nat.le_trans hab hbc.1
  have h : a ≠ c := by
    intro h₁
    rw [h₁] at hab
    have h₂ : b = c := Nat.ge_antisymm hab hbc.1
    have h₃ : b ≠ c := Nat.ne_of_lt _ _ hbc
    contradiction
  apply And.intro hac h

theorem Nat.zero_le (a : Nat) : 0 ≤ a := by
  rw [Nat.le_iff]
  use a
  rw [Nat.zero_add]

/-- Proposition 2.2.13 (Trichotomy of order for Nat) -/
theorem Nat.trichotomous (a b : Nat) : a < b ∨ a = b ∨ a > b := by
  -- rw [gt_iff_lt]
  -- simp only [Nat.lt_iff]
  revert a
  apply Nat.induction
  . have h : 0 ≤ b := by
      rw [Nat.le_iff]
      use b
      rw [Nat.zero_add]
    rw [Nat.le_iff_lt_or_eq] at h
    tauto
  . intro a ih
    obtain h₁ | h₂ | h₃ := ih
    . rw [Nat.lt_iff_succ_le] at h₁
      rw [Nat.le_iff_lt_or_eq] at h₁
      tauto
    . have h : a++ > b := by
        rw [h₂]
        exact Nat.succ_gt_self _
      tauto
    . have h : a++ > b := Nat.le_of_le_of_lt h₃.1 (Nat.succ_gt_self _)
      tauto

lemma Nat.lt_iff_le_succ (a b : Nat) : a < b++ ↔ a ≤ b := by
  apply Iff.intro
  . intro h
    rw [Nat.lt_iff_add_pos] at h
    obtain ⟨d, hd, h'⟩ := h
    have h' : ∃! c, c++ = d := Nat.uniq_succ_eq _ hd
    obtain ⟨c, hc, _⟩ := h'
    rw [← hc] at h'
    rw [Nat.add_succ] at h'
    have hb : b = a + c := Nat.succ_cancel h'
    rw [Nat.le_iff]
    use c
  . intro h
    exact Nat.le_of_le_of_lt h (Nat.succ_gt_self _)

/-- Proposition 2.2.14 (Strong principle of induction) -/
theorem Nat.strong_induction {m₀:Nat} {P: Nat → Prop}
  (hind: ∀ m, m ≥ m₀ → (∀ m', m₀ ≤ m' ∧ m' < m → P m') → P m) :
    ∀ m, m ≥ m₀ → P m := by
  let Q (n : Nat) : Prop := ∀ m, m₀ ≤ m ∧ m < n → P m
  have hQ : ∀ n, Q n := by
    apply Nat.induction
    . intro m ⟨h₁, h₂⟩
      have : m ≠ 0 := h₂.2
      have : m = 0 := Nat.ge_antisymm (Nat.zero_le _) h₂.1
      contradiction
    . intro n ih m hm
      have h₁ : m ≤ n := (Nat.lt_iff_le_succ _ _).mp hm.2
      have h₂ : n ≥ m₀ := Nat.ge_trans h₁ hm.1
      have h₃ : P n := hind n h₂ ih
      by_cases hmn : m = n
      . subst m
        exact h₃
      . have hmn' : m < n := ⟨h₁, hmn⟩
        apply ih
        exact ⟨hm.1, hmn'⟩
  intro m hm
  apply hind m hm
  exact hQ m

/-- Exercise 2.2.6 (backwards induction) -/
theorem Nat.backwards_induction {n : Nat} {P : Nat → Prop}
  (hind : ∀ m, P (m++) → P m) (hn : P n) :
  ∀ m, m ≤ n → P m := by
  revert n
  apply Nat.induction
  . intro h m hm
    have h₁ : m = 0 := Nat.ge_antisymm (Nat.zero_le _) hm
    subst m
    exact h
  . intro n ih h m hm
    sorry

/-- Exercise 2.2.7 (induction from a starting point) -/
theorem Nat.induction_from {n : Nat} {P : Nat → Prop}
  (hind : ∀ m, P m → P (m++)) :
  P n → ∀ m, m ≥ n → P m := by
  sorry

end CHAPTER2
