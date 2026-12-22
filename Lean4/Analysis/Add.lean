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
  | succ a ih =>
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
  | succ a ih =>
      simp only [Nat.succ_add] at habc
      apply Nat.succ_cancel at habc
      exact ih habc

/--
**Definition** ({lean}`Nat.isPos`).
Nat {lit}`n` is positive if and only if {lit}`n ≠ 0`.
-/
def Nat.isPos (n : Nat) : Prop := n ≠ 0

theorem Nat.isPos_iff (n : Nat) : n.isPos ↔ n ≠ 0 := by rfl -- Iff.rfl

/--
**Proposition** ({lean}`Nat.add_pos_left`).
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
theorem Nat.add_pos_left {a : Nat} (b : Nat) (ha : a.isPos) : (a + b).isPos := by
  induction b with
  | zero =>
      rw [show Nat.zero = 0 from rfl]
      rw [Nat.add_zero]
      exact ha
  | succ b ih =>
      rw [Nat.add_succ]
      exact Nat.succ_ne_zero _

theorem Nat.add_pos_right {a : Nat} (b : Nat) (ha : a.isPos) : (b + a).isPos := by
  rw [add_comm]
  exact Nat.add_pos_left _ ha

/--
**Proposition** ({lean}`Nat.add_eq_zero`)
If {lit}`a, b` are Nats such that {lit}`a + b = 0`,
then {lit}`a = 0` and {lit}`b = 0`.

_Proof_.

Suppose for contradiction that either {lit}`a` or {lit}`b` is positive.

By Proposition ({lean}`Nat.add_pos_left`) or ({lean}`Nat.add_pos_right`),
{lit}`a + b` is positive.

Contradiction.

Thus {lit}`a = 0` and {lit}`b = 0`.
-/
theorem Nat.add_eq_zero (a b : Nat) (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  apply And.intro
  . by_contra h
    rw [← ne_eq] at h
    have : (a + b).isPos := Nat.add_pos_left _ h
    contradiction
  . by_contra h
    rw [← ne_eq] at h
    have : (a + b).isPos := Nat.add_pos_right _ h
    contradiction

/--
**Lemma** ({lean}`Nat.uniq_succ_eq`).
Let {lit}`a` be a positive Nat.
Then there exists only one Nat {lit}`b` such that {lit}`b++ = a`.

_Proof_.

**Existence**:

Induct on {lit}`a`.

For base case {lit}`a = 0`,
prove there exists Nat {lit}`b` such that {lit}`b++ = 0`.

Since {lit}`a` is positive, contradiction.

Suppose inductively that
there exists Nat {lit}`b` such that {lit}`b++ = a`.

Prove there exists Nat {lit}`b` such that {lit}`b'++ = a++`.

Let {lit}`b' = a`, then {lit}`a++ = a++`.

This closes the induction.

**Uniqueness**:

Suppose {lit}`b++ = a` and {lit}`b'++ = a`.

Then {lit}`b++ = b'++`.

By Axiom ({lean}`Nat.succ_cancel`),
{lit}`b = b'`.
-/
lemma Nat.uniq_succ_eq (a : Nat) (ha : a.isPos) : ∃! b, b++ = a := by
  apply existsUnique_of_exists_of_unique
  -- existence
  . induction a with
    | zero      => contradiction
    | succ a ih => use a
  -- uniqueness
  . intro b b' hb hb'
    rw [← hb'] at hb
    apply Nat.succ_cancel at hb
    exact hb

/--
**Definition** ({lean}`Nat.instLE`).
Let {lit}`a, b` be Nats.
- {lit}`n ≥ m` or {lit}`n ≤ m` if and only if {lit}`n = m + a` for some Nat {lit}`a`.
- {lit}`n > m` or {lit}`n < m` if and only if {lit}`n ≥ m` and {lit}`n ≠ m`.
-/
instance Nat.instLE : LE Nat where
  le n m := ∃ a : Nat, m = n + a

instance Nat.instLT : LT Nat where
  lt n m := n ≤ m ∧ n ≠ m

lemma Nat.le_iff (n m : Nat) : n ≤ m ↔ ∃ a : Nat, m = n + a := by rfl

lemma Nat.lt_iff (n m : Nat) : n < m ↔ (∃ a : Nat, m = n + a) ∧ n ≠ m := by rfl

lemma Nat.ge_iff_le (n m : Nat) : n ≥ m ↔ m ≤ n := by rfl

lemma Nat.gt_iff_lt (n m : Nat) : n > m ↔ m < n := by rfl

lemma Nat.le_of_lt {n m : Nat} (hnm : n < m) : n ≤ m := hnm.1

/--
**Lemma** (Nat.le_iff_lt_or_eq).
Let {lit}`n, m` be Nats.
Then {lit}`n ≤ m ↔ n < m ∨ n = m`.

_Proof_.

**Prove** {lit}`n ≤ m → n < m ∨ n = m`.

By Definition ({lean}`Nat.instLE`),
{lit}`m = n + n'`.

If {lit}`n' = 0`,
then by Lemma ({lean}`Nat.add_zero`),
{lit}`n = m`.

Thus {lit}`n ≤ m → n < m ∨ n = m`.

If {lit}`n' ≠ 0`, prove {lit}`n ≠ m`.

Suppose for contradiction that {lit}`n = m`.

By Definition ({lean}`Nat.add`),
{lit}`m + 0 = m + n'`.

By Proposition ({lean}`Nat.add_left_cancel`),
{lit}`0 = n'`.

Contradiction.

Thus {lit}`n ≠ m`.

By Definition ({lean}`Nat.instLE`),
{lit}`n < m`.

Thus {lit}`n ≤ m → n < m ∨ n = m`.

**Prove** {lit}`n < m ∨ n = m → n ≤ m`.

If {lit}`n = m`,
then by Lemma ({lean}`Nat.add_zero`),
{lit}`m = n + 0`.

By Definition ({lean}`Nat.instLE`),
{lit}`n ≤ m`.

Thus {lit}`n < m ∨ n = m → n ≤ m`.

If {lit}`n < m`,
then by Definition ({lean}`Nat.instLE`),
{lit}`n ≤ m`.

Thus {lit}`n < m ∨ n = m → n ≤ m`.

Thus {lit}`n ≤ m ↔ n < m ∨ n = m`.
-/
lemma Nat.le_iff_lt_or_eq (n m : Nat) : n ≤ m ↔ n < m ∨ n = m := by
  rw [Nat.le_iff, Nat.lt_iff]
  apply Iff.intro
  . intro h
    obtain ⟨n', hn'⟩ := h
    by_cases h' : n' = 0
    . rw [h', Nat.add_zero, eq_comm] at hn'
      right
      exact hn'
    . rw [← ne_eq] at h'
      have h₁ : n ≠ m := by
        by_contra h₂
        rw [h₂] at hn'
        nth_rw 1 [← Nat.add_zero m] at hn'
        apply Nat.add_left_cancel at hn'
        rw [eq_comm] at hn'
        contradiction
      left
      apply And.intro
      . use n'
      . exact h₁
  . intro h
    obtain ⟨⟨n', hn'⟩, h₂⟩ | h₃ := h
    . use n'
    . use 0
      rw [Nat.add_zero, eq_comm]
      exact h₃

/--
**Example**.
{lit}`8 > 5`.

_Proof_.

Prove {lit}`8 ≥ 5` and {lit}`8 ≠ 5`.

By Definition ({lean}`Nat.instLE`),
{lit}`8 = 5 + 3`, then {lit}`8 ≥ 5`.
-/
example : (8 : Nat) > 5 := by
  rw [Nat.gt_iff_lt, Nat.lt_iff]
  apply And.intro
  . use 3
    rfl
  . decide

/--
**Proposition** ({lean}`Nat.succ_gt_self`).
Let {lit}`n` be Nat.
Then {lit}`n++ > n`.

_Proof_.

**Prove** {lit}`n++ ≥ n`

By Proposition ({lean}`Nat.one_add`) and Proposition ({lean}`Nat.add_comm`),
{lit}`n++ = n + 1`.

By Definition ({lean}`Nat.instLE`),
{lit}`n++ ≥ n`.

**Prove** {lit}`n++ ≠ n`.

Suppose for contradiction that {lit}`n++ = n`.

By Lemma {lean}`Nat.add_zero`,
{lit}`n + 1 = n + 0`.

By Proposition ({lean}`Nat.add_left_cancel`),
{lit}`1 = 0`.

Contradiction.

Thus {lit}`n++ ≠ n`.
-/
theorem Nat.succ_gt_self (n : Nat) : n++ > n := by
  rw [Nat.gt_iff_lt, Nat.lt_iff]
  apply And.intro
  . use 1
    exact Nat.succ_eq_add_one _
  . intro h
    rw [Nat.succ_eq_add_one] at h
    nth_rw 1 [← Nat.add_zero n] at h
    apply Nat.add_left_cancel at h
    contradiction

/--
**Proposition** ({lean}`Nat.ge_refl`).
Let {lit}`a, b, c` be Nats.

Then {lit}`a ≥ a`.

_Proof_.

By Lemma ({lean}`Nat.add_zero`),
{lit}`a = a + 0`.

By Definition ({lean}`Nat.instLE`),
{lit}`a ≥ a`.
-/
theorem Nat.ge_refl (a : Nat) : a ≥ a := by
  rw [Nat.ge_iff_le, Nat.le_iff]
  use 0
  rw [Nat.add_zero]

theorem Nat.le_refl (a : Nat) : a ≤ a := a.ge_refl

/--
**Proposition** ({lean}`Nat.ge_trans`).
If {lit}`a ≥ b` and {lit}`b ≥ c`, then {lit}`a ≥ c`.

_Proof_.

By Definition ({lean}`Nat.instLE`),
{lit}`a = b + b'` and {lit}`b = c + c'`.

Then {lit}`a = c + c' + b'`.

By Definition ({lean}`Nat.instLE`),
{lit}`a ≥ c`.
-/
theorem Nat.ge_trans {a b c : Nat} (hab : a ≥ b) (hbc : b ≥ c) : a ≥ c := by
  rw [Nat.ge_iff_le, Nat.le_iff] at hab hbc
  rw [Nat.ge_iff_le, Nat.le_iff]
  obtain ⟨b', hb'⟩ := hab
  obtain ⟨c', hc'⟩ := hbc
  rw [hc'] at hb'
  rw [Nat.add_assoc] at hb'
  use c' + b'

theorem Nat.le_trans {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Nat.ge_trans hbc hab

/--
**Proposition** ({lean}`Nat.ge_antisymm`).
If {lit}`a ≥ b` and {lit}`b ≥ a`, then {lit}`a = b`.

_Proof_.

By Definition ({lean}`Nat.instLE`),
{lit}`a = b + b'` and {lit}`b = a + a'`.

Then {lit}`a = a + a' + b'`.

By Lemma ({lean}`Nat.add_zero`),
{lit}`a + 0 = a + a' + b'`.

By Proposition ({lean}`Nat.add_left_cancel`),
{lit}`0 = a' + b'`.

By Proposition ({lean}`Nat.add_eq_zero`),
{lit}`a' = 0` and {lit}`b' = 0`.

Then {lit}`a = b`.
-/
theorem Nat.ge_antisymm {a b : Nat} (hab : a ≥ b) (hba : b ≥ a) : a = b := by
  rw [Nat.ge_iff_le, Nat.le_iff] at hab hba
  obtain ⟨b', hb'⟩ := hab
  obtain ⟨a', ha'⟩ := hba
  rw [ha'] at hb'
  nth_rw 1 [← Nat.add_zero a] at hb'
  rw [Nat.add_assoc] at hb'
  apply Nat.add_left_cancel at hb'
  rw [eq_comm] at hb'
  apply Nat.add_eq_zero at hb'
  rw [hb'.1, Nat.add_zero, eq_comm] at ha'
  exact ha'

/--
**Proposition** ({lean}`Nat.add_ge_add_right`).
{lit}`a ≥ b` if and only if {lit}`a + c ≥ b + c`.

_Proof_.

**Prove** {lit}`a ≥ b → a + c ≥ b + c`.

By Definition ({lean}`Nat.instLE`),
{lit}`a = b + b'`.

Then {lit}`a + c = b + c + b'`.

By Definition ({lean}`Nat.instLE`),
{lit}`a + c ≥ b + c`.

**Prove** {lit}`a + c ≥ b + c → a ≥ b`.

By Definition ({lean}`Nat.instLE`),
{lit}`a + c = b + c + c'`.

By Proposition ({lean}`Nat.add_left_cancel`),
{lit}`a = b + c'`.

By Definition ({lean}`Nat.instLE`),
{lit}`a ≥ b`.
-/
theorem Nat.add_ge_add_right (a b c : Nat) : a ≥ b ↔ a + c ≥ b + c := by
  simp only [Nat.ge_iff_le, Nat.le_iff]
  apply Iff.intro
  . intro h
    obtain ⟨b', hb'⟩ := h
    have h' : a + c = b + b' + c := by
      rw [hb']
    rw [Nat.add_assoc, Nat.add_comm b', ← Nat.add_assoc] at h'
    use b'
  . intro h
    obtain ⟨c', hc'⟩ := h
    rw [Nat.add_comm, Nat.add_comm b, Nat.add_assoc] at hc'
    apply Nat.add_left_cancel at hc'
    use c'

theorem Nat.add_ge_add_left (a b c:Nat) : a ≥ b ↔ c + a ≥ c + b := by
  simp only [Nat.add_comm]
  apply Nat.add_ge_add_right

theorem Nat.add_le_add_right (a b c:Nat) : a ≤ b ↔ a + c ≤ b + c := by
  apply Nat.add_ge_add_right

theorem Nat.add_le_add_left (a b c:Nat) : a ≤ b ↔ c + a ≤ c + b := by
  apply Nat.add_ge_add_left

/--
**Proposition** ({lean}`Nat.lt_iff_succ_le`).
{lit}`a < b` if and only if {lit}`a++ ≤ b`.

_Proof_.

**Prove** {lit}`a < b → a++ ≤ b`.

By Definition ({lean}`Nat.instLE`),
{lit}`b = a + a'` and {lit}`b ≠ a`.

Prove {lit}`a' ≠ 0`.

Suppose for contradiction that {lit}`a' = 0`.

Then {lit}`b = a`.

Contradiction.

Thus {lit}`a' ≠ 0`.

By Proposition ({lean}`Nat.uniq_succ_eq`),
{lit}`a' = c++`.

Then {lit}`b = a + (c++)`.

By Lemma ({lean}`Nat.add_succ`) and Definition ({lean}`Nat.add`),
{lit}`b = (a + c)++ = (a++) + c`.

By Definition ({lean}`Nat.instLE`),
{lit}`a++ ≤ b`.

**Prove** {lit}`a++ ≤ b → a < b`.

By Definition ({lean}`Nat.instLE`),
{lit}`b = (a++) + a'`.

By Definition ({lean}`Nat.add`) and Lemma ({lean}`Nat.add_succ`),
{lit}`b = (a + a')++ = a + (a'++)`.

By Definition ({lean}`Nat.instLE`),
{lit}`a ≤ b`.

Prove {lit}`b ≠ a`.

Suppose for contradiction that {lit}`b = a`.

Then {lit}`b = b + (a'++)`.

By Lemma ({lean}`Nat.add_zero`),
{lit}`b + 0 = b + (a'++)`.

By Proposition ({lean}`Nat.add_left_cancel`),
{lit}`0 = a'++`.

By Proposition ({lean}`Nat.succ_ne_zero`),
{lit}`(a'++) ≠ 0`.

Contradiction.

Thus {lit}`b ≠ a`.

Thus {lit}`a < b`.
-/
theorem Nat.lt_iff_succ_le (a b : Nat) : a < b ↔ a++ ≤ b := by
  rw [Nat.lt_iff, Nat.le_iff]
  apply Iff.intro
  . intro h
    obtain ⟨⟨a', ha'⟩, h₂⟩ := h
    have h₃ : a' ≠ 0 := by
      intro h'
      rw [h', Nat.add_zero, eq_comm] at ha'
      contradiction
    apply Nat.uniq_succ_eq at h₃
    obtain ⟨c, hc, _⟩ := h₃
    rw [← hc] at ha'
    rw [Nat.add_succ] at ha'
    rw [← Nat.succ_add] at ha'
    use c
  . intro h
    obtain ⟨a', ha'⟩ := h
    rw [Nat.succ_add] at ha'
    rw [← Nat.add_succ] at ha'
    apply And.intro
    . use (a'++)
    . intro h
      rw [h] at ha'
      nth_rw 1 [← Nat.add_zero b] at ha'
      apply Nat.add_left_cancel at ha'
      have : a'++ ≠ 0 := by apply Nat.succ_ne_zero
      contradiction

/--
**Proposition** ({lean}`Nat.lt_iff_add_pos`).
{lit}`a < b` if and only if {lit}`b = a + d` for positive {lit}`d`.

_Proof_.

**Prove** {lit}`a < b → b = a + d` for positive {lit}`d`.

By Definition ({lean}`Nat.instLE`),
{lit}`b = a + a'` and {lit}`b ≠ a`.

Prove {lit}`a' ≠ 0`.

Suppose for contradiction that {lit}`a' = 0`.

Then {lit}`b = a`.

Contradiction.

Thus {lit}`a' ≠ 0`.

By Definition ({lean}`Nat.isPos`),
{lit}`d = a'` is positive.

**Prove** {lit}`b = a + d` for positive {lit}`d`, then {lit}`a < b`.

By Definition ({lean}`Nat.instLE`),
{lit}`b ≤ a`.

Prove {lit}`b ≠ a`.

Suppose for contradiction that {lit}`b = a`.

Then {lit}`b = b + d`

By Lemma ({lean}`Nat.add_zero`),
{lit}`b + 0 = b + d`.

By Proposition ({lean}`Nat.add_left_cancel`),
{lit}`0 = d`.

Contradiction.

Thus {lit}`b ≠ a`.

Thus {lit}`a < b`.
-/
theorem Nat.lt_iff_add_pos (a b : Nat) :
  a < b ↔ ∃ d : Nat, d.isPos ∧ b = a + d := by
  rw [Nat.lt_iff]
  apply Iff.intro
  . intro h
    obtain ⟨⟨a', ha'⟩, h₂⟩ := h
    have h₃ : a' ≠ 0 := by
      intro h'
      rw [h'] at ha'
      rw [Nat.add_zero] at ha'
      rw [eq_comm] at ha'
      contradiction
    use a'
    apply And.intro
    . exact h₃
    . exact ha'
  . intro h
    obtain ⟨d, hd, h₂⟩ := h
    apply And.intro
    . use d
    . intro h'
      rw [h'] at h₂
      nth_rw 1 [← Nat.add_zero b] at h₂
      apply Nat.add_left_cancel at h₂
      rw [eq_comm] at h₂
      contradiction

/--
**Proposition** (Nat.ne_of_lt)
If {lit}`a < b`, then {lit}`a ≠ b`.

_Proof_.

By Definition ({lean}`Nat.instLE`),
{lit}`a ≠ b`.
-/
theorem Nat.ne_of_lt (a b : Nat) : a < b → a ≠ b := by
  intro h
  exact h.2

/--
**Proposition** (Nat.ne_of_gt)
If {lit}`a > b`, then {lit}`a ≠ b`.

_Proof_.

By Definition ({lean}`Nat.instLE`),
{lit}`a ≠ b`.
-/
theorem Nat.ne_of_gt (a b : Nat) : a > b → a ≠ b := by
  intro h
  exact h.2.symm

/--
**Proposition** ({lean}`Nat.not_lt_of_gt`).
If {lit}`a > b` and {lit}`a < b`, then contradiction.

_Proof_.

By Definition ({lean}`Nat.instLE`),
{lit}`a ≥ b` and {lit}`a ≤ b` and {lit}`a ≠ b`.

By Proposition ({lean}`Nat.ge_antisymm`),
{lit}`a = b`.

Contradiction.
-/
theorem Nat.not_lt_of_gt (a b : Nat) : a < b ∧ a > b → False := by
  intro h
  obtain ⟨h₁, h₂⟩ := h
  have : a = b := Nat.ge_antisymm h₂.1 h₁.1
  have : a ≠ b := h₁.2
  contradiction

/--
**Proposition** ({lean}`Nat.not_lt_of_gt`).
{lit}`a < a`.

_Proof_.

By Proposition ({lean}`Nat.not_lt_of_gt`),
{lit}`a < a ∧ a > a → False`.
-/
theorem Nat.not_lt_self {a : Nat} (h : a < a) : False := by
  have h' : a > a := h
  apply Nat.not_lt_of_gt a a
  exact ⟨h, h'⟩

/--
**Proposition** ({lean}`Nat.not_lt_of_gt`).
If {lit}`a ≤ b` and {lit}`b < c`, then {lit}`a < c`.

_Proof_.

By Definition ({lean}`Nat.instLE`),
{lit}`b = a + a'`.

By Proposition ({lean}`Nat.lt_iff_add_pos`),
{lit}`c = b + d` for positive {lit}`d`.

Then {lit}`c = a + d + a'`.

By Proposition ({lean}`Nat.add_pos_left`),
{lit}`d + a'` is positive.

By Proposition ({lean}`Nat.lt_iff_add_pos`),
{lit}`a < c`.
-/
theorem Nat.lt_of_le_of_lt {a b c : Nat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [Nat.le_iff] at hab
  rw [Nat.lt_iff_add_pos] at *
  obtain ⟨a', ha'⟩ := hab
  obtain ⟨d, hd, h₂⟩ := hbc
  rw [ha', Nat.add_assoc, Nat.add_comm a'] at h₂
  have h' : d + a' ≠ 0 := Nat.add_pos_left _ hd
  use d + a'
  apply And.intro
  . exact h'
  . exact h₂

/--
**Proposition** ({lean}`Nat.zero_le`).
{lit}`0 ≤ a`.

_Proof_.

By Definition ({lean}`Nat.add`),
{lit}`a = 0 + a`.

By Definition ({lean}`Nat.instLE`),
{lit}`0 ≤ a`.
-/
theorem Nat.zero_le (a : Nat) : 0 ≤ a := by
  rw [Nat.le_iff]
  use a
  rw [Nat.zero_add]

/-- **Proposition** ({lean}`Nat.trichotomous`).
Exactly one of the following statement is true:
{lit}`a < b, a = b, a > b`.

_Proof_.

**Prove** at least one of {lit}`a < b, a = b, a > b` is true.

Induct on {lit}`a`.

For base case {lit}`a = 0`,
prove at least one of {lit}`0 < b, 0 = b, 0 > b` is true.

By Definition ({lean}`Nat.add`),
{lit}`b = 0 + b`.

By Definition ({lean}`Nat.instLE`),
{lit}`0 ≤ b`.

Suppose inductively that at least one of {lit}`a < b, a = b, a > b` is true.

Prove at least one of {lit}`a++ < b, a++ = b, a++ > b` is true.

If {lit}`a < b`, then by Proposition ({lean}`Nat.lt_iff_succ_le`),
{lit}`a++ ≤ b`.

If {lit}`a = b`, then by Proposition ({lean}`Nat.succ_eq_add_one`),
{lit}`a++ = a + 1 = b + 1`.

By Definition ({lean}`Nat.instLE`),
{lit}`a++ ≥ b`.

If {lit}`a > b`, then by Proposition ({lean}`Nat.lt_iff_add_pos`),
{lit}`a = b + d` for positive Nat {lit}`d`.

By Proposition ({lean}`Nat.succ_eq_add_one`),
{lit}`a++ = a + 1 = b + d + 1`.

By Proposition ({lean}`Nat.add_pos_left`),
{lit}`d + 1` is positive.

By Proposition ({lean}`Nat.lt_iff_add_pos`),
{lit}`a++ > b`.

**Prove** no more than one of {lit}`a < b, a = b, a > b` is true.

If {lit}`a < b`,
then by Definition ({lean}`Nat.instLE`),
{lit}`a ≠ b`.

If {lit}`a > b`,
then by Definition ({lean}`Nat.instLE`),
{lit}`a ≠ b`.

If {lit}`a < b` and {lit}`a > b`,
then by Proposition ({lean}`Nat.ge_antisymm`),
{lit}`a = b`.
Contradiction.

Thus no more than one of {lit}`a < b, a = b, a > b` is true.
-/
theorem Nat.trichotomous (a b : Nat) : a < b ∨ a = b ∨ a > b := by
  induction a with
  | zero =>
      rw [show Nat.zero = 0 from rfl]
      have h : 0 ≤ b := Nat.zero_le _
      tauto
  | succ =>
      sorry

theorem Nat.trichotomous' (a b : Nat) : a < b ∨ a = b ∨ a > b := by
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
