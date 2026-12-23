import Lean4.Analysis.Peano

namespace CHAPTER2

/-! # Addition -/

/--
**Definition** ({lean}`Nat.add`).
Let {lit}`n, m` be Nats.
Define {lit}`0 + m := m` and {lit}`(n++) + m := (n + m)++`,
where {lit}`a₀ = m`, {lit}`aₙ = n + m` and {lit}`aₙ₊₊ = fₙ(aₙ) = (aₙ)++`.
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
  rw [← Nat.zero_succ, Nat.succ_add, Nat.zero_add]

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
  rw [← Nat.one_succ, Nat.succ_add, Nat.one_add]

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
  rw [← Nat.zero_succ, Nat.add_succ, Nat.add_zero]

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
      apply Nat.succ_cancel at habc -- rw rewrite exprs using equalities or ↔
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
      tauto -- right; exact hn'
    . rw [← ne_eq] at h'
      have h₁ : n ≠ m := by
        by_contra h₂
        rw [h₂] at hn'
        nth_rw 1 [← Nat.add_zero m] at hn'
        apply Nat.add_left_cancel at hn'
        rw [eq_comm] at hn'
        contradiction
      tauto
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

/--
**Proposition** ({lean}`Nat.trichotomous`).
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

If {lit}`a = b`, then by Proposition ({lean}`Nat.succ_gt_self`),
{lit}`a++ > a = b`.

If {lit}`a > b`,
then by Proposition ({lean}`Nat.succ_gt_self`) and Proposition ({lean}`Nat.not_lt_of_gt`),
{lit}`a++ > a > b`.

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
      rw [Nat.le_iff_lt_or_eq] at h
      tauto
  | succ a ih =>
      obtain h₁ | h₂ | h₃ := ih
      . rw [Nat.lt_iff_succ_le, Nat.le_iff_lt_or_eq] at h₁
        tauto
      . have h : a++ > b := by
          rw [h₂]
          exact Nat.succ_gt_self _
        tauto
      . have h : a++ > b := Nat.lt_of_le_of_lt h₃.1 (Nat.succ_gt_self _)
        tauto

/--
**Lemma** ({lean}`Nat.ge_zero`).
{lit}`n ≥ 0`.
-/
lemma Nat.ge_zero (n : Nat) : n ≥ 0 := by
  rw [Nat.ge_iff_le, Nat.le_iff]
  use n
  rw [Nat.zero_add]

/--
**Lemma** ({lean}`Nat.pos_gt_zero`).
{lit}`n.isPos → 0 > n`.
-/
lemma Nat.pos_gt_zero {n : Nat} (h: n.isPos) : n > 0 := by
  rw [Nat.isPos_iff, ne_comm] at h
  exact ⟨Nat.ge_zero _, h⟩

/--
**Lemma** ({lean}`Nat.le_iff_lt_succ`).
{lit}`a ≤ b` if and only if {lit}`a < b++`.

_Proof_.

**Prove** {lit}`a ≤ b → a < b++ `.

By Proposition ({lean}`Nat.succ_gt_self`),
{lit}`b < b++`.

By Proposition ({lean}`Nat.lt_of_le_of_lt`),
{lit}`a < b++`.

**Prove** {lit}`a < b++ → a ≤ b`.

By Proposition ({lean}`Nat.lt_iff_succ_le`),
{lit}`a++ ≤ b++`.

By Proposition ({lean}`Nat.add_ge_add_right`),
{lit}`a ≤ b`.

Thus {lit}`a ≤ b ↔ a < b++`.
-/
lemma Nat.le_iff_lt_succ (a b : Nat) : a ≤ b ↔ a < b++ := by
  apply Iff.intro
  . intro h
    have h' : b < b++ := Nat.succ_gt_self _
    exact Nat.lt_of_le_of_lt h h'
  . intro h
    rw [Nat.lt_iff_succ_le] at h
    simp only [Nat.succ_eq_add_one] at h
    rw [← Nat.ge_iff_le, ← Nat.add_ge_add_right, Nat.ge_iff_le] at h
    exact h

/--
**Proposition** ({lean}`Nat.strong_induction`).
Let {lit}`m₀` be Nat and {lit}`P(m)` be a property pertaining to Nat {lit}`m`.
Suppose for each {lit}`m ≥ m₀`, {lit}`(∀ m₀ ≤ m' < m, P(m')) → P(m)`.
Then {lit}`P(m)` is true for all {lit}`m ≥ m₀`.

_Proof_.

Let {lit}`Q(n)` be a property that {lit}`P(m)` is true for all {lit}`m₀ ≤ m < n`.

Induct on {lit}`n`.

For base case {lit}`n = 0`,
prove {lit}`Q(0)` such that {lit}`P(m)` is true for all {lit}`m₀ ≤ m < 0`.

By Lemma ({lean}`Nat.ge_zero`),
{lit}`m ≥ 0`.

By Definition ({lean}`Nat.instLE`),
{lit}`m < 0 → m ≤ 0 ∧ m ≠ 0`.

By Proposition ({lean}`Nat.ge_antisymm`),
{lit}`m ≤ 0 ∧ m ≥ 0 → m = 0`.

Contradiction.

Suppose inductively that {lit}`Q(n)` such that
{lit}`P(m)` is true for all {lit}`m₀ ≤ m < n`.

Prove {lit}`Q(n++)` such that
{lit}`P(m)` is true for all {lit}`m₀ ≤ m < n++`.

By Lemma ({lean}`Nat.le_iff_lt_succ`),
{lit}`m ≤ n`.

When {lit}`m₀ ≤ m < n`,
by induction hypothesis,
{lit}`P(m)` is true for all {lit}`m₀ ≤ m < n`.

When {lit}`m = n`,
by implication and induction hypothesis,
{lit}`P(n)` is true.

This closes the induction.

For any {lit}`m₀ ≤ m`,
by Proposition ({lean}`Nat.succ_gt_self`),
let {lit}`n = m++ > m`.

Then {lit}`Q(n)` is true such that {lit}`P(m)` is true for all {lit}`m₀ ≤ m < m++`.
-/
theorem Nat.strong_induction {m₀:Nat} {P: Nat → Prop}
  (hind: ∀ m, m ≥ m₀ → (∀ m', (m₀ ≤ m' ∧ m' < m) → P m') → P m) :
  -- Q m := (∀ m', (m₀ ≤ m' ∧ m' < m) → P m')
    ∀ m, m ≥ m₀ → P m := by -- Q m already include m₀ ≤ m'
    let Q (n : Nat) : Prop := ∀ m, (m₀ ≤ m ∧ m < n) → P m
    have hQ : ∀ n, Q n := by
      intro n
      induction n with
      | zero =>
          rw [show Nat.zero = 0 from rfl]
          intro m hm
          have h : m ≥ 0 := Nat.ge_zero _
          have : m = 0 := Nat.ge_antisymm h hm.2.1
          have : m ≠ 0 := hm.2.2
          contradiction
      | succ n ih =>
          intro m hm
          have h : m ≤ n := (Nat.le_iff_lt_succ _ _).mpr hm.2
          by_cases h' : m = n
          . subst m
            exact hind n hm.1 ih
          . apply ih
            apply And.intro
            . exact hm.1
            . exact ⟨h, h'⟩
    intro m hm
    apply hQ (m++)
    apply And.intro
    . exact hm
    . exact Nat.succ_gt_self _

/--
**Exercise** ({lean}`Nat.backwards_induction`).
Let {lit}`n` be Nat and {lit}`P(m)` be a property such that
whenever {lit}`P(m++)` is true, {lit}`P(m)` is true.
Suppose that {lit}`P(n)` is true.
Prove that {lit}`P(m)` is true for all {lit}`m ≤ n`.

_Proof_.

Induct on {lit}`n`.

For base case {lit}`n = 0`,
prove {lit}`P(0) → P(m)` is true for all {lit}`m ≤ 0`.

Suppose {lit}`P(0)` is true.

By Lemma ({lean}`Nat.ge_zero`),
{lit}`m ≥ 0`.

By Proposition ({lean}`Nat.ge_antisymm`),
{lit}`m ≤ 0 ∧ m ≥ 0 → m = 0`.

{lit}`P(0)` is true.

Suppose inductively that {lit}`P(n) → P(m)` is true for all {lit}`m ≤ n`.

Prove {lit}`P(n++) → P(m)` is true for all {lit}`m ≤ n++`.

When {lit}`m ≤ n`,
by induction hypothesis, {lit}`P(m)` is true for all {lit}`m ≤ n`.

When {lit}`m = n++`,
{lit}`P(n++)` is true.

Thus {lit}`P(m)` is true for all {lit}`m ≤ n++`.

This closes the induction.
-/
theorem Nat.backwards_induction {n : Nat} {P : Nat → Prop}
  (hind : ∀ m, P (m++) → P m) (hn : P n) :
  ∀ m, m ≤ n → P m := by
  intro m hm
  induction n with
  | zero =>
      rw [show Nat.zero = 0 from rfl] at *
      have h : m ≥ 0 := Nat.ge_zero _
      have h' : m = 0 := Nat.ge_antisymm h hm
      rw [h']
      exact hn
  | succ n ih =>
      by_cases h : m = (n++)
      . rw [h]
        exact hn
      . have h₁ : m < n++ := ⟨hm, h⟩
        have h₂ : m ≤ n := (Nat.le_iff_lt_succ _ _).mpr h₁
        have h₃ : P n := hind n hn
        apply ih h₃
        exact h₂

/--
**Exercise** ({lean}`Nat.induction_from`).
Let {lit}`n` be Nat and {lit}`P(m)` be a property such that
whenever {lit}`P(m)` is true, {lit}`P(m++)` is true.
Prove that if {lit}`P(n)` is true,
then {lit}`P(m)` is true for all {lit}`m ≥ n`.

_Proof_.

Let {lit}`Q(a) := P(n + a)`.

Prove {lit}`Q(a)` is true for all {lit}`a ≥ 0`.

Induct on {lit}`a`.

Suppose inductively that {lit}`Q(a)` is true such that {lit}`P(n + a)` is true.

Prove {lit}`Q(a++)` is true such that {lit}`P(n + (a++))` is true.

By Lemma ({lean}`Nat.add_succ`),
{lit}`n + (a++) = (n + a)++`.

By induction hypothesis,
{lit}`P(n + a) → P((n + a)++)`.

This closes the induction.

Prove {lit}`m ≥ n → P(m)`.

By Definition ({lean}`Nat.instLE`),
{lit}`m = n + a`.

{lit}`Q(a) = P(n + a)` is true.
-/
theorem Nat.induction_from {n : Nat} {P : Nat → Prop}
  (hind : ∀ m, P m → P (m++)) : -- Q m := P m
  P n → ∀ m, m ≥ n → P m := by  -- Q a := P (n + a)
  intro h
  let Q (a : Nat) : Prop := P (n + a)
  have hQ : ∀ a, Q a := by
    intro a
    induction a with
    | zero =>
        rw [show Nat.zero = 0 from rfl]
        change P (n + 0)
        rw [Nat.add_zero]
        exact h
    | succ a ih =>
        change P (n + (a++))
        rw [Nat.add_succ]
        apply hind (n + a)
        exact ih
  intro m hm
  rw [Nat.ge_iff_le, Nat.le_iff] at hm
  obtain ⟨a, ha⟩ := hm
  rw [ha]
  apply hQ

end CHAPTER2
