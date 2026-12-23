import Lean4.Analysis.Add

namespace CHAPTER2

/-! # Multiplication -/

/--
**Definition** ({lean}`Nat.mul`).
Let {lit}`n, m` be Nats.
Define {lit}`0 × m := 0` and {lit}`(n++) × m := (n × m) + m`,
where {lit}`a₀ = 0`, {lit}`aₙ = n × m` and {lit}`aₙ₊₊ = fₙ(aₙ) = aₙ + m`.
-/
def Nat.mul (n m : Nat) : Nat := Nat.recurse (fun _ prod => prod + m) 0 n

/-- Allow {lit}`*` to be used for Nat mul. -/
instance Nat.instMul : Mul Nat where
  mul := Nat.mul

theorem Nat.zero_mul (m : Nat) : 0 * m = 0 :=
  Nat.recurse_zero (fun _ prod => prod + m) _

theorem Nat.succ_mul (n m : Nat) : (n++) * m = n * m + m :=
  Nat.recurse_succ (fun _ prod => prod + m) _ _

/--
**Proposition** ({lean}`Nat.one_mul'`).
{lit}`1 × m = 0 + m`.

_Proof_.

By Definition ({lean}`Nat.num`),
{lit}`1 = 0++`.

By Definition ({lean}`Nat.mul`),
{lit}`(0++) × m = 0 × m + m = 0 + m`.
-/
theorem Nat.one_mul' (m : Nat) : 1 * m = 0 + m := by
  rw [← Nat.zero_succ, Nat.succ_mul, Nat.zero_mul]

theorem Nat.one_mul (m : Nat) : 1 * m = m := by
  rw [Nat.one_mul', Nat.zero_add]

/--
**Proposition** ({lean}`Nat.two_mul`).
{lit}`2 × m = m + m`.

_Proof_.

By Definition ({lean}`Nat.num`),
{lit}`2 = 1++`.

By Definition ({lean}`Nat.mul`) and Proposition ({lean}`Nat.one_mul`),
{lit}`(1++) × m = 1 × m + m = m + m`.
-/
theorem Nat.two_mul (m : Nat) : 2 * m = m + m := by
  rw [← Nat.one_succ, Nat.succ_mul, Nat.one_mul', Nat.zero_add]

/--
**Lemma** ({lean}`Nat.mul_zero`).
Then {lit}`n × 0 = 0`.

_Proof_.

Induct on {lit}`n`.

For base case {lit}`n = 0`,
prove {lit}`0 × 0 = 0`.

By Definition ({lean}`Nat.mul`),
{lit}`0 × 0 = 0`.

Suppose inductively that {lit}`n × 0 = 0`.

Prove {lit}`(n++) × 0 = 0`.

By Definition ({lean}`Nat.mul`),
{lit}`(n++) × 0 = n × 0 + 0`.

By induction hypothesis,
{lit}`n × 0 + 0 = 0`.

This closes the induction.
-/
lemma Nat.mul_zero (n : Nat) : n * 0 = 0 := by
  induction n with
  | zero      => rw [show Nat.zero = 0 from rfl, Nat.zero_mul]
  | succ n ih => rw [Nat.succ_mul, ih, Nat.zero_add]

/--
**Lemma** ({lean}`Nat.mul_succ`).
Then {lit}`n × (m++) = n × m + n`.

_Proof_.

Induct on {lit}`n`.

For base case {lit}`n = 0`,
prove {lit}`0 × (m++) = 0 × m + 0`.

By Definition ({lean}`Nat.mul`),
{lit}`0 = 0`.

Suppose inductively that {lit}`n × (m++) = n × m + n`.

Prove {lit}`(n++) × (m++) = (n++) × m + (n++)`.

By Definition ({lean}`Nat.mul`),
{lit}`(n++) × (m++) = n × (m++) + (m++)` and
{lit}`(n++) × m + (n++) = n × m + m + (n++)`

By induction hypothesis,
{lit}`n × (m++) + (m++) = n × m + n + (m++)`.

By Lemma ({lean}`Nat.add_succ`),
{lit}`m + (n++) = n + (m++) = (n + m)++`.

This closes the induction.
-/
lemma Nat.mul_succ (n m : Nat) : n * (m++) = n * m + n := by
  induction n with
  | zero =>
      rw [show Nat.zero = 0 from rfl]
      simp only [Nat.zero_mul]
      rw [Nat.zero_add]
  | succ n ih =>
      simp only [Nat.succ_mul]
      rw [ih]
      simp only [Nat.add_succ]
      rw [Nat.add_assoc, Nat.add_comm n, ← Nat.add_assoc]

/--
**Lemma** ({lean}`Nat.mul_comm`).
Let {lit}`n, m` be Nats.
Then {lit}`n × m = m × n`.

_Proof_.

Induct on {lit}`n`.

For base case {lit}`n = 0`,
prove {lit}`0 × m = m × 0`.

By Definition ({lean}`Nat.mul`) and Lemma ({lean}`Nat.mul_zero`),
{lit}`0 × m = m × 0 = 0`.

Suppose inductively that {lit}`n × m = m × n`.

Prove {lit}`(n++) × m = m × (n++)`.

By Definition ({lean}`Nat.mul`),
{lit}`(n++) × m = n × m + m`.

By Lemma ({lean}`Nat.mul_succ`),
{lit}`m × (n++) = m × n + m`.

By induction hypothesis,
{lit}`(n++) × m = m × (n++)`.

This closes the induction.
-/
lemma Nat.mul_comm (n m : Nat) : n * m = m * n := by
  induction n with
  | zero      => rw [show Nat.zero = 0 from rfl, Nat.zero_mul, Nat.mul_zero]
  | succ n ih => rw [Nat.succ_mul, Nat.mul_succ, ih]

/--
**Lemma** ({lean}`Nat.mul_one`).
{lit}`m × 1 = m`.

_Proof_.

By Lemma ({lean}`Nat.mul_comm`) and Proposition ({lean}`Nat.one_mul`),
{lit}`m × 1 = 1 × m = m`.
-/
theorem Nat.mul_one (m: Nat) : m * 1 = m := by
  rw [Nat.mul_comm, Nat.one_mul]

/--
**Lemma** ({lean}`Nat.pos_mul_pos`).
Let {lit}`n, m` be Nats.
If {lit}`n, m` are both positive, then {lit}`nm` is positive.

_Proof_.

By Proposition ({lean}`Nat.uniq_succ_eq`),
{lit}`n = b++`.

By Definition ({lean}`Nat.mul`),
{lit}`nm = (b++)m = bm + m`.

By Proposition ({lean}`Nat.add_pos_right`),
{lit}`bm + m` is positive.
-/
lemma Nat.pos_mul_pos {n m : Nat} (h₁ : n.isPos) (h₂ : m.isPos) : (n * m).isPos := by
  apply Nat.uniq_succ_eq at h₁
  obtain ⟨b, hb, _⟩ := h₁
  rw [← hb]
  rw [Nat.succ_mul]
  exact Nat.add_pos_right _ h₂

/--
**Lemma** ({lean}`Nat.mul_eq_zero`).
Let {lit}`n, m` be Nats.
Then {lit}`nm = 0` if and only if {lit}`n = 0` or {lit}`m = 0`.

_Proof_.

**Prove** {lit}`nm = 0 → n = 0 ∨ m = 0`.

Suppose for contradiction that both {lit}`n, m` are positive.

By Lemma ({lean}`Nat.pos_mul_pos`),
{lit}`nm` is positive.

Contradiction.

Thus either {lit}`n = 0` or {lit}`m = 0`.

**Prove** {lit}`n = 0 ∨ m = 0 → nm = 0`.

If {lit}`n = 0`,
by Definition ({lean}`Nat.zero_mul`),
{lit}`nm = 0`.

If {lit}`m = 0`,
by Lemma ({lean}`Nat.mul_zero`),
{lit}`nm = 0`.
-/
lemma Nat.mul_eq_zero {n m : Nat} : n * m = 0 ↔ n = 0 ∨ m = 0 := by
  apply Iff.intro
  . intro h
    by_contra h'
    simp only [not_or, ← ne_eq] at h'
    have : n * m ≠ 0 := Nat.pos_mul_pos h'.1 h'.2
    contradiction
  . intro h
    obtain h₁ | h₂ := h
    . rw [h₁, Nat.zero_mul]
    . rw [h₂, Nat.mul_zero]

/--
**Proposition** ({lean}`Nat.mul_add`).
Let {lit}`a, b, c` be Nats.
Then {lit}`a(b + c) = ab + ac`.

_Proof_.

Induct on {lit}`a`.

For base case {lit}`a = 0`,
prove {lit}`0 × (b + c) = 0 × b + 0 × c`.

By Definition ({lean}`Nat.mul`),
{lit}`0 × (b + c) = 0 × b + 0 × c = 0`.

Suppose inductively that {lit}`a(b + c) = ab + ac`.

Prove {lit}`(a++)(b + c) = (a++)b + (a++)c`.

By Definition ({lean}`Nat.mul`),
{lit}`(a++)(b + c) = a(b + c) + (b + c)` and
{lit}`(a++)b + (a++)c = (ab + b) + (ac + c)`.

By induction hypothesis,
{lit}`a(b + c) + (b + c) = ab + ac + (b + c)`.

This closes the induction.
-/
theorem Nat.mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction a with
  | zero =>
      rw [show Nat.zero = 0 from rfl]
      simp only [Nat.zero_mul]
      rw [Nat.zero_add]
  | succ a ih =>
      simp only [Nat.succ_mul]
      rw [ih]
      rw [Nat.add_assoc, ← Nat.add_assoc (a * c), Nat.add_comm (a * c), Nat.add_assoc, Nat.add_assoc]

/--
**Proposition** ({lean}`Nat.add_mul`).
{lit}`(a + b)c = ac + bc`.

By Lemma ({lean}`Nat.mul_comm`) and Proposition ({lean}`Nat.mul_add`),
{lit}`(a + b)c = c(a + b) = ca + cb = ac + bc`.
-/
theorem Nat.add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add]
  simp only [Nat.mul_comm]

/--
Proposition ({lean}`Nat.mul_assoc`).
Let {lit}`a, b, c` be Nats.
Then {lit}`(ab)c = a(bc)`.

_Proof_.

Induct on {lit}`a`.

For base case {lit}`a = 0`,
prove {lit}`(0 × b) × c = 0 × (b × c)`.

By Definition ({lean}`Nat.mul`),
{lit}`(0 × b) × c = 0 × (b × c) = 0`.

Suppose inductively that {lit}`(ab)c = a(bc)`.

Prove {lit}`((a++)b)c = (a++)(bc)`.

By Definition ({lean}`Nat.mul`) and Proposition ({lean}`Nat.add_mul`),
{lit}`((a++)b)c = (ab + b)c = (ab)c + bc` and
{lit}`(a++)(bc) = a(bc) + bc`.

By induction hypothesis,
{lit}`((a++)b)c = (a++)(bc)`.

This closes the induction.
-/
theorem Nat.mul_assoc (a b c: Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero =>
      rw [show Nat.zero = 0 from rfl]
      simp only [Nat.zero_mul]
  | succ a ih =>
      simp only [Nat.succ_mul]
      rw [Nat.add_mul, ih]

/--
Proposition ({lean}`Nat.mul_lt_mul_of_pos_right`).
Let {lit}`a, b, c` be Nats such that {lit}`a < b` and {lit}`c` is positive.
Then {lit}`ac < bc`.

_Proof_.

By Proposition ({lean}`Nat.lt_iff_add_pos`),
{lit}`b = a + d` and {lit}`d` is positive.

By Proposition ({lean}`Nat.add_mul`),
Then {lit}`bc = (a + d)c = ac + dc`.

By Proposition ({lean}`Nat.pos_mul_pos`),
{lit}`dc` is positive.

By Proposition ({lean}`Nat.lt_iff_add_pos`),
{lit}`ac < bc`.
-/
theorem Nat.mul_lt_mul_of_pos_right {a b c: Nat}
  (h: a < b) (hc: c.isPos) : a * c < b * c := by
  rw [Nat.lt_iff_add_pos] at h -- rw rewrite exprs using equalities or ↔
  obtain ⟨d, hd, h₁⟩ := h
  have h₂ : b * c = (a + d) * c := by
    rw [h₁]
  rw [Nat.add_mul] at h₂
  have h₃ : (d * c).isPos := Nat.pos_mul_pos hd hc
  rw [Nat.lt_iff_add_pos]
  use (d * c)

theorem Nat.mul_gt_mul_of_pos_right {a b c: Nat}
  (h: a > b) (hc: c.isPos) : a * c > b * c := Nat.mul_lt_mul_of_pos_right h hc

theorem Nat.mul_lt_mul_of_pos_left {a b c: Nat}
  (h: a < b) (hc: c.isPos) : c * a < c * b := by
  simp only [Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_right h hc

theorem Nat.mul_gt_mul_of_pos_left {a b c: Nat}
  (h: a > b) (hc: c.isPos) : c * a > c * b := Nat.mul_lt_mul_of_pos_left h hc

/--
**Lemma** ().
Let {lit}`a, b, c` be Nats such that {lit}`ac = bc` and {lit}`c` is positive.
Then {lit}`a = b`.

_Proof_.

Suppose for contradiction that {lit}`a ≠ b`.

By Proposition ({lean}`Nat.trichotomous`),
{lit}`a < b ∨ a > b`.

If {lit}`a < b`,
by Proposition ({lean}`Nat.mul_lt_mul_of_pos_right`),
{lit}`ac < bc`.

Contradiction.

If {lit}`a > b`,
by Proposition ({lean}`Nat.mul_gt_mul_of_pos_right`),
{lit}`ac > bc`.

Contradiction.

Thus {lit}`a = b`.
-/
lemma Nat.mul_cancel_right {a b c : Nat}
  (h : a * c = b * c) (hc : c.isPos) : a = b := by
  by_contra h₁
  have h₂ : a < b ∨ a = b ∨ a > b := Nat.trichotomous _ _
  have h₃ : a < b ∨ a > b := by tauto
  obtain h' | h' := h₃
  . have h₄ : a * c < b * c := Nat.mul_lt_mul_of_pos_right h' hc
    have : a * c ≠ b * c := h₄.2
    contradiction
  . have h₄ : a * c > b * c := Nat.mul_gt_mul_of_pos_right h' hc
    have : a * c ≠ b * c := h₄.2.symm
    contradiction

/--
**Proposition** ({lean}`Nat.exists_div_mod`).
Let {lit}`n` be Nat and {lit}`q` be positive Nat.
Then there exists Nats {lit}`m, r` such that
{lit}`0 ≤ r < q` and {lit}`n = mq + r`.

_Proof_.

Induct on {lit}`n`.

For base case {lit}`n = 0`,
prove there exists Nats {lit}`m, r` such that
{lit}`0 ≤ r < q` and {lit}`0 = mq + r`.

Let {lit}`m = 0` and {lit}`r = 0`.

Then by Proposition ({lean}`Nat.zero_mul`) and Lemma ({lean}`Nat.add_zero`),
{lit}`0 = 0 + 0`.

Suppose inductively that there exists Nats {lit}`m', r'` such that
{lit}`0 ≤ r' < q` and {lit}`n = m'q + r'`.

Prove there exists Nats {lit}`m, r` such that
{lit}`0 ≤ r < q` and {lit}`n++ = mq + r`.

By induction hypothesis and Lemma ({lean}`Nat.add_succ`),
{lit}`n++ = (m'q + r')++ = m'q + (r'++)`.

By Proposition ({lean}`Nat.lt_iff_succ_le`),
{lit}`0 ≤ r'++ ≤ q`.

If {lit}`r'++ < q`,
then {lit}`n++ = m'q + (r'++) = mq + r`.

If {lit}`r'++ = q`,
then by Proposition ({lean}`Nat.add_mul`) and Definition ({lean}`Nat.add`),
{lit}`n++ = m'q + q = (m' + 1)q + 0 = mq + r`.

This closes the induction.
-/
theorem Nat.exists_div_mod (n : Nat) {q : Nat} (hq : q.isPos) :
  ∃ m r : Nat, 0 ≤ r ∧ r < q ∧ n = m * q + r := by
  have : 0 < q := Nat.pos_gt_zero hq
  induction n with
  | zero =>
      rw [show Nat.zero = 0 from rfl]
      use 0, 0
      tauto
  | succ n ih =>
      obtain ⟨m', r', h₁, h₂, h₃⟩ := ih
      have h₄ : n++ = (m' * q + r')++ := by
        rw [h₃]
      rw [← Nat.add_succ] at h₄
      rw [Nat.lt_iff_succ_le] at h₂
      by_cases h₅ : r'++ = q
      . rw [h₅] at h₄
        nth_rw 2 [← Nat.one_mul q] at h₄
        rw [← Nat.add_mul] at h₄
        use m' + 1, 0
        rw [Nat.add_zero]
        tauto
      . use m', (r'++)
        have : 0 ≤ r'++ := Nat.ge_zero _
        have : r'++ < q := ⟨h₂, h₅⟩
        tauto

/--
**Definition** ({lean}`Nat.pow`).
Let {lit}`n, m` be Nats.
Define {lit}`m⁰ := 1` and {lit}`mⁿ⁺⁺ := mⁿ × m`,
where {lit}`a₀ = 1`, {lit}`aₙ = mⁿ` and {lit}`aₙ₊₊ = fₙ(aₙ) = aₙ × m`.
-/
def Nat.pow (m n : Nat) : Nat := Nat.recurse (fun _ pow => pow * m) 1 n

instance Nat.instPow : HomogeneousPow Nat where
  pow := Nat.pow

theorem Nat.pow_zero (m : Nat) : m ^ 0 = 1 :=
  Nat.recurse_zero (fun _ pow => pow * m) _

theorem Nat.zero_pow_zero : (0 : Nat) ^ 0 = 1 :=
  Nat.pow_zero _

theorem Nat.pow_succ (m n : Nat) : m ^ (n++) = m ^ n * m :=
  Nat.recurse_succ (fun _ pow => pow * m) _ _

/--
**Proposition** ({lean}`Nat.pow_one`).
{lit}`m ^ 1 = m`.

_Proof_.

By Proposition ({lean}`Nat.zero_succ`),
{lit}`1 = 0++`.

By Definition ({lean}`Nat.pow`) and Proposition ({lean}`Nat.one_mul`),
{lit}`m ^ (0++) = m ^ 0 × m = 1 × m = m`.
-/
theorem Nat.pow_one (m : Nat) : m ^ 1 = m := by
  rw [← Nat.zero_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

/--
**Proposition** ({lean}`Nat.sq_add_eq`).
Let {lit}`a, b` be Nats.
Then {lit}`(a + b) ^ 2 = a ^ 2 + 2ab + b ^ 2`.

_Proof_.

By Proposition ({lean}`Nat.one_succ`),
{lit}`2 = 1++`.

By Definition ({lean}`Nat.pow`) and Proposition ({lean}`Nat.pow_one`),
{lit}`(a + b) ^ (1++) = (a + b) ^ 1 × (a + b) = (a + b) × (a + b)`.

By Proposition ({lean}`Nat.add_mul`) and Proposition ({lean}`Nat.mul_add`),
{lit}`(a + b) × (a + b) = a(a + b) + b(a + b) = aa + ab + ba + bb`.

By Proposition ({lean}`Nat.add_comm`),
{lit}`aa + ab + ba + bb = aa + ab + ab + bb`.
-/
theorem Nat.sq_add_eq (a b: Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  rw [Nat.mul_assoc, Nat.two_mul]
  simp only [← Nat.one_succ, Nat.pow_succ, Nat.pow_one]
  simp only [Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm b, Nat.add_assoc, ← Nat.add_assoc (a * b), Nat.add_assoc (a * a)]

end CHAPTER2
