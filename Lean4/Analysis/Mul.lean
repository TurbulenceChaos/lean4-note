import Lean4.Analysis.Add

namespace CHAPTER2

/-! # Multiplication -/

/--
**Definition** ({lean}`Nat.mul`).
Let {lit}`n, m` be Nats.
Define {lit}`0 × m := 0` and {lit}`(n++) × m := (n × m) + m`,
where {lit}`a₀ = 0`, {lit}`an = n × m` and {lit}`an++ = fn(an) = an + m`.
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
{lit}`2 × m = 0 + m + m`.

_Proof_.

By Definition ({lean}`Nat.num`),
{lit}`2 = 1++`.

By Definition ({lean}`Nat.mul`) and Proposition ({lean}`Nat.one_mul'`),
{lit}`(1++) × m = 1 × m + m = 0 + m + m`.
-/
theorem Nat.two_mul (m : Nat) : 2 * m = 0 + m + m := by
  rw [← Nat.one_succ, Nat.succ_mul, Nat.one_mul']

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
**Lemma** ({lean}`Nat.mul_eq_zero`).
Let {lit}`n, m` be Nats.
Then {lit}`n × m = 0` if and only if {lit}`n = 0` or {lit}`m = 0`.

_Proof_.

**Prove** {lit}`n × m = 0 → n = 0 ∨ m = 0`.

Induct on {lit}`n`.

For base case {lit}`n = 0`,
prove {lit}`0 × m = 0 → 0 = 0 ∨ m = 0`.

Suppose inductively that {lit}`n × m = 0 → n = 0 ∨ m = 0`.

Prove {lit}`(n++) × m = 0 → (n++) = 0 ∨ m = 0`.

By Definition ({lean}`Nat.mul`),
{lit}`(n++) × m = n × m + m = 0`.

By Proposition ({lean}`Nat.add_eq_zero`),
{lit}`n × m = 0 ∧ m = 0`.

This closes the induction.
-/
lemma Nat.mul_eq_zero {n m : Nat} : n * m = 0 ↔ n = 0 ∨ m = 0 := by
  apply Iff.intro
  . intro h
    induction n with
    | zero =>
        rw [show Nat.zero = 0 from rfl] at *
        tauto
    | succ n ih =>
        rw [Nat.succ_mul] at h
        apply Nat.add_eq_zero at h
        tauto
  . intro h
    obtain h₁ | h₂ := h
    . rw [h₁, Nat.zero_mul]
    . rw [h₂, Nat.mul_zero]

/--
**Lemma** ({lean}`Nat.pos_mul_pos`).
Let {lit}`n, m` be Nats.
If {lit}`n, m` are both positive, then {lit}`n × m` is positive.

_Proof_.

Suppose for contradiction that {lit}`n × m = 0`.

By Lemma ({lean}`Nat.mul_eq_zero`),
{lit}`n = 0 ∨ m = 0`.

Contradiction.

Thus {lit}`n × m` is positive.
-/
lemma Nat.pos_mul_pos {n m : Nat} (h₁ : n.isPos) (h₂ : m.isPos) : (n * m).isPos := by
  rw [Nat.isPos_iff] at *
  intro h
  rw [Nat.mul_eq_zero] at h
  obtain h₃ | h₄ := h
  . contradiction
  . contradiction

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

-/
theorem Nat.mul_lt_mul_of_pos_right {a b c: Nat}
  (h: a < b) (hc: c.isPos) : a * c < b * c := by
  sorry

end CHAPTER2
