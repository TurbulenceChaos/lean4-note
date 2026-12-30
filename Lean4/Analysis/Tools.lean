import Mathlib.Tactic

#check existsUnique_of_exists_of_unique

#check ExistsUnique.exists

#check ExistsUnique.unique

#check ExistsUnique.intro

noncomputable def ExistsUnique.choose
  {a : Sort*} {p : a → Prop} (h : ∃! x, p x) : a := h.exists.choose

theorem ExistsUnique.choose_spec
  {a : Sort*} {p : a → Prop} (h : ∃! x, p x) :
  p h.choose := h.exists.choose_spec

theorem ExistsUnique.choose_eq
  {a : Sort*} {p : a → Prop} (h : ∃! x, p x) {x : a} (hx : p x) :
  h.choose = x := h.unique h.choose_spec hx

theorem ExistsUnique.choose_iff
  {a : Sort*} {p : a → Prop} (h : ∃! x, p x) (x : a) :
  p x ↔ x = h.choose := by
  apply Iff.intro
  . intro hx
    exact (h.choose_eq hx).symm
  . intro hx
    rw [hx]
    exact ExistsUnique.choose_spec h

theorem ExistsUnique.choose_eq_choose
  {a : Sort*} {p : a → Prop} (h : ∃! x, p x) :
  Exists.choose h = h.choose := by
  rw [← ExistsUnique.choose_iff]
  exact (Exists.choose_spec h).1
