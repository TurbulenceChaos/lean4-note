module
import Mathlib.Tactic

/-!
# Introduction

[Analysis](https://github.com/teorth/analysis)
-/

/-! # Analysis I, Section 2.1: The Peano Axioms -/

namespace Analysis

/-! Assumption 2.6 (Existence of natural numbers). -/

inductive Nat where
| zero : Nat
| succ : Nat → Nat
deriving Repr, DecidableEq  -- this allows `decide` to work on `Nat`

end Analysis
