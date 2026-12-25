/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Data.Nat.Notation
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.TypeStar

/-!
# Choosing an extremal object

A nonempty family has a member that is smallest for a measure in `ℕ`, and it has a largest one if
the measure is bounded. This file states both facts for families that are given by a predicate.

## Main results

* `exists_min_nat`: minimise a measure
* `exists_max_nat`: maximise a bounded measure

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Minimise a `ℕ`-valued measure over a nonempty family. -/
theorem exists_min_nat {α : Type*} (p : α → Prop) (f : α → ℕ) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → f a ≤ f b :=
  have ⟨a, ha, hmin⟩ := exists_minimalFor_of_wellFoundedLT p f h
  ⟨a, ha, fun b hb => (le_total (f a) (f b)).elim id (hmin hb)⟩

/-- Maximise a bounded `ℕ`-valued measure over a nonempty family. -/
theorem exists_max_nat {α : Type*} (p : α → Prop) (f : α → ℕ) (N : ℕ)
    (hbd : ∀ a, p a → f a ≤ N) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → f b ≤ f a := by
  obtain ⟨a, ha, hmin⟩ := exists_min_nat p (fun a => N - f a) h
  refine ⟨a, ha, fun b hb => ?_⟩
  have h1 : N - f a ≤ N - f b := hmin b hb
  have h2 := hbd b hb
  omega

end PaperLib.PerfectGraph
