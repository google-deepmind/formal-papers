/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.TypeStar

/-!
# Choosing an extremal object

Many proofs choose an object that is minimal or maximal for some measure, such as an optimal wheel
or a minimal connected set. This file gives the two forms used: minimise a measure in `ℕ` over a
nonempty family, or maximise a bounded measure.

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
    ∃ a, p a ∧ ∀ b, p b → f a ≤ f b := by
  classical
  have hne : {n : ℕ | ∃ a, p a ∧ f a = n}.Nonempty := by
    obtain ⟨a, ha⟩ := h
    exact ⟨f a, a, ha, rfl⟩
  obtain ⟨a, ha, hfa⟩ := Nat.sInf_mem hne
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hfa]
  exact Nat.sInf_le ⟨b, hb, rfl⟩

/-- Maximise a bounded `ℕ`-valued measure over a nonempty family. -/
theorem exists_max_nat {α : Type*} (p : α → Prop) (f : α → ℕ) (N : ℕ)
    (hbd : ∀ a, p a → f a ≤ N) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → f b ≤ f a := by
  classical
  have hne : {n : ℕ | ∃ a, p a ∧ f a = n}.Nonempty := by
    obtain ⟨a, ha⟩ := h
    exact ⟨f a, a, ha, rfl⟩
  have hbdd : BddAbove {n : ℕ | ∃ a, p a ∧ f a = n} := by
    refine ⟨N, ?_⟩
    rintro n ⟨a, ha, rfl⟩
    exact hbd a ha
  obtain ⟨a, ha, hfa⟩ := Nat.sSup_mem hne hbdd
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hfa]
  exact le_csSup hbdd ⟨b, hb, rfl⟩

/-- Every subset of a finite type has at most `Nat.card V` elements. This is the bound that
makes `exists_max_nat` applicable to a family of vertex sets. -/
theorem ncard_le_card {V : Type*} [Finite V] (S : Set V) : S.ncard ≤ Nat.card V :=
  Set.ncard_le_card S

end PaperLib.PerfectGraph
