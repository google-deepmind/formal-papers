/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Commuting Matrix Algebra Dimension Bounds

Defines the commuting-algebra generator growth constant
`PaperLib.Matrix.commutingGeneratorConst F m` over any field `F` and number of generators `m`,
establishes its fundamental supremum-bounding API and exact base-case values
`PaperLib.Matrix.commutingGeneratorConst_zero` and `PaperLib.Matrix.commutingGeneratorConst_one`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and states the exponential
lower-bound hypothesis `PaperLib.Matrix.CommutingAlgebraLowerBoundHyp` for `m ≥ 4`.

## Main definitions

* `PaperLib.Matrix.commutingGeneratorConst`: supremum of
  `Module.finrank F (Algebra.adjoin F (Set.range A)) / n` over all `n ≥ 1` and pairwise commuting
  `m`-tuples `A : Fin m → Matrix (Fin n) (Fin n) F`.
* `PaperLib.Matrix.CommutingAlgebraLowerBoundHyp`: lower-bound hypothesis
  `4 ≤ m → (Nat.choose (m - 2) ((m - 2) / 2) : ℝ) ≤ commutingGeneratorConst F m`.

## Main results

* `PaperLib.Matrix.commutingGeneratorConst_def`,
  `PaperLib.Matrix.div_le_commutingGeneratorConst`,
  `PaperLib.Matrix.commutingGeneratorConst_le`,
  `PaperLib.Matrix.commutingGeneratorConst_nonneg`: unfolding, upper-bound, lower-bound, and
  nonnegativity API for `commutingGeneratorConst`.
* `PaperLib.Matrix.commutingAlgebraLowerBoundHyp_def`,
  `PaperLib.Matrix.commutingAlgebraLowerBoundHyp_iff`: unfolding and characterization of
  `CommutingAlgebraLowerBoundHyp`.
* `PaperLib.Matrix.commutingGeneratorConst_zero`,
  `PaperLib.Matrix.commutingGeneratorConst_one`: exact base cases `commutingGeneratorConst F 0 = 1`
  and `commutingGeneratorConst F 1 = 1` proved via `Subalgebra.finrank_bot` and Cayley–Hamilton
  (`Matrix.aeval_eq_aeval_mod_charpoly`).

## References

* M. Gerstenhaber, *On Dominance and Varieties of Commuting Matrices*, Ann. of Math. (2) **73**
  (1961), 324–348, doi:10.2307/1970336.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/CBO9781139020411.
* Li, Luo, Song, and Zeng (2026), *Linear bounds and sharp exponential growth for commuting matrix
  algebra*, §3.3, eq. (17).
* Caihua Luo, Xu Song, Yilin Zeng, *Linear bound for commuting matrix algebra II*,
  arXiv:2611.11550 (2026) (source licensed under CC0 1.0).

## Tags

matrix algebra, commuting matrices, subalgebra dimension, Cayley-Hamilton
-/

public section

namespace PaperLib.Matrix

open Polynomial

section Definitions

/-- For a field `F` and generator count `m`, the supremum of the dimension-to-size ratio
`Module.finrank F (Algebra.adjoin F (Set.range A)) / n` over all `n ≥ 1` and all pairwise
commuting tuples `A : Fin m → Matrix (Fin n) (Fin n) F`. -/
noncomputable def commutingGeneratorConst (F : Type*) [Field F] (m : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (A : Fin m → _root_.Matrix (Fin n) (Fin n) F),
    (∀ i j, A i * A j = A j * A i) ∧
      r = (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) / (n : ℝ) }

/-- Unfolding lemma for `PaperLib.Matrix.commutingGeneratorConst`. -/
theorem commutingGeneratorConst_def (F : Type*) [Field F] (m : ℕ) :
    commutingGeneratorConst F m =
      sSup { r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (A : Fin m → _root_.Matrix (Fin n) (Fin n) F),
        (∀ i j, A i * A j = A j * A i) ∧
          r = (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) / (n : ℝ) } := by
  rfl

/-- If the set of dimension-to-size ratios is bounded above, then any pairwise commuting
`m`-tuple `A` of `n × n` matrices (`n ≥ 1`) satisfies
`finrank F (Algebra.adjoin F (Set.range A)) / n ≤ commutingGeneratorConst F m`. -/
theorem div_le_commutingGeneratorConst {F : Type*} [Field F] {m n : ℕ} (hn : 1 ≤ n)
    (A : Fin m → _root_.Matrix (Fin n) (Fin n) F) (hcomm : ∀ i j, A i * A j = A j * A i)
    (hbdd : BddAbove { r : ℝ | ∃ (k : ℕ) (_ : 1 ≤ k)
      (B : Fin m → _root_.Matrix (Fin k) (Fin k) F), (∀ i j, B i * B j = B j * B i) ∧
        r = (Module.finrank F (Algebra.adjoin F (Set.range B)) : ℝ) / (k : ℝ) }) :
    (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) / (n : ℝ) ≤
      commutingGeneratorConst F m :=
  le_csSup hbdd ⟨n, hn, A, hcomm, rfl⟩

/-- Upper-bound criterion for `PaperLib.Matrix.commutingGeneratorConst`: if `0 ≤ c` and every
pairwise commuting `m`-tuple of `n × n` matrices (`n ≥ 1`) satisfies `finrank / n ≤ c`, then
`commutingGeneratorConst F m ≤ c`. -/
theorem commutingGeneratorConst_le {F : Type*} [Field F] {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ A : Fin m → _root_.Matrix (Fin n) (Fin n) F,
      (∀ i j, A i * A j = A j * A i) →
        (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) / (n : ℝ) ≤ c) :
    commutingGeneratorConst F m ≤ c := by
  refine Real.sSup_le ?_ hc
  rintro r ⟨n, hn, A, hcomm, rfl⟩
  exact h n hn A hcomm

/-- The commuting-algebra generator constant `PaperLib.Matrix.commutingGeneratorConst F m` is
always nonnegative. -/
theorem commutingGeneratorConst_nonneg (F : Type*) [Field F] (m : ℕ) :
    0 ≤ commutingGeneratorConst F m := by
  refine Real.sSup_nonneg' ⟨_, ⟨1, le_rfl, (fun _ ↦ 0), fun _ _ ↦ by simp, rfl⟩, ?_⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Lower-bound hypothesis on the commuting-algebra generator constant
`PaperLib.Matrix.commutingGeneratorConst F m` for `m ≥ 4`:
`(Nat.choose (m - 2) ((m - 2) / 2) : ℝ) ≤ commutingGeneratorConst F m`
(Li, Luo, Song, and Zeng (2026), *"Linear bounds and sharp exponential growth for commuting matrix
algebra"*, §3.3, eq. (17)). -/
def CommutingAlgebraLowerBoundHyp (F : Type*) [Field F] (m : ℕ) : Prop :=
  4 ≤ m → (Nat.choose (m - 2) ((m - 2) / 2) : ℝ) ≤ commutingGeneratorConst F m

/-- Unfolding lemma for `PaperLib.Matrix.CommutingAlgebraLowerBoundHyp`. -/
theorem commutingAlgebraLowerBoundHyp_def (F : Type*) [Field F] (m : ℕ) :
    CommutingAlgebraLowerBoundHyp F m =
      (4 ≤ m → (Nat.choose (m - 2) ((m - 2) / 2) : ℝ) ≤ commutingGeneratorConst F m) := by
  rfl

/-- Characterization of `PaperLib.Matrix.CommutingAlgebraLowerBoundHyp`. -/
theorem commutingAlgebraLowerBoundHyp_iff (F : Type*) [Field F] (m : ℕ) :
    CommutingAlgebraLowerBoundHyp F m ↔
      (4 ≤ m → (Nat.choose (m - 2) ((m - 2) / 2) : ℝ) ≤ commutingGeneratorConst F m) := by
  rfl

end Definitions

section BaseCases

private lemma matrix_nontrivial_of_one_le {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (_root_.Matrix (Fin n) (Fin n) F) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

private lemma finrank_adjoin_singleton_le {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (M : _root_.Matrix (Fin n) (Fin n) F) :
    Module.finrank F (Algebra.adjoin F ({M} : Set (_root_.Matrix (Fin n) (Fin n) F))) ≤ n := by
  classical
  let S : Submodule F (_root_.Matrix (Fin n) (Fin n) F) :=
    Submodule.span F (Set.range fun k : Fin n ↦ M ^ (k : ℕ))
  have hle : (Algebra.adjoin F ({M} : Set (_root_.Matrix (Fin n) (Fin n) F))).toSubmodule ≤ S := by
    intro x hx
    change x ∈ Algebra.adjoin F ({M} : Set (_root_.Matrix (Fin n) (Fin n) F)) at hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, hp⟩ := hx
    rw [← hp]
    change Polynomial.aeval M p ∈ S
    rw [_root_.Matrix.aeval_eq_aeval_mod_charpoly M p]
    have hdeg : M.charpoly.natDegree = n := by
      simp
    have hne : M.charpoly ≠ 1 := by
      intro h1
      have h0 : M.charpoly.natDegree = 0 := by simp [h1]
      omega
    have hlt : (p %ₘ M.charpoly).natDegree < n := by
      simpa [hdeg] using Polynomial.natDegree_modByMonic_lt p M.charpoly_monic hne
    rw [Polynomial.aeval_eq_sum_range' hlt]
    refine Submodule.sum_mem S fun k hk ↦ ?_
    refine Submodule.smul_mem S _ (Submodule.subset_span ?_)
    exact ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩
  have hcard : Module.finrank F S ≤ n := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  exact (Submodule.finrank_mono hle).trans hcard

private lemma commutingGeneratorConst_eq_one_of_forall_le {F : Type*} [Field F] {m : ℕ}
    (hpt : ∀ (n : ℕ), 1 ≤ n → ∀ (A : Fin m → _root_.Matrix (Fin n) (Fin n) F),
      (∀ i j, A i * A j = A j * A i) →
        (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) / (n : ℝ) ≤ 1)
    (A₀ : Fin m → _root_.Matrix (Fin 1) (Fin 1) F)
    (hcomm₀ : ∀ i j, A₀ i * A₀ j = A₀ j * A₀ i)
    (hbot : Algebra.adjoin F (Set.range A₀) = ⊥) :
    commutingGeneratorConst F m = 1 := by
  have hle : commutingGeneratorConst F m ≤ 1 :=
    commutingGeneratorConst_le zero_le_one hpt
  have hbdd : BddAbove { r : ℝ | ∃ (k : ℕ) (_ : 1 ≤ k)
      (B : Fin m → _root_.Matrix (Fin k) (Fin k) F), (∀ i j, B i * B j = B j * B i) ∧
        r = (Module.finrank F (Algebra.adjoin F (Set.range B)) : ℝ) / (k : ℝ) } :=
    ⟨1, by rintro r ⟨k, hk, B, hcommB, rfl⟩; exact hpt k hk B hcommB⟩
  have hge := div_le_commutingGeneratorConst (m := m) (n := 1) le_rfl A₀ hcomm₀ hbdd
  have : Nontrivial (_root_.Matrix (Fin 1) (Fin 1) F) := matrix_nontrivial_of_one_le le_rfl
  have h1 : (Module.finrank F (Algebra.adjoin F (Set.range A₀)) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by
    rw [hbot, Subalgebra.finrank_bot]
    simp
  rw [h1] at hge
  exact le_antisymm hle hge

/-- Base case `m = 0`: the empty tuple generates the scalar subalgebra `⊥` of dimension `1`, so
`PaperLib.Matrix.commutingGeneratorConst F 0 = 1`. -/
theorem commutingGeneratorConst_zero (F : Type*) [Field F] :
    commutingGeneratorConst F 0 = 1 := by
  refine commutingGeneratorConst_eq_one_of_forall_le ?_ Fin.elim0 (fun i ↦ i.elim0) ?_
  · intro n hn A _
    have : Nontrivial (_root_.Matrix (Fin n) (Fin n) F) := matrix_nontrivial_of_one_le hn
    rw [Set.range_eq_empty A, Algebra.adjoin_empty, Subalgebra.finrank_bot, Nat.cast_one]
    exact div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)
  · rw [Set.range_eq_empty, Algebra.adjoin_empty]

/-- Base case `m = 1`: by the Cayley–Hamilton theorem, a single `n × n` matrix generates a
subalgebra of dimension at most `n`, and `n = 1` achieves equality, so
`PaperLib.Matrix.commutingGeneratorConst F 1 = 1`. -/
theorem commutingGeneratorConst_one (F : Type*) [Field F] :
    commutingGeneratorConst F 1 = 1 := by
  refine commutingGeneratorConst_eq_one_of_forall_le ?_ (fun _ ↦ 0) (fun _ _ ↦ by simp) ?_
  · intro n hn A _
    have hrange : Set.range A = {A 0} := by
      ext x
      simp [Fin.exists_fin_one, eq_comm]
    rw [hrange]
    have hfinR : (Module.finrank F
        (Algebra.adjoin F ({A 0} : Set (_root_.Matrix (Fin n) (Fin n) F))) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast finrank_adjoin_singleton_le hn (A 0)
    exact div_le_one_of_le₀ hfinR (Nat.cast_nonneg n)
  · have hrange0 : Set.range (fun _ : Fin 1 ↦ (0 : _root_.Matrix (Fin 1) (Fin 1) F)) = {0} := by
      ext x
      simp
    rw [hrange0, Algebra.adjoin_singleton_zero]

end BaseCases

end PaperLib.Matrix
