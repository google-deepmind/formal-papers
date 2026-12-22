module

public import PaperLib.Analysis.SeveralComplexVariables.PropertyPq
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import PaperLib.Geometry.Euclidean.SmoothBoundary

import PaperLib.Analysis.SeveralComplexVariables.DbarNeumannCompactness.DiederichFornaess
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Global Bounded $C^2$ Weights from Catlin–Sibony Property $(P_q)$

Given a bounded pseudoconvex domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` with $C^\infty$-smooth boundary
satisfying Catlin–Sibony Property $(P_q)$ on `frontier Ω` ($1 \le q \le n$), this module constructs
a universal upper bound `B ≥ 0` (independent of `M`) such that for every `M > 0` there exist a
compact subset `K ⊆ Ω`, a positive constant `δ₀ > 0`, and a $C^2$ weight `ρ : Ω → [0, B]` whose
compound Levi curvature on $(0, m)$-forms ($q \le m \le n$) is bounded below by `δ₀` on all of `Ω`
and by `M` on `Ω \ K`.

## Main declarations

* `PaperLib.Complex.sumSmallestEigenvalues_mul_le_compoundCurvature`: pointwise compound curvature
  lower bound in terms of the Ky Fan sum of the $m$ smallest eigenvalues of a Hermitian matrix.
* `PaperLib.Complex.exists_propertyPq_global_weight`: global bounded $C^2$ Property $(P_q)$ weight
  with a uniform bound `B` independent of `M`, built by composing a smooth convex ramp with
  `φ + δ⁻¹ * r`, where `r` is the Diederich–Fornaess bounded $C^2$ plurisubharmonic exhaustion.

## References

* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex ComplexConjugate Filter Finset InnerProductSpace Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff Matrix Topology

namespace PaperLib.Complex

section CompoundCurvatureAlgebra

private lemma card_filter_lt_insert_insert {n : ℕ} {K : Finset (Fin n)} {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) (hj₁ : j₁ ∉ K) (hj₂ : j₂ ∉ K) :
    #{i ∈ insert j₁ (insert j₂ K) | i < j₁} + #{i ∈ insert j₁ (insert j₂ K) | i < j₂} =
      #{i ∈ K | i < j₁} + #{i ∈ K | i < j₂} + 1 := by
  have h1 : ∀ a b : Fin n, a ≠ b → a ∉ K → b ∉ K →
      #{i ∈ insert a (insert b K) | i < a} =
        #{i ∈ K | i < a} + if b < a then 1 else 0 := by
    intro a b hab ha hb
    have hnot : a ∉ insert b K := by simp [hab, ha]
    rw [Finset.filter_insert, ite_eq_right (lt_irrefl a), Finset.filter_insert]
    split_ifs with hba
    · rw [Finset.card_insert_of_notMem (by simp [hb])]
    · rfl
  have hL1 := h1 j₁ j₂ hne hj₁ hj₂
  have hL2 : #{i ∈ insert j₁ (insert j₂ K) | i < j₂} =
      #{i ∈ K | i < j₂} + if j₁ < j₂ then 1 else 0 := by
    rw [Finset.insert_comm]
    exact h1 j₂ j₁ hne.symm hj₂ hj₁
  rw [hL1, hL2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ j₂ < j₁ := not_lt.2 hlt.le
    simp [hlt, hnot]; omega
  · have hnot : ¬ j₁ < j₂ := not_lt.2 hgt.le
    simp [hgt, hnot]; omega

private lemma sum_norm_sq_interior_add_exterior {n q : ℕ}
    (u : Fin n → ℂ) (f : Finset (Fin n) → ℂ) :
    (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ‖∑ j ∈ Finset.univ \ K,
          (-1 : ℂ) ^ #{i ∈ K | i < j} * conj (u j) * f (insert j K)‖ ^ 2) +
      (∑ L ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n)),
        ‖∑ j ∈ L,
          (-1 : ℂ) ^ #{i ∈ L | i < j} * u j * f (L.erase j)‖ ^ 2) =
      (∑ j : Fin n, ‖u j‖ ^ 2) *
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖f I‖ ^ 2 := by
  classical
  have hnorm_sq (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * conj z := by
    rw [mul_comm, Complex.conj_mul']
  suffices hC :
      (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          (∑ j ∈ Finset.univ \ K,
            (-1 : ℂ) ^ #{i ∈ K | i < j} * conj (u j) * f (insert j K)) *
          conj (∑ j ∈ Finset.univ \ K,
            (-1 : ℂ) ^ #{i ∈ K | i < j} * conj (u j) * f (insert j K))) +
        (∑ L ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n)),
          (∑ j ∈ L,
            (-1 : ℂ) ^ #{i ∈ L | i < j} * u j * f (L.erase j)) *
          conj (∑ j ∈ L,
            (-1 : ℂ) ^ #{i ∈ L | i < j} * u j * f (L.erase j))) =
        (∑ j : Fin n, ((‖u j‖ ^ 2 : ℝ) : ℂ)) *
          ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ((‖f I‖ ^ 2 : ℝ) : ℂ) by
    have hre := congrArg Complex.re hC
    have hL1 : ∀ K : Finset (Fin n),
        ((∑ j ∈ Finset.univ \ K,
            (-1 : ℂ) ^ #{i ∈ K | i < j} * conj (u j) * f (insert j K)) *
          conj (∑ j ∈ Finset.univ \ K,
            (-1 : ℂ) ^ #{i ∈ K | i < j} * conj (u j) * f (insert j K))).re =
        ‖∑ j ∈ Finset.univ \ K,
          (-1 : ℂ) ^ #{i ∈ K | i < j} * conj (u j) * f (insert j K)‖ ^ 2 := fun K ↦ by
      rw [← hnorm_sq]; simp [← Complex.ofReal_pow]
    have hL2 : ∀ L : Finset (Fin n),
        ((∑ j ∈ L, (-1 : ℂ) ^ #{i ∈ L | i < j} * u j * f (L.erase j)) *
          conj (∑ j ∈ L, (-1 : ℂ) ^ #{i ∈ L | i < j} * u j * f (L.erase j))).re =
        ‖∑ j ∈ L, (-1 : ℂ) ^ #{i ∈ L | i < j} * u j * f (L.erase j)‖ ^ 2 := fun L ↦ by
      rw [← hnorm_sq]; simp [← Complex.ofReal_pow]
    simp only [Complex.add_re, Complex.re_sum, hL1, hL2, ← Complex.ofReal_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    exact hre
  -- Split each double sum into diagonal (`j₁ = j₂`) and off-diagonal (`j₁ ≠ j₂`) parts.
  have hS1 :
      (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          (∑ j ∈ Finset.univ \ K,
            (-1 : ℂ) ^ #{i ∈ K | i < j} * conj (u j) * f (insert j K)) *
          conj (∑ j ∈ Finset.univ \ K,
            (-1 : ℂ) ^ #{i ∈ K | i < j} * conj (u j) * f (insert j K))) =
      (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          (∑ j ∈ I, ((‖u j‖ ^ 2 : ℝ) : ℂ)) * ((‖f I‖ ^ 2 : ℝ) : ℂ)) +
      (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∑ j₁ ∈ Finset.univ \ K, ∑ j₂ ∈ (Finset.univ \ K).erase j₁,
            (-1 : ℂ) ^ (#{i ∈ K | i < j₁} + #{i ∈ K | i < j₂}) *
              conj (u j₁) * u j₂ * f (insert j₁ K) * conj (f (insert j₂ K))) := by
    have hperK (K : Finset (Fin n)) :
        (∑ j ∈ Finset.univ \ K,
            (-1 : ℂ) ^ #{i ∈ K | i < j} * conj (u j) * f (insert j K)) *
          conj (∑ j ∈ Finset.univ \ K,
            (-1 : ℂ) ^ #{i ∈ K | i < j} * conj (u j) * f (insert j K)) =
        (∑ j ∈ Finset.univ \ K, ((‖u j‖ ^ 2 : ℝ) : ℂ) * ((‖f (insert j K)‖ ^ 2 : ℝ) : ℂ)) +
        (∑ j₁ ∈ Finset.univ \ K, ∑ j₂ ∈ (Finset.univ \ K).erase j₁,
            (-1 : ℂ) ^ (#{i ∈ K | i < j₁} + #{i ∈ K | i < j₂}) *
              conj (u j₁) * u j₂ * f (insert j₁ K) * conj (f (insert j₂ K))) := by
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
      rw [← Finset.add_sum_erase _ _ hj₁]
      congr 1
      · simp only [map_mul, map_pow, map_neg, map_one, conj_conj]
        have hsign : (-1 : ℂ) ^ #{i ∈ K | i < j₁} * (-1 : ℂ) ^ #{i ∈ K | i < j₁} = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hu : conj (u j₁) * u j₁ = ((‖u j₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', Complex.ofReal_pow]
        have hf : f (insert j₁ K) * conj (f (insert j₁ K)) = ((‖f (insert j₁ K)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
        linear_combination (conj (u j₁) * u j₁) * (f (insert j₁ K) * conj (f (insert j₁ K))) *
          hsign + ((‖f (insert j₁ K)‖ ^ 2 : ℝ) : ℂ) * hu + (conj (u j₁) * u j₁) * hf
      · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        simp only [map_mul, map_pow, map_neg, map_one, conj_conj, pow_add]
        ring
    simp_rw [hperK, Finset.sum_add_distrib]
    congr 1
    -- Reindex diagonal sum `(K, j ∉ K) ↔ (I, j ∈ I)`.
    have hdiag :
        (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∑ j ∈ Finset.univ \ K, ((‖u j‖ ^ 2 : ℝ) : ℂ) * ((‖f (insert j K)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∑ j ∈ I, ((‖u j‖ ^ 2 : ℝ) : ℂ) * ((‖f I‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij'
        (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩)
        (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨K, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hp.2, hp.1.2]⟩,
          Finset.mem_insert_self j K⟩
      · rintro ⟨I, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hp.2, hp.1.2]; rfl⟩,
          Finset.notMem_erase j I⟩
      · rintro ⟨K, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
        exact Sigma.ext (Finset.erase_insert hp.2) (heq_of_eq rfl)
      · rintro ⟨I, j⟩ hp
        simp only [Finset.mem_sigma] at hp
        exact Sigma.ext (Finset.insert_erase hp.2) (heq_of_eq rfl)
      · rintro ⟨K, j⟩ _; rfl
    simpa only [Finset.sum_mul] using hdiag
  have hS2 :
      (∑ L ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n)),
          (∑ j ∈ L, (-1 : ℂ) ^ #{i ∈ L | i < j} * u j * f (L.erase j)) *
          conj (∑ j ∈ L, (-1 : ℂ) ^ #{i ∈ L | i < j} * u j * f (L.erase j))) =
      (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          (∑ j ∈ Finset.univ \ I, ((‖u j‖ ^ 2 : ℝ) : ℂ)) * ((‖f I‖ ^ 2 : ℝ) : ℂ)) +
      (∑ L ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n)),
          ∑ j₂ ∈ L, ∑ j₁ ∈ L.erase j₂,
            (-1 : ℂ) ^ (#{i ∈ L | i < j₂} + #{i ∈ L | i < j₁}) *
              conj (u j₁) * u j₂ * f (L.erase j₂) * conj (f (L.erase j₁))) := by
    have hperL (L : Finset (Fin n)) :
        (∑ j ∈ L, (-1 : ℂ) ^ #{i ∈ L | i < j} * u j * f (L.erase j)) *
          conj (∑ j ∈ L, (-1 : ℂ) ^ #{i ∈ L | i < j} * u j * f (L.erase j)) =
        (∑ j ∈ L, ((‖u j‖ ^ 2 : ℝ) : ℂ) * ((‖f (L.erase j)‖ ^ 2 : ℝ) : ℂ)) +
        (∑ j₂ ∈ L, ∑ j₁ ∈ L.erase j₂,
            (-1 : ℂ) ^ (#{i ∈ L | i < j₂} + #{i ∈ L | i < j₁}) *
              conj (u j₁) * u j₂ * f (L.erase j₂) * conj (f (L.erase j₁))) := by
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
      rw [← Finset.add_sum_erase _ _ hj₂]
      congr 1
      · simp only [map_mul, map_pow, map_neg, map_one]
        have hsign : (-1 : ℂ) ^ #{i ∈ L | i < j₂} * (-1 : ℂ) ^ #{i ∈ L | i < j₂} = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hu : u j₂ * conj (u j₂) = ((‖u j₂‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
        have hf : f (L.erase j₂) * conj (f (L.erase j₂)) = ((‖f (L.erase j₂)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
        linear_combination (u j₂ * conj (u j₂)) * (f (L.erase j₂) * conj (f (L.erase j₂))) *
          hsign + ((‖f (L.erase j₂)‖ ^ 2 : ℝ) : ℂ) * hu + (u j₂ * conj (u j₂)) * hf
      · refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        simp only [map_mul, map_pow, map_neg, map_one, pow_add]
        ring
    simp_rw [hperL, Finset.sum_add_distrib]
    congr 1
    -- Reindex diagonal sum `(L, j ∈ L) ↔ (I, j ∉ I)`.
    have hdiag :
        (∑ L ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n)),
          ∑ j ∈ L, ((‖u j‖ ^ 2 : ℝ) : ℂ) * ((‖f (L.erase j)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∑ j ∈ Finset.univ \ I, ((‖u j‖ ^ 2 : ℝ) : ℂ) * ((‖f I‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij'
        (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩)
        (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨L, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hp.2, hp.1.2]; rfl⟩,
          Finset.notMem_erase j L⟩
      · rintro ⟨I, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hp.2, hp.1.2]⟩,
          Finset.mem_insert_self j I⟩
      · rintro ⟨L, j⟩ hp
        simp only [Finset.mem_sigma] at hp
        exact Sigma.ext (Finset.insert_erase hp.2) (heq_of_eq rfl)
      · rintro ⟨I, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
        exact Sigma.ext (Finset.erase_insert hp.2) (heq_of_eq rfl)
      · rintro ⟨L, j⟩ _; rfl
    simpa only [Finset.sum_mul] using hdiag
  -- Off-diagonal cancellation via bijection `(K, j₁, j₂) ↔ (L, j₂, j₁)`
  -- with `L = insert j₁ (insert j₂ K)`.
  have hoff :
      (∑ L ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n)),
          ∑ j₂ ∈ L, ∑ j₁ ∈ L.erase j₂,
            (-1 : ℂ) ^ (#{i ∈ L | i < j₂} + #{i ∈ L | i < j₁}) *
              conj (u j₁) * u j₂ * f (L.erase j₂) * conj (f (L.erase j₁))) =
      -(∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∑ j₁ ∈ Finset.univ \ K, ∑ j₂ ∈ (Finset.univ \ K).erase j₁,
            (-1 : ℂ) ^ (#{i ∈ K | i < j₁} + #{i ∈ K | i < j₂}) *
              conj (u j₁) * u j₂ * f (insert j₁ K) * conj (f (insert j₂ K))) := by
    rw [← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib]
    let S₁ := (powersetCard q (Finset.univ : Finset (Fin n))).sigma fun K ↦
      (Finset.univ \ K).sigma fun j₁ ↦ (Finset.univ \ K).erase j₁
    let S₂ := (powersetCard (q + 2) (Finset.univ : Finset (Fin n))).sigma fun L ↦
      L.sigma fun j₂ ↦ L.erase j₂
    have hbij :
        (∑ p ∈ S₂,
          (-1 : ℂ) ^ (#{i ∈ p.1 | i < p.2.1} + #{i ∈ p.1 | i < p.2.2}) *
            conj (u p.2.2) * u p.2.1 * f (p.1.erase p.2.1) * conj (f (p.1.erase p.2.2))) =
        ∑ p ∈ S₁,
          -((-1 : ℂ) ^ (#{i ∈ p.1 | i < p.2.1} + #{i ∈ p.1 | i < p.2.2}) *
            conj (u p.2.1) * u p.2.2 * f (insert p.2.1 p.1) * conj (f (insert p.2.2 p.1))) := by
      refine Finset.sum_bij'
        (fun p _ ↦ ⟨(p.1.erase p.2.1).erase p.2.2, ⟨p.2.2, p.2.1⟩⟩)
        (fun p _ ↦ ⟨insert p.2.1 (insert p.2.2 p.1), ⟨p.2.2, p.2.1⟩⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨L, j₂, j₁⟩ hp
        simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_erase,
          Finset.mem_sdiff, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨⟨_, hLcard⟩, hj₂L, hne, hj₁L⟩
        have hj₁_mem : j₁ ∈ L.erase j₂ := Finset.mem_erase.2 ⟨hne, hj₁L⟩
        refine ⟨⟨Finset.subset_univ _, ?_⟩, by simp, hne.symm, by simp⟩
        rw [Finset.card_erase_of_mem hj₁_mem, Finset.card_erase_of_mem hj₂L, hLcard]; omega
      · rintro ⟨K, j₁, j₂⟩ hp
        simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_erase,
          Finset.mem_sdiff, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨⟨_, hKcard⟩, hj₁K, hne, hj₂K⟩
        have hj₁_not : j₁ ∉ insert j₂ K := by simp [hne.symm, hj₁K]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_, hne.symm, Finset.mem_insert_self j₁ _⟩
        · rw [Finset.card_insert_of_notMem hj₁_not, Finset.card_insert_of_notMem hj₂K, hKcard]
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self j₂ K)
      · rintro ⟨L, j₂, j₁⟩ hp
        simp only [S₂, Finset.mem_sigma, Finset.mem_erase] at hp
        rcases hp with ⟨_, hj₂L, hne, hj₁L⟩
        have h1 : insert j₁ ((L.erase j₂).erase j₁) = L.erase j₂ :=
          Finset.insert_erase (Finset.mem_erase.2 ⟨hne, hj₁L⟩)
        have h2 : insert j₂ (insert j₁ ((L.erase j₂).erase j₁)) = L := by
          rw [h1, Finset.insert_erase hj₂L]
        refine Sigma.ext ?_ (heq_of_eq rfl)
        rw [Finset.insert_comm]; exact h2
      · rintro ⟨K, j₁, j₂⟩ hp
        simp only [S₁, Finset.mem_sigma, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
          true_and] at hp
        rcases hp with ⟨_, hj₁K, hne, hj₂K⟩
        have h1 : (insert j₁ (insert j₂ K)).erase j₂ = insert j₁ K := by
          rw [Finset.insert_comm, Finset.erase_insert (by simp [hne, hj₂K])]
        have h2 : ((insert j₁ (insert j₂ K)).erase j₂).erase j₁ = K := by
          rw [h1, Finset.erase_insert hj₁K]
        exact Sigma.ext h2 (heq_of_eq rfl)
      · rintro ⟨L, j₂, j₁⟩ hp
        simp only [S₂, Finset.mem_sigma, Finset.mem_erase] at hp
        rcases hp with ⟨_, hj₂L, hne, hj₁L⟩
        set K := (L.erase j₂).erase j₁
        have hj₁K : j₁ ∉ K := Finset.notMem_erase j₁ _
        have hj₂K : j₂ ∉ K := fun hm ↦ (Finset.notMem_erase j₂ L) (Finset.mem_erase.1 hm).2
        have hL_eq : L = insert j₁ (insert j₂ K) := by
          rw [Finset.insert_comm]
          have h1 : insert j₁ K = L.erase j₂ :=
            Finset.insert_erase (Finset.mem_erase.2 ⟨hne, hj₁L⟩)
          rw [h1, Finset.insert_erase hj₂L]
        have hI₁ : L.erase j₂ = insert j₁ K :=
          (Finset.insert_erase (Finset.mem_erase.2 ⟨hne, hj₁L⟩)).symm
        have hI₂ : L.erase j₁ = insert j₂ K := by
          rw [hL_eq, Finset.erase_insert (by simp [hne, hj₁K])]
        have hcnt := card_filter_lt_insert_insert hne hj₁K hj₂K
        rw [← hL_eq] at hcnt
        have hsign : (-1 : ℂ) ^ (#{i ∈ L | i < j₂} + #{i ∈ L | i < j₁}) =
            -((-1 : ℂ) ^ (#{i ∈ K | i < j₁} + #{i ∈ K | i < j₂})) := by
          rw [add_comm #{i ∈ L | i < j₂}, hcnt, pow_succ]; ring
        rw [hsign, hI₁, hI₂]; ring
    simpa only [S₁, S₂, Finset.sum_sigma'] using hbij
  rw [hS1, hS2, hoff]
  have hcancel :
      (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          (∑ j ∈ I, ((‖u j‖ ^ 2 : ℝ) : ℂ)) * ((‖f I‖ ^ 2 : ℝ) : ℂ)) +
      (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          (∑ j ∈ Finset.univ \ I, ((‖u j‖ ^ 2 : ℝ) : ℂ)) * ((‖f I‖ ^ 2 : ℝ) : ℂ)) =
      (∑ j : Fin n, ((‖u j‖ ^ 2 : ℝ) : ℂ)) *
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ((‖f I‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← add_mul]
    congr 1
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ I)]
  linear_combination hcancel

private lemma sum_norm_sq_inner_signedFormSlice_le {n q : ℕ}
    (u : EuclideanSpace ℂ (Fin n)) (f : Finset (Fin n) → ℂ) :
    ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ‖⟪u, WithLp.toLp 2 (fun j : Fin n ↦
          if j ∈ K then (0 : ℂ) else (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K))⟫_ℂ‖ ^ 2 ≤
      ‖u‖ ^ 2 * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖f I‖ ^ 2 := by
  classical
  have hident := sum_norm_sq_interior_add_exterior (q := q) (fun j ↦ u.ofLp j) f
  have hinner (K : Finset (Fin n)) :
      ⟪u, WithLp.toLp 2 (fun j : Fin n ↦
        if j ∈ K then (0 : ℂ) else (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K))⟫_ℂ =
      ∑ j ∈ Finset.univ \ K,
        (-1 : ℂ) ^ #{i ∈ K | i < j} * conj (u.ofLp j) * f (insert j K) := by
    rw [PiLp.inner_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K)]
    have hzero : ∑ j ∈ Finset.univ.filter (· ∈ K),
        ⟪u.ofLp j, if j ∈ K then (0 : ℂ) else (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K)⟫_ℂ =
        0 := Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]
    rw [hzero, zero_add]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j ∉ K) = Finset.univ \ K := by
      ext j; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjnot : j ∉ K := (Finset.mem_sdiff.1 hj).2
    simp only [hjnot, ↓reduceIte, RCLike.inner_apply, starRingEnd_apply]
    ring
  simp_rw [hinner]
  have hunorm : ∑ j : Fin n, ‖u.ofLp j‖ ^ 2 = ‖u‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq u).symm
  rw [hunorm] at hident
  have hnn : 0 ≤ ∑ L ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n)),
      ‖∑ j ∈ L, (-1 : ℂ) ^ #{i ∈ L | i < j} * u.ofLp j * f (L.erase j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma sum_norm_sq_signedFormSlicePt {n q : ℕ} (f : Finset (Fin n) → ℂ) :
    ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ‖WithLp.toLp 2 (fun j : Fin n ↦
          if j ∈ K then (0 : ℂ) else (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K))‖ ^ 2 =
      (q + 1 : ℝ) * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖f I‖ ^ 2 := by
  classical
  have hK_norm (K : Finset (Fin n)) :
      ‖WithLp.toLp 2 (fun j : Fin n ↦
        if j ∈ K then (0 : ℂ) else (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K))‖ ^ 2 =
      ∑ j ∈ Finset.univ \ K, ‖f (insert j K)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K)]
    have h0 : ∑ j ∈ Finset.univ.filter (· ∈ K),
        ‖if j ∈ K then (0 : ℂ) else (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]
    rw [h0, zero_add]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j ∉ K) = Finset.univ \ K := by
      ext j; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_sdiff.1 hj).2]
  simp_rw [hK_norm]
  have hbij :
      (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ∑ j ∈ Finset.univ \ K, ‖f (insert j K)‖ ^ 2) =
      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
        ∑ _j ∈ I, ‖f I‖ ^ 2 := by
    have h1 := Finset.sum_sigma' (powersetCard q (Finset.univ : Finset (Fin n)))
      (fun K ↦ Finset.univ \ K) (fun K j ↦ ‖f (insert j K)‖ ^ 2)
    have h2 := Finset.sum_sigma' (powersetCard (q + 1) (Finset.univ : Finset (Fin n)))
      (fun I ↦ I) (fun I _ ↦ ‖f I‖ ^ 2)
    rw [h1, h2]
    refine Finset.sum_bij'
      (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩)
      (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨K, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hp.2, hp.1.2]⟩,
        Finset.mem_insert_self j K⟩
    · rintro ⟨I, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hp.2, hp.1.2]; rfl⟩,
        Finset.notMem_erase j I⟩
    · rintro ⟨K, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
      exact Sigma.ext (Finset.erase_insert hp.2) (heq_of_eq rfl)
    · rintro ⟨I, j⟩ hp
      simp only [Finset.mem_sigma] at hp
      exact Sigma.ext (Finset.insert_erase hp.2) (heq_of_eq rfl)
    · rintro ⟨K, j⟩ _; rfl
  rw [hbij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.1 hI).2, Nat.cast_add, Nat.cast_one]

/-- **Pointwise compound curvature lower bound**: for any Hermitian matrix
`H : Matrix (Fin n) (Fin n) ℂ` and `q + 1 ≤ n`, the compound curvature sum on `(0, q + 1)`-forms is
bounded below by `hH.sumSmallestEigenvalues (q + 1)` times the squared Euclidean norm of the
form. -/
theorem sumSmallestEigenvalues_mul_le_compoundCurvature {n q : ℕ} (hqn : q + 1 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (f : Finset (Fin n) → ℂ) :
    hH.sumSmallestEigenvalues (q + 1) *
        (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖f I‖ ^ 2) ≤
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        (⟪WithLp.toLp 2 (fun j : Fin n ↦
            if j ∈ K then (0 : ℂ) else (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K)),
          H.toEuclideanLin (WithLp.toLp 2 (fun j : Fin n ↦
            if j ∈ K then (0 : ℂ) else (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K)))⟫_ℂ).re := by
  classical
  have hcard : Fintype.card (Fin (Fintype.card (Fin n))) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    simp [finrank_euclideanSpace]
  have _ : Nonempty (Fin (Fintype.card (Fin n))) := ⟨⟨0, by simp; omega⟩⟩
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range hH.eigenvectorInc) :=
    (hH.orthonormal_eigenvectorInc.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  let b : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℂ (EuclideanSpace ℂ (Fin n)) :=
    OrthonormalBasis.mk hH.orthonormal_eigenvectorInc hsp
  let vK (K : Finset (Fin n)) : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 (fun j : Fin n ↦
      if j ∈ K then (0 : ℂ) else (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K))
  have hquad (v : EuclideanSpace ℂ (Fin n)) :
      (⟪v, H.toEuclideanLin v⟫_ℂ).re =
        ∑ a : Fin (Fintype.card (Fin n)), hH.eigenvaluesInc a * ‖⟪b a, v⟫_ℂ‖ ^ 2 := by
    have hv : v = ∑ a, ⟪b a, v⟫_ℂ • b a := (b.sum_repr' v).symm
    have hHv : H.toEuclideanLin v =
        ∑ a, (⟪b a, v⟫_ℂ * (hH.eigenvaluesInc a : ℂ)) • b a := by
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, show b a = hH.eigenvectorInc a from congrFun (OrthonormalBasis.coe_mk _ _) a,
        hH.toEuclideanLin_eigenvectorInc, smul_smul]
      rfl
    have hinner : ⟪v, H.toEuclideanLin v⟫_ℂ =
        ∑ a, (hH.eigenvaluesInc a : ℂ) * ((‖⟪b a, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      have hsub : ⟪v, H.toEuclideanLin v⟫_ℂ =
          ⟪∑ a, ⟪b a, v⟫_ℂ • b a, ∑ a, (⟪b a, v⟫_ℂ * (hH.eigenvaluesInc a : ℂ)) • b a⟫_ℂ := by
        rw [hHv]; congr 1
      rw [hsub, sum_inner]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single a]
      · rw [inner_smul_left, inner_smul_right,
          (orthonormal_iff_ite.1 b.orthonormal) a a, ite_eq_left rfl, mul_one]
        have hc : starRingEnd ℂ ⟪b a, v⟫_ℂ * ⟪b a, v⟫_ℂ = ((‖⟪b a, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', Complex.ofReal_pow]
        linear_combination (hH.eigenvaluesInc a : ℂ) * hc
      · intro a' _ hne
        rw [inner_smul_left, inner_smul_right,
          (orthonormal_iff_ite.1 b.orthonormal) a a', ite_eq_right hne.symm, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hinner, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  let S : ℝ := ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖f I‖ ^ 2
  let w (a : Fin (Fintype.card (Fin n))) : ℝ :=
    ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖⟪b a, vK K⟫_ℂ‖ ^ 2
  have hRHS_eq :
      (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        (⟪vK K, H.toEuclideanLin (vK K)⟫_ℂ).re) =
      ∑ a : Fin (Fintype.card (Fin n)), hH.eigenvaluesInc a * w a := by
    simp_rw [hquad (vK _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  have hw_nn (a : Fin (Fintype.card (Fin n))) : 0 ≤ w a :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_le (a : Fin (Fintype.card (Fin n))) : w a ≤ S := by
    have h1 := sum_norm_sq_inner_signedFormSlice_le (q := q) (b a) f
    rw [b.orthonormal.1 a, one_pow, one_mul] at h1
    exact h1
  have hw_sum : ∑ a : Fin (Fintype.card (Fin n)), w a = (q + 1 : ℝ) * S := by
    dsimp only [w]
    rw [Finset.sum_comm]
    have hparse (K : Finset (Fin n)) :
        ∑ a : Fin (Fintype.card (Fin n)), ‖⟪b a, vK K⟫_ℂ‖ ^ 2 = ‖vK K‖ ^ 2 :=
      b.sum_sq_norm_inner_right (vK K)
    simp_rw [hparse]
    exact sum_norm_sq_signedFormSlicePt f
  let a₀ : Fin (Fintype.card (Fin n)) := ⟨q, by simpa using Nat.lt_of_succ_le hqn⟩
  let c : ℝ := hH.eigenvaluesInc a₀
  have hstep :
      ∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card (Fin n)) ↦ a.val < q + 1),
          (hH.eigenvaluesInc a - c) * S ≤
        ∑ a : Fin (Fintype.card (Fin n)), (hH.eigenvaluesInc a - c) * w a := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : Fin (Fintype.card (Fin n)) ↦ a.val < q + 1)]
    have h1 :
        ∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card (Fin n)) ↦ a.val < q + 1),
            (hH.eigenvaluesInc a - c) * S ≤
          ∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card (Fin n)) ↦ a.val < q + 1),
            (hH.eigenvaluesInc a - c) * w a := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hle : a ≤ a₀ := Fin.mk_le_mk.2 (Nat.le_of_lt_succ (Finset.mem_filter.1 ha).2)
      have hμ : hH.eigenvaluesInc a ≤ c := hH.eigenvaluesInc_mono hle
      have hneg : hH.eigenvaluesInc a - c ≤ 0 := sub_nonpos.2 hμ
      nlinarith [hw_le a]
    have h2 : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card (Fin n)) ↦ ¬ a.val < q + 1),
        (hH.eigenvaluesInc a - c) * w a := by
      refine Finset.sum_nonneg fun a ha ↦ ?_
      have hge : a₀ ≤ a := Fin.mk_le_mk.2 (by have := (Finset.mem_filter.1 ha).2; omega)
      have hμ : c ≤ hH.eigenvaluesInc a := hH.eigenvaluesInc_mono hge
      exact mul_nonneg (sub_nonneg.2 hμ) (hw_nn a)
    linarith
  have hcard_lt : (Finset.univ.filter
      (fun a : Fin (Fintype.card (Fin n)) ↦ a.val < q + 1)).card = q + 1 := by
    have hle : q + 1 ≤ Fintype.card (Fin n) := by simpa using hqn
    have hbij : (Finset.univ.filter
        (fun a : Fin (Fintype.card (Fin n)) ↦ a.val < q + 1)).card =
        (Finset.univ : Finset (Fin (q + 1))).card := by
      refine (Finset.card_bij (fun (r : Fin (q + 1)) _ ↦ Fin.castLE hle r)
        (fun r _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, r.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hle h)
        (fun a ha ↦ ⟨⟨a.val, (Finset.mem_filter.1 ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
    rw [hbij, Finset.card_fin]
  have hLHS_simp :
      ∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card (Fin n)) ↦ a.val < q + 1),
          (hH.eigenvaluesInc a - c) * S =
        hH.sumSmallestEigenvalues (q + 1) * S - c * ((q + 1 : ℝ) * S) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, hcard_lt, nsmul_eq_mul,
      Matrix.IsHermitian.sumSmallestEigenvalues_def, Nat.cast_add, Nat.cast_one]
    ring
  have hRHS_simp :
      ∑ a : Fin (Fintype.card (Fin n)), (hH.eigenvaluesInc a - c) * w a =
        (∑ a : Fin (Fintype.card (Fin n)), hH.eigenvaluesInc a * w a) - c * ((q + 1 : ℝ) * S) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
  rw [hLHS_simp, hRHS_simp] at hstep
  rw [hRHS_eq]
  linarith

private lemma sumSmallestEigenvalues_le_of_nonneg_of_le {n q m : ℕ}
    (hq1 : 1 ≤ q) (hqm : q ≤ m) (hmn : m ≤ n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hnn : 0 ≤ hH.sumSmallestEigenvalues q) :
    hH.sumSmallestEigenvalues q ≤ hH.sumSmallestEigenvalues m := by
  let a₀ : Fin (Fintype.card (Fin n)) := ⟨q - 1, by simpa using (by omega : q - 1 < n)⟩
  have ha₀_nn : 0 ≤ hH.eigenvaluesInc a₀ := by
    have hle : hH.sumSmallestEigenvalues q ≤ (q : ℝ) * hH.eigenvaluesInc a₀ := by
      rw [hH.sumSmallestEigenvalues_eq_sum_fin (by simpa using hqm.trans hmn)]
      calc ∑ r : Fin q, hH.eigenvaluesInc (Fin.castLE _ r)
          ≤ ∑ _r : Fin q, hH.eigenvaluesInc a₀ :=
            Finset.sum_le_sum fun r _ ↦ hH.eigenvaluesInc_mono (Fin.mk_le_mk.2 (by omega))
        _ = (q : ℝ) * hH.eigenvaluesInc a₀ := by simp
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    nlinarith
  rw [hH.sumSmallestEigenvalues_def, hH.sumSmallestEigenvalues_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.1 ha).2 hqm⟩)
    fun a ha hnot ↦ ?_
  have hge : a₀ ≤ a := Fin.mk_le_mk.2 (by
    have h1 : ¬ a.val < q := fun hlt ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
    omega)
  exact ha₀_nn.trans (hH.eigenvaluesInc_mono hge)

end CompoundCurvatureAlgebra

section GlobalWeightConstruction

private noncomputable def sigmaRamp (t : ℝ) : ℝ :=
  (expNegInvGlue (1 / 2))⁻¹ * ∫ s in (-1 : ℝ)..t, expNegInvGlue (s + 1)

private lemma contDiff_sigmaRamp : ContDiff ℝ ∞ sigmaRamp := by
  have h0 : ContDiff ℝ ∞ (fun t : ℝ ↦ ∫ s in (-1 : ℝ)..t, expNegInvGlue (s + 1)) := by
    refine contDiff_infty_iff_deriv.2 ⟨?_, ?_⟩
    · intro t
      exact (intervalIntegral.integral_hasDerivAt_right
        (((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.comp
          (continuous_id.add continuous_const)).intervalIntegrable (-1) t)
        (((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.comp
          (continuous_id.add continuous_const)).stronglyMeasurableAtFilter _ _)
        ((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.comp
          (continuous_id.add continuous_const)).continuousAt).differentiableAt
    · have hdeq : deriv (fun t : ℝ ↦ ∫ s in (-1 : ℝ)..t, expNegInvGlue (s + 1)) =
          fun t ↦ expNegInvGlue (t + 1) := funext fun t ↦
        (intervalIntegral.integral_hasDerivAt_right
          (((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.comp
            (continuous_id.add continuous_const)).intervalIntegrable (-1) t)
          (((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.comp
            (continuous_id.add continuous_const)).stronglyMeasurableAtFilter _ _)
          ((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.comp
            (continuous_id.add continuous_const)).continuousAt).deriv
      rw [hdeq]
      exact expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)
  exact contDiff_const.mul h0

private lemma hasDerivAt_sigmaRamp (t : ℝ) :
    HasDerivAt sigmaRamp ((expNegInvGlue (1 / 2))⁻¹ * expNegInvGlue (t + 1)) t :=
  (intervalIntegral.integral_hasDerivAt_right
    (((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.comp
      (continuous_id.add continuous_const)).intervalIntegrable (-1) t)
    (((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.comp
      (continuous_id.add continuous_const)).stronglyMeasurableAtFilter _ _)
    ((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.comp
      (continuous_id.add continuous_const)).continuousAt).const_mul (expNegInvGlue (1 / 2))⁻¹

private lemma deriv_sigmaRamp (t : ℝ) :
    deriv sigmaRamp t = (expNegInvGlue (1 / 2))⁻¹ * expNegInvGlue (t + 1) :=
  (hasDerivAt_sigmaRamp t).deriv

private lemma deriv_sigmaRamp_nonneg (t : ℝ) : 0 ≤ deriv sigmaRamp t := by
  rw [deriv_sigmaRamp]
  exact mul_nonneg (inv_nonneg.2 (expNegInvGlue.nonneg _)) (expNegInvGlue.nonneg _)

private lemma iteratedDeriv_two_sigmaRamp_nonneg (t : ℝ) : 0 ≤ iteratedDeriv 2 sigmaRamp t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_sigmaRamp]
  have hmono : Monotone (fun s : ℝ ↦ (expNegInvGlue (1 / 2))⁻¹ * expNegInvGlue (s + 1)) :=
    fun _ _ hab ↦ mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith))
      (inv_nonneg.2 (expNegInvGlue.nonneg _))
  exact hmono.deriv_nonneg

private lemma sigmaRamp_eq_zero_of_le {t : ℝ} (ht : t ≤ -1) : sigmaRamp t = 0 := by
  dsimp only [sigmaRamp]
  have hzero : ∫ s in (-1 : ℝ)..t, expNegInvGlue (s + 1) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    have hle : s ≤ -1 := by
      have hsub := hs.2
      rw [max_eq_left ht] at hsub
      exact hsub
    exact expNegInvGlue.zero_of_nonpos (by linarith)
  rw [hzero, mul_zero]

private lemma sigmaRamp_mono : Monotone sigmaRamp :=
  monotone_of_deriv_nonneg (contDiff_sigmaRamp.differentiable (by simp)) deriv_sigmaRamp_nonneg

private lemma sigmaRamp_nonneg (t : ℝ) : 0 ≤ sigmaRamp t := by
  by_cases ht : t ≤ -1
  · rw [sigmaRamp_eq_zero_of_le ht]
  · push Not at ht
    rw [← sigmaRamp_eq_zero_of_le (le_refl (-1 : ℝ))]
    exact sigmaRamp_mono ht.le

private lemma one_le_deriv_sigmaRamp {t : ℝ} (ht : -1 / 2 ≤ t) : 1 ≤ deriv sigmaRamp t := by
  rw [deriv_sigmaRamp]
  have hpos : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  have hge : expNegInvGlue (1 / 2) ≤ expNegInvGlue (t + 1) := expNegInvGlue.monotone (by linarith)
  calc (1 : ℝ) = (expNegInvGlue (1 / 2))⁻¹ * expNegInvGlue (1 / 2) :=
        (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ (expNegInvGlue (1 / 2))⁻¹ * expNegInvGlue (t + 1) :=
        mul_le_mul_of_nonneg_left hge (inv_nonneg.2 hpos.le)

private lemma posSemidef_of_forall_re_inner_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hnn : ∀ v : EuclideanSpace ℂ (Fin n),
      0 ≤ (⟪v, A.toEuclideanLin v⟫_ℂ).re) :
    A.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨hA, fun x ↦ ?_⟩
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  have hinner : ⟪v, A.toEuclideanLin v⟫_ℂ = star x ⬝ᵥ A *ᵥ x := by
    simp only [v, PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply', RCLike.star_def,
      dotProduct, Pi.star_apply]
  rw [← hinner]
  have him : (⟪v, A.toEuclideanLin v⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ (star x ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ x := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, map_mul,
        Finset.mul_sum, RCLike.star_def, starRingEnd_self_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : starRingEnd ℂ (A i j) = A j i := hA.apply j i
      rw [hij]; ring
    rw [hinner]
    exact Complex.conj_eq_iff_im.1 hconj
  exact Complex.nonneg_iff.2 ⟨hnn v, him.symm⟩

private lemma leviFormMatrix_add {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    leviFormMatrix (fun w ↦ f w + g w) z = leviFormMatrix f z + leviFormMatrix g z := by
  ext i j
  change TauCeti.leviForm (f + g) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  rw [TauCeti.leviForm_add hf hg]
  rfl

private lemma leviFormMatrix_smul {n : ℕ} (c : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    leviFormMatrix (fun w ↦ c * f w) z = c • leviFormMatrix f z := by
  ext i j
  change TauCeti.leviForm (c • f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  rw [TauCeti.leviForm_smul]
  simp [leviFormMatrix_apply, Matrix.smul_apply, Complex.real_smul]

private lemma leviFormMatrix_norm_sq {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    leviFormMatrix (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) z = 1 := by
  ext i j
  rw [leviFormMatrix_apply, TauCeti.leviForm_norm_sq]
  change ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ =
    (1 : Matrix (Fin n) (Fin n) ℂ) i j
  rw [EuclideanSpace.inner_single_left]
  simp only [Matrix.one_apply, PiLp.ofLp_single, Pi.single_apply, map_one, one_mul]

private lemma leviFormMatrix_congr_of_eventuallyEq {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hfg : f =ᶠ[𝓝 z] g) :
    leviFormMatrix f z = leviFormMatrix g z := by
  ext i j
  simp only [leviFormMatrix_apply, TauCeti.leviForm_congr_of_eventuallyEq hfg]

private lemma sumSmallestEigenvalues_scalar_comp_ge {n m : ℕ}
    {σ : ℝ → ℝ} {A : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hσ : ContDiffAt ℝ 2 σ (A z)) (hA : ContDiffAt ℝ 2 A z)
    (hσ1 : 0 ≤ deriv σ (A z)) (hσ2 : 0 ≤ iteratedDeriv 2 σ (A z)) :
    deriv σ (A z) * (isHermitian_leviFormMatrix hA).sumSmallestEigenvalues m ≤
      (isHermitian_leviFormMatrix (hσ.comp z hA)).sumSmallestEigenvalues m := by
  have hH_A := isHermitian_leviFormMatrix hA
  have hH_comp := isHermitian_leviFormMatrix (hσ.comp z hA)
  have hH_sc := hH_A.smul (star_trivial (deriv σ (A z)))
  have hdiff_psd : (leviFormMatrix (σ ∘ A) z - deriv σ (A z) • leviFormMatrix A z).PosSemidef := by
    refine posSemidef_of_forall_re_inner_nonneg (hH_comp.sub hH_sc) fun v ↦ ?_
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
    have hcomp_re : (⟪v, (leviFormMatrix (σ ∘ A) z).toEuclideanLin v⟫_ℂ).re =
        (TauCeti.leviForm (σ ∘ A) z v v).re := by
      rw [← RCLike.re_eq_complex_re, re_inner_toEuclideanLin_leviFormMatrix_apply,
        RCLike.re_eq_complex_re]
    have hsc : (⟪v, (deriv σ (A z) • leviFormMatrix A z).toEuclideanLin v⟫_ℂ).re =
        deriv σ (A z) * (TauCeti.leviForm A z v v).re := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, LinearMap.smul_apply,
        inner_smul_right]
      change (((deriv σ (A z) : ℝ) : ℂ) * ⟪v, (leviFormMatrix A z).toEuclideanLin v⟫_ℂ).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← RCLike.re_eq_complex_re, re_inner_toEuclideanLin_leviFormMatrix_apply,
        RCLike.re_eq_complex_re]
    rw [hcomp_re, hsc, sub_nonneg]
    exact TauCeti.le_re_leviForm_scalar_comp_apply_self hσ hA hσ2 v
  have hmono := hH_sc.sumSmallestEigenvalues_mono_of_sub_posSemidef hH_comp hdiff_psd m
  rw [hH_A.sumSmallestEigenvalues_smul_real_of_nonneg hσ1 m] at hmono
  exact hmono

private lemma compoundCurvature_ge_of_sumSmallestEigenvalues {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : Fin n → ℂ} (hρ : ContDiffAt ℝ 2 ρ ((piEquiv n).symm z))
    {c : ℝ} (hc : c ≤ (isHermitian_leviFormMatrix hρ).sumSmallestEigenvalues m)
    (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) :
    c * ∑ I ∈ powersetCard m (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 ≤
      ∑ K ∈ powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
        (TauCeti.leviForm (ρ ∘ (piEquiv n).symm) z
          (signedFormSlice g K z) (signedFormSlice g K z)).re := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h1 := sumSmallestEigenvalues_mul_le_compoundCurvature hmn (isHermitian_leviFormMatrix hρ)
    (fun I ↦ g I z)
  have h2 : c * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 ≤
      (isHermitian_leviFormMatrix hρ).sumSmallestEigenvalues (q + 1) *
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine (h2.trans h1).trans_eq ?_
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  let w : Fin n → ℂ := signedFormSlice g K z
  have hw_eq : WithLp.toLp 2 (fun j : Fin n ↦
      if j ∈ K then (0 : ℂ) else (-1 : ℂ) ^ #{i ∈ K | i < j} * g (insert j K) z) =
      (piEquiv n).symm w := by
    ext j
    by_cases hj : j ∈ K
    · simp [w, hj, signedFormSlice_of_mem]
    · simp [w, hj, signedFormSlice_of_notMem]
  rw [hw_eq, ← RCLike.re_eq_complex_re, re_inner_toEuclideanLin_leviFormMatrix_apply]
  have hcomp := TauCeti.leviForm_comp_apply (f := ρ) (g := (piEquiv n).symm) (b := z)
    hρ ((piEquiv n).symm.toContinuousLinearMap.contDiff.contDiffAt) w w
  rw [show fderiv ℂ (⇑(piEquiv n).symm) z = (piEquiv n).symm.toContinuousLinearMap from
    (piEquiv n).symm.toContinuousLinearMap.fderiv] at hcomp
  exact (congrArg Complex.re hcomp).symm

/-- **Global bounded $C^2$ Property $(P_q)$ weights**: on any bounded pseudoconvex domain
`Ω ⊆ EuclideanSpace ℂ (Fin n)` with $C^\infty$-smooth boundary satisfying Catlin–Sibony Property
$(P_q)$ on `frontier Ω` ($1 \le q \le n$), there exists a universal bound `B ≥ 0` (independent of
`M`) such that for every `M > 0` there exist a compact set `K ⊆ Ω`, a constant `δ₀ > 0`, and a
`C²` weight `ρ : Ω → [0, B]` whose compound Levi curvature on `(0, m)`-forms (`q ≤ m ≤ n`) is at
least `δ₀` on `Ω` and at least `M` on `Ω \ K`. -/
theorem exists_propertyPq_global_weight {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    (hPq : HasPropertyPq q (frontier Ω)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ M : ℝ, 0 < M →
        ∃ (K : Set (EuclideanSpace ℂ (Fin n))) (δ₀ : ℝ)
          (ρ : EuclideanSpace ℂ (Fin n) → ℝ),
          IsCompact K ∧ K ⊆ Ω ∧ 0 < δ₀ ∧ ContDiffOn ℝ 2 ρ Ω ∧
          (∀ z ∈ Ω, 0 ≤ ρ z ∧ ρ z ≤ B) ∧
          (∀ (m : ℕ), q ≤ m → m ≤ n →
            ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
              z ∈ piEquiv n '' Ω →
                δ₀ * ∑ I ∈ powersetCard m (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 ≤
                  ∑ K' ∈ powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
                    (TauCeti.leviForm (ρ ∘ (piEquiv n).symm) z
                      (signedFormSlice g K' z) (signedFormSlice g K' z)).re) ∧
          (∀ (m : ℕ), q ≤ m → m ≤ n →
            ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
              z ∈ piEquiv n '' (Ω \ K) →
                M * ∑ I ∈ powersetCard m (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 ≤
                  ∑ K' ∈ powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
                    (TauCeti.leviForm (ρ ∘ (piEquiv n).symm) z
                      (signedFormSlice g K' z) (signedFormSlice g K' z)).re) := by
  refine ⟨sigmaRamp 1 + 1, by linarith [sigmaRamp_nonneg 1], fun M hM ↦ ?_⟩
  have hopen : IsOpen Ω := hsm.1
  obtain ⟨r, hr_cd, hr_bd, hr_levi, hr_cpt⟩ :=
    exists_bounded_c2_psh_exhaustion_of_hasSmoothBoundary hbdd hΩ hsm
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΩ_R : ∀ z ∈ Ω, ‖z‖ ≤ R := fun z hz ↦ by
    have h1 := Metric.mem_closedBall.1 (hR₀ hz)
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  let δ₀ : ℝ := (R ^ 2 + 1)⁻¹
  have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨U, φ, hU_open, hφ_cd, hfr_U, hφ_01, hφ_eig⟩ :=
    (hasPropertyPq_iff_sumSmallestEigenvalues hqn).1 hPq M hM
  let F : Set (EuclideanSpace ℂ (Fin n)) := closure Ω \ U
  have hF_cpt : IsCompact F :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).diff hU_open
  have hF_sub_Ω : F ⊆ Ω := fun z ⟨hzcl, hznotU⟩ ↦ by
    have hcl : closure Ω = Ω ∪ frontier Ω := by
      rw [frontier, hopen.interior_eq]; exact (union_sdiff_cancel subset_closure).symm
    exact (hcl ▸ hzcl).resolve_right fun hfr ↦ hznotU (hfr_U hfr)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ z ∈ F, r z ≤ -4 * δ := by
    by_cases hFne : F.Nonempty
    · obtain ⟨z₀, hz₀F, hz₀max⟩ := hF_cpt.exists_isMaxOn hFne (hr_cd.continuousOn.mono hF_sub_Ω)
      have hneg : r z₀ < 0 := (hr_bd z₀ (hF_sub_Ω hz₀F)).2
      refine ⟨min (1 / 4) (-r z₀ / 4), lt_min (by norm_num) (by linarith), min_le_left _ _,
        fun z hz ↦ ?_⟩
      have hle : r z ≤ r z₀ := hz₀max hz
      have hmin : min (1 / 4) (-r z₀ / 4) ≤ -r z₀ / 4 := min_le_right _ _
      linarith
    · exact ⟨1 / 4, by norm_num, le_rfl, fun z hz ↦ absurd ⟨z, hz⟩ hFne⟩
  obtain ⟨δ, hδ_pos, _, hF_r⟩ := hδ_ex
  let W₁ : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | -4 * δ < r z}
  let W₂ : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | r z < -2 * δ}
  have hW₁_open : IsOpen W₁ := hr_cd.continuousOn.isOpen_inter_preimage hopen isOpen_Ioi
  have hW₂_open : IsOpen W₂ := hr_cd.continuousOn.isOpen_inter_preimage hopen isOpen_Iio
  have hW₁_sub_U : W₁ ⊆ U := fun z ⟨hzΩ, hgt⟩ ↦ by
    by_contra hnotU
    have hle := hF_r z ⟨subset_closure hzΩ, hnotU⟩
    linarith
  let A : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ φ z + δ⁻¹ * r z
  have hA_cd : ContDiffOn ℝ 2 A W₁ :=
    (hφ_cd.mono hW₁_sub_U).add (contDiffOn_const.mul (hr_cd.mono fun _ hz ↦ hz.1))
  let ρ₀ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦
    if -3 * δ < r z then sigmaRamp (A z) else 0
  have hEq_W₁ : ∀ z ∈ W₁, ρ₀ z = sigmaRamp (A z) := fun z ⟨hzΩ, hgt⟩ ↦ by
    dsimp only [ρ₀]
    split_ifs with h3
    · rfl
    · push Not at h3
      have hφ1 : φ z ≤ 1 := (hφ_01 z (hW₁_sub_U ⟨hzΩ, hgt⟩)).2
      have hmul : δ⁻¹ * r z ≤ -3 := by
        have h1 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hδ_pos.le)
        have h2 : δ⁻¹ * (-3 * δ) = -3 := by field_simp [hδ_pos.ne']
        linarith
      exact (sigmaRamp_eq_zero_of_le (by dsimp only [A]; linarith)).symm
  have hEq_W₂ : ∀ z ∈ W₂, ρ₀ z = 0 := fun z ⟨hzΩ, hlt⟩ ↦ by
    dsimp only [ρ₀]
    split_ifs with h3
    · have hzW₁ : z ∈ W₁ := ⟨hzΩ, by linarith⟩
      have hφ1 : φ z ≤ 1 := (hφ_01 z (hW₁_sub_U hzW₁)).2
      have hmul : δ⁻¹ * r z ≤ -2 := by
        have h1 := mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.2 hδ_pos.le)
        have h2 : δ⁻¹ * (-2 * δ) = -2 := by field_simp [hδ_pos.ne']
        linarith
      exact sigmaRamp_eq_zero_of_le (by dsimp only [A]; linarith)
    · rfl
  have hρ₀_cd : ContDiffOn ℝ 2 ρ₀ Ω := fun z hz ↦ by
    by_cases hgt : -4 * δ < r z
    · have hcd : ContDiffAt ℝ 2 (sigmaRamp ∘ A) z :=
        (contDiff_sigmaRamp.contDiffAt.of_le (by simp)).comp z
          (hA_cd.contDiffAt (hW₁_open.mem_nhds ⟨hz, hgt⟩))
      exact (hcd.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds ⟨hz, hgt⟩) hEq_W₁)).contDiffWithinAt
    · push Not at hgt
      have hzW₂ : z ∈ W₂ := ⟨hz, by linarith⟩
      exact (contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW₂_open.mem_nhds hzW₂) hEq_W₂)).contDiffWithinAt
  have hρ₀_bd : ∀ z ∈ Ω, 0 ≤ ρ₀ z ∧ ρ₀ z ≤ sigmaRamp 1 := fun z hz ↦ by
    dsimp only [ρ₀]
    split_ifs with h3
    · have hzW₁ : z ∈ W₁ := ⟨hz, by linarith⟩
      have hφ1 : φ z ≤ 1 := (hφ_01 z (hW₁_sub_U hzW₁)).2
      have hrn : r z < 0 := (hr_bd z hz).2
      have hAle : A z ≤ 1 := by
        dsimp only [A]
        have : δ⁻¹ * r z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hδ_pos.le) hrn.le
        linarith
      exact ⟨sigmaRamp_nonneg _, sigmaRamp_mono hAle⟩
    · exact ⟨le_rfl, sigmaRamp_nonneg 1⟩
  let ρ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ρ₀ z + δ₀ * ‖z‖ ^ 2
  let K : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | r z ≤ -(δ / 2)}
  have hK_cpt : IsCompact K := hr_cpt (δ / 2) (half_pos hδ_pos)
  have hK_sub : K ⊆ Ω := fun _ hz ↦ hz.1
  have hnorm_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) ↦ δ₀ * ‖z‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℂ)
  have hρ_cd : ContDiffOn ℝ 2 ρ Ω := hρ₀_cd.add hnorm_cd.contDiffOn
  have hρ_bd : ∀ z ∈ Ω, 0 ≤ ρ z ∧ ρ z ≤ sigmaRamp 1 + 1 := fun z hz ↦ by
    have h0 := hρ₀_bd z hz
    have hq_nn : 0 ≤ δ₀ * ‖z‖ ^ 2 := mul_nonneg hδ₀_pos.le (sq_nonneg _)
    have hq_le : δ₀ * ‖z‖ ^ 2 ≤ 1 := by
      have h1 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hΩ_R z hz) 2
      have h2 : δ₀ * ‖z‖ ^ 2 ≤ δ₀ * (R ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ₀_pos.le
      have h3 : δ₀ * (R ^ 2 + 1) = 1 := inv_mul_cancel₀ (by positivity)
      linarith
    exact ⟨by linarith, by linarith⟩
  -- Key eigenvalue lower bound for `ρ₀` and `ρ` at any `z ∈ Ω` and any `q ≤ m ≤ n`.
  have hA_eig (z : EuclideanSpace ℂ (Fin n)) (hzW₁ : z ∈ W₁) (m : ℕ) (hqm : q ≤ m) (hmn : m ≤ n) :
      M ≤ (isHermitian_leviFormMatrix (hA_cd.contDiffAt (hW₁_open.mem_nhds hzW₁))
        ).sumSmallestEigenvalues m := by
    have hφ_at : ContDiffAt ℝ 2 φ z := hφ_cd.contDiffAt (hU_open.mem_nhds (hW₁_sub_U hzW₁))
    have hr_at : ContDiffAt ℝ 2 r z := hr_cd.contDiffAt (hopen.mem_nhds hzW₁.1)
    have hδr_at : ContDiffAt ℝ 2 (fun w ↦ δ⁻¹ * r w) z := contDiffAt_const.mul hr_at
    have hmat_A : leviFormMatrix A z = leviFormMatrix φ z + δ⁻¹ • leviFormMatrix r z := by
      rw [leviFormMatrix_add hφ_at hδr_at, leviFormMatrix_smul]
    have hH_φ := isHermitian_leviFormMatrix hφ_at
    have hH_r := isHermitian_leviFormMatrix hr_at
    have hH_δr := hH_r.smul (star_trivial δ⁻¹)
    have hδr_psd : (δ⁻¹ • leviFormMatrix r z).PosSemidef := by
      refine posSemidef_of_forall_re_inner_nonneg hH_δr fun v ↦ ?_
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, LinearMap.smul_apply,
        inner_smul_right]
      change 0 ≤ (((δ⁻¹ : ℝ) : ℂ) * ⟪v, (leviFormMatrix r z).toEuclideanLin v⟫_ℂ).re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← RCLike.re_eq_complex_re, re_inner_toEuclideanLin_leviFormMatrix_apply]
      exact mul_nonneg (inv_nonneg.2 hδ_pos.le) (hr_levi z hzW₁.1 v)
    have hφ_m : M ≤ hH_φ.sumSmallestEigenvalues m := by
      have hq_ge : M ≤ hH_φ.sumSmallestEigenvalues q := hφ_eig z (hW₁_sub_U hzW₁)
      exact hq_ge.trans (sumSmallestEigenvalues_le_of_nonneg_of_le hq1 hqm hmn hH_φ
        (hM.le.trans hq_ge))
    have hadd := hH_φ.le_sumSmallestEigenvalues_add hH_δr m
    have hcongr := Matrix.IsHermitian.sumSmallestEigenvalues_congr hmat_A.symm
      (hH_φ.add hH_δr) (isHermitian_leviFormMatrix (hA_cd.contDiffAt (hW₁_open.mem_nhds hzW₁))) m
    linarith [hδr_psd.sumSmallestEigenvalues_nonneg m]
  have hρ₀_eig_nn (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ Ω) (m : ℕ) (hqm : q ≤ m) (hmn : m ≤ n) :
      0 ≤ (isHermitian_leviFormMatrix (hρ₀_cd.contDiffAt (hopen.mem_nhds hz))
        ).sumSmallestEigenvalues m := by
    by_cases hgt : -4 * δ < r z
    · have hzW₁ : z ∈ W₁ := ⟨hz, hgt⟩
      have hAt := hA_cd.contDiffAt (hW₁_open.mem_nhds hzW₁)
      have hσAt : ContDiffAt ℝ 2 sigmaRamp (A z) := contDiff_sigmaRamp.contDiffAt.of_le (by simp)
      have hcomp_ge := sumSmallestEigenvalues_scalar_comp_ge (m := m) hσAt hAt
        (deriv_sigmaRamp_nonneg (A z)) (iteratedDeriv_two_sigmaRamp_nonneg (A z))
      have hEq := leviFormMatrix_congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds hzW₁) hEq_W₁)
      have hcongr := Matrix.IsHermitian.sumSmallestEigenvalues_congr hEq
        (isHermitian_leviFormMatrix (hρ₀_cd.contDiffAt (hopen.mem_nhds hz)))
        (isHermitian_leviFormMatrix (hσAt.comp z hAt)) m
      rw [hcongr]
      exact (mul_nonneg (deriv_sigmaRamp_nonneg (A z))
        (hM.le.trans (hA_eig z hzW₁ m hqm hmn))).trans hcomp_ge
    · push Not at hgt
      have hzW₂ : z ∈ W₂ := ⟨hz, by linarith⟩
      have hEq : leviFormMatrix ρ₀ z = 0 := by
        rw [leviFormMatrix_congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hW₂_open.mem_nhds hzW₂) hEq_W₂)]
        ext i j
        have hzero : (fun _ : EuclideanSpace ℂ (Fin n) ↦ (0 : ℝ)) =
            (0 : ℝ) • (fun _ : EuclideanSpace ℂ (Fin n) ↦ (0 : ℝ)) := by
          ext; simp
        change TauCeti.leviForm (fun _ ↦ (0 : ℝ)) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0
        rw [hzero, TauCeti.leviForm_smul]
        simp
      have hcongr := Matrix.IsHermitian.sumSmallestEigenvalues_congr hEq
        (isHermitian_leviFormMatrix (hρ₀_cd.contDiffAt (hopen.mem_nhds hz)))
        Matrix.isHermitian_zero m
      rw [hcongr, Matrix.IsHermitian.sumSmallestEigenvalues_zero_matrix]
  have hρ_eig_add (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ Ω) (m : ℕ) (hmn : m ≤ n) :
      (isHermitian_leviFormMatrix (hρ₀_cd.contDiffAt (hopen.mem_nhds hz))).sumSmallestEigenvalues
            m + (m : ℝ) * δ₀ =
        (isHermitian_leviFormMatrix (hρ_cd.contDiffAt (hopen.mem_nhds hz))).sumSmallestEigenvalues
          m := by
    have hρ₀_at := hρ₀_cd.contDiffAt (hopen.mem_nhds hz)
    have hmat : leviFormMatrix ρ z = leviFormMatrix ρ₀ z + δ₀ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [leviFormMatrix_add hρ₀_at hnorm_cd.contDiffAt, leviFormMatrix_smul,
        leviFormMatrix_norm_sq]
    have hshift := (isHermitian_leviFormMatrix hρ₀_at).sumSmallestEigenvalues_add_smul_real_one δ₀
      (by simpa using hmn)
    have hcongr := Matrix.IsHermitian.sumSmallestEigenvalues_congr hmat.symm
      ((isHermitian_leviFormMatrix hρ₀_at).add (Matrix.isHermitian_one.smul (star_trivial δ₀)))
      (isHermitian_leviFormMatrix (hρ_cd.contDiffAt (hopen.mem_nhds hz))) m
    exact hshift.symm.trans hcongr
  refine ⟨K, δ₀, ρ, hK_cpt, hK_sub, hδ₀_pos, hρ_cd, hρ_bd, ?_, ?_⟩
  · intro m hqm hmn g z hz
    rcases hz with ⟨x, hxΩ, rfl⟩
    have hsymm : (piEquiv n).symm (piEquiv n x) = x := (piEquiv n).symm_apply_apply x
    have hρ_at : ContDiffAt ℝ 2 ρ ((piEquiv n).symm (piEquiv n x)) := by
      rw [hsymm]; exact hρ_cd.contDiffAt (hopen.mem_nhds hxΩ)
    have heig : δ₀ ≤ (isHermitian_leviFormMatrix hρ_at).sumSmallestEigenvalues m := by
      have hcongr := Matrix.IsHermitian.sumSmallestEigenvalues_congr (by rw [hsymm])
        (isHermitian_leviFormMatrix hρ_at)
        (isHermitian_leviFormMatrix (hρ_cd.contDiffAt (hopen.mem_nhds hxΩ))) m
      rw [hcongr, ← hρ_eig_add x hxΩ m hmn]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hq1.trans hqm)
      have hmul : δ₀ ≤ (m : ℝ) * δ₀ := by nlinarith
      linarith [hρ₀_eig_nn x hxΩ m hqm hmn]
    exact compoundCurvature_ge_of_sumSmallestEigenvalues (hq1.trans hqm) hmn hρ_at heig g
  · intro m hqm hmn g z hz
    rcases hz with ⟨x, ⟨hxΩ, hxnotK⟩, rfl⟩
    have hsymm : (piEquiv n).symm (piEquiv n x) = x := (piEquiv n).symm_apply_apply x
    have hρ_at : ContDiffAt ℝ 2 ρ ((piEquiv n).symm (piEquiv n x)) := by
      rw [hsymm]; exact hρ_cd.contDiffAt (hopen.mem_nhds hxΩ)
    have hrx_gt : -(δ / 2) < r x := by
      by_contra hle; push Not at hle; exact hxnotK ⟨hxΩ, hle⟩
    have hxW₁ : x ∈ W₁ := ⟨hxΩ, by linarith⟩
    have hA_ge : -1 / 2 ≤ A x := by
      dsimp only [A]
      have hφ0 : 0 ≤ φ x := (hφ_01 x (hW₁_sub_U hxW₁)).1
      have h1 : δ⁻¹ * (-(δ / 2)) ≤ δ⁻¹ * r x :=
        mul_le_mul_of_nonneg_left hrx_gt.le (inv_nonneg.2 hδ_pos.le)
      have h2 : δ⁻¹ * (-(δ / 2)) = -1 / 2 := by field_simp [hδ_pos.ne']
      linarith
    have hρ₀_ge : M ≤ (isHermitian_leviFormMatrix (hρ₀_cd.contDiffAt (hopen.mem_nhds hxΩ))
        ).sumSmallestEigenvalues m := by
      have hAt := hA_cd.contDiffAt (hW₁_open.mem_nhds hxW₁)
      have hσAt : ContDiffAt ℝ 2 sigmaRamp (A x) := contDiff_sigmaRamp.contDiffAt.of_le (by simp)
      have hcomp_ge := sumSmallestEigenvalues_scalar_comp_ge (m := m) hσAt hAt
        (deriv_sigmaRamp_nonneg (A x)) (iteratedDeriv_two_sigmaRamp_nonneg (A x))
      have hEq := leviFormMatrix_congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds hxW₁) hEq_W₁)
      have hcongr := Matrix.IsHermitian.sumSmallestEigenvalues_congr hEq
        (isHermitian_leviFormMatrix (hρ₀_cd.contDiffAt (hopen.mem_nhds hxΩ)))
        (isHermitian_leviFormMatrix (hσAt.comp x hAt)) m
      rw [hcongr]
      have h1 : M ≤ deriv sigmaRamp (A x) * M := by
        have := mul_le_mul_of_nonneg_right (one_le_deriv_sigmaRamp hA_ge) hM.le
        linarith
      have h2 : deriv sigmaRamp (A x) * M ≤
          deriv sigmaRamp (A x) * (isHermitian_leviFormMatrix hAt).sumSmallestEigenvalues m :=
        mul_le_mul_of_nonneg_left (hA_eig x hxW₁ m hqm hmn) (deriv_sigmaRamp_nonneg (A x))
      exact (h1.trans h2).trans hcomp_ge
    have heig : M ≤ (isHermitian_leviFormMatrix hρ_at).sumSmallestEigenvalues m := by
      have hcongr := Matrix.IsHermitian.sumSmallestEigenvalues_congr (by rw [hsymm])
        (isHermitian_leviFormMatrix hρ_at)
        (isHermitian_leviFormMatrix (hρ_cd.contDiffAt (hopen.mem_nhds hxΩ))) m
      rw [hcongr, ← hρ_eig_add x hxΩ m hmn]
      have : 0 ≤ (m : ℝ) * δ₀ := by positivity
      linarith
    exact compoundCurvature_ge_of_sumSmallestEigenvalues (hq1.trans hqm) hmn hρ_at heig g

end GlobalWeightConstruction

end PaperLib.Complex

