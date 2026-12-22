/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Algebra.BigOperators.ByParts
import Mathlib.Algebra.Order.Chebyshev

/-!
# Decreasing Rearrangement, Top-$k$ $L^2$ Norms, and Ordered Weighted $L^2$ Seminorms

Decreasing magnitude rearrangements `sortedAbs`, top-$k$ $L^2$ norms `topKNorm`, and ordered
weighted $L^2$ seminorms `orderedWeightedSeminorm` on `EuclideanSpace ℝ ι`, with Abel summation
decomposition, symmetric-gauge invariance, and sharp Chebyshev and top-weight norm equivalences.

## Main declarations

- Combinators: `Optimization.sqrt_sum_mul_sq_le`, `Optimization.l2SumSeminorm`,
  `Optimization.l2ExpectSeminorm`.
- Top-$k$ $L^2$ norms: `Optimization.sortedAbs`, `Optimization.topKSqNormSq`,
  `Optimization.topKNorm`, `Optimization.topKSeminorm`, `Optimization.sum_sq_sortedAbs`,
  `Optimization.sum_sq_le_topKSqNormSq`, `Optimization.exists_powersetCard_sum_sq_eq_topKSqNormSq`,
  `Optimization.topKSqNormSq_eq_sup'`, `Optimization.topKNorm_add_le`,
  `Optimization.topKNorm_eq_zero_iff`, `Optimization.sum_mul_sq_le_topKSqNormSq`,
  `Optimization.topKSqNormSq_equiv_norm_sq`, `Optimization.topKSqNormSq_eq_norm_sq_iff`,
  `Optimization.div_card_mul_norm_sq_eq_topKSqNormSq_iff`.
- Ordered weighted $L^2$ norms: `Optimization.abelDiff`, `Optimization.abelDiff_nonneg`,
  `Optimization.orderedWeightedNormSq`, `Optimization.orderedWeightedNorm`,
  `Optimization.orderedWeightedSeminorm`, `Optimization.orderedWeightedNormSq_eq_abelSum`,
  `Optimization.orderedWeightedNorm_add_le`, `Optimization.orderedWeightedNorm_eq_zero_iff`,
  `Optimization.orderedWeightedNormSq_le_of_prefixSum_le`,
  `Optimization.orderedWeightedNormSq_le_top_mul_norm_sq`,
  `Optimization.sum_div_card_mul_norm_sq_le_orderedWeightedNormSq`,
  `Optimization.orderedWeightedNormSq_rearrangement_le`,
  `Optimization.isSymmetricGauge_orderedWeighted`.
- Sharpness witnesses: `Optimization.exists_orderedWeightedNorm_not_subadditive_without_antitone`,
  `Optimization.exists_not_chebyshev_lower_without_antitone`,
  `Optimization.exists_topKSqNormSq_equality_witnesses`,
  `Optimization.exists_orderedWeightedNorm_zero_weight_witness`.

## References

* Wenyu Chen, Rahul Mazumder, *Subgradient Regularized Multivariate Convex Regression at Scale*,
  arXiv:2005.11588 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace Optimization

/-! ### Private Helpers and Seminorm Combinators -/
private lemma euclideanSpace_norm_sq_eq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Weighted $\ell_2$ Minkowski triangle inequality. -/
theorem sqrt_sum_mul_sq_le {κ : Type*} (s : Finset κ) (α a b c : κ → ℝ)
    (hα : ∀ j ∈ s, 0 ≤ α j) (ha0 : ∀ j ∈ s, 0 ≤ a j) (hb0 : ∀ j ∈ s, 0 ≤ b j)
    (hc0 : ∀ j ∈ s, 0 ≤ c j) (habc : ∀ j ∈ s, a j ≤ b j + c j) :
    Real.sqrt (∑ j ∈ s, α j * (a j) ^ 2) ≤
      Real.sqrt (∑ j ∈ s, α j * (b j) ^ 2) + Real.sqrt (∑ j ∈ s, α j * (c j) ^ 2) := by
  have hBnn : 0 ≤ ∑ j ∈ s, α j * (b j) ^ 2 :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (hα j hj) (sq_nonneg _)
  have hCnn : 0 ≤ ∑ j ∈ s, α j * (c j) ^ 2 :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (hα j hj) (sq_nonneg _)
  rw [Real.sqrt_le_iff]; refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun j ↦ Real.sqrt (α j) * b j) (fun j ↦ Real.sqrt (α j) * c j)
  have hsqB : ∑ j ∈ s, (Real.sqrt (α j) * b j) ^ 2 = ∑ j ∈ s, α j * (b j) ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [mul_pow, Real.sq_sqrt (hα j hj)]
  have hsqC : ∑ j ∈ s, (Real.sqrt (α j) * c j) ^ 2 = ∑ j ∈ s, α j * (c j) ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [mul_pow, Real.sq_sqrt (hα j hj)]
  have hmul : ∑ j ∈ s, (Real.sqrt (α j) * b j) * (Real.sqrt (α j) * c j) =
      ∑ j ∈ s, α j * (b j * c j) := Finset.sum_congr rfl fun j hj ↦ by
    rw [show (Real.sqrt (α j) * b j) * (Real.sqrt (α j) * c j) =
        (Real.sqrt (α j) * Real.sqrt (α j)) * (b j * c j) by ring, Real.mul_self_sqrt (hα j hj)]
  rw [hsqB, hsqC, hmul] at hcs
  have hle : ∑ j ∈ s, α j * (a j) ^ 2 ≤ ∑ j ∈ s, α j * (b j + c j) ^ 2 :=
    Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (by nlinarith [ha0 j hj, hb0 j hj, hc0 j hj, habc j hj]) (hα j hj)
  have hexp : ∑ j ∈ s, α j * (b j + c j) ^ 2 =
      ∑ j ∈ s, α j * (b j) ^ 2 + 2 * ∑ j ∈ s, α j * (b j * c j) + ∑ j ∈ s, α j * (c j) ^ 2 := by
    simp_rw [add_sq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun j _ ↦ by ring)) rfl
  calc ∑ j ∈ s, α j * (a j) ^ 2 ≤ ∑ j ∈ s, α j * (b j + c j) ^ 2 := hle
    _ = _ := hexp
    _ ≤ (Real.sqrt (∑ j ∈ s, α j * (b j) ^ 2) + Real.sqrt (∑ j ∈ s, α j * (c j) ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hBnn, Real.sq_sqrt hCnn]; linarith

/-- Weighted $\ell_2$ sum of seminorms: `x ↦ √(∑ k ∈ s, c k * (p k x) ^ 2)`. -/
def l2SumSeminorm {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : Type*}
    (s : Finset κ) (c : κ → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k) (p : κ → Seminorm ℝ E) : Seminorm ℝ E :=
  Seminorm.of (fun x ↦ Real.sqrt (∑ k ∈ s, c k * (p k x) ^ 2))
    (fun x y ↦ sqrt_sum_mul_sq_le s c (fun k ↦ p k (x + y)) (fun k ↦ p k x) (fun k ↦ p k y) hc
      (fun k _ ↦ apply_nonneg (p k) _) (fun k _ ↦ apply_nonneg (p k) _)
      (fun k _ ↦ apply_nonneg (p k) _) (fun k _ ↦ map_add_le_add (p k) x y))
    (fun a x ↦ by
      rw [show (∑ k ∈ s, c k * (p k (a • x)) ^ 2) = a ^ 2 * ∑ k ∈ s, c k * (p k x) ^ 2 by
          simp_rw [map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring,
        Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, Real.norm_eq_abs])

@[simp, grind =] theorem l2SumSeminorm_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ : Type*} (s : Finset κ) (c : κ → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k) (p : κ → Seminorm ℝ E)
    (x : E) : l2SumSeminorm s c hc p x = Real.sqrt (∑ k ∈ s, c k * (p k x) ^ 2) := rfl

/-- Uniform $\ell_2$ expectation of seminorms: `x ↦ √(𝔼 k ∈ s, (p k x) ^ 2)`. -/
def l2ExpectSeminorm {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : Type*}
    (s : Finset κ) (p : κ → Seminorm ℝ E) : Seminorm ℝ E :=
  l2SumSeminorm s (fun _ ↦ (s.card : ℝ)⁻¹) (fun _ _ ↦ by positivity) p

@[simp, grind =] theorem l2ExpectSeminorm_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ : Type*} (s : Finset κ) (p : κ → Seminorm ℝ E) (x : E) :
    l2ExpectSeminorm s p x = Real.sqrt (𝔼 k ∈ s, (p k x) ^ 2) := by
  simp only [l2ExpectSeminorm, l2SumSeminorm_apply, Finset.expect_eq_sum_div_card,
    div_eq_inv_mul, Finset.mul_sum]

private lemma filter_lt_card_eq_nat {n k : ℕ} (hk : k ≤ n) :
    #(Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k) = k := by
  rw [show (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k) =
      Finset.univ.map (Fin.castLEEmb hk) from by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩,
    Finset.card_map, Finset.card_fin]

/-! ### 1. Sorted Magnitudes and Top-$k$ $L^2$ Norms -/
section TopKNorm
variable {ι : Type*} [Fintype ι]
/-- Decreasing rearrangement of coordinate absolute values `|x i|` of `x : EuclideanSpace ℝ ι`. -/
def sortedAbs (x : EuclideanSpace ℝ ι) : Fin (Fintype.card ι) → ℝ :=
  TauCeti.decSort (fun j ↦ |x ((Fintype.equivFin ι).symm j)|)

theorem sortedAbs_def (x : EuclideanSpace ℝ ι) :
    sortedAbs x = TauCeti.decSort (fun j ↦ |x ((Fintype.equivFin ι).symm j)|) := rfl

theorem sortedAbs_eq_decSort_of_equiv (e : ι ≃ Fin (Fintype.card ι)) (x : EuclideanSpace ℝ ι) :
    sortedAbs x = TauCeti.decSort (fun j ↦ |x (e.symm j)|) := by
  rw [show (fun j ↦ |x (e.symm j)|) = (fun j ↦ |x ((Fintype.equivFin ι).symm j)|) ∘
    (e.symm.trans (Fintype.equivFin ι)) from funext fun j ↦ by simp,
    TauCeti.decSort_comp_perm, sortedAbs_def]

theorem sortedAbs_fin_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    (j : Fin (Fintype.card (Fin N))) :
    sortedAbs x j = TauCeti.decSort (fun i ↦ |x i|) (Fin.cast (Fintype.card_fin N) j) := by
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) := (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv
  rw [sortedAbs_eq_decSort_of_equiv e]
  have hanti : Antitone (fun r : Fin (Fintype.card (Fin N)) ↦
      TauCeti.decSort (fun i ↦ |x i|) (Fin.cast (Fintype.card_fin N) r)) :=
    (TauCeti.decSort_antitone _).comp_monotone fun _ _ h ↦ h
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i : Fin N ↦ |x i|)
  have hdec := TauCeti.decSort_comp_perm (fun r ↦ |x (e.symm r)|)
    ((Fin.castOrderIso (Fintype.card_fin N)).toEquiv.trans
      (σ.trans (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv))
  rw [show (fun r ↦ |x (e.symm r)|) ∘ _ =
      fun r ↦ TauCeti.decSort (fun i ↦ |x i|) (Fin.cast (Fintype.card_fin N) r) from
      funext fun r ↦ by simp only [Function.comp_apply, Equiv.trans_apply, e, hσ]; rfl,
    TauCeti.decSort_eq_self_of_antitone hanti] at hdec
  exact congrFun hdec.symm j

theorem sortedAbs_antitone (x : EuclideanSpace ℝ ι) : Antitone (sortedAbs x) :=
  TauCeti.decSort_antitone _

theorem sortedAbs_nonneg (x : EuclideanSpace ℝ ι) (j : Fin (Fintype.card ι)) :
    0 ≤ sortedAbs x j := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i ↦ |x ((Fintype.equivFin ι).symm i)|)
  rw [sortedAbs_def, hσ]; exact abs_nonneg _

@[simp, grind =] theorem sortedAbs_zero : sortedAbs (0 : EuclideanSpace ℝ ι) = 0 := by
  ext j; obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort
    (fun i ↦ |(0 : EuclideanSpace ℝ ι) ((Fintype.equivFin ι).symm i)|)
  rw [sortedAbs_def, hσ]; simp

@[simp, grind =] theorem sortedAbs_neg (x : EuclideanSpace ℝ ι) :
    sortedAbs (-x) = sortedAbs x := by simp [sortedAbs_def]

@[simp, grind =] theorem sortedAbs_smul (c : ℝ) (x : EuclideanSpace ℝ ι) :
    sortedAbs (c • x) = fun j ↦ |c| * sortedAbs x j := by
  rw [sortedAbs_def, sortedAbs_def, ← TauCeti.decSort_const_mul (abs_nonneg c)]
  congr 1; ext j; simp [PiLp.smul_apply, smul_eq_mul, abs_mul]

theorem sortedAbs_comp_perm (σ : Equiv.Perm ι) (x : EuclideanSpace ℝ ι) :
    sortedAbs (WithLp.toLp 2 (fun i ↦ x (σ i))) = sortedAbs x := by
  rw [sortedAbs_eq_decSort_of_equiv (σ.trans (Fintype.equivFin ι)), sortedAbs_def]
  congr 1; ext j; simp

theorem sortedAbs_comp_sign (s : ι → ℝ) (hs : ∀ i, |s i| = 1) (x : EuclideanSpace ℝ ι) :
    sortedAbs (WithLp.toLp 2 (fun i ↦ s i * x i)) = sortedAbs x := by
  rw [sortedAbs_def, sortedAbs_def]; congr 1; ext j; simp [abs_mul, hs]

theorem sortedAbs_mono_of_abs_le {x y : EuclideanSpace ℝ ι} (h : ∀ i, |x i| ≤ |y i|) :
    sortedAbs x ≤ sortedAbs y := TauCeti.decSort_mono fun j ↦ h ((Fintype.equivFin ι).symm j)

theorem abs_le_sortedAbs_zero (x : EuclideanSpace ℝ ι) (hN : 0 < Fintype.card ι) (i : ι) :
    |x i| ≤ sortedAbs x ⟨0, hN⟩ := by
  simpa [sortedAbs_def] using
    TauCeti.le_decSort_zero (fun j ↦ |x ((Fintype.equivFin ι).symm j)|) hN (Fintype.equivFin ι i)

theorem sq_sortedAbs_eq_decSort (x : EuclideanSpace ℝ ι) :
    (fun j ↦ (sortedAbs x j) ^ 2) =
      TauCeti.decSort (fun j ↦ (x ((Fintype.equivFin ι).symm j)) ^ 2) := by
  let φ : ℝ → ℝ := fun t ↦ (max t 0) ^ 2
  have hφ : Monotone φ := fun a b hab ↦
    sq_le_sq' (by linarith [le_max_right a 0, le_max_right b 0]) (max_le_max_right 0 hab)
  have hcomp := TauCeti.decSort_comp_monotone hφ (fun j ↦ |x ((Fintype.equivFin ι).symm j)|)
  rw [show (fun j ↦ (sortedAbs x j) ^ 2) =
      φ ∘ TauCeti.decSort (fun j ↦ |x ((Fintype.equivFin ι).symm j)|) from funext fun j ↦ by
        simp only [Function.comp_apply, φ, sortedAbs_def]
        rw [max_eq_left (by simpa [sortedAbs_def] using sortedAbs_nonneg x j)],
    ← hcomp, show φ ∘ (fun j ↦ |x ((Fintype.equivFin ι).symm j)|) =
      fun j ↦ (x ((Fintype.equivFin ι).symm j)) ^ 2 from funext fun j ↦ by
        simp only [Function.comp_apply, φ]; rw [max_eq_left (abs_nonneg _), sq_abs]]

/-- Conservation of squared Euclidean norm under decreasing rearrangement `sortedAbs`. -/
theorem sum_sq_sortedAbs (x : EuclideanSpace ℝ ι) :
    ∑ j : Fin (Fintype.card ι), (sortedAbs x j) ^ 2 = ‖x‖ ^ 2 := by
  rw [sq_sortedAbs_eq_decSort, TauCeti.sum_decSort, euclideanSpace_norm_sq_eq]
  exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun _ ↦ rfl

/-- Squared top-$k$ $L^2$ norm of `x : EuclideanSpace ℝ ι`. -/
def topKSqNormSq (k : ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.prefixSum k (fun j ↦ (sortedAbs x j) ^ 2)

/-- Top-$k$ $L^2$ norm `√(topKSqNormSq k x)` on `EuclideanSpace ℝ ι`. -/
def topKNorm (k : ℕ) (x : EuclideanSpace ℝ ι) : ℝ := Real.sqrt (topKSqNormSq k x)

theorem topKSqNormSq_def (k : ℕ) (x : EuclideanSpace ℝ ι) :
    topKSqNormSq k x = TauCeti.prefixSum k (fun j ↦ (sortedAbs x j) ^ 2) := rfl

theorem topKNorm_def (k : ℕ) (x : EuclideanSpace ℝ ι) :
    topKNorm k x = Real.sqrt (topKSqNormSq k x) := rfl

@[simp, grind =] theorem topKSqNormSq_zero (k : ℕ) :
    topKSqNormSq k (0 : EuclideanSpace ℝ ι) = 0 := by simp [topKSqNormSq_def, TauCeti.prefixSum_def]

@[simp, grind =] theorem topKNorm_zero (k : ℕ) :
    topKNorm k (0 : EuclideanSpace ℝ ι) = 0 := by simp [topKNorm_def]

@[simp, grind =] theorem topKSqNormSq_zero_index (x : EuclideanSpace ℝ ι) :
    topKSqNormSq 0 x = 0 := by simp [topKSqNormSq_def]

@[simp, grind =] theorem topKSqNormSq_min (k : ℕ) (x : EuclideanSpace ℝ ι) :
    topKSqNormSq (min k (Fintype.card ι)) x = topKSqNormSq k x := TauCeti.prefixSum_min k _

theorem topKSqNormSq_of_card_le {k : ℕ} (hk : Fintype.card ι ≤ k) (x : EuclideanSpace ℝ ι) :
    topKSqNormSq k x = ‖x‖ ^ 2 := by
  rw [topKSqNormSq_def, TauCeti.prefixSum_of_le hk, sum_sq_sortedAbs]

theorem topKNorm_of_card_le {k : ℕ} (hk : Fintype.card ι ≤ k) (x : EuclideanSpace ℝ ι) :
    topKNorm k x = ‖x‖ := by
  rw [topKNorm_def, topKSqNormSq_of_card_le hk, Real.sqrt_sq (norm_nonneg x)]

theorem topKSqNormSq_nonneg (k : ℕ) (x : EuclideanSpace ℝ ι) : 0 ≤ topKSqNormSq k x := by
  rw [topKSqNormSq_def, TauCeti.prefixSum_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem topKNorm_nonneg (k : ℕ) (x : EuclideanSpace ℝ ι) : 0 ≤ topKNorm k x := Real.sqrt_nonneg _

@[simp, grind =] theorem topKNorm_sq (k : ℕ) (x : EuclideanSpace ℝ ι) :
    (topKNorm k x) ^ 2 = topKSqNormSq k x := Real.sq_sqrt (topKSqNormSq_nonneg k x)

@[simp, grind =] theorem topKSqNormSq_neg (k : ℕ) (x : EuclideanSpace ℝ ι) :
    topKSqNormSq k (-x) = topKSqNormSq k x := by simp [topKSqNormSq_def]

@[simp, grind =] theorem topKSqNormSq_smul (k : ℕ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    topKSqNormSq k (c • x) = c ^ 2 * topKSqNormSq k x := by
  simp only [topKSqNormSq_def, sortedAbs_smul, mul_pow, sq_abs, TauCeti.prefixSum_def,
    Finset.mul_sum]

@[simp, grind =] theorem topKNorm_smul (k : ℕ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    topKNorm k (c • x) = |c| * topKNorm k x := by
  rw [topKNorm_def, topKSqNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← topKNorm_def]

theorem topKSqNormSq_comp_perm (k : ℕ) (σ : Equiv.Perm ι) (x : EuclideanSpace ℝ ι) :
    topKSqNormSq k (WithLp.toLp 2 (fun i ↦ x (σ i))) = topKSqNormSq k x := by
  simp [topKSqNormSq_def, sortedAbs_comp_perm]

theorem topKSqNormSq_mono_index (x : EuclideanSpace ℝ ι) : Monotone (topKSqNormSq · x) :=
  TauCeti.monotone_prefixSum fun _ ↦ sq_nonneg _

theorem topKSqNormSq_mono_of_abs_le (k : ℕ) {x y : EuclideanSpace ℝ ι}
    (h : ∀ i, |x i| ≤ |y i|) : topKSqNormSq k x ≤ topKSqNormSq k y :=
  TauCeti.prefixSum_mono k fun j ↦ sq_le_sq'
    (by linarith [sortedAbs_nonneg x j, sortedAbs_nonneg y j]) (sortedAbs_mono_of_abs_le h j)

/-- The sum of squared coordinates over any `S` with `S.card ≤ k` is at most `topKSqNormSq k x`. -/
theorem sum_sq_le_topKSqNormSq {k : ℕ} (x : EuclideanSpace ℝ ι) {S : Finset ι}
    (hS : S.card ≤ k) : ∑ i ∈ S, (x i) ^ 2 ≤ topKSqNormSq k x := by
  let e := Fintype.equivFin ι; let T : Finset (Fin (Fintype.card ι)) := S.map e.toEmbedding
  have hdec := TauCeti.sum_le_prefixSum_decSort (fun j ↦ (x (e.symm j)) ^ 2) T
  rw [← sq_sortedAbs_eq_decSort] at hdec
  calc ∑ i ∈ S, (x i) ^ 2 = ∑ j ∈ T, (x (e.symm j)) ^ 2 := by
        rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp [e]
    _ ≤ TauCeti.prefixSum T.card (fun j ↦ (sortedAbs x j) ^ 2) := hdec
    _ ≤ TauCeti.prefixSum k (fun j ↦ (sortedAbs x j) ^ 2) :=
        TauCeti.monotone_prefixSum (fun j ↦ sq_nonneg (sortedAbs x j))
          (by rw [Finset.card_map]; exact hS)

private lemma topK_attaining_finset (k : ℕ) (x : EuclideanSpace ℝ ι) :
    ∃ S ∈ Finset.univ.powersetCard (min k (Fintype.card ι)),
      ∑ i ∈ S, (x i) ^ 2 = topKSqNormSq k x ∧ (∀ i ∈ S, ∀ j ∉ S, (x j) ^ 2 ≤ (x i) ^ 2) := by
  classical
  let e := Fintype.equivFin ι; let π := Tuple.sortDesc (fun j ↦ (x (e.symm j)) ^ 2)
  let S : Finset ι := ((Finset.univ.filter fun j : Fin (Fintype.card ι) ↦
    (j : ℕ) < min k (Fintype.card ι)).map π.toEmbedding).map e.symm.toEmbedding
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, by
    rw [Finset.card_map, Finset.card_map]; exact filter_lt_card_eq_nat (min_le_right _ _)⟩, ?_, ?_⟩
  · rw [Finset.sum_map, Finset.sum_map, ← topKSqNormSq_min, topKSqNormSq_def,
      sq_sortedAbs_eq_decSort, TauCeti.prefixSum_def]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Equiv.toEmbedding_apply, e, π]; rw [TauCeti.decSort_eq_comp_sortDesc]; simp
  · intro i hi j hj
    simp only [S, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi
    rcases hi with ⟨_, ⟨i', hi', rfl⟩, rfl⟩
    let j' : Fin (Fintype.card ι) := π.symm (e j)
    have hj'_ge : ¬ (j' : ℕ) < min k (Fintype.card ι) := fun hlt ↦ hj (by
      simp only [S, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨π j', ⟨j', hlt, rfl⟩, by simp [j', e]⟩)
    have hanti := TauCeti.decSort_antitone (fun r ↦ (x (e.symm r)) ^ 2)
      (Fin.le_def.mpr (by omega : (i' : ℕ) ≤ (j' : ℕ)))
    rw [TauCeti.decSort_eq_comp_sortDesc] at hanti
    simpa only [Function.comp_apply, j', π, e, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      using hanti

/-- There exists `S` of cardinality `min k (Fintype.card ι)` attaining `topKSqNormSq k x`. -/
theorem exists_powersetCard_sum_sq_eq_topKSqNormSq (k : ℕ) (x : EuclideanSpace ℝ ι) :
    ∃ S ∈ Finset.univ.powersetCard (min k (Fintype.card ι)),
      ∑ i ∈ S, (x i) ^ 2 = topKSqNormSq k x :=
  let ⟨S, hS, heq, _⟩ := topK_attaining_finset k x; ⟨S, hS, heq⟩

/-- `topKSqNormSq k x` equals the supremum of `∑ i ∈ S, (x i) ^ 2` over subsets of cardinality
`min k (Fintype.card ι)`. -/
theorem topKSqNormSq_eq_sup' (k : ℕ) (x : EuclideanSpace ℝ ι) :
    topKSqNormSq k x =
      (Finset.univ.powersetCard (min k (Fintype.card ι))).sup'
        (Finset.powersetCard_nonempty.mpr (by simp)) (fun S ↦ ∑ i ∈ S, (x i) ^ 2) := by
  apply le_antisymm
  · obtain ⟨S, hS, hSeq⟩ := exists_powersetCard_sum_sq_eq_topKSqNormSq k x
    exact hSeq ▸ Finset.le_sup' (fun T : Finset ι ↦ ∑ i ∈ T, (x i) ^ 2) hS
  · exact Finset.sup'_le _ _ fun S hS ↦
      sum_sq_le_topKSqNormSq x ((Finset.mem_powersetCard.mp hS).2.trans_le (min_le_left _ _))

/-- Triangle inequality for `topKNorm k`. -/
theorem topKNorm_add_le (k : ℕ) (x y : EuclideanSpace ℝ ι) :
    topKNorm k (x + y) ≤ topKNorm k x + topKNorm k y := by
  obtain ⟨S, hS, hSeq⟩ := exists_powersetCard_sum_sq_eq_topKSqNormSq k (x + y)
  have hScard : S.card ≤ k := (Finset.mem_powersetCard.mp hS).2.trans_le (min_le_left _ _)
  have htri : Real.sqrt (∑ i ∈ S, ((x + y) i) ^ 2) ≤
      Real.sqrt (∑ i ∈ S, (x i) ^ 2) + Real.sqrt (∑ i ∈ S, (y i) ^ 2) := by
    simpa only [one_mul, sq_abs] using sqrt_sum_mul_sq_le S (fun _ ↦ 1) (fun i ↦ |(x + y) i|)
      (fun i ↦ |x i|) (fun i ↦ |y i|) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ abs_nonneg _)
      (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
      (fun i _ ↦ by simpa only [PiLp.add_apply] using abs_add_le (x i) (y i))
  calc topKNorm k (x + y) = Real.sqrt (∑ i ∈ S, ((x + y) i) ^ 2) := by rw [topKNorm_def, hSeq]
    _ ≤ Real.sqrt (∑ i ∈ S, (x i) ^ 2) + Real.sqrt (∑ i ∈ S, (y i) ^ 2) := htri
    _ ≤ topKNorm k x + topKNorm k y := add_le_add
        (Real.sqrt_le_sqrt (sum_sq_le_topKSqNormSq x hScard))
        (Real.sqrt_le_sqrt (sum_sq_le_topKSqNormSq y hScard))

/-- Top-$k$ $L^2$ norm packaged as a `Seminorm ℝ (EuclideanSpace ℝ ι)`. -/
def topKSeminorm (k : ℕ) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  Seminorm.of (topKNorm k) (topKNorm_add_le k) (fun a x ↦ by
    simpa only [Real.norm_eq_abs] using topKNorm_smul k a x)

@[simp, grind =] theorem topKSeminorm_apply (k : ℕ) (x : EuclideanSpace ℝ ι) :
    topKSeminorm k x = topKNorm k x := rfl

/-- For `0 < k`, `topKNorm k` is definite (`topKNorm k x = 0 ↔ x = 0`). -/
theorem topKNorm_eq_zero_iff {k : ℕ} (hk : 0 < k) (x : EuclideanSpace ℝ ι) :
    topKNorm k x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩; ext i
  have hsq : topKSqNormSq k x = 0 := by rw [← topKNorm_sq k x, h]; ring
  have h1 : (x i) ^ 2 ≤ topKSqNormSq k x := by
    simpa using sum_sq_le_topKSqNormSq x (S := {i}) (by simpa using Nat.succ_le_of_lt hk)
  exact sq_eq_zero_iff.mp (le_antisymm (hsq ▸ h1) (sq_nonneg _))

/-- **Variational linear-programming characterization of `topKSqNormSq`**. -/
theorem sum_mul_sq_le_topKSqNormSq {k : ℕ} (x : EuclideanSpace ℝ ι) {π : ι → ℝ}
    (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1) (hπsum : ∑ i : ι, π i ≤ (k : ℝ)) :
    ∑ i : ι, π i * (x i) ^ 2 ≤ topKSqNormSq k x := by
  classical
  rcases le_or_gt (Fintype.card ι) k with hNk | hkN
  · rw [topKSqNormSq_of_card_le hNk, euclideanSpace_norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hπ1 i)
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hzero : ∀ i, π i = 0 := fun i ↦ by
        have hle := Finset.single_le_sum (fun j _ ↦ hπ0 j) (Finset.mem_univ i)
        linarith [hπ0 i, show ∑ j : ι, π j ≤ 0 by simpa using hπsum]
      simp [hzero]
    · obtain ⟨S, hS, hSeq, hsep⟩ := topK_attaining_finset k x
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2.trans (min_eq_left hkN.le)
      obtain ⟨i0, hi0, hi0_min⟩ := Finset.exists_min_image S (fun i ↦ (x i) ^ 2)
        (Finset.card_pos.mp (hScard ▸ hkpos))
      let t := (x i0) ^ 2
      have hsplitS : ∑ i ∈ S, (1 - π i) * t ≤ ∑ i ∈ S, (1 - π i) * (x i) ^ 2 :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hi0_min i hi) (sub_nonneg.mpr (hπ1 i))
      have hsplitSc : ∑ j ∈ Sᶜ, π j * (x j) ^ 2 ≤ ∑ j ∈ Sᶜ, π j * t :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hsep i0 hi0 j (Finset.mem_compl.mp hj)) (hπ0 j)
      have hdiff_sum : (∑ i ∈ S, (1 - π i) * t) - ∑ j ∈ Sᶜ, π j * t =
          ((k : ℝ) - ∑ i : ι, π i) * t := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, mul_one, hScard, ← Finset.sum_add_sum_compl S π]; ring
      have h1 : ∑ i ∈ S, (x i) ^ 2 - ∑ i ∈ S, π i * (x i) ^ 2 = ∑ i ∈ S, (1 - π i) * (x i) ^ 2 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      calc ∑ i : ι, π i * (x i) ^ 2
          = ∑ i ∈ S, π i * (x i) ^ 2 + ∑ j ∈ Sᶜ, π j * (x j) ^ 2 :=
              (Finset.sum_add_sum_compl S _).symm
        _ ≤ ∑ i ∈ S, π i * (x i) ^ 2 + ∑ j ∈ Sᶜ, π j * t := add_le_add le_rfl hsplitSc
        _ = topKSqNormSq k x - ∑ i ∈ S, (1 - π i) * (x i) ^ 2 + ∑ j ∈ Sᶜ, π j * t := by
              rw [← hSeq, ← h1]; ring
        _ ≤ topKSqNormSq k x - ((k : ℝ) - ∑ i : ι, π i) * t := by linarith [hsplitS, hdiff_sum]
        _ ≤ topKSqNormSq k x := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hπsum) (sq_nonneg _))

/-- Upper bound `topKSqNormSq k x ≤ ‖x‖ ^ 2` for all `k : ℕ`. -/
theorem topKSqNormSq_le_norm_sq (k : ℕ) (x : EuclideanSpace ℝ ι) : topKSqNormSq k x ≤ ‖x‖ ^ 2 := by
  rw [← topKSqNormSq_min k x, ← topKSqNormSq_of_card_le (le_refl (Fintype.card ι))]
  exact topKSqNormSq_mono_index x (min_le_right k (Fintype.card ι))

/-- Lower bound `(min k (Fintype.card ι) / Fintype.card ι) * ‖x‖ ^ 2 ≤ topKSqNormSq k x`. -/
theorem div_card_mul_norm_sq_le_topKSqNormSq (k : ℕ) (x : EuclideanSpace ℝ ι) :
    (min k (Fintype.card ι) : ℝ) / Fintype.card ι * ‖x‖ ^ 2 ≤ topKSqNormSq k x := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hN | hN
  · have hx : x = 0 := by ext i; exact ((Fintype.card_eq_zero_iff.mp hN).false i).elim
    simp [hx]
  · let m := min k (Fintype.card ι); have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hN
    have hbound := sum_mul_sq_le_topKSqNormSq (k := m) x (π := fun _ ↦ (m : ℝ) / Fintype.card ι)
      (fun _ ↦ div_nonneg (Nat.cast_nonneg _) hN_pos.le)
      (fun _ ↦ (div_le_one hN_pos).mpr (Nat.cast_le.mpr (min_le_right _ _)))
      (by simp [Finset.sum_const, mul_div_cancel₀ _ hN_pos.ne'])
    rw [← topKSqNormSq_min k x, ← Nat.cast_min]
    simpa only [← Finset.mul_sum, ← euclideanSpace_norm_sq_eq] using hbound

/-- **Norm equivalence between `topKSqNormSq k` and the Euclidean norm** (`k ≤ Fintype.card ι`). -/
theorem topKSqNormSq_equiv_norm_sq {k : ℕ} (hk : k ≤ Fintype.card ι) (x : EuclideanSpace ℝ ι) :
    (k : ℝ) / Fintype.card ι * ‖x‖ ^ 2 ≤ topKSqNormSq k x ∧ topKSqNormSq k x ≤ ‖x‖ ^ 2 :=
  ⟨by have h := div_card_mul_norm_sq_le_topKSqNormSq k x; rwa [← Nat.cast_min, min_eq_left hk] at h,
    topKSqNormSq_le_norm_sq k x⟩

/-- **Upper-bound equality characterization**: `topKSqNormSq k x = ‖x‖ ^ 2` iff the tail from `k`
onward vanishes. -/
theorem topKSqNormSq_eq_norm_sq_iff (k : ℕ) (x : EuclideanSpace ℝ ι) :
    topKSqNormSq k x = ‖x‖ ^ 2 ↔
      ∀ j : Fin (Fintype.card ι), k ≤ (j : ℕ) → sortedAbs x j = 0 := by
  rw [← sum_sq_sortedAbs x, topKSqNormSq_def, TauCeti.prefixSum_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < k) (fun j ↦ (sortedAbs x j) ^ 2)]
  have htail_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ ¬(j : ℕ) < k),
      (sortedAbs x j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro heq j hj
    have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ ¬(i : ℕ) < k),
        (sortedAbs x i) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsum0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mpr hj⟩))
  · intro hzero
    have ht : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ ¬(j : ℕ) < k),
        (sortedAbs x j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hzero j (not_lt.mp (Finset.mem_filter.mp hj).2)]
    linarith

/-- **Lower-bound equality characterization**: for `0 < k < Fintype.card ι`,
`(k : ℝ) / Fintype.card ι * ‖x‖ ^ 2 = topKSqNormSq k x` iff `|x i|` is constant across `i`. -/
theorem div_card_mul_norm_sq_eq_topKSqNormSq_iff {k : ℕ} (hk0 : 0 < k)
    (hkN : k < Fintype.card ι) (x : EuclideanSpace ℝ ι) :
    (k : ℝ) / Fintype.card ι * ‖x‖ ^ 2 = topKSqNormSq k x ↔ ∃ c : ℝ, ∀ i : ι, |x i| = c := by
  let N := Fintype.card ι; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hk0.trans hkN)
  let a : Fin N → ℝ := sortedAbs x
  let A : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < k
  have hAcard : A.card = k := filter_lt_card_eq_nat hkN.le
  have hAc_card : Aᶜ.card = N - k := by rw [Finset.card_compl, Fintype.card_fin, hAcard]
  have hdiff : (N : ℝ) * (topKSqNormSq k x - (k : ℝ) / N * ‖x‖ ^ 2) =
      ∑ j ∈ A, ∑ m ∈ Aᶜ, ((a j) ^ 2 - (a m) ^ 2) := by
    rw [← sum_sq_sortedAbs x]
    change (N : ℝ) * (TauCeti.prefixSum k (fun j ↦ (a j) ^ 2) -
      (k : ℝ) / N * ∑ j : Fin N, (a j) ^ 2) = _
    rw [TauCeti.prefixSum_def, show Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k) = A from rfl,
      ← Finset.sum_add_sum_compl A (fun j ↦ (a j) ^ 2)]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hAcard, hAc_card, Nat.cast_sub hkN.le]
    have hkN_div : (N : ℝ) * ((k : ℝ) / N) = k := mul_div_cancel₀ _ hN_pos.ne'
    calc (N : ℝ) * (∑ j ∈ A, (a j) ^ 2 - (k : ℝ) / N *
          (∑ j ∈ A, (a j) ^ 2 + ∑ m ∈ Aᶜ, (a m) ^ 2))
        = ((N : ℝ) - (N : ℝ) * ((k : ℝ) / N)) * ∑ j ∈ A, (a j) ^ 2 -
            ((N : ℝ) * ((k : ℝ) / N)) * ∑ m ∈ Aᶜ, (a m) ^ 2 := by ring
      _ = ((N : ℝ) - k) * ∑ j ∈ A, (a j) ^ 2 - (k : ℝ) * ∑ m ∈ Aᶜ, (a m) ^ 2 := by rw [hkN_div]
  have hterm_nn : ∀ j ∈ A, ∀ m ∈ Aᶜ, 0 ≤ (a j) ^ 2 - (a m) ^ 2 := fun j hj m hm ↦ by
    have hjm : j ≤ m := Fin.le_def.mpr (by
      simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hj hm; omega)
    linarith [sq_le_sq' (by linarith [sortedAbs_nonneg x j, sortedAbs_nonneg x m])
      (sortedAbs_antitone x hjm)]
  constructor
  · intro heq
    have hzero : ∑ j ∈ A, ∑ m ∈ Aᶜ, ((a j) ^ 2 - (a m) ^ 2) = 0 := by
      rw [← hdiff, ← heq, sub_self, mul_zero]
    have ha_eq : ∀ j ∈ A, ∀ m ∈ Aᶜ, a j = a m := fun j hj m hm ↦ by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j' hj' ↦
        Finset.sum_nonneg fun m' hm' ↦ hterm_nn j' hj' m' hm').mp hzero j hj
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun m' hm' ↦ hterm_nn j hj m' hm').mp h1 m hm
      nlinarith [sortedAbs_nonneg x j, sortedAbs_nonneg x m]
    let j0 : Fin N := ⟨0, hk0.trans hkN⟩; let m0 : Fin N := ⟨k, hkN⟩
    refine ⟨a j0, fun i ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun r ↦ |x ((Fintype.equivFin ι).symm r)|)
    let r : Fin N := σ.symm (Fintype.equivFin ι i)
    rw [show |x i| = a r from by
      simp only [a, sortedAbs_def, hσ, Function.comp_apply, r, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply]]
    by_cases hrA : r ∈ A
    · exact (ha_eq r hrA m0 (by simp [A, m0])).trans
        (ha_eq j0 (by simp [A, j0, hk0]) m0 (by simp [A, m0])).symm
    · exact (ha_eq j0 (by simp [A, j0, hk0]) r (Finset.mem_compl.mpr hrA)).symm
  · rintro ⟨c, hc⟩
    have hconst : ∀ j : Fin N, a j = c := fun j ↦ by
      simp only [a, sortedAbs_def, show (fun r ↦ |x ((Fintype.equivFin ι).symm r)|) = fun _ ↦ c
        from funext fun r ↦ hc _]
      rw [TauCeti.decSort_eq_self_of_antitone (fun _ _ _ ↦ le_rfl)]
    have hzero : ∑ j ∈ A, ∑ m ∈ Aᶜ, ((a j) ^ 2 - (a m) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun m _ ↦ by rw [hconst j, hconst m, sub_self]
    rw [← hdiff] at hzero; rcases mul_eq_zero.mp hzero with hN0 | hsub0 <;> linarith
end TopKNorm

/-! ### 2. Ordered Weighted $L^2$ Norms, Abel Summation, and Seminorm Structure -/
section OrderedWeightedNorm
variable {ι : Type*} [Fintype ι]
/-- Forward difference of `w : ℕ → ℝ` anchored at zero beyond `N - 1`. -/
def abelDiff (N : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j + 1 < N then w j - w (j + 1) else w j

theorem abelDiff_def (N : ℕ) (w : ℕ → ℝ) (j : ℕ) :
    abelDiff N w j = if j + 1 < N then w j - w (j + 1) else w j := rfl

theorem abelDiff_nonneg {N : ℕ} {w : ℕ → ℝ} (hw_anti : AntitoneOn w (Set.Iio N))
    (hw_nonneg : ∀ j < N, 0 ≤ w j) {j : ℕ} (hj : j < N) : 0 ≤ abelDiff N w j := by
  rw [abelDiff_def]; split_ifs with h
  · exact sub_nonneg.mpr (hw_anti hj h (Nat.le_succ j))
  · exact hw_nonneg j hj

private lemma abel_sum_fin {N : ℕ} (w : ℕ → ℝ) (g : Fin N → ℝ) :
    ∑ j : Fin N, w j.val * g j =
      ∑ j : Fin N, abelDiff N w j.val * TauCeti.prefixSum (j.val + 1) g := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hbp := TauCeti.sum_univ_by_parts (fun i : Fin (n + 1) ↦ w i.val) g
    simp only [smul_eq_mul] at hbp; rw [hbp]; conv_rhs => rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin n, abelDiff (n + 1) w i.castSucc.val *
          TauCeti.prefixSum (i.castSucc.val + 1) g =
        -(∑ i : Fin n, (w i.succ.val - w i.castSucc.val) * TauCeti.prefixSum (i.val + 1) g) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abelDiff_def]; split_ifs with h
      · simp only [Fin.val_castSucc, Fin.val_succ]; ring
      · exfalso; simp only [Fin.val_castSucc] at h; omega
    have hlast_d : abelDiff (n + 1) w (Fin.last n).val = w (Fin.last n).val := by
      simp [abelDiff_def]
    have hlast_p : ∑ i : Fin (n + 1), g i = TauCeti.prefixSum ((Fin.last n).val + 1) g := by
      rw [TauCeti.prefixSum_of_le (by simp)]
    rw [hcongr, hlast_d, hlast_p]; ring

/-- Squared ordered weighted $L^2$ norm `∑ j : Fin (Fintype.card ι), w j * (sortedAbs x j) ^ 2`. -/
def orderedWeightedNormSq (w : ℕ → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j : Fin (Fintype.card ι), w j.val * (sortedAbs x j) ^ 2

/-- Ordered weighted $L^2$ norm `√(orderedWeightedNormSq w x)`. -/
def orderedWeightedNorm (w : ℕ → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (orderedWeightedNormSq w x)

theorem orderedWeightedNormSq_def (w : ℕ → ℝ) (x : EuclideanSpace ℝ ι) :
    orderedWeightedNormSq w x = ∑ j : Fin (Fintype.card ι), w j.val * (sortedAbs x j) ^ 2 := rfl

theorem orderedWeightedNorm_def (w : ℕ → ℝ) (x : EuclideanSpace ℝ ι) :
    orderedWeightedNorm w x = Real.sqrt (orderedWeightedNormSq w x) := rfl

@[simp, grind =] theorem orderedWeightedNormSq_zero (w : ℕ → ℝ) :
    orderedWeightedNormSq w (0 : EuclideanSpace ℝ ι) = 0 := by simp [orderedWeightedNormSq_def]

@[simp, grind =] theorem orderedWeightedNormSq_neg (w : ℕ → ℝ) (x : EuclideanSpace ℝ ι) :
    orderedWeightedNormSq w (-x) = orderedWeightedNormSq w x := by simp [orderedWeightedNormSq_def]

@[simp, grind =] theorem orderedWeightedNormSq_smul (w : ℕ → ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    orderedWeightedNormSq w (c • x) = c ^ 2 * orderedWeightedNormSq w x := by
  simp only [orderedWeightedNormSq_def, sortedAbs_smul, mul_pow, sq_abs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem orderedWeightedNormSq_nonneg {w : ℕ → ℝ} (hw : ∀ j < Fintype.card ι, 0 ≤ w j)
    (x : EuclideanSpace ℝ ι) : 0 ≤ orderedWeightedNormSq w x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j.val j.isLt) (sq_nonneg _)

@[simp, grind =] theorem orderedWeightedNorm_sq {w : ℕ → ℝ}
    (hw : ∀ j < Fintype.card ι, 0 ≤ w j) (x : EuclideanSpace ℝ ι) :
    (orderedWeightedNorm w x) ^ 2 = orderedWeightedNormSq w x :=
  Real.sq_sqrt (orderedWeightedNormSq_nonneg hw x)

@[simp, grind =] theorem orderedWeightedNorm_smul (w : ℕ → ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    orderedWeightedNorm w (c • x) = |c| * orderedWeightedNorm w x := by
  rw [orderedWeightedNorm_def, orderedWeightedNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, orderedWeightedNorm_def]

theorem orderedWeightedNormSq_comp_perm (w : ℕ → ℝ) (σ : Equiv.Perm ι) (x : EuclideanSpace ℝ ι) :
    orderedWeightedNormSq w (WithLp.toLp 2 (fun i ↦ x (σ i))) = orderedWeightedNormSq w x := by
  simp [orderedWeightedNormSq_def, sortedAbs_comp_perm]

theorem orderedWeightedNormSq_comp_sign (w : ℕ → ℝ) (s : ι → ℝ) (hs : ∀ i, |s i| = 1)
    (x : EuclideanSpace ℝ ι) :
    orderedWeightedNormSq w (WithLp.toLp 2 (fun i ↦ s i * x i)) = orderedWeightedNormSq w x := by
  simp [orderedWeightedNormSq_def, sortedAbs_comp_sign s hs]

theorem orderedWeightedNormSq_mono_of_abs_le {w : ℕ → ℝ} (hw : ∀ j < Fintype.card ι, 0 ≤ w j)
    {x y : EuclideanSpace ℝ ι} (h : ∀ i, |x i| ≤ |y i|) :
    orderedWeightedNormSq w x ≤ orderedWeightedNormSq w y :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (sq_le_sq' (by linarith [sortedAbs_nonneg x j, sortedAbs_nonneg y j])
      (sortedAbs_mono_of_abs_le h j)) (hw j.val j.isLt)

/-- Top-$k$ squared $L^2$ norm equals `orderedWeightedNormSq` with indicator weights `· < k`. -/
theorem topKSqNormSq_eq_orderedWeightedNormSq (k : ℕ) (x : EuclideanSpace ℝ ι) :
    topKSqNormSq k x = orderedWeightedNormSq (fun j ↦ if j < k then 1 else 0) x := by
  simp only [topKSqNormSq_def, TauCeti.prefixSum_def, orderedWeightedNormSq_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- **Abel summation decomposition** of `orderedWeightedNormSq`. -/
theorem orderedWeightedNormSq_eq_abelSum (w : ℕ → ℝ) (x : EuclideanSpace ℝ ι) :
    orderedWeightedNormSq w x = ∑ j : Fin (Fintype.card ι),
      abelDiff (Fintype.card ι) w j.val * topKSqNormSq (j.val + 1) x :=
  abel_sum_fin w (fun j ↦ (sortedAbs x j) ^ 2)

/-- **Triangle inequality for `orderedWeightedNorm w`** when `w` is antitone and nonnegative. -/
theorem orderedWeightedNorm_add_le {w : ℕ → ℝ}
    (hw_anti : AntitoneOn w (Set.Iio (Fintype.card ι)))
    (hw_nonneg : ∀ j < Fintype.card ι, 0 ≤ w j) (x y : EuclideanSpace ℝ ι) :
    orderedWeightedNorm w (x + y) ≤ orderedWeightedNorm w x + orderedWeightedNorm w y := by
  rw [orderedWeightedNorm_def, orderedWeightedNorm_def, orderedWeightedNorm_def,
    orderedWeightedNormSq_eq_abelSum, orderedWeightedNormSq_eq_abelSum,
    orderedWeightedNormSq_eq_abelSum]
  simpa only [topKNorm_sq] using sqrt_sum_mul_sq_le Finset.univ
    (fun j : Fin (Fintype.card ι) ↦ abelDiff (Fintype.card ι) w j.val)
    (fun j ↦ topKNorm (j.val + 1) (x + y)) (fun j ↦ topKNorm (j.val + 1) x)
    (fun j ↦ topKNorm (j.val + 1) y) (fun j _ ↦ abelDiff_nonneg hw_anti hw_nonneg j.isLt)
    (fun j _ ↦ topKNorm_nonneg _ _) (fun j _ ↦ topKNorm_nonneg _ _)
    (fun j _ ↦ topKNorm_nonneg _ _) (fun j _ ↦ topKNorm_add_le _ x y)

/-- Ordered weighted $L^2$ norm packaged as a `Seminorm ℝ (EuclideanSpace ℝ ι)`. -/
def orderedWeightedSeminorm (w : ℕ → ℝ) (hw_anti : AntitoneOn w (Set.Iio (Fintype.card ι)))
    (hw_nonneg : ∀ j < Fintype.card ι, 0 ≤ w j) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  Seminorm.of (orderedWeightedNorm w) (orderedWeightedNorm_add_le hw_anti hw_nonneg)
    (fun a x ↦ by simpa only [Real.norm_eq_abs] using orderedWeightedNorm_smul w a x)

@[simp, grind =] theorem orderedWeightedSeminorm_apply (w : ℕ → ℝ)
    (hw_anti : AntitoneOn w (Set.Iio (Fintype.card ι)))
    (hw_nonneg : ∀ j < Fintype.card ι, 0 ≤ w j) (x : EuclideanSpace ℝ ι) :
    orderedWeightedSeminorm w hw_anti hw_nonneg x = orderedWeightedNorm w x := rfl

/-- Definiteness of `orderedWeightedNorm` when `w 0 > 0` on nonempty `ι`. -/
theorem orderedWeightedNorm_eq_zero_iff {w : ℕ → ℝ}
    (hw_nonneg : ∀ j < Fintype.card ι, 0 ≤ w j) (hw0 : 0 < Fintype.card ι → 0 < w 0)
    (x : EuclideanSpace ℝ ι) : orderedWeightedNorm w x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [orderedWeightedNorm_def, h]⟩; ext i
  have hN : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hsq : orderedWeightedNormSq w x = 0 := by
    rw [← orderedWeightedNorm_sq hw_nonneg x, h]; ring
  have hterm : w 0 * (sortedAbs x ⟨0, hN⟩) ^ 2 ≤ orderedWeightedNormSq w x :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw_nonneg j.val j.isLt) (sq_nonneg _))
      (Finset.mem_univ (⟨0, hN⟩ : Fin (Fintype.card ι)))
  have hzero : sortedAbs x ⟨0, hN⟩ = 0 := sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right (hsq ▸ hterm) (hw0 hN)) (sq_nonneg _))
  exact abs_nonpos_iff.mp ((abs_le_sortedAbs_zero x hN i).trans_eq hzero)

/-- **Weak-submajorization monotonicity** for antitone nonnegative weights. -/
theorem orderedWeightedNormSq_le_of_prefixSum_le {w : ℕ → ℝ}
    (hw_anti : AntitoneOn w (Set.Iio (Fintype.card ι)))
    (hw_nonneg : ∀ j < Fintype.card ι, 0 ≤ w j) {x y : EuclideanSpace ℝ ι}
    (h : ∀ k : ℕ, topKSqNormSq k x ≤ topKSqNormSq k y) :
    orderedWeightedNormSq w x ≤ orderedWeightedNormSq w y := by
  rw [orderedWeightedNormSq_eq_abelSum, orderedWeightedNormSq_eq_abelSum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (h (j.val + 1)) (abelDiff_nonneg hw_anti hw_nonneg j.isLt)

/-- **Upper equivalence bound**: `orderedWeightedNormSq w x ≤ w 0 * ‖x‖ ^ 2`. -/
theorem orderedWeightedNormSq_le_top_mul_norm_sq {w : ℕ → ℝ}
    (hw_anti : AntitoneOn w (Set.Iio (Fintype.card ι))) (hN : 0 < Fintype.card ι)
    (x : EuclideanSpace ℝ ι) : orderedWeightedNormSq w x ≤ w 0 * ‖x‖ ^ 2 := by
  rw [orderedWeightedNormSq_def, ← sum_sq_sortedAbs x, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hw_anti hN j.isLt (Nat.zero_le _)) (sq_nonneg _)

/-- **Chebyshev lower equivalence bound**. -/
theorem sum_div_card_mul_norm_sq_le_orderedWeightedNormSq {w : ℕ → ℝ}
    (hw_anti : AntitoneOn w (Set.Iio (Fintype.card ι))) (x : EuclideanSpace ℝ ι) :
    ((∑ j ∈ Finset.range (Fintype.card ι), w j) / Fintype.card ι) * ‖x‖ ^ 2 ≤
      orderedWeightedNormSq w x := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hN | hN
  · have hx : x = 0 := by ext i; exact ((Fintype.card_eq_zero_iff.mp hN).false i).elim
    simp [hx]
  · have hw_anti_fin : Antitone (fun j : Fin (Fintype.card ι) ↦ w j.val) :=
      fun i j hij ↦ hw_anti i.isLt j.isLt hij
    have hsq_anti : Antitone (fun j : Fin (Fintype.card ι) ↦ (sortedAbs x j) ^ 2) := fun i j hij ↦
      sq_le_sq' (by linarith [sortedAbs_nonneg x i, sortedAbs_nonneg x j])
        (sortedAbs_antitone x hij)
    have hcheb := (hw_anti_fin.monovary hsq_anti).sum_mul_sum_le_card_mul_sum
    simp only [Fintype.card_fin] at hcheb
    rw [sum_sq_sortedAbs, Fin.sum_univ_eq_sum_range, mul_comm (Fintype.card ι : ℝ)] at hcheb
    rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hN)]; exact hcheb

/-- **Hardy–Littlewood–Pólya rearrangement optimality**. -/
theorem orderedWeightedNormSq_rearrangement_le {w : ℕ → ℝ}
    (hw_anti : AntitoneOn w (Set.Iio (Fintype.card ι)))
    (hw_nonneg : ∀ j < Fintype.card ι, 0 ≤ w j) (σ : Equiv.Perm (Fin (Fintype.card ι)))
    (x : EuclideanSpace ℝ ι) :
    ∑ j : Fin (Fintype.card ι), w j.val * (x ((Fintype.equivFin ι).symm (σ j))) ^ 2 ≤
      orderedWeightedNormSq w x := by
  let g : Fin (Fintype.card ι) → ℝ := fun j ↦ (x ((Fintype.equivFin ι).symm (σ j))) ^ 2
  rw [abel_sum_fin w g, orderedWeightedNormSq_eq_abelSum]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
    (abelDiff_nonneg hw_anti hw_nonneg j.isLt)
  let T := (Finset.univ.filter fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < j.val + 1).map
    σ.toEmbedding
  let S := T.map (Fintype.equivFin ι).symm.toEmbedding
  have hScard : S.card ≤ j.val + 1 := by
    dsimp [S, T]; rw [Finset.card_map, Finset.card_map, filter_lt_card_eq_nat j.isLt]
  have hsum : TauCeti.prefixSum (j.val + 1) g = ∑ r ∈ S, (x r) ^ 2 := by
    rw [TauCeti.prefixSum_def, Finset.sum_map, Finset.sum_map]; rfl
  exact hsum ▸ sum_sq_le_topKSqNormSq x hScard

/-- On `Fin N → ℝ`, an antitone nonnegative ordered weighted $L^2$ seminorm is a
`Seminorm.IsSymmetricGauge`. -/
theorem isSymmetricGauge_orderedWeighted {N : ℕ} (w : ℕ → ℝ)
    (hw_anti : AntitoneOn w (Set.Iio (Fintype.card (Fin N))))
    (hw_nonneg : ∀ j < Fintype.card (Fin N), 0 ≤ w j) :
    ((orderedWeightedSeminorm (ι := Fin N) w hw_anti hw_nonneg).comp
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap).IsSymmetricGauge where
  map_comp_perm σ x := by
    simp only [Seminorm.comp_apply, LinearEquiv.coe_toLinearMap, WithLp.coe_symm_linearEquiv,
      orderedWeightedSeminorm_apply, orderedWeightedNorm_def]
    rw [show WithLp.toLp 2 (x ∘ ⇑σ) = WithLp.toLp 2 (fun i ↦ (WithLp.toLp 2 x) (σ i)) from rfl,
      orderedWeightedNormSq_comp_perm]
  map_update_neg x i := by
    classical
    simp only [Seminorm.comp_apply, LinearEquiv.coe_toLinearMap, WithLp.coe_symm_linearEquiv,
      orderedWeightedSeminorm_apply, orderedWeightedNorm_def]
    let s : Fin N → ℝ := Function.update (fun _ ↦ 1) i (-1)
    have hs : ∀ j, |s j| = 1 := fun j ↦ by by_cases hj : j = i <;> simp [s, hj]
    rw [show WithLp.toLp 2 (Function.update x i (-x i)) =
        WithLp.toLp 2 (fun j ↦ s j * (WithLp.toLp 2 x) j) from by
      ext j; by_cases hj : j = i <;> simp [s, hj], orderedWeightedNormSq_comp_sign w s hs]
end OrderedWeightedNorm

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/
section Witnesses
private lemma orderedWeightedNormSq_fin_of_antitone {N : ℕ} (w : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (hanti : Antitone (fun j : Fin N ↦ |x j|)) :
    orderedWeightedNormSq w x = ∑ j : Fin N, w j.val * (x j) ^ 2 := by
  rw [orderedWeightedNormSq_def]
  refine Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin N)).toEquiv _ _ fun j ↦ ?_
  rw [sortedAbs_fin_apply, TauCeti.decSort_eq_self_of_antitone hanti]; simp

/-- **Necessity of weight antitonicity for subadditivity**. -/
theorem exists_orderedWeightedNorm_not_subadditive_without_antitone :
    ∃ (w : ℕ → ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      (∀ j, 0 ≤ w j) ∧ ¬ AntitoneOn w (Set.Iio 2) ∧
        orderedWeightedNorm w x + orderedWeightedNorm w y < orderedWeightedNorm w (x + y) := by
  let w : ℕ → ℝ := fun j ↦ if j = 0 then 0 else 1
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hnot_anti : ¬ AntitoneOn w (Set.Iio 2) := fun h ↦ by
    have h01 := h (show (0 : ℕ) ∈ Set.Iio 2 by simp) (show (1 : ℕ) ∈ Set.Iio 2 by simp)
      (by norm_num)
    norm_num [w] at h01
  have hsy_perm : sortedAbs y = sortedAbs x := by
    have h := sortedAbs_comp_perm (Equiv.swap (0 : Fin 2) 1) x
    rwa [← show y = WithLp.toLp 2 (fun i ↦ x (Equiv.swap (0 : Fin 2) 1 i)) from by
      ext i; fin_cases i <;> simp [x, y]] at h
  have hnx : orderedWeightedNorm w x = 0 := by
    rw [orderedWeightedNorm_def, orderedWeightedNormSq_fin_of_antitone w x
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]), Fin.sum_univ_two]
    simp [w, x]
  have hny : orderedWeightedNorm w y = 0 := by
    rw [orderedWeightedNorm_def, orderedWeightedNormSq_def]; simp_rw [hsy_perm]
    rw [← orderedWeightedNormSq_def, orderedWeightedNormSq_fin_of_antitone w x
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]), Fin.sum_univ_two]
    simp [w, x]
  have hnxy : orderedWeightedNorm w (x + y) = 1 := by
    rw [orderedWeightedNorm_def, orderedWeightedNormSq_fin_of_antitone w (x + y)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x, y]), Fin.sum_univ_two]
    simp [w, x, y]
  exact ⟨w, x, y, fun j ↦ by simp only [w]; split_ifs <;> norm_num, hnot_anti, by linarith⟩

/-- **Necessity of weight antitonicity for the Chebyshev lower bound**. -/
theorem exists_not_chebyshev_lower_without_antitone :
    ∃ (w : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 2)), (∀ j, 0 ≤ w j) ∧
      orderedWeightedNormSq w x < ((∑ j ∈ Finset.range 2, w j) / 2) * ‖x‖ ^ 2 := by
  let w : ℕ → ℝ := fun j ↦ if j = 0 then 0 else 1; let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  refine ⟨w, x, fun j ↦ by simp only [w]; split_ifs <;> norm_num, ?_⟩
  rw [orderedWeightedNormSq_fin_of_antitone w x (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [x]),
    euclideanSpace_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Finset.sum_range_succ]
  norm_num [w, x]

/-- **Sharpness witnesses for `topKSqNormSq` equivalence**. -/
theorem exists_topKSqNormSq_equality_witnesses :
    (let x : EuclideanSpace ℝ (Fin 3) := !₂[1, -1, 1];
      topKSqNormSq 1 x = (1 : ℝ) / 3 * ‖x‖ ^ 2 ∧ x 0 ≠ x 1) ∧
      (let y : EuclideanSpace ℝ (Fin 3) := !₂[2, 0, 0]; topKSqNormSq 1 y = ‖y‖ ^ 2) ∧
      (let z : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; topKSqNormSq 3 z < (3 : ℝ) / 2 * ‖z‖ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp; let x : EuclideanSpace ℝ (Fin 3) := !₂[1, -1, 1]
    have heq := (div_card_mul_norm_sq_eq_topKSqNormSq_iff (k := 1) (by decide) (by decide) x).mpr
      ⟨1, fun i ↦ by fin_cases i <;> norm_num [x]⟩
    exact ⟨by simpa using heq.symm, by norm_num [x]⟩
  · dsimp; let y : EuclideanSpace ℝ (Fin 3) := !₂[2, 0, 0]
    rw [topKSqNormSq_eq_orderedWeightedNormSq, orderedWeightedNormSq_fin_of_antitone _ y
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [y]),
      euclideanSpace_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [y]
  · dsimp; let z : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    rw [topKSqNormSq_of_card_le (by decide), euclideanSpace_norm_sq_eq, Fin.sum_univ_two]
    norm_num [z]

/-- **Necessity of `0 < w 0` for definiteness**: `orderedWeightedNorm 0 !₂[1, 0] = 0`. -/
theorem exists_orderedWeightedNorm_zero_weight_witness :
    ∃ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 ∧ orderedWeightedNorm (0 : ℕ → ℝ) x = 0 := by
  refine ⟨!₂[1, 0], ?_, by simp [orderedWeightedNorm_def, orderedWeightedNormSq_def]⟩
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
end Witnesses
end Optimization

end
