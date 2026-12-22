/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedTruncation
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedWalkCount
public import TauCeti.LinearAlgebra.Matrix.Trace.Pow

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Operator-norm moment bound for truncated standardized arrays

This file proves the Füredi–Komlós trace-moment operator-norm bound for `K`-bounded standardized
arrays `W` (`|W_{ij}| ≤ K`, mean `0`, variance `1`, independent entries) along a Marchenko–Pastur
schedule `(p, n, c)`.

For `K = 4 n^{1/3}`, expanding `𝔼[tr((n⁻¹ W Wᵀ)^k)]` with `k = 2 ⌊log₂(n + 2)⌋ + 2` via
canonical bipartite closed walks yields `ℙ(‖n⁻¹ W Wᵀ‖ > 32 (2 + c)) → 0`.

## Main results

* `Matrix.l2_opNorm_anisotropicSampleCovariance_le`:
  `‖anisotropicSampleCovariance A Z‖ ≤ ‖A‖ * ‖sampleCovariance Z‖`.
* `Matrix.l2_opNorm_anisoSampleCov_sub_le`: stability of
  `anisotropicSampleCovariance A Z` under perturbations of `Z`.
* `ProbabilityTheory.integral_trace_pow_sampleCovariance_le`: exact Füredi–Komlós moment bound
  for `K`-bounded standardized arrays.
* `ProbabilityTheory.tendsto_measure_l2_opNorm_sampleCovariance_gt`: `O_P(1)` operator-norm bound
  for `4 n^{1/3}`-bounded standardized arrays along a Marchenko–Pastur schedule.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder Sym2

namespace Matrix

section SpectralNormHelpers

/-- For positive-semidefinite `A`, `‖CFC.sqrt A‖ ^ 2 = ‖A‖`. -/
theorem PosSemidef.l2_opNorm_sqrt_sq {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) :
    ‖CFC.sqrt A‖ ^ 2 = ‖A‖ := by
  have hsqrt_herm : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have h1 : ‖(CFC.sqrt A)ᴴ * CFC.sqrt A‖ = ‖CFC.sqrt A‖ ^ 2 := by
    simpa only [sq] using l2_opNorm_conjTranspose_mul_self (CFC.sqrt A)
  rw [← h1, hsqrt_herm, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- Operator-norm bound `‖anisotropicSampleCovariance A Z‖ ≤ ‖A‖ * ‖sampleCovariance Z‖` for
positive-semidefinite `A`. -/
theorem l2_opNorm_anisotropicSampleCovariance_le {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    ‖anisotropicSampleCovariance A Z‖ ≤ ‖A‖ * ‖sampleCovariance Z‖ := by
  rw [anisotropicSampleCovariance_def]
  calc
    ‖CFC.sqrt A * sampleCovariance Z * CFC.sqrt A‖
        ≤ ‖CFC.sqrt A * sampleCovariance Z‖ * ‖CFC.sqrt A‖ := norm_mul_le _ _
    _ ≤ (‖CFC.sqrt A‖ * ‖sampleCovariance Z‖) * ‖CFC.sqrt A‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖CFC.sqrt A‖ ^ 2 * ‖sampleCovariance Z‖ := by ring
    _ = ‖A‖ * ‖sampleCovariance Z‖ := by rw [hA.l2_opNorm_sqrt_sq]

/-- For a real `p × n` matrix `W` with `0 < n`, `‖(√n)⁻¹ • W‖ ^ 2 = ‖sampleCovariance W‖`. -/
theorem l2_opNorm_inv_sqrt_smul_sq {p n : ℕ} (hn : 0 < n) (W : Matrix (Fin p) (Fin n) ℝ) :
    ‖(Real.sqrt n : ℝ)⁻¹ • W‖ ^ 2 = ‖sampleCovariance W‖ := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hWW : ‖W * Wᴴ‖ = ‖W‖ ^ 2 := by
    simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, sq] using
      l2_opNorm_conjTranspose_mul_self Wᴴ
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hnpos), mul_pow,
    inv_pow, Real.sq_sqrt hnpos.le, sampleCovariance_def, norm_smul, Real.norm_eq_abs,
    Fintype.card_fin, abs_of_nonneg (by positivity), one_div, hWW]

/-- Perturbation bound for `anisotropicSampleCovariance A Z` when replacing `Z` by `W`. -/
theorem l2_opNorm_anisoSampleCov_sub_le {p n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z W : Matrix (Fin p) (Fin n) ℝ) :
    ‖anisotropicSampleCovariance A Z - anisotropicSampleCovariance A W‖ ≤
      ‖A‖ * ‖(Real.sqrt n : ℝ)⁻¹ • (Z - W)‖ *
        (2 * ‖(Real.sqrt n : ℝ)⁻¹ • W‖ + ‖(Real.sqrt n : ℝ)⁻¹ • (Z - W)‖) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set X : Matrix (Fin p) (Fin n) ℝ := (Real.sqrt n : ℝ)⁻¹ • Z
  set Y : Matrix (Fin p) (Fin n) ℝ := (Real.sqrt n : ℝ)⁻¹ • W
  set D : Matrix (Fin p) (Fin n) ℝ := (Real.sqrt n : ℝ)⁻¹ • (Z - W)
  have hD : D = X - Y := by simp [D, X, Y, smul_sub]
  have hSC_eq : ∀ M : Matrix (Fin p) (Fin n) ℝ,
      sampleCovariance M = ((Real.sqrt n : ℝ)⁻¹ • M) * ((Real.sqrt n : ℝ)⁻¹ • M)ᴴ := by
    intro M
    rw [sampleCovariance_def, Fintype.card_fin, conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hnpos.le,
      one_div]
  have hdiff_SC : sampleCovariance Z - sampleCovariance W = D * Xᴴ + Y * Dᴴ := by
    rw [hSC_eq Z, hSC_eq W, hD]
    change X * Xᴴ - Y * Yᴴ = (X - Y) * Xᴴ + Y * (X - Y)ᴴ
    rw [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]
    abel
  have hX_norm : ‖X‖ ≤ ‖Y‖ + ‖D‖ := by
    have : X = Y + D := by rw [hD]; abel
    rw [this]; exact norm_add_le _ _
  have hSC_norm :
      ‖sampleCovariance Z - sampleCovariance W‖ ≤ ‖D‖ * (2 * ‖Y‖ + ‖D‖) := by
    rw [hdiff_SC]
    calc
      ‖D * Xᴴ + Y * Dᴴ‖ ≤ ‖D * Xᴴ‖ + ‖Y * Dᴴ‖ := norm_add_le _ _
      _ ≤ ‖D‖ * ‖Xᴴ‖ + ‖Y‖ * ‖Dᴴ‖ :=
          add_le_add (l2_opNorm_mul D Xᴴ) (l2_opNorm_mul Y Dᴴ)
      _ = ‖D‖ * ‖X‖ + ‖Y‖ * ‖D‖ := by
          rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose]
      _ ≤ ‖D‖ * (‖Y‖ + ‖D‖) + ‖Y‖ * ‖D‖ := by gcongr
      _ = ‖D‖ * (2 * ‖Y‖ + ‖D‖) := by ring
  have hfac : anisotropicSampleCovariance A Z - anisotropicSampleCovariance A W =
      CFC.sqrt A * (sampleCovariance Z - sampleCovariance W) * CFC.sqrt A := by
    rw [anisotropicSampleCovariance_def, anisotropicSampleCovariance_def,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [hfac]
  calc
    ‖CFC.sqrt A * (sampleCovariance Z - sampleCovariance W) * CFC.sqrt A‖
        ≤ ‖CFC.sqrt A * (sampleCovariance Z - sampleCovariance W)‖ * ‖CFC.sqrt A‖ :=
          norm_mul_le _ _
    _ ≤ (‖CFC.sqrt A‖ * ‖sampleCovariance Z - sampleCovariance W‖) * ‖CFC.sqrt A‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖CFC.sqrt A‖ ^ 2 * ‖sampleCovariance Z - sampleCovariance W‖ := by ring
    _ = ‖A‖ * ‖sampleCovariance Z - sampleCovariance W‖ := by rw [hA.l2_opNorm_sqrt_sq]
    _ ≤ ‖A‖ * (‖D‖ * (2 * ‖Y‖ + ‖D‖)) :=
          mul_le_mul_of_nonneg_left hSC_norm (norm_nonneg A)
    _ = ‖A‖ * ‖D‖ * (2 * ‖Y‖ + ‖D‖) := by ring

end SpectralNormHelpers

end Matrix

namespace ProbabilityTheory

section BipartiteTraceExpansion

/-! ### Bipartite closed-walk expansion and Füredi–Komlós trace-moment bound -/

private def bipartiteWalk {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n)
    (s : Fin (2 * k)) : Fin p ⊕ Fin n :=
  if s.val % 2 = 0 then Sum.inl (r ⟨s.val / 2, by omega⟩)
  else Sum.inr (c ⟨s.val / 2, by omega⟩)

private def bipartiteEdge {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n)
    (s : Fin (2 * k)) : Fin p × Fin n :=
  if s.val % 2 = 0 then (r ⟨s.val / 2, by omega⟩, c ⟨s.val / 2, by omega⟩)
  else (r (finRotate k ⟨s.val / 2, by omega⟩), c ⟨s.val / 2, by omega⟩)

private lemma bipartiteEdge_eq_iff_sym2 {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n)
    (s t : Fin (2 * k)) :
    bipartiteEdge r c s = bipartiteEdge r c t ↔
      s(bipartiteWalk r c s, bipartiteWalk r c (finRotate (2 * k) s)) =
        s(bipartiteWalk r c t, bipartiteWalk r c (finRotate (2 * k) t)) := by
  have hstep : ∀ q : Fin (2 * k),
      s(bipartiteWalk r c q, bipartiteWalk r c (finRotate (2 * k) q)) =
        s(Sum.inl (bipartiteEdge r c q).1, Sum.inr (bipartiteEdge r c q).2) := fun q ↦ by
    by_cases hev : q.val % 2 = 0
    · have hlt : q.val + 1 < 2 * k := by omega
      have hrot := finRotate_of_val_add_one_lt q hlt
      simp only [bipartiteWalk, bipartiteEdge, hrot, hev, ↓reduceIte,
        show (q.val + 1) % 2 ≠ 0 by omega, show (q.val + 1) / 2 = q.val / 2 by omega]
    · have hrot_val :
          bipartiteWalk r c (finRotate (2 * k) q) =
            Sum.inl (r (finRotate k ⟨q.val / 2, by omega⟩)) := by
        by_cases hlast : q.val + 1 = 2 * k
        · have hrot := finRotate_of_val_add_one_eq q hlast
          have hrotk :=
            finRotate_of_val_add_one_eq (⟨q.val / 2, by omega⟩ : Fin k) (by simp; omega)
          simp [bipartiteWalk, hrot, hrotk]
        · have hlt : q.val + 1 < 2 * k := by omega
          have hrot := finRotate_of_val_add_one_lt q hlt
          have hrotk :=
            finRotate_of_val_add_one_lt (⟨q.val / 2, by omega⟩ : Fin k) (by simp; omega)
          simp only [bipartiteWalk, hrot, hrotk, show (q.val + 1) % 2 = 0 by omega, ↓reduceIte]
          congr 2; ext; simp; omega
      rw [hrot_val]
      simp only [bipartiteWalk, bipartiteEdge, hev, ↓reduceIte]
      exact Sym2.eq_swap
  rw [hstep s, hstep t, Sym2.eq_iff]
  simp [Prod.ext_iff]

private lemma bipartiteWalk_no_loop {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n)
    (s : Fin (2 * k)) :
    bipartiteWalk r c s ≠ bipartiteWalk r c (finRotate (2 * k) s) := by
  by_cases hev : s.val % 2 = 0
  · have hrot := finRotate_of_val_add_one_lt s (by omega)
    simp [bipartiteWalk, hrot, hev, show (s.val + 1) % 2 ≠ 0 by omega]
  · by_cases hlast : s.val + 1 = 2 * k
    · have hrot := finRotate_of_val_add_one_eq s hlast
      simp [bipartiteWalk, hrot, hev]
    · have hrot := finRotate_of_val_add_one_lt s (by omega)
      simp [bipartiteWalk, hrot, hev, show (s.val + 1) % 2 = 0 by omega]

private lemma trace_pow_mul_transpose_eq_sum {p n k : ℕ} (hk : 1 ≤ k)
    (W : Matrix (Fin p) (Fin n) ℝ) :
    ((W * Wᵀ) ^ k).trace =
      ∑ rc : (Fin k → Fin p) × (Fin k → Fin n),
        ∏ s : Fin (2 * k), W (bipartiteEdge rc.1 rc.2 s).1 (bipartiteEdge rc.1 rc.2 s).2 := by
  rw [Matrix.trace_pow_eq_sum_prod _ (by omega : k ≠ 0), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrow : ∀ t : Fin k, (W * Wᵀ) (r t) (r (finRotate k t)) =
      ∑ j : Fin n, W (r t) j * W (r (finRotate k t)) j := fun t ↦ by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [hrow]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun ⟨t, b⟩ ↦ ⟨2 * t.val + b.val, by omega⟩
      invFun := fun s ↦ (⟨s.val / 2, by omega⟩, ⟨s.val % 2, by omega⟩)
      left_inv := fun ⟨t, b⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun s ↦ by ext; simp; omega }
  rw [← Fintype.prod_equiv e
      (fun tb ↦ W (bipartiteEdge r c (e tb)).1 (bipartiteEdge r c (e tb)).2)
      (fun s ↦ W (bipartiteEdge r c s).1 (bipartiteEdge r c s).2) (fun _ ↦ rfl),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Fin.prod_univ_two]
  have h0 : bipartiteEdge r c (e (t, 0)) = (r t, c t) := by
    simp [e, bipartiteEdge]
  have h1 : bipartiteEdge r c (e (t, 1)) = (r (finRotate k t), c t) := by
    have hmod : (2 * t.val + 1) % 2 = 1 := by omega
    have hdiv : (2 * t.val + 1) / 2 = t.val := by omega
    simp [e, bipartiteEdge, hmod, hdiv]
  rw [h0, h1]

private lemma integrable_prod_bipartiteEdge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n k : ℕ} {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (r : Fin k → Fin p) (c : Fin k → Fin n) :
    Integrable
      (fun ω ↦ ∏ s : Fin (2 * k),
        W ω (bipartiteEdge r c s).1 (bipartiteEdge r c s).2) P := by
  have haesm : AEStronglyMeasurable
      (fun ω ↦ ∏ s : Fin (2 * k),
        W ω (bipartiteEdge r c s).1 (bipartiteEdge r c s).2) P :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ ↦
      (hW.1.aemeasurable_entry (bipartiteEdge r c s).1
        (bipartiteEdge r c s).2).aestronglyMeasurable
  refine (integrable_const (K ^ (2 * k))).mono' haesm (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc
    ∏ s : Fin (2 * k), |W ω (bipartiteEdge r c s).1 (bipartiteEdge r c s).2|
        ≤ ∏ _s : Fin (2 * k), K :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            fun s _ ↦ hW.2 ω (bipartiteEdge r c s).1 (bipartiteEdge r c s).2
    _ = K ^ (2 * k) := by simp [Finset.prod_const, Fintype.card_fin]

private lemma integral_prod_bipartiteEdge_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n k : ℕ} {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (r : Fin k → Fin p) (c : Fin k → Fin n) :
    ∫ ω, ∏ s : Fin (2 * k), W ω (bipartiteEdge r c s).1 (bipartiteEdge r c s).2 ∂P =
      ∏ ij : Fin p × Fin n,
        ∫ ω, (W ω ij.1 ij.2) ^
          (Finset.univ.filter fun s : Fin (2 * k) ↦ bipartiteEdge r c s = ij).card ∂P := by
  let mult (ij : Fin p × Fin n) : ℕ :=
    (Finset.univ.filter fun s : Fin (2 * k) ↦ bipartiteEdge r c s = ij).card
  have hprod : ∀ ω, ∏ s : Fin (2 * k), W ω (bipartiteEdge r c s).1 (bipartiteEdge r c s).2 =
      ∏ ij : Fin p × Fin n, (W ω ij.1 ij.2) ^ mult ij := fun ω ↦ by
    rw [← Finset.prod_fiberwise_of_maps_to (g := bipartiteEdge r c)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun ij _ ↦ ?_
    have hcongr : ∏ s ∈ Finset.univ.filter (fun s ↦ bipartiteEdge r c s = ij),
        W ω (bipartiteEdge r c s).1 (bipartiteEdge r c s).2 =
        ∏ _s ∈ Finset.univ.filter (fun s ↦ bipartiteEdge r c s = ij), W ω ij.1 ij.2 :=
      Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    rw [hcongr, Finset.prod_const]
  simp_rw [hprod]
  exact hW.1.iIndepFun.integral_fun_prod_comp
    (fun ij ↦ hW.1.aemeasurable_entry ij.1 ij.2)
    (fun ij ↦ (continuous_pow (mult ij)).measurable.aestronglyMeasurable)

private lemma integral_prod_bipartiteEdge_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n k : ℕ} {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (r : Fin k → Fin p) (c : Fin k → Fin n)
    (h1 : ∃ s : Fin (2 * k),
      (Finset.univ.filter fun t : Fin (2 * k) ↦
        bipartiteEdge r c t = bipartiteEdge r c s).card = 1) :
    ∫ ω, ∏ s : Fin (2 * k), W ω (bipartiteEdge r c s).1 (bipartiteEdge r c s).2 ∂P = 0 := by
  rcases h1 with ⟨s, hs1⟩
  rw [integral_prod_bipartiteEdge_eq_prod hW r c]
  refine Finset.prod_eq_zero (Finset.mem_univ (bipartiteEdge r c s)) ?_
  rw [hs1]
  simpa using hW.1.integral_entry (bipartiteEdge r c s).1 (bipartiteEdge r c s).2

private lemma abs_integral_prod_bipartiteEdge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n k : ℕ} {K M₄ : ℝ} (hK : 0 ≤ K)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (r : Fin k → Fin p) (c : Fin k → Fin n)
    (h2 : ∀ s : Fin (2 * k),
      2 ≤ (Finset.univ.filter fun t : Fin (2 * k) ↦
        bipartiteEdge r c t = bipartiteEdge r c s).card) :
    |∫ ω, ∏ s : Fin (2 * k), W ω (bipartiteEdge r c s).1 (bipartiteEdge r c s).2 ∂P| ≤
      K ^ (2 * k - 2 * (Finset.univ.image (bipartiteEdge r c)).card) := by
  set E := Finset.univ.image (bipartiteEdge r c)
  let mult (ij : Fin p × Fin n) : ℕ :=
    (Finset.univ.filter fun s : Fin (2 * k) ↦ bipartiteEdge r c s = ij).card
  rw [integral_prod_bipartiteEdge_eq_prod hW r c, Finset.abs_prod]
  have hsub : ∏ ij : Fin p × Fin n, |∫ ω, (W ω ij.1 ij.2) ^ mult ij ∂P| =
      ∏ ij ∈ E, |∫ ω, (W ω ij.1 ij.2) ^ mult ij ∂P| := by
    refine (Finset.prod_subset (Finset.subset_univ E) fun ij _ hij ↦ ?_).symm
    have hm0 : mult ij = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ hs
      exact hij (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩)
    simp [hm0]
  rw [hsub]
  have hge2 : ∀ ij ∈ E, 2 ≤ mult ij := fun ij hij ↦ by
    rcases Finset.mem_image.mp hij with ⟨s, _, rfl⟩
    exact h2 s
  have hfac : ∀ ij ∈ E, |∫ ω, (W ω ij.1 ij.2) ^ mult ij ∂P| ≤ K ^ (mult ij - 2) := by
    intro ij hij
    have hm := hge2 ij hij
    have hsplit : 2 + (mult ij - 2) = mult ij := by omega
    have hint_abs : Integrable (fun ω ↦ |(W ω ij.1 ij.2) ^ mult ij|) P := by
      have haesm : AEStronglyMeasurable (fun ω ↦ |(W ω ij.1 ij.2) ^ mult ij|) P :=
        (continuous_abs.measurable.comp ((continuous_pow (mult ij)).measurable)).comp_aemeasurable
          (hW.1.aemeasurable_entry ij.1 ij.2) |>.aestronglyMeasurable
      refine (integrable_const (K ^ mult ij)).mono' haesm (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hW.2 ω ij.1 ij.2) _
    have hint_sq : Integrable (fun ω ↦ (W ω ij.1 ij.2) ^ 2 * K ^ (mult ij - 2)) P := by
      have haesm : AEStronglyMeasurable (fun ω ↦ (W ω ij.1 ij.2) ^ 2 * K ^ (mult ij - 2)) P :=
        (((continuous_pow 2).measurable.comp_aemeasurable
          (hW.1.aemeasurable_entry ij.1 ij.2)).aestronglyMeasurable).mul_const _
      refine (integrable_const (K ^ 2 * K ^ (mult ij - 2))).mono' haesm (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hW.2 ω ij.1 ij.2) 2) (by positivity)
    calc
      |∫ ω, (W ω ij.1 ij.2) ^ mult ij ∂P|
          ≤ ∫ ω, |(W ω ij.1 ij.2) ^ mult ij| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (W ω ij.1 ij.2) ^ 2 * K ^ (mult ij - 2) ∂P := by
            refine integral_mono hint_abs hint_sq fun ω ↦ ?_
            conv_lhs => rw [abs_pow, ← hsplit, pow_add, sq_abs]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hW.2 ω ij.1 ij.2) _) (sq_nonneg _)
      _ = (∫ ω, (W ω ij.1 ij.2) ^ 2 ∂P) * K ^ (mult ij - 2) := integral_mul_const _ _
      _ = K ^ (mult ij - 2) := by rw [hW.1.integral_sq_entry ij.1 ij.2, one_mul]
  have hexp : ∑ ij ∈ E, (mult ij - 2) = 2 * k - 2 * E.card := by
    have hsum_m : ∑ ij ∈ E, mult ij = 2 * k := by
      have h1 := Finset.sum_card_fiberwise_eq_card_filter Finset.univ E (bipartiteEdge r c)
      have h2 : Finset.univ.filter (fun i : Fin (2 * k) ↦ bipartiteEdge r c i ∈ E) = Finset.univ :=
        Finset.filter_true_of_mem fun s _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ s)
      simpa [mult, h2, Fintype.card_fin] using h1
    have hadd : (∑ ij ∈ E, (mult ij - 2)) + ∑ _ij ∈ E, 2 = ∑ ij ∈ E, mult ij := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have := hge2 ij hij; omega
    have h2E : ∑ _ij ∈ E, 2 = 2 * E.card := by simp [Finset.sum_const, mul_comm]
    omega
  calc
    ∏ ij ∈ E, |∫ ω, (W ω ij.1 ij.2) ^ mult ij ∂P|
        ≤ ∏ ij ∈ E, K ^ (mult ij - 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hfac
    _ = K ^ (∑ ij ∈ E, (mult ij - 2)) := Finset.prod_pow_eq_pow_sum E _ K
    _ = K ^ (2 * k - 2 * E.card) := by rw [hexp]

private lemma card_image_eq_of_eq_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) :
    (s.image f).card = (s.image g).card := by
  classical
  refine Finset.card_bij'
    (fun b hb ↦ g (Finset.mem_image.mp hb).choose)
    (fun c hc ↦ f (Finset.mem_image.mp hc).choose)
    (fun b hb ↦ Finset.mem_image_of_mem g (Finset.mem_image.mp hb).choose_spec.1)
    (fun c hc ↦ Finset.mem_image_of_mem f (Finset.mem_image.mp hc).choose_spec.1)
    (fun b hb ↦ ?_) (fun c hc ↦ ?_)
  · have h1 := (Finset.mem_image.mp hb).choose_spec
    have h2 := (Finset.mem_image.mp (Finset.mem_image_of_mem g h1.1)).choose_spec
    exact ((h _ h2.1 _ h1.1).mpr h2.2).trans h1.2
  · have h1 := (Finset.mem_image.mp hc).choose_spec
    have h2 := (Finset.mem_image.mp (Finset.mem_image_of_mem f h1.1)).choose_spec
    exact ((h _ h2.1 _ h1.1).mp h2.2).trans h1.2

private def walkVerts {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n) :
    Finset (Fin p ⊕ Fin n) :=
  Finset.univ.image (bipartiteWalk r c)

private def walkFV {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n)
    (u : Fin p ⊕ Fin n) : ℕ :=
  if h : (Finset.univ.filter fun s : Fin (2 * k) ↦ bipartiteWalk r c s = u).Nonempty then
    ((Finset.univ.filter fun s : Fin (2 * k) ↦ bipartiteWalk r c s = u).min' h).val
  else 2 * k

private def walkRank {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n)
    (u : Fin p ⊕ Fin n) : ℕ :=
  ((walkVerts r c).filter fun y ↦ walkFV r c y < walkFV r c u).card

private def canonWalkAt {p n k : ℕ} (v : ℕ) (hv : 0 < v)
    (r : Fin k → Fin p) (c : Fin k → Fin n) (s : Fin (2 * k)) : Fin v :=
  if h : walkRank r c (bipartiteWalk r c s) < v then
    ⟨walkRank r c (bipartiteWalk r c s), h⟩
  else ⟨0, hv⟩

private lemma walkFV_lt {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n)
    {u : Fin p ⊕ Fin n} (hu : u ∈ walkVerts r c) :
    walkFV r c u < 2 * k := by
  rcases Finset.mem_image.mp hu with ⟨s, _, rfl⟩
  have hne : (Finset.univ.filter fun t : Fin (2 * k) ↦
      bipartiteWalk r c t = bipartiteWalk r c s).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩⟩
  simp only [walkFV, dite_eq_left hne]
  exact ((Finset.univ.filter fun t : Fin (2 * k) ↦
    bipartiteWalk r c t = bipartiteWalk r c s).min' hne).isLt

private lemma apply_walkFV {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n)
    {u : Fin p ⊕ Fin n} (hu : u ∈ walkVerts r c) :
    bipartiteWalk r c ⟨walkFV r c u, walkFV_lt r c hu⟩ = u := by
  rcases Finset.mem_image.mp hu with ⟨s, _, rfl⟩
  have hne : (Finset.univ.filter fun t : Fin (2 * k) ↦
      bipartiteWalk r c t = bipartiteWalk r c s).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩⟩
  have hmem := Finset.min'_mem _ hne
  have heq : (⟨walkFV r c (bipartiteWalk r c s), walkFV_lt r c hu⟩ : Fin (2 * k)) =
      (Finset.univ.filter fun t : Fin (2 * k) ↦
        bipartiteWalk r c t = bipartiteWalk r c s).min' hne := by
    ext; simp [walkFV, dite_eq_left hne]
  rw [heq]
  exact (Finset.mem_filter.mp hmem).2

private lemma walkFV_injOn {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n) :
    Set.InjOn (walkFV r c) ↑(walkVerts r c) := by
  intro u1 hu1 u2 hu2 heq
  have h1 := apply_walkFV r c hu1
  have h2 := apply_walkFV r c hu2
  have hidx : (⟨walkFV r c u1, walkFV_lt r c hu1⟩ : Fin (2 * k)) =
      ⟨walkFV r c u2, walkFV_lt r c hu2⟩ := Fin.ext heq
  rw [← h1, hidx, h2]

private lemma walkRank_lt {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n)
    {u : Fin p ⊕ Fin n} (hu : u ∈ walkVerts r c) :
    walkRank r c u < (walkVerts r c).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
  have : u ∈ (walkVerts r c).filter fun y ↦ walkFV r c y < walkFV r c u := by
    rw [heq]; exact hu
  exact lt_irrefl _ (Finset.mem_filter.mp this).2

private lemma walkRank_lt_iff {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n)
    {u1 u2 : Fin p ⊕ Fin n} (hu1 : u1 ∈ walkVerts r c) (hu2 : u2 ∈ walkVerts r c) :
    walkRank r c u1 < walkRank r c u2 ↔ walkFV r c u1 < walkFV r c u2 := by
  have hmono : ∀ a b, a ∈ walkVerts r c → b ∈ walkVerts r c →
      walkFV r c a < walkFV r c b → walkRank r c a < walkRank r c b := by
    intro a b ha _ hab
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩)
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans hab⟩
    · have ha_mem : a ∈ (walkVerts r c).filter fun y ↦ walkFV r c y < walkFV r c b :=
        Finset.mem_filter.mpr ⟨ha, hab⟩
      rw [← heq] at ha_mem
      exact lt_irrefl _ (Finset.mem_filter.mp ha_mem).2
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact hlt.not_gt (hmono u2 u1 hu2 hu1 hgt)
    · have : u1 = u2 := walkFV_injOn r c hu1 hu2 heq.symm
      subst this; exact lt_irrefl _ hlt
  · exact hmono u1 u2 hu1 hu2

private lemma walkRank_injOn {p n k : ℕ} (r : Fin k → Fin p) (c : Fin k → Fin n) :
    Set.InjOn (walkRank r c) ↑(walkVerts r c) := by
  intro u1 hu1 u2 hu2 heq
  by_contra hne
  have hfv_ne : walkFV r c u1 ≠ walkFV r c u2 :=
    fun h ↦ hne (walkFV_injOn r c hu1 hu2 h)
  rcases lt_or_gt_of_ne hfv_ne with hlt | hgt
  · exact ((walkRank_lt_iff r c hu1 hu2).mpr hlt).ne heq
  · exact ((walkRank_lt_iff r c hu2 hu1).mpr hgt).ne heq.symm

private lemma two_le_card_walkVerts {p n k : ℕ} (hk : 1 ≤ k)
    (r : Fin k → Fin p) (c : Fin k → Fin n) :
    2 ≤ (walkVerts r c).card := by
  have h0 : Sum.inl (r ⟨0, by omega⟩) ∈ walkVerts r c :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [bipartiteWalk]⟩
  have h1 : Sum.inr (c ⟨0, by omega⟩) ∈ walkVerts r c :=
    Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by simp [bipartiteWalk]⟩
  have hsub : ({Sum.inl (r ⟨0, by omega⟩), Sum.inr (c ⟨0, by omega⟩)} :
      Finset (Fin p ⊕ Fin n)) ⊆ walkVerts r c := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h2 : ({Sum.inl (r ⟨0, by omega⟩), Sum.inr (c ⟨0, by omega⟩)} :
      Finset (Fin p ⊕ Fin n)).card = 2 := by
    simp
  rw [← h2]
  exact Finset.card_le_card hsub

private lemma canonWalkAt_eq_iff {p n k v : ℕ} (hv : 0 < v)
    (r : Fin k → Fin p) (c : Fin k → Fin n) (hcard : (walkVerts r c).card = v)
    (s t : Fin (2 * k)) :
    canonWalkAt v hv r c s = canonWalkAt v hv r c t ↔
      bipartiteWalk r c s = bipartiteWalk r c t := by
  have hs : walkRank r c (bipartiteWalk r c s) < v :=
    hcard ▸ walkRank_lt r c (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have ht : walkRank r c (bipartiteWalk r c t) < v :=
    hcard ▸ walkRank_lt r c (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  simp only [canonWalkAt, dite_eq_left hs, dite_eq_left ht, Fin.mk.injEq]
  constructor
  · intro h
    exact walkRank_injOn r c
      (Finset.mem_image_of_mem _ (Finset.mem_univ s))
      (Finset.mem_image_of_mem _ (Finset.mem_univ t)) h
  · intro h; rw [h]

private lemma isCanonicalWalk_canonWalkAt {p n k v : ℕ} (hv : 0 < v)
    (r : Fin k → Fin p) (c : Fin k → Fin n) (hcard : (walkVerts r c).card = v)
    (h2 : ∀ s : Fin (2 * k),
      2 ≤ (Finset.univ.filter fun t : Fin (2 * k) ↦
        bipartiteEdge r c t = bipartiteEdge r c s).card) :
    IsCanonicalWalk (canonWalkAt v hv r c) := by
  set w := canonWalkAt v hv r c
  -- The map `u ↦ ⟨walkRank r c u, _⟩` is a bijection `walkVerts r c → Fin v`.
  let φ (u : {y : Fin p ⊕ Fin n // y ∈ walkVerts r c}) : Fin v :=
    ⟨walkRank r c u.val, hcard ▸ walkRank_lt r c u.property⟩
  have hφ_inj : Function.Injective φ := fun u1 u2 h ↦ by
    apply Subtype.ext
    exact walkRank_injOn r c u1.property u2.property (congrArg Fin.val h)
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hφ_inj, by simp [Fintype.card_coe, hcard]⟩
  have hw_eq : ∀ s : Fin (2 * k),
      w s = φ ⟨bipartiteWalk r c s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩ := fun s ↦ by
    have hs : walkRank r c (bipartiteWalk r c s) < v :=
      hcard ▸ walkRank_lt r c (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    simp [w, canonWalkAt, dite_eq_left hs, φ]
  have hsurj : Function.Surjective w := fun x ↦ by
    obtain ⟨⟨u, hu⟩, hux⟩ := hφ_bij.2 x
    rcases Finset.mem_image.mp hu with ⟨s, _, rfl⟩
    exact ⟨s, by rw [hw_eq s]; exact hux⟩
  have hfv_eq : ∀ u : {y : Fin p ⊕ Fin n // y ∈ walkVerts r c},
      firstVisit w (φ u) = walkFV r c u.val := fun u ↦ by
    have hfilt : (Finset.univ.filter fun s : Fin (2 * k) ↦ w s = φ u) =
        Finset.univ.filter fun s : Fin (2 * k) ↦ bipartiteWalk r c s = u.val := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw_eq s]
      constructor
      · intro h; exact congrArg Subtype.val (hφ_inj h)
      · intro h; congr 1; exact Subtype.ext h
    simp only [firstVisit_def, walkFV, hfilt]
  have hstrict : StrictMono (firstVisit w) := fun x1 x2 hlt ↦ by
    obtain ⟨u1, rfl⟩ := hφ_bij.2 x1
    obtain ⟨u2, rfl⟩ := hφ_bij.2 x2
    rw [hfv_eq u1, hfv_eq u2]
    exact (walkRank_lt_iff r c u1.property u2.property).mp hlt
  have hno_loop : ∀ s : Fin (2 * k), w s ≠ w (finRotate (2 * k) s) := fun s h ↦
    bipartiteWalk_no_loop r c s ((canonWalkAt_eq_iff hv r c hcard s _).mp h)
  have hedge_iff : ∀ s t : Fin (2 * k),
      wEdge w s = wEdge w t ↔ bipartiteEdge r c s = bipartiteEdge r c t := fun s t ↦ by
    rw [bipartiteEdge_eq_iff_sym2 r c s t, wEdge_def, wEdge_def, Sym2.eq_iff, Sym2.eq_iff,
      canonWalkAt_eq_iff hv r c hcard, canonWalkAt_eq_iff hv r c hcard,
      canonWalkAt_eq_iff hv r c hcard, canonWalkAt_eq_iff hv r c hcard]
  have hmult : ∀ s : Fin (2 * k), 2 ≤ edgeMult w (wEdge w s) := fun s ↦ by
    have hfilt : (Finset.univ.filter fun t : Fin (2 * k) ↦ wEdge w t = wEdge w s) =
        Finset.univ.filter fun t : Fin (2 * k) ↦ bipartiteEdge r c t = bipartiteEdge r c s := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hedge_iff]
    rw [edgeMult_def, hfilt]
    exact h2 s
  exact ⟨hsurj, hstrict, hno_loop, hmult⟩

private lemma card_walkVerts_sub_one_le_card_edges {p n k : ℕ} (hk : 1 ≤ k)
    (r : Fin k → Fin p) (c : Fin k → Fin n)
    (h2 : ∀ s : Fin (2 * k),
      2 ≤ (Finset.univ.filter fun t : Fin (2 * k) ↦
        bipartiteEdge r c t = bipartiteEdge r c s).card) :
    (walkVerts r c).card - 1 ≤ (Finset.univ.image (bipartiteEdge r c)).card := by
  set v := (walkVerts r c).card
  have hv : 0 < v := by have := two_le_card_walkVerts hk r c; omega
  have hcw := isCanonicalWalk_canonWalkAt hv r c rfl h2
  have hsub := sub_one_le_card_image_wEdge (by omega : 0 < 2 * k) hv hcw
  have hcard_eq : (Finset.univ.image (wEdge (canonWalkAt v hv r c))).card =
      (Finset.univ.image (bipartiteEdge r c)).card := by
    refine card_image_eq_of_eq_iff Finset.univ _ _ fun s _ t _ ↦ ?_
    rw [bipartiteEdge_eq_iff_sym2 r c s t, wEdge_def, wEdge_def, Sym2.eq_iff, Sym2.eq_iff,
      canonWalkAt_eq_iff hv r c rfl, canonWalkAt_eq_iff hv r c rfl,
      canonWalkAt_eq_iff hv r c rfl, canonWalkAt_eq_iff hv r c rfl]
  omega

private lemma card_bipartite_fiber_le {p n k v : ℕ} (hk : 1 ≤ k) (hv : 0 < v)
    (w : Fin (2 * k) → Fin v)
    (Fib : Finset ((Fin k → Fin p) × (Fin k → Fin n)))
    (hFib : ∀ rc ∈ Fib, (walkVerts rc.1 rc.2).card = v ∧
      canonWalkAt v hv rc.1 rc.2 = w ∧
      (∀ s : Fin (2 * k), 2 ≤ (Finset.univ.filter fun t : Fin (2 * k) ↦
        bipartiteEdge rc.1 rc.2 t = bipartiteEdge rc.1 rc.2 s).card)) :
    Fib.card ≤ n * (p + n) ^ (v - 1) := by
  by_cases hempty : Fib = ∅
  · simp [hempty]
  obtain ⟨rc0, hrc0⟩ := Finset.ne_empty_iff_nonempty.mp hempty
  obtain ⟨hcard0, hw0, h2_0⟩ := hFib rc0 hrc0
  have hcw : IsCanonicalWalk w := hw0 ▸ isCanonicalWalk_canonWalkAt hv rc0.1 rc0.2 hcard0 h2_0
  set Vp := Finset.univ.filter fun x : Fin v ↦ firstVisit w x % 2 = 0
  set Vn := Finset.univ.filter fun x : Fin v ↦ firstVisit w x % 2 = 1
  -- Every `x` has `firstVisit w x % 2 = 0` or `= 1`, so `Vp.card + Vn.card = v`.
  have hdisj : Disjoint Vp Vn :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
  have hunion : Vp ∪ Vn = Finset.univ := by
    ext x
    simp only [Vp, Vn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hsum_card : Vp.card + Vn.card = v := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  -- `w ⟨1, _⟩ ∈ Vn`, so `1 ≤ Vn.card`.
  have hVn_pos : 1 ≤ Vn.card := by
    set s1 : Fin (2 * k) := ⟨1, by omega⟩
    set x1 : Fin v := w s1
    have hfv_lt := firstVisit_lt hcw x1
    have heq_w : canonWalkAt v hv rc0.1 rc0.2 ⟨firstVisit w x1, hfv_lt⟩ =
        canonWalkAt v hv rc0.1 rc0.2 s1 := by
      rw [hw0]
      exact apply_firstVisit hcw x1
    have heq_bw := (canonWalkAt_eq_iff hv rc0.1 rc0.2 hcard0 _ _).mp heq_w
    have hodd : firstVisit w x1 % 2 = 1 := by
      by_contra hne
      have hev : firstVisit w x1 % 2 = 0 := by omega
      simp [bipartiteWalk, hev, s1] at heq_bw
    have hx1_mem : x1 ∈ Vn := Finset.mem_filter.mpr ⟨Finset.mem_univ x1, hodd⟩
    exact Finset.card_pos.mpr ⟨x1, hx1_mem⟩
  -- Inject `Fib` into `({x // x ∈ Vp} → Fin p) × ({x // x ∈ Vn} → Fin n)`.
  let dec (rc : (Fin k → Fin p) × (Fin k → Fin n)) :
      ({x : Fin v // x ∈ Vp} → Fin p) × ({x : Fin v // x ∈ Vn} → Fin n) :=
    (fun x ↦ rc.1 ⟨firstVisit w x.val / 2, by have := firstVisit_lt hcw x.val; omega⟩,
     fun x ↦ rc.2 ⟨firstVisit w x.val / 2, by have := firstVisit_lt hcw x.val; omega⟩)
  have hinj : Set.InjOn dec ↑Fib := by
    intro rc1 hrc1 rc2 hrc2 hdec
    obtain ⟨hcard1, hw1, _⟩ := hFib rc1 hrc1
    obtain ⟨hcard2, hw2, _⟩ := hFib rc2 hrc2
    have hr_eq : rc1.1 = rc2.1 := by
      funext t
      set s : Fin (2 * k) := ⟨2 * t.val, by omega⟩
      set x : Fin v := w s
      have hfv_lt := firstVisit_lt hcw x
      have hbw1 : bipartiteWalk rc1.1 rc1.2 ⟨firstVisit w x, hfv_lt⟩ =
          bipartiteWalk rc1.1 rc1.2 s :=
        (canonWalkAt_eq_iff hv rc1.1 rc1.2 hcard1 _ _).mp
          (by rw [hw1]; exact apply_firstVisit hcw x)
      have hbw2 : bipartiteWalk rc2.1 rc2.2 ⟨firstVisit w x, hfv_lt⟩ =
          bipartiteWalk rc2.1 rc2.2 s :=
        (canonWalkAt_eq_iff hv rc2.1 rc2.2 hcard2 _ _).mp
          (by rw [hw2]; exact apply_firstVisit hcw x)
      have hev_s : s.val % 2 = 0 := by dsimp [s]; omega
      have hdiv_s : (⟨s.val / 2, by omega⟩ : Fin k) = t := by ext; dsimp [s]; omega
      have hev_fv : firstVisit w x % 2 = 0 := by
        by_contra hne
        simp [bipartiteWalk, hev_s, hne] at hbw1
      have hxVp : x ∈ Vp := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hev_fv⟩
      have hr1 : rc1.1 ⟨firstVisit w x / 2, by omega⟩ = rc1.1 t := by
        simp only [bipartiteWalk, hev_fv, hev_s, ↓reduceIte, Sum.inl.injEq] at hbw1
        simpa [hdiv_s] using hbw1
      have hr2 : rc2.1 ⟨firstVisit w x / 2, by omega⟩ = rc2.1 t := by
        simp only [bipartiteWalk, hev_fv, hev_s, ↓reduceIte, Sum.inl.injEq] at hbw2
        simpa [hdiv_s] using hbw2
      have hfst := congrFun (congrArg Prod.fst hdec) ⟨x, hxVp⟩
      dsimp only [dec] at hfst
      rw [← hr1, ← hr2, hfst]
    have hc_eq : rc1.2 = rc2.2 := by
      funext t
      set s : Fin (2 * k) := ⟨2 * t.val + 1, by omega⟩
      set x : Fin v := w s
      have hfv_lt := firstVisit_lt hcw x
      have hbw1 : bipartiteWalk rc1.1 rc1.2 ⟨firstVisit w x, hfv_lt⟩ =
          bipartiteWalk rc1.1 rc1.2 s :=
        (canonWalkAt_eq_iff hv rc1.1 rc1.2 hcard1 _ _).mp
          (by rw [hw1]; exact apply_firstVisit hcw x)
      have hbw2 : bipartiteWalk rc2.1 rc2.2 ⟨firstVisit w x, hfv_lt⟩ =
          bipartiteWalk rc2.1 rc2.2 s :=
        (canonWalkAt_eq_iff hv rc2.1 rc2.2 hcard2 _ _).mp
          (by rw [hw2]; exact apply_firstVisit hcw x)
      have hodd_s : s.val % 2 ≠ 0 := by dsimp [s]; omega
      have hdiv_s : (⟨s.val / 2, by omega⟩ : Fin k) = t := by ext; dsimp [s]; omega
      have hodd_fv : firstVisit w x % 2 = 1 := by
        by_contra hne
        have hev : firstVisit w x % 2 = 0 := by omega
        simp [bipartiteWalk, hev, hodd_s] at hbw1
      have hxVn : x ∈ Vn := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hodd_fv⟩
      have hc1 : rc1.2 ⟨firstVisit w x / 2, by omega⟩ = rc1.2 t := by
        simp only [bipartiteWalk, show firstVisit w x % 2 ≠ 0 by omega, hodd_s,
          ↓reduceIte, Sum.inr.injEq] at hbw1
        simpa [hdiv_s] using hbw1
      have hc2 : rc2.2 ⟨firstVisit w x / 2, by omega⟩ = rc2.2 t := by
        simp only [bipartiteWalk, show firstVisit w x % 2 ≠ 0 by omega, hodd_s,
          ↓reduceIte, Sum.inr.injEq] at hbw2
        simpa [hdiv_s] using hbw2
      have hsnd := congrFun (congrArg Prod.snd hdec) ⟨x, hxVn⟩
      dsimp only [dec] at hsnd
      rw [← hc1, ← hc2, hsnd]
    exact Prod.ext hr_eq hc_eq
  have hcard_le := Finset.card_le_card_of_injOn dec (fun _ _ ↦ Finset.mem_univ _) hinj
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] at hcard_le
  calc
    Fib.card ≤ p ^ Vp.card * n ^ Vn.card := hcard_le
    _ = n * (p ^ Vp.card * n ^ (Vn.card - 1)) := by
          have hVn_eq : n ^ Vn.card = n * n ^ (Vn.card - 1) := by
            conv_lhs => rw [show Vn.card = (Vn.card - 1) + 1 by omega, pow_succ']
          rw [hVn_eq]; ring
    _ ≤ n * ((p + n) ^ Vp.card * (p + n) ^ (Vn.card - 1)) := by
          gcongr <;> omega
    _ = n * (p + n) ^ (v - 1) := by
          rw [← pow_add, show Vp.card + (Vn.card - 1) = v - 1 by omega]

/-- **Füredi–Komlós trace-moment bound** for `K`-bounded standardized arrays (`1 ≤ K`, `1 ≤ k`,
`0 < n`):
`𝔼[tr((n⁻¹ W Wᵀ)^k)] ≤ n * (16 (1 + p/n))^k * ∑_{m=0}^{k-1} ((k+1)^12 K^2 / n)^m`. -/
theorem integral_trace_pow_sampleCovariance_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    {K M₄ : ℝ} (hK : 1 ≤ K)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄) :
    ∫ ω, ((Matrix.sampleCovariance (W ω)) ^ k).trace ∂P ≤
      (n : ℝ) * (16 * (1 + (p : ℝ) / (n : ℝ))) ^ k *
        ∑ m ∈ Finset.range k, ((k + 1 : ℝ) ^ 12 * K ^ 2 / (n : ℝ)) ^ m := by
  have hK0 : 0 ≤ K := by linarith
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Pull `(n : ℝ)⁻¹ ^ k` out of `sampleCovariance (W ω) ^ k`.
  have htr_sc : ∀ ω, ((Matrix.sampleCovariance (W ω)) ^ k).trace =
      ((n : ℝ)⁻¹) ^ k * ((W ω * (W ω)ᵀ) ^ k).trace := fun ω ↦ by
    have hconj : (W ω)ᴴ = (W ω)ᵀ := rfl
    rw [Matrix.sampleCovariance_def, Fintype.card_fin, one_div, hconj, smul_pow,
      Matrix.trace_smul, smul_eq_mul]
  simp_rw [htr_sc]
  rw [integral_const_mul]
  -- Expand `((W ω * (W ω)ᵀ) ^ k).trace` as a finite sum over bipartite walks.
  simp_rw [trace_pow_mul_transpose_eq_sum hk]
  rw [integral_finsetSum _ fun rc _ ↦ integrable_prod_bipartiteEdge hW rc.1 rc.2]
  -- Filter to `Good` walks where every edge has multiplicity `≥ 2`.
  set Good : Finset ((Fin k → Fin p) × (Fin k → Fin n)) :=
    Finset.univ.filter fun rc ↦ ∀ s : Fin (2 * k),
      2 ≤ (Finset.univ.filter fun t : Fin (2 * k) ↦
        bipartiteEdge rc.1 rc.2 t = bipartiteEdge rc.1 rc.2 s).card
  have hsum_good :
      ∑ rc : (Fin k → Fin p) × (Fin k → Fin n),
        ∫ ω, ∏ s : Fin (2 * k), W ω (bipartiteEdge rc.1 rc.2 s).1 (bipartiteEdge rc.1 rc.2 s).2 ∂P =
      ∑ rc ∈ Good,
        ∫ ω, ∏ s : Fin (2 * k),
          W ω (bipartiteEdge rc.1 rc.2 s).1 (bipartiteEdge rc.1 rc.2 s).2 ∂P := by
    refine (Finset.sum_subset (Finset.subset_univ Good) fun rc _ hnot ↦ ?_).symm
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hnot
    rcases hnot with ⟨s, hs⟩
    have hpos : 0 < (Finset.univ.filter fun t : Fin (2 * k) ↦
        bipartiteEdge rc.1 rc.2 t = bipartiteEdge rc.1 rc.2 s).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩⟩
    exact integral_prod_bipartiteEdge_eq_zero hW rc.1 rc.2 ⟨s, by omega⟩
  rw [hsum_good]
  -- Group `Good` by vertex count `v = (walkVerts rc.1 rc.2).card ∈ Icc 2 (k + 1)`.
  have hmaps_v : ∀ rc ∈ Good, (walkVerts rc.1 rc.2).card ∈ Finset.Icc 2 (k + 1) := fun rc hrc ↦ by
    have h2 := (Finset.mem_filter.mp hrc).2
    have hv2 : 2 ≤ (walkVerts rc.1 rc.2).card := two_le_card_walkVerts hk rc.1 rc.2
    have hcw := isCanonicalWalk_canonWalkAt (by omega : 0 < (walkVerts rc.1 rc.2).card)
      rc.1 rc.2 rfl h2
    have hlen := two_mul_sub_one_le_length (by omega : 0 < 2 * k) (by omega) hcw
    exact Finset.mem_Icc.mpr ⟨hv2, by omega⟩
  have htri :
      ∑ rc ∈ Good,
        ∫ ω, ∏ s : Fin (2 * k),
          W ω (bipartiteEdge rc.1 rc.2 s).1 (bipartiteEdge rc.1 rc.2 s).2 ∂P ≤
      ∑ v ∈ Finset.Icc 2 (k + 1),
        ((Good.filter fun rc ↦ (walkVerts rc.1 rc.2).card = v).card : ℝ) *
          K ^ (2 * k - 2 * (v - 1)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_v]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc
      ∑ rc ∈ Good.filter (fun rc ↦ (walkVerts rc.1 rc.2).card = v),
          ∫ ω, ∏ s : Fin (2 * k),
            W ω (bipartiteEdge rc.1 rc.2 s).1 (bipartiteEdge rc.1 rc.2 s).2 ∂P
          ≤ ∑ rc ∈ Good.filter (fun rc ↦ (walkVerts rc.1 rc.2).card = v),
              K ^ (2 * k - 2 * (v - 1)) := by
            refine Finset.sum_le_sum fun rc hrc ↦ ?_
            have hrcG : rc ∈ Good := (Finset.mem_filter.mp hrc).1
            have hcard : (walkVerts rc.1 rc.2).card = v := (Finset.mem_filter.mp hrc).2
            have h2 := (Finset.mem_filter.mp hrcG).2
            have hE : v - 1 ≤ (Finset.univ.image (bipartiteEdge rc.1 rc.2)).card := by
              rw [← hcard]; exact card_walkVerts_sub_one_le_card_edges hk rc.1 rc.2 h2
            calc
              ∫ ω, ∏ s : Fin (2 * k),
                  W ω (bipartiteEdge rc.1 rc.2 s).1 (bipartiteEdge rc.1 rc.2 s).2 ∂P
                  ≤ |∫ ω, ∏ s : Fin (2 * k),
                      W ω (bipartiteEdge rc.1 rc.2 s).1 (bipartiteEdge rc.1 rc.2 s).2 ∂P| :=
                    le_abs_self _
              _ ≤ K ^ (2 * k - 2 * (Finset.univ.image (bipartiteEdge rc.1 rc.2)).card) :=
                    abs_integral_prod_bipartiteEdge_le hK0 hW rc.1 rc.2 h2
              _ ≤ K ^ (2 * k - 2 * (v - 1)) :=
                    pow_le_pow_right₀ hK (by omega)
      _ = ((Good.filter fun rc ↦ (walkVerts rc.1 rc.2).card = v).card : ℝ) *
            K ^ (2 * k - 2 * (v - 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  -- Bound `(Good_v).card` for each `v ∈ Icc 2 (k + 1)`.
  have hcard_v : ∀ v ∈ Finset.Icc 2 (k + 1),
      (Good.filter fun rc ↦ (walkVerts rc.1 rc.2).card = v).card ≤
        4 ^ (2 * k) * v ^ (6 * (2 * k - 2 * (v - 1))) * (n * (p + n) ^ (v - 1)) := by
    intro v hvI
    have hv2 : 2 ≤ v := (Finset.mem_Icc.mp hvI).1
    have hv0 : 0 < v := by omega
    set Gv := Good.filter fun rc ↦ (walkVerts rc.1 rc.2).card = v
    set CW := Gv.image fun rc ↦ canonWalkAt v hv0 rc.1 rc.2
    have hCW : ∀ w ∈ CW, IsCanonicalWalk w := fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨rc, hrc, rfl⟩
      exact isCanonicalWalk_canonWalkAt hv0 rc.1 rc.2 (Finset.mem_filter.mp hrc).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hrc).1).2
    have hfib_sum : Gv.card =
        ∑ w ∈ CW, (Gv.filter fun rc ↦ canonWalkAt v hv0 rc.1 rc.2 = w).card := by
      have := Finset.sum_card_fiberwise_eq_card_filter Gv CW
        (fun rc ↦ canonWalkAt v hv0 rc.1 rc.2)
      have hfilt : (Gv.filter fun rc ↦ canonWalkAt v hv0 rc.1 rc.2 ∈ CW) = Gv :=
        Finset.filter_true_of_mem fun rc hrc ↦ Finset.mem_image_of_mem _ hrc
      rw [hfilt] at this
      exact this.symm
    calc
      Gv.card = ∑ w ∈ CW, (Gv.filter fun rc ↦ canonWalkAt v hv0 rc.1 rc.2 = w).card := hfib_sum
      _ ≤ ∑ _w ∈ CW, (n * (p + n) ^ (v - 1)) := by
            refine Finset.sum_le_sum fun w _ ↦ card_bipartite_fiber_le hk hv0 w _ fun rc hrc ↦ ?_
            have hrcGv := (Finset.mem_filter.mp hrc).1
            exact ⟨(Finset.mem_filter.mp hrcGv).2, (Finset.mem_filter.mp hrc).2,
              (Finset.mem_filter.mp (Finset.mem_filter.mp hrcGv).1).2⟩
      _ = CW.card * (n * (p + n) ^ (v - 1)) := by simp [Finset.sum_const]
      _ ≤ (4 ^ (2 * k) * v ^ (6 * (2 * k - 2 * (v - 1)))) * (n * (p + n) ^ (v - 1)) := by
            gcongr
            exact card_canonicalWalks_le (by omega) hv0 CW hCW
  -- Reindex `v ∈ Icc 2 (k + 1)` by `m = k + 1 - v ∈ range k` and collect powers of `n`.
  have hsum_reidx :
      ((n : ℝ)⁻¹) ^ k * ∑ v ∈ Finset.Icc 2 (k + 1),
          ((Good.filter fun rc ↦ (walkVerts rc.1 rc.2).card = v).card : ℝ) *
            K ^ (2 * k - 2 * (v - 1)) ≤
        (n : ℝ) * (16 * (1 + (p : ℝ) / (n : ℝ))) ^ k *
          ∑ m ∈ Finset.range k, ((k + 1 : ℝ) ^ 12 * K ^ 2 / (n : ℝ)) ^ m := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hbij : ∑ v ∈ Finset.Icc 2 (k + 1),
        ((n : ℝ)⁻¹) ^ k *
          (((Good.filter fun rc ↦ (walkVerts rc.1 rc.2).card = v).card : ℝ) *
            K ^ (2 * k - 2 * (v - 1))) =
        ∑ m ∈ Finset.range k,
          ((n : ℝ)⁻¹) ^ k *
            (((Good.filter fun rc ↦ (walkVerts rc.1 rc.2).card = k + 1 - m).card : ℝ) *
              K ^ (2 * k - 2 * (k + 1 - m - 1))) := by
      refine Finset.sum_bij (fun v _ ↦ k + 1 - v)
        (fun v hv ↦ by
          have := Finset.mem_Icc.mp hv; exact Finset.mem_range.mpr (by omega))
        (fun v1 hv1 v2 hv2 heq ↦ by
          have := Finset.mem_Icc.mp hv1; have := Finset.mem_Icc.mp hv2; omega)
        (fun m hm ↦ ⟨k + 1 - m,
          Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega, by omega⟩,
          by have := Finset.mem_range.mp hm; omega⟩)
        (fun v hv ↦ by
          have := Finset.mem_Icc.mp hv
          rw [show k + 1 - (k + 1 - v) = v by omega])
    rw [hbij]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hmk : m < k := Finset.mem_range.mp hm
    set v := k + 1 - m
    have hvI : v ∈ Finset.Icc 2 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard_cast :
        ((Good.filter fun rc ↦ (walkVerts rc.1 rc.2).card = v).card : ℝ) ≤
          (4 : ℝ) ^ (2 * k) * (v : ℝ) ^ (6 * (2 * k - 2 * (v - 1))) *
            ((n : ℝ) * ((p : ℝ) + (n : ℝ)) ^ (v - 1)) := by
      exact_mod_cast hcard_v v hvI
    have hexp1 : 2 * k - 2 * (v - 1) = 2 * m := by omega
    have hexp2 : v - 1 = k - m := by omega
    have h4 : (4 : ℝ) ^ (2 * k) = 16 ^ k := by
      rw [pow_mul]; norm_num
    have hv_le : (v : ℝ) ^ (6 * (2 * m)) ≤ ((k + 1 : ℝ) ^ 12) ^ m := by
      rw [show 6 * (2 * m) = 12 * m by ring, pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      exact pow_le_pow_left₀ (Nat.cast_nonneg v) (by exact_mod_cast (by omega : v ≤ k + 1)) 12
    have hpn_eq : ((p : ℝ) + (n : ℝ)) ^ (k - m) =
        (n : ℝ) ^ (k - m) * (1 + (p : ℝ) / (n : ℝ)) ^ (k - m) := by
      rw [← mul_pow]
      congr 1; field_simp [hnpos.ne']; ring
    have hratio_le : (1 + (p : ℝ) / (n : ℝ)) ^ (k - m) ≤ (1 + (p : ℝ) / (n : ℝ)) ^ k :=
      pow_le_pow_right₀
        (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) n)])
        (by omega)
    have hn_cancel : ((n : ℝ)⁻¹) ^ k * (n : ℝ) ^ (k - m) = ((n : ℝ)⁻¹) ^ m := by
      have hk_split : k = (k - m) + m := by omega
      conv_lhs => arg 1; rw [hk_split]
      rw [pow_add, mul_assoc, mul_comm (((n : ℝ)⁻¹) ^ m), ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hnpos.ne', one_pow, one_mul]
    calc
      ((n : ℝ)⁻¹) ^ k *
          (((Good.filter fun rc ↦ (walkVerts rc.1 rc.2).card = v).card : ℝ) *
            K ^ (2 * k - 2 * (v - 1)))
          ≤ ((n : ℝ)⁻¹) ^ k *
              (((4 : ℝ) ^ (2 * k) * (v : ℝ) ^ (6 * (2 * k - 2 * (v - 1))) *
                ((n : ℝ) * ((p : ℝ) + (n : ℝ)) ^ (v - 1))) *
                K ^ (2 * k - 2 * (v - 1))) := by
            gcongr
      _ = ((n : ℝ)⁻¹) ^ k *
            ((16 ^ k * (v : ℝ) ^ (6 * (2 * m)) *
              ((n : ℝ) * ((n : ℝ) ^ (k - m) * (1 + (p : ℝ) / (n : ℝ)) ^ (k - m)))) *
              K ^ (2 * m)) := by
            rw [hexp1, hexp2, h4, hpn_eq]
      _ ≤ ((n : ℝ)⁻¹) ^ k *
            ((16 ^ k * ((k + 1 : ℝ) ^ 12) ^ m *
              ((n : ℝ) * ((n : ℝ) ^ (k - m) * (1 + (p : ℝ) / (n : ℝ)) ^ k))) *
              (K ^ 2) ^ m) := by
            have hK2 : K ^ (2 * m) = (K ^ 2) ^ m := by rw [pow_mul]
            rw [hK2]
            gcongr
      _ = (n : ℝ) * (16 ^ k * (1 + (p : ℝ) / (n : ℝ)) ^ k) *
            ((((n : ℝ)⁻¹) ^ k * (n : ℝ) ^ (k - m)) *
              ((k + 1 : ℝ) ^ 12) ^ m * (K ^ 2) ^ m) := by ring
      _ = (n : ℝ) * (16 * (1 + (p : ℝ) / (n : ℝ))) ^ k *
            ((k + 1 : ℝ) ^ 12 * K ^ 2 / (n : ℝ)) ^ m := by
            rw [hn_cancel]
            simp only [div_eq_mul_inv, mul_pow]
            ring
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans hsum_reidx

/-- Along a Marchenko–Pastur schedule `(p, n, c)`, any sequence of `4 n^{1/3}`-bounded
standardized arrays `W_j` satisfies `ℙ(‖sampleCovariance (W_j)‖ > 32 (2 + c)) → 0`. -/
theorem tendsto_measure_l2_opNorm_sampleCovariance_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c)
    {W : ∀ j, Ω → Matrix (Fin (p j)) (Fin (n j)) ℝ}
    (hW : ∀ j, IsBoundedStandardizedArray (W j) P (4 * (n j : ℝ) ^ ((1 : ℝ) / 3)) M₄) :
    Tendsto (fun j ↦ P {ω | 32 * (2 + c) < ‖Matrix.sampleCovariance (W j ω)‖})
      atTop (𝓝 0) := by
  have hc_pos : 0 < c := hS.aspectRatio_pos
  have h2c_pos : 0 < 2 + c := by linarith
  have hthr_pos : 0 < 32 * (2 + c) := by positivity
  let L (j : ℕ) : ℕ := Nat.log 2 (n j + 2)
  let k (j : ℕ) : ℕ := 2 * L j + 2
  have hL_atTop : Tendsto L atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨J, hJ⟩ := (tendsto_atTop_atTop.mp hS.tendsto_sampleSize_atTop) (2 ^ b)
    exact ⟨J, fun j hj ↦ Nat.le_log_of_pow_le (by norm_num) (by have := hJ j hj; omega)⟩
  -- Ratio `r j = (k j + 1)^12 * K_j^2 / n_j` tends to `0`, hence is eventually `≤ 1/2`.
  let r (j : ℕ) : ℝ :=
    ((k j + 1 : ℝ) ^ 12 * (4 * (n j : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) / (n j : ℝ)
  have hr_ev : ∀ᶠ j in atTop, r j ≤ (1 : ℝ) / 2 := by
    have hpow_zero : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 36 / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 36 (by norm_num : (1 : ℝ) < 2)
    have hL1_zero : Tendsto (fun j ↦ ((L j + 1 : ℕ) : ℝ) ^ 36 / (2 : ℝ) ^ (L j + 1))
        atTop (𝓝 0) :=
      hpow_zero.comp (tendsto_atTop_mono (fun j ↦ Nat.le_succ (L j)) hL_atTop)
    have hupper : Tendsto (fun j ↦ (4 * 16 ^ 3 * 5 ^ 36 : ℝ) *
        (((L j + 1 : ℕ) : ℝ) ^ 36 / (2 : ℝ) ^ (L j + 1))) atTop (𝓝 0) := by
      simpa using hL1_zero.const_mul (4 * 16 ^ 3 * 5 ^ 36 : ℝ)
    have hr3_zero : Tendsto (fun j ↦ (r j) ^ 3) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun j ↦ by dsimp only [r]; positivity) ?_
      filter_upwards [hS.tendsto_sampleSize_atTop.eventually_ge_atTop 2] with j hj
      have hnpos : (0 : ℝ) < n j := Nat.cast_pos.mpr (hS.sampleSize_pos j)
      have hpow3 : ((n j : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (n j : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
      have hr3_eq : (r j) ^ 3 = 16 ^ 3 * (k j + 1 : ℝ) ^ 36 / (n j : ℝ) := by
        dsimp only [r]
        have hsq : (4 * (n j : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 =
            16 * ((n j : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
        have hcube : (((n j : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 = (n j : ℝ) ^ 2 := by
          rw [← pow_mul, mul_comm 2 3, pow_mul, hpow3]
        rw [hsq, div_pow, mul_pow, mul_pow, hcube, ← pow_mul]
        field_simp [hnpos.ne']
      have hk_le : (k j + 1 : ℝ) ≤ 5 * ((L j + 1 : ℕ) : ℝ) := by
        have : k j + 1 ≤ 5 * (L j + 1) := by dsimp only [k]; omega
        exact_mod_cast this
      have h2L : (2 : ℝ) ^ (L j + 1) ≤ 4 * (n j : ℝ) := by
        have h1 : 2 ^ L j ≤ n j + 2 := Nat.pow_log_le_self 2 (by omega)
        have h2 : 2 ^ (L j + 1) ≤ 4 * n j := by rw [pow_succ]; omega
        exact_mod_cast h2
      rw [hr3_eq]
      calc
        16 ^ 3 * (k j + 1 : ℝ) ^ 36 / (n j : ℝ)
            ≤ 16 ^ 3 * (5 * ((L j + 1 : ℕ) : ℝ)) ^ 36 / (n j : ℝ) := by gcongr
        _ = (16 ^ 3 * 5 ^ 36 : ℝ) * ((L j + 1 : ℕ) : ℝ) ^ 36 / (n j : ℝ) := by ring
        _ ≤ (16 ^ 3 * 5 ^ 36 : ℝ) * ((L j + 1 : ℕ) : ℝ) ^ 36 /
              ((2 : ℝ) ^ (L j + 1) / 4) := by
            gcongr
            linarith
        _ = (4 * 16 ^ 3 * 5 ^ 36 : ℝ) *
              (((L j + 1 : ℕ) : ℝ) ^ 36 / (2 : ℝ) ^ (L j + 1)) := by ring
    filter_upwards [hr3_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < ((1 : ℝ) / 2) ^ 3))]
      with j hj
    by_contra hgt
    push Not at hgt
    have : ((1 : ℝ) / 2) ^ 3 < (r j) ^ 3 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  -- Upper sequence `ENNReal.ofReal (2 / (n j : ℝ)) → 0`.
  have hupper_tendsto : Tendsto (fun j ↦ ENNReal.ofReal (2 / (n j : ℝ))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun j ↦ (2 : ℝ) / (n j : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
    simpa using ENNReal.tendsto_ofReal hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hr_ev,
    hS.tendsto_aspectRatio.eventually (gt_mem_nhds (by linarith : c < c + 1))] with j hrj hratio
  have hp_pos : 0 < p j := hS.featureDim_pos j
  have hn_pos : 0 < n j := hS.sampleSize_pos j
  have hnpos : (0 : ℝ) < n j := Nat.cast_pos.mpr hn_pos
  have hk1 : 1 ≤ k j := by dsimp only [k]; omega
  have hK1 : 1 ≤ 4 * (n j : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hn_pos
    have h2 : (1 : ℝ) ≤ (n j : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow h1 (by positivity)
    linarith
  -- Apply Füredi–Komlós moment bound.
  have hmom := integral_trace_pow_sampleCovariance_le hn_pos hk1 hK1 (hW j)
  -- Sum the geometric series: `∑_{m < k j} (r j)^m ≤ 2`.
  have hgeom : ∑ m ∈ Finset.range (k j), (r j) ^ m ≤ 2 := by
    calc
      ∑ m ∈ Finset.range (k j), (r j) ^ m
          ≤ ∑ m ∈ Finset.range (k j), ((1 : ℝ) / 2) ^ m :=
            Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (by dsimp only [r]; positivity) hrj m
      _ = (((1 : ℝ) / 2) ^ (k j) - 1) / ((1 : ℝ) / 2 - 1) :=
            geom_sum_eq (by norm_num) (k j)
      _ = 2 * (1 - ((1 : ℝ) / 2) ^ (k j)) := by ring
      _ ≤ 2 := by
            have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (k j) := by positivity
            linarith
  have hbase : 16 * (1 + (p j : ℝ) / (n j : ℝ)) ≤ 16 * (2 + c) := by linarith
  have hmom2 : ∫ ω, ((Matrix.sampleCovariance (W j ω)) ^ (k j)).trace ∂P ≤
      2 * (n j : ℝ) * (16 * (2 + c)) ^ (k j) := by
    calc
      ∫ ω, ((Matrix.sampleCovariance (W j ω)) ^ (k j)).trace ∂P
          ≤ (n j : ℝ) * (16 * (1 + (p j : ℝ) / (n j : ℝ))) ^ (k j) *
              ∑ m ∈ Finset.range (k j), (r j) ^ m := hmom
      _ ≤ (n j : ℝ) * (16 * (2 + c)) ^ (k j) * 2 := by
            gcongr
      _ = 2 * (n j : ℝ) * (16 * (2 + c)) ^ (k j) := by ring
  -- Integrability and nonnegativity of `ω ↦ ((sampleCovariance (W j ω)) ^ (k j)).trace`.
  have htr_nn : ∀ ω, 0 ≤ ((Matrix.sampleCovariance (W j ω)) ^ (k j)).trace := fun ω ↦
    (pow_nonneg (norm_nonneg _) _).trans
      ((Matrix.posSemidef_sampleCovariance (W j ω)).l2_opNorm_pow_le_re_trace_pow (k j)
        (fun _ ↦ ⟨⟨0, hp_pos⟩⟩))
  have htr_int : Integrable (fun ω ↦ ((Matrix.sampleCovariance (W j ω)) ^ (k j)).trace) P := by
    have heq : (fun ω ↦ ((Matrix.sampleCovariance (W j ω)) ^ (k j)).trace) =
        fun ω ↦ ((n j : ℝ)⁻¹) ^ (k j) *
          ∑ rc : (Fin (k j) → Fin (p j)) × (Fin (k j) → Fin (n j)),
            ∏ s : Fin (2 * k j),
              W j ω (bipartiteEdge rc.1 rc.2 s).1 (bipartiteEdge rc.1 rc.2 s).2 := by
      ext ω
      have hconj : (W j ω)ᴴ = (W j ω)ᵀ := rfl
      rw [Matrix.sampleCovariance_def, Fintype.card_fin, one_div, hconj, smul_pow,
        Matrix.trace_smul, smul_eq_mul, trace_pow_mul_transpose_eq_sum hk1]
    rw [heq]
    exact (integrable_finsetSum _ fun rc _ ↦
      integrable_prod_bipartiteEdge (hW j) rc.1 rc.2).const_mul _
  -- Markov's inequality on `{ω | (32 * (2 + c))^(k j) ≤ trace (M^(k j))}`.
  have hsub : {ω | 32 * (2 + c) < ‖Matrix.sampleCovariance (W j ω)‖} ⊆
      {ω | (32 * (2 + c)) ^ (k j) ≤ ((Matrix.sampleCovariance (W j ω)) ^ (k j)).trace} := by
    intro ω hω
    exact (pow_le_pow_left₀ hthr_pos.le (le_of_lt hω) (k j)).trans
      ((Matrix.posSemidef_sampleCovariance (W j ω)).l2_opNorm_pow_le_re_trace_pow (k j)
        (fun _ ↦ ⟨⟨0, hp_pos⟩⟩))
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P htr_nn) htr_int ((32 * (2 + c)) ^ (k j))
  have h2pow : ((n j : ℝ) + 2) ^ 2 ≤ (2 : ℝ) ^ (k j) := by
    have hlt : n j + 2 < 2 ^ (L j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n j + 2)
    have hsq : (n j + 2) ^ 2 ≤ 2 ^ (k j) := by
      have : (2 ^ (L j + 1)) ^ 2 = 2 ^ (k j) := by
        rw [← pow_mul]; dsimp only [k]; ring_nf
      rw [← this]
      exact Nat.pow_le_pow_left hlt.le 2
    exact_mod_cast hsq
  have hreal : P.real {ω | (32 * (2 + c)) ^ (k j) ≤
      ((Matrix.sampleCovariance (W j ω)) ^ (k j)).trace} ≤ 2 / (n j : ℝ) := by
    have hfac32 : (32 * (2 + c)) ^ (k j) = (2 : ℝ) ^ (k j) * (16 * (2 + c)) ^ (k j) := by
      rw [← mul_pow]; congr 1; ring
    have hdiv : P.real {ω | (32 * (2 + c)) ^ (k j) ≤
        ((Matrix.sampleCovariance (W j ω)) ^ (k j)).trace} ≤
        (2 * (n j : ℝ) * (16 * (2 + c)) ^ (k j)) / (32 * (2 + c)) ^ (k j) := by
      rw [le_div_iff₀' (pow_pos hthr_pos (k j))]
      exact hmk.trans hmom2
    have hsimp : (2 * (n j : ℝ) * (16 * (2 + c)) ^ (k j)) / (32 * (2 + c)) ^ (k j) =
        2 * (n j : ℝ) / (2 : ℝ) ^ (k j) := by
      rw [hfac32]
      have h16_ne : (16 * (2 + c)) ^ (k j) ≠ 0 := by positivity
      field_simp [h16_ne]
    calc
      P.real {ω | (32 * (2 + c)) ^ (k j) ≤ ((Matrix.sampleCovariance (W j ω)) ^ (k j)).trace}
          ≤ 2 * (n j : ℝ) / (2 : ℝ) ^ (k j) := hsimp ▸ hdiv
      _ ≤ 2 * (n j : ℝ) / ((n j : ℝ) + 2) ^ 2 := by
            gcongr
      _ ≤ 2 / (n j : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hnpos]
            nlinarith
  calc
    P {ω | 32 * (2 + c) < ‖Matrix.sampleCovariance (W j ω)‖}
        ≤ P {ω | (32 * (2 + c)) ^ (k j) ≤ ((Matrix.sampleCovariance (W j ω)) ^ (k j)).trace} :=
          measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | (32 * (2 + c)) ^ (k j) ≤
          ((Matrix.sampleCovariance (W j ω)) ^ (k j)).trace}) :=
          (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ ≤ ENNReal.ofReal (2 / (n j : ℝ)) := ENNReal.ofReal_le_ofReal hreal

end BipartiteTraceExpansion

end ProbabilityTheory
