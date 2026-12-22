/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Metaplectic.TimeFrequencyShift

import PaperLib.Analysis.Distribution.TemperedSupport
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Topological Irreducibility, Integrable Eigendistributions, and Distributional Schur Lemma

This module establishes the irreducibility and uniqueness theorems for the projective unitary
representation of phase space `EuclideanSpace ℝ (ι ⊕ ι)` by symmetric time-frequency shifts
`ρ(z)` on `𝓢(EuclideanSpace ℝ ι, ℂ)`, `Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))`, and
`𝓢'(EuclideanSpace ℝ ι, ℂ)`:

1. **Topological cyclicity of symmetric time-frequency shifts**: for every nonzero Schwartz
   function `F₀ ∈ 𝓢(EuclideanSpace ℝ ι, ℂ)`, the `ℂ`-linear span of its orbit
   `{ tfShiftSchwartz z F₀ | z ∈ EuclideanSpace ℝ (ι ⊕ ι) }` is dense in the Fréchet space
   `𝓢(EuclideanSpace ℝ ι, ℂ)` and norm-dense in `Lp ℂ 2 volume`. Consequently, any continuous
   `ℂ`-linear map out of `𝓢(EuclideanSpace ℝ ι, ℂ)` into a Hausdorff space that vanishes on the
   orbit of a single nonzero Schwartz vector is identically zero.
2. **Absence of nonzero integrable eigendistributions**: for `1 ≤ p < ∞`, no nonzero `Lᵖ` function
   is an eigendistribution of any nontrivial symmetric time-frequency shift `tfShiftTempered z`
   (`z ≠ 0`), and the only eigenvalue at `z = 0` is `1`.
3. **Distributional Schur lemma and projective uniqueness of unitary intertwiners**: every
   continuous `ℂ`-linear operator `T₀ : 𝓢(E_ι, ℂ) →L[ℂ] 𝓢'(E_ι, ℂ)` commuting with all symmetric
   time-frequency shifts is a unique scalar multiple of the canonical embedding
   `𝓢(E_ι, ℂ) ↪ 𝓢'(E_ι, ℂ)`. Consequently, every unitary (`L²` isometric) automorphism commuting
   with all `tfShiftLp 2 z` is a unique unimodular scalar multiple of the identity, and any two
   unitary automorphisms implementing the same conjugation action on `tfShiftLp 2` differ by a
   unique unimodular scalar.
4. **Non-vacuity and separation witnesses** on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `Metaplectic.dense_span_tfShiftSchwartz`, `Metaplectic.dense_span_tfShiftLp`,
  `Metaplectic.continuousLinearMap_eq_zero_of_apply_tfShiftSchwartz_eq_zero`
* `Metaplectic.eq_zero_and_eq_one_of_tfShiftTempered_eq_smul_of_lp`
* `Metaplectic.existsUnique_eq_smul_toTemperedDistribution_of_commute_tfShift`,
  `Metaplectic.existsUnique_eq_smul_id_of_commute_tfShiftLp`,
  `Metaplectic.existsUnique_eq_smul_of_intertwine_tfShiftLp`
* `Metaplectic.toTemperedDistributionCLM_commute_tfShift_fin_one`,
  `Metaplectic.translateSchwartz_not_commute_tfShift_fin_one`

## References

* Karlheinz Gröchenig, Irina Shafkulovska, *A Characterization of Metaplectic Time-Frequency
  Representations*, arXiv:2505.03218 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff Convolution Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

namespace Metaplectic

/-! ### Convolution-pairing identity for tempered distributions -/

section ConvolutionPairing

private theorem seminorm_translateSchwartz_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k m : ℕ) (y : E) (g : 𝓢(E, ℂ)) :
    SchwartzMap.seminorm ℂ k m (translateSchwartz y g) ≤
      (2 * (1 + ‖y‖)) ^ k *
        ((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E ℂ) g) := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun t ↦ ?_
  have ht : ‖t‖ ≤ (1 + ‖y‖) * (1 + ‖t - y‖) := by
    have htri : ‖t‖ ≤ ‖t - y‖ + ‖y‖ := by simpa using norm_add_le (t - y) y
    nlinarith [norm_nonneg (t - y), norm_nonneg y]
  have hfun : (⇑(translateSchwartz y g) : E → ℂ) = fun s : E ↦ g (s - y) :=
    funext fun s ↦ translateSchwartz_apply y g s
  rw [hfun, iteratedFDeriv_comp_sub m y t]
  have h1 := g.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, m)) le_rfl le_rfl (t - y)
  calc ‖t‖ ^ k * ‖iteratedFDeriv ℝ m (⇑g) (t - y)‖
      ≤ ((1 + ‖y‖) * (1 + ‖t - y‖)) ^ k * ‖iteratedFDeriv ℝ m (⇑g) (t - y)‖ := by gcongr
    _ = (1 + ‖y‖) ^ k * ((1 + ‖t - y‖) ^ k * ‖iteratedFDeriv ℝ m (⇑g) (t - y)‖) := by
        rw [mul_pow, mul_assoc]
    _ ≤ (1 + ‖y‖) ^ k *
          (2 ^ k * ((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E ℂ) g)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * (1 + ‖y‖)) ^ k *
          ((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E ℂ) g) := by
        rw [mul_pow]; ring

private theorem finset_sup_seminorm_translateSchwartz_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (sc : Finset (ℕ × ℕ)) (g : 𝓢(E, ℂ)) :
    ∃ (A : ℝ) (K : ℕ), 0 ≤ A ∧ ∀ y : E,
      (sc.sup (schwartzSeminormFamily ℂ E ℂ)) (translateSchwartz y g) ≤
        A * (1 + ‖y‖) ^ K := by
  let K : ℕ := sc.sup Prod.fst
  let fA : ℕ × ℕ → ℝ := fun q ↦
    (2 : ℝ) ^ q.1 * ((Finset.Iic q).sup (schwartzSeminormFamily ℂ E ℂ) g)
  let A : ℝ := ∑ q ∈ sc, fA q
  have hfA : ∀ q, 0 ≤ fA q := fun q ↦ mul_nonneg (by positivity) (apply_nonneg _ g)
  have hA : 0 ≤ A := Finset.sum_nonneg fun q _ ↦ hfA q
  refine ⟨A, K, hA, fun y ↦ ?_⟩
  refine Seminorm.finset_sup_apply_le (mul_nonneg hA (by positivity)) fun p hp ↦ ?_
  have hpK : p.1 ≤ K := Finset.le_sup (f := Prod.fst) hp
  have h1y : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hpow : (1 + ‖y‖) ^ p.1 ≤ (1 + ‖y‖) ^ K := pow_le_pow_right₀ h1y hpK
  have hterm : fA p ≤ A := Finset.single_le_sum (fun q _ ↦ hfA q) hp
  calc schwartzSeminormFamily ℂ E ℂ p (translateSchwartz y g)
      ≤ (2 * (1 + ‖y‖)) ^ p.1 *
          ((Finset.Iic p).sup (schwartzSeminormFamily ℂ E ℂ) g) :=
        seminorm_translateSchwartz_bound p.1 p.2 y g
    _ = fA p * (1 + ‖y‖) ^ p.1 := by simp only [fA, mul_pow]; ring
    _ ≤ A * (1 + ‖y‖) ^ K := by gcongr

private theorem integrable_one_add_norm_pow_mul_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ℕ) (φ : 𝓢(E, ℂ)) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ K * ‖φ y‖) (volume : Measure E) := by
  have hdom : Integrable (fun y : E ↦ (2 : ℝ) ^ K * (‖φ y‖ + ‖y‖ ^ K * ‖φ y‖))
      (volume : Measure E) :=
    (φ.integrable.norm.add (φ.integrable_pow_mul volume K)).const_mul ((2 : ℝ) ^ K)
  refine hdom.mono' (((continuous_const.add continuous_norm).pow K).mul
      φ.continuous.norm).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (1 + ‖y‖) ^ K ≤ (2 : ℝ) ^ K * (1 + ‖y‖ ^ K) := by
    rcases le_total (1 : ℝ) ‖y‖ with h | h
    · calc (1 + ‖y‖) ^ K ≤ (‖y‖ + ‖y‖) ^ K := by gcongr
        _ = (2 : ℝ) ^ K * ‖y‖ ^ K := by rw [← two_mul, mul_pow]
        _ ≤ (2 : ℝ) ^ K * (1 + ‖y‖ ^ K) := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K]
    · calc (1 + ‖y‖) ^ K ≤ (1 + 1) ^ K := by gcongr
        _ = (2 : ℝ) ^ K * 1 := by norm_num
        _ ≤ (2 : ℝ) ^ K * (1 + ‖y‖ ^ K) := by
            have : (0 : ℝ) ≤ ‖y‖ ^ K := pow_nonneg (norm_nonneg y) K
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K]
  calc (1 + ‖y‖) ^ K * ‖φ y‖
      ≤ ((2 : ℝ) ^ K * (1 + ‖y‖ ^ K)) * ‖φ y‖ := by gcongr
    _ = (2 : ℝ) ^ K * (‖φ y‖ + ‖y‖ ^ K * ‖φ y‖) := by ring

private theorem exists_norm_hermitePiSchwartz_bound {d : ℕ}
    (v : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∃ (M : ℝ) (N : ℕ), 0 ≤ M ∧ ∀ α : Fin d → ℕ,
      ‖v (SchwartzMap.hermitePiSchwartz d α)‖ ≤ M * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N := by
  let vCLM : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ :=
    ⟨PointwiseConvergenceCLM.coeLM ℂ _ ℂ v, map_continuous v⟩
  obtain ⟨sv, Cv, -, hsv⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
    ((normSeminorm ℂ ℂ).comp vCLM.toLinearMap) (continuous_norm.comp vCLM.continuous)
  choose Cp hCp Np hpp using fun p : ℕ × ℕ ↦
    SchwartzMap.exists_seminorm_hermitePiSchwartz_le d p.1 p.2
  let N : ℕ := sv.sup Np
  let S : ℝ := ∑ p ∈ sv, Cp p
  have hS : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ (hCp p).le
  refine ⟨(Cv : ℝ) * S, N, mul_nonneg Cv.coe_nonneg hS, fun α ↦ ?_⟩
  set W : ℝ := 1 + ∑ i : Fin d, (α i : ℝ)
  have hW1 : 1 ≤ W := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]
  have hsup : (sv.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
      (SchwartzMap.hermitePiSchwartz d α) ≤ S * W ^ N :=
    Seminorm.finset_sup_apply_le (mul_nonneg hS (by positivity)) fun p hp ↦
      (hpp p α).trans <| (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hW1 (Finset.le_sup (f := Np) hp)) (hCp p).le).trans <|
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun q _ ↦ (hCp q).le) hp) (by positivity)
  have hstep := hsv (SchwartzMap.hermitePiSchwartz d α)
  change ‖v (SchwartzMap.hermitePiSchwartz d α)‖ ≤ _ at hstep
  calc ‖v (SchwartzMap.hermitePiSchwartz d α)‖
      ≤ (Cv : ℝ) * ((sv.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
          (SchwartzMap.hermitePiSchwartz d α)) := hstep
    _ ≤ (Cv : ℝ) * (S * W ^ N) := mul_le_mul_of_nonneg_left hsup Cv.coe_nonneg
    _ = ((Cv : ℝ) * S) * W ^ N := by ring

private theorem temperedDistribution_convolution_fin {d : ℕ}
    (v : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (φ g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    v (SchwartzMap.convolution (lsmul ℂ ℂ) φ g) =
      ∫ y : EuclideanSpace ℝ (Fin d), φ y * v (translateSchwartz y g) := by
  let approx : Finset (Fin d → ℕ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun s ↦
    ∑ α ∈ s, v (SchwartzMap.hermitePiSchwartz d α) • SchwartzMap.hermitePiSchwartz d α
  let vs : Finset (Fin d → ℕ) → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := fun s ↦
    SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin d)) ℂ volume (approx s)
  have hvs_eq : ∀ (s : Finset (Fin d → ℕ)) (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      vs s F = ∑ α ∈ s,
        SchwartzMap.hermiteCoeffCLM d α F * v (SchwartzMap.hermitePiSchwartz d α) := by
    intro s F
    simp only [vs, approx, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul,
      SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume),
      SchwartzMap.hermiteCoeffCLM_apply]
    simp_rw [smul_eq_mul, mul_comm (F _)]
    rw [mul_comm]
  have hvs_tendsto : ∀ F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      Tendsto (fun s ↦ vs s F) atTop (𝓝 (v F)) := by
    intro F
    have hrewrite : (fun s ↦ vs s F) = fun s ↦
        v (∑ α ∈ s, SchwartzMap.hermiteCoeffCLM d α F • SchwartzMap.hermitePiSchwartz d α) := by
      funext s
      rw [hvs_eq, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hrewrite]
    exact ((map_continuous v).tendsto F).comp (SchwartzMap.hasSum_hermite_expansion F)
  have hvs_conv : ∀ s : Finset (Fin d → ℕ),
      vs s (SchwartzMap.convolution (lsmul ℂ ℂ) φ g) =
        ∫ y : EuclideanSpace ℝ (Fin d), φ y * vs s (translateSchwartz y g) := by
    intro s
    rw [SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume)]
    have hFub_int : Integrable
        (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦ (φ y * g (x - y)) * approx s x)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) := by
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦ (φ y * g (x - y)) * approx s x)
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) :=
        (((φ.continuous.comp continuous_snd).mul
          (g.continuous.comp (continuous_fst.sub continuous_snd))).mul
          ((approx s).continuous.comp continuous_fst)).aestronglyMeasurable
      have hdom : Integrable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
          (SchwartzMap.seminorm ℂ 0 0 g * ‖approx s x‖) * ‖φ y‖)
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) :=
        (((approx s).integrable.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 g)).mul_prod
          φ.integrable.norm)
      refine hdom.mono' hmeas (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
      simp only [Function.uncurry_apply_pair, norm_mul]
      have hg : ‖g (x - y)‖ ≤ SchwartzMap.seminorm ℂ 0 0 g := by
        simpa [norm_iteratedFDeriv_zero] using g.le_seminorm ℂ 0 0 (x - y)
      calc ‖φ y‖ * ‖g (x - y)‖ * ‖approx s x‖
          ≤ ‖φ y‖ * SchwartzMap.seminorm ℂ 0 0 g * ‖approx s x‖ := by gcongr
        _ = SchwartzMap.seminorm ℂ 0 0 g * ‖approx s x‖ * ‖φ y‖ := by ring
    calc ∫ x : EuclideanSpace ℝ (Fin d),
            SchwartzMap.convolution (lsmul ℂ ℂ) φ g x • approx s x
        = ∫ x : EuclideanSpace ℝ (Fin d),
            (∫ y : EuclideanSpace ℝ (Fin d), φ y * g (x - y)) * approx s x := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            simp only [smul_eq_mul, SchwartzMap.convolution_apply, MeasureTheory.convolution_def,
              lsmul_apply]
      _ = ∫ x : EuclideanSpace ℝ (Fin d),
            ∫ y : EuclideanSpace ℝ (Fin d), (φ y * g (x - y)) * approx s x := by
            simp_rw [integral_mul_const]
      _ = ∫ y : EuclideanSpace ℝ (Fin d),
            ∫ x : EuclideanSpace ℝ (Fin d), (φ y * g (x - y)) * approx s x :=
            integral_integral_swap hFub_int
      _ = ∫ y : EuclideanSpace ℝ (Fin d), φ y * vs s (translateSchwartz y g) := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            dsimp only [vs]
            rw [SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume),
              ← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            simp only [translateSchwartz_apply, smul_eq_mul, mul_assoc]
  obtain ⟨Mv, Nv, hMv, hv_bound⟩ := exists_norm_hermitePiSchwartz_bound v
  obtain ⟨sc, Cc, hCc, hc_bound⟩ :=
    SchwartzMap.exists_pow_mul_norm_hermiteCoeffCLM_le d (Nv + 2 * d)
  have hW_sum := SchwartzMap.summable_inv_one_add_sum_pow d
  set Sinv : ℝ := ∑' α : Fin d → ℕ, ((1 + ∑ i : Fin d, (α i : ℝ)) ^ (2 * d))⁻¹
  have hvs_unif : ∀ (s : Finset (Fin d → ℕ)) (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      ‖vs s F‖ ≤ (Cc * Mv * Sinv) *
        (sc.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) F := by
    intro s F
    rw [hvs_eq]
    calc ‖∑ α ∈ s, SchwartzMap.hermiteCoeffCLM d α F * v (SchwartzMap.hermitePiSchwartz d α)‖
        ≤ ∑ α ∈ s, ‖SchwartzMap.hermiteCoeffCLM d α F *
            v (SchwartzMap.hermitePiSchwartz d α)‖ := norm_sum_le _ _
      _ ≤ ∑ α ∈ s,
            (Cc * Mv * (sc.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) F) *
              ((1 + ∑ i : Fin d, (α i : ℝ)) ^ (2 * d))⁻¹ := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          rw [norm_mul]
          set W : ℝ := 1 + ∑ i : Fin d, (α i : ℝ)
          have hWpos : 0 < W := by
            linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
              Nat.cast_nonneg (α := ℝ) (α i)]
          have hcα : ‖SchwartzMap.hermiteCoeffCLM d α F‖ ≤
              (Cc * (sc.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) F) /
                W ^ (Nv + 2 * d) := by
            rw [le_div_iff₀ (pow_pos hWpos _), mul_comm]
            exact hc_bound F α
          calc ‖SchwartzMap.hermiteCoeffCLM d α F‖ * ‖v (SchwartzMap.hermitePiSchwartz d α)‖
              ≤ ((Cc * (sc.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) F) /
                  W ^ (Nv + 2 * d)) * (Mv * W ^ Nv) :=
                mul_le_mul hcα (hv_bound α) (norm_nonneg _) (by positivity)
            _ = (Cc * Mv * (sc.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) F) *
                  (W ^ (2 * d))⁻¹ := by
                rw [pow_add]
                field_simp [(pow_pos hWpos Nv).ne', (pow_pos hWpos (2 * d)).ne']
      _ = (Cc * Mv * (sc.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) F) *
            ∑ α ∈ s, ((1 + ∑ i : Fin d, (α i : ℝ)) ^ (2 * d))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ (Cc * Mv * (sc.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) F) *
            Sinv :=
          mul_le_mul_of_nonneg_left
            (hW_sum.sum_le_tsum s fun _ _ ↦ by positivity)
            (mul_nonneg (mul_nonneg hCc hMv) (apply_nonneg _ F))
      _ = (Cc * Mv * Sinv) *
            (sc.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) F := by ring
  obtain ⟨A, K, -, htrans_bound⟩ := finset_sup_seminorm_translateSchwartz_le sc g
  have hSinv_nonneg : 0 ≤ Sinv := tsum_nonneg fun _ ↦ by positivity
  have hInt_tendsto :
      Tendsto (fun s : Finset (Fin d → ℕ) ↦
          ∫ y : EuclideanSpace ℝ (Fin d), φ y * vs s (translateSchwartz y g))
        atTop (𝓝 (∫ y : EuclideanSpace ℝ (Fin d), φ y * v (translateSchwartz y g))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (Cc * Mv * Sinv * A) * ((1 + ‖y‖) ^ K * ‖φ y‖))
      (Eventually.of_forall fun s ↦
        (φ.continuous.mul ((map_continuous (vs s)).comp
          (continuous_translateSchwartz g))).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ Eventually.of_forall fun y ↦ ?_)
      ((integrable_one_add_norm_pow_mul_norm K φ).const_mul _)
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.mul (hvs_tendsto (translateSchwartz y g)))
    rw [norm_mul]
    calc ‖φ y‖ * ‖vs s (translateSchwartz y g)‖
        ≤ ‖φ y‖ * ((Cc * Mv * Sinv) *
            (sc.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
              (translateSchwartz y g)) :=
          mul_le_mul_of_nonneg_left (hvs_unif s (translateSchwartz y g)) (norm_nonneg _)
      _ ≤ ‖φ y‖ * ((Cc * Mv * Sinv) * (A * (1 + ‖y‖) ^ K)) := by
          gcongr
          exact htrans_bound y
      _ = (Cc * Mv * Sinv * A) * ((1 + ‖y‖) ^ K * ‖φ y‖) := by ring
  have hL_tendsto :
      Tendsto (fun s : Finset (Fin d → ℕ) ↦
          ∫ y : EuclideanSpace ℝ (Fin d), φ y * vs s (translateSchwartz y g))
        atTop (𝓝 (v (SchwartzMap.convolution (lsmul ℂ ℂ) φ g))) := by
    simpa only [← hvs_conv] using hvs_tendsto (SchwartzMap.convolution (lsmul ℂ ℂ) φ g)
  exact tendsto_nhds_unique hL_tendsto hInt_tendsto

private theorem temperedDistribution_convolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : 𝓢'(E, ℂ)) (φ g : 𝓢(E, ℂ)) :
    v (SchwartzMap.convolution (lsmul ℂ ℂ) φ g) =
      ∫ y : E, φ y * v (translateSchwartz y g) := by
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (stdOrthonormalBasis ℝ E).repr
  let S : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ℂ) :=
    ContinuousLinearEquiv.ofContinuousLinearMap
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm.toContinuousLinearEquiv)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.toContinuousLinearEquiv)
      (by ext f y; simp) (by ext f x; simp)
  let v' : 𝓢'(EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ℂ) :=
    PointwiseConvergenceCLM.precomp ℂ S.symm.toContinuousLinearMap v
  have hS_apply : ∀ (f : 𝓢(E, ℂ)) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      S f z = f (L.symm z) := fun _ _ ↦ rfl
  have hS_trans : ∀ y : E, S (translateSchwartz y g) = translateSchwartz (L y) (S g) := by
    intro y; ext z
    rw [hS_apply, translateSchwartz_apply, translateSchwartz_apply, hS_apply, map_sub L.symm,
      L.symm_apply_apply]
  have hS_conv : S (SchwartzMap.convolution (lsmul ℂ ℂ) φ g) =
      SchwartzMap.convolution (lsmul ℂ ℂ) (S φ) (S g) := by
    ext z
    rw [hS_apply, SchwartzMap.convolution_apply, SchwartzMap.convolution_apply,
      MeasureTheory.convolution_def, MeasureTheory.convolution_def]
    simp only [lsmul_apply, smul_eq_mul]
    rw [← L.symm.measurePreserving.integral_comp L.symm.toHomeomorph.measurableEmbedding
      (fun y : E ↦ φ y * g (L.symm z - y))]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [hS_apply, hS_apply, map_sub L.symm]
  have hv_eq : v (SchwartzMap.convolution (lsmul ℂ ℂ) φ g) =
      v' (SchwartzMap.convolution (lsmul ℂ ℂ) (S φ) (S g)) := by
    rw [← hS_conv]
    change v (SchwartzMap.convolution (lsmul ℂ ℂ) φ g) =
      v (S.symm (S (SchwartzMap.convolution (lsmul ℂ ℂ) φ g)))
    rw [S.symm_apply_apply]
  rw [hv_eq, temperedDistribution_convolution_fin v' (S φ) (S g)]
  rw [← L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun w ↦ S φ w * v' (translateSchwartz w (S g)))]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hφy : S φ (L y) = φ y := by rw [hS_apply, L.symm_apply_apply]
  have hvy : v' (translateSchwartz (L y) (S g)) = v (translateSchwartz y g) := by
    rw [← hS_trans y]
    change v (S.symm (S (translateSchwartz y g))) = v (translateSchwartz y g)
    rw [S.symm_apply_apply]
  rw [hφy, hvy]

end ConvolutionPairing

/-! ### Topological cyclicity of symmetric time-frequency shifts -/

section TopologicalCyclicity

private theorem eq_zero_of_forall_symmTFShiftSchwartz_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F₀ : 𝓢(E, ℂ)} (hF₀ : F₀ ≠ 0) {u : 𝓢'(E, ℂ)}
    (hu : ∀ x ξ : E, u (symmTFShiftSchwartz x ξ F₀) = 0) : u = 0 := by
  have hmod : ∀ x ξ : E, u (modulateSchwartz ξ (translateSchwartz x F₀)) = 0 := by
    intro x ξ
    have hrel : symmTFShiftSchwartz x ξ F₀ =
        Complex.exp (-Real.pi * Complex.I * (⟪ξ, x⟫ : ℂ)) •
          modulateSchwartz ξ (translateSchwartz x F₀) := by
      ext t
      simp only [symmTFShiftSchwartz_apply, smul_apply, smul_eq_mul, modulateSchwartz_apply,
        translateSchwartz_apply, mul_assoc]
    have h0 := hu x ξ
    rw [hrel, map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
  have hmul : ∀ (ψ : 𝓢(E, ℂ)) (x : E),
      u (SchwartzMap.pairing (lsmul ℂ ℂ) ψ (translateSchwartz x F₀)) = 0 := by
    intro ψ x
    have hinv : SchwartzMap.pairing (lsmul ℂ ℂ) ψ (translateSchwartz x F₀) =
        𝓕⁻ (SchwartzMap.convolution (lsmul ℂ ℂ) (𝓕 ψ) (𝓕 (translateSchwartz x F₀))) := by
      rw [← SchwartzMap.fourier_pairing (lsmul ℂ ℂ) ψ (translateSchwartz x F₀),
        FourierTransform.fourierInv_fourier_eq]
    rw [hinv, ← TemperedDistribution.fourierInv_apply,
      temperedDistribution_convolution (𝓕⁻ u) (𝓕 ψ) (𝓕 (translateSchwartz x F₀))]
    have hint0 : ∀ ξ : E,
        (𝓕 ψ) ξ * (𝓕⁻ u) (translateSchwartz ξ (𝓕 (translateSchwartz x F₀))) = 0 := by
      intro ξ
      rw [← fourier_modulateSchwartz ξ (translateSchwartz x F₀),
        TemperedDistribution.fourierInv_apply, FourierTransform.fourierInv_fourier_eq,
        hmod x ξ, mul_zero]
    simp_rw [hint0]
    exact integral_zero _ _
  have hconv : ∀ (ψ φ : 𝓢(E, ℂ)),
      u (SchwartzMap.pairing (lsmul ℂ ℂ) ψ (SchwartzMap.convolution (lsmul ℂ ℂ) φ F₀)) = 0 := by
    intro ψ φ
    let v : 𝓢'(E, ℂ) := TemperedDistribution.smulLeftCLM ℂ (ψ : E → ℂ) u
    have hv_apply : ∀ h : 𝓢(E, ℂ), v h = u (SchwartzMap.pairing (lsmul ℂ ℂ) ψ h) := by
      intro h
      rw [TemperedDistribution.smulLeftCLM_apply_apply]
      congr 1
      ext t
      simp [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth]
    rw [← hv_apply, temperedDistribution_convolution v φ F₀]
    have hint0 : ∀ y : E, φ y * v (translateSchwartz y F₀) = 0 := by
      intro y
      rw [hv_apply, hmul ψ y, mul_zero]
    simp_rw [hint0]
    exact integral_zero _ _
  have hF₀_pt : ∃ t₀ : E, F₀ t₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hF₀ (SchwartzMap.ext h0)
  obtain ⟨t₀, ht₀⟩ := hF₀_pt
  rw [← Distribution.TemperedDistribution.dsupport_eq_empty_iff]
  refine Set.eq_empty_iff_forall_notMem.mpr fun z₀ hz₀ ↦ ?_
  let φ : 𝓢(E, ℂ) := conjSchwartz
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E)
      (translateSchwartz (-z₀) F₀))
  let G : 𝓢(E, ℂ) := SchwartzMap.convolution (lsmul ℂ ℂ) φ F₀
  have hGz₀ : G z₀ ≠ 0 := by
    have hval : G z₀ = ((∫ y : E, ‖F₀ (z₀ - y)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      rw [show G z₀ = ∫ y : E, φ y * F₀ (z₀ - y) by
        rw [SchwartzMap.convolution_apply, MeasureTheory.convolution_def]; simp]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hφy : φ y = starRingEnd ℂ (F₀ (z₀ - y)) := by
        simp only [φ, conjSchwartz_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
          Function.comp_apply, ContinuousLinearEquiv.neg_apply, translateSchwartz_apply,
          sub_neg_eq_add]
        rw [add_comm, ← sub_eq_add_neg]
      rw [hφy, RCLike.conj_mul, Complex.ofReal_pow]
      rfl
    rw [hval, Complex.ofReal_ne_zero]
    have hint_sq : Integrable (fun y : E ↦ ‖F₀ (z₀ - y)‖ ^ 2) (volume : Measure E) := by
      have h0 : Integrable (fun s : E ↦ ‖F₀ s‖ ^ 2) (volume : Measure E) :=
        (F₀.memLp 2 (by norm_num) volume).norm.integrable_sq
      exact (Measure.measurePreserving_sub_left volume z₀).integrable_comp_of_integrable h0
    have hpos : 0 < ∫ y : E, ‖F₀ (z₀ - y)‖ ^ 2 :=
      integral_pos_of_integrable_nonneg_ne_zero (x := z₀ - t₀)
        ((F₀.continuous.comp (continuous_const.sub continuous_id)).norm.pow 2)
        hint_sq (fun y ↦ sq_nonneg _) (by
          simp only [sub_sub_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            pow_eq_zero_iff, norm_eq_zero]
          exact ht₀)
    exact hpos.ne'
  let U : Set E := { z : E | G z ≠ 0 }
  have hU_open : IsOpen U := isOpen_ne.preimage G.continuous
  have hvan : Distribution.IsVanishingOn u U := by
    rw [TemperedDistribution.isVanishingOn_iff_toDistribution]
    intro χ hχ
    rw [TemperedDistribution.toDistribution_apply]
    let ψFun : E → ℂ := fun z ↦ (χ z : ℂ) * (G z)⁻¹
    have hψ_comp : HasCompactSupport ψFun :=
      (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
    have hψ_smooth : ContDiff ℝ ∞ ψFun := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : G z ≠ 0
      · exact (Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffAt.mul
          ((G.smooth ⊤).contDiffAt.inv hz)
      · have hz_supp : z ∉ tsupport (χ : E → ℝ) := fun hmem ↦ hz (hχ hmem)
        have hev : ψFun =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz_supp] with w hw
          have hχw : χ w = 0 := image_eq_zero_of_notMem_tsupport hw
          simp [ψFun, hχw]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    let ψ : 𝓢(E, ℂ) := hψ_comp.toSchwartzMap hψ_smooth
    have hpair : SchwartzMap.pairing (lsmul ℂ ℂ) ψ G =
        TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM χ) := by
      ext z
      simp only [SchwartzMap.pairing_apply, lsmul_apply, smul_eq_mul,
        TestFunction.toSchwartzMapCLM_apply, TestFunction.postcompCLM_apply,
        Function.comp_apply, Complex.ofRealCLM_apply]
      change ψFun z * G z = (χ z : ℂ)
      by_cases hz : G z ≠ 0
      · simp [ψFun, inv_mul_cancel_right₀ hz]
      · have hz_supp : z ∉ tsupport (χ : E → ℝ) := fun hmem ↦ hz (hχ hmem)
        have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport hz_supp
        simp [ψFun, hχz]
    rw [← hpair]
    exact hconv ψ φ
  have hdisj : Disjoint U (Distribution.dsupport u) :=
    (Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport u hU_open).1 hvan
  exact Set.disjoint_left.1 hdisj hGz₀ hz₀

private theorem dense_submodule_of_forall_temperedDistribution_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Submodule ℂ 𝓢(E, ℂ)}
    (hM : ∀ u : 𝓢'(E, ℂ), (∀ f ∈ M, u f = 0) → u = 0) :
    Dense (M : Set 𝓢(E, ℂ)) := by
  rw [Dense]
  intro g
  by_contra hg
  have hconv : Convex ℝ (M.topologicalClosure : Set 𝓢(E, ℂ)) :=
    (M.topologicalClosure.restrictScalars ℝ).convex
  have hclosed : IsClosed (M.topologicalClosure : Set 𝓢(E, ℂ)) :=
    M.isClosed_topologicalClosure
  have hg' : g ∉ (M.topologicalClosure : Set 𝓢(E, ℂ)) := hg
  obtain ⟨ℓ, t, hlt, hgt⟩ :=
    RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) hconv hclosed hg'
  have ht0 : t < 0 := by
    have h0 := hgt 0 (M.topologicalClosure.zero_mem)
    simpa using h0
  have hℓ_zero : ∀ b ∈ (M.topologicalClosure : Set 𝓢(E, ℂ)), ℓ b = 0 := by
    intro b hb
    by_contra hℓb
    let c : ℂ := ((t - 1 : ℝ) : ℂ) * (ℓ b)⁻¹
    have hcb : c • b ∈ (M.topologicalClosure : Set 𝓢(E, ℂ)) :=
      M.topologicalClosure.smul_mem c hb
    have hlt' := hgt (c • b) hcb
    rw [map_smul, smul_eq_mul, show c * ℓ b = ((t - 1 : ℝ) : ℂ) from
      inv_mul_cancel_right₀ hℓb _, RCLike.re_to_complex, Complex.ofReal_re] at hlt'
    linarith
  let u : 𝓢'(E, ℂ) := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ ℓ
  have hu0 : u = 0 := hM u fun f hf ↦ hℓ_zero f (subset_closure hf)
  have hℓg : ℓ g = 0 := DFunLike.congr_fun hu0 g
  rw [hℓg, map_zero] at hlt
  linarith

/-- **Topological cyclicity in Schwartz space**: for every nonzero Schwartz function `F₀`, the
`ℂ`-linear span of its symmetric time-frequency shifts `{ tfShiftSchwartz z F₀ }` is dense in
`𝓢(EuclideanSpace ℝ ι, ℂ)`. -/
theorem dense_span_tfShiftSchwartz {ι : Type*} [Fintype ι]
    {F₀ : 𝓢(EuclideanSpace ℝ ι, ℂ)} (hF₀ : F₀ ≠ 0) :
    Dense (Submodule.span ℂ
      (Set.range fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ tfShiftSchwartz z F₀) :
      Set 𝓢(EuclideanSpace ℝ ι, ℂ)) := by
  refine dense_submodule_of_forall_temperedDistribution_eq_zero fun u hu ↦ ?_
  refine eq_zero_of_forall_symmTFShiftSchwartz_eq_zero hF₀ fun x ξ ↦ ?_
  rw [← tfShiftSchwartz_phaseSpaceMk]
  exact hu _ (Submodule.subset_span ⟨phaseSpaceMk x ξ, rfl⟩)

/-- **Topological cyclicity in `L²`**: for every nonzero Schwartz function `F₀`, the `ℂ`-linear
span of the `L²` embeddings `{ (tfShiftSchwartz z F₀).toLp 2 }` is norm-dense in
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))`. -/
theorem dense_span_tfShiftLp {ι : Type*} [Fintype ι]
    {F₀ : 𝓢(EuclideanSpace ℝ ι, ℂ)} (hF₀ : F₀ ≠ 0) :
    Dense (Submodule.span ℂ
      (Set.range fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ (tfShiftSchwartz z F₀).toLp 2) :
      Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)))) := by
  let ιLp := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))
  have hdenseRange : DenseRange ιLp :=
    SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ ι) (F := ℂ) (μ := volume)
      (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have himage : Dense (ιLp '' (Submodule.span ℂ
      (Set.range fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ tfShiftSchwartz z F₀) :
      Set 𝓢(EuclideanSpace ℝ ι, ℂ))) :=
    hdenseRange.dense_image ιLp.continuous (dense_span_tfShiftSchwartz hF₀)
  refine himage.mono ?_
  rintro _ ⟨H, hH, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hH
  rintro _ ⟨z, rfl⟩
  exact Submodule.subset_span ⟨z, rfl⟩

/-- Any continuous `ℂ`-linear map out of `𝓢(EuclideanSpace ℝ ι, ℂ)` into a Hausdorff space that
vanishes on the symmetric time-frequency shift orbit of a single nonzero Schwartz function is
identically zero. -/
theorem continuousLinearMap_eq_zero_of_apply_tfShiftSchwartz_eq_zero {ι G : Type*} [Fintype ι]
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] [T2Space G]
    {T : 𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] G} {F₀ : 𝓢(EuclideanSpace ℝ ι, ℂ)} (hF₀ : F₀ ≠ 0)
    (hT : ∀ z : EuclideanSpace ℝ (ι ⊕ ι), T (tfShiftSchwartz z F₀) = 0) :
    T = 0 :=
  ContinuousLinearMap.ext_on (dense_span_tfShiftSchwartz hF₀) fun _ hH ↦ by
    rcases hH with ⟨z, rfl⟩
    exact hT z

end TopologicalCyclicity

/-! ### Absence of nonzero integrable eigendistributions -/

section IntegrableEigendistributions

private theorem measure_modulateChar_eq_const_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ξ : E} (hξ : ξ ≠ 0) (c : ℂ) :
    (volume : Measure E) { t : E | modulateChar ξ t = c } = 0 := by
  by_cases hne : ∃ t₀ : E, modulateChar ξ t₀ = c
  · obtain ⟨t₀, ht₀⟩ := hne
    have hset : { t : E | modulateChar ξ t = c } =
        ⋃ k : ℤ, { t : E | ⟪ξ, t⟫ = ⟪ξ, t₀⟫ + (k : ℝ) } := by
      ext t
      simp only [Set.mem_ofPred_eq, mem_iUnion]
      rw [← ht₀]
      constructor
      · intro heq
        have h1 : modulateChar ξ (t - t₀) = 1 := by
          rw [modulateChar_sub_right, heq, mul_inv_cancel₀]
          rw [modulateChar_def]
          exact Complex.exp_ne_zero _
        rw [modulateChar_def, Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        refine ⟨k, ?_⟩
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hk' : (⟪ξ, t - t₀⟫ : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi (by
          rw [hk]; ring)
        have hreal : ⟪ξ, t - t₀⟫ = (k : ℝ) := by
          exact_mod_cast hk'
        rw [inner_sub_right] at hreal
        linarith
      · rintro ⟨k, hk⟩
        have h1 : modulateChar ξ (t - t₀) = 1 := by
          rw [modulateChar_def, inner_sub_right, show ⟪ξ, t⟫ - ⟪ξ, t₀⟫ = (k : ℝ) by linarith,
            Complex.exp_eq_one_iff]
          exact ⟨k, by push_cast; ring⟩
        have hsub := modulateChar_sub_right ξ t t₀
        rw [h1] at hsub
        have hne0 : modulateChar ξ t₀ ≠ 0 := by rw [modulateChar_def]; exact Complex.exp_ne_zero _
        have := congrArg (· * modulateChar ξ t₀) hsub.symm
        simpa [inv_mul_cancel_right₀ hne0] using this
    rw [hset]
    refine measure_iUnion_null fun k ↦ ?_
    let s : E := ((⟪ξ, t₀⟫ + (k : ℝ)) / ‖ξ‖ ^ 2) • ξ
    have hs : ⟪ξ, s⟫ = ⟪ξ, t₀⟫ + (k : ℝ) := by
      simp only [s, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))
    let K : Submodule ℝ E := LinearMap.ker (innerSL ℝ ξ).toLinearMap
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      have hmem : ξ ∈ K := by rw [htop]; trivial
      change ⟪ξ, ξ⟫ = 0 at hmem
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hmem
      exact hξ hmem
    have hpre : { t : E | ⟪ξ, t⟫ = ⟪ξ, t₀⟫ + (k : ℝ) } =
        (fun t : E ↦ t + (-s)) ⁻¹' (K : Set E) := by
      ext t
      simp only [Set.mem_ofPred_eq, mem_preimage, SetLike.mem_coe, K, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, ← sub_eq_add_neg, inner_sub_right,
        hs, sub_eq_zero]
    rw [hpre, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume K hK_ne_top
  · have hempty : { t : E | modulateChar ξ t = c } = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun ht ↦ hne ⟨t, ht⟩
    rw [hempty, measure_empty]

private theorem eq_zero_and_eq_one_of_symmTFShiftTempered_eq_smul_of_lp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {f : Lp ℂ p (volume : Measure E)} (hf : f ≠ 0) {x ξ : E} {c : ℂ}
    (h : symmTFShiftTempered x ξ (f : 𝓢'(E, ℂ)) = c • (f : 𝓢'(E, ℂ))) :
    (x = 0 ∧ ξ = 0) ∧ c = 1 := by
  have hlp : symmTFShiftLp p x ξ f = c • f := by
    refine LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    change ((symmTFShiftLp p x ξ f : Lp ℂ p volume) : 𝓢'(E, ℂ)) =
      ((c • f : Lp ℂ p volume) : 𝓢'(E, ℂ))
    rw [toTemperedDistribution_symmTFShiftLp, Lp.toTemperedDistribution_smul, h]
  have hc_norm : ‖c‖ = 1 := by
    have hn : ‖symmTFShiftLp p x ξ f‖ = ‖c • f‖ := congrArg norm hlp
    rw [LinearIsometryEquiv.norm_map, norm_smul] at hn
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hf) (by linarith)
  have hnorm_shift : (fun t : E ↦ ‖f (t - x)‖) =ᵐ[volume] fun t : E ↦ ‖f t‖ := by
    filter_upwards [coeFn_symmTFShiftLp p x ξ f, Lp.coeFn_smul c f,
      Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ p volume ↦ (g : E → ℂ)) hlp)]
      with t h1 h2 h3
    have ht : Complex.exp (-Real.pi * Complex.I * (⟪ξ, x⟫ : ℂ)) * modulateChar ξ t * f (t - x) =
        c * f t := by
      calc Complex.exp (-Real.pi * Complex.I * (⟪ξ, x⟫ : ℂ)) * modulateChar ξ t * f (t - x)
          = symmTFShiftLp p x ξ f t := h1.symm
        _ = (c • f) t := h3
        _ = c * f t := h2
    have hnt := congrArg norm ht
    have hphase : ‖Complex.exp (-Real.pi * Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := by
      rw [show -Real.pi * Complex.I * (⟪ξ, x⟫ : ℂ) =
        ((-Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [norm_mul, hphase, norm_modulateChar, one_mul, hc_norm] at hnt
    exact hnt
  have hnorm_iter : ∀ k : ℕ, (fun t : E ↦ ‖f (t - k • x)‖) =ᵐ[volume] fun t : E ↦ ‖f t‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcomp := (measurePreserving_sub_right (volume : Measure E) x).quasiMeasurePreserving
        |>.ae_eq_comp ih
      filter_upwards [hcomp, hnorm_shift] with t h1 h2
      simp only [Function.comp_apply] at h1
      rw [show t - (k + 1) • x = t - x - k • x by rw [succ_nsmul', sub_add_eq_sub_sub]]
      exact h1.trans h2
  have hx : x = 0 := by
    by_contra hx0
    have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp.out).ne'
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    let g : E → ℝ≥0∞ := fun t ↦ ‖f t‖ₑ ^ p.toReal
    have hg_meas : AEMeasurable g volume := (Lp.aestronglyMeasurable f).eNorm.pow_const p.toReal
    set I : ℝ≥0∞ := ∫⁻ t : E, g t ∂volume
    have hI_eq : I = eLpNorm (f : E → ℂ) p volume ^ p.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable f),
        ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    have hI_ne_zero : I ≠ 0 := by
      rw [hI_eq]
      refine (ENNReal.rpow_pos ?_ (Lp.eLpNorm_lt_top f).ne).ne'
      exact pos_iff_ne_zero.mpr fun h0 ↦ hf <| Lp.ext <|
        ((eLpNorm_eq_zero_iff hp0).mp h0).trans (Lp.coeFn_zero ℂ p volume).symm
    have hI_ne_top : I ≠ ⊤ := by
      rw [hI_eq]
      exact ENNReal.rpow_ne_top_of_nonneg hq_pos.le (Lp.eLpNorm_lt_top f).ne
    have hsup : ⨆ n : ℕ, ∫⁻ t in Metric.ball (0 : E) (n : ℝ), g t ∂volume = I := by
      have hmono : Monotone fun n : ℕ ↦ (Metric.ball (0 : E) (n : ℝ)).indicator g := by
        intro m n hmn t
        exact Set.indicator_le_indicator_of_subset
          (Metric.ball_subset_ball (Nat.cast_le.mpr hmn)) (fun _ ↦ zero_le) t
      have hpoint : ∀ t : E, (⨆ n : ℕ, (Metric.ball (0 : E) (n : ℝ)).indicator g t) = g t := by
        intro t
        obtain ⟨n, hn⟩ := exists_nat_gt ‖t‖
        refine le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ _ t) ?_
        refine le_iSup_of_le n ?_
        rw [Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hn)]
      have hstep := lintegral_iSup' (fun n ↦ hg_meas.indicator measurableSet_ball)
        (Eventually.of_forall fun t ↦ fun m n hmn ↦ hmono hmn t)
      simp_rw [lintegral_indicator measurableSet_ball, hpoint] at hstep
      exact hstep.symm
    have hhalf_lt : I / 2 < ⨆ n : ℕ, ∫⁻ t in Metric.ball (0 : E) (n : ℝ), g t ∂volume := by
      rw [hsup]
      exact ENNReal.half_lt_self hI_ne_zero hI_ne_top
    rw [lt_iSup_iff] at hhalf_lt
    obtain ⟨n, hn⟩ := hhalf_lt
    obtain ⟨k, hk⟩ := exists_nat_gt ((2 * (n : ℝ)) / ‖x‖)
    have hkx : 2 * (n : ℝ) < (k : ℝ) * ‖x‖ := (div_lt_iff₀ (norm_pos_iff.mpr hx0)).mp hk
    have hdisj : Disjoint (Metric.ball (0 : E) (n : ℝ)) (Metric.ball (k • x) (n : ℝ)) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at ht1 ht2
      have htri : ‖k • x‖ ≤ ‖t‖ + ‖t - k • x‖ := by
        have hsub := norm_sub_le t (t - k • x)
        rwa [sub_sub_cancel] at hsub
      have hkx_norm : ‖k • x‖ = (k : ℝ) * ‖x‖ := by
        rw [← Nat.cast_smul_eq_nsmul ℝ k x, norm_smul, Real.norm_natCast]
      linarith
    have hshift_int : ∫⁻ t in Metric.ball (k • x) (n : ℝ), g t ∂volume =
        ∫⁻ t in Metric.ball (0 : E) (n : ℝ), g t ∂volume := by
      have hcongr : ∫⁻ t in Metric.ball (k • x) (n : ℝ), g t ∂volume =
          ∫⁻ t in Metric.ball (k • x) (n : ℝ), g (t - k • x) ∂volume :=
        setLIntegral_congr_fun_ae measurableSet_ball ((hnorm_iter k).mono fun t ht _ ↦ by
          dsimp only [g] at ht ⊢
          rw [← ofReal_norm, ← ofReal_norm, ht])
      rw [hcongr]
      have hpre : Metric.ball (k • x) (n : ℝ) =
          (fun t : E ↦ t - k • x) ⁻¹' Metric.ball (0 : E) (n : ℝ) := by
        ext t
        simp [Metric.mem_ball, dist_eq_norm]
      rw [hpre]
      exact (measurePreserving_sub_right (volume : Measure E) (k • x))
        |>.setLIntegral_comp_preimage_emb
          (measurableEmbedding_subRight (k • x)) g (Metric.ball (0 : E) (n : ℝ))
    have hsum_le : (∫⁻ t in Metric.ball (0 : E) (n : ℝ), g t ∂volume) +
        (∫⁻ t in Metric.ball (k • x) (n : ℝ), g t ∂volume) ≤ I := by
      rw [← lintegral_union measurableSet_ball hdisj]
      exact setLIntegral_le_lintegral _ g
    rw [hshift_int] at hsum_le
    have hlt_I : I < (∫⁻ t in Metric.ball (0 : E) (n : ℝ), g t ∂volume) +
        (∫⁻ t in Metric.ball (0 : E) (n : ℝ), g t ∂volume) := by
      calc I = I / 2 + I / 2 := (ENNReal.add_halves I).symm
        _ < (∫⁻ t in Metric.ball (0 : E) (n : ℝ), g t ∂volume) +
            (∫⁻ t in Metric.ball (0 : E) (n : ℝ), g t ∂volume) := ENNReal.add_lt_add hn hn
    exact (hlt_I.trans_le hsum_le).false
  subst hx
  have hξ : ξ = 0 := by
    by_contra hξ0
    have hmod_ae : ∀ᵐ t : E ∂volume, modulateChar ξ t * f t = c * f t := by
      filter_upwards [coeFn_symmTFShiftLp p (0 : E) ξ f, Lp.coeFn_smul c f,
        Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ p volume ↦ (g : E → ℂ)) hlp)]
        with t h1 h2 h3
      have h1' : symmTFShiftLp p (0 : E) ξ f t = modulateChar ξ t * f t := by
        simpa using h1
      calc modulateChar ξ t * f t = symmTFShiftLp p (0 : E) ξ f t := h1'.symm
        _ = (c • f) t := h3
        _ = c * f t := h2
    have hne_ae : ∀ᵐ t : E ∂volume, modulateChar ξ t ≠ c := by
      rw [ae_iff]
      simpa only [Classical.not_not] using measure_modulateChar_eq_const_eq_zero hξ0 c
    have hf0 : f = 0 := Lp.ext <| by
      filter_upwards [hmod_ae, hne_ae, Lp.coeFn_zero ℂ p (volume : Measure E)] with t h1 h2 h3
      have hsub : (modulateChar ξ t - c) * f t = 0 := by rw [sub_mul, sub_eq_zero]; exact h1
      have hft : f t = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h2)
      rw [hft, h3]; rfl
    exact hf hf0
  subst hξ
  rw [symmTFShiftLp_zero] at hlp
  have hc1 : c = 1 := by
    have hsub : (c - 1) • f = 0 := by rw [sub_smul, one_smul, ← hlp, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hf)
  exact ⟨⟨rfl, rfl⟩, hc1⟩

/-- **Absence of nonzero integrable eigendistributions**: for `1 ≤ p < ∞` and nonzero `f ∈ Lᵖ`,
if `tfShiftTempered z (f : 𝓢') = c • (f : 𝓢')`, then `z = 0` and `c = 1`. -/
theorem eq_zero_and_eq_one_of_tfShiftTempered_eq_smul_of_lp {ι : Type*} [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))} (hf : f ≠ 0)
    {z : EuclideanSpace ℝ (ι ⊕ ι)} {c : ℂ}
    (h : tfShiftTempered z (f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) =
      c • (f : 𝓢'(EuclideanSpace ℝ ι, ℂ))) :
    z = 0 ∧ c = 1 := by
  rw [tfShiftTempered_def] at h
  obtain ⟨⟨hx, hξ⟩, hc⟩ := eq_zero_and_eq_one_of_symmTFShiftTempered_eq_smul_of_lp hp_top hf h
  exact ⟨by rw [← phaseSpaceMk_pos_freq z, hx, hξ, phaseSpaceMk_zero], hc⟩

end IntegrableEigendistributions

/-! ### Distributional Schur lemma and projective uniqueness of unitary intertwiners -/

section DistributionalSchur

private def shearProdCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) ≃L[ℝ] (E × E) where
  toLinearEquiv :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun p ↦ (p.1 - p.2, p.2)
      left_inv := fun ⟨u, v⟩ ↦ by simp
      right_inv := fun ⟨s, t⟩ ↦ by simp
      map_add' := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ by ext <;> simp [add_add_add_comm]
      map_smul' := fun c ⟨u, v⟩ ↦ by ext <;> simp [smul_add] }
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd

private def shearCLE (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).trans
    ((shearProdCLE (EuclideanSpace ℝ ι)).trans
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).symm)

private theorem sumEquivProd_shearCLE {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι) (shearCLE ι z) =
      ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι) z).1 +
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι) z).2,
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι) z).2) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)
  change e (e.symm (shearProdCLE (EuclideanSpace ℝ ι) (e z))) = ((e z).1 + (e z).2, (e z).2)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem sumEquivProd_shearCLE_symm {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℝ (ι ⊕ ι)) :
    EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι) ((shearCLE ι).symm w) =
      ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι) w).1 -
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι) w).2,
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι) w).2) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)
  change e (e.symm ((shearProdCLE (EuclideanSpace ℝ ι)).symm (e w))) = ((e w).1 - (e w).2, (e w).2)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem exists_schwartz_integral_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ χ : 𝓢(E, ℂ), ∫ v : E, χ v = 1 := by
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)
  have hint_pos : 0 < ∫ v : E, Real.exp (-‖v‖ ^ 2) := by
    have hcont : Continuous fun v : E ↦ Real.exp (-‖v‖ ^ 2) :=
      Real.continuous_exp.comp (continuous_norm.pow 2).neg
    have hint : Integrable (fun v : E ↦ Real.exp (-‖v‖ ^ 2)) (volume : Measure E) := by
      have hre : (fun v : E ↦ Real.exp (-‖v‖ ^ 2)) = fun v : E ↦ (g v).re := by
        ext v
        simp only [g, SchwartzMap.gaussian_apply, neg_mul, one_mul, ← Complex.ofReal_pow,
          ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
      rw [hre]
      exact Complex.reCLM.integrable_comp g.integrable
    exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E)) hcont hint
      (fun v ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'
  have hg_int : ∫ v : E, g v = ((∫ v : E, Real.exp (-‖v‖ ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    simp [g, SchwartzMap.gaussian_apply, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp]
  have hg_ne : ∫ v : E, g v ≠ 0 := by
    rw [hg_int, Complex.ofReal_ne_zero]
    exact hint_pos.ne'
  refine ⟨(∫ v : E, g v)⁻¹ • g, ?_⟩
  simp only [smul_apply, smul_eq_mul, integral_const_mul]
  exact inv_mul_cancel₀ hg_ne

private theorem gaussian_toLp_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)).toLp 2 (volume : Measure E) ≠
      0 := by
  intro h0
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)
  have hae : (g : E → ℂ) =ᵐ[volume] (0 : E → ℂ) := by
    filter_upwards [g.coeFn_toLp (p := 2) (by norm_num) volume,
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 volume ↦ (f : E → ℂ)) h0),
      Lp.coeFn_zero ℂ 2 (volume : Measure E)] with t h1 h2 h3
    rw [← h1, h2, h3]
  have heq := Measure.eq_of_ae_eq hae g.continuous continuous_const
  have hval := congrFun heq 0
  simp [g] at hval

private theorem kernel_diag_translate_and_antidiag_modulate {ι : Type*} [Fintype ι]
    {T₀ : 𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι, ℂ)}
    (hT₀ : ∀ (z : EuclideanSpace ℝ (ι ⊕ ι)) (F : 𝓢(EuclideanSpace ℝ ι, ℂ)),
      T₀ (tfShiftSchwartz z F) = tfShiftTempered z (T₀ F)) :
    let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)
    let K := schwartzKernelEquiv ι ι T₀
    (∀ (x : EuclideanSpace ℝ ι) (Φ : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ)),
      K (translateSchwartz (e.symm (x, x)) Φ) = K Φ) ∧
    (∀ (ξ : EuclideanSpace ℝ ι) (Φ : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ)),
      K (modulateSchwartz (e.symm (ξ, -ξ)) Φ) = K Φ) := by
  let E := EuclideanSpace ℝ ι
  let E₂ := EuclideanSpace ℝ (ι ⊕ ι)
  let e : E₂ ≃L[ℝ] E × E := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)
  have hT_trans : ∀ (x : E) (f : 𝓢(E, ℂ)),
      T₀ (translateSchwartz x f) = translateTempered x (T₀ f) := by
    intro x f
    have h1 := hT₀ (phaseSpaceMk x 0) f
    have hL : tfShiftSchwartz (phaseSpaceMk x 0) f = translateSchwartz x f := by
      ext t; simp [translateSchwartz_apply]
    have hR : tfShiftTempered (phaseSpaceMk x 0) (T₀ f) = translateTempered x (T₀ f) := by
      ext φ
      rw [tfShiftTempered_apply, translateTempered_apply]
      congr 1; ext t; simp [symmTFShiftSchwartz_apply]
    rwa [hL, hR] at h1
  have hT_mod : ∀ (ξ : E) (f : 𝓢(E, ℂ)),
      T₀ (modulateSchwartz ξ f) = modulateTempered ξ (T₀ f) := by
    intro ξ f
    have h1 := hT₀ (phaseSpaceMk 0 ξ) f
    have hL : tfShiftSchwartz (phaseSpaceMk 0 ξ) f = modulateSchwartz ξ f := by
      ext t; simp [modulateSchwartz_apply]
    have hR : tfShiftTempered (phaseSpaceMk 0 ξ) (T₀ f) = modulateTempered ξ (T₀ f) := by
      ext φ
      rw [tfShiftTempered_apply, modulateTempered_apply]
      congr 1; ext t; simp [symmTFShiftSchwartz_apply]
    rwa [hL, hR] at h1
  let K : 𝓢'(E₂, ℂ) := schwartzKernelEquiv ι ι T₀
  have hsumTensor_coord : ∀ (f g : 𝓢(E, ℂ)) (z : E₂),
      sumTensor f g z = f (e z).1 * g (e z).2 :=
    fun f g z ↦ sumTensor_apply_sumEquivProd f g z
  refine ⟨fun x ↦ ?_, fun ξ ↦ ?_⟩
  · let Kx : 𝓢'(E₂, ℂ) := PointwiseConvergenceCLM.precomp ℂ
      (translateSchwartz (e.symm (x, x))).toContinuousLinearMap K
    have hKx : Kx = K := temperedDistribution_ext_sumTensor fun f g ↦ by
      have hts : translateSchwartz (e.symm (x, x)) (sumTensor f g) =
          sumTensor (translateSchwartz x f) (translateSchwartz x g) := by
        ext w
        rw [translateSchwartz_apply, hsumTensor_coord, hsumTensor_coord,
          translateSchwartz_apply, translateSchwartz_apply, map_sub,
          ContinuousLinearEquiv.apply_symm_apply]
        rfl
      change K (translateSchwartz (e.symm (x, x)) (sumTensor f g)) = K (sumTensor f g)
      rw [hts, schwartzKernelEquiv_apply, schwartzKernelEquiv_apply, hT_trans,
        translateTempered_apply, ← translateSchwartz_add, neg_add_cancel, translateSchwartz_zero]
    exact fun Φ ↦ DFunLike.congr_fun hKx Φ
  · let Kξ : 𝓢'(E₂, ℂ) := PointwiseConvergenceCLM.precomp ℂ
      (modulateSchwartz (e.symm (ξ, -ξ))).toContinuousLinearMap K
    have hKξ : Kξ = K := temperedDistribution_ext_sumTensor fun f g ↦ by
      have hms : modulateSchwartz (e.symm (ξ, -ξ)) (sumTensor f g) =
          sumTensor (modulateSchwartz ξ f) (modulateSchwartz (-ξ) g) := by
        ext w
        rw [modulateSchwartz_apply, hsumTensor_coord, hsumTensor_coord,
          modulateSchwartz_apply, modulateSchwartz_apply, modulateChar_def, modulateChar_def,
          modulateChar_def]
        have hinner : ⟪e.symm (ξ, -ξ), w⟫ = ⟪ξ, (e w).1⟫ + ⟪-ξ, (e w).2⟫ := by
          rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
          rfl
        rw [hinner, Complex.ofReal_add, mul_add, Complex.exp_add]
        ring
      change K (modulateSchwartz (e.symm (ξ, -ξ)) (sumTensor f g)) = K (sumTensor f g)
      rw [hms, schwartzKernelEquiv_apply, schwartzKernelEquiv_apply, hT_mod,
        modulateTempered_apply, ← modulateSchwartz_add, add_neg_cancel, modulateSchwartz_zero]
    exact fun Φ ↦ DFunLike.congr_fun hKξ Φ

private theorem shearPullback_invariance {ι : Type*} [Fintype ι]
    {K : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hK_trans : ∀ (x : EuclideanSpace ℝ ι) (Φ : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ)),
      K (translateSchwartz
        ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).symm (x, x)) Φ) = K Φ)
    (hK_mod : ∀ (ξ : EuclideanSpace ℝ ι) (Φ : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ)),
      K (modulateSchwartz
        ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).symm (ξ, -ξ)) Φ) = K Φ) :
    let Ktilde := PointwiseConvergenceCLM.precomp ℂ
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearCLE ι).symm) K
    (∀ (φ₁ φ₂ : 𝓢(EuclideanSpace ℝ ι, ℂ)) (x : EuclideanSpace ℝ ι),
      Ktilde (sumTensor φ₁ (SchwartzMap.compSubConstCLM ℂ (-x) φ₂)) =
        Ktilde (sumTensor φ₁ φ₂)) ∧
    (∀ (φ₁ φ₂ : 𝓢(EuclideanSpace ℝ ι, ℂ)) (ξ : EuclideanSpace ℝ ι),
      Ktilde (sumTensor (modulateSchwartz ξ φ₁) φ₂) = Ktilde (sumTensor φ₁ φ₂)) := by
  let E := EuclideanSpace ℝ ι
  let E₂ := EuclideanSpace ℝ (ι ⊕ ι)
  let e : E₂ ≃L[ℝ] E × E := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)
  let Sinv : 𝓢(E₂, ℂ) →L[ℂ] 𝓢(E₂, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearCLE ι).symm
  have hsumTensor_coord : ∀ (f g : 𝓢(E, ℂ)) (z : E₂),
      sumTensor f g z = f (e z).1 * g (e z).2 :=
    fun f g z ↦ sumTensor_apply_sumEquivProd f g z
  refine ⟨fun φ₁ φ₂ x ↦ ?_, fun φ₁ φ₂ ξ ↦ ?_⟩
  · have hcomm : Sinv (sumTensor φ₁ (SchwartzMap.compSubConstCLM ℂ (-x) φ₂)) =
        translateSchwartz (e.symm (-x, -x)) (Sinv (sumTensor φ₁ φ₂)) := by
      ext w
      have hL : Sinv (sumTensor φ₁ (SchwartzMap.compSubConstCLM ℂ (-x) φ₂)) w =
          φ₁ ((e ((shearCLE ι).symm w)).1) *
            φ₂ ((e ((shearCLE ι).symm w)).2 - (-x)) := by
        change sumTensor φ₁ (SchwartzMap.compSubConstCLM ℂ (-x) φ₂) ((shearCLE ι).symm w) = _
        rw [hsumTensor_coord, SchwartzMap.compSubConstCLM_apply]
      have hR : translateSchwartz (e.symm (-x, -x)) (Sinv (sumTensor φ₁ φ₂)) w =
          φ₁ ((e ((shearCLE ι).symm (w - e.symm (-x, -x)))).1) *
            φ₂ ((e ((shearCLE ι).symm (w - e.symm (-x, -x)))).2) := by
        rw [translateSchwartz_apply]
        change sumTensor φ₁ φ₂ ((shearCLE ι).symm (w - e.symm (-x, -x))) = _
        rw [hsumTensor_coord]
      have hs1 : e ((shearCLE ι).symm w) = ((e w).1 - (e w).2, (e w).2) :=
        sumEquivProd_shearCLE_symm w
      have hs2 : e ((shearCLE ι).symm (w - e.symm (-x, -x))) =
          ((e w).1 - (e w).2, (e w).2 + x) := by
        rw [show e ((shearCLE ι).symm (w - e.symm (-x, -x))) =
            ((e (w - e.symm (-x, -x))).1 - (e (w - e.symm (-x, -x))).2,
              (e (w - e.symm (-x, -x))).2) from sumEquivProd_shearCLE_symm _,
          map_sub e, ContinuousLinearEquiv.apply_symm_apply]
        simp only [Prod.fst_sub, Prod.snd_sub, sub_neg_eq_add, add_sub_add_right_eq_sub]
      rw [hL, hR, hs1, hs2, sub_neg_eq_add]
    change K (Sinv (sumTensor φ₁ (SchwartzMap.compSubConstCLM ℂ (-x) φ₂))) =
      K (Sinv (sumTensor φ₁ φ₂))
    rw [hcomm, hK_trans]
  · have hcomm : Sinv (sumTensor (modulateSchwartz ξ φ₁) φ₂) =
        modulateSchwartz (e.symm (ξ, -ξ)) (Sinv (sumTensor φ₁ φ₂)) := by
      ext w
      have hL : Sinv (sumTensor (modulateSchwartz ξ φ₁) φ₂) w =
          modulateChar ξ ((e ((shearCLE ι).symm w)).1) *
            φ₁ ((e ((shearCLE ι).symm w)).1) *
            φ₂ ((e ((shearCLE ι).symm w)).2) := by
        change sumTensor (modulateSchwartz ξ φ₁) φ₂ ((shearCLE ι).symm w) = _
        rw [hsumTensor_coord, modulateSchwartz_apply]
      have hR : modulateSchwartz (e.symm (ξ, -ξ)) (Sinv (sumTensor φ₁ φ₂)) w =
          modulateChar (e.symm (ξ, -ξ)) w *
            (φ₁ ((e ((shearCLE ι).symm w)).1) *
              φ₂ ((e ((shearCLE ι).symm w)).2)) := by
        rw [modulateSchwartz_apply]
        congr 1
        change sumTensor φ₁ φ₂ ((shearCLE ι).symm w) = _
        rw [hsumTensor_coord]
      have hs1 : e ((shearCLE ι).symm w) = ((e w).1 - (e w).2, (e w).2) :=
        sumEquivProd_shearCLE_symm w
      rw [hL, hR, hs1, mul_assoc]
      congr 1
      rw [modulateChar_def, modulateChar_def]
      congr 2
      have hinner : ⟪e.symm (ξ, -ξ), w⟫ = ⟪ξ, (e w).1 - (e w).2⟫ := by
        rw [inner_sub_right, sub_eq_add_neg, ← inner_neg_left,
          PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
        rfl
      rw [hinner]
    change K (Sinv (sumTensor (modulateSchwartz ξ φ₁) φ₂)) = K (Sinv (sumTensor φ₁ φ₂))
    rw [hcomm, hK_mod]

private theorem exists_delta_mul_integral_of_sep_invariance {ι : Type*} [Fintype ι]
    (Ktilde : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ))
    (hKtilde_trans : ∀ (φ₁ φ₂ : 𝓢(EuclideanSpace ℝ ι, ℂ)) (x : EuclideanSpace ℝ ι),
      Ktilde (sumTensor φ₁ (SchwartzMap.compSubConstCLM ℂ (-x) φ₂)) =
        Ktilde (sumTensor φ₁ φ₂))
    (hKtilde_mod : ∀ (φ₁ φ₂ : 𝓢(EuclideanSpace ℝ ι, ℂ)) (ξ : EuclideanSpace ℝ ι),
      Ktilde (sumTensor (modulateSchwartz ξ φ₁) φ₂) = Ktilde (sumTensor φ₁ φ₂)) :
    ∃ a : ℂ, ∀ φ₁ φ₂ : 𝓢(EuclideanSpace ℝ ι, ℂ),
      Ktilde (sumTensor φ₁ φ₂) = a * φ₁ 0 * ∫ v : EuclideanSpace ℝ ι, φ₂ v := by
  let E := EuclideanSpace ℝ ι
  obtain ⟨χ, hχ⟩ := exists_schwartz_integral_eq_one (E := E)
  let L : 𝓢'(E, ℂ) := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ
    ⟨{ toFun := fun φ₁ ↦ Ktilde (sumTensor φ₁ χ)
       map_add' := fun f₁ f₂ ↦ by rw [sumTensor_add_left, map_add]
       map_smul' := fun c f ↦ by rw [sumTensor_smul_left, map_smul]; rfl },
     (map_continuous Ktilde).comp (continuous_sumTensor_left χ)⟩
  have hKtilde_sep : ∀ φ₁ φ₂ : 𝓢(E, ℂ),
      Ktilde (sumTensor φ₁ φ₂) = L φ₁ * ∫ v : E, φ₂ v := by
    intro φ₁
    let uφ₁ : 𝓢'(E, ℂ) := (schwartzKernelEquiv ι ι).symm Ktilde φ₁
    have huφ₁_apply : ∀ φ₂ : 𝓢(E, ℂ), uφ₁ φ₂ = Ktilde (sumTensor φ₁ φ₂) :=
      fun φ₂ ↦ schwartzKernelEquiv_symm_apply Ktilde φ₁ φ₂
    obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_volume_of_translate_invariant uφ₁ fun x φ₂ ↦ by
      rw [huφ₁_apply, huφ₁_apply]
      exact hKtilde_trans φ₁ φ₂ x
    have hc_eq : c = L φ₁ := by
      have h1 := DFunLike.congr_fun hc χ
      rw [huφ₁_apply, smul_apply, Measure.toTemperedDistribution_apply (μ := (volume : Measure E)),
        hχ, smul_eq_mul, mul_one] at h1
      exact h1.symm
    intro φ₂
    have h2 := DFunLike.congr_fun hc φ₂
    rw [huφ₁_apply, smul_apply, Measure.toTemperedDistribution_apply (μ := (volume : Measure E)),
      hc_eq, smul_eq_mul] at h2
    exact h2
  have hL_mod : ∀ (ξ : E) (φ₁ : 𝓢(E, ℂ)),
      L (SchwartzMap.smulLeftCLM ℂ
        (fun t : E ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, t⟫ : ℂ))) φ₁) = L φ₁ := by
    intro ξ φ₁
    have hsame : SchwartzMap.smulLeftCLM ℂ
        (fun t : E ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, t⟫ : ℂ))) φ₁ =
        modulateSchwartz ξ φ₁ := by
      have hfn : (fun t : E ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, t⟫ : ℂ))) =
          modulateChar ξ := funext fun t ↦ (modulateChar_def ξ t).symm
      rw [hfn, modulateSchwartz_def]
    rw [hsame]
    exact hKtilde_mod φ₁ χ ξ
  obtain ⟨a, ha, -⟩ := existsUnique_eq_smul_delta_of_modulate_invariant L hL_mod
  refine ⟨a, fun φ₁ φ₂ ↦ ?_⟩
  rw [hKtilde_sep φ₁ φ₂, ha, smul_apply, TemperedDistribution.delta_apply, smul_eq_mul]

/-- **Distributional Schur lemma**: every continuous `ℂ`-linear operator
`T₀ : 𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι, ℂ)` commuting with all symmetric
time-frequency shifts is a unique scalar multiple of the canonical embedding `𝓢 ↪ 𝓢'`. -/
theorem existsUnique_eq_smul_toTemperedDistribution_of_commute_tfShift {ι : Type*} [Fintype ι]
    (T₀ : 𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι, ℂ))
    (hT₀ : ∀ (z : EuclideanSpace ℝ (ι ⊕ ι)) (F : 𝓢(EuclideanSpace ℝ ι, ℂ)),
      T₀ (tfShiftSchwartz z F) = tfShiftTempered z (T₀ F)) :
    ∃! a : ℂ, ∀ F : 𝓢(EuclideanSpace ℝ ι, ℂ),
      T₀ F = a • (F : 𝓢'(EuclideanSpace ℝ ι, ℂ)) := by
  let E := EuclideanSpace ℝ ι
  let E₂ := EuclideanSpace ℝ (ι ⊕ ι)
  let e : E₂ ≃L[ℝ] E × E := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)
  have he_symm_inl : ∀ (u v : E) (i : ι), (e.symm (u, v)).ofLp (.inl i) = u.ofLp i :=
    fun _ _ _ ↦ rfl
  have he_symm_inr : ∀ (u v : E) (j : ι), (e.symm (u, v)).ofLp (.inr j) = v.ofLp j :=
    fun _ _ _ ↦ rfl
  let K : 𝓢'(E₂, ℂ) := schwartzKernelEquiv ι ι T₀
  have hsumTensor_coord : ∀ (f g : 𝓢(E, ℂ)) (z : E₂),
      sumTensor f g z = f (e z).1 * g (e z).2 :=
    fun f g z ↦ sumTensor_apply_sumEquivProd f g z
  obtain ⟨hK_trans_all, hK_mod_all⟩ := kernel_diag_translate_and_antidiag_modulate hT₀
  let Sinv : 𝓢(E₂, ℂ) →L[ℂ] 𝓢(E₂, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearCLE ι).symm
  let Sfwd : 𝓢(E₂, ℂ) →L[ℂ] 𝓢(E₂, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearCLE ι)
  let Ktilde : 𝓢'(E₂, ℂ) := PointwiseConvergenceCLM.precomp ℂ Sinv K
  obtain ⟨hKtilde_trans, hKtilde_mod⟩ := shearPullback_invariance hK_trans_all hK_mod_all
  obtain ⟨a, hKtilde_tmul⟩ :=
    exists_delta_mul_integral_of_sep_invariance Ktilde hKtilde_trans hKtilde_mod
  let j : E →L[ℝ] E₂ := e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ E E)
  have hj_anti : AntilipschitzWith 1 j := by
    refine AntilipschitzWith.of_le_mul_dist fun v₁ v₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
    have hsq : ‖j (v₁ - v₂)‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      change ∑ i : ι, ‖(e.symm (0, v₁ - v₂)).ofLp (.inl i)‖ ^ 2 +
          ∑ k : ι, ‖(e.symm (0, v₁ - v₂)).ofLp (.inr k)‖ ^ 2 =
        ∑ k : ι, ‖(v₁ - v₂).ofLp k‖ ^ 2
      simp only [he_symm_inl, he_symm_inr, PiLp.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add]
    have heq : ‖j (v₁ - v₂)‖ = ‖v₁ - v₂‖ := by
      nlinarith [norm_nonneg (j (v₁ - v₂)), norm_nonneg (v₁ - v₂)]
    exact heq.ge
  let D : 𝓢'(E₂, ℂ) := PointwiseConvergenceCLM.precomp ℂ
    (SchwartzMap.compCLMOfAntilipschitz ℂ j.hasTemperateGrowth hj_anti)
    (a • (volume : Measure E).toTemperedDistribution)
  have hKtilde_eq_D : Ktilde = D := temperedDistribution_ext_sumTensor fun φ₁ φ₂ ↦ by
    rw [hKtilde_tmul]
    change a * φ₁ 0 * ∫ v : E, φ₂ v =
      a • ∫ v : E, sumTensor φ₁ φ₂ (j v)
    have hpt : ∀ v : E, sumTensor φ₁ φ₂ (j v) = φ₁ 0 * φ₂ v := by
      intro v
      rw [hsumTensor_coord]
      have hjv : e (j v) = (0, v) := ContinuousLinearEquiv.apply_symm_apply e (0, v)
      rw [hjv]
    simp_rw [hpt, integral_const_mul, smul_eq_mul, mul_assoc]
  have hT₀_eq : ∀ F : 𝓢(E, ℂ), T₀ F = a • (F : 𝓢'(E, ℂ)) := by
    intro F
    ext G
    have hK_eq : T₀ F G = Ktilde (Sfwd (sumTensor F G)) := by
      rw [← schwartzKernelEquiv_apply T₀ F G]
      change K (sumTensor F G) = K (Sinv (Sfwd (sumTensor F G)))
      congr 1
      ext w
      change sumTensor F G w = sumTensor F G (shearCLE ι ((shearCLE ι).symm w))
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [hK_eq, hKtilde_eq_D]
    change a • ∫ v : E, sumTensor F G (shearCLE ι (j v)) =
      a • ∫ v : E, G v • F v
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    have hcoord : e (shearCLE ι (j v)) = (v, v) := by
      change EuclideanSpace.sumEquivProd (shearCLE ι (j v)) = (v, v)
      rw [sumEquivProd_shearCLE]
      have hjv : EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι) (j v) = (0, v) :=
        ContinuousLinearEquiv.apply_symm_apply e (0, v)
      rw [hjv, zero_add]
    rw [hsumTensor_coord, hcoord, smul_eq_mul, mul_comm]
  refine ⟨a, hT₀_eq, fun a' ha' ↦ ?_⟩
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)
  have heq : a' • (g : 𝓢'(E, ℂ)) = a • (g : 𝓢'(E, ℂ)) := (ha' g).symm.trans (hT₀_eq g)
  have hg_ne : (g : 𝓢'(E, ℂ)) ≠ 0 := fun hg0 ↦
    gaussian_ne_zero (E := E) (toTemperedDistributionCLM_injective (hg0.trans (map_zero _).symm))
  have hsub : (a' - a) • (g : 𝓢'(E, ℂ)) = 0 := by rw [sub_smul, heq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg_ne)

/-- **Unitary Schur lemma on `L²`**: every `ℂ`-linear isometric automorphism of
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))` commuting with all symmetric time-frequency
shifts `tfShiftLp 2 z` is a unique unimodular scalar multiple of the identity. -/
theorem existsUnique_eq_smul_id_of_commute_tfShiftLp {ι : Type*} [Fintype ι]
    (U₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)))
    (hU₀ : ∀ (z : EuclideanSpace ℝ (ι ⊕ ι))
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))),
      U₀ (tfShiftLp 2 z f) = tfShiftLp 2 z (U₀ f)) :
    ∃! c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)), U₀ f = c • f := by
  let ιLp := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))
  let ιS' := Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ ι)) 2
  let T₀ : 𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι, ℂ) :=
    ιS'.comp (U₀.toContinuousLinearEquiv.toContinuousLinearMap.comp ιLp)
  have hT₀_apply : ∀ F : 𝓢(EuclideanSpace ℝ ι, ℂ),
      T₀ F = Lp.toTemperedDistribution (U₀ (F.toLp 2 (volume : Measure (EuclideanSpace ℝ ι)))) :=
    fun _ ↦ rfl
  have hT₀ : ∀ (z : EuclideanSpace ℝ (ι ⊕ ι)) (F : 𝓢(EuclideanSpace ℝ ι, ℂ)),
      T₀ (tfShiftSchwartz z F) = tfShiftTempered z (T₀ F) := by
    intro z F
    rw [hT₀_apply, hT₀_apply, toLp_tfShiftSchwartz, hU₀, toTemperedDistribution_tfShiftLp]
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_toTemperedDistribution_of_commute_tfShift T₀ hT₀
  have hU₀_schwartz : ∀ F : 𝓢(EuclideanSpace ℝ ι, ℂ), U₀ (ιLp F) = c • ιLp F := by
    intro F
    refine LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    change Lp.toTemperedDistribution (U₀ (F.toLp 2 (volume : Measure (EuclideanSpace ℝ ι)))) =
      Lp.toTemperedDistribution (c • F.toLp 2 (volume : Measure (EuclideanSpace ℝ ι)))
    rw [Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_toLp_eq]
    exact hc F
  have hU₀_eq : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)), U₀ f = c • f := by
    have hdense : DenseRange ιLp :=
      SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ ι) (F := ℂ) (μ := volume)
        (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    have hfun : (U₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) = fun f ↦ c • f :=
      hdense.equalizer U₀.continuous (continuous_id.const_smul c)
        (funext hU₀_schwartz)
    intro f
    exact congrFun hfun f
  let g₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ ι) (b := (1 : ℂ)) (by norm_num)).toLp 2
      (volume : Measure (EuclideanSpace ℝ ι))
  have hg₀ : g₀ ≠ 0 := gaussian_toLp_ne_zero
  have hc_norm : ‖c‖ = 1 := by
    have hn : ‖U₀ g₀‖ = ‖c • g₀‖ := congrArg norm (hU₀_eq g₀)
    rw [LinearIsometryEquiv.norm_map, norm_smul] at hn
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hg₀) (by linarith)
  refine ⟨c, ⟨hc_norm, hU₀_eq⟩, fun c' ⟨_, hc'⟩ ↦ ?_⟩
  have hsub : (c' - c) • g₀ = 0 := by rw [sub_smul, ← hc' g₀, ← hU₀_eq g₀, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg₀)

/-- **Projective uniqueness of unitary intertwiners**: any two `ℂ`-linear isometric automorphisms
`U₁, U₂` of `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))` implementing the same conjugation
action on all symmetric time-frequency shifts differ by a unique unimodular scalar. -/
theorem existsUnique_eq_smul_of_intertwine_tfShiftLp {ι : Type*} [Fintype ι]
    (U₁ U₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)))
    (hU : ∀ (z : EuclideanSpace ℝ (ι ⊕ ι))
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))),
      U₁ (tfShiftLp 2 z (U₁.symm f)) = U₂ (tfShiftLp 2 z (U₂.symm f))) :
    ∃! c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)), U₁ f = c • U₂ f := by
  let U₀ := U₁.trans U₂.symm
  have hU₀ : ∀ (z : EuclideanSpace ℝ (ι ⊕ ι))
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))),
      U₀ (tfShiftLp 2 z f) = tfShiftLp 2 z (U₀ f) := by
    intro z f
    simp only [U₀, LinearIsometryEquiv.trans_apply]
    have h1 := congrArg U₂.symm (hU z (U₁ f))
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h1
  obtain ⟨c, ⟨hcn, hc⟩, huniq⟩ := existsUnique_eq_smul_id_of_commute_tfShiftLp U₀ hU₀
  refine ⟨c, ⟨hcn, fun f ↦ ?_⟩, fun c' ⟨hc'n, hc'⟩ ↦ huniq c' ⟨hc'n, fun f ↦ ?_⟩⟩
  · have h1 := congrArg U₂ (hc f)
    simpa only [U₀, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
      map_smul] using h1
  · simp only [U₀, LinearIsometryEquiv.trans_apply, hc' f, map_smul,
      LinearIsometryEquiv.symm_apply_apply]

end DistributionalSchur

/-! ### Non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: the canonical embedding
`SchwartzMap.toTemperedDistributionCLM` commutes with all symmetric time-frequency shifts and has
unique Schur scalar `1`, and there exists a nonzero Schwartz function generating a dense
time-frequency shift span. -/
theorem toTemperedDistributionCLM_commute_tfShift_fin_one :
    (∀ (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (F : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)),
      SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin 1)) ℂ volume
        (tfShiftSchwartz z F) =
      tfShiftTempered z (SchwartzMap.toTemperedDistributionCLM
        (EuclideanSpace ℝ (Fin 1)) ℂ volume F)) ∧
    (∃ F₀ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ), F₀ ≠ 0 ∧
      Dense (Submodule.span ℂ
        (Set.range fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ tfShiftSchwartz z F₀) :
        Set 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))) := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (1 : ℂ)) (by norm_num)
  have hg : g ≠ 0 := by
    intro h0
    have hval := congrArg (fun φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) ↦ φ 0) h0
    simp [g] at hval
  exact ⟨toTemperedDistribution_tfShiftSchwartz, g, hg, dense_span_tfShiftSchwartz hg⟩

/-- Separation witness on `EuclideanSpace ℝ (Fin 1)`: translating by a nonzero vector `e₀` fails
to commute with symmetric time-frequency shifts, and there exists a nonzero `L²` function that is
not an eigendistribution of the nontrivial shift `tfShiftTempered (phaseSpaceMk e₀ 0)`. -/
theorem translateSchwartz_not_commute_tfShift_fin_one :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let T : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) :=
      (SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin 1)) ℂ volume).comp
        (translateSchwartz e₀).toContinuousLinearMap
    ¬ (∀ (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (F : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)),
        T (tfShiftSchwartz z F) = tfShiftTempered z (T F)) ∧
    ∃ g₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      g₀ ≠ 0 ∧ ∀ c : ℂ,
        tfShiftTempered (phaseSpaceMk e₀ 0) (g₀ : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) ≠
          c • (g₀ : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) := by
  intro e₀ T
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [e₀] at this
  let g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (1 : ℂ)) (by norm_num)
  let g₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := g.toLp 2 volume
  have hg₀ : g₀ ≠ 0 := gaussian_toLp_ne_zero
  have hnot_eig : ∀ c : ℂ,
      tfShiftTempered (phaseSpaceMk e₀ 0) (g₀ : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) ≠
        c • (g₀ : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) := by
    intro c hc
    obtain ⟨hz, -⟩ := eq_zero_and_eq_one_of_tfShiftTempered_eq_smul_of_lp
      (by simp : (2 : ℝ≥0∞) ≠ ⊤) hg₀ hc
    have hpos := congrArg phaseSpacePos hz
    rw [phaseSpacePos_phaseSpaceMk, map_zero] at hpos
    exact he₀ hpos
  refine ⟨fun hcomm ↦ ?_, g₀, hg₀, hnot_eig⟩
  obtain ⟨a, ha, -⟩ := existsUnique_eq_smul_toTemperedDistribution_of_commute_tfShift T hcomm
  have hTg : SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin 1)) ℂ volume
      (translateSchwartz e₀ g) =
      a • SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin 1)) ℂ volume g :=
    ha g
  have h1 : tfShiftTempered (phaseSpaceMk e₀ 0) (g₀ : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) =
      translateTempered e₀ (g₀ : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) := by
    ext φ
    rw [tfShiftTempered_apply, translateTempered_apply]
    congr 1; ext t; simp [symmTFShiftSchwartz_apply]
  have h2 : translateTempered e₀ (g₀ : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) =
      a • (g₀ : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) := by
    change translateTempered e₀ (Lp.toTemperedDistribution (g.toLp 2 volume)) =
      a • Lp.toTemperedDistribution (g.toLp 2 volume)
    rw [Lp.toTemperedDistribution_toLp_eq, ← toTemperedDistribution_translateSchwartz, hTg]
  exact hnot_eig a (h1.trans h2)

end Witnesses

end Metaplectic

end
end
