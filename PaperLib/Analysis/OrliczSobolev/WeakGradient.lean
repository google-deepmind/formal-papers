module

public import PaperLib.Analysis.OrliczSobolev.Duality
public import PaperLib.MeasureTheory.Function.SobolevConjugate
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.Sobolev.W1p.Mollification

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Donaldson–Trudinger Inequality, Space Definition, and Mollification on `D1Phi`

Core Banach-space infrastructure for `D1Phi E Φ μ`:
1. Unconditional Donaldson–Trudinger Orlicz–Sobolev inequality on test functions.
2. Canonical space `D1Phi E Φ μ` (closure of test-function gradients in `OrliczSpace E Φ μ`),
   continuous linear Sobolev embedding `D1Phi.sobolevEmbeddingL`, weak Fréchet derivative
   identification, and injectivity.
3. Isometric translation action `OrliczSpace.translateₗᵢ` with strong continuity under `Δ₂` and
   normalized bump mollification `OrliczSpace.normedBumpL`.

## Main declarations
* `donaldsonTrudingerConst`, `luxemburgNorm_sobolevConjugate_le_mul_gradient`.
* `d1PhiSubmodule`, `D1Phi`, `D1Phi.ofTestFunctionₗ`, `D1Phi.sobolevEmbeddingL`,
  `D1Phi.hasWeakFDerivOn_sobolevEmbeddingL`, `D1Phi.sobolevEmbeddingL_injective`.
* `OrliczSpace.translateₗᵢ`, `OrliczSpace.continuous_translateₗᵢ`, `OrliczSpace.normedBumpL`,
  `OrliczSpace.tendsto_normedBumpL`, `OrliczSpace.normedBumpL_ae_eq_convolution`.

## References

* Lucas da Silva, Marco Souto, *A Generalized Choquard equation with weighted anisotropic
  Stein-Weiss potential on nonreflexive Orlicz-Sobolev Spaces*, arXiv:2301.08899 (2023) (source
  licensed under CC0 1.0).
-/

@[expose] public noncomputable section
open Filter PaperLib.MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal symmDiff
namespace MeasureTheory

section DonaldsonTrudinger

/-- Explicit Donaldson–Trudinger Sobolev constant depending solely on `E` and Haar measure `μ`:
`2 * ((N - 1) / N) * SNormLESNormFDerivOfEqConst ℝ μ 1 + 1`, where `N = Module.finrank ℝ E`. -/
def donaldsonTrudingerConst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] : ℝ :=
  2 * (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) *
    (SNormLESNormFDerivOfEqConst ℝ μ 1 : ℝ) + 1

theorem donaldsonTrudingerConst_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    donaldsonTrudingerConst E μ =
      2 * (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) *
        (SNormLESNormFDerivOfEqConst ℝ μ 1 : ℝ) + 1 := (rfl)

/-- `donaldsonTrudingerConst E μ` is strictly greater than `0` for `2 ≤ Module.finrank ℝ E`. -/
theorem donaldsonTrudingerConst_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hN : 2 ≤ Module.finrank ℝ E) :
    0 < donaldsonTrudingerConst E μ := by
  rw [donaldsonTrudingerConst_def]
  have hN1 : (1 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_lt_two hN
  have hbase : 0 ≤ 2 * (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) *
      (SNormLESNormFDerivOfEqConst ℝ μ 1 : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two
      (div_nonneg (sub_nonneg.2 hN1.le) (lt_trans zero_lt_one hN1).le)) (NNReal.coe_nonneg _)
  linarith

section InnerDT
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}

/-- Every test function `φ ∈ 𝓓(Ω, ℝ)` belongs to `MemOrlicz` on `(E, μ)` for any real
$N$-function `Φ` and locally finite measure `μ`. -/
theorem memOrlicz_testFunction [IsFiniteMeasureOnCompacts μ] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    MemOrlicz (toYoungFunction Φ) (φ : E → ℝ) μ := by
  let _ : Fact (IsNFunction Φ) := ⟨hΦ⟩
  obtain ⟨M, hM, hbd, _⟩ := (φ.contDiff.of_le (by simp)
    |>.exists_abs_le_and_norm_gradient_le φ.hasCompactSupport)
  exact memOrlicz_of_bdd_support (Φ := Φ) φ.continuous.aestronglyMeasurable
    φ.hasCompactSupport.isCompact.measurableSet φ.hasCompactSupport.isCompact.measure_lt_top.ne hM
    (fun x ↦ by rw [Real.norm_eq_abs]; exact hbd x)
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)

/-- The gradient `∇ φ` of every test function `φ ∈ 𝓓(Ω, ℝ)` belongs to `MemOrlicz` on `(E, μ)`. -/
theorem memOrlicz_gradient_testFunction [IsFiniteMeasureOnCompacts μ] {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    MemOrlicz (toYoungFunction Φ) (fun x ↦ ∇ (φ : E → ℝ) x) μ := by
  let _ : Fact (IsNFunction Φ) := ⟨hΦ⟩
  obtain ⟨M, hM, _, hgradM⟩ := (φ.contDiff.of_le (by simp)
    |>.exists_abs_le_and_norm_gradient_le φ.hasCompactSupport)
  exact memOrlicz_of_bdd_support (Φ := Φ)
    (ContDiff.continuous_gradient φ.contDiff (by simp)).aestronglyMeasurable
    φ.hasCompactSupport.isCompact.measurableSet φ.hasCompactSupport.isCompact.measure_lt_top.ne hM
    hgradM (fun x hx ↦ by
      have hfd : fderiv ℝ (φ : E → ℝ) x = 0 :=
        Function.notMem_support.1 fun h ↦ hx (support_fderiv_subset ℝ h)
      simp [_root_.gradient, hfd])

private lemma dt_integral_at_scale_eq_one [μ.IsAddHaarMeasure] {Φ : ℝ → ℝ} {ℓ m : ℝ}
    (hΦ : IsNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m) {Ω : Opens E}
    (φ : 𝓓(Ω, ℝ)) (hφ0 : ¬ (φ : E → ℝ) =ᵐ[μ] 0) :
    ∃ K₀ > 0, ∫ x, sobolevConjugate (Module.finrank ℝ E) Φ ((φ : E → ℝ) x / K₀) ∂μ = 1 := by
  set N := Module.finrank ℝ E
  set Φs := sobolevConjugate N Φ
  have hΦs : IsNFunction Φs := isNFunction_sobolevConjugate hΦ hℓ hℓm hmN hsc
  have hmem_φ := memOrlicz_testFunction (μ := μ) hΦs φ
  have hK₀_pos : 0 < luxemburgNorm Φs (φ : E → ℝ) μ :=
    lt_of_le_of_ne (luxemburgNorm_nonneg _ _ _)
      (Ne.symm (mt (luxemburgNorm_eq_zero_iff_ae_eq_zero hΦs hmem_φ).1 hφ0))
  refine ⟨luxemburgNorm Φs (φ : E → ℝ) μ, hK₀_pos, ?_⟩
  have h1 := integral_div_luxemburgNorm_eq_one hΦs (sobolevConjugateExp_mono hℓ hℓm hmN)
    (hasScalingBounds_sobolevConjugate hΦ hℓ hℓm hmN hsc) hmem_φ hK₀_pos
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans h1
  rw [Real.norm_eq_abs, ← hΦs.abs ((φ : E → ℝ) x / luxemburgNorm Φs (φ : E → ℝ) μ),
    abs_div, abs_of_pos hK₀_pos]

private lemma dt_luxemburgNorm_grad_pos [μ.IsAddHaarMeasure] {Φ : ℝ → ℝ}
    (hN : 2 ≤ Module.finrank ℝ E) (hΦ : IsNFunction Φ) {Ω : Opens E} (φ : 𝓓(Ω, ℝ))
    (hφ0 : ¬ (φ : E → ℝ) =ᵐ[μ] 0) :
    0 < luxemburgNorm Φ (fun x ↦ ∇ (φ : E → ℝ) x) μ := by
  set N := Module.finrank ℝ E
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hN
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_two hN
  have hmem_g := memOrlicz_gradient_testFunction (μ := μ) hΦ φ
  refine lt_of_le_of_ne (luxemburgNorm_nonneg _ _ _) fun h0 ↦ hφ0 ?_
  have hg_ae : (fun x ↦ ∇ (φ : E → ℝ) x) =ᵐ[μ] 0 :=
    (luxemburgNorm_eq_zero_iff_ae_eq_zero hΦ hmem_g).1 h0.symm
  have hp' : 0 < (N : ℝ) / ((N : ℝ) - 1) := div_pos (by positivity) (sub_pos.2 hN1)
  let q : ℝ≥0 := ⟨(N : ℝ) / ((N : ℝ) - 1), hp'.le⟩
  have hq_ne : (q : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (NNReal.coe_ne_zero.1 hp'.ne')
  have hq_inv : (q : ℝ)⁻¹ = ((1 : ℝ≥0) : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
    change ((N : ℝ) / ((N : ℝ) - 1))⁻¹ = 1⁻¹ - (N : ℝ)⁻¹
    rw [inv_div]; field_simp [(lt_trans zero_lt_one hN1).ne']
  have hgns := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := μ) (F := ℝ)
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (le_refl (1 : ℝ≥0)) hN_pos hq_inv
  have hfderiv0 : eLpNorm (fderiv ℝ (φ : E → ℝ)) (1 : ℝ≥0) μ = 0 := by
    rw [ENNReal.coe_one]
    refine (eLpNorm_eq_zero_iff one_ne_zero).2 ?_
    filter_upwards [hg_ae] with x hx
    have hnorm : ‖fderiv ℝ (φ : E → ℝ) x‖ = ‖∇ (φ : E → ℝ) x‖ := by
      rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    exact norm_eq_zero.1 (hnorm.trans (by simp [hx]))
  rw [hfderiv0, mul_zero, nonpos_iff_eq_zero] at hgns
  exact (eLpNorm_eq_zero_iff hq_ne).1 hgns

/-- **Unconditional Donaldson–Trudinger Orlicz–Sobolev inequality on test functions**:
for `2 ≤ N = Module.finrank ℝ E`, `0 < ℓ ≤ m < N` (in particular `1 ≤ ℓ ≤ m < N`), and
`HasScalingBounds Φ ℓ m`, every test function `φ ∈ 𝓓(Ω, ℝ)` satisfies
`luxemburgNorm (sobolevConjugate N Φ) φ μ ≤ donaldsonTrudingerConst E μ * luxemburgNorm Φ (∇ φ) μ`
with a constant `donaldsonTrudingerConst E μ > 0` independent of `Φ`, `ℓ`, `m`, `Ω`, and `φ`. -/
theorem luxemburgNorm_sobolevConjugate_le_mul_gradient [μ.IsAddHaarMeasure] {Φ : ℝ → ℝ} {ℓ m : ℝ}
    (hN : 2 ≤ Module.finrank ℝ E) (hΦ : IsNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m) {Ω : Opens E}
    (φ : 𝓓(Ω, ℝ)) :
    luxemburgNorm (sobolevConjugate (Module.finrank ℝ E) Φ) (φ : E → ℝ) μ ≤
      donaldsonTrudingerConst E μ * luxemburgNorm Φ (fun x ↦ ∇ (φ : E → ℝ) x) μ := by
  set N := Module.finrank ℝ E
  set Φs := sobolevConjugate N Φ
  have hΦs : IsNFunction Φs := isNFunction_sobolevConjugate hΦ hℓ hℓm hmN hsc
  have hmem_φ := memOrlicz_testFunction (μ := μ) hΦs φ
  have hmem_g := memOrlicz_gradient_testFunction (μ := μ) hΦ φ
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hN
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_two hN
  have hSN_pos := donaldsonTrudingerConst_pos E μ hN
  by_cases hφ0 : (φ : E → ℝ) =ᵐ[μ] 0
  · rw [(luxemburgNorm_eq_zero_iff_ae_eq_zero hΦs hmem_φ).2 hφ0]
    exact mul_nonneg hSN_pos.le (luxemburgNorm_nonneg _ _ _)
  obtain ⟨K₀, hK₀_pos, hI_eq_one⟩ := dt_integral_at_scale_eq_one hΦ hℓ hℓm hmN hsc φ hφ0
  have hu_cpt : HasCompactSupport (fun x : E ↦ (φ : E → ℝ) x / K₀) :=
    φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t / K₀) (zero_div K₀)
  have hnorm_le_K₀ : luxemburgNorm Φs (φ : E → ℝ) μ ≤ K₀ := by
    let K₀nn : ℝ≥0 := ⟨K₀, hK₀_pos.le⟩
    have hint_K₀ : Integrable (fun x ↦ Φs ((φ : E → ℝ) x / K₀)) μ :=
      (hΦs.continuous.comp (φ.continuous.div_const K₀)).integrable_of_hasCompactSupport
        (hu_cpt.comp_left hΦs.map_zero)
    have hle := (eLuxemburgNorm_le_coe_iff hΦs.isYoungFunction hmem_φ.aestronglyMeasurable
      (show (0 : ℝ≥0) < K₀nn from hK₀_pos)).2 <| by
      have heq : ∫⁻ x, toYoungFunction Φs (‖(φ : E → ℝ) x‖₊ / K₀nn) ∂μ =
          ENNReal.ofReal (∫ x, Φs ((φ : E → ℝ) x / K₀) ∂μ) := by
        refine (lintegral_congr fun x ↦ ?_).trans
          (ofReal_integral_eq_lintegral_ofReal hint_K₀
            (Eventually.of_forall fun _ ↦ hΦs.nonneg _)).symm
        rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
          ← hΦs.abs ((φ : E → ℝ) x / K₀), abs_div, abs_of_pos hK₀_pos]; rfl
      rw [heq, hI_eq_one, ENNReal.ofReal_one]
    rw [luxemburgNorm_def]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.coe_toReal K₀nn)
  set l₁ := luxemburgNorm Φ (fun x ↦ ∇ (φ : E → ℝ) x) μ
  have hl_pos : 0 < l₁ := dt_luxemburgNorm_grad_pos hN hΦ φ hφ0
  let ψ := sobolevPowerTransform N Φ
  let u : E → ℝ := fun x ↦ (φ : E → ℝ) x / K₀
  let w : E → ℝ := fun x ↦ ψ (u x)
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_one_sobolevPowerTransform hΦ hℓ hℓm hmN hsc hN
  have hu_cd : ContDiff ℝ 1 u := (φ.contDiff.of_le (by simp)).div_const K₀
  have hw_cd : ContDiff ℝ 1 w := hψ_cd.comp hu_cd
  have hw_cpt : HasCompactSupport w := hu_cpt.comp_left (sobolevPowerTransform_zero hN Φ)
  have hexp_pos : 0 < ((N : ℝ) - 1) / (N : ℝ) := div_pos (sub_pos.2 hN1) (by positivity)
  have hq_pos : 0 < (N : ℝ) / ((N : ℝ) - 1) := div_pos (by positivity) (sub_pos.2 hN1)
  let q : ℝ≥0 := ⟨(N : ℝ) / ((N : ℝ) - 1), hq_pos.le⟩
  have hq_ne : (q : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (NNReal.coe_ne_zero.1 hq_pos.ne')
  have hq_inv : (q : ℝ)⁻¹ = ((1 : ℝ≥0) : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
    change ((N : ℝ) / ((N : ℝ) - 1))⁻¹ = 1⁻¹ - (N : ℝ)⁻¹
    rw [inv_div]; field_simp [(lt_trans zero_lt_one hN1).ne']
  have hgns := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := μ) (F := ℝ) hw_cd hw_cpt
    (le_refl (1 : ℝ≥0)) hN_pos hq_inv
  have hw_pow : ∀ x, ‖w x‖ₑ ^ (q : ℝ) = ENNReal.ofReal (Φs (u x)) := fun x ↦ by
    have hwx_nn : 0 ≤ w x := by
      dsimp [w, ψ]; rw [sobolevPowerTransform_def]
      exact Real.rpow_nonneg (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hsc _) _
    rw [← ofReal_norm, Real.norm_of_nonneg hwx_nn,
      ENNReal.ofReal_rpow_of_nonneg hwx_nn q.coe_nonneg]
    congr 1; dsimp [w, ψ]; rw [sobolevPowerTransform_def, ← Real.rpow_mul
      (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hsc _)]
    have hmul : ((N : ℝ) - 1) / (N : ℝ) * (q : ℝ) = 1 := by
      change ((N : ℝ) - 1) / (N : ℝ) * ((N : ℝ) / ((N : ℝ) - 1)) = 1
      field_simp [(sub_pos.2 hN1).ne', (lt_trans zero_lt_one hN1).ne']
    rw [hmul, Real.rpow_one]
  have hfderiv_bound : ∀ x, ‖fderiv ℝ w x‖ ≤ (l₁ / K₀) * (((N : ℝ) - 1) / (N : ℝ)) *
      (Φs (u x) + Φ (‖∇ (φ : E → ℝ) x‖ / l₁)) := fun x ↦ by
    have hdf : HasFDerivAt w (sobolevPowerTransformDeriv N Φ (u x) •
        ((K₀⁻¹ : ℝ) • fderiv ℝ (φ : E → ℝ) x)) x := by
      have h1 := hasDerivAt_sobolevPowerTransform hΦ hℓ hℓm hmN hsc hN (u x)
      have h2 : HasFDerivAt u ((K₀⁻¹ : ℝ) • fderiv ℝ (φ : E → ℝ) x) x := by
        have hsm := (((φ.contDiff.differentiable (by simp)) x).hasFDerivAt).const_smul K₀⁻¹
        exact hsm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          dsimp [u]; rw [div_eq_inv_mul])
      exact h1.comp_hasFDerivAt x h2
    rw [hdf.fderiv, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (inv_nonneg.2 hK₀_pos.le),
      show ‖fderiv ℝ (φ : E → ℝ) x‖ = ‖∇ (φ : E → ℝ) x‖ by
        rw [_root_.gradient, LinearIsometryEquiv.norm_map],
      show |sobolevPowerTransformDeriv N Φ (u x)| * (K₀⁻¹ * ‖∇ (φ : E → ℝ) x‖) =
        (l₁ / K₀) * |sobolevPowerTransformDeriv N Φ (u x) * (‖∇ (φ : E → ℝ) x‖ / l₁)| by
        rw [abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) hl_pos.le)]; field_simp [hl_pos.ne']]
    have hsec := abs_sobolevPowerTransformDeriv_mul_le hΦ hℓ hℓm hmN hsc hN (u x)
      (‖∇ (φ : E → ℝ) x‖ / l₁)
    have hmul := mul_le_mul_of_nonneg_left hsec (div_nonneg hl_pos.le hK₀_pos.le)
    linarith
  have hint_Φs : Integrable (fun x ↦ Φs (u x)) μ :=
    (hΦs.continuous.comp hu_cd.continuous).integrable_of_hasCompactSupport
      (hu_cpt.comp_left hΦs.map_zero)
  have hint_grad_le : ∫⁻ x, ENNReal.ofReal (Φ (‖∇ (φ : E → ℝ) x‖ / l₁)) ∂μ ≤ 1 := by
    have h1 := lintegral_div_eLuxemburgNorm_le_one hΦ.isYoungFunction hmem_g.aestronglyMeasurable
      (fun h0 ↦ hl_pos.ne' (by simp [l₁, luxemburgNorm_def, h0])) hmem_g.eLuxemburgNorm_lt_top.ne
    refine (lintegral_mono fun x ↦ ?_).trans h1
    rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, ENNReal.coe_toNNReal_eq_toReal,
      ← luxemburgNorm_def]
  have hint_grad : Integrable (fun x ↦ Φ (‖∇ (φ : E → ℝ) x‖ / l₁)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hΦ.continuous.comp (continuous_id.div_const l₁)).comp_aestronglyMeasurable
        hmem_g.aestronglyMeasurable.norm)
      (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).1 (hint_grad_le.trans_lt ENNReal.one_lt_top).ne
  have hint_grad_real : ∫ x, Φ (‖∇ (φ : E → ℝ) x‖ / l₁) ∂μ ≤ 1 :=
    ENNReal.ofReal_le_one.1 ((ofReal_integral_eq_lintegral_ofReal hint_grad
      (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).trans_le hint_grad_le)
  have h_elp_w : eLpNorm w (q : ℝ≥0∞) μ = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.coe_ne_top
      hw_cd.continuous.aestronglyMeasurable, ENNReal.coe_toReal,
      show ∫⁻ x, ‖w x‖ₑ ^ (q : ℝ) ∂μ = 1 by
        rw [lintegral_congr hw_pow,
          ← ofReal_integral_eq_lintegral_ofReal hint_Φs
            (Eventually.of_forall fun _ ↦ hΦs.nonneg _),
          hI_eq_one, ENNReal.ofReal_one],
      ENNReal.one_rpow]
  have h_elp_dw : eLpNorm (fderiv ℝ w) (1 : ℝ≥0) μ ≤
      ENNReal.ofReal (2 * (((N : ℝ) - 1) / (N : ℝ)) * (l₁ / K₀)) := by
    rw [ENNReal.coe_one,
      eLpNorm_one_eq_lintegral_eNorm (hw_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable]
    calc ∫⁻ x, ‖fderiv ℝ w x‖ₑ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal ((l₁ / K₀) * (((N : ℝ) - 1) / (N : ℝ)) *
            (Φs (u x) + Φ (‖∇ (φ : E → ℝ) x‖ / l₁))) ∂μ :=
          lintegral_mono fun x ↦ by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hfderiv_bound x)
      _ = ENNReal.ofReal (∫ x, (l₁ / K₀) * (((N : ℝ) - 1) / (N : ℝ)) *
            (Φs (u x) + Φ (‖∇ (φ : E → ℝ) x‖ / l₁)) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal ((hint_Φs.add hint_grad).const_mul _)
            (Eventually.of_forall fun x ↦ mul_nonneg (mul_nonneg
              (div_nonneg hl_pos.le hK₀_pos.le) hexp_pos.le)
              (add_nonneg (hΦs.nonneg _) (hΦ.nonneg _)))).symm
      _ ≤ ENNReal.ofReal (2 * (((N : ℝ) - 1) / (N : ℝ)) * (l₁ / K₀)) := by
          rw [integral_const_mul, integral_add hint_Φs hint_grad, hI_eq_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : 1 + ∫ x, Φ (‖∇ (φ : E → ℝ) x‖ / l₁) ∂μ ≤ 2 := by linarith
          have h3 := mul_le_mul_of_nonneg_left h2
            (mul_nonneg (div_nonneg hl_pos.le hK₀_pos.le) hexp_pos.le)
          linarith
  have hgns1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (donaldsonTrudingerConst E μ * (l₁ / K₀)) := by
    calc (1 : ℝ≥0∞)
        = eLpNorm w (q : ℝ≥0∞) μ := h_elp_w.symm
      _ ≤ (SNormLESNormFDerivOfEqConst ℝ μ 1 : ℝ≥0∞) * eLpNorm (fderiv ℝ w) (1 : ℝ≥0) μ := hgns
      _ ≤ (SNormLESNormFDerivOfEqConst ℝ μ 1 : ℝ≥0∞) *
            ENNReal.ofReal (2 * (((N : ℝ) - 1) / (N : ℝ)) * (l₁ / K₀)) :=
          mul_le_mul_of_nonneg_left h_elp_dw zero_le
      _ = ENNReal.ofReal ((SNormLESNormFDerivOfEqConst ℝ μ 1 : ℝ) *
            (2 * (((N : ℝ) - 1) / (N : ℝ)) * (l₁ / K₀))) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      _ ≤ ENNReal.ofReal (donaldsonTrudingerConst E μ * (l₁ / K₀)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [donaldsonTrudingerConst_def]
          have hdiv_nn : 0 ≤ l₁ / K₀ := div_nonneg hl_pos.le hK₀_pos.le
          nlinarith
  have hreal : 1 ≤ donaldsonTrudingerConst E μ * (l₁ / K₀) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hSN_pos.le (div_nonneg hl_pos.le hK₀_pos.le))).1
      (ENNReal.ofReal_one ▸ hgns1)
  have hK₀_le : K₀ ≤ donaldsonTrudingerConst E μ * l₁ := by
    have hmul := mul_le_mul_of_nonneg_right hreal hK₀_pos.le
    rwa [one_mul, mul_div_assoc', div_mul_cancel₀ _ hK₀_pos.ne'] at hmul
  exact hnorm_le_K₀.trans hK₀_le

end InnerDT
end DonaldsonTrudinger

section D1PhiSpace

/-- Helper constructing `Fact (IsNFunction (sobolevConjugate N Φ))` from subcritical scaling. -/
theorem fact_isNFunction_sobolevConjugate {N : ℕ} {Φ : ℝ → ℝ} {ℓ m : ℝ}
    (hΦ : IsNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (N : ℝ))
    (hsc : HasScalingBounds Φ ℓ m) :
    Fact (IsNFunction (sobolevConjugate N Φ)) :=
  ⟨isNFunction_sobolevConjugate hΦ hℓ hℓm hmN hsc⟩

section BasicSpace
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

variable (E Φ μ) in
/-- Map sending a test function `φ ∈ 𝓓(⊤, ℝ)` to its class in `OrliczSpace ℝ Φ μ`. -/
def testFunctionOrlicz (φ : 𝓓((⊤ : Opens E), ℝ)) : OrliczSpace ℝ Φ μ :=
  (memOrlicz_testFunction (μ := μ) hΦ.out φ).toOrliczSpace (φ : E → ℝ)

/-- Almost-everywhere representative of `testFunctionOrlicz`. -/
theorem coeFn_testFunctionOrlicz (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ⇑(testFunctionOrlicz E Φ μ φ) =ᵐ[μ] (φ : E → ℝ) :=
  OrliczSpace.coeFn_toOrliczSpace _

variable (E Φ μ) in
/-- Linear map sending `φ ∈ 𝓓(⊤, ℝ)` to `testFunctionOrlicz E Φ μ φ`. -/
def testFunctionOrliczₗ : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] OrliczSpace ℝ Φ μ where
  toFun := testFunctionOrlicz E Φ μ
  map_add' φ ψ := OrliczSpace.ext <| by
    filter_upwards [coeFn_testFunctionOrlicz (μ := μ) (Φ := Φ) (φ + ψ),
      OrliczSpace.coeFn_add (testFunctionOrlicz E Φ μ φ) (testFunctionOrlicz E Φ μ ψ),
      coeFn_testFunctionOrlicz (μ := μ) (Φ := Φ) φ,
      coeFn_testFunctionOrlicz (μ := μ) (Φ := Φ) ψ] with x h1 h2 h3 h4
    change (testFunctionOrlicz E Φ μ (φ + ψ) : E → ℝ) x =
      ((testFunctionOrlicz E Φ μ φ + testFunctionOrlicz E Φ μ ψ : OrliczSpace ℝ Φ μ) : E → ℝ) x
    rw [h1, h2, Pi.add_apply, h3, h4, FunLike.coe_add, Pi.add_apply]
  map_smul' c φ := OrliczSpace.ext <| by
    filter_upwards [coeFn_testFunctionOrlicz (μ := μ) (Φ := Φ) (c • φ),
      OrliczSpace.coeFn_smul c (testFunctionOrlicz E Φ μ φ),
      coeFn_testFunctionOrlicz (μ := μ) (Φ := Φ) φ] with x h1 h2 h3
    change (testFunctionOrlicz E Φ μ (c • φ) : E → ℝ) x =
      ((c • testFunctionOrlicz E Φ μ φ : OrliczSpace ℝ Φ μ) : E → ℝ) x
    rw [h1, h2, Pi.smul_apply, h3, FunLike.coe_smul, Pi.smul_apply]

@[simp]
theorem testFunctionOrliczₗ_apply (φ : 𝓓((⊤ : Opens E), ℝ)) :
    testFunctionOrliczₗ E Φ μ φ = testFunctionOrlicz E Φ μ φ := (rfl)

/-- Norm of `testFunctionOrlicz E Φ μ φ` equals the Luxemburg norm of `φ`. -/
@[simp]
theorem norm_testFunctionOrlicz (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ‖testFunctionOrlicz E Φ μ φ‖ = luxemburgNorm Φ (φ : E → ℝ) μ :=
  OrliczSpace.norm_toOrliczSpace _

variable (E Φ μ) in
/-- Map sending a test function `φ ∈ 𝓓(⊤, ℝ)` to its gradient `∇ φ` in `OrliczSpace E Φ μ`. -/
def gradientTestFunctionOrlicz (φ : 𝓓((⊤ : Opens E), ℝ)) : OrliczSpace E Φ μ :=
  (memOrlicz_gradient_testFunction (μ := μ) hΦ.out φ).toOrliczSpace (fun x ↦ ∇ (φ : E → ℝ) x)

/-- Almost-everywhere representative of `gradientTestFunctionOrlicz`. -/
theorem coeFn_gradientTestFunctionOrlicz (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ⇑(gradientTestFunctionOrlicz E Φ μ φ) =ᵐ[μ] fun x ↦ ∇ (φ : E → ℝ) x :=
  OrliczSpace.coeFn_toOrliczSpace _

variable (E Φ μ) in
/-- Linear map sending `φ ∈ 𝓓(⊤, ℝ)` to `gradientTestFunctionOrlicz E Φ μ φ`. -/
def gradientTestFunctionOrliczₗ : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] OrliczSpace E Φ μ where
  toFun := gradientTestFunctionOrlicz E Φ μ
  map_add' φ ψ := OrliczSpace.ext <| by
    filter_upwards [coeFn_gradientTestFunctionOrlicz (μ := μ) (Φ := Φ) (φ + ψ),
      OrliczSpace.coeFn_add (gradientTestFunctionOrlicz E Φ μ φ)
        (gradientTestFunctionOrlicz E Φ μ ψ),
      coeFn_gradientTestFunctionOrlicz (μ := μ) (Φ := Φ) φ,
      coeFn_gradientTestFunctionOrlicz (μ := μ) (Φ := Φ) ψ] with x h1 h2 h3 h4
    change (gradientTestFunctionOrlicz E Φ μ (φ + ψ) : E → E) x =
      ((gradientTestFunctionOrlicz E Φ μ φ +
        gradientTestFunctionOrlicz E Φ μ ψ : OrliczSpace E Φ μ) : E → E) x
    have hgrad : ∇ (↑(φ + ψ) : E → ℝ) x = ∇ (φ : E → ℝ) x + ∇ (ψ : E → ℝ) x := by
      rw [FunLike.coe_add, _root_.gradient, _root_.gradient, _root_.gradient,
        fderiv_add (φ.contDiff.differentiable (by simp) x) (ψ.contDiff.differentiable (by simp) x),
        map_add]
    rw [h1, h2, Pi.add_apply, h3, h4, hgrad]
  map_smul' c φ := OrliczSpace.ext <| by
    filter_upwards [coeFn_gradientTestFunctionOrlicz (μ := μ) (Φ := Φ) (c • φ),
      OrliczSpace.coeFn_smul c (gradientTestFunctionOrlicz E Φ μ φ),
      coeFn_gradientTestFunctionOrlicz (μ := μ) (Φ := Φ) φ] with x h1 h2 h3
    change (gradientTestFunctionOrlicz E Φ μ (c • φ) : E → E) x =
      ((c • gradientTestFunctionOrlicz E Φ μ φ : OrliczSpace E Φ μ) : E → E) x
    have hgrad : ∇ (↑(c • φ) : E → ℝ) x = c • ∇ (φ : E → ℝ) x := by
      rw [FunLike.coe_smul, _root_.gradient, _root_.gradient,
        fderiv_const_smul (φ.contDiff.differentiable (by simp) x), map_smul]
    rw [h1, h2, Pi.smul_apply, h3, hgrad]

@[simp]
theorem gradientTestFunctionOrliczₗ_apply (φ : 𝓓((⊤ : Opens E), ℝ)) :
    gradientTestFunctionOrliczₗ E Φ μ φ = gradientTestFunctionOrlicz E Φ μ φ := (rfl)

/-- Norm of `gradientTestFunctionOrlicz` equals the Luxemburg norm of `∇ φ`. -/
@[simp]
theorem norm_gradientTestFunctionOrlicz (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ‖gradientTestFunctionOrlicz E Φ μ φ‖ = luxemburgNorm Φ (fun x ↦ ∇ (φ : E → ℝ) x) μ :=
  OrliczSpace.norm_toOrliczSpace _

end BasicSpace

/-- **The homogeneous Orlicz–Sobolev closed submodule `D^{1,Φ}(E)`** inside `OrliczSpace E Φ μ`:
the topological closure of the range of test-function gradients `φ ↦ ∇ φ`. -/
def d1PhiSubmodule (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (Φ : ℝ → ℝ)
    [Fact (IsNFunction Φ)] (μ : Measure E := by volume_tac) [IsFiniteMeasureOnCompacts μ] :
    ClosedSubmodule ℝ (OrliczSpace E Φ μ) :=
  (LinearMap.range (gradientTestFunctionOrliczₗ E Φ μ)).closure

/-- **The homogeneous Orlicz–Sobolev Banach space `D^{1,Φ}(E)`**, realized as the closed subspace
of test-function gradient limits in `OrliczSpace E Φ μ` with norm `‖u‖ = ‖∇u‖_{Φ,μ}`. -/
abbrev D1Phi (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (Φ : ℝ → ℝ)
    [Fact (IsNFunction Φ)] (μ : Measure E := by volume_tac) [IsFiniteMeasureOnCompacts μ] :=
  (d1PhiSubmodule E Φ μ).toSubmodule

section D1PhiBasic
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- `d1PhiSubmodule E Φ μ` is the closure of `Set.range (gradientTestFunctionOrlicz E Φ μ)`. -/
theorem coe_d1PhiSubmodule :
    (d1PhiSubmodule E Φ μ : Set (OrliczSpace E Φ μ)) =
      closure (Set.range (gradientTestFunctionOrlicz E Φ μ)) := by
  rw [d1PhiSubmodule, Submodule.coe_closure, LinearMap.coe_range]
  rfl

instance D1Phi.instNormedAddCommGroup : NormedAddCommGroup (D1Phi E Φ μ) := inferInstance

instance D1Phi.instNormedSpace : NormedSpace ℝ (D1Phi E Φ μ) := inferInstance

/-- `D1Phi E Φ μ` is complete as a closed subspace of the Banach space `OrliczSpace E Φ μ`. -/
instance D1Phi.instCompleteSpace : CompleteSpace (D1Phi E Φ μ) :=
  (d1PhiSubmodule E Φ μ).isClosed.completeSpace_coe

/-- Separability of `D1Phi E Φ μ` whenever `Φ` satisfies global `Δ₂`. -/
theorem D1Phi.separableSpace_of_satisfiesDelta2 [SigmaFinite μ] [IsSeparable μ]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) :
    TopologicalSpace.SeparableSpace (D1Phi E Φ μ) := by
  have _ : TopologicalSpace.SeparableSpace (OrliczSpace E Φ μ) :=
    OrliczSpace.separableSpace_of_satisfiesDelta2 hΔ2
  have _ : SecondCountableTopology (OrliczSpace E Φ μ) :=
    UniformSpace.secondCountable_of_separable (OrliczSpace E Φ μ)
  infer_instance

/-- Separability of `D1Phi E Φ μ` under Simonenko scaling bounds `ℓ ≤ m`. -/
theorem D1Phi.separableSpace_of_hasScalingBounds [SigmaFinite μ] [IsSeparable μ]
    {ℓ m : ℝ} (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) :
    TopologicalSpace.SeparableSpace (D1Phi E Φ μ) :=
  D1Phi.separableSpace_of_satisfiesDelta2 (hsc.satisfiesDelta2 hΦ.out hℓm)

end D1PhiBasic

/-- Dense linear map embedding test functions `φ ∈ 𝓓(⊤, ℝ)` into `D1Phi E Φ μ` via `∇ φ`. -/
def D1Phi.ofTestFunctionₗ (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (Φ : ℝ → ℝ)
    [Fact (IsNFunction Φ)] (μ : Measure E := by volume_tac) [IsFiniteMeasureOnCompacts μ] :
    𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] D1Phi E Φ μ where
  toFun φ := ⟨gradientTestFunctionOrlicz E Φ μ φ,
    Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩
  map_add' φ ψ := Subtype.ext ((gradientTestFunctionOrliczₗ E Φ μ).map_add φ ψ)
  map_smul' c φ := Subtype.ext ((gradientTestFunctionOrliczₗ E Φ μ).map_smul c φ)

section OfTestFunctionProps
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

@[simp]
theorem D1Phi.coe_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (D1Phi.ofTestFunctionₗ E Φ μ φ : OrliczSpace E Φ μ) = gradientTestFunctionOrlicz E Φ μ φ :=
  (rfl)

/-- The `D1Phi` norm of a test function `φ` equals the Luxemburg norm of `∇ φ`. -/
theorem D1Phi.norm_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ‖D1Phi.ofTestFunctionₗ E Φ μ φ‖ = luxemburgNorm Φ (fun x ↦ ∇ (φ : E → ℝ) x) μ := by
  rw [← Submodule.norm_coe, D1Phi.coe_ofTestFunctionₗ, norm_gradientTestFunctionOrlicz]

/-- Test functions have dense range in `D1Phi E Φ μ`. -/
theorem D1Phi.denseRange_ofTestFunctionₗ : DenseRange (D1Phi.ofTestFunctionₗ E Φ μ) := by
  intro u
  have hu : (u : OrliczSpace E Φ μ) ∈ (d1PhiSubmodule E Φ μ : Set _) := u.property
  rw [coe_d1PhiSubmodule] at hu
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage,
    ← Set.range_comp]
  exact hu

end OfTestFunctionProps

section LocalIntegrability
variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {Ψ : ℝ → ℝ} [hΨ : Fact (IsNFunction Ψ)] {μ : Measure α}

/-- Every element of `OrliczSpace F Ψ μ` is Bochner integrable on any finite-measure set `s`,
with `∫ x in s, ‖u x‖ ∂μ ≤ 2 * ‖u‖ * ‖indicatorConst hs hμs (1 : ℝ)‖`. -/
theorem OrliczSpace.integrableOn_of_measure_ne_top (u : OrliczSpace F Ψ μ) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ (∞ : ℝ≥0∞)) : IntegrableOn u s μ := by
  refine ⟨(OrliczSpace.aestronglyMeasurable u).restrict, ?_⟩
  let ind := OrliczSpace.indicatorConst (Φ := nComplement Ψ) (μ := μ) hs hμs (1 : ℝ)
  have hle := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΨ.out.isYoungFunction
    (OrliczSpace.aestronglyMeasurable u) (OrliczSpace.aestronglyMeasurable ind)
  rw [← toYoungFunction_nComplement hΨ.out] at hle
  have hset : ∫⁻ x in s, ‖u x‖ₑ ∂μ ≤ ∫⁻ x, ‖u x‖ₑ * ‖ind x‖ₑ ∂μ := by
    rw [← lintegral_indicator hs]
    refine lintegral_mono_ae ?_
    filter_upwards [OrliczSpace.coeFn_indicatorConst (Φ := nComplement Ψ) hs hμs (1 : ℝ)]
      with x hxi
    by_cases hxs : x ∈ s
    · simp [hxs, ind, hxi]
    · simp [hxs]
  exact hset.trans_lt (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
    (OrliczSpace.eLuxemburgNorm_lt_top u)) (OrliczSpace.eLuxemburgNorm_lt_top ind)))

/-- Quantitative `L¹(s)` bound for `u : OrliczSpace F Ψ μ` on a finite-measure set `s`. -/
theorem OrliczSpace.setIntegral_norm_le (u : OrliczSpace F Ψ μ) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ (∞ : ℝ≥0∞)) :
    ∫ x in s, ‖u x‖ ∂μ ≤
      2 * ‖OrliczSpace.indicatorConst (Φ := nComplement Ψ) (μ := μ) hs hμs (1 : ℝ)‖ * ‖u‖ := by
  let ind := OrliczSpace.indicatorConst (Φ := nComplement Ψ) (μ := μ) hs hμs (1 : ℝ)
  have h1 := integral_norm_mul_le_two_mul_luxemburgNorm hΨ.out
    (OrliczSpace.memOrlicz u) (OrliczSpace.memOrlicz ind)
  have heq : ∫ x in s, ‖u x‖ ∂μ = ∫ x, ‖u x‖ * ‖ind x‖ ∂μ := by
    rw [← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [OrliczSpace.coeFn_indicatorConst (Φ := nComplement Ψ) hs hμs (1 : ℝ)]
      with x hxi
    by_cases hxs : x ∈ s <;> simp [hxs, ind, hxi]
  rw [← OrliczSpace.norm_def u, ← OrliczSpace.norm_def ind] at h1
  linarith

/-- Continuous linear restriction `OrliczSpace F Ψ μ →L[ℝ] Lp F 1 (μ.restrict s)` on any
measurable set `s` with `μ s ≠ ∞`. -/
def OrliczSpace.toL1RestrictCLM [NormedSpace ℝ F] {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ (∞ : ℝ≥0∞)) : OrliczSpace F Ψ μ →L[ℝ] Lp F 1 (μ.restrict s) :=
  LinearMap.mkContinuous
    { toFun u := (memLp_one_iff_integrable.2
        (OrliczSpace.integrableOn_of_measure_ne_top u hs hμs)).toLp u
      map_add' u v := Lp.ext <| by
        let mu_u := memLp_one_iff_integrable.2
          (OrliczSpace.integrableOn_of_measure_ne_top u hs hμs)
        let mu_v := memLp_one_iff_integrable.2
          (OrliczSpace.integrableOn_of_measure_ne_top v hs hμs)
        let mu_uv := memLp_one_iff_integrable.2
          (OrliczSpace.integrableOn_of_measure_ne_top (u + v) hs hμs)
        filter_upwards [mu_uv.coeFn_toLp, Lp.coeFn_add (mu_u.toLp u) (mu_v.toLp v),
          mu_u.coeFn_toLp, mu_v.coeFn_toLp, ae_restrict_of_ae (OrliczSpace.coeFn_add u v)]
          with x h1 h2 h3 h4 h5
        change (mu_uv.toLp (u + v) : α → F) x =
          ((mu_u.toLp u + mu_v.toLp v : Lp F 1 (μ.restrict s)) : α → F) x
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' c u := Lp.ext <| by
        let mu_u := memLp_one_iff_integrable.2
          (OrliczSpace.integrableOn_of_measure_ne_top u hs hμs)
        let mu_cu := memLp_one_iff_integrable.2
          (OrliczSpace.integrableOn_of_measure_ne_top (c • u) hs hμs)
        filter_upwards [mu_cu.coeFn_toLp, Lp.coeFn_smul c (mu_u.toLp u),
          mu_u.coeFn_toLp, ae_restrict_of_ae (OrliczSpace.coeFn_smul c u)]
          with x h1 h2 h3 h4
        change (mu_cu.toLp (c • u) : α → F) x =
          ((c • mu_u.toLp u : Lp F 1 (μ.restrict s)) : α → F) x
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    (2 * ‖OrliczSpace.indicatorConst (Φ := nComplement Ψ) (μ := μ) hs hμs (1 : ℝ)‖)
    fun u ↦ by
      rw [L1.norm_eq_integral_norm]
      refine (integral_congr_ae ?_).trans_le (OrliczSpace.setIntegral_norm_le u hs hμs)
      filter_upwards [(memLp_one_iff_integrable.2
        (OrliczSpace.integrableOn_of_measure_ne_top u hs hμs)).coeFn_toLp] with x hx
      exact congrArg norm hx

/-- Representative of `OrliczSpace.toL1RestrictCLM hs hμs u` agrees a.e. on `s` with `u`. -/
theorem OrliczSpace.coeFn_toL1RestrictCLM [NormedSpace ℝ F] {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ (∞ : ℝ≥0∞)) (u : OrliczSpace F Ψ μ) :
    ⇑(OrliczSpace.toL1RestrictCLM hs hμs u) =ᵐ[μ.restrict s] u :=
  (memLp_one_iff_integrable.2 (OrliczSpace.integrableOn_of_measure_ne_top u hs hμs)).coeFn_toLp

/-- Every element of `OrliczSpace F Ψ μ` is locally integrable when `μ` is locally finite. -/
theorem OrliczSpace.locallyIntegrable [TopologicalSpace α] [OpensMeasurableSpace α]
    [IsLocallyFiniteMeasure μ] (u : OrliczSpace F Ψ μ) : LocallyIntegrable u μ := fun x ↦ by
  obtain ⟨U, hxU, hU_open, hμU⟩ := μ.exists_isOpen_measure_lt_top x
  exact ⟨U, hU_open.mem_nhds hxU, OrliczSpace.integrableOn_of_measure_ne_top u hU_open.measurableSet
    hμU.ne⟩

end LocalIntegrability

section SobolevEmbedding
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

/-- **The Donaldson–Trudinger Sobolev embedding**
`D1Phi E Φ μ →L[ℝ] OrliczSpace ℝ (sobolevConjugate (Module.finrank ℝ E) Φ) μ`, extending `φ ↦ φ`
from test functions by continuity. -/
def D1Phi.sobolevEmbeddingL
    [hΦs : Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))] :
    D1Phi E Φ μ →L[ℝ] OrliczSpace ℝ (sobolevConjugate (Module.finrank ℝ E) Φ) μ :=
  (testFunctionOrliczₗ E (sobolevConjugate (Module.finrank ℝ E) Φ) μ).extendOfNorm
    (D1Phi.ofTestFunctionₗ E Φ μ)

private lemma D1Phi.norm_testFunctionOrlicz_le {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ‖testFunctionOrliczₗ E (sobolevConjugate (Module.finrank ℝ E) Φ) μ φ‖ ≤
      donaldsonTrudingerConst E μ * ‖D1Phi.ofTestFunctionₗ E Φ μ φ‖ := by
  rw [testFunctionOrliczₗ_apply, norm_testFunctionOrlicz, D1Phi.norm_ofTestFunctionₗ]
  exact luxemburgNorm_sobolevConjugate_le_mul_gradient hN hΦ.out hℓ hℓm hmN hsc φ

/-- `D1Phi.sobolevEmbeddingL` sends `ofTestFunctionₗ φ` to `testFunctionOrlicz φ`. -/
theorem D1Phi.sobolevEmbeddingL_ofTestFunctionₗ {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    D1Phi.sobolevEmbeddingL (D1Phi.ofTestFunctionₗ E Φ μ φ) =
      testFunctionOrlicz E (sobolevConjugate (Module.finrank ℝ E) Φ) μ φ :=
  LinearMap.extendOfNorm_eq (D1Phi.denseRange_ofTestFunctionₗ (E := E) (Φ := Φ) (μ := μ))
    ⟨donaldsonTrudingerConst E μ, D1Phi.norm_testFunctionOrlicz_le hN hℓ hℓm hmN hsc⟩ φ

/-- **Donaldson–Trudinger inequality on `D1Phi E Φ μ`**:
`‖sobolevEmbeddingL u‖ ≤ donaldsonTrudingerConst E μ * ‖u‖`. -/
theorem D1Phi.norm_sobolevEmbeddingL_le {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (u : D1Phi E Φ μ) :
    ‖D1Phi.sobolevEmbeddingL u‖ ≤ donaldsonTrudingerConst E μ * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (D1Phi.denseRange_ofTestFunctionₗ (E := E) (Φ := Φ) (μ := μ))
    _ (D1Phi.norm_testFunctionOrlicz_le hN hℓ hℓm hmN hsc) u

private lemma D1Phi.continuous_weakDerivPairing
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (φ : 𝓓((⊤ : Opens E), ℝ)) (w : E) :
    Continuous fun u : D1Phi E Φ μ ↦
      (∫ x, lineDeriv ℝ (φ : E → ℝ) x w * D1Phi.sobolevEmbeddingL u x ∂μ) +
        ∫ x, (φ : E → ℝ) x * ⟪(u : OrliczSpace E Φ μ) x, w⟫_ℝ ∂μ := by
  set Φs := sobolevConjugate (Module.finrank ℝ E) Φ
  let dφ : 𝓓((⊤ : Opens E), ℝ) := TestFunction.lineDerivCLM ℝ w φ
  have hdφ : (dφ : E → ℝ) = fun x ↦ lineDeriv ℝ (φ : E → ℝ) x w :=
    funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
  have hmem_φw : MemOrlicz (toYoungFunction (nComplement Φ)) (fun x ↦ (φ : E → ℝ) x • w) μ := by
    obtain ⟨M, hM, hbd, _⟩ := (φ.contDiff.of_le (by simp)
      |>.exists_abs_le_and_norm_gradient_le φ.hasCompactSupport)
    have hfin : μ (tsupport (φ : E → ℝ)) ≠ (∞ : ℝ≥0∞) :=
      φ.hasCompactSupport.isCompact.measure_lt_top.ne
    have hbd_w : ∀ x : E, ‖(φ : E → ℝ) x • w‖ ≤ M * ‖w‖ := fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg w)
    exact memOrlicz_of_bdd_support (Φ := nComplement Φ)
      (φ.continuous.smul continuous_const).aestronglyMeasurable
      φ.hasCompactSupport.isCompact.measurableSet hfin (mul_nonneg hM (norm_nonneg w)) hbd_w
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  let v₁ : OrliczSpace ℝ (nComplement Φs) μ := testFunctionOrlicz E (nComplement Φs) μ dφ
  let v₂ : OrliczSpace E (nComplement Φ) μ := hmem_φw.toOrliczSpace (fun x ↦ (φ : E → ℝ) x • w)
  let L : D1Phi E Φ μ →L[ℝ] ℝ :=
    (OrliczSpace.orliczPairing.flip v₁).comp D1Phi.sobolevEmbeddingL +
      (OrliczSpace.orliczPairing.flip v₂).comp (D1Phi E Φ μ).subtypeL
  refine L.continuous.congr fun u ↦ ?_
  simp only [L, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, OrliczSpace.orliczPairing_apply, Submodule.subtypeL_apply]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_testFunctionOrlicz (μ := μ) (Φ := nComplement Φs) dφ] with x hx
    simp [v₁, hx, hdφ]
  · refine integral_congr_ae ?_
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace hmem_φw] with x hx
    rw [show v₂ x = (φ : E → ℝ) x • w from hx, real_inner_smul_right]

/-- **Every element `u ∈ D1Phi E Φ μ` is the weak Fréchet gradient of `sobolevEmbeddingL u`.** -/
theorem D1Phi.hasWeakFDerivOn_sobolevEmbeddingL {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))]
    (u : D1Phi E Φ μ) :
    TauCeti.HasWeakFDerivOn μ ⊤ (D1Phi.sobolevEmbeddingL u)
      (fun x ↦ innerSL ℝ ((u : OrliczSpace E Φ μ) x)) := by
  have hibp : ∀ (φ : 𝓓((⊤ : Opens E), ℝ)) (w : E),
      (∫ x, lineDeriv ℝ (φ : E → ℝ) x w * D1Phi.sobolevEmbeddingL u x ∂μ) +
        ∫ x, (φ : E → ℝ) x * ⟪(u : OrliczSpace E Φ μ) x, w⟫_ℝ ∂μ = 0 := fun φ w ↦ by
    refine (D1Phi.denseRange_ofTestFunctionₗ (E := E) (Φ := Φ) (μ := μ)).induction_on u
      (isClosed_eq (D1Phi.continuous_weakDerivPairing φ w) continuous_const) fun ψ ↦ ?_
    have h := ((TauCeti.hasWeakFDerivOn_testFunction (μ := μ) ψ).hasWeakLineDerivOn
      w).integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [D1Phi.sobolevEmbeddingL_ofTestFunctionₗ hN hℓ hℓm hmN hsc, D1Phi.coe_ofTestFunctionₗ,
      ← eq_neg_iff_add_eq_zero]
    refine (integral_congr_ae ?_).trans (h.trans (neg_inj.2 (integral_congr_ae ?_)))
    · filter_upwards [coeFn_testFunctionOrlicz (μ := μ)
        (Φ := sobolevConjugate (Module.finrank ℝ E) Φ) ψ] with x hx
      rw [hx, smul_eq_mul]
    · filter_upwards [coeFn_gradientTestFunctionOrlicz (μ := μ) (Φ := Φ) ψ] with x hx
      rw [hx, innerSL_apply_apply, smul_eq_mul]
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro w
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance,
    (OrliczSpace.locallyIntegrable (D1Phi.sobolevEmbeddingL u)).locallyIntegrableOn _, ?_,
    fun φ ↦ ?_⟩
  · exact ((innerSL ℝ w).locallyIntegrableOn_comp
      ((OrliczSpace.locallyIntegrable (u : OrliczSpace E Φ μ)).locallyIntegrableOn _)).congr
      (Eventually.of_forall fun x ↦ by
        simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm])
  · rw [eq_neg_iff_add_eq_zero]
    simpa only [smul_eq_mul, innerSL_apply_apply] using hibp φ w

/-- **Injectivity of `D1Phi.sobolevEmbeddingL`**: an element of `D1Phi E Φ μ` is uniquely
determined by its image in `OrliczSpace ℝ Φ_* μ`. -/
theorem D1Phi.sobolevEmbeddingL_injective {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    [Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ))] :
    Function.Injective (D1Phi.sobolevEmbeddingL (E := E) (Φ := Φ) (μ := μ)) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  have hzero : (D1Phi.sobolevEmbeddingL u : E → ℝ) =ᵐ[μ.restrict (⊤ : Opens E)] 0 := by
    rw [Opens.coe_top, Measure.restrict_univ, hu]; exact OrliczSpace.coeFn_zero
  have hae := ((D1Phi.hasWeakFDerivOn_sobolevEmbeddingL hN hℓ hℓm hmN hsc u).congr_ae hzero).ae_eq
    (TauCeti.hasWeakFDerivOn_zero (μ := μ) (Ω := ⊤))
  rw [Opens.coe_top, Measure.restrict_univ] at hae
  apply Subtype.ext; apply OrliczSpace.ext
  filter_upwards [hae, OrliczSpace.coeFn_zero (E := E) (Φ := Φ) (μ := μ)] with x hx h0
  have hux : (u : OrliczSpace E Φ μ) x = 0 := by
    simpa [innerSL_apply_norm] using congrArg norm hx
  rw [hux, Submodule.coe_zero, h0, Pi.zero_apply]

end SobolevEmbedding
end D1PhiSpace

section TranslationAndMollification

section TranslationIsometry
variable {E F : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddRightInvariant]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

omit [NormedSpace ℝ F] in
private lemma eLuxemburgNorm_compMeasurePreserving_add_right (h : E) (f : E →ₘ[μ] F) :
    eLuxemburgNorm (toYoungFunction Φ)
      (f.compMeasurePreserving (· + h) (measurePreserving_add_right μ h)) μ =
      eLuxemburgNorm (toYoungFunction Φ) f μ := by
  have hmp := measurePreserving_add_right μ h
  rw [eLuxemburgNorm_congr_ae (f.coeFn_compMeasurePreserving hmp),
    eLuxemburgNorm_def, eLuxemburgNorm_def]
  congr 1; ext c; congr 1; ext _
  have hmeas : AEMeasurable (fun y ↦ toYoungFunction Φ (‖f y‖₊ / c)) μ :=
    hΦ.out.isYoungFunction.measurable.comp_aemeasurable
      (f.aestronglyMeasurable.nnNorm.aemeasurable.div_const c)
  rw [show (fun x ↦ toYoungFunction Φ (‖(f ∘ (· + h)) x‖₊ / c)) =
      fun x ↦ toYoungFunction Φ (‖f (x + h)‖₊ / c) from rfl,
    lintegral_add_right_eq_self (fun y ↦ toYoungFunction Φ (‖f y‖₊ / c)) h]

/-- Right-translation `f ↦ f (· + h)` on `OrliczSpace F Φ μ` as a linear isometric equivalence. -/
def OrliczSpace.translateₗᵢ (h : E) :
    OrliczSpace F Φ μ ≃ₗᵢ[ℝ] OrliczSpace F Φ μ where
  toFun f := ⟨f.val.compMeasurePreserving (· + h) (measurePreserving_add_right μ h), by
    rw [OrliczSpace.mem_iff, eLuxemburgNorm_compMeasurePreserving_add_right]
    exact OrliczSpace.eLuxemburgNorm_lt_top f⟩
  invFun f := ⟨f.val.compMeasurePreserving (· + -h) (measurePreserving_add_right μ (-h)), by
    rw [OrliczSpace.mem_iff, eLuxemburgNorm_compMeasurePreserving_add_right]
    exact OrliczSpace.eLuxemburgNorm_lt_top f⟩
  left_inv f := Subtype.ext <| by
    dsimp only
    rw [← AEEqFun.compMeasurePreserving_comp,
      AEEqFun.compMeasurePreserving_congr _ _ measurable_id
        (Eventually.of_forall fun x ↦ by simp),
      AEEqFun.compMeasurePreserving_id]
  right_inv f := Subtype.ext <| by
    dsimp only
    rw [← AEEqFun.compMeasurePreserving_comp,
      AEEqFun.compMeasurePreserving_congr _ _ measurable_id
        (Eventually.of_forall fun x ↦ by simp),
      AEEqFun.compMeasurePreserving_id]
  map_add' f g := OrliczSpace.ext <| by
    dsimp only
    have hmp := measurePreserving_add_right μ h
    let tf : OrliczSpace F Φ μ := ⟨f.val.compMeasurePreserving (· + h) hmp, by
      rw [OrliczSpace.mem_iff, eLuxemburgNorm_compMeasurePreserving_add_right]
      exact OrliczSpace.eLuxemburgNorm_lt_top f⟩
    let tg : OrliczSpace F Φ μ := ⟨g.val.compMeasurePreserving (· + h) hmp, by
      rw [OrliczSpace.mem_iff, eLuxemburgNorm_compMeasurePreserving_add_right]
      exact OrliczSpace.eLuxemburgNorm_lt_top g⟩
    filter_upwards [(f + g).val.coeFn_compMeasurePreserving hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp (OrliczSpace.coeFn_add f g),
      OrliczSpace.coeFn_add tf tg,
      f.val.coeFn_compMeasurePreserving hmp, g.val.coeFn_compMeasurePreserving hmp]
      with x h1 h2 h3 h4 h5
    exact h1.trans (h2.trans ((congr_arg₂ (· + ·) h4.symm h5.symm).trans h3.symm))
  map_smul' c f := OrliczSpace.ext <| by
    dsimp only
    have hmp := measurePreserving_add_right μ h
    let tf : OrliczSpace F Φ μ := ⟨f.val.compMeasurePreserving (· + h) hmp, by
      rw [OrliczSpace.mem_iff, eLuxemburgNorm_compMeasurePreserving_add_right]
      exact OrliczSpace.eLuxemburgNorm_lt_top f⟩
    filter_upwards [(c • f).val.coeFn_compMeasurePreserving hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp (OrliczSpace.coeFn_smul c f),
      OrliczSpace.coeFn_smul c tf,
      f.val.coeFn_compMeasurePreserving hmp] with x h1 h2 h3 h4
    exact h1.trans (h2.trans ((congrArg (c • ·) h4.symm).trans h3.symm))
  norm_map' f := by
    change ‖(⟨f.val.compMeasurePreserving (· + h) (measurePreserving_add_right μ h), _⟩ :
      OrliczSpace F Φ μ)‖ = ‖f‖
    rw [OrliczSpace.norm_def, OrliczSpace.norm_def, luxemburgNorm_def, luxemburgNorm_def]
    exact congrArg ENNReal.toReal (eLuxemburgNorm_compMeasurePreserving_add_right h f.val)

/-- `OrliczSpace.translateₗᵢ h f` agrees `μ`-a.e. with `f ∘ (· + h)`. -/
theorem OrliczSpace.coeFn_translateₗᵢ (h : E) (f : OrliczSpace F Φ μ) :
    ⇑(OrliczSpace.translateₗᵢ (μ := μ) h f) =ᵐ[μ] f ∘ (· + h) :=
  f.val.coeFn_compMeasurePreserving (measurePreserving_add_right μ h)

@[simp]
theorem OrliczSpace.translateₗᵢ_zero (f : OrliczSpace F Φ μ) :
    OrliczSpace.translateₗᵢ (μ := μ) 0 f = f := by
  apply OrliczSpace.ext
  filter_upwards [OrliczSpace.coeFn_translateₗᵢ (μ := μ) 0 f] with x hx
  simpa using hx

theorem OrliczSpace.translateₗᵢ_indicatorConst {s : Set E} (hs : MeasurableSet s)
    (hμs : μ s ≠ (∞ : ℝ≥0∞)) (c : F) (h : E) :
    OrliczSpace.translateₗᵢ (μ := μ) h (OrliczSpace.indicatorConst (Φ := Φ) hs hμs c) =
      OrliczSpace.indicatorConst (Φ := Φ) (hs.preimage (measurable_add_const h))
        (by rwa [(measurePreserving_add_right μ h).measure_preimage hs.nullMeasurableSet]) c := by
  apply OrliczSpace.ext
  have hmp := measurePreserving_add_right μ h
  filter_upwards
    [OrliczSpace.coeFn_translateₗᵢ (μ := μ) h (OrliczSpace.indicatorConst (Φ := Φ) hs hμs c),
    hmp.quasiMeasurePreserving.ae_eq_comp (OrliczSpace.coeFn_indicatorConst (Φ := Φ) hs hμs c),
    OrliczSpace.coeFn_indicatorConst (Φ := Φ) (hs.preimage (measurable_add_const h))
      (by rwa [hmp.measure_preimage hs.nullMeasurableSet]) c] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

end TranslationIsometry

section StrongContinuityAndBump
variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

private lemma continuous_translateₗᵢ_indicatorConst {s : Set E} (hs : MeasurableSet s)
    (hμs : μ s ≠ (∞ : ℝ≥0∞)) (c : F) :
    Continuous fun h : E ↦
      OrliczSpace.translateₗᵢ (μ := μ) h (OrliczSpace.indicatorConst (Φ := Φ) hs hμs c) := by
  rw [Metric.continuous_iff]
  intro h₀ ε hε
  let T : E → C(E, E) := fun h ↦ ⟨fun x ↦ x + h, continuous_id.add continuous_const⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <|
    continuous_add.comp (continuous_snd.prodMk continuous_fst)
  have hsymm : Tendsto (fun h : E ↦ μ ((T h ⁻¹' s) ∆ (T h₀ ⁻¹' s))) (𝓝 h₀) (𝓝 0) :=
    tendsto_measure_symmDiff_preimage_nhds_zero (hT.tendsto h₀)
      (Eventually.of_forall fun h ↦ measurePreserving_add_right μ h)
      (measurePreserving_add_right μ h₀) hs.nullMeasurableSet hμs
  have hmeas_h : ∀ h : E, MeasurableSet ((· + h) ⁻¹' s) :=
    fun h ↦ hs.preimage (measurable_add_const h)
  have hfin_h : ∀ h : E, μ ((· + h) ⁻¹' s) ≠ (∞ : ℝ≥0∞) := fun h ↦ by
    rwa [(measurePreserving_add_right μ h).measure_preimage hs.nullMeasurableSet]
  have hfin_sd : ∀ h : E, μ (((· + h) ⁻¹' s) ∆ ((· + h₀) ⁻¹' s)) ≠ (∞ : ℝ≥0∞) := fun h ↦
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin_h h, hfin_h h₀⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
  have htend := OrliczSpace.tendsto_norm_indicatorConst_of_tendsto_measure (Φ := Φ)
    (fun h ↦ (hmeas_h h).symmDiff (hmeas_h h₀)) hfin_sd hsymm c
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 htend ε hε)
  refine ⟨r, hr, fun h hh ↦ ?_⟩
  have hnorm_lt := hball hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
    OrliczSpace.norm_indicatorConst] at hnorm_lt
  rw [dist_eq_norm, OrliczSpace.translateₗᵢ_indicatorConst, OrliczSpace.translateₗᵢ_indicatorConst,
    OrliczSpace.norm_indicatorConst_sub_indicatorConst]
  exact hnorm_lt

/-- **Strong continuity of translation on `OrliczSpace F Φ μ` under global `Δ₂`**. -/
theorem OrliczSpace.continuous_translateₗᵢ (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    (f : OrliczSpace F Φ μ) :
    Continuous fun h : E ↦ OrliczSpace.translateₗᵢ (μ := μ) h f := by
  let S : Submodule ℝ (OrliczSpace F Φ μ) := Submodule.span ℝ
    {g : OrliczSpace F Φ μ | ∃ (s : Set E) (hs : MeasurableSet s) (hμs : μ s ≠ (∞ : ℝ≥0∞)) (c : F),
      g = OrliczSpace.indicatorConst hs hμs c}
  have hcont_S : ∀ g ∈ S, Continuous fun h : E ↦ OrliczSpace.translateₗᵢ (μ := μ) h g := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨s, hs, hμs, c, rfl⟩
      exact continuous_translateₗᵢ_indicatorConst hs hμs c
    · simpa [map_zero] using continuous_const
    · intro x y _ _ ihx ihy
      have hfun : (fun h : E ↦ OrliczSpace.translateₗᵢ (μ := μ) h (x + y)) =
          fun h : E ↦ OrliczSpace.translateₗᵢ (μ := μ) h x +
            OrliczSpace.translateₗᵢ (μ := μ) h y :=
        funext fun h ↦ map_add (OrliczSpace.translateₗᵢ (μ := μ) h) x y
      rw [hfun]
      exact continuous_add.comp (ihx.prodMk ihy)
    · intro r x _ ihx
      have hfun : (fun h : E ↦ OrliczSpace.translateₗᵢ (μ := μ) h (r • x)) =
          fun h : E ↦ r • OrliczSpace.translateₗᵢ (μ := μ) h x :=
        funext fun h ↦ map_smul (OrliczSpace.translateₗᵢ (μ := μ) h) r x
      rw [hfun]
      exact (continuous_const_smul r).comp ihx
  rw [continuous_iff_continuousAt]; intro h₀
  rw [Metric.continuousAt_iff]; intro ε hε
  have hdense : f ∈ closure (S : Set (OrliczSpace F Φ μ)) := by
    change f ∈ (orliczClosure F Φ μ : Set (OrliczSpace F Φ μ))
    rw [OrliczSpace.orliczClosure_eq_top hΔ2]; trivial
  obtain ⟨g, hgS, hfg⟩ := Metric.mem_closure_iff.1 hdense (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 ((hcont_S g hgS).continuousAt) (ε / 3)
    (by positivity)
  refine ⟨δ, hδ, fun {h} hh ↦ ?_⟩
  have h1 : dist (OrliczSpace.translateₗᵢ (μ := μ) h f)
      (OrliczSpace.translateₗᵢ (μ := μ) h g) < ε / 3 := by
    rwa [(OrliczSpace.translateₗᵢ (μ := μ) h).isometry.dist_eq]
  have h3 : dist (OrliczSpace.translateₗᵢ (μ := μ) h₀ g)
      (OrliczSpace.translateₗᵢ (μ := μ) h₀ f) < ε / 3 := by
    rw [dist_comm, (OrliczSpace.translateₗᵢ (μ := μ) h₀).isometry.dist_eq]; exact hfg
  linarith [dist_triangle4 (OrliczSpace.translateₗᵢ (μ := μ) h f)
    (OrliczSpace.translateₗᵢ (μ := μ) h g) (OrliczSpace.translateₗᵢ (μ := μ) h₀ g)
    (OrliczSpace.translateₗᵢ (μ := μ) h₀ f), hδg hh]

/-- Normalized bump mollification operator on `OrliczSpace F Φ μ` when `Φ` satisfies `Δ₂`. -/
def OrliczSpace.normedBumpL (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    (φ : ContDiffBump (0 : E)) : OrliczSpace F Φ μ →L[ℝ] OrliczSpace F Φ μ :=
  TauCeti.normedBumpAverageL φ μ (OrliczSpace.translateₗᵢ (μ := μ))
    (OrliczSpace.continuous_translateₗᵢ hΔ2)

/-- `OrliczSpace.normedBumpL` converges strongly to the identity as bump radii tend to `0`. -/
theorem OrliczSpace.tendsto_normedBumpL [CompleteSpace F]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) {I : Type*} {l : Filter I}
    {φ : I → ContDiffBump (0 : E)} (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (f : OrliczSpace F Φ μ) :
    Tendsto (fun i ↦ OrliczSpace.normedBumpL hΔ2 (φ i) f) l (𝓝 f) := by
  simpa only [OrliczSpace.normedBumpL, OrliczSpace.translateₗᵢ_zero] using
    TauCeti.tendsto_normedBumpAverageL (F := OrliczSpace F Φ μ) hφ μ
      (OrliczSpace.translateₗᵢ (μ := μ)) (OrliczSpace.continuous_translateₗᵢ hΔ2) f

/-- When `f ∈ OrliczSpace F Φ μ` is also globally integrable (`MemLp f 1 μ`), its Orlicz bump
average `OrliczSpace.normedBumpL hΔ2 φ f` agrees `μ`-a.e. with the classical convolution
`φ.normed μ ⋆[lsmul ℝ ℝ, μ] f`. -/
theorem OrliczSpace.normedBumpL_ae_eq_convolution [CompleteSpace F]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) (φ : ContDiffBump (0 : E))
    (f : OrliczSpace F Φ μ) (hf1 : MemLp f 1 μ) :
    ⇑(OrliczSpace.normedBumpL hΔ2 φ f) =ᵐ[μ] φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs hμs ↦ OrliczSpace.integrableOn_of_measure_ne_top _ hs hμs.ne)
    (fun s _ hμs ↦ ?_) (fun s hs hμs ↦ ?_)
  · have h := (Integrable.convolution_integrand_restrict φ.integrable_normed hf1
      hμs).integral_prod_left
    simp only [Function.uncurry_apply_pair] at h
    exact h.congr (Eventually.of_forall fun _ ↦ convolution_lsmul.symm)
  · let S : OrliczSpace F Φ μ →L[ℝ] F :=
      (L1.integralCLM (α := E) (E := F) (μ := μ.restrict s)).comp
        (OrliczSpace.toL1RestrictCLM hs hμs.ne)
    have hS_apply : ∀ g : OrliczSpace F Φ μ, S g = ∫ x in s, g x ∂μ := fun g ↦ by
      dsimp [S]
      rw [← L1.integral_eq, L1.integral_eq_integral]
      exact integral_congr_ae (OrliczSpace.coeFn_toL1RestrictCLM hs hμs.ne g)
    calc ∫ x in s, OrliczSpace.normedBumpL hΔ2 φ f x ∂μ
        = S (OrliczSpace.normedBumpL hΔ2 φ f) := (hS_apply _).symm
      _ = ∫ t, φ.normed μ t • S (OrliczSpace.translateₗᵢ (μ := μ) (-t) f) ∂μ :=
          TauCeti.map_normedBumpAverageL S φ μ (OrliczSpace.translateₗᵢ (μ := μ))
            (OrliczSpace.continuous_translateₗᵢ hΔ2) f
      _ = ∫ t, ∫ x in s, φ.normed μ t • f (x - t) ∂μ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [hS_apply, ← integral_smul]
          refine integral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [OrliczSpace.coeFn_translateₗᵢ (μ := μ) (-t) f] with x hx
          rw [hx, Function.comp_apply, sub_eq_add_neg]
      _ = ∫ x in s, (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x ∂μ := by
          rw [← integral_integral_swap
            (Integrable.convolution_integrand_restrict φ.integrable_normed hf1 hμs)]
          simp only [convolution_lsmul]

end StrongContinuityAndBump

end TranslationAndMollification
end MeasureTheory
