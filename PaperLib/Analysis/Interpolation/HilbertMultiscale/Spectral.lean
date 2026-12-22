module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Density
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Lebesgue
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Bochner
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.ExponentialPartition
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.FiniteSum
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.KMethod
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Matrix
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.PiLp
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Swap
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SimpleCore

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin

/-!
# Hilbert-Space Quadratic Real Interpolation and Spectral Scale Diagonalization

Real `(θ, 2)` interpolation of compatible couples via the quadratic Peetre `K₂`-functional, exact
spectral `K₂`-diagonalization and continuous linear equivalence for weighted `ℓ²` Hilbert spectral
scales, and bivariate product-scale intersection equivalences.

## Main declarations

- `TauCeti.CompatibleCouple.kFunctionalSq`, `TauCeti.CompatibleCouple.kMethodSqENorm`,
  `TauCeti.CompatibleCouple.kMethodSqENorm_le_kMethodENorm_two`,
  `TauCeti.CompatibleCouple.kMethodENorm_two_le_sqrt_two_mul_kMethodSqENorm`,
  `TauCeti.CompatibleCouple.mem_kMethod_two_iff_kMethodSqENorm_lt_top`
- `lp.spectralScaleEnergy`, `lp.spectralScaleENormSq`, `lp.spectralScaleCouple`,
  `lp.spectralKMinimizer`, `lp.weighted_sq_add_mul_sq_eq`,
  `lp.kFunctionalSq_spectralScaleCouple_eq`, `lp.kFunctionalSq_spectralScaleCouple_one_zero`,
  `lp.integral_Ioi_spectralKernel`, `lp.lintegral_multHaar_spectralKernel`,
  `lp.kMethodSqENorm_sq_spectralScaleCouple_eq`, `lp.mem_kMethod_spectralScaleCouple_iff`,
  `lp.norm_sq_kMethodSpace_spectralScaleCouple_bounds`, `lp.spectralScaleKMethodEquiv`
- `Real.two_rpow_sub_one_mul_add_rpow_bounds`, `lp.bivariateSpectralWeight`,
  `lp.bivariateSpectralScale_equiv`, `lp.norm_sq_kMethodSpace_bivariateSpectralWeight_bounds`
- `lp.witness_spectralScaleCouple_kMethod_l2`
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal lp

/-! ### 1. Quadratic `K₂`-Functional and `(θ, 2)` Real Interpolation Comparison -/

namespace TauCeti.CompatibleCouple

section QuadraticKFunctional

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V)

/-- Squared quadratic Peetre `K₂`-functional
`K₂(t, u)^2 = inf {‖x₀‖^2 + t^2 ‖x₁‖^2 | u = x₀ + x₁}` on the sum space of a compatible couple. -/
def kFunctionalSq (t : ℝ) (u : C.SumSpace) : ℝ :=
  ⨅ x : {x : X₀ × X₁ // C.fstToSum x.1 + C.sndToSum x.2 = u}, ‖x.val.1‖ ^ 2 + t ^ 2 * ‖x.val.2‖ ^ 2

theorem kFunctionalSq_def (t : ℝ) (u : C.SumSpace) :
    C.kFunctionalSq t u =
      ⨅ x : {x : X₀ × X₁ // C.fstToSum x.1 + C.sndToSum x.2 = u},
        ‖x.val.1‖ ^ 2 + t ^ 2 * ‖x.val.2‖ ^ 2 :=
  (rfl)

/-- Quadratic `(θ, 2)` real-method extended norm
`(∫_{0}^{∞} t^(-2θ) K₂(t, u)^2 dt / t)^(1 / 2)` in `[0, ∞]`. -/
def kMethodSqENorm (θ : ℝ) (u : C.SumSpace) : ℝ≥0∞ :=
  (∫⁻ t, ENNReal.ofReal (t ^ (-(2 * θ)) * C.kFunctionalSq t u) ∂TauCeti.multHaar) ^ (1 / 2 : ℝ)

theorem kMethodSqENorm_def (θ : ℝ) (u : C.SumSpace) :
    C.kMethodSqENorm θ u =
      (∫⁻ t, ENNReal.ofReal (t ^ (-(2 * θ)) * C.kFunctionalSq t u) ∂TauCeti.multHaar) ^
        (1 / 2 : ℝ) :=
  (rfl)

variable {C} {t : ℝ} {u : C.SumSpace}

/-- Every decomposition `u = x₀ + x₁` bounds `K₂(t, u)^2` above by `‖x₀‖^2 + t^2 ‖x₁‖^2`. -/
theorem kFunctionalSq_le {x₀ : X₀} {x₁ : X₁} (h : C.fstToSum x₀ + C.sndToSum x₁ = u) :
    C.kFunctionalSq t u ≤ ‖x₀‖ ^ 2 + t ^ 2 * ‖x₁‖ ^ 2 := by
  rw [kFunctionalSq_def]
  exact ciInf_le (f := fun x : {x : X₀ × X₁ // C.fstToSum x.1 + C.sndToSum x.2 = u} ↦
    ‖x.val.1‖ ^ 2 + t ^ 2 * ‖x.val.2‖ ^ 2) ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩ ⟨(x₀, x₁), h⟩

/-- Greatest-lower-bound characterization of `K₂(t, u)^2`. -/
theorem le_kFunctionalSq_iff {r : ℝ} :
    r ≤ C.kFunctionalSq t u ↔
      ∀ x₀ x₁, C.fstToSum x₀ + C.sndToSum x₁ = u → r ≤ ‖x₀‖ ^ 2 + t ^ 2 * ‖x₁‖ ^ 2 := by
  refine ⟨fun hr x₀ x₁ h ↦ hr.trans (kFunctionalSq_le h), fun H ↦ ?_⟩
  obtain ⟨x₀, x₁, hx⟩ := C.exists_fstToSum_add_sndToSum_eq u
  have : Nonempty {x : X₀ × X₁ // C.fstToSum x.1 + C.sndToSum x.2 = u} := ⟨⟨(x₀, x₁), hx⟩⟩
  exact le_ciInf fun x ↦ H x.val.1 x.val.2 x.property

/-- Nonnegativity of `K₂(t, u)^2`. -/
theorem kFunctionalSq_nonneg : 0 ≤ C.kFunctionalSq t u :=
  le_kFunctionalSq_iff.2 fun _ _ _ ↦ by positivity

@[simp, grind =] theorem kFunctionalSq_zero : C.kFunctionalSq t 0 = 0 :=
  le_antisymm ((kFunctionalSq_le (x₀ := 0) (x₁ := 0) (by simp)).trans_eq (by simp))
    kFunctionalSq_nonneg

@[simp, grind =] theorem kMethodSqENorm_zero (θ : ℝ) : C.kMethodSqENorm θ 0 = 0 := by
  simp [kMethodSqENorm_def]

/-- Lower comparison `K₂(t, u)^2 ≤ K(t, u)^2` for `t ≥ 0`. -/
theorem kFunctionalSq_le_sq_kFunctional (ht : 0 ≤ t) (u : C.SumSpace) :
    C.kFunctionalSq t u ≤ (C.kFunctional t u) ^ 2 := by
  have hle : Real.sqrt (C.kFunctionalSq t u) ≤ C.kFunctional t u :=
    (le_kFunctional_iff ht).2 fun x₀ x₁ h ↦
      (Real.sqrt_le_sqrt (kFunctionalSq_le (t := t) h)).trans <| Real.sqrt_le_iff.2
        ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg x₀) (mul_nonneg ht (norm_nonneg x₁))]⟩
  exact (Real.sq_sqrt kFunctionalSq_nonneg).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2)

/-- Upper comparison `K(t, u)^2 ≤ 2 K₂(t, u)^2` for `t ≥ 0`. -/
theorem sq_kFunctional_le_two_mul_kFunctionalSq (ht : 0 ≤ t) (u : C.SumSpace) :
    (C.kFunctional t u) ^ 2 ≤ 2 * C.kFunctionalSq t u := by
  have hdiv : (C.kFunctional t u) ^ 2 / 2 ≤ C.kFunctionalSq t u :=
    le_kFunctionalSq_iff.2 fun x₀ x₁ h ↦ by
      have hsq := pow_le_pow_left₀ (kFunctional_nonneg ht) (kFunctional_le ht h) 2
      nlinarith [sq_nonneg (‖x₀‖ - t * ‖x₁‖)]
  linarith

/-- Monotonicity of `t ↦ K₂(t, u)^2` on `[0, ∞)`. -/
theorem kFunctionalSq_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (u : C.SumSpace) :
    C.kFunctionalSq s u ≤ C.kFunctionalSq t u :=
  le_kFunctionalSq_iff.2 fun x₀ x₁ h ↦ (kFunctionalSq_le (t := s) h).trans <| by gcongr

private lemma measurable_rpow_mul_kFunctionalSq (θ : ℝ) (u : C.SumSpace) :
    Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(2 * θ)) * C.kFunctionalSq t u) := by
  have hmono : Monotone fun r : ℝ ↦ C.kFunctionalSq (max r 0) u := fun _ _ hab ↦
    kFunctionalSq_mono (le_max_right _ _) (max_le_max_right 0 hab) u
  have habs : (fun t : ℝ ↦ C.kFunctionalSq t u) = (fun r : ℝ ↦ C.kFunctionalSq (max r 0) u) ∘ abs :=
    funext fun t ↦ by simp only [Function.comp_apply, max_eq_left (abs_nonneg t), kFunctionalSq_def,
      sq_abs]
  exact ENNReal.measurable_ofReal.comp <|
    (measurable_id.pow_const _).mul (habs ▸ hmono.measurable.comp continuous_abs.measurable)

private lemma ae_enorm_sq_kFunctional (θ : ℝ) (u : C.SumSpace) :
    ∀ᵐ t ∂TauCeti.multHaar,
      ‖t ^ (-θ) * C.kFunctional t u‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (t ^ (-(2 * θ)) * (C.kFunctional t u) ^ 2) := by
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht
  have hnn : 0 ≤ t ^ (-θ) * C.kFunctional t u :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le)
  rw [Real.eNorm_of_nonneg hnn, ENNReal.ofReal_rpow_of_nonneg hnn two_pos.le, Real.rpow_two,
    mul_pow, ← Real.rpow_natCast (t ^ (-θ)) 2, ← Real.rpow_mul ht.le,
    show -θ * (2 : ℕ) = -(2 * θ) by push_cast; ring]

/-- Lower bound `kMethodSqENorm θ u ≤ kMethodENorm θ 2 u`. -/
theorem kMethodSqENorm_le_kMethodENorm_two (θ : ℝ) (u : C.SumSpace) :
    C.kMethodSqENorm θ u ≤ C.kMethodENorm θ 2 u := by
  rw [kMethodSqENorm_def, kMethodENorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_rpow_neg_mul_kFunctional θ u)]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [TauCeti.ae_pos_multHaar, ae_enorm_sq_kFunctional θ u] with t ht he
  rw [he]
  exact ENNReal.ofReal_le_ofReal <|
    mul_le_mul_of_nonneg_left (kFunctionalSq_le_sq_kFunctional ht.le u) (Real.rpow_nonneg ht.le _)

/-- Upper bound `kMethodENorm θ 2 u ≤ √2 * kMethodSqENorm θ u`. -/
theorem kMethodENorm_two_le_sqrt_two_mul_kMethodSqENorm (θ : ℝ) (u : C.SumSpace) :
    C.kMethodENorm θ 2 u ≤ ENNReal.ofReal (Real.sqrt 2) * C.kMethodSqENorm θ u := by
  rw [kMethodSqENorm_def, kMethodENorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_rpow_neg_mul_kFunctional θ u)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have h2 : ENNReal.ofReal (Real.sqrt 2) = (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h2, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← lintegral_const_mul _ (measurable_rpow_mul_kFunctionalSq θ u)]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [TauCeti.ae_pos_multHaar, ae_enorm_sq_kFunctional θ u] with t ht he
  rw [he, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
  exact ENNReal.ofReal_le_ofReal <| by
    nlinarith [sq_kFunctional_le_two_mul_kFunctionalSq ht.le u, Real.rpow_nonneg ht.le (-(2 * θ))]

/-- Membership in `(X₀, X₁)_{θ, 2}` is equivalent to finiteness of `kMethodSqENorm θ u`. -/
theorem mem_kMethod_two_iff_kMethodSqENorm_lt_top (θ : ℝ) {u : C.SumSpace} :
    u ∈ C.kMethod θ 2 ↔ C.kMethodSqENorm θ u < ∞ := by
  rw [mem_kMethod_iff]
  exact ⟨fun h ↦ (kMethodSqENorm_le_kMethodENorm_two θ u).trans_lt h,
    fun h ↦ (kMethodENorm_two_le_sqrt_two_mul_kMethodSqENorm θ u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

end QuadraticKFunctional

end TauCeti.CompatibleCouple

/-! ### 2. Spectral Scale Energy, Exact `K₂`-Diagonalization, and `(θ, 2)` Interpolation -/

namespace lp

section SpectralDiagonalization

variable {ι : Type*}

/-- Weighted `ℓ²` Hilbert spectral scale energy `∑' i, (lam i)^s * (c i)^2` in `ℝ` (use with
explicit `Summable` guard; see `spectralScaleENormSq` for the unconditional `[0, ∞]` version). -/
def spectralScaleEnergy (lam : ι → ℝ) (s : ℝ) (c : ι → ℝ) : ℝ :=
  ∑' i, (lam i) ^ s * (c i) ^ 2

theorem spectralScaleEnergy_def (lam : ι → ℝ) (s : ℝ) (c : ι → ℝ) :
    spectralScaleEnergy lam s c = ∑' i, (lam i) ^ s * (c i) ^ 2 :=
  (rfl)

@[simp, grind =] theorem spectralScaleEnergy_zero (lam : ι → ℝ) (s : ℝ) :
    spectralScaleEnergy lam s 0 = 0 := by simp [spectralScaleEnergy_def]

theorem spectralScaleEnergy_smul (lam : ι → ℝ) (s a : ℝ) (c : ι → ℝ) :
    spectralScaleEnergy lam s (a • c) = a ^ 2 * spectralScaleEnergy lam s c := by
  rw [spectralScaleEnergy_def, spectralScaleEnergy_def, ← tsum_mul_left]
  exact tsum_congr fun i ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem spectralScaleEnergy_nonneg {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (s : ℝ) (c : ι → ℝ) :
    0 ≤ spectralScaleEnergy lam s c :=
  tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (hlam i) s) (sq_nonneg _)

/-- Extended `[0, ∞]` spectral scale squared norm `∑' i, ofReal ((lam i)^s * (c i)^2)`. -/
def spectralScaleENormSq (lam : ι → ℝ) (s : ℝ) (c : ι → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal ((lam i) ^ s * (c i) ^ 2)

theorem spectralScaleENormSq_def (lam : ι → ℝ) (s : ℝ) (c : ι → ℝ) :
    spectralScaleENormSq lam s c = ∑' i, ENNReal.ofReal ((lam i) ^ s * (c i) ^ 2) :=
  (rfl)

@[simp, grind =] theorem spectralScaleENormSq_zero (lam : ι → ℝ) (s : ℝ) :
    spectralScaleENormSq lam s 0 = 0 := by simp [spectralScaleENormSq_def]

theorem spectralScaleENormSq_eq_ofReal {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {s : ℝ} {c : ι → ℝ}
    (hsumm : Summable fun i ↦ (lam i) ^ s * (c i) ^ 2) :
    spectralScaleENormSq lam s c = ENNReal.ofReal (spectralScaleEnergy lam s c) := by
  rw [spectralScaleENormSq_def, spectralScaleEnergy_def,
    ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ mul_nonneg (Real.rpow_nonneg (hlam i) s) (sq_nonneg _)) hsumm]

/-- Compatible couple `(H^{s₀}(lam), H^{s₁}(lam))` of weighted `ℓ²` coordinate spaces inside
`ι → ℝ`: `embed₀` scales mode `i` by `(lam i)^(-s₀ / 2)` and `embed₁` by `(lam i)^(-s₁ / 2)`. -/
def spectralScaleCouple {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (s₀ s₁ : ℝ) :
    TauCeti.CompatibleCouple ℝ (ℓ^2(ι, ℝ)) (ℓ^2(ι, ℝ)) (ι → ℝ) where
  embed₀ := ContinuousLinearMap.pi fun i ↦
    ((lam i) ^ (-(s₀ / 2))) • lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 2 i
  embed₁ := ContinuousLinearMap.pi fun i ↦
    ((lam i) ^ (-(s₁ / 2))) • lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 2 i
  embed₀_injective _ _ h := lp.ext <| funext fun i ↦ mul_left_cancel₀
    (Real.rpow_pos_of_pos (hlam i) _).ne' <| by
      simpa only [ContinuousLinearMap.pi_apply, smul_apply, lp.evalCLM_apply, smul_eq_mul] using
        congr_fun h i
  embed₁_injective _ _ h := lp.ext <| funext fun i ↦ mul_left_cancel₀
    (Real.rpow_pos_of_pos (hlam i) _).ne' <| by
      simpa only [ContinuousLinearMap.pi_apply, smul_apply, lp.evalCLM_apply, smul_eq_mul] using
        congr_fun h i

theorem spectralScaleCouple_def {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (s₀ s₁ : ℝ) :
    (spectralScaleCouple hlam s₀ s₁).embed₀ =
      (ContinuousLinearMap.pi fun i ↦
        ((lam i) ^ (-(s₀ / 2))) • lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 2 i) ∧
    (spectralScaleCouple hlam s₀ s₁).embed₁ =
      (ContinuousLinearMap.pi fun i ↦
        ((lam i) ^ (-(s₁ / 2))) • lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 2 i) :=
  ⟨rfl, rfl⟩

@[simp, grind =] theorem spectralScaleCouple_embed₀_apply {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (s₀ s₁ : ℝ) (x : ℓ^2(ι, ℝ)) (i : ι) :
    (spectralScaleCouple hlam s₀ s₁).embed₀ x i = (lam i) ^ (-(s₀ / 2)) * x i :=
  (rfl)

@[simp, grind =] theorem spectralScaleCouple_embed₁_apply {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (s₀ s₁ : ℝ) (x : ℓ^2(ι, ℝ)) (i : ι) :
    (spectralScaleCouple hlam s₀ s₁).embed₁ x i = (lam i) ^ (-(s₁ / 2)) * x i :=
  (rfl)

/-- Pointwise quadratic minimizer `u_min(i) = (t^2 / (lam i + t^2)) * c i` for the one-mode
quadratic functional `lam_i * u^2 + t^2 * (c_i - u)^2`. -/
def spectralKMinimizer (lam : ι → ℝ) (t : ℝ) (c : ι → ℝ) (i : ι) : ℝ :=
  t ^ 2 / (lam i + t ^ 2) * c i

theorem spectralKMinimizer_def (lam : ι → ℝ) (t : ℝ) (c : ι → ℝ) (i : ι) :
    spectralKMinimizer lam t c i = t ^ 2 / (lam i + t ^ 2) * c i :=
  (rfl)

@[simp, grind =] theorem spectralKMinimizer_zero_t (lam : ι → ℝ) (c : ι → ℝ) (i : ι) :
    spectralKMinimizer lam 0 c i = 0 := by simp [spectralKMinimizer_def]

@[simp, grind =] theorem spectralKMinimizer_zero_vec (lam : ι → ℝ) (t : ℝ) (i : ι) :
    spectralKMinimizer lam t 0 i = 0 := by simp [spectralKMinimizer_def]

/-- Exact one-mode completion-of-the-square identity for `0 < w₀`, `0 < w₁`, and `u₀ + u₁ = c`. -/
theorem weighted_sq_add_mul_sq_eq {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (t u₀ u₁ c : ℝ)
    (hc : u₀ + u₁ = c) :
    w₀ * u₀ ^ 2 + t ^ 2 * w₁ * u₁ ^ 2 =
      w₀ * w₁ * t ^ 2 / (w₀ + t ^ 2 * w₁) * c ^ 2 +
        (w₀ + t ^ 2 * w₁) * (u₀ - t ^ 2 * w₁ / (w₀ + t ^ 2 * w₁) * c) ^ 2 := by
  have hden : w₀ + t ^ 2 * w₁ ≠ 0 := (add_pos_of_pos_of_nonneg hw₀ (by positivity)).ne'
  rw [eq_sub_of_add_eq' hc]; field_simp [hden]; ring

private lemma norm_sq_lp_two {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] (x : lp E 2) :
    ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private lemma summable_norm_sq_lp_two (x : ℓ^2(ι, ℝ)) : Summable fun i ↦ (x i) ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp x)

private lemma mk_memℓp_two {f : ι → ℝ} (hf : Summable fun i ↦ (f i) ^ 2) : Memℓp f 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 <| by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hf

private lemma rpow_half_sq {a : ℝ} (ha : 0 < a) (s : ℝ) : (a ^ (s / 2)) ^ 2 = a ^ s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, show s / 2 * (2 : ℕ) = s by push_cast; ring]

private lemma rpow_half_sq_mul {a : ℝ} (ha : 0 < a) (s y : ℝ) :
    y ^ 2 = a ^ s * (a ^ (-(s / 2)) * y) ^ 2 := by
  rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast (a ^ (-(s / 2))) 2, ← Real.rpow_mul ha.le,
    ← Real.rpow_add ha, show s + -(s / 2) * (2 : ℕ) = 0 by push_cast; ring, Real.rpow_zero,
    one_mul]

/-- Exact `K₂`-functional diagonalization for `(H^{s₀}(lam), H^{s₁}(lam))`: for every `t ≠ 0`
and `u` in the sum space with `c = sumSpaceEmbed u`,
`K₂(t, u)^2 = ∑' i, ((lam i)^s₀ * (lam i)^s₁ * t^2 / ((lam i)^s₀ + t^2 * (lam i)^s₁)) * (c i)^2`,
attained at `embed₀ x₀ i = (t^2 * (lam i)^s₁ / ((lam i)^s₀ + t^2 * (lam i)^s₁)) * c i`. -/
theorem kFunctionalSq_spectralScaleCouple_eq {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (s₀ s₁ : ℝ)
    {t : ℝ} (ht : t ≠ 0) (u : (spectralScaleCouple hlam s₀ s₁).SumSpace) :
    let C := spectralScaleCouple hlam s₀ s₁
    let c := C.sumSpaceEmbed u
    let κ : ι → ℝ := fun i ↦
      (lam i) ^ s₀ * (lam i) ^ s₁ * t ^ 2 / ((lam i) ^ s₀ + t ^ 2 * (lam i) ^ s₁)
    Summable (fun i ↦ κ i * (c i) ^ 2) ∧
      C.kFunctionalSq t u = ∑' i, κ i * (c i) ^ 2 ∧
      ∃ (x₀ x₁ : ℓ^2(ι, ℝ)), C.fstToSum x₀ + C.sndToSum x₁ = u ∧
        (∀ i, C.embed₀ x₀ i =
          t ^ 2 * (lam i) ^ s₁ / ((lam i) ^ s₀ + t ^ 2 * (lam i) ^ s₁) * c i) ∧
        ‖x₀‖ ^ 2 + t ^ 2 * ‖x₁‖ ^ 2 = C.kFunctionalSq t u := by
  intro C c κ
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  obtain ⟨y₀, y₁, hy⟩ := C.exists_fstToSum_add_sndToSum_eq u
  have hterm_le (z₀ z₁ : ℓ^2(ι, ℝ)) (hz : C.fstToSum z₀ + C.sndToSum z₁ = u) (i : ι) :
      κ i * (c i) ^ 2 ≤ (z₀ i) ^ 2 + t ^ 2 * (z₁ i) ^ 2 := by
    have hci : (lam i) ^ (-(s₀ / 2)) * z₀ i + (lam i) ^ (-(s₁ / 2)) * z₁ i = c i := by
      have h := congr_fun (congrArg C.sumSpaceEmbed hz) i
      rwa [map_add, C.sumSpaceEmbed_fstToSum, C.sumSpaceEmbed_sndToSum] at h
    rw [rpow_half_sq_mul (hlam i) s₀ (z₀ i), rpow_half_sq_mul (hlam i) s₁ (z₁ i),
      ← mul_assoc (t ^ 2), weighted_sq_add_mul_sq_eq (Real.rpow_pos_of_pos (hlam i) s₀)
        (Real.rpow_pos_of_pos (hlam i) s₁) t _ _ (c i) hci]
    exact le_add_of_nonneg_right <| mul_nonneg (add_nonneg (Real.rpow_nonneg (hlam i).le _)
      (mul_nonneg ht2.le (Real.rpow_nonneg (hlam i).le _))) (sq_nonneg _)
  have hsumm : Summable fun i ↦ κ i * (c i) ^ 2 :=
    Summable.of_nonneg_of_le (fun i ↦ by
      dsimp [κ]; have := Real.rpow_pos_of_pos (hlam i) s₀; have := Real.rpow_pos_of_pos (hlam i) s₁
      positivity) (hterm_le y₀ y₁ hy)
      ((summable_norm_sq_lp_two y₀).add ((summable_norm_sq_lp_two y₁).mul_left (t ^ 2)))
  let f₀ : ι → ℝ := fun i ↦
    (lam i) ^ (s₀ / 2) * (t ^ 2 * (lam i) ^ s₁ / ((lam i) ^ s₀ + t ^ 2 * (lam i) ^ s₁) * c i)
  let f₁ : ι → ℝ := fun i ↦
    (lam i) ^ (s₁ / 2) * ((lam i) ^ s₀ / ((lam i) ^ s₀ + t ^ 2 * (lam i) ^ s₁) * c i)
  have hf_sum (i : ι) : (f₀ i) ^ 2 + t ^ 2 * (f₁ i) ^ 2 = κ i * (c i) ^ 2 := by
    dsimp [f₀, f₁, κ]
    have hden : (lam i) ^ s₀ + t ^ 2 * (lam i) ^ s₁ ≠ 0 :=
      (add_pos (Real.rpow_pos_of_pos (hlam i) s₀)
        (mul_pos ht2 (Real.rpow_pos_of_pos (hlam i) s₁))).ne'
    rw [mul_pow, mul_pow, mul_pow, mul_pow, rpow_half_sq (hlam i) s₀, rpow_half_sq (hlam i) s₁]
    field_simp [hden]; ring
  have hf₀_summ : Summable fun i ↦ (f₀ i) ^ 2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun i ↦ by linarith [mul_nonneg ht2.le (sq_nonneg (f₁ i)), hf_sum i]) hsumm
  have hf₁_summ : Summable fun i ↦ (f₁ i) ^ 2 :=
    ((Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ht2.le (sq_nonneg _))
      (fun i ↦ by linarith [sq_nonneg (f₀ i), hf_sum i]) hsumm).mul_left (t ^ 2)⁻¹).congr
      fun i ↦ inv_mul_cancel_left₀ ht2.ne' _
  let x₀ : ℓ^2(ι, ℝ) := ⟨f₀, mk_memℓp_two hf₀_summ⟩
  let x₁ : ℓ^2(ι, ℝ) := ⟨f₁, mk_memℓp_two hf₁_summ⟩
  have hembed₀ (i : ι) : C.embed₀ x₀ i =
      t ^ 2 * (lam i) ^ s₁ / ((lam i) ^ s₀ + t ^ 2 * (lam i) ^ s₁) * c i := by
    change (lam i) ^ (-(s₀ / 2)) * f₀ i = _
    dsimp [f₀]; rw [← mul_assoc, ← Real.rpow_add (hlam i), neg_add_cancel, Real.rpow_zero, one_mul]
  have hembed₁ (i : ι) : C.embed₁ x₁ i =
      (lam i) ^ s₀ / ((lam i) ^ s₀ + t ^ 2 * (lam i) ^ s₁) * c i := by
    change (lam i) ^ (-(s₁ / 2)) * f₁ i = _
    dsimp [f₁]; rw [← mul_assoc, ← Real.rpow_add (hlam i), neg_add_cancel, Real.rpow_zero, one_mul]
  have hdecomp : C.fstToSum x₀ + C.sndToSum x₁ = u := by
    apply C.sumSpaceEmbed_injective; ext i
    rw [map_add, C.sumSpaceEmbed_fstToSum, C.sumSpaceEmbed_sndToSum, Pi.add_apply, hembed₀, hembed₁]
    have hden : (lam i) ^ s₀ + t ^ 2 * (lam i) ^ s₁ ≠ 0 :=
      (add_pos (Real.rpow_pos_of_pos (hlam i) s₀)
        (mul_pos ht2 (Real.rpow_pos_of_pos (hlam i) s₁))).ne'
    field_simp [hden]; ring
  have hcost : ‖x₀‖ ^ 2 + t ^ 2 * ‖x₁‖ ^ 2 = ∑' i, κ i * (c i) ^ 2 := by
    rw [norm_sq_lp_two, norm_sq_lp_two]
    simp only [Real.norm_eq_abs, sq_abs, x₀, x₁, lp.coe_mk]
    rw [← tsum_mul_left, ← hf₀_summ.tsum_add (hf₁_summ.mul_left (t ^ 2))]
    exact tsum_congr hf_sum
  have hk_eq : C.kFunctionalSq t u = ∑' i, κ i * (c i) ^ 2 := by
    refine le_antisymm ((C.kFunctionalSq_le hdecomp).trans_eq hcost)
      (C.le_kFunctionalSq_iff.2 fun z₀ z₁ hz ↦ ?_)
    have hdom_z := (summable_norm_sq_lp_two z₀).add ((summable_norm_sq_lp_two z₁).mul_left (t ^ 2))
    refine (hsumm.tsum_le_tsum (hterm_le z₀ z₁ hz) hdom_z).trans_eq ?_
    rw [(summable_norm_sq_lp_two z₀).tsum_add ((summable_norm_sq_lp_two z₁).mul_left (t ^ 2)),
      tsum_mul_left, norm_sq_lp_two, norm_sq_lp_two]
    simp only [Real.norm_eq_abs, sq_abs]
  exact ⟨hsumm, hk_eq, x₀, x₁, hdecomp, hembed₀, hcost.trans hk_eq.symm⟩

/-- Specialization of `kFunctionalSq_spectralScaleCouple_eq` to `(H¹(lam), H⁰)` (`s₀ = 1, s₁ = 0`):
`K₂(t, u)^2 = ∑' i, (lam i * t^2 / (lam i + t^2)) * (c i)^2` with exact minimizer
`spectralKMinimizer lam t c i = (t^2 / (lam i + t^2)) * c i`. -/
theorem kFunctionalSq_spectralScaleCouple_one_zero {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {t : ℝ}
    (ht : t ≠ 0) (u : (spectralScaleCouple hlam 1 0).SumSpace) :
    let C := spectralScaleCouple hlam 1 0
    let c := C.sumSpaceEmbed u
    (C.kFunctionalSq t u = ∑' i, lam i * t ^ 2 / (lam i + t ^ 2) * (c i) ^ 2) ∧
      ∃ (x₀ x₁ : ℓ^2(ι, ℝ)), C.fstToSum x₀ + C.sndToSum x₁ = u ∧
        (∀ i, C.embed₀ x₀ i = spectralKMinimizer lam t c i) ∧
        ‖x₀‖ ^ 2 + t ^ 2 * ‖x₁‖ ^ 2 = C.kFunctionalSq t u := by
  intro C c
  obtain ⟨_, hk, x₀, x₁, hdec, hemb, hcost⟩ := kFunctionalSq_spectralScaleCouple_eq hlam 1 0 ht u
  refine ⟨hk.trans (tsum_congr fun i ↦ ?_), x₀, x₁, hdec, fun i ↦ ?_, hcost⟩
  · dsimp [C, c]; rw [Real.rpow_one, Real.rpow_zero, mul_one, mul_one]
  · have hi := hemb i; rw [Real.rpow_one, Real.rpow_zero, mul_one] at hi
    rw [spectralKMinimizer_def]; exact hi

/-- Exact spectral Mellin integral on `(0, ∞)`: for `0 < μ` and `θ ∈ (0, 1)`,
`∫_{t > 0} (μ * t^2 / (μ + t^2)) * t^(-2θ - 1) dt = (π / (2 * sin (π * θ))) * μ^(1 - θ)`. -/
theorem integral_Ioi_spectralKernel {μ θ : ℝ} (hμ : 0 < μ) (hθ : θ ∈ Ioo 0 1) :
    ∫ t in Ioi (0 : ℝ), μ * t ^ 2 / (μ + t ^ 2) * t ^ (-(2 * θ) - 1) =
      Real.pi / (2 * Real.sin (Real.pi * θ)) * μ ^ (1 - θ) := by
  have hsin : Real.sin (Real.pi * (1 - θ)) = Real.sin (Real.pi * θ) := by
    rw [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.sin_pi_sub]
  set s := 2 * (1 - θ)
  have hsqrt : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hmellin := TauCeti.integral_rpow_div_sq_add_sq (s := s) (by dsimp [s]; linarith [hθ.2])
    (by dsimp [s]; linarith [hθ.1]) (Real.sqrt μ)
  have heq : EqOn (fun t : ℝ ↦ μ * t ^ 2 / (μ + t ^ 2) * t ^ (-(2 * θ) - 1))
      (fun t : ℝ ↦ μ * (t ^ (s - 1) / (t ^ 2 + (Real.sqrt μ) ^ 2))) (Ioi 0) := by
    intro t (ht : 0 < t)
    rw [Real.sq_sqrt hμ.le]
    have hpow : t ^ 2 * t ^ (-(2 * θ) - 1) = t ^ (s - 1) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; congr 1; dsimp [s]; ring
    dsimp only; rw [← hpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hmellin, abs_of_pos hsqrt,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hμ.le, show Real.pi * s / 2 = Real.pi * (1 - θ) by
      dsimp [s]; ring, hsin]
  have hexp : μ * μ ^ (1 / 2 * (s - 2)) = μ ^ (1 - θ) := by
    nth_rw 1 [← Real.rpow_one μ]; rw [← Real.rpow_add hμ]; congr 1; dsimp [s]; ring
  rw [← mul_assoc, hexp, mul_comm]

/-- General two-weight Mellin integral against `TauCeti.multHaar` in `ℝ≥0∞`. -/
theorem lintegral_multHaar_spectralKernel {μ : ℝ} (hμ : 0 < μ) (s₀ s₁ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 1) :
    ∫⁻ t, ENNReal.ofReal
        (t ^ (-(2 * θ)) * (μ ^ s₀ * μ ^ s₁ * t ^ 2 / (μ ^ s₀ + t ^ 2 * μ ^ s₁)))
      ∂TauCeti.multHaar =
      ENNReal.ofReal (Real.pi / (2 * Real.sin (Real.pi * θ)) * μ ^ ((1 - θ) * s₀ + θ * s₁)) := by
  set α := μ ^ (s₀ - s₁)
  have hα : 0 < α := Real.rpow_pos_of_pos hμ _
  set g : ℝ → ℝ := fun t ↦ μ ^ s₁ * (α * t ^ 2 / (α + t ^ 2) * t ^ (-(2 * θ)))
  have hg_eq : ∀ᶠ t in ae TauCeti.multHaar,
      ENNReal.ofReal (t ^ (-(2 * θ)) * (μ ^ s₀ * μ ^ s₁ * t ^ 2 / (μ ^ s₀ + t ^ 2 * μ ^ s₁))) =
        ENNReal.ofReal (g t) := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    congr 1; dsimp [g, α]
    have hα_mul : μ ^ (s₀ - s₁) * μ ^ s₁ = μ ^ s₀ := by rw [← Real.rpow_add hμ, sub_add_cancel]
    have hden1 : μ ^ s₀ + t ^ 2 * μ ^ s₁ = μ ^ s₁ * (μ ^ (s₀ - s₁) + t ^ 2) := by
      rw [← hα_mul]; ring
    rw [hden1, ← hα_mul]
    field_simp [(Real.rpow_pos_of_pos hμ s₁).ne', (add_pos hα (sq_pos_of_pos ht)).ne']
  rw [lintegral_congr_ae hg_eq]
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hint_mellin : IntegrableOn
      (fun t : ℝ ↦ μ ^ s₁ * (α * (t ^ (2 * (1 - θ) - 1) / (t ^ 2 + (Real.sqrt α) ^ 2)))) (Ioi 0) :=
    ((TauCeti.integrableOn_rpow_div_sq_add_sq (by linarith [hθ.2]) (by linarith [hθ.1])
      hsqrt.ne').const_mul α).const_mul (μ ^ s₁)
  have hint : Integrable g TauCeti.multHaar := TauCeti.integrable_multHaar_iff.2 <|
    hint_mellin.congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp [g]; rw [Real.sq_sqrt hα.le]
      have hpow : t⁻¹ * (t ^ 2 * t ^ (-(2 * θ))) = t ^ (2 * (1 - θ) - 1) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_natCast t 2, ← Real.rpow_add ht, ← Real.rpow_add ht]
        congr 1; ring
      rw [← hpow]; ring
  have hnn : 0 ≤ᵐ[TauCeti.multHaar] g := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    dsimp [g]; have := Real.rpow_nonneg hμ.le s₁; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, TauCeti.integral_multHaar_eq_setIntegral]
  have heq2 : EqOn (fun t : ℝ ↦ t⁻¹ • g t)
      (fun t : ℝ ↦ μ ^ s₁ * (α * t ^ 2 / (α + t ^ 2) * t ^ (-(2 * θ) - 1))) (Ioi 0) := by
    intro t (ht : 0 < t)
    change t⁻¹ * (μ ^ s₁ * (α * t ^ 2 / (α + t ^ 2) * t ^ (-(2 * θ)))) = _
    rw [← Real.rpow_neg_one t]
    have hpow : t ^ (-1 : ℝ) * t ^ (-(2 * θ)) = t ^ (-(2 * θ) - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    dsimp only; rw [← hpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq2, integral_const_mul,
    integral_Ioi_spectralKernel hα hθ]
  congr 1
  have hexp : μ ^ s₁ * α ^ (1 - θ) = μ ^ ((1 - θ) * s₀ + θ * s₁) := by
    dsimp [α]; rw [← Real.rpow_mul hμ.le, ← Real.rpow_add hμ]; congr 1; ring
  rw [mul_left_comm, hexp]

private lemma countable_support_sumSpaceEmbed {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (s₀ s₁ : ℝ)
    (u : (spectralScaleCouple hlam s₀ s₁).SumSpace) :
    (Function.support ((spectralScaleCouple hlam s₀ s₁).sumSpaceEmbed u)).Countable := by
  let C := spectralScaleCouple hlam s₀ s₁
  obtain ⟨y₀, y₁, hy⟩ := C.exists_fstToSum_add_sndToSum_eq u
  refine ((summable_norm_sq_lp_two y₀).countable_support.union
    (summable_norm_sq_lp_two y₁).countable_support).mono fun i hi ↦ ?_
  rw [Function.mem_support] at hi
  have hci : (lam i) ^ (-(s₀ / 2)) * y₀ i + (lam i) ^ (-(s₁ / 2)) * y₁ i = C.sumSpaceEmbed u i := by
    have h := congr_fun (congrArg C.sumSpaceEmbed hy) i
    rwa [map_add, C.sumSpaceEmbed_fstToSum, C.sumSpaceEmbed_sndToSum] at h
  by_contra hboth
  simp only [Set.mem_union, Function.mem_support, sq_eq_zero_iff, not_or, not_not] at hboth
  exact hi (by rw [← hci, hboth.1, hboth.2]; ring)

/-- Exact weight-independent `(θ, 2)` quadratic real-interpolation identity:
for any positive spectrum `lam : ι → ℝ`, any `s₀, s₁ : ℝ`, `θ ∈ (0, 1)`, and `u` in the sum space
of `(H^{s₀}(lam), H^{s₁}(lam))`,
`(kMethodSqENorm θ u)^2 = (π / (2 * sin (π * θ))) * spectralScaleENormSq lam s_θ (sumSpaceEmbed u)`
for `s_θ = (1 - θ) * s₀ + θ * s₁`, with constant independent of `lam`, `s₀`, `s₁`, and `ι`. -/
theorem kMethodSqENorm_sq_spectralScaleCouple_eq {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (s₀ s₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (u : (spectralScaleCouple hlam s₀ s₁).SumSpace) :
    let C := spectralScaleCouple hlam s₀ s₁
    (C.kMethodSqENorm θ u) ^ (2 : ℝ) =
      ENNReal.ofReal (Real.pi / (2 * Real.sin (Real.pi * θ))) *
        spectralScaleENormSq lam ((1 - θ) * s₀ + θ * s₁) (C.sumSpaceEmbed u) := by
  intro C
  set c := C.sumSpaceEmbed u
  let S := Function.support c
  have : Countable S := (countable_support_sumSpaceEmbed hlam s₀ s₁ u).to_subtype
  rw [TauCeti.CompatibleCouple.kMethodSqENorm_def, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  let K : ι → ℝ → ℝ := fun i t ↦
    t ^ (-(2 * θ)) * ((lam i) ^ s₀ * (lam i) ^ s₁ * t ^ 2 / ((lam i) ^ s₀ + t ^ 2 * (lam i) ^ s₁))
  have hK_meas (i : ι) : Measurable fun t : ℝ ↦ ENNReal.ofReal (K i t) :=
    ENNReal.measurable_ofReal.comp <| (measurable_id.pow_const _).mul
      ((measurable_const.mul (measurable_id.pow_const 2)).div
        (measurable_const.add ((measurable_id.pow_const 2).mul measurable_const)))
  let F : S → ℝ → ℝ≥0∞ := fun j t ↦ ENNReal.ofReal ((c j.val) ^ 2) * ENNReal.ofReal (K j.val t)
  have hF_meas (j : S) : AEMeasurable (F j) TauCeti.multHaar :=
    (measurable_const.mul (hK_meas j.val)).aemeasurable
  have hae : ∀ᶠ t in ae TauCeti.multHaar,
      ENNReal.ofReal (t ^ (-(2 * θ)) * C.kFunctionalSq t u) = ∑' j : S, F j t := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    obtain ⟨hsumm, hk, -⟩ := kFunctionalSq_spectralScaleCouple_eq hlam s₀ s₁ ht.ne' u
    rw [hk, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by
      have := Real.rpow_nonneg (hlam i).le s₀; have := Real.rpow_nonneg (hlam i).le s₁
      have := Real.rpow_nonneg ht.le (-(2 * θ)); positivity) (hsumm.mul_left _)]
    have hsub : Function.support (fun i : ι ↦ ENNReal.ofReal (t ^ (-(2 * θ)) *
        (((lam i) ^ s₀ * (lam i) ^ s₁ * t ^ 2 / ((lam i) ^ s₀ + t ^ 2 * (lam i) ^ s₁)) *
          (c i) ^ 2))) ⊆ S := fun i hi ↦ by
      rw [Function.mem_support] at hi; by_contra hci
      exact hi (by simp [Function.notMem_support.1 hci])
    rw [← tsum_subtype_eq_of_support_subset hsub]
    refine tsum_congr fun j ↦ ?_
    dsimp [F, K]; rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
  rw [lintegral_congr_ae hae, lintegral_tsum hF_meas]
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1) (by nlinarith [Real.pi_pos, hθ.2])
  have hterm (j : S) : ∫⁻ t, F j t ∂TauCeti.multHaar =
      ENNReal.ofReal (Real.pi / (2 * Real.sin (Real.pi * θ))) *
        ENNReal.ofReal ((lam j.val) ^ ((1 - θ) * s₀ + θ * s₁) * (c j.val) ^ 2) := by
    rw [lintegral_const_mul _ (hK_meas j.val),
      lintegral_multHaar_spectralKernel (hlam j.val) s₀ s₁ hθ,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.rpow_nonneg (hlam j.val).le _)]
    ring
  simp_rw [hterm, ENNReal.tsum_mul_left]
  congr 1; rw [spectralScaleENormSq_def]
  have hsub2 : Function.support
      (fun i : ι ↦ ENNReal.ofReal ((lam i) ^ ((1 - θ) * s₀ + θ * s₁) * (c i) ^ 2)) ⊆ S :=
    fun i hi ↦ by
      rw [Function.mem_support] at hi; by_contra hci
      exact hi (by simp [Function.notMem_support.1 hci])
  exact tsum_subtype_eq_of_support_subset hsub2

/-- Every coordinate sequence with finite `((1 - θ) s₀ + θ s₁)`-spectral energy (`θ ∈ [0, 1]`)
lies in the sum space of `spectralScaleCouple hlam s₀ s₁`. -/
theorem mem_range_sumSpaceEmbed_spectralScaleCouple {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (s₀ s₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 1) {c : ι → ℝ}
    (hc : Summable fun i ↦ (lam i) ^ ((1 - θ) * s₀ + θ * s₁) * (c i) ^ 2) :
    c ∈ Set.range (spectralScaleCouple hlam s₀ s₁).sumSpaceEmbed := by
  let C := spectralScaleCouple hlam s₀ s₁
  let f₀ : ι → ℝ := fun i ↦
    (lam i) ^ (s₀ / 2) * ((lam i) ^ s₁ / ((lam i) ^ s₀ + (lam i) ^ s₁) * c i)
  let f₁ : ι → ℝ := fun i ↦
    (lam i) ^ (s₁ / 2) * ((lam i) ^ s₀ / ((lam i) ^ s₀ + (lam i) ^ s₁) * c i)
  have hdom (i : ι) : (f₀ i) ^ 2 + (f₁ i) ^ 2 ≤
      (lam i) ^ ((1 - θ) * s₀ + θ * s₁) * (c i) ^ 2 := by
    set A := (lam i) ^ s₀; set B := (lam i) ^ s₁
    have hA : 0 < A := Real.rpow_pos_of_pos (hlam i) s₀
    have hB : 0 < B := Real.rpow_pos_of_pos (hlam i) s₁
    have hsum_eq : (f₀ i) ^ 2 + (f₁ i) ^ 2 = A * B / (A + B) * (c i) ^ 2 := by
      dsimp [f₀, f₁]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, rpow_half_sq (hlam i) s₀, rpow_half_sq (hlam i) s₁]
      have hden : (lam i) ^ s₀ + (lam i) ^ s₁ ≠ 0 := (add_pos hA hB).ne'
      dsimp [A, B]; field_simp [hden]; ring
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hmin_le : A * B / (A + B) ≤ min A B :=
      le_min ((div_le_iff₀ (add_pos hA hB)).2 (by nlinarith))
        ((div_le_iff₀ (add_pos hA hB)).2 (by nlinarith))
    have hm : 0 < min A B := lt_min hA hB
    refine hmin_le.trans ?_
    rw [show (lam i) ^ ((1 - θ) * s₀ + θ * s₁) = A ^ (1 - θ) * B ^ θ by
      dsimp [A, B]; rw [← Real.rpow_mul (hlam i).le, ← Real.rpow_mul (hlam i).le,
        ← Real.rpow_add (hlam i), mul_comm s₀, mul_comm s₁]]
    calc min A B = (min A B) ^ (1 - θ) * (min A B) ^ θ := by
          rw [← Real.rpow_add hm, sub_add_cancel, Real.rpow_one]
      _ ≤ A ^ (1 - θ) * B ^ θ := mul_le_mul
          (Real.rpow_le_rpow hm.le (min_le_left _ _) (sub_nonneg.2 hθ.2))
          (Real.rpow_le_rpow hm.le (min_le_right _ _) hθ.1)
          (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hA.le _)
  let x₀ : ℓ^2(ι, ℝ) := ⟨f₀, mk_memℓp_two <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun i ↦ (le_add_of_nonneg_right (sq_nonneg _)).trans (hdom i)) hc⟩
  let x₁ : ℓ^2(ι, ℝ) := ⟨f₁, mk_memℓp_two <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun i ↦ (le_add_of_nonneg_left (sq_nonneg _)).trans (hdom i)) hc⟩
  refine ⟨C.fstToSum x₀ + C.sndToSum x₁, funext fun i ↦ ?_⟩
  rw [map_add, C.sumSpaceEmbed_fstToSum, C.sumSpaceEmbed_sndToSum]
  change (lam i) ^ (-(s₀ / 2)) * f₀ i + (lam i) ^ (-(s₁ / 2)) * f₁ i = c i
  dsimp [f₀, f₁]
  rw [← mul_assoc ((lam i) ^ (-(s₀ / 2))), ← Real.rpow_add (hlam i), neg_add_cancel,
    Real.rpow_zero, one_mul, ← mul_assoc ((lam i) ^ (-(s₁ / 2))), ← Real.rpow_add (hlam i),
    neg_add_cancel, Real.rpow_zero, one_mul]
  field_simp [(add_pos (Real.rpow_pos_of_pos (hlam i) s₀) (Real.rpow_pos_of_pos (hlam i) s₁)).ne']
  ring

/-- Membership characterization for `(H^{s₀}(lam), H^{s₁}(lam))_{θ, 2}` (`θ ∈ (0, 1)`). -/
theorem mem_kMethod_spectralScaleCouple_iff {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (s₀ s₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {u : (spectralScaleCouple hlam s₀ s₁).SumSpace} :
    u ∈ (spectralScaleCouple hlam s₀ s₁).kMethod θ 2 ↔
      Summable fun i ↦
        (lam i) ^ ((1 - θ) * s₀ + θ * s₁) *
          ((spectralScaleCouple hlam s₀ s₁).sumSpaceEmbed u i) ^ 2 := by
  let C := spectralScaleCouple hlam s₀ s₁
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1) (by nlinarith [Real.pi_pos, hθ.2])
  rw [C.mem_kMethod_two_iff_kMethodSqENorm_lt_top θ,
    ← ENNReal.rpow_lt_top_iff_of_pos (two_pos : (0 : ℝ) < 2),
    kMethodSqENorm_sq_spectralScaleCouple_eq hlam s₀ s₁ hθ u, spectralScaleENormSq_def]
  have hc_ne0 : ENNReal.ofReal (Real.pi / (2 * Real.sin (Real.pi * θ))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hiff : (∑' i, ENNReal.ofReal ((lam i) ^ ((1 - θ) * s₀ + θ * s₁) *
        (C.sumSpaceEmbed u i) ^ 2)) < ∞ ↔
      Summable fun i ↦ (lam i) ^ ((1 - θ) * s₀ + θ * s₁) * (C.sumSpaceEmbed u i) ^ 2 := by
    have hcoe (i : ι) : ENNReal.ofReal ((lam i) ^ ((1 - θ) * s₀ + θ * s₁) *
        (C.sumSpaceEmbed u i) ^ 2) =
        ((Real.toNNReal ((lam i) ^ ((1 - θ) * s₀ + θ * s₁) * (C.sumSpaceEmbed u i) ^ 2) : ℝ≥0) :
          ℝ≥0∞) := by
      rw [ENNReal.coe_nnreal_eq,
        Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg (hlam i).le _) (sq_nonneg _))]
    rw [tsum_congr hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable,
      ← NNReal.summable_coe]
    exact summable_congr fun i ↦
      Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg (hlam i).le _) (sq_nonneg _))
  refine ⟨fun hmul ↦ hiff.1 <| lt_top_iff_ne_top.2 fun htop ↦ ?_,
    fun hs ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hiff.2 hs)⟩
  rw [htop, ENNReal.mul_top hc_ne0] at hmul; exact lt_irrefl _ hmul

/-- Explicit spectrum-independent norm equivalence between `(H^{s₀}(lam), H^{s₁}(lam))_{θ, 2}`
and the spectral scale `H^{(1 - θ) s₀ + θ s₁}(lam)`:
`(π / (2 sin (π θ))) * E(u) ≤ ‖u‖_{θ, 2}^2 ≤ (π / sin (π θ)) * E(u)`. -/
theorem norm_sq_kMethodSpace_spectralScaleCouple_bounds {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (s₀ s₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (u : (spectralScaleCouple hlam s₀ s₁).KMethodSpace θ 2) :
    let C := spectralScaleCouple hlam s₀ s₁
    let c := C.sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)
    let E := spectralScaleEnergy lam ((1 - θ) * s₀ + θ * s₁) c
    Real.pi / (2 * Real.sin (Real.pi * θ)) * E ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ Real.pi / Real.sin (Real.pi * θ) * E := by
  intro C c E
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1) (by nlinarith [Real.pi_pos, hθ.2])
  have hsumm := (mem_kMethod_spectralScaleCouple_iff hlam s₀ s₁ hθ).1
    (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem u)
  have hE_nn : 0 ≤ E := spectralScaleEnergy_nonneg (fun i ↦ (hlam i).le) _ c
  have hsq_id : (C.kMethodSqENorm θ (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)) ^ (2 : ℝ) =
      ENNReal.ofReal (Real.pi / (2 * Real.sin (Real.pi * θ)) * E) := by
    rw [kMethodSqENorm_sq_spectralScaleCouple_eq hlam s₀ s₁ hθ,
      spectralScaleENormSq_eq_ofReal (fun i ↦ (hlam i).le) hsumm,
      ← ENNReal.ofReal_mul (by positivity)]
  have hlo := C.kMethodSqENorm_le_kMethodENorm_two θ
    (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)
  have hhi := C.kMethodENorm_two_le_sqrt_two_mul_kMethodSqENorm θ
    (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)
  rw [← TauCeti.CompatibleCouple.KMethodSpace.ofReal_norm u] at hlo hhi
  have hlo2 := ENNReal.rpow_le_rpow hlo (two_pos.le : (0 : ℝ) ≤ 2)
  rw [hsq_id, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg u) two_pos.le, Real.rpow_two,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖u‖)] at hlo2
  have hhi2 := ENNReal.rpow_le_rpow hhi (two_pos.le : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ two_pos.le, hsq_id,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg u) two_pos.le, Real.rpow_two,
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg 2) two_pos.le, Real.rpow_two,
    Real.sq_sqrt two_pos.le, ← ENNReal.ofReal_mul two_pos.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hhi2
  exact ⟨hlo2, hhi2.trans_eq (by field_simp [hsin_pos.ne'])⟩

/-- Continuous linear equivalence `(H^{s₀}(lam), H^{s₁}(lam))_{θ, 2} ≃L[ℝ] ℓ^2(ι, ℝ)`
with spectrum-independent continuity constants `(2 sin (π θ) / π)^(1/2)` and
`(π / sin (π θ))^(1/2)`. -/
def spectralScaleKMethodEquiv {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (s₀ s₁ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 1) :
    (spectralScaleCouple hlam s₀ s₁).KMethodSpace θ 2 ≃L[ℝ] ℓ^2(ι, ℝ) := by
  let C := spectralScaleCouple hlam s₀ s₁
  set sθ := (1 - θ) * s₀ + θ * s₁
  let f : C.KMethodSpace θ 2 →ₗ[ℝ] ℓ^2(ι, ℝ) :=
    { toFun u := ⟨fun i ↦ (lam i) ^ (sθ / 2) *
          C.sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u) i, mk_memℓp_two <| by
        simpa only [mul_pow, rpow_half_sq (hlam _)] using
          (mem_kMethod_spectralScaleCouple_iff hlam s₀ s₁ hθ).1
            (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem u)⟩
      map_add' _ _ := lp.ext <| funext fun i ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, map_add, lp.coe_mk]; ring
      map_smul' _ _ := lp.ext <| funext fun i ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_smul, RingHom.id_apply,
          lp.coe_mk]
        ring }
  have hbij : Function.Bijective f := by
    refine ⟨fun u v h ↦ TauCeti.CompatibleCouple.KMethodSpace.ext
      (C.sumSpaceEmbed_injective (funext fun i ↦ mul_left_cancel₀
        (Real.rpow_pos_of_pos (hlam i) (sθ / 2)).ne' (congr_arg (fun z : ℓ^2(ι, ℝ) ↦ z i) h))),
      fun w ↦ ?_⟩
    let c : ι → ℝ := fun i ↦ (lam i) ^ (-(sθ / 2)) * w i
    have hwc (i : ι) : (lam i) ^ (sθ / 2) * c i = w i := by
      dsimp [c]; rw [← mul_assoc, ← Real.rpow_add (hlam i), add_neg_cancel, Real.rpow_zero, one_mul]
    have hc_summ : Summable fun i ↦ (lam i) ^ sθ * (c i) ^ 2 :=
      (summable_norm_sq_lp_two w).congr fun i ↦ by rw [← hwc i, mul_pow, rpow_half_sq (hlam i)]
    obtain ⟨u, hu⟩ := mem_range_sumSpaceEmbed_spectralScaleCouple hlam s₀ s₁
      (Ioo_subset_Icc_self hθ) hc_summ
    have hmem : u ∈ C.kMethod θ 2 := by
      rw [mem_kMethod_spectralScaleCouple_iff hlam s₀ s₁ hθ, hu]; exact hc_summ
    exact ⟨TauCeti.CompatibleCouple.KMethodSpace.mk u hmem, lp.ext <| funext fun i ↦ by
      change (lam i) ^ (sθ / 2) * C.sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ
        (TauCeti.CompatibleCouple.KMethodSpace.mk u hmem)) i = w i
      rw [TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk, hu, hwc]⟩
  let e := LinearEquiv.ofBijective f hbij
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1) (by nlinarith [Real.pi_pos, hθ.2])
  have hnorm_sq (u : C.KMethodSpace θ 2) :
      ‖e u‖ ^ 2 = spectralScaleEnergy lam sθ
        (C.sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)) := by
    rw [norm_sq_lp_two, spectralScaleEnergy_def]
    exact tsum_congr fun i ↦ by
      change ‖(lam i) ^ (sθ / 2) * _‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, mul_pow, rpow_half_sq (hlam i)]
  refine e.toContinuousLinearEquivOfBounds
    (Real.sqrt (2 * Real.sin (Real.pi * θ) / Real.pi))
    (Real.sqrt (Real.pi / Real.sin (Real.pi * θ))) (fun u ↦ ?_) (fun w ↦ ?_)
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_sq u, div_mul_eq_mul_div,
      le_div_iff₀ Real.pi_pos]
    have hb := (norm_sq_kMethodSpace_spectralScaleCouple_bounds hlam s₀ s₁ hθ u).1
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos two_pos hsin_pos)] at hb; linarith
  · set u := e.symm w
    have heu : e u = w := e.apply_symm_apply w
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← heu, hnorm_sq u]
    exact (norm_sq_kMethodSpace_spectralScaleCouple_bounds hlam s₀ s₁ hθ u).2

@[simp, grind =] theorem spectralScaleKMethodEquiv_apply {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (s₀ s₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (u : (spectralScaleCouple hlam s₀ s₁).KMethodSpace θ 2) (i : ι) :
    spectralScaleKMethodEquiv hlam s₀ s₁ hθ u i =
      (lam i) ^ (((1 - θ) * s₀ + θ * s₁) / 2) *
        (spectralScaleCouple hlam s₀ s₁).sumSpaceEmbed
          (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u) i :=
  (rfl)

@[simp, grind =] theorem sumSpaceEmbed_toSumₗ_spectralScaleKMethodEquiv_symm_apply
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (s₀ s₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (w : ℓ^2(ι, ℝ)) (i : ι) :
    (spectralScaleCouple hlam s₀ s₁).sumSpaceEmbed
        (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ
          ((spectralScaleKMethodEquiv hlam s₀ s₁ hθ).symm w)) i =
      (lam i) ^ (-(((1 - θ) * s₀ + θ * s₁) / 2)) * w i := by
  have h := congr_arg (fun z : ℓ^2(ι, ℝ) ↦ z i)
    ((spectralScaleKMethodEquiv hlam s₀ s₁ hθ).apply_symm_apply w)
  simp only [spectralScaleKMethodEquiv_apply] at h
  rw [← h, ← mul_assoc, ← Real.rpow_add (hlam i), neg_add_cancel, Real.rpow_zero, one_mul]

end SpectralDiagonalization

end lp

/-! ### 3. Bivariate Spectral Product-Scale Equivalence -/

section BivariateProductScale

/-- Exact elementary two-sided power-sum inequality for `a, b ≥ 0` and `θ ∈ [0, 1]`:
`2^(θ - 1) * (a^θ + b^θ) ≤ (a + b)^θ ≤ a^θ + b^θ`. -/
theorem Real.two_rpow_sub_one_mul_add_rpow_bounds {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ : θ ∈ Icc 0 1) :
    (2 : ℝ) ^ (θ - 1) * (a ^ θ + b ^ θ) ≤ (a + b) ^ θ ∧ (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  refine ⟨?_, Real.rpow_add_le_add_rpow ha hb hθ.1 hθ.2⟩
  have hconc : (1 / 2 : ℝ) • a ^ θ + (1 / 2 : ℝ) • b ^ θ ≤
      ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) ^ θ :=
    (Real.concaveOn_rpow hθ.1 hθ.2).2 (mem_Ici.2 ha) (mem_Ici.2 hb)
      (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconc
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) two_pos.le] at hconc
  have h2pos : (0 : ℝ) < 2 ^ θ := Real.rpow_pos_of_pos two_pos θ
  have hmul := mul_le_mul_of_nonneg_left hconc h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne'] at hmul
  refine le_of_eq_of_le ?_ hmul
  have h2eq : (2 : ℝ) ^ θ * (1 / 2) = (2 : ℝ) ^ (θ - 1) := by
    rw [one_div, ← Real.rpow_neg_one 2, ← Real.rpow_add two_pos, sub_eq_add_neg]
  rw [← h2eq]; ring

namespace lp

/-- Bivariate Hilbert intersection spectral weight `p ↦ (lam p.1)^s₀ + (mu p.2)^t₀` on `ι₁ × ι₂`,
modeling `H^{s₀, 0} ∩ H^{0, t₀}`. -/
def bivariateSpectralWeight {ι₁ ι₂ : Type*} (lam : ι₁ → ℝ) (mu : ι₂ → ℝ) (s₀ t₀ : ℝ)
    (p : ι₁ × ι₂) : ℝ :=
  (lam p.1) ^ s₀ + (mu p.2) ^ t₀

theorem bivariateSpectralWeight_def {ι₁ ι₂ : Type*} (lam : ι₁ → ℝ) (mu : ι₂ → ℝ) (s₀ t₀ : ℝ)
    (p : ι₁ × ι₂) :
    bivariateSpectralWeight lam mu s₀ t₀ p = (lam p.1) ^ s₀ + (mu p.2) ^ t₀ :=
  (rfl)

@[simp, grind =] theorem bivariateSpectralWeight_apply {ι₁ ι₂ : Type*} (lam : ι₁ → ℝ)
    (mu : ι₂ → ℝ) (s₀ t₀ : ℝ) (i : ι₁) (j : ι₂) :
    bivariateSpectralWeight lam mu s₀ t₀ (i, j) = (lam i) ^ s₀ + (mu j) ^ t₀ :=
  (rfl)

theorem bivariateSpectralWeight_pos {ι₁ ι₂ : Type*} {lam : ι₁ → ℝ} {mu : ι₂ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ j, 0 < mu j) (s₀ t₀ : ℝ) (p : ι₁ × ι₂) :
    0 < bivariateSpectralWeight lam mu s₀ t₀ p :=
  add_pos (Real.rpow_pos_of_pos (hlam p.1) s₀) (Real.rpow_pos_of_pos (hmu p.2) t₀)

/-- Bivariate spectral product-scale equivalence: for positive weights `lam, mu`, `s₀, t₀ : ℝ`,
and `θ ∈ (0, 1)`, the real interpolation space `[H^{s₀, 0} ∩ H^{0, t₀}, H^{0, 0}]_{1 - θ, 2}` has
`kMethodSqENorm` equivalent (with explicit constants `2^(θ - 1)` and `1`) and membership identical
to `H^{θ s₀, 0} ∩ H^{0, θ t₀}`. -/
theorem bivariateSpectralScale_equiv {ι₁ ι₂ : Type*} {lam : ι₁ → ℝ} {mu : ι₂ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ j, 0 < mu j) (s₀ t₀ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (u : (spectralScaleCouple (bivariateSpectralWeight_pos hlam hmu s₀ t₀) 1 0).SumSpace) :
    let hw := bivariateSpectralWeight_pos hlam hmu s₀ t₀
    let C := spectralScaleCouple hw 1 0
    let c := C.sumSpaceEmbed u
    let E_prod : ℝ≥0∞ :=
      spectralScaleENormSq (bivariateSpectralWeight lam mu (θ * s₀) (θ * t₀)) 1 c
    let κ_θ : ℝ := Real.pi / (2 * Real.sin (Real.pi * θ))
    ENNReal.ofReal (κ_θ * (2 : ℝ) ^ (θ - 1)) * E_prod ≤ (C.kMethodSqENorm (1 - θ) u) ^ (2 : ℝ) ∧
      (C.kMethodSqENorm (1 - θ) u) ^ (2 : ℝ) ≤ ENNReal.ofReal κ_θ * E_prod ∧
      (u ∈ C.kMethod (1 - θ) 2 ↔
        Summable fun p : ι₁ × ι₂ ↦
          ((lam p.1) ^ (θ * s₀) + (mu p.2) ^ (θ * t₀)) * (c p) ^ 2) := by
  intro hw C c E_prod κ_θ
  have h1θ : 1 - θ ∈ Ioo 0 1 := ⟨sub_pos.2 hθ.2, sub_lt_self 1 hθ.1⟩
  have hsin : Real.sin (Real.pi * (1 - θ)) = Real.sin (Real.pi * θ) := by
    rw [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.sin_pi_sub]
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1) (by nlinarith [Real.pi_pos, hθ.2])
  have hκ_pos : 0 < κ_θ := by dsimp [κ_θ]; positivity
  have hsq := kMethodSqENorm_sq_spectralScaleCouple_eq hw 1 0 h1θ u
  simp only [show (1 - (1 - θ)) * 1 + (1 - θ) * 0 = θ by ring, hsin] at hsq
  have hpt (p : ι₁ × ι₂) :
      (2 : ℝ) ^ (θ - 1) * ((lam p.1) ^ (θ * s₀) + (mu p.2) ^ (θ * t₀)) ≤
        (bivariateSpectralWeight lam mu s₀ t₀ p) ^ θ ∧
      (bivariateSpectralWeight lam mu s₀ t₀ p) ^ θ ≤
        (lam p.1) ^ (θ * s₀) + (mu p.2) ^ (θ * t₀) := by
    obtain ⟨hlo, hhi⟩ := Real.two_rpow_sub_one_mul_add_rpow_bounds
      (Real.rpow_nonneg (hlam p.1).le s₀) (Real.rpow_nonneg (hmu p.2).le t₀)
      (Ioo_subset_Icc_self hθ)
    rw [← Real.rpow_mul (hlam p.1).le, ← Real.rpow_mul (hmu p.2).le,
      mul_comm s₀ θ, mul_comm t₀ θ] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hE_lo : ENNReal.ofReal ((2 : ℝ) ^ (θ - 1)) * E_prod ≤
      spectralScaleENormSq (bivariateSpectralWeight lam mu s₀ t₀) θ c := by
    dsimp [E_prod]
    rw [spectralScaleENormSq_def, spectralScaleENormSq_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun p ↦ ?_
    rw [Real.rpow_one, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hpt p).1 (sq_nonneg _))
  have hE_hi : spectralScaleENormSq (bivariateSpectralWeight lam mu s₀ t₀) θ c ≤ E_prod := by
    dsimp [E_prod]; rw [spectralScaleENormSq_def, spectralScaleENormSq_def]
    exact tsum_le_tsum fun p ↦ by
      rw [Real.rpow_one]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hpt p).2 (sq_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq, ENNReal.ofReal_mul hκ_pos.le, mul_assoc]; exact mul_le_mul_of_nonneg_left hE_lo zero_le
  · rw [hsq]; exact mul_le_mul_of_nonneg_left hE_hi zero_le
  · rw [mem_kMethod_spectralScaleCouple_iff hw 1 0 h1θ]
    simp only [show (1 - (1 - θ)) * 1 + (1 - θ) * 0 = θ by ring]
    refine ⟨fun hs ↦ Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (add_nonneg
        (Real.rpow_nonneg (hlam p.1).le _) (Real.rpow_nonneg (hmu p.2).le _)) (sq_nonneg _))
      (fun p ↦ ?_) (hs.mul_left ((2 : ℝ) ^ (1 - θ))), fun hs ↦ Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (Real.rpow_nonneg (hw p).le θ) (sq_nonneg _))
      (fun p ↦ mul_le_mul_of_nonneg_right (hpt p).2 (sq_nonneg _)) hs⟩
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpt p).1 (sq_nonneg (c p)))
      (Real.rpow_nonneg two_pos.le (1 - θ))
    rwa [← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos,
      show (1 - θ) + (θ - 1) = 0 by ring, Real.rpow_zero, one_mul] at h1

/-- Explicit `KMethodSpace (1 - θ) 2` norm sandwich for the bivariate Hilbert intersection
`[H^{s₀, 0} ∩ H^{0, t₀}, H^{0, 0}]_{1 - θ, 2}` with constants depending only on `θ ∈ (0, 1)`. -/
theorem norm_sq_kMethodSpace_bivariateSpectralWeight_bounds {ι₁ ι₂ : Type*}
    {lam : ι₁ → ℝ} {mu : ι₂ → ℝ} (hlam : ∀ i, 0 < lam i) (hmu : ∀ j, 0 < mu j)
    (s₀ t₀ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (u : (spectralScaleCouple (bivariateSpectralWeight_pos hlam hmu s₀ t₀) 1 0).KMethodSpace
      (1 - θ) 2) :
    let hw := bivariateSpectralWeight_pos hlam hmu s₀ t₀
    let C := spectralScaleCouple hw 1 0
    let c := C.sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)
    let E_prod := spectralScaleEnergy (bivariateSpectralWeight lam mu (θ * s₀) (θ * t₀)) 1 c
    Real.pi / (2 * Real.sin (Real.pi * θ)) * (2 : ℝ) ^ (θ - 1) * E_prod ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ Real.pi / Real.sin (Real.pi * θ) * E_prod := by
  intro hw C c E_prod
  have h1θ : 1 - θ ∈ Ioo 0 1 := ⟨sub_pos.2 hθ.2, sub_lt_self 1 hθ.1⟩
  have hsin : Real.sin (Real.pi * (1 - θ)) = Real.sin (Real.pi * θ) := by
    rw [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.sin_pi_sub]
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1) (by nlinarith [Real.pi_pos, hθ.2])
  obtain ⟨hlo_k, hhi_k⟩ := norm_sq_kMethodSpace_spectralScaleCouple_bounds hw 1 0 h1θ u
  simp only [show (1 - (1 - θ)) * 1 + (1 - θ) * 0 = θ by ring, hsin] at hlo_k hhi_k
  have hs_w : Summable fun p ↦ (bivariateSpectralWeight lam mu s₀ t₀ p) ^ θ * (c p) ^ 2 := by
    simpa [show (1 - (1 - θ)) * 1 + (1 - θ) * 0 = θ by ring] using
      (mem_kMethod_spectralScaleCouple_iff hw 1 0 h1θ).1
        (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem u)
  have hs_prod : Summable fun p : ι₁ × ι₂ ↦
      (bivariateSpectralWeight lam mu (θ * s₀) (θ * t₀) p) ^ (1 : ℝ) * (c p) ^ 2 :=
    ((bivariateSpectralScale_equiv hlam hmu s₀ t₀ hθ
      (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)).2.2.1
      (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem u)).congr fun p ↦ by
        rw [Real.rpow_one, bivariateSpectralWeight_def]
  have hpt (p : ι₁ × ι₂) :
      (2 : ℝ) ^ (θ - 1) * (bivariateSpectralWeight lam mu (θ * s₀) (θ * t₀) p) ^ (1 : ℝ) ≤
        (bivariateSpectralWeight lam mu s₀ t₀ p) ^ θ ∧
      (bivariateSpectralWeight lam mu s₀ t₀ p) ^ θ ≤
        (bivariateSpectralWeight lam mu (θ * s₀) (θ * t₀) p) ^ (1 : ℝ) := by
    rw [Real.rpow_one, bivariateSpectralWeight_def, bivariateSpectralWeight_def]
    obtain ⟨h1, h2⟩ := Real.two_rpow_sub_one_mul_add_rpow_bounds
      (Real.rpow_nonneg (hlam p.1).le s₀) (Real.rpow_nonneg (hmu p.2).le t₀)
      (Ioo_subset_Icc_self hθ)
    rw [← Real.rpow_mul (hlam p.1).le, ← Real.rpow_mul (hmu p.2).le,
      mul_comm s₀ θ, mul_comm t₀ θ] at h1 h2
    exact ⟨h1, h2⟩
  have hE_lo : (2 : ℝ) ^ (θ - 1) * E_prod ≤
      spectralScaleEnergy (bivariateSpectralWeight lam mu s₀ t₀) θ c := by
    dsimp [E_prod]; rw [spectralScaleEnergy_def, spectralScaleEnergy_def, ← tsum_mul_left]
    exact (hs_prod.mul_left _).tsum_le_tsum
      (fun p ↦ by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hpt p).1 (sq_nonneg _)) hs_w
  have hE_hi : spectralScaleEnergy (bivariateSpectralWeight lam mu s₀ t₀) θ c ≤ E_prod := by
    dsimp [E_prod]; rw [spectralScaleEnergy_def, spectralScaleEnergy_def]
    exact hs_w.tsum_le_tsum (fun p ↦ mul_le_mul_of_nonneg_right (hpt p).2 (sq_nonneg _)) hs_prod
  refine ⟨?_, hhi_k.trans (mul_le_mul_of_nonneg_left hE_hi (by positivity))⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hE_lo (by positivity)).trans hlo_k

/-! ### 4. Nontrivial Witnesses on `ℓ²(ℕ, ℝ)` -/

/-- Non-vacuity and non-tautology witness on `ℓ²(ℕ, ℝ)` with linear spectrum `λ_n = n + 1`:
the `(H¹, H⁰)` couple at `θ = 1/2` contains a nonzero element with exact quadratic real-method
norm squared `π / 2`, and also admits an element of the sum space outside `(H¹, H⁰)_{1/2, 2}`. -/
theorem witness_spectralScaleCouple_kMethod_l2 :
    let lam : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let hlam : ∀ n, 0 < lam n := fun n ↦ by positivity
    let C := spectralScaleCouple hlam 1 0
    (∃ u : C.SumSpace, u ∈ C.kMethod (1 / 2) 2 ∧
      (C.kMethodSqENorm (1 / 2) u) ^ (2 : ℝ) = ENNReal.ofReal (Real.pi / 2)) ∧
    (∃ v : C.SumSpace, v ∉ C.kMethod (1 / 2) 2) := by
  intro lam hlam C
  have hθ : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  refine ⟨?_, ?_⟩
  · let e₀ : ℓ^2(ℕ, ℝ) := lp.single 2 (0 : ℕ) (1 : ℝ)
    let u : C.SumSpace := C.sndToSum e₀
    have hc : ∀ n : ℕ, (spectralScaleCouple hlam 1 0).sumSpaceEmbed u n = if n = 0 then 1 else 0 :=
      fun n ↦ by
        change C.sumSpaceEmbed u n = _
        rw [C.sumSpaceEmbed_sndToSum, spectralScaleCouple_embed₁_apply]
        simp [e₀, lp.single_apply, Pi.single_apply]
    have hmem : u ∈ C.kMethod (1 / 2) 2 := by
      rw [mem_kMethod_spectralScaleCouple_iff hlam 1 0 hθ]
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hne : n ≠ 0 := Finset.mem_singleton.not.1 hn
      simp [hc n, hne]
    refine ⟨u, hmem, ?_⟩
    rw [kMethodSqENorm_sq_spectralScaleCouple_eq hlam 1 0 hθ u, hsin, mul_one,
      spectralScaleENormSq_def, tsum_eq_single (0 : ℕ) fun n hn ↦ by simp [hc n, hn]]
    simp [hc 0, lam]
  · have hsumm_sq : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ (-(3 / 4 : ℝ))) ^ 2 := by
      have h32 : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by
        simpa [Function.comp_def, Nat.cast_succ] using
          (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
            Nat.succ_injective
      refine h32.congr fun n ↦ ?_
      have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos, ← Real.rpow_neg hpos]
      congr 1; push_cast; ring
    let w : ℓ^2(ℕ, ℝ) := ⟨fun n ↦ ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)), mk_memℓp_two hsumm_sq⟩
    refine ⟨C.sndToSum w, fun hmem ↦ ?_⟩
    rw [mem_kMethod_spectralScaleCouple_iff hlam 1 0 hθ] at hmem
    have hharm : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹ := by
      refine hmem.congr fun n ↦ ?_
      rw [C.sumSpaceEmbed_sndToSum, spectralScaleCouple_embed₁_apply]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      change ((n : ℝ) + 1) ^ ((1 - 1 / 2 : ℝ) * 1 + 1 / 2 * 0) *
        (((n : ℝ) + 1) ^ (-(0 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ))) ^ 2 =
        (((n + 1 : ℕ) : ℝ))⁻¹
      rw [show -(0 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, ← Real.rpow_natCast,
        ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos, ← Real.rpow_neg_one]
      push_cast; congr 1; ring
    exact Real.not_summable_natCast_inv <|
      (summable_nat_add_iff 1).1 (hharm.congr fun n ↦ by push_cast; rfl)

end lp

end BivariateProductScale

end
