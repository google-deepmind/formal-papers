module

public import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
public import PaperLib.MeasureTheory.Measure.RadonDecomposition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.VectorMeasure.IntervalIntegral
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# One-Dimensional BV Fine Structure: Signed Derivative Measures, Approximate Limits, and Jumps

This module develops the one-dimensional fine structure for functions `u ∈ BV(a, b)`
(`TauCeti.MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u`):

1. **Domain Lebesgue measure and signed derivative measure**:
   `lebesgueIoo a b` on `Set.Ioo a b` (finite, atomless, compatible with set integration) and
   `derivSignedMeasure a b u : SignedMeasure (Set.Ioo a b)` built from `TauCeti.variationMeasure`
   and `TauCeti.polarDensity`, with exact total variation `variationMeasure`, test-function and
   compactly supported `C¹` integration by parts, and Radon–Nikodym density `acDerivativeDensity`.
2. **Approximate one-sided limits and jump set**:
   `HasApproxRightLim`, `HasApproxLeftLim`, uniqueness under one-sided integrability,
   almost-everywhere invariance, `approxRightLim`, `approxLeftLim`, `approxJump`, and
   `approxJumpSet a b u`.
3. **Right-continuous globally-BV representative and jump identification**:
   for `a < b` and `MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u`, existence of a globally-BV
   representative `uR : ℝ → ℝ` constant on `Iic a` and `Ici b`, right-continuous everywhere,
   attaining `eVariationOn uR (Ioo a b) = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u`,
   realizing `HasApproxRightLim` on `Ico a b` and `HasApproxLeftLim` on `Ioc a b`, and identifying
   `derivSignedMeasure a b u` with the subtype pullback of `uR.vectorMeasure`; consequently
   `(derivSignedMeasure a b u) {x} = approxJump u x.1`, `approxJumpSet a b u` is countable,
   `∑' x : approxJumpSet a b u, |approxJump u x.1| < ∞`, and `u ∈ L^∞(a, b)`.

See `PaperLib.Analysis.BoundedVariation.ThreePartDecomposition` for the pure jump function
and the three-part Lebesgue–atomic–Cantor function decomposition `u = u_a + u_j + u_c`.

## Main declarations

* `MeasureTheory.lebesgueIoo`, `MeasureTheory.isFiniteMeasure_lebesgueIoo`,
  `MeasureTheory.nullSingletonClass_lebesgueIoo`,
  `MeasureTheory.integral_lebesgueIoo_eq_setIntegral`.
* `MeasureTheory.derivSignedMeasure`, `MeasureTheory.totalVariation_derivSignedMeasure`,
  `MeasureTheory.integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure`,
  `MeasureTheory.integral_deriv_contDiff_eq_neg_integral_derivSignedMeasure`,
  `MeasureTheory.rnDeriv_derivSignedMeasure_ae_eq_acDerivativeDensity`.
* `MeasureTheory.HasApproxRightLim`, `MeasureTheory.HasApproxLeftLim`,
  `MeasureTheory.HasApproxRightLim.unique`, `MeasureTheory.HasApproxLeftLim.unique`,
  `MeasureTheory.HasApproxRightLim.congr_ae`, `MeasureTheory.HasApproxLeftLim.congr_ae`,
  `MeasureTheory.approxRightLim`, `MeasureTheory.approxLeftLim`,
  `MeasureTheory.approxJump`, `MeasureTheory.approxJumpSet`.
* `MeasureTheory.exists_rightContinuous_univ_bv_rep_Ioo`,
  `MeasureTheory.hasApproxRightLim_rightLim_of_bv`, `MeasureTheory.hasApproxLeftLim_leftLim_of_bv`,
  `MeasureTheory.hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV`,
  `MeasureTheory.memLp_top_Ioo_of_memBV`,
  `MeasureTheory.comapSignedMeasureIoo`, `MeasureTheory.derivSignedMeasure_eq_comap_vectorMeasure`,
  `MeasureTheory.derivSignedMeasure_singleton_eq_approxJump_of_memBV`,
  `MeasureTheory.countable_approxJumpSet_and_summable_of_memBV`.

## References

* Veronika Auer-Volkmann, Lisa Beck, Bernd Schmidt, *Eigendamage: an Eigendeformation model for
  the variational approximation of cohesive fracture -- a one-dimensional case study*,
  arXiv:2106.06470 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ENNReal NNReal Distributions CompactlySupported

namespace MeasureTheory

/-! ### 1. Subtype Lebesgue measure on `Set.Ioo a b` and signed BV derivative measure -/

section DomainMeasures

/-- Canonical Lebesgue measure on the subtype `Set.Ioo a b`, defined as the pullback of `volume`
along `Subtype.val`. -/
def lebesgueIoo (a b : ℝ) : Measure (Ioo a b) :=
  volume.comap ((↑) : Ioo a b → ℝ)

/-- Defining formula for `lebesgueIoo`. -/
theorem lebesgueIoo_def (a b : ℝ) :
    lebesgueIoo a b = volume.comap ((↑) : Ioo a b → ℝ) := rfl

/-- The subtype coercion `((↑) : Ioo a b → ℝ)` is a measurable embedding. -/
lemma measurableEmbedding_coe_Ioo (a b : ℝ) :
    MeasurableEmbedding ((↑) : Ioo a b → ℝ) :=
  isOpen_Ioo.isOpenEmbedding_subtypeVal.measurableEmbedding

/-- Evaluation of `lebesgueIoo a b` on any subset via its image in `ℝ`. -/
@[simp] theorem lebesgueIoo_apply (a b : ℝ) (s : Set (Ioo a b)) :
    lebesgueIoo a b s = volume (((↑) : Ioo a b → ℝ) '' s) :=
  (measurableEmbedding_coe_Ioo a b).comap_apply volume s

/-- `lebesgueIoo a b` is a finite measure on the bounded open interval `(a, b)`. -/
instance isFiniteMeasure_lebesgueIoo (a b : ℝ) : IsFiniteMeasure (lebesgueIoo a b) := by
  refine ⟨?_⟩
  rw [lebesgueIoo_apply, image_univ, Subtype.range_coe_subtype, ofPred_mem_eq, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

/-- `lebesgueIoo a b` assigns measure zero to every singleton. -/
instance nullSingletonClass_lebesgueIoo (a b : ℝ) : NullSingletonClass (lebesgueIoo a b) :=
  ⟨fun x ↦ by rw [lebesgueIoo_apply, image_singleton, Real.volume_singleton]⟩

/-- Pushing forward `lebesgueIoo a b` along `Subtype.val` recovers `volume.restrict (Ioo a b)`. -/
theorem map_coe_lebesgueIoo (a b : ℝ) :
    (lebesgueIoo a b).map ((↑) : Ioo a b → ℝ) = volume.restrict (Ioo a b) := by
  have hemb := measurableEmbedding_coe_Ioo a b
  rw [lebesgueIoo_def, hemb.map_comap, Subtype.range_coe_subtype, ofPred_mem_eq]

/-- Bochner integration on `Set.Ioo a b` against `lebesgueIoo a b` agrees with set integration on
`Ioo a b` against `volume`. -/
theorem integral_lebesgueIoo_eq_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (f : ℝ → E) :
    ∫ x : Ioo a b, f x.val ∂lebesgueIoo a b = ∫ x in Ioo a b, f x := by
  rw [← map_coe_lebesgueIoo a b, (measurableEmbedding_coe_Ioo a b).integral_map]

/-- Integrability on `Set.Ioo a b` against `lebesgueIoo a b` is equivalent to `IntegrableOn` on
`Ioo a b` against `volume`. -/
theorem integrable_lebesgueIoo_iff_integrableOn {E : Type*} [NormedAddCommGroup E]
    (a b : ℝ) (f : ℝ → E) :
    Integrable (fun x : Ioo a b ↦ f x.val) (lebesgueIoo a b) ↔
      IntegrableOn f (Ioo a b) volume := by
  rw [IntegrableOn, ← map_coe_lebesgueIoo a b,
    (measurableEmbedding_coe_Ioo a b).integrable_map_iff]
  rfl

/-- Almost-everywhere congruence between `lebesgueIoo a b` and `volume.restrict (Ioo a b)`. -/
theorem ae_lebesgueIoo_iff {a b : ℝ} {p : ℝ → Prop} :
    (∀ᵐ x : Ioo a b ∂lebesgueIoo a b, p x.val) ↔ ∀ᵐ x ∂volume.restrict (Ioo a b), p x := by
  rw [← map_coe_lebesgueIoo a b, (measurableEmbedding_coe_Ioo a b).ae_map_iff]

/-- The **signed derivative measure** `Du ∈ M(a, b)` of `u : ℝ → ℝ` on `Set.Ioo a b`, defined via
the polar decomposition `Du = σ_u |Du|` as
`(variationMeasure volume ⟨Ioo a b, isOpen_Ioo⟩ u).withDensityᵥ (polarDensity ...)`. -/
def derivSignedMeasure (a b : ℝ) (u : ℝ → ℝ) : SignedMeasure (Ioo a b) :=
  (variationMeasure volume ⟨Ioo a b, isOpen_Ioo⟩ u).withDensityᵥ
    (polarDensity volume ⟨Ioo a b, isOpen_Ioo⟩ u)

/-- Defining formula for `derivSignedMeasure`. -/
theorem derivSignedMeasure_def (a b : ℝ) (u : ℝ → ℝ) :
    derivSignedMeasure a b u =
      (variationMeasure volume ⟨Ioo a b, isOpen_Ioo⟩ u).withDensityᵥ
        (polarDensity volume ⟨Ioo a b, isOpen_Ioo⟩ u) := rfl

/-- Almost-everywhere invariance of `derivSignedMeasure` on `Ioo a b`. -/
theorem derivSignedMeasure_congr_ae {a b : ℝ} {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    derivSignedMeasure a b u = derivSignedMeasure a b v := by
  have hΩ : u =ᵐ[volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)] v := h
  have hvar := variationMeasure_congr_ae hΩ
  have hpol := polarDensity_congr_ae hΩ
  rw [derivSignedMeasure_def, derivSignedMeasure_def, ← hvar]
  exact WithDensityᵥEq.congr_ae hpol

/-- Global finiteness `totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u < ⊤` implies local finiteness
of total variation on every compact subset of `(a, b)`. -/
lemma hfin_of_totalVariationOn_lt_top {a b : ℝ} {u : ℝ → ℝ}
    (hvar : totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u < ⊤) :
    ∀ K : Set ℝ, IsCompact K → K ⊆ (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U u ≠ ⊤ :=
  fun _ _ hK ↦ ⟨⟨Ioo a b, isOpen_Ioo⟩, hK, hvar.ne⟩

private lemma isFiniteMeasure_variationMeasure_Ioo {a b : ℝ} {u : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Ioo a b) volume)
    (hvar : totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u < ⊤) :
    IsFiniteMeasure (variationMeasure volume ⟨Ioo a b, isOpen_Ioo⟩ u) := by
  refine ⟨?_⟩
  rw [variationMeasure_univ hu (hfin_of_totalVariationOn_lt_top hvar)]
  exact hvar

private lemma integrable_polarDensity_Ioo {a b : ℝ} {u : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Ioo a b) volume)
    (hvar : totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u < ⊤) :
    Integrable (polarDensity volume ⟨Ioo a b, isOpen_Ioo⟩ u)
      (variationMeasure volume ⟨Ioo a b, isOpen_Ioo⟩ u) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hfin := hfin_of_totalVariationOn_lt_top hvar
  have _ : IsFiniteMeasure (variationMeasure volume Ω u) :=
    isFiniteMeasure_variationMeasure_Ioo hu hvar
  exact Integrable.of_bound measurable_polarDensity.aestronglyMeasurable 1
    ((ae_norm_polarDensity_eq_one hu hfin).mono fun _ hx ↦ hx.le)

/-- **Total variation of `derivSignedMeasure`** for locally integrable functions of finite total
variation on `(a, b)`. -/
theorem totalVariation_derivSignedMeasure_of_lt_top {a b : ℝ} {u : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Ioo a b) volume)
    (hvar : totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u < ⊤) :
    (derivSignedMeasure a b u).totalVariation =
      variationMeasure volume ⟨Ioo a b, isOpen_Ioo⟩ u := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hfin := hfin_of_totalVariationOn_lt_top hvar
  have hint := integrable_polarDensity_Ioo hu hvar
  rw [SignedMeasure.totalVariation_eq_variation, derivSignedMeasure_def,
    Measure.variation_withDensityᵥ hint]
  have hae : (fun x : Ω ↦ ‖polarDensity volume Ω u x‖ₑ) =ᵐ[variationMeasure volume Ω u] 1 := by
    filter_upwards [ae_norm_polarDensity_eq_one hu hfin] with x hx
    simp [← ofReal_norm, hx]
  rw [withDensity_congr_ae hae, withDensity_one]

/-- **Total variation of `derivSignedMeasure`** for `u ∈ BV(a, b)`. -/
theorem totalVariation_derivSignedMeasure {a b : ℝ} {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u) :
    (derivSignedMeasure a b u).totalVariation =
      variationMeasure volume ⟨Ioo a b, isOpen_Ioo⟩ u :=
  totalVariation_derivSignedMeasure_of_lt_top hu.integrableOn.locallyIntegrableOn
    hu.totalVariationOn_lt_top

/-- Total variation norm `(derivSignedMeasure a b u).radonNorm` equals the real total variation
`(totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u).toReal`. -/
theorem radonNorm_derivSignedMeasure {a b : ℝ} {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u) :
    (derivSignedMeasure a b u).radonNorm =
      (totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u).toReal := by
  rw [SignedMeasure.radonNorm_def, totalVariation_derivSignedMeasure hu, measureReal_def,
    variationMeasure_univ hu.integrableOn.locallyIntegrableOn
      (hfin_of_totalVariationOn_lt_top hu.totalVariationOn_lt_top)]

/-- **Integration by parts against smooth test functions `φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)`**. -/
theorem integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure {a b : ℝ} {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u) (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
    ∫ x, deriv φ x * u x =
      -∫ᵛ x : Ioo a b, φ x.val ∂[mul ℝ ℝ; derivSignedMeasure a b u] := by
  have hli := hu.integrableOn.locallyIntegrableOn
  have hfin := hfin_of_totalVariationOn_lt_top hu.totalVariationOn_lt_top
  have hint := integrable_polarDensity_Ioo hli hu.totalVariationOn_lt_top
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hφ_int : (derivSignedMeasure a b u).Integrable (fun x : Ioo a b ↦ φ x.val) := by
    rw [derivSignedMeasure_def]
    exact VectorMeasure.integrable_withDensityᵥ_of_bound
      (φ.continuous.comp continuous_subtypeVal).aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC x.val)
  have hwd : ∫ᵛ x : Ioo a b, φ x.val ∂[mul ℝ ℝ; derivSignedMeasure a b u] =
      ∫ x : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ),
        φ x.val * polarDensity volume ⟨Ioo a b, isOpen_Ioo⟩ u x
          ∂variationMeasure volume ⟨Ioo a b, isOpen_Ioo⟩ u := by
    change ∫ᵛ x : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), φ x.val ∂[mul ℝ ℝ; derivSignedMeasure a b u] =
      ∫ x : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ),
        φ x.val * polarDensity volume ⟨Ioo a b, isOpen_Ioo⟩ u x
          ∂variationMeasure volume ⟨Ioo a b, isOpen_Ioo⟩ u
    simpa [derivSignedMeasure_def] using
      VectorMeasure.integral_withDensityᵥ (mul ℝ ℝ) hint hφ_int
  rw [hwd]
  have hpol := integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hli hfin φ
  simp_rw [TestFunction.divergenceCLM_apply_eq_deriv] at hpol
  rw [hpol]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- **Integration by parts against compactly supported `C¹` functions on `(a, b)`**. -/
theorem integral_deriv_contDiff_eq_neg_integral_derivSignedMeasure {a b : ℝ} {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo a b) :
    ∫ x, deriv φ x * u x =
      -∫ᵛ x : Ioo a b, φ x.val ∂[mul ℝ ℝ; derivSignedMeasure a b u] := by
  have hli := hu.integrableOn.locallyIntegrableOn
  have hfin := hfin_of_totalVariationOn_lt_top hu.totalVariationOn_lt_top
  have hint := integrable_polarDensity_Ioo hli hu.totalVariationOn_lt_top
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hφ_int : (derivSignedMeasure a b u).Integrable (fun x : Ioo a b ↦ φ x.val) := by
    rw [derivSignedMeasure_def]
    exact VectorMeasure.integrable_withDensityᵥ_of_bound
      (hφ.continuous.comp continuous_subtypeVal).aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC x.val)
  have hwd : ∫ᵛ x : Ioo a b, φ x.val ∂[mul ℝ ℝ; derivSignedMeasure a b u] =
      ∫ x : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ),
        φ x.val * polarDensity volume ⟨Ioo a b, isOpen_Ioo⟩ u x
          ∂variationMeasure volume ⟨Ioo a b, isOpen_Ioo⟩ u := by
    change ∫ᵛ x : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), φ x.val ∂[mul ℝ ℝ; derivSignedMeasure a b u] =
      ∫ x : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ),
        φ x.val * polarDensity volume ⟨Ioo a b, isOpen_Ioo⟩ u x
          ∂variationMeasure volume ⟨Ioo a b, isOpen_Ioo⟩ u
    simpa [derivSignedMeasure_def] using
      VectorMeasure.integral_withDensityᵥ (mul ℝ ℝ) hint hφ_int
  rw [hwd]
  have hc1 := integral_trace_fderiv_mul_eq_neg_integral_inner_polarDensity hli hfin hφ hc hs
  have htr : ∀ x : ℝ, LinearMap.trace ℝ ℝ (fderiv ℝ φ x : ℝ →ₗ[ℝ] ℝ) = deriv φ x := fun x ↦ by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.singleton Unit ℝ), Matrix.trace]
    simp [fderiv_eq_smul_deriv]
  simp_rw [htr] at hc1
  rw [hc1]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- The Radon–Nikodym derivative of `derivSignedMeasure a b u` with respect to `lebesgueIoo a b`
agrees almost everywhere with `TauCeti.acDerivativeDensity`. -/
theorem rnDeriv_derivSignedMeasure_ae_eq_acDerivativeDensity {a b : ℝ} {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u) :
    (derivSignedMeasure a b u).rnDeriv (lebesgueIoo a b) =ᵐ[lebesgueIoo a b]
      acDerivativeDensity volume ⟨Ioo a b, isOpen_Ioo⟩ u
        (lebesgueIoo a b) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let ν : Measure (Ioo a b) := lebesgueIoo a b
  let lam : Measure (Ioo a b) := variationMeasure volume Ω u
  let σ : Ioo a b → ℝ := polarDensity volume Ω u
  have hli := hu.integrableOn.locallyIntegrableOn
  have _ : IsFiniteMeasure lam :=
    isFiniteMeasure_variationMeasure_Ioo hli hu.totalVariationOn_lt_top
  have hint_σ : Integrable σ lam := integrable_polarDensity_Ioo hli hu.totalVariationOn_lt_top
  let t : SignedMeasure (Ioo a b) := (lam.singularPart ν).withDensityᵥ σ
  have ht_sing : t ⟂ᵥ ν.toENNRealVectorMeasure := by
    rw [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure,
      SignedMeasure.totalVariation_eq_variation]
    exact (Measure.mutuallySingular_singularPart lam ν).mono_ac
      (Measure.variation_withDensityᵥ_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl
  have hac_int : Integrable (acDerivativeDensity volume Ω u ν) ν :=
    integrable_acDerivativeDensity hli ν hu.totalVariationOn_lt_top.ne
  have hac_eq_fn : (acDerivativeDensity volume Ω u ν : Ioo a b → ℝ) =
      fun x : Ioo a b ↦ (lam.rnDeriv ν x).toReal • σ x := by
    ext x
    exact acDerivativeDensity_def (μ := volume) (Ω := Ω) (u := u) ν x
  have hwd_ac : ν.withDensityᵥ (acDerivativeDensity volume Ω u ν) =
      (ν.withDensity (lam.rnDeriv ν)).withDensityᵥ σ := by
    rw [hac_eq_fn]
    exact withDensityᵥ_smul_eq_withDensityᵥ_withDensity'
      (Measure.measurable_rnDeriv lam ν).aemeasurable (Measure.rnDeriv_lt_top lam ν)
      (by simpa [hac_eq_fn] using hac_int)
  have hsum_meas : derivSignedMeasure a b u =
      t + ν.withDensityᵥ (acDerivativeDensity volume Ω u ν) := by
    ext s hs
    have hint_ac : Integrable σ (ν.withDensity (lam.rnDeriv ν)) :=
      hint_σ.mono_measure (Measure.withDensity_rnDeriv_le lam ν)
    have hint_sp : Integrable σ (lam.singularPart ν) :=
      hint_σ.mono_measure (Measure.singularPart_le lam ν)
    rw [derivSignedMeasure_def, add_apply, withDensityᵥ_apply hint_σ hs,
      show t s = ∫ x in s, σ x ∂lam.singularPart ν from withDensityᵥ_apply hint_sp hs,
      hwd_ac, withDensityᵥ_apply hint_ac hs]
    have hsplit : ∫ x : Ioo a b in s, σ x ∂lam =
        ∫ x : Ioo a b in s, σ x ∂(ν.withDensity (lam.rnDeriv ν) + lam.singularPart ν) := by
      rw [Measure.rnDeriv_add_singularPart lam ν]
    rw [hsplit, Measure.restrict_add,
      integral_add_measure hint_ac.integrableOn hint_sp.integrableOn, add_comm]
  exact (SignedMeasure.eq_rnDeriv t (acDerivativeDensity volume Ω u ν)
    hac_int ht_sing hsum_meas).symm

end DomainMeasures

/-! ### 2. Approximate one-sided limits and approximate jump set -/

section ApproxOneSidedLimits

/-- `u : ℝ → ℝ` has **approximate right limit** `L` at `x` if
`⨍ y in Ioo x (x + ρ), |u y - L| → 0` as `ρ → 0⁺`. -/
def HasApproxRightLim (u : ℝ → ℝ) (x L : ℝ) : Prop :=
  Tendsto (fun ρ : ℝ ↦ ⨍ y in Ioo x (x + ρ), |u y - L|) (𝓝[>] 0) (𝓝 0)

/-- `u : ℝ → ℝ` has **approximate left limit** `L` at `x` if
`⨍ y in Ioo (x - ρ) x, |u y - L| → 0` as `ρ → 0⁺`. -/
def HasApproxLeftLim (u : ℝ → ℝ) (x L : ℝ) : Prop :=
  Tendsto (fun ρ : ℝ ↦ ⨍ y in Ioo (x - ρ) x, |u y - L|) (𝓝[>] 0) (𝓝 0)

@[simp, grind =] theorem hasApproxRightLim_iff (u : ℝ → ℝ) (x L : ℝ) :
    HasApproxRightLim u x L ↔
      Tendsto (fun ρ : ℝ ↦ ⨍ y in Ioo x (x + ρ), |u y - L|) (𝓝[>] 0) (𝓝 0) := Iff.rfl

@[simp, grind =] theorem hasApproxLeftLim_iff (u : ℝ → ℝ) (x L : ℝ) :
    HasApproxLeftLim u x L ↔
      Tendsto (fun ρ : ℝ ↦ ⨍ y in Ioo (x - ρ) x, |u y - L|) (𝓝[>] 0) (𝓝 0) := Iff.rfl

private lemma eq_of_tendsto_average_abs_sub {u : ℝ → ℝ} {L₁ L₂ : ℝ}
    {s : ℝ → Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs_sub : ∀ ρ ∈ Ioo 0 δ, s ρ ⊆ s δ)
    (hs_real : ∀ ρ ∈ Ioo 0 δ, 0 < ρ → volume.real (s ρ) = ρ)
    (hs_lt : ∀ ρ ∈ Ioo 0 δ, volume (s ρ) < ⊤)
    (hu : IntegrableOn u (s δ) volume)
    (h₁ : Tendsto (fun ρ : ℝ ↦ ⨍ y in s ρ, |u y - L₁|) (𝓝[>] 0) (𝓝 0))
    (h₂ : Tendsto (fun ρ : ℝ ↦ ⨍ y in s ρ, |u y - L₂|) (𝓝[>] 0) (𝓝 0)) : L₁ = L₂ := by
  by_contra hne
  have hpos : 0 < |L₁ - L₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hev₁ := (Metric.tendsto_nhds.mp h₁) (|L₁ - L₂| / 3) (by positivity)
  have hev₂ := (Metric.tendsto_nhds.mp h₂) (|L₁ - L₂| / 3) (by positivity)
  have hjoint : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (ρ ∈ Ioo 0 δ ∧
      dist (⨍ y in s ρ, |u y - L₁|) 0 < |L₁ - L₂| / 3) ∧
      dist (⨍ y in s ρ, |u y - L₂|) 0 < |L₁ - L₂| / 3 := by
    filter_upwards [Ioo_mem_nhdsGT hδ, hev₁, hev₂] with ρ h0 h1 h2 using ⟨⟨h0, h1⟩, h2⟩
  obtain ⟨ρ, ⟨⟨hρ_pos, hρδ⟩, hρ₁⟩, hρ₂⟩ := hjoint.exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (average_nonneg_of_ae (Eventually.of_forall fun _ ↦ abs_nonneg _))] at hρ₁ hρ₂
  have hρ_mem : ρ ∈ Ioo 0 δ := ⟨hρ_pos, hρδ⟩
  have hu_s : IntegrableOn u (s ρ) volume := hu.mono_set (hs_sub ρ hρ_mem)
  have hint₁ : IntegrableOn (fun y ↦ |u y - L₁|) (s ρ) volume :=
    (hu_s.sub (integrableOn_const (hs_lt ρ hρ_mem).ne)).abs
  have hint₂ : IntegrableOn (fun y ↦ |u y - L₂|) (s ρ) volume :=
    (hu_s.sub (integrableOn_const (hs_lt ρ hρ_mem).ne)).abs
  have hconst_le : |L₁ - L₂| ≤ (⨍ y in s ρ, |u y - L₁|) + (⨍ y in s ρ, |u y - L₂|) := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← mul_add,
      ← integral_add hint₁ hint₂, hs_real ρ hρ_mem hρ_pos]
    have hmono : ∫ _ in s ρ, |L₁ - L₂| ≤ ∫ y in s ρ, (|u y - L₁| + |u y - L₂|) :=
      setIntegral_mono (integrableOn_const (hs_lt ρ hρ_mem).ne) (hint₁.add hint₂) fun y ↦ by
        calc |L₁ - L₂| = |(L₁ - u y) + (u y - L₂)| := by ring_nf
          _ ≤ |L₁ - u y| + |u y - L₂| := abs_add_le _ _
          _ = |u y - L₁| + |u y - L₂| := by rw [abs_sub_comm]
    rw [setIntegral_const, smul_eq_mul, hs_real ρ hρ_mem hρ_pos] at hmono
    exact (le_inv_mul_iff₀ hρ_pos).mpr (by linarith)
  linarith

/-- **Uniqueness of approximate right limits** for functions integrable on `(x, x + δ)` for some
`δ > 0`. -/
theorem HasApproxRightLim.unique {u : ℝ → ℝ} {x L₁ L₂ δ : ℝ} (hδ : 0 < δ)
    (hu : IntegrableOn u (Ioo x (x + δ)) volume)
    (h₁ : HasApproxRightLim u x L₁) (h₂ : HasApproxRightLim u x L₂) : L₁ = L₂ :=
  eq_of_tendsto_average_abs_sub (s := fun ρ ↦ Ioo x (x + ρ)) hδ
    (fun _ hρ y hy ↦ ⟨hy.1, by linarith [hy.2, hρ.2]⟩)
    (fun ρ _ hρ ↦ by simp [Real.volume_real_Ioo, max_eq_left hρ.le])
    (fun _ _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) hu h₁ h₂

/-- **Uniqueness of approximate left limits** for functions integrable on `(x - δ, x)` for some
`δ > 0`. -/
theorem HasApproxLeftLim.unique {u : ℝ → ℝ} {x L₁ L₂ δ : ℝ} (hδ : 0 < δ)
    (hu : IntegrableOn u (Ioo (x - δ) x) volume)
    (h₁ : HasApproxLeftLim u x L₁) (h₂ : HasApproxLeftLim u x L₂) : L₁ = L₂ :=
  eq_of_tendsto_average_abs_sub (s := fun ρ ↦ Ioo (x - ρ) x) hδ
    (fun _ hρ y hy ↦ ⟨by linarith [hy.1, hρ.2], hy.2⟩)
    (fun ρ _ hρ ↦ by simp [Real.volume_real_Ioo, max_eq_left hρ.le])
    (fun _ _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) hu h₁ h₂

/-- Local right-sided a.e.-invariance of `HasApproxRightLim`. -/
theorem HasApproxRightLim.congr_ae_Ioo {u v : ℝ → ℝ} {x L δ : ℝ} (hδ : 0 < δ)
    (huv : u =ᵐ[volume.restrict (Ioo x (x + δ))] v)
    (h : HasApproxRightLim u x L) : HasApproxRightLim v x L := by
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ ⟨_, hρδ⟩
  have hsub : Ioo x (x + ρ) ⊆ Ioo x (x + δ) := fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
  refine average_congr ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub huv] with y hy
  rw [hy]

/-- Global a.e.-invariance of `HasApproxRightLim`. -/
theorem HasApproxRightLim.congr_ae {u v : ℝ → ℝ} {x L : ℝ} (huv : u =ᵐ[volume] v)
    (h : HasApproxRightLim u x L) : HasApproxRightLim v x L :=
  h.congr_ae_Ioo zero_lt_one (ae_restrict_of_ae huv)

/-- Local left-sided a.e.-invariance of `HasApproxLeftLim`. -/
theorem HasApproxLeftLim.congr_ae_Ioo {u v : ℝ → ℝ} {x L δ : ℝ} (hδ : 0 < δ)
    (huv : u =ᵐ[volume.restrict (Ioo (x - δ) x)] v)
    (h : HasApproxLeftLim u x L) : HasApproxLeftLim v x L := by
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ ⟨_, hρδ⟩
  have hsub : Ioo (x - ρ) x ⊆ Ioo (x - δ) x := fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  refine average_congr ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub huv] with y hy
  rw [hy]

/-- Global a.e.-invariance of `HasApproxLeftLim`. -/
theorem HasApproxLeftLim.congr_ae {u v : ℝ → ℝ} {x L : ℝ} (huv : u =ᵐ[volume] v)
    (h : HasApproxLeftLim u x L) : HasApproxLeftLim v x L :=
  h.congr_ae_Ioo zero_lt_one (ae_restrict_of_ae huv)

/-- Canonical **approximate right limit** `u(x+)` of `u` at `x`, chosen via `Classical.choose` if an
approximate right limit exists and `0` otherwise. -/
def approxRightLim (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  by classical exact if h : ∃ L : ℝ, HasApproxRightLim u x L then h.choose else 0

/-- Canonical **approximate left limit** `u(x-)` of `u` at `x`, chosen via `Classical.choose` if an
approximate left limit exists and `0` otherwise. -/
def approxLeftLim (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  by classical exact if h : ∃ L : ℝ, HasApproxLeftLim u x L then h.choose else 0

/-- Canonical **approximate jump** `[u](x) := u(x+) - u(x-)` at `x`. -/
def approxJump (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  approxRightLim u x - approxLeftLim u x

/-- The **approximate jump set** `J_u ⊆ Ioo a b` of points in `(a, b)` where
`approxJump u x ≠ 0`. -/
def approxJumpSet (a b : ℝ) (u : ℝ → ℝ) : Set ℝ :=
  {x ∈ Ioo a b | approxJump u x ≠ 0}

@[simp, grind =] theorem mem_approxJumpSet_iff {a b x : ℝ} {u : ℝ → ℝ} :
    x ∈ approxJumpSet a b u ↔ x ∈ Ioo a b ∧ approxJump u x ≠ 0 := Iff.rfl

theorem HasApproxRightLim.approxRightLim_eq {u : ℝ → ℝ} {x L δ : ℝ} (hδ : 0 < δ)
    (hu : IntegrableOn u (Ioo x (x + δ)) volume) (h : HasApproxRightLim u x L) :
    approxRightLim u x = L := by
  classical
  have hex : ∃ L', HasApproxRightLim u x L' := ⟨L, h⟩
  rw [approxRightLim, dite_eq_left hex]
  exact hex.choose_spec.unique hδ hu h

theorem HasApproxLeftLim.approxLeftLim_eq {u : ℝ → ℝ} {x L δ : ℝ} (hδ : 0 < δ)
    (hu : IntegrableOn u (Ioo (x - δ) x) volume) (h : HasApproxLeftLim u x L) :
    approxLeftLim u x = L := by
  classical
  have hex : ∃ L', HasApproxLeftLim u x L' := ⟨L, h⟩
  rw [approxLeftLim, dite_eq_left hex]
  exact hex.choose_spec.unique hδ hu h

/-- Every globally-BV function `v` satisfies `HasApproxRightLim v x (v.rightLim x)` at every
`x : ℝ`. -/
theorem hasApproxRightLim_rightLim_of_bv {v : ℝ → ℝ}
    (hv : BoundedVariationOn v univ) (x : ℝ) :
    HasApproxRightLim v x (v.rightLim x) := by
  rw [hasApproxRightLim_iff, Metric.tendsto_nhds]
  intro ε hε
  have htend : Tendsto v (𝓝[>] x) (𝓝 (v.rightLim x)) := hv.tendsto_rightLim x
  obtain ⟨δ, hδ, hstep⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ ⟨hρ_pos, hρδ⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (average_nonneg_of_ae (Eventually.of_forall fun _ ↦ abs_nonneg _))]
  set s := Ioo x (x + ρ)
  have hs_lt : volume s < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hs_real : volume.real s = ρ := by simp [s, Real.volume_real_Ioo, max_eq_left hρ_pos.le]
  have hv_int : IntegrableOn (fun y ↦ |v y - v.rightLim x|) s volume :=
    (((hv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc
      |>.mono_set Ioo_subset_Icc_self).sub (integrableOn_const hs_lt.ne)).abs
  have hle : ∫ y in s, |v y - v.rightLim x| ≤ ∫ _ in s, ε / 2 :=
    setIntegral_mono_on hv_int (integrableOn_const hs_lt.ne) measurableSet_Ioo fun y hy ↦ by
      have hd := hstep hy.1 (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2])
      rw [Real.dist_eq] at hd; exact hd.le
  rw [setAverage_eq, smul_eq_mul, hs_real]
  rw [setIntegral_const, smul_eq_mul, hs_real] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hρ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hρ_pos.ne', one_mul] at hmul
  linarith

/-- Every globally-BV function `v` satisfies `HasApproxLeftLim v x (v.leftLim x)` at every
`x : ℝ`. -/
theorem hasApproxLeftLim_leftLim_of_bv {v : ℝ → ℝ}
    (hv : BoundedVariationOn v univ) (x : ℝ) :
    HasApproxLeftLim v x (v.leftLim x) := by
  rw [hasApproxLeftLim_iff, Metric.tendsto_nhds]
  intro ε hε
  have htend : Tendsto v (𝓝[<] x) (𝓝 (v.leftLim x)) := hv.tendsto_leftLim x
  obtain ⟨δ, hδ, hstep⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ ⟨hρ_pos, hρδ⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (average_nonneg_of_ae (Eventually.of_forall fun _ ↦ abs_nonneg _))]
  set s := Ioo (x - ρ) x
  have hs_lt : volume s < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hs_real : volume.real s = ρ := by simp [s, Real.volume_real_Ioo, max_eq_left hρ_pos.le]
  have hv_int : IntegrableOn (fun y ↦ |v y - v.leftLim x|) s volume :=
    (((hv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc
      |>.mono_set Ioo_subset_Icc_self).sub (integrableOn_const hs_lt.ne)).abs
  have hle : ∫ y in s, |v y - v.leftLim x| ≤ ∫ _ in s, ε / 2 :=
    setIntegral_mono_on hv_int (integrableOn_const hs_lt.ne) measurableSet_Ioo fun y hy ↦ by
      have hd := hstep hy.2 (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]; linarith [hy.1])
      rw [Real.dist_eq] at hd; exact hd.le
  rw [setAverage_eq, smul_eq_mul, hs_real]
  rw [setIntegral_const, smul_eq_mul, hs_real] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hρ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hρ_pos.ne', one_mul] at hmul
  linarith

end ApproxOneSidedLimits

/-! ### 3. Right-continuous globally-BV representative and jump / measure identification -/

section RightContinuousRepAndJumpMeasure

private def clampExtendRightLim (G : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  if x < a then G.rightLim a
  else if x < b then G.rightLim x
  else G.leftLim b

/-- **Existence of a canonical globally-BV right-continuous representative on `(a, b)`**:
given `a < b` and `u ∈ BV(a, b)`, there exists `uR : ℝ → ℝ` such that:
1. `BoundedVariationOn uR univ`;
2. `uR x = uR a` for `x ≤ a` and `uR x = uR b` for `b ≤ x`;
3. `uR.rightLim x = uR x` and `ContinuousWithinAt uR (Ici x) x` for all `x ∈ ℝ`;
4. `uR =ᵐ[volume.restrict (Ioo a b)] u`;
5. `eVariationOn uR (Ioo a b) = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u`, and
   `eVariationOn uR univ = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u`. -/
theorem exists_rightContinuous_univ_bv_rep_Ioo {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u) :
    ∃ uR : ℝ → ℝ,
      BoundedVariationOn uR univ ∧
      (∀ x ≤ a, uR x = uR a) ∧
      (∀ x ≥ b, uR x = uR b) ∧
      (∀ x, uR.rightLim x = uR x) ∧
      (∀ x, ContinuousWithinAt uR (Ici x) x) ∧
      uR =ᵐ[volume.restrict (Ioo a b)] u ∧
      eVariationOn uR (Ioo a b) = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u ∧
      eVariationOn uR univ = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u := by
  obtain ⟨g, hg_ae, hg_rc, hg_var⟩ :=
    exists_ae_eq_rightContinuous_eVariationOn_Ioo hab hu.integrableOn.locallyIntegrableOn
      hu.totalVariationOn_lt_top
  have hg_bv_ioo : BoundedVariationOn g (Ioo a b) :=
    (hg_var.trans_lt hu.totalVariationOn_lt_top).ne
  obtain ⟨G, hG_bv, hG_eq⟩ :=
    MemBVOn.exists_boundedVariationOn_univ (show MemBVOn g (Ioo a b) from hg_bv_ioo)
  let uR : ℝ → ℝ := clampExtendRightLim G a b
  have huR_ioo : EqOn uR g (Ioo a b) := fun x hx ↦ by
    dsimp [uR, clampExtendRightLim]
    rw [ite_eq_right (not_lt.mpr hx.1.le), ite_eq_left hx.2]
    have hcont : ContinuousWithinAt G (Ici x) x := by
      refine (hg_rc x hx).congr_of_eventuallyEq ?_ (hG_eq hx)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)] with y hy
      exact hG_eq hy
    exact hcont.rightLim_eq.trans (hG_eq hx)
  have huR_ioo_rightLim : EqOn uR G.rightLim (Ioo a b) := fun x hx ↦ by
    dsimp [uR, clampExtendRightLim]
    rw [ite_eq_right (not_lt.mpr hx.1.le), ite_eq_left hx.2]
  have huR_le_a : ∀ x ≤ a, uR x = G.rightLim a := fun x hx ↦ by
    dsimp [uR, clampExtendRightLim]
    rcases hx.lt_or_eq with hlt | h_eq
    · rw [ite_eq_left hlt]
    · subst h_eq; rw [ite_eq_right (lt_irrefl x), ite_eq_left hab]
  have huR_ge_b : ∀ x ≥ b, uR x = G.leftLim b := fun x hx ↦ by
    dsimp [uR, clampExtendRightLim]
    rw [ite_eq_right (not_lt.mpr (hab.le.trans hx)), ite_eq_right (not_lt.mpr hx)]
  have huR_var_le : eVariationOn uR univ ≤ eVariationOn g (Ioo a b) := by
    let φ : ℝ → ℝ := fun x ↦ min (max x a) b
    have hcomp : uR ∘ φ = uR := funext fun x ↦ by
      dsimp [φ]
      rcases lt_or_ge x a with hxa | hax
      · rw [max_eq_right hxa.le, min_eq_left hab.le, huR_le_a a le_rfl, huR_le_a x hxa.le]
      · rcases lt_or_ge x b with hxb | hbx
        · rw [max_eq_left hax, min_eq_left hxb.le]
        · rw [max_eq_left (hab.le.trans hbx), min_eq_right hbx, huR_ge_b b le_rfl, huR_ge_b x hbx]
    have hφ_mono : Monotone φ := fun x y hxy ↦ min_le_min_right b (max_le_max_right a hxy)
    have hφ_maps : MapsTo φ univ (Icc a b) := fun x _ ↦
      ⟨le_min (le_max_right x a) hab.le, min_le_right _ _⟩
    have huniv_le_icc : eVariationOn uR univ ≤ eVariationOn uR (Icc a b) := by
      calc eVariationOn uR univ = eVariationOn (uR ∘ φ) univ := by rw [hcomp]
        _ ≤ eVariationOn uR (Icc a b) :=
          eVariationOn.comp_le_of_monotoneOn uR φ (hφ_mono.monotoneOn _) hφ_maps
    have hicc_le : eVariationOn uR (Icc a b) ≤ eVariationOn g (Ioo a b) := by
      rw [eVariationOn.eVariationOn_eq_strictMonoOn]
      refine iSup_le fun ⟨n, p, hp_mono, hp_mem⟩ ↦ le_of_forall_lt fun c hc ↦ ?_
      have hcluster : ∀ x ∈ Icc a b, MapClusterPt (uR x) (𝓝[Ioo a b] x) g := fun x hx ↦ by
        rcases hx.1.eq_or_lt with hax_eq | hax
        · rw [← hax_eq, huR_le_a a le_rfl]
          have hne : (𝓝[Ioo a b] a).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
            exact left_mem_Icc.mpr hab.le
          have ht : Tendsto g (𝓝[Ioo a b] a) (𝓝 (G.rightLim a)) := by
            have hnhds : 𝓝[Ioo a b] a = 𝓝[>] a := by
              rw [← Ioi_inter_Iio, inter_comm,
                nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hab))]
            rw [hnhds]
            exact (hG_bv.tendsto_rightLim a).congr'
              (by filter_upwards [Ioo_mem_nhdsGT hab] with y hy using hG_eq hy)
          exact hax_eq ▸ ht.mapClusterPt
        · rcases hx.2.lt_or_eq with hxb | hxb_eq
          · have hx_ioo : x ∈ Ioo a b := ⟨hax, hxb⟩
            rw [huR_ioo hx_ioo]
            exact ClusterPt.mono (ClusterPt.of_le_nhds (pure_le_nhds (g x)))
              (by simpa using Filter.map_mono (pure_le_nhdsWithin hx_ioo))
          · rw [hxb_eq, huR_ge_b b le_rfl]
            have hne : (𝓝[Ioo a b] b).NeBot := by
              rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
              exact right_mem_Icc.mpr hab.le
            have ht : Tendsto g (𝓝[Ioo a b] b) (𝓝 (G.leftLim b)) := by
              have hnhds : 𝓝[Ioo a b] b = 𝓝[<] b := by
                rw [← Ioi_inter_Iio,
                  nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hab))]
              rw [hnhds]
              exact (hG_bv.tendsto_leftLim b).congr' (by
                have hev : Ioo a b ∈ 𝓝[<] b := by
                  rw [← Ioi_inter_Iio, inter_comm]
                  exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hab))
                filter_upwards [hev] with y hy using hG_eq hy)
            exact hxb_eq ▸ ht.mapClusterPt
      have hcont : Continuous (fun v : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, edist (v (i + 1)) (v i)) := by
        fun_prop
      have hopen_val : ∀ᶠ v : ℕ → ℝ in 𝓝 (fun i ↦ uR (p i)),
          c < ∑ i ∈ Finset.range n, edist (v (i + 1)) (v i) :=
        (tendsto_order.1 (hcont.continuousAt (x := fun i ↦ uR (p i))).tendsto).1 c hc
      rw [nhds_pi] at hopen_val
      obtain ⟨I, _, V, V_mem, hV⟩ := mem_pi.1 hopen_val
      have hopen_ord : ∀ᶠ v : ℕ → ℝ in 𝓝 p,
          ∀ q ∈ ((Finset.Iic n) ×ˢ (Finset.Iic n)).filter (fun q ↦ q.1 < q.2), v q.1 < v q.2 := by
        rw [Filter.eventually_all_finset]
        intro q hq
        exact IsOpen.mem_nhds (isOpen_lt (by fun_prop) (by fun_prop)) (by grind [StrictMonoOn])
      rw [nhds_pi] at hopen_ord
      obtain ⟨J, _, U, U_mem, hU⟩ := mem_pi.1 hopen_ord
      have hex : ∀ i ∈ Iic n, ∃ x, (g x ∈ V i ∧ x ∈ U i) ∧ x ∈ Ioo a b := fun i hi ↦
        ((((mapClusterPt_iff_frequently.1
          (hcluster (p i) (hp_mem i hi)) (V i) (V_mem i))).and_eventually
          (mem_nhdsWithin_of_mem_nhds (U_mem i))).and_eventually self_mem_nhdsWithin).exists
      choose! v hv hvs using hex
      have hc_lt : c < ∑ i ∈ Finset.range n, edist (g (v (i + 1))) (g (v i)) := by
        let f' : ℕ → ℝ := fun i ↦ if i ∈ Iic n then g (v i) else uR (p i)
        have hsum_eq : (∑ i ∈ Finset.range n, edist (g (v (i + 1))) (g (v i))) =
            ∑ i ∈ Finset.range n, edist (f' (i + 1)) (f' i) :=
          Finset.sum_congr rfl fun i hi ↦ by grind
        rw [hsum_eq]
        refine hV fun i _ ↦ ?_
        have hg_mem : uR (p i) ∈ V i := mem_of_mem_nhds (V_mem i)
        grind
      refine hc_lt.trans_le ?_
      have hv_mono : StrictMonoOn v (Iic n) := by
        let w : ℕ → ℝ := fun i ↦ if i ∈ Iic n then v i else p i
        have hwJ : w ∈ J.pi U := by
          have hpU : ∀ i, p i ∈ U i := fun i ↦ mem_of_mem_nhds (U_mem i)
          grind
        have hw_ord := hU hwJ
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, and_imp,
          Prod.forall] at hw_ord
        grind [StrictMonoOn]
      exact eVariationOn.sum_le_of_monotoneOn_Iic hv_mono.monotoneOn hvs
    exact huniv_le_icc.trans hicc_le
  have huR_bv : BoundedVariationOn uR univ := ne_top_of_le_ne_top hg_bv_ioo huR_var_le
  have huR_rc : ∀ x : ℝ, ContinuousWithinAt uR (Ici x) x := fun x ↦ by
    rcases lt_or_ge x a with hxa | hax
    · have hev : uR =ᶠ[𝓝 x] fun _ ↦ G.rightLim a := by
        filter_upwards [Iio_mem_nhds hxa] with y hy using huR_le_a y hy.le
      exact continuousAt_const.congr hev.symm |>.continuousWithinAt
    · rcases lt_or_ge x b with hxb | hbx
      · have hev : G.rightLim =ᶠ[𝓝[≥] x] uR := by
          have hmem : Ico x b ∈ 𝓝[≥] x := Ico_mem_nhdsGE hxb
          filter_upwards [hmem] with y ⟨hxy, hyb⟩
          rcases (hax.trans hxy).eq_or_lt with h_eq | hay
          · exact ((huR_le_a y (h_eq ▸ le_rfl)).trans (congrArg G.rightLim h_eq)).symm
          · exact (huR_ioo_rightLim ⟨hay, hyb⟩).symm
        have hGx : G.rightLim x = uR x := by
          rcases hax.eq_or_lt with h_eq | hax'
          · exact ((huR_le_a x (h_eq ▸ le_rfl)).trans (congrArg G.rightLim h_eq)).symm
          · exact (huR_ioo_rightLim ⟨hax', hxb⟩).symm
        exact hG_bv.continuousWithinAt_rightLim.congr_of_eventuallyEq hev.symm hGx.symm
      · have hev : (fun _ : ℝ ↦ G.leftLim b) =ᶠ[𝓝[≥] x] uR := by
          filter_upwards [self_mem_nhdsWithin] with y (hxy : x ≤ y)
          exact (huR_ge_b y (hbx.trans hxy)).symm
        exact continuousWithinAt_const.congr_of_eventuallyEq hev.symm (huR_ge_b x hbx)
  have huR_rlim : ∀ x : ℝ, uR.rightLim x = uR x := fun x ↦ (huR_rc x).rightLim_eq
  have huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u :=
    (Filter.EventuallyEq.trans (ae_restrict_of_forall_mem measurableSet_Ioo huR_ioo) hg_ae)
  have huR_var_ioo : eVariationOn uR (Ioo a b) = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u :=
    (eVariationOn.congr huR_ioo).trans hg_var
  have huR_var_univ : eVariationOn uR univ = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u :=
    le_antisymm (huR_var_le.trans_eq hg_var)
      (huR_var_ioo ▸ eVariationOn.mono uR (subset_univ _))
  exact ⟨uR, huR_bv,
    fun x hx ↦ (huR_le_a x hx).trans (huR_le_a a le_rfl).symm,
    fun x hx ↦ (huR_ge_b x hx).trans (huR_ge_b b le_rfl).symm,
    huR_rlim, huR_rc, huR_ae, huR_var_ioo, huR_var_univ⟩

/-- **Existence of approximate one-sided limits on `[a, b]` for `u ∈ BV(a, b)`**:
given `a < b`, `hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u`, and any globally-BV representative
`uR` with `uR =ᵐ[volume.restrict (Ioo a b)] u`, `u` admits approximate right limits `uR.rightLim x`
at every `x ∈ Ico a b` (including `x = a`) and approximate left limits `uR.leftLim x` at every
`x ∈ Ioc a b` (including `x = b`), with `approxJump u x = uR.rightLim x - uR.leftLim x` on `(a, b)`.
-/
theorem hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV {a b : ℝ} {u uR : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u) (huR_bv : BoundedVariationOn uR univ)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u) :
    (∀ x ∈ Ico a b, HasApproxRightLim u x (uR.rightLim x) ∧ approxRightLim u x = uR.rightLim x) ∧
      (∀ x ∈ Ioc a b, HasApproxLeftLim u x (uR.leftLim x) ∧ approxLeftLim u x = uR.leftLim x) ∧
      (∀ x ∈ Ioo a b, approxJump u x = uR.rightLim x - uR.leftLim x) := by
  have hright : ∀ x ∈ Ico a b,
      HasApproxRightLim u x (uR.rightLim x) ∧ approxRightLim u x = uR.rightLim x := by
    intro x hx
    have hδ : 0 < b - x := sub_pos.mpr hx.2
    have hsub : Ioo x (x + (b - x)) ⊆ Ioo a b := fun y hy ↦ ⟨hx.1.trans_lt hy.1, by linarith [hy.2]⟩
    have hae_sub : uR =ᵐ[volume.restrict (Ioo x (x + (b - x)))] u :=
      ae_restrict_of_ae_restrict_of_subset hsub huR_ae
    have hr := (hasApproxRightLim_rightLim_of_bv huR_bv x).congr_ae_Ioo hδ hae_sub
    exact ⟨hr, hr.approxRightLim_eq hδ (hu.integrableOn.mono_set hsub)⟩
  have hleft : ∀ x ∈ Ioc a b,
      HasApproxLeftLim u x (uR.leftLim x) ∧ approxLeftLim u x = uR.leftLim x := by
    intro x hx
    have hδ : 0 < x - a := sub_pos.mpr hx.1
    have hsub : Ioo (x - (x - a)) x ⊆ Ioo a b := fun y hy ↦ ⟨by linarith [hy.1], hy.2.trans_le hx.2⟩
    have hae_sub : uR =ᵐ[volume.restrict (Ioo (x - (x - a)) x)] u :=
      ae_restrict_of_ae_restrict_of_subset hsub huR_ae
    have hl := (hasApproxLeftLim_leftLim_of_bv huR_bv x).congr_ae_Ioo hδ hae_sub
    exact ⟨hl, hl.approxLeftLim_eq hδ (hu.integrableOn.mono_set hsub)⟩
  refine ⟨hright, hleft, fun x hx ↦ ?_⟩
  rw [approxJump, (hright x ⟨hx.1.le, hx.2⟩).2, (hleft x ⟨hx.1, hx.2.le⟩).2]

/-- **`L^∞` embedding and pointwise oscillation bound for `u ∈ BV(a, b)`**:
every `u ∈ BV(a, b)` belongs to `L^∞(a, b)`, and any representative `uR` with
`eVariationOn uR (Ioo a b) = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u` satisfies
`|uR x - uR y| ≤ (totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u).toReal` for all `x, y ∈ Ioo a b`.
-/
theorem memLp_top_Ioo_of_memBV {a b : ℝ} {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u) :
    MemLp u ⊤ (volume.restrict (Ioo a b)) ∧
      ∀ uR : ℝ → ℝ, eVariationOn uR (Ioo a b) = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u →
        ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
          |uR x - uR y| ≤ (totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u).toReal := by
  refine ⟨?_, fun uR huR x hx y hy ↦ ?_⟩
  · rcases le_or_gt b a with hba | hab
    · simp [Ioo_eq_empty_of_le hba]
    · obtain ⟨uR, huR_bv, -, -, -, -, huR_ae, -, -⟩ := exists_rightContinuous_univ_bv_rep_Ioo hab hu
      exact (huR_bv.memLp_top.restrict (Ioo a b)).ae_eq huR_ae
  · rw [← Real.dist_eq, dist_edist, ← huR]
    have hfin : eVariationOn uR (Ioo a b) ≠ ⊤ :=
      (huR.trans_lt hu.totalVariationOn_lt_top).ne
    exact ENNReal.toReal_mono hfin (eVariationOn.edist_le uR hx hy)

/-- Pullback of a signed measure on `ℝ` to `Set.Ioo a b` via Jordan parts and `Measure.comap`. -/
def comapSignedMeasureIoo (a b : ℝ) (μ : SignedMeasure ℝ) : SignedMeasure (Ioo a b) :=
  let hp : IsFiniteMeasure (μ.toJordanDecomposition.posPart.comap ((↑) : Ioo a b → ℝ)) :=
    ⟨by rw [(measurableEmbedding_coe_Ioo a b).comap_apply]; exact measure_lt_top _ _⟩
  let hn : IsFiniteMeasure (μ.toJordanDecomposition.negPart.comap ((↑) : Ioo a b → ℝ)) :=
    ⟨by rw [(measurableEmbedding_coe_Ioo a b).comap_apply]; exact measure_lt_top _ _⟩
  @Measure.toSignedMeasure _ _ (μ.toJordanDecomposition.posPart.comap ((↑) : Ioo a b → ℝ)) hp -
    @Measure.toSignedMeasure _ _ (μ.toJordanDecomposition.negPart.comap ((↑) : Ioo a b → ℝ)) hn

/-- On any measurable subset `s ⊆ Set.Ioo a b`, `comapSignedMeasureIoo a b μ s = μ ((↑) '' s)`. -/
theorem comapSignedMeasureIoo_apply (a b : ℝ) (μ : SignedMeasure ℝ) {s : Set (Ioo a b)}
    (hs : MeasurableSet s) :
    comapSignedMeasureIoo a b μ s = μ (((↑) : Ioo a b → ℝ) '' s) := by
  have hemb := measurableEmbedding_coe_Ioo a b
  have hp : IsFiniteMeasure (μ.toJordanDecomposition.posPart.comap ((↑) : Ioo a b → ℝ)) :=
    ⟨by rw [hemb.comap_apply]; exact measure_lt_top _ _⟩
  have hn : IsFiniteMeasure (μ.toJordanDecomposition.negPart.comap ((↑) : Ioo a b → ℝ)) :=
    ⟨by rw [hemb.comap_apply]; exact measure_lt_top _ _⟩
  rw [comapSignedMeasureIoo, sub_apply,
    Measure.toSignedMeasure_apply_measurable hs,
    Measure.toSignedMeasure_apply_measurable hs,
    measureReal_def, measureReal_def, hemb.comap_apply, hemb.comap_apply,
    μ.apply_eq_posPart_real_sub_negPart_real (hemb.measurableSet_image.mpr hs),
    measureReal_def, measureReal_def]

/-- Total variation of `comapSignedMeasureIoo a b μ` is `(μ.variation).comap (↑)`. -/
theorem variation_comapSignedMeasureIoo (a b : ℝ) (μ : SignedMeasure ℝ) :
    (comapSignedMeasureIoo a b μ).variation = μ.variation.comap ((↑) : Ioo a b → ℝ) := by
  have hemb := measurableEmbedding_coe_Ioo a b
  have hp : IsFiniteMeasure (μ.toJordanDecomposition.posPart.comap ((↑) : Ioo a b → ℝ)) :=
    ⟨by rw [hemb.comap_apply]; exact measure_lt_top _ _⟩
  have hn : IsFiniteMeasure (μ.toJordanDecomposition.negPart.comap ((↑) : Ioo a b → ℝ)) :=
    ⟨by rw [hemb.comap_apply]; exact measure_lt_top _ _⟩
  obtain ⟨S, hSm, hSpos, hSneg⟩ := μ.toJordanDecomposition.mutuallySingular
  have hms : (μ.toJordanDecomposition.posPart.comap ((↑) : Ioo a b → ℝ)) ⟂ₘ
      (μ.toJordanDecomposition.negPart.comap ((↑) : Ioo a b → ℝ)) := by
    refine ⟨((↑) : Ioo a b → ℝ) ⁻¹' S, hSm.preimage measurable_subtypeVal, ?_, ?_⟩
    · rw [hemb.comap_apply]
      exact measure_mono_null (image_preimage_subset _ _) hSpos
    · rw [← preimage_compl, hemb.comap_apply]
      exact measure_mono_null (image_preimage_subset _ _) hSneg
  have hjd : (comapSignedMeasureIoo a b μ).toJordanDecomposition =
      ⟨μ.toJordanDecomposition.posPart.comap ((↑) : Ioo a b → ℝ),
        μ.toJordanDecomposition.negPart.comap ((↑) : Ioo a b → ℝ), hms⟩ :=
    SignedMeasure.toJordanDecomposition_eq rfl
  rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation, hjd]
  ext s hs
  simp only [add_apply, hemb.comap_apply, ← SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation]

/-- Uniqueness of regular finite-variation signed measures on `Ioo a b` tested on `𝓓(Ioo a b)`. -/
theorem signedMeasure_ext_of_testFunction_Ioo {a b : ℝ}
    {μ₁ μ₂ : SignedMeasure (Ioo a b)}
    (h : ∀ ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      ∫ᵛ x : Ioo a b, ψ x.val ∂[mul ℝ ℝ; μ₁] = ∫ᵛ x : Ioo a b, ψ x.val ∂[mul ℝ ℝ; μ₂]) :
    μ₁ = μ₂ := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have _ : LocallyCompactSpace (Ioo a b) := isOpen_Ioo.locallyCompactSpace
  have _ : IsCompletelyMetrizableSpace (Ioo a b) := isOpen_Ioo.isCompletelyMetrizableSpace
  have _ : μ₁.variation.Regular := inferInstance
  have _ : μ₂.variation.Regular := inferInstance
  refine VectorMeasure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let f₀ : ℝ → ℝ := Function.extend Subtype.val f 0
  have hf₀_val : ∀ x : Ioo a b, f₀ x.val = f x := fun x ↦ Subtype.val_injective.extend_apply f 0 x
  have hf₀_cont : Continuous f₀ :=
    f.hasCompactSupport.continuous_extend_zero isOpen_Ioo f.continuous
  let K : Set ℝ := ((↑) : Ioo a b → ℝ) '' tsupport f
  have hK : IsCompact K := f.hasCompactSupport.isCompact.image continuous_subtypeVal
  have hKΩ : K ⊆ (Ω : Set ℝ) := Subtype.coe_image_subset _ _
  have hf₀_supp : tsupport f₀ ⊆ K :=
    f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtypeVal
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open isOpen_Ioo hKΩ
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  let C : ℝ := μ₁.variation.real univ + μ₂.variation.real univ + 1
  have hC_pos : 0 < C := by positivity
  let η : ℝ := ε / C
  have hη_pos : 0 < η := div_pos hε hC_pos
  obtain ⟨ψ, _, hψ_dist⟩ :=
    hf₀_cont.exists_testFunction_dist_le (Ω := Ω) hK hf₀_supp hδ hδΩ hη_pos
  have hbound (σ : SignedMeasure (Ioo a b)) :
      dist (∫ᵛ x : Ioo a b, (f x : ℝ) ∂[mul ℝ ℝ; σ])
        (∫ᵛ x : Ioo a b, ψ x.val ∂[mul ℝ ℝ; σ]) ≤ η * σ.variation.real univ := by
    have hf_int : σ.Integrable f := f.integrable
    have hψ_int : σ.Integrable (fun x : Ioo a b ↦ ψ x.val) := by
      let ψc : C_c(Ioo a b, ℝ) :=
        { toFun := fun x ↦ ψ x.val
          continuous_toFun := ψ.continuous.comp continuous_subtypeVal
          hasCompactSupport' := by
            refine HasCompactSupport.intro'
              (isOpen_Ioo.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
                ψ.hasCompactSupport.isCompact (by
                  rw [Subtype.range_coe_subtype, ofPred_mem_eq]; exact ψ.tsupport_subset))
              ((isClosed_tsupport ψ).preimage continuous_subtypeVal)
              fun x hx ↦ image_eq_zero_of_notMem_tsupport hx }
      exact ψc.integrable
    rw [dist_eq_norm, ← VectorMeasure.integral_sub hf_int hψ_int]
    have hnorm_B : ‖(mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      simp [Real.norm_eq_abs]
    calc
      ‖∫ᵛ x : Ioo a b, (f x - ψ x.val) ∂[mul ℝ ℝ; σ]‖
          ≤ η * ‖(mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * σ.variation.real univ := by
            refine VectorMeasure.norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ ?_)
            rw [← hf₀_val x, ← dist_eq_norm, dist_comm]
            exact hψ_dist x.val
      _ ≤ η * 1 * σ.variation.real univ := by gcongr
      _ = η * σ.variation.real univ := by ring
  calc
    dist (∫ᵛ x : Ioo a b, (f x : ℝ) ∂[mul ℝ ℝ; μ₁])
        (∫ᵛ x : Ioo a b, (f x : ℝ) ∂[mul ℝ ℝ; μ₂])
        ≤ dist (∫ᵛ x : Ioo a b, (f x : ℝ) ∂[mul ℝ ℝ; μ₁])
            (∫ᵛ x : Ioo a b, ψ x.val ∂[mul ℝ ℝ; μ₁]) +
          dist (∫ᵛ x : Ioo a b, ψ x.val ∂[mul ℝ ℝ; μ₁])
            (∫ᵛ x : Ioo a b, (f x : ℝ) ∂[mul ℝ ℝ; μ₂]) :=
          dist_triangle _ _ _
    _ = dist (∫ᵛ x : Ioo a b, (f x : ℝ) ∂[mul ℝ ℝ; μ₁])
          (∫ᵛ x : Ioo a b, ψ x.val ∂[mul ℝ ℝ; μ₁]) +
        dist (∫ᵛ x : Ioo a b, (f x : ℝ) ∂[mul ℝ ℝ; μ₂])
          (∫ᵛ x : Ioo a b, ψ x.val ∂[mul ℝ ℝ; μ₂]) := by
          rw [h ψ, dist_comm (∫ᵛ x : Ioo a b, ψ x.val ∂[mul ℝ ℝ; μ₂])]
    _ ≤ η * μ₁.variation.real univ + η * μ₂.variation.real univ :=
          add_le_add (hbound μ₁) (hbound μ₂)
    _ ≤ 0 + ε := by
          rw [zero_add, ← mul_add]
          dsimp [η, C]
          rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos]
          nlinarith

private lemma integral_comapSignedMeasureIoo_eq {a b : ℝ} (μ : SignedMeasure ℝ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ioo a b) :
    ∫ᵛ x : Ioo a b, φ x.val ∂[mul ℝ ℝ; comapSignedMeasureIoo a b μ] =
      ∫ᵛ x : ℝ, φ x ∂[mul ℝ ℝ; μ] := by
  have hemb := measurableEmbedding_coe_Ioo a b
  let j := μ.toJordanDecomposition
  have hp : IsFiniteMeasure (j.posPart.comap ((↑) : Ioo a b → ℝ)) :=
    ⟨by rw [hemb.comap_apply]; exact measure_lt_top _ _⟩
  have hn : IsFiniteMeasure (j.negPart.comap ((↑) : Ioo a b → ℝ)) :=
    ⟨by rw [hemb.comap_apply]; exact measure_lt_top _ _⟩
  have hK_pre : IsCompact (((↑) : Ioo a b → ℝ) ⁻¹' tsupport φ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hφ_supp.isCompact
      (by rwa [Subtype.range_coe_subtype, ofPred_mem_eq])
  have hcs_sub : HasCompactSupport (fun x : Ioo a b ↦ φ x.val) :=
    HasCompactSupport.intro' hK_pre ((isClosed_tsupport φ).preimage continuous_subtypeVal)
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hφ_int_p : Integrable (fun x : Ioo a b ↦ φ x.val) (j.posPart.comap ((↑) : Ioo a b → ℝ)) :=
    (hφ_cont.comp continuous_subtypeVal).integrable_of_hasCompactSupport hcs_sub
  have hφ_int_n : Integrable (fun x : Ioo a b ↦ φ x.val) (j.negPart.comap ((↑) : Ioo a b → ℝ)) :=
    (hφ_cont.comp continuous_subtypeVal).integrable_of_hasCompactSupport hcs_sub
  have hφ_int_μ : μ.Integrable φ := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  rw [comapSignedMeasureIoo, VectorMeasure.integral_mul_toSignedMeasure_sub hφ_int_p hφ_int_n,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ hφ_int_μ]
  have hcalc (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      ∫ x : Ioo a b, φ x.val ∂ρ.comap ((↑) : Ioo a b → ℝ) = ∫ x : ℝ, φ x ∂ρ := by
    have hmap : (ρ.comap ((↑) : Ioo a b → ℝ)).map ((↑) : Ioo a b → ℝ) = ρ.restrict (Ioo a b) := by
      rw [hemb.map_comap, Subtype.range_coe_subtype, ofPred_mem_eq]
    rw [← hemb.integral_map, hmap]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm)
  rw [hcalc j.posPart, hcalc j.negPart]

/-- **Exact identification of `derivSignedMeasure` with `hv.vectorMeasure` pulled back to
`Set.Ioo a b`** for any globally-BV function `v : ℝ → ℝ`. -/
theorem derivSignedMeasure_eq_comap_vectorMeasure {a b : ℝ} {v : ℝ → ℝ}
    (hv : BoundedVariationOn v univ) :
    derivSignedMeasure a b v = comapSignedMeasureIoo a b (BoundedVariationOn.vectorMeasure hv) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hv_mem : MemBV volume Ω v :=
    memBV_iff.mpr ⟨(hv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc
      |>.mono_set Ioo_subset_Icc_self, hv.totalVariationOn_lt_top Ω⟩
  refine signedMeasure_ext_of_testFunction_Ioo fun ψ ↦ ?_
  have h₁ := integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hv_mem ψ
  have h₂ := hv.integral_deriv_smul_eq_neg_integral_vectorMeasure
    (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport
  have hB : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = mul ℝ ℝ := by ext; simp
  rw [hB] at h₂
  simp only [smul_eq_mul] at h₂
  have h₃ := integral_comapSignedMeasureIoo_eq (a := a) (b := b)
    (BoundedVariationOn.vectorMeasure hv) ψ.continuous ψ.hasCompactSupport ψ.tsupport_subset
  linarith

/-- **Atoms of `derivSignedMeasure` equal approximate jumps**: for `a < b`, `u ∈ BV(a, b)`, and
every `x : Set.Ioo a b`, `(derivSignedMeasure a b u) {x} = approxJump u x.1`. -/
theorem derivSignedMeasure_singleton_eq_approxJump_of_memBV {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u) (x : Ioo a b) :
    derivSignedMeasure a b u {x} = approxJump u x.val := by
  obtain ⟨uR, huR_bv, -, -, -, -, huR_ae, -, -⟩ := exists_rightContinuous_univ_bv_rep_Ioo hab hu
  have hjump := (hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hu huR_bv huR_ae).2.2 x.val
      x.property
  rw [derivSignedMeasure_congr_ae huR_ae.symm,
    derivSignedMeasure_eq_comap_vectorMeasure huR_bv,
    comapSignedMeasureIoo_apply a b _ (measurableSet_singleton x),
    image_singleton, huR_bv.vectorMeasure_singleton, hjump]

/-- **Countability of `approxJumpSet` and summability of jump magnitudes** for `u ∈ BV(a, b)`:
`approxJumpSet a b u` is countable, `x ↦ |approxJump u x.1|` is summable on `approxJumpSet a b u`,
and `∑' x : approxJumpSet a b u, |approxJump u x.1| ≤ (totalVariationOn ...).toReal`. -/
theorem countable_approxJumpSet_and_summable_of_memBV {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u) :
    (approxJumpSet a b u).Countable ∧
      Summable (fun x : approxJumpSet a b u ↦ |approxJump u x.val|) ∧
      (∑' x : approxJumpSet a b u, |approxJump u x.val|) ≤
        (totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u).toReal := by
  let μ := derivSignedMeasure a b u
  have hpos_cnt : (Measure.positiveSingletons μ.totalVariation).Countable :=
    Measure.countable_positiveSingletons μ.totalVariation
  have hsub_pos : ∀ x : approxJumpSet a b u,
      (⟨x.val, x.property.1⟩ : Ioo a b) ∈ Measure.positiveSingletons μ.totalVariation := fun x ↦ by
    rw [Measure.mem_positiveSingletons_iff, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.variation_apply_singleton, eNorm_ne_zero,
      derivSignedMeasure_singleton_eq_approxJump_of_memBV hab hu ⟨x.val, x.property.1⟩]
    exact x.property.2
  let emb : approxJumpSet a b u → Measure.positiveSingletons μ.totalVariation :=
    fun x ↦ ⟨⟨x.val, x.property.1⟩, hsub_pos x⟩
  have hemb_inj : Function.Injective emb := fun x₁ x₂ heq ↦
    Subtype.ext (congrArg (fun z : Measure.positiveSingletons μ.totalVariation ↦ z.val.val) heq)
  have _ : Countable (Measure.positiveSingletons μ.totalVariation) := hpos_cnt.to_subtype
  have hcnt_sub : Countable (approxJumpSet a b u) := hemb_inj.countable
  have hcnt : (approxJumpSet a b u).Countable := Set.countable_coe_iff.mp hcnt_sub
  let g : approxJumpSet a b u → Ioo a b := fun x ↦ ⟨x.val, x.property.1⟩
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦
    Subtype.ext (congrArg (fun z : Ioo a b ↦ z.val) h)
  have hsum_enn : (∑' x : approxJumpSet a b u, ‖approxJump u x.val‖ₑ) ≤
      totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u := by
    have hterm (x : approxJumpSet a b u) :
        ‖approxJump u x.val‖ₑ = μ.totalVariation {g x} := by
      rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_apply_singleton,
        derivSignedMeasure_singleton_eq_approxJump_of_memBV hab hu (g x)]
    simp_rw [hterm]
    have hdisj : Pairwise (Disjoint on fun x : approxJumpSet a b u ↦ ({g x} : Set (Ioo a b))) :=
      fun x₁ x₂ hne ↦ Set.disjoint_singleton.mpr (hg_inj.ne hne)
    rw [← measure_iUnion hdisj fun x ↦ measurableSet_singleton (g x)]
    calc
      μ.totalVariation (⋃ x : approxJumpSet a b u, {g x})
          ≤ μ.totalVariation univ := measure_mono (subset_univ _)
      _ = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u := by
          rw [totalVariation_derivSignedMeasure hu,
            variationMeasure_univ hu.integrableOn.locallyIntegrableOn
              (hfin_of_totalVariationOn_lt_top hu.totalVariationOn_lt_top)]
  have hne_top : (∑' x : approxJumpSet a b u, ‖approxJump u x.val‖ₑ) ≠ ⊤ :=
    (hsum_enn.trans_lt hu.totalVariationOn_lt_top).ne
  have hsummable : Summable (fun x : approxJumpSet a b u ↦ |approxJump u x.val|) := by
    simpa [Real.norm_eq_abs] using tsum_eNorm_ne_top_iff_summable_norm.mp hne_top
  have htsum_le : (∑' x : approxJumpSet a b u, |approxJump u x.val|) ≤
      (totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u).toReal := by
    have hto := ENNReal.toReal_mono hu.totalVariationOn_lt_top.ne hsum_enn
    rw [ENNReal.tsum_toReal_eq fun _ ↦ eNorm_ne_top] at hto
    simpa [toReal_eNorm, Real.norm_eq_abs] using hto
  exact ⟨hcnt, hsummable, htsum_le⟩

end RightContinuousRepAndJumpMeasure

end MeasureTheory

end
