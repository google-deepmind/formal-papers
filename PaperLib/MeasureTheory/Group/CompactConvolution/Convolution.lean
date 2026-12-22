module

public import PaperLib.MeasureTheory.Group.CompactConvolution.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsBounded
import TauCeti.Topology.Algebra.Monoid

/-!
# Riesz–Markov–Kakutani Convolution Monoid and Exact Borel Formulas

This submodule equips `MeasureTheory.RegularProbabilityMeasure G` on an arbitrary compact
Hausdorff topological group `G` with its convolution monoid structure via Riesz–Markov–Kakutani
representation, proves Haar absorption and Dirac/finite-convex multiplication rules, establishes the
exact Borel convolution evaluation formulas without second-countability, and proves compatibility
with product-measure convolution `Measure.mconv` when `G` is second-countable.

## Main declarations

* `MeasureTheory.RegularProbabilityMeasure.convSectionRight`,
  `MeasureTheory.RegularProbabilityMeasure.convSectionLeft`,
  `MeasureTheory.RegularProbabilityMeasure.convFunctional`,
  `MeasureTheory.RegularProbabilityMeasure.conv`,
  `MeasureTheory.RegularProbabilityMeasure.instMonoid`: convolution monoid structure.
* `MeasureTheory.RegularProbabilityMeasure.integral_mul`,
  `MeasureTheory.RegularProbabilityMeasure.integral_mul_swap`,
  `MeasureTheory.RegularProbabilityMeasure.integral_mul_complex`,
  `MeasureTheory.RegularProbabilityMeasure.dirac_mul_dirac`,
  `MeasureTheory.RegularProbabilityMeasure.finsetSum_mul_finsetSum`,
  `MeasureTheory.RegularProbabilityMeasure.haarProb_mul`,
  `MeasureTheory.RegularProbabilityMeasure.mul_haarProb`: integration and algebraic laws.
* `MeasureTheory.RegularProbabilityMeasure.aemeasurable_measure_mul_inv`,
  `MeasureTheory.RegularProbabilityMeasure.mul_apply`,
  `MeasureTheory.RegularProbabilityMeasure.mul_apply_swap`,
  `MeasureTheory.RegularProbabilityMeasure.toMeasure_mul_eq_mconv`: exact Borel convolution
  formulas and agreement with `Measure.mconv`.

## References

* M. N. N. Namboodiri, *Regularity Of The Semi-group Of Regular Probability Measures On Compact
  Hausdorff Topological Groups*, arXiv:2204.09478 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Pointwise Topology

namespace MeasureTheory

namespace RegularProbabilityMeasure

private lemma continuous_integral_curry {G E : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : RegularProbabilityMeasure G) {φ : G × G → E} (hφ : Continuous φ) :
    Continuous fun x : G ↦ ∫ y, φ (x, y) ∂ρ.toMeasure := by
  let Φ : C(G, C(G, E)) := ContinuousMap.curry ⟨φ, hφ⟩
  let L : C(G, E) →L[ℝ] E := LinearMap.mkContinuous
    { toFun ψ := ∫ y, ψ y ∂ρ.toMeasure
      map_add' ψ₁ ψ₂ := integral_add
        (ψ₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (ψ₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' c ψ := integral_smul c ψ }
    1 fun ψ ↦ by
      rw [one_mul]
      calc ‖∫ y, ψ y ∂ρ.toMeasure‖
          ≤ ∫ y, ‖ψ y‖ ∂ρ.toMeasure := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : G, ‖ψ‖ ∂ρ.toMeasure :=
            integral_mono
              (ψ.continuous.norm.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) (fun y ↦ ψ.norm_coe_le_norm y)
        _ = ‖ψ‖ := by simp
  exact (L.continuous.comp Φ.continuous).congr fun _ ↦ rfl

section Convolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Given `ν` and `f : C(G, ℝ)`, the right-averaged continuous function `x ↦ ∫ y, f (x * y) ∂ν`. -/
noncomputable def convSectionRight (ν : RegularProbabilityMeasure G) (f : C(G, ℝ)) : C(G, ℝ) where
  toFun x := ∫ y, f (x * y) ∂ν.toMeasure
  continuous_toFun :=
    let Φ : C(G, C(G, ℝ)) := ContinuousMap.curry ⟨fun p : G × G ↦ f (p.1 * p.2), by fun_prop⟩
    let L : C(G, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun ψ := ∫ y, ψ y ∂ν.toMeasure
        map_add' ψ₁ ψ₂ := integral_add
          (ψ₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (ψ₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        map_smul' c ψ := integral_smul c ψ }
      1 fun ψ ↦ by
        rw [one_mul]
        calc ‖∫ y, ψ y ∂ν.toMeasure‖
            ≤ ∫ y, ‖ψ y‖ ∂ν.toMeasure := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : G, ‖ψ‖ ∂ν.toMeasure :=
              integral_mono
                (ψ.continuous.norm.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (integrable_const _) (fun y ↦ ψ.norm_coe_le_norm y)
          _ = ‖ψ‖ := by simp
    (L.continuous.comp Φ.continuous).congr fun _ ↦ rfl

/-- Pointwise evaluation of `RegularProbabilityMeasure.convSectionRight`. -/
@[simp, grind =]
theorem convSectionRight_apply (ν : RegularProbabilityMeasure G) (f : C(G, ℝ)) (x : G) :
    convSectionRight ν f x = ∫ y, f (x * y) ∂ν.toMeasure := rfl

/-- Given `μ` and `f : C(G, ℝ)`, the left-averaged continuous function `y ↦ ∫ x, f (x * y) ∂μ`. -/
noncomputable def convSectionLeft (μ : RegularProbabilityMeasure G) (f : C(G, ℝ)) : C(G, ℝ) where
  toFun y := ∫ x, f (x * y) ∂μ.toMeasure
  continuous_toFun :=
    let Φ : C(G, C(G, ℝ)) := ContinuousMap.curry ⟨fun p : G × G ↦ f (p.2 * p.1), by fun_prop⟩
    let L : C(G, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun ψ := ∫ x, ψ x ∂μ.toMeasure
        map_add' ψ₁ ψ₂ := integral_add
          (ψ₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (ψ₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        map_smul' c ψ := integral_smul c ψ }
      1 fun ψ ↦ by
        rw [one_mul]
        calc ‖∫ x, ψ x ∂μ.toMeasure‖
            ≤ ∫ x, ‖ψ x‖ ∂μ.toMeasure := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : G, ‖ψ‖ ∂μ.toMeasure :=
              integral_mono
                (ψ.continuous.norm.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (integrable_const _) (fun x ↦ ψ.norm_coe_le_norm x)
          _ = ‖ψ‖ := by simp
    (L.continuous.comp Φ.continuous).congr fun _ ↦ rfl

/-- Pointwise evaluation of `RegularProbabilityMeasure.convSectionLeft`. -/
@[simp, grind =]
theorem convSectionLeft_apply (μ : RegularProbabilityMeasure G) (f : C(G, ℝ)) (y : G) :
    convSectionLeft μ f y = ∫ x, f (x * y) ∂μ.toMeasure := rfl

private lemma convSectionRight_add (ν : RegularProbabilityMeasure G) (f₁ f₂ : C(G, ℝ)) :
    convSectionRight ν (f₁ + f₂) = convSectionRight ν f₁ + convSectionRight ν f₂ := by
  ext x
  simp only [convSectionRight_apply, add_apply]
  exact integral_add
    ((f₁.continuous.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((f₂.continuous.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private lemma convSectionRight_smul (ν : RegularProbabilityMeasure G) (c : ℝ) (f : C(G, ℝ)) :
    convSectionRight ν (c • f) = c • convSectionRight ν f := by
  ext x
  simp only [convSectionRight_apply, smul_apply, smul_eq_mul]
  exact integral_const_mul c _

variable [T2Space G]

/-- Positive linear functional defining convolution of `μ` and `ν`. -/
noncomputable def convFunctional (μ ν : RegularProbabilityMeasure G) : C_c(G, ℝ) →ₚ[ℝ] ℝ where
  toFun f := ∫ x, convSectionRight ν f.toContinuousMap x ∂μ.toMeasure
  map_add' f₁ f₂ := by
    have heq : (f₁ + f₂).toContinuousMap = f₁.toContinuousMap + f₂.toContinuousMap := rfl
    rw [heq, convSectionRight_add]
    exact integral_add
      ((convSectionRight ν f₁.toContinuousMap).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((convSectionRight ν f₂.toContinuousMap).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  map_smul' c f := by
    have heq : (c • f).toContinuousMap = c • f.toContinuousMap := rfl
    rw [heq, convSectionRight_smul]
    exact integral_const_mul c _
  monotone' f₁ f₂ hf :=
    integral_mono
      ((convSectionRight ν f₁.toContinuousMap).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((convSectionRight ν f₂.toContinuousMap).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun x ↦ integral_mono
        ((f₁.toContinuousMap.continuous.comp
          (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((f₂.toContinuousMap.continuous.comp
          (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun y ↦ hf (x * y)

/-- Riesz–Markov–Kakutani convolution of two regular probability measures. -/
noncomputable def conv (μ ν : RegularProbabilityMeasure G) : RegularProbabilityMeasure G where
  toMeasure := RealRMK.rieszMeasure (convFunctional μ ν)
  isProbabilityMeasure := by
    refine ⟨?_⟩
    let oneC : C_c(G, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
    have h_int : ∫ x, (oneC : G → ℝ) x ∂RealRMK.rieszMeasure (convFunctional μ ν) =
        convFunctional μ ν oneC := RealRMK.integral_rieszMeasure (convFunctional μ ν) oneC
    have h_eval : convFunctional μ ν oneC = 1 := by
      change ∫ x, ∫ y, (1 : ℝ) ∂ν.toMeasure ∂μ.toMeasure = 1
      simp
    rw [h_eval] at h_int
    have h_univ : (RealRMK.rieszMeasure (convFunctional μ ν)).real Set.univ = 1 := by
      simpa [oneC, measureReal_def] using h_int
    rw [measureReal_def] at h_univ
    exact (ENNReal.toReal_eq_one_iff _).mp h_univ
  regular := RealRMK.regular_rieszMeasure (convFunctional μ ν)

private lemma integral_conv (μ ν : RegularProbabilityMeasure G) (f : C(G, ℝ)) :
    ∫ z, f z ∂(conv μ ν).toMeasure = ∫ x, ∫ y, f (x * y) ∂ν.toMeasure ∂μ.toMeasure :=
  RealRMK.integral_rieszMeasure (convFunctional μ ν) ⟨f, HasCompactSupport.of_compactSpace _⟩

private theorem conv_assoc (μ ν ρ : RegularProbabilityMeasure G) :
    conv (conv μ ν) ρ = conv μ (conv ν ρ) := by
  refine ext_of_integral_eq fun f ↦ ?_
  rw [integral_conv, integral_conv]
  have hL : (∫ x, ∫ z, f (x * z) ∂ρ.toMeasure ∂(conv μ ν).toMeasure) =
      ∫ u, ∫ v, ∫ z, f (u * v * z) ∂ρ.toMeasure ∂ν.toMeasure ∂μ.toMeasure := by
    simpa [convSectionRight_apply] using integral_conv μ ν (convSectionRight ρ f)
  have hR : (∫ u, ∫ w, f (u * w) ∂(conv ν ρ).toMeasure ∂μ.toMeasure) =
      ∫ u, ∫ v, ∫ z, f (u * (v * z)) ∂ρ.toMeasure ∂ν.toMeasure ∂μ.toMeasure := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    exact integral_conv ν ρ ⟨fun w ↦ f (u * w), by fun_prop⟩
  rw [hL, hR]
  simp_rw [mul_assoc]

private theorem dirac_one_conv (μ : RegularProbabilityMeasure G) : conv (dirac 1) μ = μ := by
  refine ext_of_integral_eq fun f ↦ ?_
  rw [integral_conv, toMeasure_dirac', integral_dirac]
  simp

private theorem conv_dirac_one (μ : RegularProbabilityMeasure G) : conv μ (dirac 1) = μ := by
  refine ext_of_integral_eq fun f ↦ ?_
  rw [integral_conv]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  rw [toMeasure_dirac']
  simp

/-- The convolution monoid structure on `RegularProbabilityMeasure G` with identity `dirac 1`. -/
noncomputable instance instMonoid : Monoid (RegularProbabilityMeasure G) where
  mul := conv
  mul_assoc μ ν ρ := by exact conv_assoc μ ν ρ
  one := dirac 1
  one_mul μ := by exact dirac_one_conv μ
  mul_one μ := by exact conv_dirac_one μ

/-- Definitional formula for `1 : RegularProbabilityMeasure G`. -/
theorem one_def : (1 : RegularProbabilityMeasure G) = dirac 1 := rfl

/-- Underlying measure of `1 : RegularProbabilityMeasure G`. -/
@[simp]
theorem toMeasure_one : (1 : RegularProbabilityMeasure G).toMeasure = Measure.dirac 1 := rfl

/-- Support of `1 : RegularProbabilityMeasure G`. -/
@[simp]
theorem support_one : (1 : RegularProbabilityMeasure G).support = {1} := support_dirac 1

/-- Integration formula for convolution against real-valued continuous functions:
`∫ z, f z ∂(μ * ν) = ∫ x, ∫ y, f (x * y) ∂ν ∂μ`. -/
theorem integral_mul (μ ν : RegularProbabilityMeasure G) (f : C(G, ℝ)) :
    ∫ z, f z ∂(μ * ν).toMeasure = ∫ x, ∫ y, f (x * y) ∂ν.toMeasure ∂μ.toMeasure :=
  integral_conv μ ν f

/-- Swapped Fubini integration formula for convolution against real-valued continuous functions:
`∫ z, f z ∂(μ * ν) = ∫ y, ∫ x, f (x * y) ∂μ ∂ν`. -/
theorem integral_mul_swap (μ ν : RegularProbabilityMeasure G) (f : C(G, ℝ)) :
    ∫ z, f z ∂(μ * ν).toMeasure = ∫ y, ∫ x, f (x * y) ∂μ.toMeasure ∂ν.toMeasure := by
  rw [integral_mul]
  let F : G → G → ℝ := fun x y ↦ f (x * y)
  have hFc : Continuous (Function.uncurry F) :=
    f.continuous.comp (continuous_fst.mul continuous_snd)
  exact integral_integral_swap_of_hasCompactSupport hFc (HasCompactSupport.of_compactSpace _)

/-- Integration formula for convolution against complex-valued continuous functions:
`∫ z, f z ∂(μ * ν) = ∫ x, ∫ y, f (x * y) ∂ν ∂μ`. -/
theorem integral_mul_complex (μ ν : RegularProbabilityMeasure G) (f : C(G, ℂ)) :
    ∫ z, f z ∂(μ * ν).toMeasure = ∫ x, ∫ y, f (x * y) ∂ν.toMeasure ∂μ.toMeasure := by
  let fRe : C(G, ℝ) := ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fIm : C(G, ℝ) := ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
  have hRe := integral_mul μ ν fRe
  have hIm := integral_mul μ ν fIm
  have hf_int : ∀ ρ : RegularProbabilityMeasure G, Integrable f ρ.toMeasure := fun ρ ↦
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_re_lhs : (∫ z, f z ∂(μ * ν).toMeasure).re = ∫ z, fRe z ∂(μ * ν).toMeasure := by
    simpa [fRe] using (Complex.reCLM.integral_comp_comm (hf_int (μ * ν))).symm
  have h_im_lhs : (∫ z, f z ∂(μ * ν).toMeasure).im = ∫ z, fIm z ∂(μ * ν).toMeasure := by
    simpa [fIm] using (Complex.imCLM.integral_comp_comm (hf_int (μ * ν))).symm
  have h_rhs_int : Integrable (fun x ↦ ∫ y, f (x * y) ∂ν.toMeasure) μ.toMeasure :=
    (continuous_integral_curry ν (f.continuous.comp
      (continuous_fst.mul continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_re_rhs : (∫ x, ∫ y, f (x * y) ∂ν.toMeasure ∂μ.toMeasure).re =
      ∫ x, ∫ y, fRe (x * y) ∂ν.toMeasure ∂μ.toMeasure := by
    have h1 := (Complex.reCLM.integral_comp_comm h_rhs_int).symm
    change (∫ x, ∫ y, f (x * y) ∂ν.toMeasure ∂μ.toMeasure).re =
      ∫ x, (∫ y, f (x * y) ∂ν.toMeasure).re ∂μ.toMeasure at h1
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact (Complex.reCLM.integral_comp_comm
      ((f.continuous.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
  have h_im_rhs : (∫ x, ∫ y, f (x * y) ∂ν.toMeasure ∂μ.toMeasure).im =
      ∫ x, ∫ y, fIm (x * y) ∂ν.toMeasure ∂μ.toMeasure := by
    have h1 := (Complex.imCLM.integral_comp_comm h_rhs_int).symm
    change (∫ x, ∫ y, f (x * y) ∂ν.toMeasure ∂μ.toMeasure).im =
      ∫ x, (∫ y, f (x * y) ∂ν.toMeasure).im ∂μ.toMeasure at h1
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact (Complex.imCLM.integral_comp_comm
      ((f.continuous.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
  exact Complex.ext (by rw [h_re_lhs, hRe, ← h_re_rhs]) (by rw [h_im_lhs, hIm, ← h_im_rhs])

/-- Convolution of two Dirac measures: `dirac x * dirac y = dirac (x * y)`. -/
@[simp]
theorem dirac_mul_dirac (x y : G) : dirac x * dirac y = dirac (x * y) := by
  refine ext_of_integral_eq fun f ↦ ?_
  rw [integral_mul, toMeasure_dirac', toMeasure_dirac', integral_dirac]
  simp

/-- Convolution on the left by a Dirac measure acts by left translation. -/
theorem integral_dirac_mul (x : G) (ν : RegularProbabilityMeasure G) (f : C(G, ℝ)) :
    ∫ z, f z ∂(dirac x * ν).toMeasure = ∫ y, f (x * y) ∂ν.toMeasure := by
  rw [integral_mul, toMeasure_dirac', integral_dirac]

/-- Convolution on the right by a Dirac measure acts by right translation. -/
theorem integral_mul_dirac (μ : RegularProbabilityMeasure G) (y : G) (f : C(G, ℝ)) :
    ∫ z, f z ∂(μ * dirac y).toMeasure = ∫ x, f (x * y) ∂μ.toMeasure := by
  rw [integral_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  rw [toMeasure_dirac']
  simp

/-- Convolution of two finite convex combinations of Dirac measures. -/
theorem finsetSum_mul_finsetSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ≥0) (hw : ∑ i, w i = 1) (u : ι → G)
    (v : κ → ℝ≥0) (hv : ∑ j, v j = 1) (y : κ → G) :
    finsetSum w hw u * finsetSum v hv y =
      finsetSum (fun p : ι × κ ↦ w p.1 * v p.2)
        (by simp [Fintype.sum_prod_type, ← Finset.mul_sum, hw, hv])
        (fun p : ι × κ ↦ u p.1 * y p.2) := by
  refine ext_of_integral_eq fun f ↦ ?_
  rw [integral_mul, integral_finsetSum]
  have hleft :
      (∫ x, ∫ z, f (x * z) ∂(finsetSum v hv y).toMeasure ∂(finsetSum w hw u).toMeasure) =
        ∑ i : ι, (w i : ℝ) * ∑ j : κ, (v j : ℝ) * f (u i * y j) := by
    have hsec :
        (fun x : G ↦ ∫ z, f (x * z) ∂(finsetSum v hv y).toMeasure) =
          convSectionRight (finsetSum v hv y) f := rfl
    rw [hsec, integral_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [convSectionRight_apply]
    let fi : C(G, ℝ) := ⟨fun z ↦ f (u i * z), by fun_prop⟩
    simpa [fi, smul_eq_mul] using congrArg ((w i : ℝ) * ·) (integral_finsetSum v hv y fi)
  rw [hleft, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [smul_eq_mul, mul_assoc]

/-- Left absorption of convolution by normalized Haar measure: `haarProb G * μ = haarProb G`. -/
@[simp]
theorem haarProb_mul (μ : RegularProbabilityMeasure G) : haarProb G * μ = haarProb G := by
  refine ext_of_integral_eq fun f ↦ ?_
  rw [integral_mul_swap]
  have hconst : ∀ y : G,
      ∫ x, f (x * y) ∂(haarProb G).toMeasure = ∫ x, f x ∂(haarProb G).toMeasure := fun y ↦ by
    have hmap := integral_map (continuous_id.mul continuous_const).aemeasurable
      f.continuous.aestronglyMeasurable (μ := Measure.haarProbMeasure G) (φ := fun x ↦ x * y)
    rw [MeasureTheory.map_mul_right_eq_self] at hmap
    simpa [toMeasure_haarProb] using hmap.symm
  simp_rw [hconst, integral_const, smul_eq_mul, measureReal_univ, one_mul]

/-- Right absorption of convolution by normalized Haar measure: `μ * haarProb G = haarProb G`. -/
@[simp]
theorem mul_haarProb (μ : RegularProbabilityMeasure G) : μ * haarProb G = haarProb G := by
  refine ext_of_integral_eq fun f ↦ ?_
  rw [integral_mul]
  have hconst : ∀ x : G,
      ∫ y, f (x * y) ∂(haarProb G).toMeasure = ∫ y, f y ∂(haarProb G).toMeasure := fun x ↦ by
    have hmap := integral_map (continuous_const_mul x).aemeasurable
      f.continuous.aestronglyMeasurable (μ := Measure.haarProbMeasure G) (φ := fun y ↦ x * y)
    rw [MeasureTheory.map_mul_left_eq_self] at hmap
    simpa [toMeasure_haarProb] using hmap.symm
  simp_rw [hconst, integral_const, smul_eq_mul, measureReal_univ, one_mul]

omit [CompactSpace G] [BorelSpace G] [T2Space G] in
private lemma lowerSemicontinuous_measure_mul_inv (μ : RegularProbabilityMeasure G)
    {U : Set G} (hU : IsOpen U) :
    LowerSemicontinuous fun y : G ↦ μ.toMeasure (U * {y⁻¹}) := by
  intro y₀ r hr
  have hU_pre : U * {y₀⁻¹} = (fun x ↦ x * y₀) ⁻¹' U := by ext x; simp
  have hU_open : IsOpen (U * {y₀⁻¹}) :=
    hU_pre ▸ hU.preimage (continuous_id.mul continuous_const)
  obtain ⟨K, hKU, hKc, hrK⟩ := hU_open.exists_lt_isCompact hr
  have hMaps : MapsTo (· * y₀) K U := fun x hx ↦ by
    have := hKU hx
    rw [hU_pre] at this
    exact this
  have hW_open : IsOpen {y : G | MapsTo (· * y) K U} :=
    hKc.isOpen_setOf_mapsTo_mul hU
  filter_upwards [hW_open.mem_nhds hMaps] with y hy
  refine hrK.trans_le (measure_mono fun x hx ↦ ?_)
  exact ⟨x * y, hy hx, y⁻¹, Set.mem_singleton y⁻¹, by group⟩

private lemma mul_apply_isOpen_le (μ ν : RegularProbabilityMeasure G)
    {U : Set G} (hU : IsOpen U) :
    (μ * ν).toMeasure U ≤ ∫⁻ y, μ.toMeasure (U * {y⁻¹}) ∂ν.toMeasure := by
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨K, hKU, hKc, hrK⟩ := hU.exists_lt_isCompact hr
  obtain ⟨f, hfU, hfK, hf01⟩ :=
    exists_bounded_zero_one_of_closed hU.isClosed_compl hKc.isClosed
      (Set.disjoint_compl_left_iff_subset.mpr hKU)
  have hf_nn : ∀ x : G, 0 ≤ f x := fun x ↦ (hf01 x).1
  have h_le_int : (μ * ν).toMeasure K ≤ ENNReal.ofReal (∫ z, f z ∂(μ * ν).toMeasure) := by
    have hK_int : (μ * ν).toMeasure.real K ≤ ∫ z, f z ∂(μ * ν).toMeasure := by
      rw [← integral_indicator_one hKc.measurableSet]
      refine integral_mono
        ((continuousOn_const.integrableOn_compact hKc).integrable_indicator hKc.measurableSet)
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun x ↦ ?_
      by_cases hx : x ∈ K
      · simp [hx, hfK hx]
      · simp [hx, hf_nn x]
    calc (μ * ν).toMeasure K
        = ENNReal.ofReal ((μ * ν).toMeasure.real K) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (∫ z, f z ∂(μ * ν).toMeasure) := ENNReal.ofReal_le_ofReal hK_int
  have h_swap : ∫ z, f z ∂(μ * ν).toMeasure = ∫ y, ∫ x, f (x * y) ∂μ.toMeasure ∂ν.toMeasure :=
    integral_mul_swap μ ν f.toContinuousMap
  have h_y_le : ∀ y : G,
      ENNReal.ofReal (∫ x, f (x * y) ∂μ.toMeasure) ≤ μ.toMeasure (U * {y⁻¹}) := fun y ↦ by
    have hint_y : Integrable (fun x ↦ f (x * y)) μ.toMeasure :=
      (f.continuous.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hU_pre : U * {y⁻¹} = (fun x ↦ x * y) ⁻¹' U := by ext x; simp
    have hUo : IsOpen (U * {y⁻¹}) :=
      hU_pre ▸ hU.preimage (continuous_id.mul continuous_const)
    have h_real : ∫ x, f (x * y) ∂μ.toMeasure ≤ μ.toMeasure.real (U * {y⁻¹}) := by
      rw [← integral_indicator_one hUo.measurableSet]
      refine integral_mono hint_y
        (IntegrableOn.integrable_indicator (integrableOn_const (hs := measure_ne_top _ _))
          hUo.measurableSet) fun x ↦ ?_
      by_cases hx : x ∈ U * {y⁻¹}
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact (hf01 (x * y)).2
      · have hxy : x * y ∈ Uᶜ := by rwa [hU_pre] at hx
        rw [Set.indicator_of_notMem hx]
        exact (hfU hxy).le
    exact (ENNReal.ofReal_le_ofReal h_real).trans_eq
      (by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  have h_outer_int : Integrable (fun y ↦ ∫ x, f (x * y) ∂μ.toMeasure) ν.toMeasure :=
    (convSectionLeft μ f.toContinuousMap).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_lint_eq : ENNReal.ofReal (∫ y, ∫ x, f (x * y) ∂μ.toMeasure ∂ν.toMeasure) =
      ∫⁻ y, ENNReal.ofReal (∫ x, f (x * y) ∂μ.toMeasure) ∂ν.toMeasure :=
    ofReal_integral_eq_lintegral_ofReal h_outer_int
      (Eventually.of_forall fun y ↦ integral_nonneg fun x ↦ hf_nn (x * y))
  refine hrK.trans_le (h_le_int.trans ?_)
  rw [h_swap, h_lint_eq]
  exact lintegral_mono h_y_le

private lemma le_mul_apply_isOpen_real (μ ν : RegularProbabilityMeasure G)
    {U : Set G} (hU : IsOpen U) :
    ∫⁻ y, μ.toMeasure (U * {y⁻¹}) ∂ν.toMeasure ≤ (μ * ν).toMeasure U := by
  classical
  have hLSC := lowerSemicontinuous_measure_mul_inv μ hU
  have hg_meas : Measurable (fun y : G ↦ μ.toMeasure (U * {y⁻¹})) := hLSC.measurable
  have hg_lt_top : ∀ y : G, μ.toMeasure (U * {y⁻¹}) ≠ ⊤ := fun y ↦ measure_ne_top _ _
  have h_real_le : ∀ ε : ℝ, 0 < ε →
      ∫ y, μ.toMeasure.real (U * {y⁻¹}) ∂ν.toMeasure ≤ (μ * ν).toMeasure.real U + ε := by
    intro ε hε
    obtain ⟨N, hN_pos, hN_bound⟩ : ∃ N : ℕ, 0 < N ∧ (2 : ℝ) / N < ε / 2 := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
      refine ⟨N + 1, Nat.succ_pos N, ?_⟩
      push_cast
      have h2 : (2 : ℝ) / ((N : ℝ) + 1) = 2 * (1 / ((N : ℝ) + 1)) := by ring
      linarith
    have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    let V : Fin N → Set G := fun k ↦ {y : G | (k : ℝ) / N < μ.toMeasure.real (U * {y⁻¹})}
    have hV_open : ∀ k : Fin N, IsOpen (V k) := fun k ↦ by
      have hV_eq : V k = (fun y : G ↦ μ.toMeasure (U * {y⁻¹})) ⁻¹'
          Set.Ioi (ENNReal.ofReal ((k : ℝ) / N)) := by
        ext y
        simp only [V, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hg_lt_top y), measureReal_def]
      rw [hV_eq]
      exact hLSC.isOpen_preimage _
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := by positivity
    have hC_exists : ∀ k : Fin N, ∃ C : Set G, C ⊆ V k ∧ IsCompact C ∧
        ν.toMeasure.real (V k) ≤ ν.toMeasure.real C + δ := fun k ↦ by
      have hδ_ne : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      obtain ⟨C, hCV, hCc, hVC⟩ :=
        (hV_open k).measurableSet.exists_isCompact_sdiff_lt (measure_ne_top ν.toMeasure (V k)) hδ_ne
      refine ⟨C, hCV, hCc, ?_⟩
      have h_sdiff : ν.toMeasure.real (V k) - ν.toMeasure.real C =
          ν.toMeasure.real (V k \ C) := by
        simp only [measureReal_def]
        rw [← ENNReal.toReal_sub_of_le (measure_mono hCV) (measure_ne_top _ _),
          measure_sdiff hCV hCc.nullMeasurableSet (measure_ne_top _ _)]
      have h_lt : ν.toMeasure.real (V k \ C) < δ := by
        rw [measureReal_def]
        exact ENNReal.toReal_lt_of_lt_ofReal hVC
      linarith
    choose C hC_sub hC_compact hC_meas using hC_exists
    have h_cover : ∀ k : Fin N,
        ∃ (m : ℕ) (K L : Fin m → Set G),
          (∀ j, IsCompact (K j) ∧ IsCompact (L j)) ∧
          (∀ j, K j * L j ⊆ U) ∧
          (∀ j, (k : ℝ) / N < μ.toMeasure.real (K j)) ∧
          (C k ⊆ ⋃ j, L j) := fun k ↦ by
      have hy_step : ∀ y : C k, ∃ K L : Set G, IsCompact K ∧ IsCompact L ∧
          K * L ⊆ U ∧ (k : ℝ) / N < μ.toMeasure.real K ∧ y.val ∈ interior L := by
        intro ⟨y, hy⟩
        have hU_pre : U * {y⁻¹} = (fun x ↦ x * y) ⁻¹' U := by ext x; simp
        have hU_open : IsOpen (U * {y⁻¹}) :=
          hU_pre ▸ hU.preimage (continuous_id.mul continuous_const)
        have h_lt : ENNReal.ofReal ((k : ℝ) / N) < μ.toMeasure (U * {y⁻¹}) := by
          rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hg_lt_top y)]
          exact hC_sub k hy
        obtain ⟨K, hKU, hKc, hrK⟩ := hU_open.exists_lt_isCompact h_lt
        have hMaps : MapsTo (· * y) K U := fun x hx ↦ by
          have := hKU hx; rw [hU_pre] at this; exact this
        have hW_open : IsOpen {z : G | MapsTo (· * z) K U} :=
          hKc.isOpen_setOf_mapsTo_mul hU
        obtain ⟨L, hLc, hL_nhds, hLW⟩ := exists_compact_subset hW_open hMaps
        refine ⟨K, L, hKc, hLc, ?_, ?_, hL_nhds⟩
        · rintro _ ⟨x, hx, z, hz, rfl⟩
          exact hLW hz hx
        · exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).mp hrK
      choose K₀ L₀ hKc₀ hLc₀ hKL₀ hμK₀ hL_nhds₀ using hy_step
      obtain ⟨t, ht_sub, ht_cov⟩ := (hC_compact k).elim_nhds_subcover
        (fun y : G ↦ if hy : y ∈ C k then interior (L₀ ⟨y, hy⟩) else Set.univ)
        fun y hy ↦ by
          change (if hy' : y ∈ C k then interior (L₀ ⟨y, hy'⟩) else Set.univ) ∈ 𝓝 y
          split_ifs
          exact isOpen_interior.mem_nhds (hL_nhds₀ ⟨y, hy⟩)
      let e := t.equivFin
      let pt : Fin t.card → C k :=
          fun j ↦ ⟨(e.symm j).val, ht_sub (e.symm j).val (e.symm j).property⟩
      refine ⟨t.card, fun j ↦ K₀ (pt j), fun j ↦ L₀ (pt j),
        fun j ↦ ⟨hKc₀ (pt j), hLc₀ (pt j)⟩, fun j ↦ hKL₀ (pt j), fun j ↦ hμK₀ (pt j),
        fun y hy ↦ ?_⟩
      obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
      have hzC : z ∈ C k := ht_sub z hz
      have h_int : y ∈ interior (L₀ ⟨z, hzC⟩) := by simpa [hzC] using hyz
      have h_pt : pt (e ⟨z, hz⟩) = ⟨z, hzC⟩ := Subtype.ext (by simp [pt])
      exact Set.mem_iUnion.mpr ⟨e ⟨z, hz⟩, h_pt ▸ interior_subset h_int⟩
    choose m K L hKL_c hKL_sub hK_meas hC_cov using h_cover
    have h_bump : ∀ (k : Fin N) (j : Fin (m k)), ∃ φ : G →ᵇ ℝ,
        EqOn φ 0 Uᶜ ∧ EqOn φ 1 (K k j * L k j) ∧ ∀ x, φ x ∈ Set.Icc 0 1 := fun k j ↦
      exists_bounded_zero_one_of_closed hU.isClosed_compl
        ((hKL_c k j).1.mul (hKL_c k j).2).isClosed
        (Set.disjoint_compl_left_iff_subset.mpr (hKL_sub k j))
    choose φ hφ_zero hφ_one hφ_01 using h_bump
    let _ : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
    let φMax : Fin N → (G →ᵇ ℝ) := fun k ↦
      if hmk : 0 < m k then
        let _ : Nonempty (Fin (m k)) := ⟨⟨0, hmk⟩⟩
        (Finset.univ.sup' Finset.univ_nonempty (φ k)) ⊔ 0
      else 0
    let f : G →ᵇ ℝ := Finset.univ.sup' Finset.univ_nonempty φMax
    have hφMax_01 : ∀ (k : Fin N) (x : G), φMax k x ∈ Set.Icc 0 1 := fun k x ↦ by
      dsimp only [φMax]
      split_ifs with hmk
      · let _ : Nonempty (Fin (m k)) := ⟨⟨0, hmk⟩⟩
        rw [BoundedContinuousFunction.coe_sup, FunLike.coe_zero, Pi.sup_apply, Pi.zero_apply]
        refine ⟨le_sup_right, sup_le ?_ zero_le_one⟩
        rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
          (fun (ψ : G →ᵇ ℝ) ↦ ψ x) (fun _ _ ↦ rfl)]
        exact Finset.sup'_le _ _ fun j _ ↦ (hφ_01 k j x).2
      · simp
    have hφMax_zero : ∀ (k : Fin N) {x : G}, x ∈ Uᶜ → φMax k x = 0 := fun k {x} hx ↦ by
      dsimp only [φMax]
      split_ifs with hmk
      · let _ : Nonempty (Fin (m k)) := ⟨⟨0, hmk⟩⟩
        rw [BoundedContinuousFunction.coe_sup, FunLike.coe_zero, Pi.sup_apply, Pi.zero_apply,
          Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
            (fun (ψ : G →ᵇ ℝ) ↦ ψ x) (fun _ _ ↦ rfl)]
        have h0_mem : ((fun (ψ : G →ᵇ ℝ) ↦ ψ x) ∘ φ k) ⟨0, hmk⟩ = 0 := hφ_zero k ⟨0, hmk⟩ hx
        have h0 : Finset.univ.sup' Finset.univ_nonempty ((fun (ψ : G →ᵇ ℝ) ↦ ψ x) ∘ φ k) = 0 :=
          le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (hφ_zero k j hx).le)
            (le_trans h0_mem.ge
              (Finset.le_sup' ((fun (ψ : G →ᵇ ℝ) ↦ ψ x) ∘ φ k) (Finset.mem_univ ⟨0, hmk⟩)))
        rw [h0, sup_idem]
      · simp
    have hf_01 : ∀ x : G, f x ∈ Set.Icc 0 1 := fun x ↦ by
      change (Finset.univ.sup' Finset.univ_nonempty φMax) x ∈ _
      rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
        (fun (ψ : G →ᵇ ℝ) ↦ ψ x) (fun _ _ ↦ rfl)]
      refine ⟨?_, Finset.sup'_le _ _ fun k _ ↦ (hφMax_01 k x).2⟩
      obtain ⟨k, hk⟩ := Finset.univ_nonempty (α := Fin N)
      exact le_trans (hφMax_01 k x).1 (Finset.le_sup' (fun k ↦ φMax k x) hk)
    have hf_zero : EqOn f 0 Uᶜ := fun x hx ↦ by
      change (Finset.univ.sup' Finset.univ_nonempty φMax) x = 0
      rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
        (fun (ψ : G →ᵇ ℝ) ↦ ψ x) (fun _ _ ↦ rfl)]
      refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ (hφMax_zero k hx).le) ?_
      obtain ⟨k, hk⟩ := Finset.univ_nonempty (α := Fin N)
      exact le_trans (hφMax_zero k hx).ge (Finset.le_sup' (fun k ↦ φMax k x) hk)
    have hf_le_mul : ∫ z, f z ∂(μ * ν).toMeasure ≤ (μ * ν).toMeasure.real U := by
      rw [← integral_indicator_one hU.measurableSet]
      refine integral_mono
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (IntegrableOn.integrable_indicator (integrableOn_const (hs := measure_ne_top _ _))
          hU.measurableSet) fun x ↦ ?_
      by_cases hx : x ∈ U
      · simp [hx, (hf_01 x).2]
      · simp [hx, hf_zero hx]
    have hf_ge_φ : ∀ (k : Fin N) (j : Fin (m k)) (x : G), φ k j x ≤ f x := fun k j x ↦ by
      change φ k j x ≤ (Finset.univ.sup' Finset.univ_nonempty φMax) x
      rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
        (fun (ψ : G →ᵇ ℝ) ↦ ψ x) (fun _ _ ↦ rfl)]
      refine le_trans ?_ (Finset.le_sup' (fun k ↦ φMax k x) (Finset.mem_univ k))
      have hmk_pos : 0 < m k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      dsimp only [φMax]
      split_ifs
      let _ : Nonempty (Fin (m k)) := ⟨⟨0, hmk_pos⟩⟩
      rw [BoundedContinuousFunction.coe_sup, Pi.sup_apply,
        Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
          (fun (ψ : G →ᵇ ℝ) ↦ ψ x) (fun _ _ ↦ rfl)]
      exact le_trans
        (Finset.le_sup' ((fun (ψ : G →ᵇ ℝ) ↦ ψ x) ∘ φ k) (Finset.mem_univ j)) le_sup_left
    have h_riemann_V : ∀ y : G,
        μ.toMeasure.real (U * {y⁻¹}) ≤
          (∑ k : Fin N, (V k).indicator (fun _ ↦ (1 : ℝ) / N) y) + 1 / N := by
      intro y
      let S := Finset.univ.filter fun k : Fin N ↦ (k : ℝ) / N < μ.toMeasure.real (U * {y⁻¹})
      have hS_sum : ∑ k : Fin N, (V k).indicator (fun _ ↦ (1 : ℝ) / N) y =
          (S.card : ℝ) / N := by
        simp_rw [Set.indicator_apply, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun k : Fin N ↦ y ∈ V k) = S := by
          ext k; simp [S, V]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hS_sum]
      by_cases hfull : S.card = N
      · rw [hfull, div_self hN_real_pos.ne']
        have hle1 : μ.toMeasure.real (U * {y⁻¹}) ≤ 1 := measureReal_le_one
        linarith [show (0 : ℝ) ≤ 1 / N by positivity]
      · have hlt : S.card < N :=
          Nat.lt_of_le_of_ne ((Finset.card_le_univ S).trans_eq (Fintype.card_fin N)) hfull
        let k0 : Fin N := ⟨S.card, hlt⟩
        have hk0_not : k0 ∉ S := by
          intro hmem
          have hmem' := (Finset.mem_filter.mp hmem).2
          have hsub : (Finset.univ.filter fun a : Fin N ↦ a.val ≤ S.card) ⊆ S := by
            intro a ha
            rw [Finset.mem_filter] at ha ⊢
            refine ⟨Finset.mem_univ _, lt_of_le_of_lt ?_ hmem'⟩
            gcongr
            exact Nat.cast_le.mpr ha.2
          have hcard : S.card + 1 ≤ (Finset.univ.filter fun a : Fin N ↦ a.val ≤ S.card).card := by
            let fInj : Fin (S.card + 1) → Fin N := fun j ↦
              ⟨j.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hlt⟩
            have hle : (Finset.univ : Finset (Fin (S.card + 1))).card ≤
                (Finset.univ.filter fun a : Fin N ↦ a.val ≤ S.card).card :=
              Finset.card_le_card_of_injOn fInj
                (fun j _ ↦ Finset.mem_coe.mpr
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.isLt⟩))
                (fun _ _ _ _ h ↦ by simpa [fInj, Fin.ext_iff] using h)
            simpa using hle
          have := hcard.trans (Finset.card_le_card hsub)
          omega
        have h_le : μ.toMeasure.real (U * {y⁻¹}) ≤ (S.card : ℝ) / N := by
          by_contra hgt
          push Not at hgt
          exact hk0_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        linarith [show (0 : ℝ) ≤ 1 / N by positivity]
    have h_riemann_C : ∀ y : G,
        (∑ k : Fin N, (C k).indicator (fun _ ↦ (1 : ℝ) / N) y) ≤
          (∫ x, f (x * y) ∂μ.toMeasure) + 1 / N := by
      intro y
      by_cases h_any : ∃ k : Fin N, y ∈ C k
      · have hne : (Finset.univ.filter fun k : Fin N ↦ y ∈ C k).Nonempty := by
          obtain ⟨k, hk⟩ := h_any
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
        let k_max := (Finset.univ.filter fun k : Fin N ↦ y ∈ C k).max' hne
        have hk_C : y ∈ C k_max := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
        have h_sum_le :
            ∑ k : Fin N, (C k).indicator (fun _ ↦ (1 : ℝ) / N) y ≤
              (k_max : ℝ) / N + 1 / N := by
          simp_rw [Set.indicator_apply, ← Finset.sum_filter]
          have hsub : (Finset.univ.filter fun k : Fin N ↦ y ∈ C k) ⊆
              Finset.univ.filter fun k : Fin N ↦ k ≤ k_max :=
            fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' _ k hk⟩
          have hcard : (Finset.univ.filter fun k : Fin N ↦ k ≤ k_max).card ≤ k_max.val + 1 := by
            calc (Finset.univ.filter fun k : Fin N ↦ k ≤ k_max).card
                ≤ (Finset.range (k_max.val + 1)).card := by
                  refine Finset.card_le_card_of_injOn
                    (fun a : Fin N ↦ (a.val : ℕ))
                    (fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
                      (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)))
                    (fun a _ b _ hab ↦ Fin.ext hab)
              _ = k_max.val + 1 := Finset.card_range _
          calc ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ y ∈ C k, (1 : ℝ) / N
              ≤ ∑ _k ∈ Finset.univ.filter fun k : Fin N ↦ k ≤ k_max, (1 : ℝ) / N :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ ≤ ((k_max.val + 1 : ℕ) : ℝ) / N := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
                exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
            _ = (k_max : ℝ) / N + 1 / N := by push_cast; ring
        obtain ⟨j, hjL⟩ := Set.mem_iUnion.mp (hC_cov k_max hk_C)
        have hKj_c : IsCompact (K k_max j) := (hKL_c k_max j).1
        have hKj_meas : (k_max : ℝ) / N < μ.toMeasure.real (K k_max j) := hK_meas k_max j
        have h_int_ge : μ.toMeasure.real (K k_max j) ≤ ∫ x, f (x * y) ∂μ.toMeasure := by
          rw [← integral_indicator_one hKj_c.measurableSet]
          refine integral_mono
            ((continuousOn_const.integrableOn_compact hKj_c).integrable_indicator
              hKj_c.measurableSet)
            ((f.continuous.comp
              (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun x ↦ ?_
          by_cases hxK : x ∈ K k_max j
          · have h1 : φ k_max j (x * y) = 1 := hφ_one k_max j (Set.mul_mem_mul hxK hjL)
            simpa [hxK, h1] using hf_ge_φ k_max j (x * y)
          · simp [hxK, (hf_01 (x * y)).1]
        linarith
      · have h0 : ∑ k : Fin N, (C k).indicator (fun _ ↦ (1 : ℝ) / N) y = 0 :=
          Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun h ↦ h_any ⟨k, h⟩) _
        have hnn : 0 ≤ ∫ x, f (x * y) ∂μ.toMeasure := integral_nonneg fun x ↦ (hf_01 (x * y)).1
        linarith [show (0 : ℝ) ≤ 1 / N by positivity]
    have hg_real_int : Integrable (fun y : G ↦ μ.toMeasure.real (U * {y⁻¹})) ν.toMeasure :=
      ⟨(hg_meas.ennreal_toReal).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (Eventually.of_forall fun y ↦ by
          change ‖μ.toMeasure.real (U * {y⁻¹})‖ ≤ 1
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)⟩
    have h_sum_ind_int : ∀ (S : Fin N → Set G), (∀ k, MeasurableSet (S k)) →
        ∀ t : Finset (Fin N),
          Integrable (fun y : G ↦ ∑ k ∈ t, (S k).indicator (fun _ ↦ (1 : ℝ) / N) y)
            ν.toMeasure ∧
          ∫ y, (∑ k ∈ t, (S k).indicator (fun _ ↦ (1 : ℝ) / N) y) ∂ν.toMeasure =
            ∑ k ∈ t, (1 / N : ℝ) * ν.toMeasure.real (S k) := by
      intro S hS t
      induction t using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
          have ha_int : Integrable ((S a).indicator (fun _ ↦ (1 : ℝ) / N)) ν.toMeasure :=
            IntegrableOn.integrable_indicator (integrableOn_const (hs := measure_ne_top _ _))
              (hS a)
          have hadd_eq :
              (fun y : G ↦ ∑ k ∈ insert a t, (S k).indicator (fun _ ↦ (1 : ℝ) / N) y) =
                fun y : G ↦ (S a).indicator (fun _ ↦ (1 : ℝ) / N) y +
                  ∑ k ∈ t, (S k).indicator (fun _ ↦ (1 : ℝ) / N) y := by
            ext y; exact Finset.sum_insert ha
          rw [hadd_eq]
          refine ⟨ha_int.add ih.1, ?_⟩
          rw [integral_add ha_int ih.1, ih.2, integral_indicator_const _ (hS a), smul_eq_mul,
            mul_comm, Finset.sum_insert ha]
    have hV_sum := h_sum_ind_int V (fun k ↦ (hV_open k).measurableSet) Finset.univ
    have hC_sum := h_sum_ind_int C (fun k ↦ (hC_compact k).isClosed.measurableSet) Finset.univ
    have h_lhs :
        ∫ y, μ.toMeasure.real (U * {y⁻¹}) ∂ν.toMeasure ≤
          (∑ k : Fin N, (1 / N : ℝ) * ν.toMeasure.real (V k)) + 1 / N := by
      have hadd : ∫ y, (∑ k : Fin N, (V k).indicator (fun _ ↦ (1 : ℝ) / N) y) + (1 / N : ℝ)
          ∂ν.toMeasure = (∑ k : Fin N, (1 / N : ℝ) * ν.toMeasure.real (V k)) + 1 / N := by
        rw [integral_add hV_sum.1 (integrable_const _), hV_sum.2, integral_const, smul_eq_mul,
          measureReal_univ, one_mul]
      exact (integral_mono hg_real_int (hV_sum.1.add (integrable_const _)) h_riemann_V).trans_eq
        hadd
    have h_mid :
        (∑ k : Fin N, (1 / N : ℝ) * ν.toMeasure.real (V k)) ≤
          (∑ k : Fin N, (1 / N : ℝ) * ν.toMeasure.real (C k)) + δ := by
      calc ∑ k : Fin N, (1 / N : ℝ) * ν.toMeasure.real (V k)
          ≤ ∑ k : Fin N, (1 / N : ℝ) * (ν.toMeasure.real (C k) + δ) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hC_meas k) (by positivity)
        _ = (∑ k : Fin N, (1 / N : ℝ) * ν.toMeasure.real (C k)) + δ := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            have : (N : ℝ) * ((1 / N : ℝ) * δ) = δ := by field_simp [hN_real_pos.ne']
            linarith
    have h_rhs :
        (∑ k : Fin N, (1 / N : ℝ) * ν.toMeasure.real (C k)) ≤
          ∫ z, f z ∂(μ * ν).toMeasure + 1 / N := by
      rw [← hC_sum.2, show ∫ z, f z ∂(μ * ν).toMeasure =
          ∫ z, f.toContinuousMap z ∂(μ * ν).toMeasure from rfl,
        integral_mul_swap μ ν f.toContinuousMap]
      have h_sec_int : Integrable (fun y : G ↦ ∫ x, f (x * y) ∂μ.toMeasure) ν.toMeasure :=
        (convSectionLeft μ f.toContinuousMap).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hadd : ∫ y, (∫ x, f (x * y) ∂μ.toMeasure) + (1 / N : ℝ) ∂ν.toMeasure =
          (∫ y, ∫ x, f.toContinuousMap (x * y) ∂μ.toMeasure ∂ν.toMeasure) + 1 / N := by
        rw [integral_add h_sec_int (integrable_const _), integral_const, smul_eq_mul,
          measureReal_univ, one_mul]
        rfl
      exact (integral_mono hC_sum.1 (h_sec_int.add (integrable_const _)) h_riemann_C).trans_eq
        hadd
    have hδ_eq : δ = ε / 2 := rfl
    have h2N : (1 : ℝ) / N + 1 / N = 2 / N := by ring
    linarith
  have h_real_final : ∫ y, μ.toMeasure.real (U * {y⁻¹}) ∂ν.toMeasure ≤
      (μ * ν).toMeasure.real U :=
    le_of_forall_pos_le_add h_real_le
  have h_lint_eq : ∫⁻ y, μ.toMeasure (U * {y⁻¹}) ∂ν.toMeasure =
      ENNReal.ofReal (∫ y, μ.toMeasure.real (U * {y⁻¹}) ∂ν.toMeasure) := by
    have hg_int : Integrable (fun y : G ↦ μ.toMeasure.real (U * {y⁻¹})) ν.toMeasure :=
      ⟨(hg_meas.ennreal_toReal).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (Eventually.of_forall fun y ↦ by
          change ‖μ.toMeasure.real (U * {y⁻¹})‖ ≤ 1
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)⟩
    rw [ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
    exact lintegral_congr fun y ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (hg_lt_top y)]
  rw [h_lint_eq, ← ENNReal.ofReal_toReal (measure_ne_top (μ * ν).toMeasure U), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal h_real_final

private lemma mul_apply_isOpen (μ ν : RegularProbabilityMeasure G) {U : Set G} (hU : IsOpen U) :
    (μ * ν).toMeasure U = ∫⁻ y, μ.toMeasure (U * {y⁻¹}) ∂ν.toMeasure :=
  le_antisymm (mul_apply_isOpen_le μ ν hU) (le_mul_apply_isOpen_real μ ν hU)

private lemma mul_apply_aux (μ ν : RegularProbabilityMeasure G) {B : Set G}
    (hB : MeasurableSet B) :
    AEMeasurable (fun y : G ↦ μ.toMeasure (B * {y⁻¹})) ν.toMeasure ∧
      (μ * ν).toMeasure B = ∫⁻ y, μ.toMeasure (B * {y⁻¹}) ∂ν.toMeasure := by
  let ε : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε0 : ∀ n : ℕ, ε n ≠ 0 := fun n ↦ ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  choose K₀ hK₀B hK₀c hK₀_lt using fun n : ℕ ↦
    hB.exists_isCompact_lt_add (measure_ne_top (μ * ν).toMeasure B) (hε0 n)
  choose U₀ hBU₀ hU₀o _ hU₀_lt using fun n : ℕ ↦
    hB.exists_isOpen_sdiff_lt (measure_ne_top (μ * ν).toMeasure B) (hε0 n)
  let K : ℕ → Set G := fun n ↦ ⋃ i ∈ Finset.range (n + 1), K₀ i
  let U : ℕ → Set G := fun n ↦ ⋂ i ∈ Finset.range (n + 1), U₀ i
  have hKc : ∀ n, IsCompact (K n) := fun n ↦
    (Finset.finite_toSet _).isCompact_biUnion fun i _ ↦ hK₀c i
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ isOpen_biInter_finset fun i _ ↦ hU₀o i
  have hKB : ∀ n, K n ⊆ B := fun n ↦ Set.iUnion₂_subset fun i _ ↦ hK₀B i
  have hBU : ∀ n, B ⊆ U n := fun n ↦ Set.subset_iInter₂ fun i _ ↦ hBU₀ i
  have hK_mono : Monotone K := fun m n hmn ↦
    Set.biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hK_closed_meas : ∀ n y, μ.toMeasure (K n * {y⁻¹}) =
      1 - μ.toMeasure ((K n)ᶜ * {y⁻¹}) := fun n y ↦ by
    have hdisj : Disjoint (K n * {y⁻¹}) ((K n)ᶜ * {y⁻¹}) := by
      rw [Set.disjoint_left]
      rintro x ⟨a, ha, y₁, hy1, rfl⟩ ⟨b, hb, y₂, hy2, hxy⟩
      rw [Set.mem_singleton_iff] at hy1 hy2
      subst hy1 hy2
      have hab : a = b := by
        dsimp only at hxy
        calc a = a * y⁻¹ * y := by group
          _ = b * y⁻¹ * y := by rw [hxy]
          _ = b := by group
      exact hb (hab ▸ ha)
    have huniv : K n * {y⁻¹} ∪ (K n)ᶜ * {y⁻¹} = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_mul, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      by_cases hxy : x * y ∈ K n
      · exact Or.inl ⟨x * y, hxy, y⁻¹, rfl, by group⟩
      · exact Or.inr ⟨x * y, hxy, y⁻¹, rfl, by group⟩
    have hm2 : MeasurableSet ((K n)ᶜ * {y⁻¹}) := by
      have : (K n)ᶜ * {y⁻¹} = (fun x ↦ x * y) ⁻¹' (K n)ᶜ := by ext x; simp
      rw [this]
      exact ((hKc n).isClosed.isOpen_compl.preimage
        (continuous_id.mul continuous_const)).measurableSet
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
      (by rw [← measure_union hdisj hm2, huniv, μ.measure_univ])
  have hf_meas : ∀ n, Measurable (fun y : G ↦ μ.toMeasure (K n * {y⁻¹})) := fun n ↦ by
    simp_rw [hK_closed_meas n]
    exact measurable_const.sub
      (lowerSemicontinuous_measure_mul_inv μ (hKc n).isClosed.isOpen_compl).measurable
  have hK_mul_eq : ∀ n, (μ * ν).toMeasure (K n) =
      ∫⁻ y, μ.toMeasure (K n * {y⁻¹}) ∂ν.toMeasure := fun n ↦ by
    have hcompl := mul_apply_isOpen μ ν (hKc n).isClosed.isOpen_compl
    have hsum1 : (μ * ν).toMeasure (K n) + (μ * ν).toMeasure (K n)ᶜ = 1 := by
      rw [measure_add_measure_compl (hKc n).isClosed.measurableSet, measure_univ]
    have h_rhs : ∫⁻ y, μ.toMeasure ((K n)ᶜ * {y⁻¹}) ∂ν.toMeasure +
        ∫⁻ y, μ.toMeasure (K n * {y⁻¹}) ∂ν.toMeasure = 1 := by
      rw [← lintegral_add_left (lowerSemicontinuous_measure_mul_inv μ
        (hKc n).isClosed.isOpen_compl).measurable]
      have h1 : ∀ y, μ.toMeasure ((K n)ᶜ * {y⁻¹}) + μ.toMeasure (K n * {y⁻¹}) = 1 := fun y ↦ by
        rw [hK_closed_meas n y, add_tsub_cancel_of_le prob_le_one]
      simp_rw [h1, lintegral_const, ν.measure_univ, mul_one]
    have h1' := ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hsum1
    have h2' : ∫⁻ y, μ.toMeasure (K n * {y⁻¹}) ∂ν.toMeasure =
        1 - ∫⁻ y, μ.toMeasure ((K n)ᶜ * {y⁻¹}) ∂ν.toMeasure :=
      ENNReal.eq_sub_of_add_eq
        (ne_of_lt (calc ∫⁻ y, μ.toMeasure ((K n)ᶜ * {y⁻¹}) ∂ν.toMeasure
            ≤ ∫⁻ _ : G, 1 ∂ν.toMeasure := lintegral_mono fun _ ↦ prob_le_one
          _ = 1 := by simp
          _ < ⊤ := ENNReal.one_lt_top))
        (by rw [add_comm]; exact h_rhs)
    rw [h1', h2', hcompl]
  let fInf : G → ℝ≥0∞ := fun y ↦ ⨆ n : ℕ, μ.toMeasure (K n * {y⁻¹})
  let gInf : G → ℝ≥0∞ := fun y ↦ ⨅ n : ℕ, μ.toMeasure (U n * {y⁻¹})
  have hfInf_meas : Measurable fInf := Measurable.iSup hf_meas
  have hgInf_meas : Measurable gInf :=
    Measurable.iInf fun n ↦ (lowerSemicontinuous_measure_mul_inv μ (hUo n)).measurable
  have hf_le_B : ∀ y, fInf y ≤ μ.toMeasure (B * {y⁻¹}) := fun y ↦
    iSup_le fun n ↦ measure_mono (Set.mul_subset_mul_right (hKB n))
  have hB_le_g : ∀ y, μ.toMeasure (B * {y⁻¹}) ≤ gInf y := fun y ↦
    le_iInf fun n ↦ measure_mono (Set.mul_subset_mul_right (hBU n))
  have hf_mono : Monotone fun (n : ℕ) (y : G) ↦ μ.toMeasure (K n * {y⁻¹}) :=
    fun _ _ hmn _ ↦ measure_mono (Set.mul_subset_mul_right (hK_mono hmn))
  have h_lint_fInf : ∫⁻ y, fInf y ∂ν.toMeasure = ⨆ n : ℕ, (μ * ν).toMeasure (K n) := by
    rw [lintegral_iSup hf_meas hf_mono]
    exact iSup_congr fun n ↦ (hK_mul_eq n).symm
  have h_K_sup : ⨆ n : ℕ, (μ * ν).toMeasure (K n) = (μ * ν).toMeasure B := by
    refine le_antisymm (iSup_le fun n ↦ measure_mono (hKB n)) ?_
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hδ)
    have hε_le : ε n ≤ δ := (ENNReal.ofReal_le_ofReal hn.le).trans_eq (by simp)
    have hKn : (μ * ν).toMeasure B ≤ (μ * ν).toMeasure (K n) + ε n :=
      (hK₀_lt n).le.trans (add_le_add_left (measure_mono
        (Set.subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self n)))) _)
    exact hKn.trans (add_le_add (le_iSup (fun m ↦ (μ * ν).toMeasure (K m)) n) hε_le)
  have h_lint_gInf_le : ∫⁻ y, gInf y ∂ν.toMeasure ≤ (μ * ν).toMeasure B := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hδ)
    have hε_le : ε n ≤ δ := (ENNReal.ofReal_le_ofReal hn.le).trans_eq (by simp)
    have hUn : (μ * ν).toMeasure (U n) ≤ (μ * ν).toMeasure B + ε n := by
      have hU0_le : (μ * ν).toMeasure (U₀ n) ≤ (μ * ν).toMeasure B + ε n := by
        have hdiff := measure_sdiff_add_inter (U₀ n) hB (μ := (μ * ν).toMeasure)
        rw [Set.inter_eq_right.mpr (hBU₀ n), add_comm] at hdiff
        rw [← hdiff]
        exact add_le_add le_rfl (hU₀_lt n).le
      exact (measure_mono
        (Set.biInter_subset_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self n)))).trans hU0_le
    have h_g_le : ∫⁻ y, gInf y ∂ν.toMeasure ≤ (μ * ν).toMeasure (U n) := by
      rw [mul_apply_isOpen μ ν (hUo n)]
      exact lintegral_mono fun y ↦ iInf_le _ n
    exact h_g_le.trans (hUn.trans (add_le_add le_rfl hε_le))
  have h_lint_eq : ∫⁻ y, fInf y ∂ν.toMeasure = ∫⁻ y, gInf y ∂ν.toMeasure :=
    le_antisymm (lintegral_mono fun y ↦ (hf_le_B y).trans (hB_le_g y))
      (by rw [h_lint_fInf, h_K_sup]; exact h_lint_gInf_le)
  have h_ae_fg : fInf =ᵐ[ν.toMeasure] gInf :=
    ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall fun y ↦ (hf_le_B y).trans (hB_le_g y))
      (by rw [h_lint_fInf, h_K_sup]; exact measure_ne_top _ _) hgInf_meas.aemeasurable h_lint_eq.ge
  have h_ae_eq : (fun y ↦ μ.toMeasure (B * {y⁻¹})) =ᵐ[ν.toMeasure] fInf :=
    h_ae_fg.mono fun y hy ↦ le_antisymm ((hB_le_g y).trans_eq hy.symm) (hf_le_B y)
  refine ⟨hfInf_meas.aemeasurable.congr h_ae_eq.symm, ?_⟩
  rw [lintegral_congr_ae h_ae_eq, h_lint_fInf, h_K_sup]

/-- Almost-everywhere measurability of `y ↦ μ (B * {y⁻¹})` with respect to `ν`. -/
theorem aemeasurable_measure_mul_inv (μ ν : RegularProbabilityMeasure G) {B : Set G}
    (hB : MeasurableSet B) :
    AEMeasurable (fun y : G ↦ μ.toMeasure (B * {y⁻¹})) ν.toMeasure :=
  (mul_apply_aux μ ν hB).1

/-- Exact Borel convolution formula on compact Hausdorff groups (without second-countability):
for every Borel set `B`, `(μ * ν) B = ∫⁻ y, μ (B * {y⁻¹}) ∂ν`. -/
theorem mul_apply (μ ν : RegularProbabilityMeasure G) {B : Set G} (hB : MeasurableSet B) :
    (μ * ν).toMeasure B = ∫⁻ y, μ.toMeasure (B * {y⁻¹}) ∂ν.toMeasure :=
  (mul_apply_aux μ ν hB).2

/-- Swapped exact Borel convolution formula on compact Hausdorff groups:
for every Borel set `B`, `(μ * ν) B = ∫⁻ x, ν ({x⁻¹} * B) ∂μ`. -/
theorem mul_apply_swap (μ ν : RegularProbabilityMeasure G) {B : Set G} (hB : MeasurableSet B) :
    (μ * ν).toMeasure B = ∫⁻ x, ν.toMeasure ({x⁻¹} * B) ∂μ.toMeasure := by
  let invReg : RegularProbabilityMeasure G → RegularProbabilityMeasure G := fun ρ ↦
    { toMeasure := ρ.toMeasure.map (·⁻¹)
      isProbabilityMeasure := ⟨by
        rw [Measure.map_apply continuous_inv.measurable .univ, Set.preimage_univ, ρ.measure_univ]⟩
      regular := Measure.Regular.map (Homeomorph.inv G) }
  let μ_inv := invReg μ
  let ν_inv := invReg ν
  have h_inv_conv : ∀ f : C(G, ℝ),
      ∫ z, f z⁻¹ ∂(μ * ν).toMeasure = ∫ z, f z ∂(ν_inv * μ_inv).toMeasure := by
    intro f
    let f_inv : C(G, ℝ) := ⟨fun z ↦ f z⁻¹, f.continuous.comp continuous_inv⟩
    change ∫ z, f_inv z ∂(μ * ν).toMeasure = _
    rw [integral_mul_swap, integral_mul]
    have hcont : Continuous fun y : G ↦ ∫ x, f (y * x) ∂μ_inv.toMeasure :=
      (convSectionRight μ_inv f).continuous
    rw [show ν_inv.toMeasure = ν.toMeasure.map (·⁻¹) from rfl,
      integral_map continuous_inv.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    let fy : C(G, ℝ) := ⟨fun x ↦ f (y⁻¹ * x), by fun_prop⟩
    change _ = ∫ x, fy x ∂μ_inv.toMeasure
    rw [show μ_inv.toMeasure = μ.toMeasure.map (·⁻¹) from rfl,
      integral_map continuous_inv.aemeasurable fy.continuous.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [fy, f_inv, mul_inv_rev]
  have hBinv : MeasurableSet B⁻¹ := hB.preimage continuous_inv.measurable
  have h_meas_eq : (μ * ν).toMeasure B = (ν_inv * μ_inv).toMeasure B⁻¹ := by
    have h_reg_eq : invReg (μ * ν) = ν_inv * μ_inv := by
      refine ext_of_integral_eq fun f ↦ ?_
      change ∫ z, f z ∂((μ * ν).toMeasure.map (·⁻¹)) = _
      rw [integral_map continuous_inv.aemeasurable f.continuous.aestronglyMeasurable]
      exact h_inv_conv f
    have h_map : (μ * ν).toMeasure.map (·⁻¹) = (ν_inv * μ_inv).toMeasure :=
      congrArg toMeasure h_reg_eq
    rw [← h_map, Measure.map_apply continuous_inv.measurable hBinv]
    congr 1; ext x; simp
  rw [h_meas_eq, mul_apply ν_inv μ_inv hBinv]
  have h_int_eq : ∀ x : G, ν_inv.toMeasure (B⁻¹ * {x}) = ν.toMeasure ({x⁻¹} * B) := fun x ↦ by
    have hm : MeasurableSet (B⁻¹ * {x}) := by
      have : B⁻¹ * {x} = (fun z ↦ z * x⁻¹) ⁻¹' B⁻¹ := by ext z; simp
      rw [this]
      exact hBinv.preimage (continuous_id.mul continuous_const).measurable
    rw [show ν_inv.toMeasure = ν.toMeasure.map (·⁻¹) from rfl,
      Measure.map_apply continuous_inv.measurable hm]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_mul, Set.mem_inv, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, y, hy, hay⟩
      rw [hy] at hay
      refine ⟨x⁻¹, rfl, a⁻¹, ha, ?_⟩
      calc x⁻¹ * a⁻¹ = (a * x)⁻¹ := (mul_inv_rev a x).symm
        _ = (z⁻¹)⁻¹ := congrArg (·⁻¹) hay
        _ = z := inv_inv z
    · rintro ⟨y, hy, b, hb, hub⟩
      rw [hy] at hub
      refine ⟨b⁻¹, by simpa using hb, x, rfl, ?_⟩
      calc b⁻¹ * x = (x⁻¹ * b)⁻¹ := by rw [mul_inv_rev, inv_inv]
        _ = z⁻¹ := congrArg (·⁻¹) hub
  have h_ae_meas : AEMeasurable (fun y : G ↦ ν_inv.toMeasure (B⁻¹ * {y⁻¹})) μ_inv.toMeasure :=
    aemeasurable_measure_mul_inv ν_inv μ_inv hBinv
  rw [show μ_inv.toMeasure = μ.toMeasure.map (·⁻¹) from rfl,
    lintegral_map' h_ae_meas continuous_inv.aemeasurable]
  exact lintegral_congr fun x ↦ by rw [inv_inv, h_int_eq x]

/-- When `G` is second-countable, the RMK convolution `μ * ν` agrees with Mathlib's product
measure convolution `Measure.mconv μ.toMeasure ν.toMeasure`. -/
theorem toMeasure_mul_eq_mconv [SecondCountableTopology G]
    (μ ν : RegularProbabilityMeasure G) :
    (μ * ν).toMeasure = μ.toMeasure ∗ₘ ν.toMeasure := by
  ext B hB
  have hmul_meas : Measurable fun p : G × G ↦ p.1 * p.2 :=
    (continuous_fst.mul continuous_snd).measurable
  rw [mul_apply μ ν hB, Measure.mconv, Measure.map_apply hmul_meas hB,
    Measure.prod_apply_symm (hB.preimage hmul_meas)]
  refine lintegral_congr fun y ↦ ?_
  congr 1; ext x; simp

end Convolution

end RegularProbabilityMeasure

end MeasureTheory
