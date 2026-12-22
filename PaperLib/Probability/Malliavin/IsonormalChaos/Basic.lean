module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Mehler
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.RingTheory.Polynomial.Hermite.Real

/-!
# Isonormal Gaussian Processes, Wick Exponentials, and Correlated Hermite Pairing

This module develops coordinate-free isonormal Gaussian processes over real inner product spaces,
canonical Euclidean and product-Gaussian realizations, Wick exponentials, and Mehler's correlated
Hermite covariance identity:

1. **Isonormal Gaussian processes**: `ProbabilityTheory.IsIsonormalProcess`, finite `Lᵖ` moments,
   zero mean, covariance identities, `IsIsonormalProcess.toL2Isometry`, canonical realizations on
   `(E, stdGaussian E)` and `(ι → ℝ, γ^ι)` (`γ = gaussianReal 0 1`), and `[Nontrivial]` separation.
2. **Wick exponentials and correlated Hermite pairing**: `ProbabilityTheory.wickExp`, `L²(P)`
   membership, unit mean, exponential covariance `exp (inner ℝ h₁ h₂)`, correlated planar Gaussian
   Hermite pairing across `ρ ∈ Set.Icc (-1) 1`, and `HasLaw` corollaries for unit observables.

## Main declarations

* `ProbabilityTheory.IsIsonormalProcess`, `ProbabilityTheory.IsIsonormalProcess.memLp`,
  `ProbabilityTheory.IsIsonormalProcess.integral_eq_zero`,
  `ProbabilityTheory.IsIsonormalProcess.integral_sq`,
  `ProbabilityTheory.IsIsonormalProcess.integrable_mul`,
  `ProbabilityTheory.IsIsonormalProcess.integral_mul`,
  `ProbabilityTheory.IsIsonormalProcess.toL2Isometry`,
  `ProbabilityTheory.isIsonormalProcess_stdGaussian`,
  `ProbabilityTheory.isIsonormalProcess_pi_gaussianReal`,
  `ProbabilityTheory.not_isIsonormalProcess_scaledId_gaussianReal`,
  `ProbabilityTheory.exists_isIsonormalProcess_and_not_isIsonormalProcess`.
* `ProbabilityTheory.wickExp`, `ProbabilityTheory.IsIsonormalProcess.memLp_two_wickExp`,
  `ProbabilityTheory.IsIsonormalProcess.integrable_wickExp`,
  `ProbabilityTheory.IsIsonormalProcess.integral_wickExp`,
  `ProbabilityTheory.IsIsonormalProcess.integrable_wickExp_mul`,
  `ProbabilityTheory.IsIsonormalProcess.integral_wickExp_mul`,
  `ProbabilityTheory.integral_hermite_mul_correlated_gaussianReal`,
  `ProbabilityTheory.HasLaw.integral_hermite_mul_hermite_of_correlated`,
  `ProbabilityTheory.IsIsonormalProcess.integral_hermite_mul_hermite_of_hasLaw`,
  `ProbabilityTheory.integral_hermite_mul_hermite_inner_stdGaussian`,
  `ProbabilityTheory.integral_hermite_mul_hermite_piGaussianLinearObservable`.

## References

* R. Vilela Mendes, *The fractional volatility model and rough volatility*, arXiv:2206.02205
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Isonormal Gaussian Processes and Covariance Isometry -/

section IsonormalProcess

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]

/-- A linear map `W : H →ₗ[ℝ] (Ω → ℝ)` is an **isonormal Gaussian process** over `H` on `(Ω, P)` if
`P` is a probability measure and each `W h` is measurable with law `gaussianReal 0 (‖h‖₊ ^ 2)`. -/
def IsIsonormalProcess (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ ∀ h : H, Measurable (W h) ∧ HasLaw (W h) (gaussianReal 0 (‖h‖₊ ^ 2)) P

/-- Definitional characterization of `IsIsonormalProcess`. -/
@[simp, grind =]
lemma isIsonormalProcess_iff {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} :
    IsIsonormalProcess W P ↔ IsProbabilityMeasure P ∧
      ∀ h : H, Measurable (W h) ∧ HasLaw (W h) (gaussianReal 0 (‖h‖₊ ^ 2)) P := Iff.rfl

namespace IsIsonormalProcess

variable {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

/-- The underlying measure of an isonormal Gaussian process is a probability measure. -/
theorem isProbabilityMeasure (hW : IsIsonormalProcess W P) : IsProbabilityMeasure P := hW.1

/-- Every observable `W h` of an isonormal Gaussian process is measurable. -/
theorem measurable (hW : IsIsonormalProcess W P) (h : H) : Measurable (W h) := (hW.2 h).1

/-- Every observable `W h` of an isonormal Gaussian process has law `gaussianReal 0 (‖h‖₊ ^ 2)`. -/
theorem hasLaw (hW : IsIsonormalProcess W P) (h : H) :
    HasLaw (W h) (gaussianReal 0 (‖h‖₊ ^ 2)) P := (hW.2 h).2

/-- Every observable `W h` of an isonormal Gaussian process belongs to `Lᵖ(P)` for `p ≠ ∞`. -/
theorem memLp (hW : IsIsonormalProcess W P) (h : H) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (W h) p P := (hW.hasLaw h).memLp (memLp_id_gaussianReal' p hp)

/-- Every observable `W h` of an isonormal Gaussian process is `P`-integrable. -/
theorem integrable (hW : IsIsonormalProcess W P) (h : H) : Integrable (W h) P :=
  memLp_one_iff_integrable.mp (hW.memLp h ENNReal.one_ne_top)

/-- Every observable `W h` of an isonormal Gaussian process is centered: `∫ ω, W h ω ∂P = 0`. -/
theorem integral_eq_zero (hW : IsIsonormalProcess W P) (h : H) : ∫ ω, W h ω ∂P = 0 := by
  have hcomp := (hW.hasLaw h).integral_comp (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  rw [Function.comp_def] at hcomp; rw [hcomp]; exact integral_id_gaussianReal

/-- The second moment of `W h` under `P` equals `‖h‖ ^ 2`. -/
theorem integral_sq (hW : IsIsonormalProcess W P) (h : H) : ∫ ω, W h ω ^ 2 ∂P = ‖h‖ ^ 2 := by
  have hcomp := (hW.hasLaw h).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  simpa only [Function.comp_def, TauCeti.Probability.integral_sq_gaussianReal,
    zero_pow two_ne_zero, add_zero, NNReal.coe_pow, coe_nnNorm] using hcomp

/-- The variance of `W h` under `P` equals `‖h‖ ^ 2`. -/
theorem variance_eq_norm_sq (hW : IsIsonormalProcess W P) (h : H) : Var[W h; P] = ‖h‖ ^ 2 := by
  rw [variance_of_integral_eq_zero (hW.measurable h).aemeasurable (hW.integral_eq_zero h),
    hW.integral_sq h]

/-- For any `h₁, h₂ : H`, the pointwise product `ω ↦ W h₁ ω * W h₂ ω` is `P`-integrable. -/
theorem integrable_mul (hW : IsIsonormalProcess W P) (h₁ h₂ : H) :
    Integrable (fun ω ↦ W h₁ ω * W h₂ ω) P :=
  MemLp.integrable_mul (p := 2) (q := 2) (hW.memLp h₁ ENNReal.ofNat_ne_top)
    (hW.memLp h₂ ENNReal.ofNat_ne_top)

/-- **Isonormal covariance identity**: `∫ ω, W h₁ ω * W h₂ ω ∂P = inner ℝ h₁ h₂`. -/
theorem integral_mul (hW : IsIsonormalProcess W P) (h₁ h₂ : H) :
    ∫ ω, W h₁ ω * W h₂ ω ∂P = inner ℝ h₁ h₂ := by
  have hsq₁ : Integrable (fun ω ↦ W h₁ ω ^ 2) P := (hW.memLp h₁ ENNReal.ofNat_ne_top).integrable_sq
  have hsq₂ : Integrable (fun ω ↦ W h₂ ω ^ 2) P := (hW.memLp h₂ ENNReal.ofNat_ne_top).integrable_sq
  have hmul : Integrable (fun ω ↦ 2 * (W h₁ ω * W h₂ ω)) P := (hW.integrable_mul h₁ h₂).const_mul 2
  have hsum : ∫ ω, W (h₁ + h₂) ω ^ 2 ∂P =
      (∫ ω, W h₁ ω ^ 2 ∂P) + 2 * (∫ ω, W h₁ ω * W h₂ ω ∂P) + ∫ ω, W h₂ ω ^ 2 ∂P := by
    have hpt : (fun ω ↦ W (h₁ + h₂) ω ^ 2) =
        fun ω ↦ (W h₁ ω ^ 2 + 2 * (W h₁ ω * W h₂ ω)) + W h₂ ω ^ 2 := by
      ext ω; rw [map_add, Pi.add_apply]; ring
    rw [hpt, integral_add (f := fun ω ↦ W h₁ ω ^ 2 + 2 * (W h₁ ω * W h₂ ω))
      (g := fun ω ↦ W h₂ ω ^ 2) (hsq₁.add hmul) hsq₂,
      integral_add (f := fun ω ↦ W h₁ ω ^ 2) (g := fun ω ↦ 2 * (W h₁ ω * W h₂ ω)) hsq₁ hmul,
      integral_const_mul]
  rw [hW.integral_sq (h₁ + h₂), hW.integral_sq h₁, hW.integral_sq h₂, norm_add_sq_real] at hsum
  linarith

/-- Bundled linear isometry `H →ₗᵢ[ℝ] Lp ℝ 2 P` sending `h : H` to `[W h]_{L²(P)}`. -/
def toL2Isometry (hW : IsIsonormalProcess W P) : H →ₗᵢ[ℝ] Lp ℝ 2 P := by
  let g : H → Lp ℝ 2 P := fun h ↦ (hW.memLp (p := 2) h (by simp)).toLp (W h)
  have hg : ∀ h : H, ⇑(g h) =ᵐ[P] W h := fun h ↦ (hW.memLp (p := 2) h (by simp)).coeFn_toLp
  refine
    { toFun := g
      map_add' := fun h₁ h₂ ↦ by
        apply Lp.ext
        filter_upwards [hg (h₁ + h₂), Lp.coeFn_add (g h₁) (g h₂), hg h₁, hg h₂]
          with ω h₁₂ hadd ha₁ ha₂
        rw [h₁₂, hadd, Pi.add_apply, ha₁, ha₂, map_add, Pi.add_apply]
      map_smul' := fun c h ↦ by
        apply Lp.ext
        filter_upwards [hg (c • h), Lp.coeFn_smul c (g h), hg h] with ω hch hsmul ha
        change _ = ⇑(c • g h) ω
        rw [hch, hsmul, Pi.smul_apply, ha, map_smul, Pi.smul_apply]
      norm_map' := fun h ↦ by
        change ‖g h‖ = ‖h‖
        have hsq : ‖g h‖ ^ 2 = ‖h‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq, ← hW.integral_sq h]
          refine integral_congr_ae ?_
          filter_upwards [hg h] with ω ha; rw [ha, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (g h), norm_nonneg h] }

/-- The `L²(P)` representative `hW.toL2Isometry h` agrees `P`-almost everywhere with `W h`. -/
theorem coeFn_toL2Isometry (hW : IsIsonormalProcess W P) (h : H) :
    ⇑(hW.toL2Isometry h) =ᵐ[P] W h := (hW.memLp (p := 2) h (by simp)).coeFn_toLp

/-- The `L²(P)` linear isometry preserves norms: `‖hW.toL2Isometry h‖ = ‖h‖`. -/
theorem norm_toL2Isometry (hW : IsIsonormalProcess W P) (h : H) :
    ‖hW.toL2Isometry h‖ = ‖h‖ := hW.toL2Isometry.norm_map h

/-- The `L²(P)` linear isometry preserves real inner products. -/
theorem inner_toL2Isometry (hW : IsIsonormalProcess W P) (h₁ h₂ : H) :
    inner ℝ (hW.toL2Isometry h₁) (hW.toL2Isometry h₂) = inner ℝ h₁ h₂ :=
  hW.toL2Isometry.inner_map_map h₁ h₂

end IsIsonormalProcess
end IsonormalProcess

section CanonicalRealizations

/-- Linear dual-pairing observable `h ↦ (fun x ↦ inner ℝ h x)` on a real inner product space `E`. -/
def stdGaussianLinearObservable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →ₗ[ℝ] (E → ℝ) where
  toFun h x := inner ℝ h x
  map_add' h₁ h₂ := by ext x; exact inner_add_left h₁ h₂ x
  map_smul' c h := by ext x; simp [real_inner_smul_left]

/-- Definitional expansion of `stdGaussianLinearObservable E h`. -/
lemma stdGaussianLinearObservable_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E) : stdGaussianLinearObservable E h = fun x ↦ inner ℝ h x := rfl

/-- Pointwise evaluation of `stdGaussianLinearObservable E`. -/
@[simp, grind =]
lemma stdGaussianLinearObservable_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h x : E) : stdGaussianLinearObservable E h x = inner ℝ h x := rfl

/-- On any finite-dimensional real inner product space `E` with its Borel `σ`-algebra,
`stdGaussianLinearObservable E` is an isonormal Gaussian process under `stdGaussian E`. -/
theorem isIsonormalProcess_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsIsonormalProcess (stdGaussianLinearObservable E) (stdGaussian E) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hmeas : Measurable (stdGaussianLinearObservable E h) := by
    change Measurable fun x : E ↦ inner ℝ h x; fun_prop
  refine ⟨hmeas, ⟨hmeas.aemeasurable, ?_⟩⟩
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ h)
  have hmean : (stdGaussian E)[innerSL ℝ h] = 0 := integral_strongDual_stdGaussian (innerSL ℝ h)
  have hvar : Var[innerSL ℝ h; stdGaussian E] = ‖h‖ ^ 2 := by
    rw [variance_dual_stdGaussian, innerSL_apply_norm]
  rw [hmean, hvar] at hmap
  have hnn : (‖h‖ ^ 2).toNNReal = ‖h‖₊ ^ 2 := by apply NNReal.coe_injective; simp
  rwa [hnn] at hmap

/-- Coordinate Euclidean pairing `h ↦ (fun x ↦ ∑ i, h i * x i)` on `(ι → ℝ)`. -/
def piGaussianLinearObservable (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι →ₗ[ℝ] ((ι → ℝ) → ℝ) where
  toFun h x := ∑ i, h i * x i
  map_add' h₁ h₂ := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c h := by ext x; simp [mul_assoc, Finset.mul_sum]

/-- Definitional expansion of `piGaussianLinearObservable ι h`. -/
lemma piGaussianLinearObservable_def (ι : Type*) [Fintype ι] (h : EuclideanSpace ℝ ι) :
    piGaussianLinearObservable ι h = fun x ↦ ∑ i, h i * x i := rfl

/-- Pointwise evaluation of `piGaussianLinearObservable ι`. -/
@[simp, grind =]
lemma piGaussianLinearObservable_apply {ι : Type*} [Fintype ι]
    (h : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    piGaussianLinearObservable ι h x = ∑ i, h i * x i := rfl

/-- On `(ι → ℝ)` under `Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`, `piGaussianLinearObservable ι`
is an isonormal Gaussian process over `EuclideanSpace ℝ ι`. -/
theorem isIsonormalProcess_pi_gaussianReal (ι : Type*) [Fintype ι] :
    IsIsonormalProcess (piGaussianLinearObservable ι) γ[ι] := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hmeas : Measurable (piGaussianLinearObservable ι h) := by
    change Measurable fun x : ι → ℝ ↦ ∑ i, h i * x i; fun_prop
  refine ⟨hmeas, ?_⟩
  have hstd := (isIsonormalProcess_stdGaussian (EuclideanSpace ℝ ι)).hasLaw h
  have hpi : HasLaw (WithLp.toLp 2) (stdGaussian (EuclideanSpace ℝ ι)) γ[ι] :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  refine (hstd.fun_comp hpi).congr (Eventually.of_forall fun x ↦ ?_)
  simp [PiLp.inner_apply, mul_comm]

/-- Scaled scalar linear observable `h ↦ (fun x ↦ (c * h) * x)` on `ℝ`. -/
def scaledIdLinearObservable (c : ℝ) : ℝ →ₗ[ℝ] (ℝ → ℝ) where
  toFun h x := (c * h) * x
  map_add' h₁ h₂ := by ext x; dsimp; ring
  map_smul' a h := by ext x; dsimp; ring

/-- Definitional expansion of `scaledIdLinearObservable c h`. -/
lemma scaledIdLinearObservable_def (c h : ℝ) :
    scaledIdLinearObservable c h = fun x ↦ (c * h) * x := rfl

/-- Pointwise evaluation of `scaledIdLinearObservable c`. -/
@[simp, grind =]
lemma scaledIdLinearObservable_apply (c h x : ℝ) :
    scaledIdLinearObservable c h x = (c * h) * x := rfl

/-- Negative separation witness: on `(ℝ, gaussianReal 0 1)`, the scaled linear map
`h ↦ (fun x ↦ (2 * h) * x)` is not an isonormal Gaussian process. -/
theorem not_isIsonormalProcess_scaledId_gaussianReal :
    ¬ IsIsonormalProcess (scaledIdLinearObservable 2) (gaussianReal 0 1) := by
  intro hW
  have h1 := hW.hasLaw 1
  have h2 : HasLaw (scaledIdLinearObservable 2 1) (gaussianReal 0 4) (gaussianReal 0 1) := by
    have hmul := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) 2
    have h4 : NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg 2) * 1 = (4 : ℝ≥0) := by ext; norm_num
    rw [mul_zero, h4] at hmul
    exact hmul.congr (Eventually.of_forall fun x ↦ by simp)
  have hvar := congrArg (fun μ ↦ Var[id; μ]) (h1.map_eq.symm.trans h2.map_eq)
  simp [variance_id_gaussianReal] at hvar

/-- Combined `[Nontrivial]` separation witness on `(ℝ, gaussianReal 0 1)`. -/
theorem exists_isIsonormalProcess_and_not_isIsonormalProcess :
    ∃ W₁ W₂ : ℝ →ₗ[ℝ] (ℝ → ℝ),
      IsIsonormalProcess W₁ (gaussianReal 0 1) ∧ ¬ IsIsonormalProcess W₂ (gaussianReal 0 1) := by
  refine ⟨scaledIdLinearObservable 1, scaledIdLinearObservable 2, ?_,
    not_isIsonormalProcess_scaledId_gaussianReal⟩
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hmeas : Measurable (scaledIdLinearObservable 1 h) := by
    change Measurable fun x : ℝ ↦ (1 * h) * x; fun_prop
  refine ⟨hmeas, ?_⟩
  have hmul := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) h
  have hnn : NNReal.mk (h ^ 2) (sq_nonneg h) * 1 = ‖h‖₊ ^ 2 := by apply NNReal.coe_injective; simp
  rw [mul_zero, hnn] at hmul
  exact hmul.congr (Eventually.of_forall fun x ↦ by simp)

end CanonicalRealizations

/-! ### 2. Wick Exponentials and Correlated Hermite Pairing -/

section WickExpDefs

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **Wick exponential** `wickExp W h ω = Real.exp (W h ω - ‖h‖ ^ 2 / 2)`. -/
def wickExp (W : H →ₗ[ℝ] (Ω → ℝ)) (h : H) (ω : Ω) : ℝ := Real.exp (W h ω - ‖h‖ ^ 2 / 2)

/-- Definitional expansion of `wickExp W h`. -/
lemma wickExp_def (W : H →ₗ[ℝ] (Ω → ℝ)) (h : H) :
    wickExp W h = fun ω ↦ Real.exp (W h ω - ‖h‖ ^ 2 / 2) := rfl

/-- Pointwise evaluation of `wickExp`. -/
@[simp, grind =]
lemma wickExp_apply (W : H →ₗ[ℝ] (Ω → ℝ)) (h : H) (ω : Ω) :
    wickExp W h ω = Real.exp (W h ω - ‖h‖ ^ 2 / 2) := rfl

/-- At `h = 0`, the Wick exponential `wickExp W 0` evaluates identically to `1`. -/
lemma wickExp_zero (W : H →ₗ[ℝ] (Ω → ℝ)) (ω : Ω) : wickExp W 0 ω = 1 := by simp [wickExp]

end WickExpDefs

section WickExpProps
namespace IsIsonormalProcess

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

/-- Exponential moment integrability for an isonormal Gaussian observable `W h`. -/
theorem integrable_exp_mul (hW : IsIsonormalProcess W P) (t : ℝ) (h : H) :
    Integrable (fun ω ↦ Real.exp (t * W h ω)) P :=
  (hW.hasLaw h).integrable_fun_comp (integrable_exp_mul_gaussianReal t)

/-- Moment-generating integral `∫ ω, exp (t * W h ω) ∂P = exp (t ^ 2 * ‖h‖ ^ 2 / 2)`. -/
theorem integral_exp_mul (hW : IsIsonormalProcess W P) (t : ℝ) (h : H) :
    ∫ ω, Real.exp (t * W h ω) ∂P = Real.exp (t ^ 2 * ‖h‖ ^ 2 / 2) := by
  have hcomp := (hW.hasLaw h).integral_comp (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)
  have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := ‖h‖₊ ^ 2)) t
  simp only [mgf] at hmgf
  rw [Function.comp_def] at hcomp
  rw [hcomp, hmgf]
  congr 1; simp only [NNReal.coe_pow, coe_nnNorm]; ring

/-- Every Wick exponential `wickExp W h` belongs to `L²(P)`. -/
theorem memLp_two_wickExp (hW : IsIsonormalProcess W P) (h : H) : MemLp (wickExp W h) 2 P := by
  have hmeas : Measurable (wickExp W h) := by
    rw [wickExp_def]; have hm := hW.measurable h; fun_prop
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have heq : (fun ω ↦ wickExp W h ω ^ 2) = fun ω ↦ Real.exp (-‖h‖ ^ 2) * Real.exp (2 * W h ω) := by
    ext ω; rw [wickExp_apply, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [heq]; exact (hW.integrable_exp_mul 2 h).const_mul _

/-- Every Wick exponential `wickExp W h` is `P`-integrable. -/
theorem integrable_wickExp (hW : IsIsonormalProcess W P) (h : H) : Integrable (wickExp W h) P := by
  have := hW.isProbabilityMeasure
  exact (hW.memLp_two_wickExp h).integrable one_le_two

/-- Every Wick exponential has unit expectation: `∫ ω, wickExp W h ω ∂P = 1`. -/
theorem integral_wickExp (hW : IsIsonormalProcess W P) (h : H) : ∫ ω, wickExp W h ω ∂P = 1 := by
  have heq : wickExp W h = fun ω ↦ Real.exp (-(‖h‖ ^ 2 / 2)) * Real.exp (1 * W h ω) := by
    ext ω; rw [wickExp_apply, ← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul, hW.integral_exp_mul 1 h, ← Real.exp_add]
  have hzero : -(‖h‖ ^ 2 / 2) + 1 ^ 2 * ‖h‖ ^ 2 / 2 = 0 := by ring
  rw [hzero, Real.exp_zero]

/-- For all `h₁, h₂ : H`, the product `ω ↦ wickExp W h₁ ω * wickExp W h₂ ω` is `P`-integrable. -/
theorem integrable_wickExp_mul (hW : IsIsonormalProcess W P) (h₁ h₂ : H) :
    Integrable (fun ω ↦ wickExp W h₁ ω * wickExp W h₂ ω) P :=
  (hW.memLp_two_wickExp h₁).integrable_mul (hW.memLp_two_wickExp h₂)

/-- **Wick exponential covariance identity**:
`∫ ω, wickExp W h₁ ω * wickExp W h₂ ω ∂P = Real.exp (inner ℝ h₁ h₂)`. -/
theorem integral_wickExp_mul (hW : IsIsonormalProcess W P) (h₁ h₂ : H) :
    ∫ ω, wickExp W h₁ ω * wickExp W h₂ ω ∂P = Real.exp (inner ℝ h₁ h₂) := by
  have heq : (fun ω ↦ wickExp W h₁ ω * wickExp W h₂ ω) =
      fun ω ↦ Real.exp (-(‖h₁‖ ^ 2 / 2) - ‖h₂‖ ^ 2 / 2) * Real.exp (1 * W (h₁ + h₂) ω) := by
    ext ω
    rw [wickExp_apply, wickExp_apply, ← Real.exp_add, ← Real.exp_add, map_add, Pi.add_apply]
    congr 1; ring
  rw [heq, integral_const_mul, hW.integral_exp_mul 1 (h₁ + h₂), ← Real.exp_add]
  congr 1; rw [norm_add_sq_real]; ring

end IsIsonormalProcess
end WickExpProps

section CorrelatedHermite

private lemma mehler_aeval_hermite_pair (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ x : ℝ, TauCeti.Probability.mehler t (fun y ↦ aeval y (hermite n)) x =
        Real.exp (-(n : ℝ) * t) * aeval x (hermite n)) ∧
      (∀ x : ℝ, TauCeti.Probability.mehler t (fun y ↦ aeval y (hermite (n + 1))) x =
        Real.exp (-((n + 1 : ℕ) : ℝ) * t) * aeval x (hermite (n + 1))) := by
  induction n with
  | zero =>
    refine ⟨fun x ↦ by simp, fun x ↦ ?_⟩
    rw [show (fun y : ℝ ↦ aeval y (hermite (0 + 1))) = id from funext fun y ↦ by simp,
      TauCeti.Probability.mehler_id]
    simp
  | succ n ih =>
    refine ⟨ih.2, fun x ↦ ?_⟩
    set a : ℝ := Real.exp (-t); set b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
    have ht1 : 0 ≤ 1 - Real.exp (-2 * t) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
    have hab : a ^ 2 + b ^ 2 = 1 := by
      have ha2 : a ^ 2 = Real.exp (-2 * t) := by
        dsimp only [a]; rw [sq, ← Real.exp_add]; congr 1; ring
      linarith [Real.sq_sqrt ht1]
    let P_aff (m : ℕ) : ℝ[X] :=
      (TauCeti.hermiteℝ m).comp (Polynomial.C (a * x) + Polynomial.C b * Polynomial.X)
    have hq_int : ∀ m : ℕ,
        Integrable (fun y ↦ aeval (a * x + b * y) (hermite m)) (gaussianReal 0 1) := fun m ↦
      (TauCeti.integrable_eval_of_forall_integrable_pow
        (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) (P_aff m)).congr
        (Eventually.of_forall fun y ↦ by simp [P_aff, TauCeti.eval_hermiteℝ])
    let q : ℝ → ℝ := fun y ↦ aeval (a * x + b * y) (hermite (n + 1))
    have hyq_int : Integrable (fun y ↦ y * q y) (gaussianReal 0 1) :=
      (TauCeti.integrable_eval_of_forall_integrable_pow
        (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) (Polynomial.X * P_aff (n + 1))).congr
        (Eventually.of_forall fun y ↦ by simp [P_aff, q, TauCeti.eval_hermiteℝ])
    have hq_deriv : ∀ y : ℝ, HasDerivAt q
        (((n + 1 : ℕ) : ℝ) * b * aeval (a * x + b * y) (hermite n)) y := fun y ↦ by
      have haff : HasDerivAt (fun y : ℝ ↦ a * x + b * y) b y := by
        simpa using ((hasDerivAt_id y).const_mul b).const_add (a * x)
      refine (((hermite (n + 1)).hasDerivAt_aeval (a * x + b * y)).comp y haff).congr_deriv ?_
      rw [Polynomial.derivative_hermite_add_one]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_natCast, map_one]
      ring
    have hderiv_eq : deriv q = fun y ↦ ((n + 1 : ℕ) : ℝ) * b * aeval (a * x + b * y) (hermite n) :=
      funext fun y ↦ (hq_deriv y).deriv
    have hibp : ∫ y, y * q y ∂(gaussianReal 0 1) =
        ((n + 1 : ℕ) : ℝ) * b * TauCeti.Probability.mehler t (fun z ↦ aeval z (hermite n)) x := by
      rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal q
        (fun y ↦ (hq_deriv y).differentiableAt) hyq_int
        (by rw [hderiv_eq]; exact (hq_int n).const_mul _),
        hderiv_eq, integral_const_mul, TauCeti.Probability.mehler_def]
    have hrec_fn : (fun y ↦ aeval (a * x + b * y) (hermite (n + 1 + 1))) = fun y ↦
        (a * x) * q y + b * (y * q y) - ((n + 1 : ℕ) : ℝ) * aeval (a * x + b * y) (hermite n) :=
      funext fun y ↦ by
        rw [show n + 1 + 1 = n + 2 from rfl, Polynomial.hermite_add_two]
        simp only [q, map_sub, map_add, map_mul, map_natCast, map_one, aeval_X,
          Nat.cast_add, Nat.cast_one]; ring
    have h12 : Integrable (fun y ↦ (a * x) * q y + b * (y * q y)) (gaussianReal 0 1) :=
      ((hq_int (n + 1)).const_mul (a * x)).add (hyq_int.const_mul b)
    rw [TauCeti.Probability.mehler_def, hrec_fn, integral_sub h12 ((hq_int n).const_mul _),
      integral_add ((hq_int (n + 1)).const_mul (a * x)) (hyq_int.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul, hibp,
      show ∫ y, q y ∂(gaussianReal 0 1) =
        TauCeti.Probability.mehler t (fun z ↦ aeval z (hermite (n + 1))) x by
        dsimp only [q, a, b]; rw [TauCeti.Probability.mehler_def],
      show ∫ y, aeval (a * x + b * y) (hermite n) ∂(gaussianReal 0 1) =
        TauCeti.Probability.mehler t (fun z ↦ aeval z (hermite n)) x by
        dsimp only [a, b]; rw [TauCeti.Probability.mehler_def],
      ih.2 x, ih.1 x]
    have hexp1 : Real.exp (-((n + 1 + 1 : ℕ) : ℝ) * t) = a * Real.exp (-((n + 1 : ℕ) : ℝ) * t) := by
      dsimp only [a]; rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp2 : Real.exp (-((n + 1 + 1 : ℕ) : ℝ) * t) = a ^ 2 * Real.exp (-(n : ℝ) * t) := by
      dsimp only [a]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have hx_rec : aeval x (hermite (n + 1 + 1)) =
        x * aeval x (hermite (n + 1)) - ((n + 1 : ℕ) : ℝ) * aeval x (hermite n) := by
      rw [show n + 1 + 1 = n + 2 from rfl, Polynomial.hermite_add_two]
      simp only [map_sub, map_add, map_mul, map_natCast, map_one, aeval_X,
        Nat.cast_add, Nat.cast_one]
    rw [hx_rec]
    linear_combination
      (x * aeval x (hermite (n + 1))) * hexp1.symm +
        ((n + 1 : ℕ) : ℝ) * aeval x (hermite n) * Real.exp (-(n : ℝ) * t) * hab +
        ((n + 1 : ℕ) : ℝ) * aeval x (hermite n) * hexp2

private lemma integral_correlated_hermite_inner {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (n : ℕ) (u : ℝ) :
    ∫ v : ℝ, aeval (ρ * u + Real.sqrt (1 - ρ ^ 2) * v) (hermite n) ∂(gaussianReal 0 1) =
      ρ ^ n * aeval u (hermite n) := by
  have hpos_case : ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ z : ℝ,
      ∫ v : ℝ, aeval (r * z + Real.sqrt (1 - r ^ 2) * v) (hermite n) ∂(gaussianReal 0 1) =
        r ^ n * aeval z (hermite n) := by
    intro r hr0 hr1 z
    set t : ℝ := -Real.log r
    have ht : 0 ≤ t := by dsimp only [t]; linarith [Real.log_nonpos hr0.le hr1]
    have hexp_t : Real.exp (-t) = r := by dsimp only [t]; rw [neg_neg, Real.exp_log hr0]
    have hexp_2t : Real.exp (-2 * t) = r ^ 2 := by
      rw [show -2 * t = -t + -t by ring, Real.exp_add, hexp_t, sq]
    have hm := (mehler_aeval_hermite_pair n ht).1 z
    rw [TauCeti.Probability.mehler_def, hexp_t, hexp_2t] at hm
    rw [hm, show -(n : ℝ) * t = (n : ℕ) * (-t) by ring, Real.exp_natCast_mul, hexp_t]
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · have hr0 : 0 < -ρ := neg_pos.mpr hneg
    have hr1 : -ρ ≤ 1 := by linarith [hρ.1]
    have hneg_map : (gaussianReal 0 1).map (fun v : ℝ ↦ -v) = gaussianReal 0 1 :=
      IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp [integral_id_gaussianReal])
    have hrew := integral_map (μ := gaussianReal 0 1) (φ := fun v : ℝ ↦ -v)
      (f := fun v ↦ aeval (ρ * u + Real.sqrt (1 - ρ ^ 2) * v) (hermite n))
      (by fun_prop) (by fun_prop)
    rw [hneg_map] at hrew; rw [hrew]
    have hpt : (fun v : ℝ ↦ aeval (ρ * u + Real.sqrt (1 - ρ ^ 2) * (-v)) (hermite n)) =
        fun v : ℝ ↦ (-1 : ℝ) ^ n * aeval ((-ρ) * u + Real.sqrt (1 - (-ρ) ^ 2) * v) (hermite n) := by
      ext v
      have harg : ρ * u + Real.sqrt (1 - ρ ^ 2) * (-v) =
          -((-ρ) * u + Real.sqrt (1 - (-ρ) ^ 2) * v) := by rw [neg_sq]; ring
      rw [harg, Polynomial.hermite_aeval_neg]
    rw [hpt, integral_const_mul, hpos_case hr0 hr1 u, ← mul_assoc, ← mul_pow]; ring
  · have hsimp : (fun v : ℝ ↦ aeval ((0 : ℝ) * u + Real.sqrt (1 - (0 : ℝ) ^ 2) * v) (hermite n)) =
        fun v : ℝ ↦ aeval v (hermite n) := by ext v; simp
    rw [hsimp]
    have horth := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 n
    simp only [hermite_zero, map_one, one_mul] at horth; rw [horth]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn.symm, zero_pow hn]
  · exact hpos_case hpos hρ.2 u

private lemma integrable_hermite_mul_correlated {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (m n : ℕ) :
    Integrable
      (fun p : ℝ × ℝ ↦
        aeval p.1 (hermite m) * aeval (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) (hermite n))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by
    have hpow : |ρ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr ⟨hρ.1, hρ.2⟩)
    rwa [sq_abs] at hpow
  have hcomb : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hρ2)]; ring
  have hpoly : ∀ k : ℕ, MemLp (fun x : ℝ ↦ aeval x (hermite k)) 2 (gaussianReal 0 1) := fun k ↦ by
    simpa only [TauCeti.eval_hermiteℝ] using
      TauCeti.memLp_eval_gaussianReal 0 1 (TauCeti.hermiteℝ k) ENNReal.ofNat_ne_top
  have hm_lp := (hpoly m).comp_measurePreserving
    (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1))
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) :=
    ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_linear_combination ρ _ hcomb⟩
  exact hm_lp.integrable_mul ((hpoly n).comp_measurePreserving hmp)

/-- **Correlated planar Gaussian Hermite identity**: for `ρ ∈ Set.Icc (-1 : ℝ) 1` and `m, n : ℕ`,
`∫ p : ℝ × ℝ, H_m(p.1) * H_n(ρ * p.1 + √(1 - ρ ^ 2) * p.2) ∂(γ.prod γ) =
  if m = n then n! * ρ ^ n else 0`. -/
theorem integral_hermite_mul_correlated_gaussianReal {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (m n : ℕ) :
    ∫ p : ℝ × ℝ,
        aeval p.1 (hermite m) * aeval (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) (hermite n)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      if m = n then (n.factorial : ℝ) * ρ ^ n else 0 := by
  rw [integral_prod _ (integrable_hermite_mul_correlated hρ m n)]
  have hcongr : (fun u : ℝ ↦
        ∫ v : ℝ, aeval u (hermite m) * aeval (ρ * u + Real.sqrt (1 - ρ ^ 2) * v) (hermite n)
          ∂(gaussianReal 0 1)) =
      fun u : ℝ ↦ ρ ^ n * (aeval u (hermite m) * aeval u (hermite n)) := by
    ext u; rw [integral_const_mul, integral_correlated_hermite_inner hρ n u]; ring
  rw [hcongr, integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  split_ifs
  · ring
  · rw [mul_zero]

/-- `HasLaw` transfer of the correlated Gaussian Hermite identity: if `(X, Y)` has the joint law
of `(U, ρ * U + √(1 - ρ ^ 2) * V)` for independent `U, V ~ N(0, 1)` and `ρ ∈ [-1, 1]`, then
`∫ ω, H_m(X ω) * H_n(Y ω) ∂P = if m = n then n! * ρ ^ n else 0`. -/
theorem HasLaw.integral_hermite_mul_hermite_of_correlated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))) P)
    (m n : ℕ) :
    ∫ ω, aeval (X ω) (hermite m) * aeval (Y ω) (hermite n) ∂P =
      if m = n then (n.factorial : ℝ) * ρ ^ n else 0 := by
  let g : ℝ × ℝ → ℝ := fun q ↦ aeval q.1 (hermite m) * aeval q.2 (hermite n)
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
  have hg : Measurable g := by fun_prop
  have hT : Measurable T := by fun_prop
  exact (hXY.integral_comp (f := g) hg.aestronglyMeasurable).trans
    ((integral_map hT.aemeasurable hg.aestronglyMeasurable).trans
      (integral_hermite_mul_correlated_gaussianReal hρ m n))

/-- For an isonormal Gaussian process `W` and unit vectors `h₁, h₂ : H` (`‖h₁‖ = 1`, `‖h₂‖ = 1`)
with correlated planar Gaussian joint law,
`∫ ω, H_m(W h₁ ω) * H_n(W h₂ ω) ∂P = if m = n then n! * (inner ℝ h₁ h₂) ^ n else 0`. -/
theorem IsIsonormalProcess.integral_hermite_mul_hermite_of_hasLaw
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {h₁ h₂ : H} (hh₁ : ‖h₁‖ = 1) (hh₂ : ‖h₂‖ = 1)
    (hjoint : HasLaw (fun ω ↦ (W h₁ ω, W h₂ ω))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          (p.1, inner ℝ h₁ h₂ * p.1 + Real.sqrt (1 - inner ℝ h₁ h₂ ^ 2) * p.2))) P)
    (m n : ℕ) :
    ∫ ω, aeval (W h₁ ω) (hermite m) * aeval (W h₂ ω) (hermite n) ∂P =
      if m = n then (n.factorial : ℝ) * inner ℝ h₁ h₂ ^ n else 0 := by
  have := hW.isProbabilityMeasure
  have hρ_abs : |inner ℝ h₁ h₂| ≤ 1 := by
    calc |inner ℝ h₁ h₂| ≤ ‖h₁‖ * ‖h₂‖ := abs_real_inner_le_norm h₁ h₂
      _ = 1 := by rw [hh₁, hh₂, mul_one]
  exact hjoint.integral_hermite_mul_hermite_of_correlated (abs_le.mp hρ_abs) m n

/-- Joint planar Gaussian law of `(x ↦ inner ℝ h₁ x, x ↦ inner ℝ h₂ x)` under `stdGaussian E` for
unit vectors `h₁, h₂ : E`. -/
theorem hasLaw_pair_inner_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h₁ h₂ : E} (hh₁ : ‖h₁‖ = 1) (hh₂ : ‖h₂‖ = 1) :
    HasLaw (fun x : E ↦ (inner ℝ h₁ x, inner ℝ h₂ x))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          (p.1, inner ℝ h₁ h₂ * p.1 + Real.sqrt (1 - inner ℝ h₁ h₂ ^ 2) * p.2)))
      (stdGaussian E) := by
  set ρ : ℝ := inner ℝ h₁ h₂
  have hρ_abs : |ρ| ≤ 1 := by
    calc |inner ℝ h₁ h₂| ≤ ‖h₁‖ * ‖h₂‖ := abs_real_inner_le_norm h₁ h₂
      _ = 1 := by rw [hh₁, hh₂, mul_one]
  have hρ2 : ρ ^ 2 ≤ 1 := by
    have hpow : |ρ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ρ) hρ_abs; rwa [sq_abs] at hpow
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ2 : ρ ^ 2 + σ ^ 2 = 1 := by dsimp only [σ]; linarith [Real.sq_sqrt (sub_nonneg.mpr hρ2)]
  refine ⟨by fun_prop, ?_⟩
  apply Measure.ext_of_charFunDual; ext L
  rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop),
    charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
  set t₁ : ℝ := L (1, 0); set t₂ : ℝ := L (0, 1)
  have hL_eq : ∀ a b : ℝ, L (a, b) = t₁ * a + t₂ * b := fun a b ↦ by
    have hab : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b]
  have hlhs : (fun x : E ↦ Complex.exp (↑(L (inner ℝ h₁ x, inner ℝ h₂ x)) * Complex.I)) =
      fun x : E ↦ Complex.exp (↑(inner ℝ x (t₁ • h₁ + t₂ • h₂)) * Complex.I) := by
    ext x; rw [hL_eq]; congr 2
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm]
  rw [hlhs, ← charFun_apply, charFun_stdGaussian]
  have hrhs : (fun p : ℝ × ℝ ↦ Complex.exp (↑(L (p.1, ρ * p.1 + σ * p.2)) * Complex.I)) =
      fun p : ℝ × ℝ ↦
        Complex.exp (↑(t₁ + t₂ * ρ) * ↑p.1 * Complex.I) *
          Complex.exp (↑(t₂ * σ) * ↑p.2 * Complex.I) := by
    ext p; rw [hL_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hrhs, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (fun u : ℝ ↦ Complex.exp (↑(t₁ + t₂ * ρ) * ↑u * Complex.I))
    (fun v : ℝ ↦ Complex.exp (↑(t₂ * σ) * ↑v * Complex.I)),
    ← charFun_apply_real, ← charFun_apply_real,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have hnorm : ‖t₁ • h₁ + t₂ • h₂‖ ^ 2 = (t₁ + t₂ * ρ) ^ 2 + (t₂ * σ) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hh₁, hh₂, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      show inner ℝ h₁ h₂ = ρ from rfl]
    linear_combination -t₂ ^ 2 * hσ2
  rw [← Complex.ofReal_pow, congrArg Complex.ofReal hnorm]
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, NNReal.coe_one,
    Complex.ofReal_one, one_mul]
  push_cast; ring

/-- Correlated Hermite covariance identity on `(E, stdGaussian E)` for unit vectors `h₁, h₂ : E`. -/
theorem integral_hermite_mul_hermite_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h₁ h₂ : E} (hh₁ : ‖h₁‖ = 1) (hh₂ : ‖h₂‖ = 1) (m n : ℕ) :
    ∫ x : E, aeval (inner ℝ h₁ x) (hermite m) * aeval (inner ℝ h₂ x) (hermite n)
      ∂(stdGaussian E) =
      if m = n then (n.factorial : ℝ) * inner ℝ h₁ h₂ ^ n else 0 :=
  (isIsonormalProcess_stdGaussian E).integral_hermite_mul_hermite_of_hasLaw hh₁ hh₂
    (hasLaw_pair_inner_stdGaussian hh₁ hh₂) m n

/-- Joint planar Gaussian law of the coordinate observable pair
`(piGaussianLinearObservable ι h₁, piGaussianLinearObservable ι h₂)` under `γ[ι]`. -/
theorem hasLaw_pair_piGaussianLinearObservable {ι : Type*} [Fintype ι]
    {h₁ h₂ : EuclideanSpace ℝ ι} (hh₁ : ‖h₁‖ = 1) (hh₂ : ‖h₂‖ = 1) :
    HasLaw
      (fun x : ι → ℝ ↦ (piGaussianLinearObservable ι h₁ x, piGaussianLinearObservable ι h₂ x))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          (p.1, inner ℝ h₁ h₂ * p.1 + Real.sqrt (1 - inner ℝ h₁ h₂ ^ 2) * p.2))) γ[ι] := by
  have hpi : HasLaw (WithLp.toLp 2) (stdGaussian (EuclideanSpace ℝ ι)) γ[ι] :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  refine ((hasLaw_pair_inner_stdGaussian hh₁ hh₂).fun_comp hpi).congr
    (Eventually.of_forall fun x ↦ ?_)
  simp [PiLp.inner_apply, mul_comm]

/-- Correlated Hermite covariance identity on `(ι → ℝ, γ^ι)` for unit vectors `h₁, h₂`. -/
theorem integral_hermite_mul_hermite_piGaussianLinearObservable {ι : Type*} [Fintype ι]
    {h₁ h₂ : EuclideanSpace ℝ ι} (hh₁ : ‖h₁‖ = 1) (hh₂ : ‖h₂‖ = 1) (m n : ℕ) :
    ∫ x : ι → ℝ,
        aeval (piGaussianLinearObservable ι h₁ x) (hermite m) *
          aeval (piGaussianLinearObservable ι h₂ x) (hermite n) ∂γ[ι] =
      if m = n then (n.factorial : ℝ) * inner ℝ h₁ h₂ ^ n else 0 :=
  (isIsonormalProcess_pi_gaussianReal ι).integral_hermite_mul_hermite_of_hasLaw hh₁ hh₂
    (hasLaw_pair_piGaussianLinearObservable hh₁ hh₂) m n

end CorrelatedHermite

end ProbabilityTheory
