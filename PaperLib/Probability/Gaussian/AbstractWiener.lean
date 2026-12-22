/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Topology.Bases
import Mathlib.Topology.DenseEmbedding

/-!
# Abstract Wiener Spaces, Paley–Wiener Integrals, and the Cameron–Martin–Segal Theorem

This module develops Gross's theory of Abstract Wiener Spaces `(H, E, μ)` with continuous dense
embedding `j : H →L[ℝ] E` from a real Hilbert space `H` into a real normed/Banach space `E`,
equipped with the centered canonical Gaussian measure `μ` of variance `1` along `H`.

## Main declarations

* `ProbabilityTheory.rieszDual`: the adjoint embedding `E* →L[ℝ] H` induced by `j : H →L[ℝ] E`
  and the Riesz representation isomorphism on `H`.
* `ProbabilityTheory.IsAbstractWienerSpace`: predicate asserting that `(j, μ)` is an Abstract
  Wiener Space (injectivity and dense range of `j`, `IsProbabilityMeasure μ`, and the Gaussian
  dual characteristic function identity `charFunDual μ l = exp (-(‖rieszDual j l‖ ^ 2 : ℂ) / 2)`).
* `ProbabilityTheory.IsAbstractWienerSpace.isGaussian`: every separable Banach Abstract Wiener
  Space measure is Gaussian in the sense of `ProbabilityTheory.IsGaussian`.
* `ProbabilityTheory.IsAbstractWienerSpace.paleyWienerIso`: the Paley–Wiener stochastic integral
  isometry `H →ₗᵢ[ℝ] Lp ℝ 2 μ` extending `rieszDual j l ↦ l`.
* `ProbabilityTheory.IsAbstractWienerSpace.cameronMartinDensity`: the Radon–Nikodym exponential
  density `x ↦ ENNReal.ofReal (Real.exp (hW.paleyWienerIso k x - ‖k‖ ^ 2 / 2))`.
* `ProbabilityTheory.IsAbstractWienerSpace.map_add_cameronMartin_eq_withDensity`: the
  Cameron–Martin–Segal quasi-invariance formula for translations by `j k` (`k : H`).
* `ProbabilityTheory.IsAbstractWienerSpace.mutuallySingular_map_add_of_notMem_range`,
  `ProbabilityTheory.IsAbstractWienerSpace.map_add_absolutelyContinuous_iff`,
  `ProbabilityTheory.IsAbstractWienerSpace.absolutelyContinuous_map_add_iff`,
  `ProbabilityTheory.IsAbstractWienerSpace.mutuallySingular_map_add_iff`: the Cameron–Martin–Segal
  dichotomy between mutual absolute continuity on `Set.range j` and mutual singularity outside
  `Set.range j`.
* `ProbabilityTheory.isAbstractWienerSpace_stdGaussian`,
  `ProbabilityTheory.isAbstractWienerSpace_stdGaussian_fin2`: standard Gaussian witnesses on
  finite-dimensional real Hilbert spaces and `EuclideanSpace ℝ (Fin 2)`.

## References

* Rémi Lassalle, *Contraction criteria for Brownian filtrations samplings*, arXiv:2103.12093
  (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Real Complex
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Riesz dual embedding -/

section RieszDual

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Given a continuous linear map `j : H →L[ℝ] E` from a real Hilbert space `H` into a normed
space `E`, `rieszDual j : StrongDual ℝ E →L[ℝ] H` maps each `l : StrongDual ℝ E` to the unique
vector in `H` representing `l ∘ j` via the Riesz representation theorem. -/
noncomputable def rieszDual (j : H →L[ℝ] E) : StrongDual ℝ E →L[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.comp
    (ContinuousLinearMap.precomp ℝ j)

/-- Definitional formula for `rieszDual`. -/
theorem rieszDual_def (j : H →L[ℝ] E) :
    rieszDual j =
      (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.comp
        (ContinuousLinearMap.precomp ℝ j) := by
  rfl

/-- Evaluation formula for `rieszDual`. -/
theorem rieszDual_apply (j : H →L[ℝ] E) (l : StrongDual ℝ E) :
    rieszDual j l = (InnerProductSpace.toDual ℝ H).symm (l.comp j) := by
  rfl

@[simp]
theorem inner_rieszDual_left (j : H →L[ℝ] E) (l : StrongDual ℝ E) (h : H) :
    ⟪rieszDual j l, h⟫ = l (j h) := by
  rw [rieszDual_apply, InnerProductSpace.toDual_symm_apply]
  rfl

@[simp]
theorem inner_rieszDual_right (j : H →L[ℝ] E) (h : H) (l : StrongDual ℝ E) :
    ⟪h, rieszDual j l⟫ = l (j h) := by
  rw [real_inner_comm, inner_rieszDual_left]

/-- Operator-norm bound for `rieszDual`. -/
theorem norm_rieszDual_le (j : H →L[ℝ] E) (l : StrongDual ℝ E) :
    ‖rieszDual j l‖ ≤ ‖l‖ * ‖j‖ := by
  rw [rieszDual_apply, LinearIsometryEquiv.norm_map]
  exact l.opNorm_comp_le j

/-- If `j : H →L[ℝ] E` has dense range, then `rieszDual j : StrongDual ℝ E →L[ℝ] H` is
injective. -/
theorem rieszDual_injective {j : H →L[ℝ] E} (hj : DenseRange j) :
    Function.Injective (rieszDual j) := by
  refine (injective_iff_map_eq_zero (rieszDual j)).2 fun l hl ↦ ?_
  ext x
  have h_eq : ⇑l ∘ ⇑j = (fun _ : E ↦ (0 : ℝ)) ∘ ⇑j := by
    ext h
    simpa [hl] using (inner_rieszDual_left j l h).symm
  exact congrFun (hj.equalizer l.continuous continuous_const h_eq) x

/-- If `j : H →L[ℝ] E` is injective, then `rieszDual j : StrongDual ℝ E →L[ℝ] H` has dense
range in `H`. -/
theorem denseRange_rieszDual {j : H →L[ℝ] E} (hj : Function.Injective j) :
    DenseRange (rieszDual j) := by
  let K : Submodule ℝ H := LinearMap.range (rieszDual j).toLinearMap
  have h_orth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    have h_dual : ∀ l : StrongDual ℝ E, l (j h) = 0 := fun l ↦ by
      rw [← inner_rieszDual_left j l h]
      exact (K.mem_orthogonal h).1 hh (rieszDual j l) (LinearMap.mem_range_self _ l)
    exact hj ((SeparatingDual.eq_zero_of_forall_dual_eq_zero h_dual).trans j.map_zero.symm)
  have h_top : K.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.2 h_orth
  intro h
  have h_mem : h ∈ (K.topologicalClosure : Set H) := by simp [h_top]
  rw [Submodule.topologicalClosure_coe] at h_mem
  have h_set : (K : Set H) = Set.range (rieszDual j) := rfl
  rwa [h_set] at h_mem

end RieszDual

/-! ### Abstract Wiener Spaces -/

section AbstractWienerSpaceDef

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- An Abstract Wiener Space `(H, E, μ)` consists of a continuous linear map `j : H →L[ℝ] E`
that is injective with dense range, together with a probability measure `μ` on `E` whose dual
characteristic function is `l ↦ Complex.exp (-(‖rieszDual j l‖ ^ 2 : ℂ) / 2)`. -/
structure IsAbstractWienerSpace (j : H →L[ℝ] E) (μ : Measure E) : Prop where
  /-- The Cameron–Martin embedding `j` is injective. -/
  injective : Function.Injective j
  /-- The image of `j` is dense in `E`. -/
  denseRange : DenseRange j
  /-- The Gaussian measure `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The dual characteristic function of `μ` is determined by the `H`-norm of `rieszDual j l`. -/
  charFunDual_eq : ∀ l : StrongDual ℝ E,
    charFunDual μ l = Complex.exp (-(‖rieszDual j l‖ ^ 2 : ℂ) / 2)

/-- Equivalence characterization of `IsAbstractWienerSpace`. -/
@[simp, grind =]
theorem isAbstractWienerSpace_iff (j : H →L[ℝ] E) (μ : Measure E) :
    IsAbstractWienerSpace j μ ↔
      Function.Injective j ∧ DenseRange j ∧ IsProbabilityMeasure μ ∧
        ∀ l : StrongDual ℝ E, charFunDual μ l = Complex.exp (-(‖rieszDual j l‖ ^ 2 : ℂ) / 2) :=
  ⟨fun h ↦ ⟨h.injective, h.denseRange, h.isProbabilityMeasure, h.charFunDual_eq⟩, fun ⟨h1, h2, h3,
    h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Definitional characterization of `IsAbstractWienerSpace`. -/
theorem isAbstractWienerSpace_def (j : H →L[ℝ] E) (μ : Measure E) :
    IsAbstractWienerSpace j μ ↔
      Function.Injective j ∧ DenseRange j ∧ IsProbabilityMeasure μ ∧
        ∀ l : StrongDual ℝ E, charFunDual μ l = Complex.exp (-(‖rieszDual j l‖ ^ 2 : ℂ) / 2) :=
  isAbstractWienerSpace_iff j μ

end AbstractWienerSpaceDef

namespace IsAbstractWienerSpace

section GaussianAndDual

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {j : H →L[ℝ] E} {μ : Measure E}

/-- On a separable Banach Abstract Wiener Space, `μ` satisfies Mathlib's `IsGaussian`. -/
theorem isGaussian [SecondCountableTopology E] [CompleteSpace E] [BorelSpace E]
    (hW : IsAbstractWienerSpace j μ) : IsGaussian μ := by
  have := hW.isProbabilityMeasure
  let f : StrongDual ℝ E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (rieszDual j) (rieszDual j)
  have hf_psd : f.toBilinForm.IsPosSemidef := by
    refine ⟨⟨fun x y ↦ ?_⟩, ⟨fun x ↦ ?_⟩⟩
    · simp [f, ContinuousLinearMap.bilinearComp_apply, real_inner_comm]
    · simp [f, ContinuousLinearMap.bilinearComp_apply]
  refine isGaussian_iff_gaussian_charFunDual.2 ⟨0, f, hf_psd, fun l ↦ ?_⟩
  rw [hW.charFunDual_eq l]
  simp [f, ContinuousLinearMap.bilinearComp_apply, neg_div]

variable [BorelSpace E]

/-- Every continuous linear functional `l : StrongDual ℝ E` is centered Gaussian with variance
`‖rieszDual j l‖ ^ 2` under `μ`. -/
theorem hasLaw_dual (hW : IsAbstractWienerSpace j μ) (l : StrongDual ℝ E) :
    HasLaw l (gaussianReal 0 (‖rieszDual j l‖₊ ^ 2)) μ where
  aemeasurable := l.continuous.measurable.aemeasurable
  map_eq := by
    have := hW.isProbabilityMeasure
    refine Measure.ext_of_charFun ?_
    ext u
    rw [charFun_map_eq_charFunDual_smul, hW.charFunDual_eq (u • l), charFun_gaussianReal]
    have h_norm : ‖rieszDual j (u • l)‖ ^ 2 = u ^ 2 * ‖rieszDual j l‖ ^ 2 := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    congrm Complex.exp ?_
    rw [← ofReal_pow, h_norm]
    simp only [ofReal_mul, ofReal_pow, ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow,
      coe_nnNorm, zero_sub]
    ring

/-- Every continuous linear functional `l : StrongDual ℝ E` lies in `ℒ^p(μ)` for all `p ≠ ∞`. -/
theorem memLp_dual (hW : IsAbstractWienerSpace j μ) (l : StrongDual ℝ E)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp l p μ :=
  (hW.hasLaw_dual l).memLp (memLp_id_gaussianReal' p hp)

/-- Every continuous linear functional `l : StrongDual ℝ E` has zero expectation under `μ`. -/
theorem integral_dual_eq_zero (hW : IsAbstractWienerSpace j μ) (l : StrongDual ℝ E) :
    ∫ x, l x ∂μ = 0 := by
  have h := (hW.hasLaw_dual l).integral_eq
  simpa using h

/-- The second moment of `l : StrongDual ℝ E` under `μ` equals `‖rieszDual j l‖ ^ 2`. -/
theorem integral_dual_sq (hW : IsAbstractWienerSpace j μ) (l : StrongDual ℝ E) :
    ∫ x, (l x) ^ 2 ∂μ = ‖rieszDual j l‖ ^ 2 := by
  have hvar : Var[l; μ] = ‖rieszDual j l‖ ^ 2 := by
    rw [(hW.hasLaw_dual l).variance_eq, variance_id_gaussianReal]
    simp
  rw [variance_eq_integral l.continuous.aemeasurable, hW.integral_dual_eq_zero l] at hvar
  simpa using hvar

end GaussianAndDual

/-! ### Paley–Wiener Stochastic Integral -/

section PaleyWiener

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {j : H →L[ℝ] E} {μ : Measure E}

private noncomputable def dualLpLM (hW : IsAbstractWienerSpace j μ) :
    StrongDual ℝ E →ₗ[ℝ] Lp ℝ 2 μ where
  toFun l := (hW.memLp_dual l 2 (by simp)).toLp l
  map_add' l₁ l₂ := by
    ext1
    filter_upwards [(hW.memLp_dual (l₁ + l₂) 2 (by simp)).coeFn_toLp,
      Lp.coeFn_add ((hW.memLp_dual l₁ 2 (by simp)).toLp l₁)
        ((hW.memLp_dual l₂ 2 (by simp)).toLp l₂),
      (hW.memLp_dual l₁ 2 (by simp)).coeFn_toLp,
      (hW.memLp_dual l₂ 2 (by simp)).coeFn_toLp] with x hx hxadd hx1 hx2
    rw [hx, hxadd, Pi.add_apply, hx1, hx2]
    rfl
  map_smul' c l := by
    ext1
    filter_upwards [(hW.memLp_dual (c • l) 2 (by simp)).coeFn_toLp,
      Lp.coeFn_smul c ((hW.memLp_dual l 2 (by simp)).toLp l),
      (hW.memLp_dual l 2 (by simp)).coeFn_toLp] with x hx hxsmul hxl
    dsimp only [RingHom.id_apply]
    rw [hx, hxsmul, Pi.smul_apply, hxl]
    rfl

private lemma norm_dualLpLM (hW : IsAbstractWienerSpace j μ) (l : StrongDual ℝ E) :
    ‖dualLpLM hW l‖ = ‖rieszDual j l‖ := by
  have h_sq : ‖dualLpLM hW l‖ ^ 2 = ‖rieszDual j l‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h_ae : (fun x ↦ ⟪dualLpLM hW l x, dualLpLM hW l x⟫) =ᵐ[μ] fun x ↦ (l x) ^ 2 := by
      filter_upwards [(hW.memLp_dual l 2 (by simp)).coeFn_toLp] with x hx
      simp [dualLpLM, hx, sq]
    rw [integral_congr_ae h_ae, hW.integral_dual_sq l]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h_sq

/-- The Paley–Wiener stochastic integral map `H →ₗᵢ[ℝ] Lp ℝ 2 μ`, extending
`rieszDual j l ↦ l` by density and `L^2`-isometry. -/
noncomputable def paleyWienerIso (hW : IsAbstractWienerSpace j μ) : H →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  (dualLpLM hW).extendOfIsometry (denseRange_rieszDual hW.injective) (norm_dualLpLM hW)

/-- Exact `Lp` identity for `paleyWienerIso` on `Set.range (rieszDual j)`. -/
theorem paleyWienerIso_rieszDual_eq (hW : IsAbstractWienerSpace j μ) (l : StrongDual ℝ E) :
    hW.paleyWienerIso (rieszDual j l) = (hW.memLp_dual l 2 (by simp)).toLp l := by
  change (dualLpLM hW).extendOfIsometry (denseRange_rieszDual hW.injective) (norm_dualLpLM hW)
      ((rieszDual j).toLinearMap l) = dualLpLM hW l
  exact LinearMap.extendOfIsometry_eq _ _ _ l

/-- On `Set.range (rieszDual j)`, the Paley–Wiener integral agrees `μ`-a.e. with `l`. -/
theorem paleyWienerIso_rieszDual (hW : IsAbstractWienerSpace j μ) (l : StrongDual ℝ E) :
    hW.paleyWienerIso (rieszDual j l) =ᵐ[μ] l := by
  rw [paleyWienerIso_rieszDual_eq]
  exact (hW.memLp_dual l 2 (by simp)).coeFn_toLp

/-- Isometry of the Paley–Wiener stochastic integral. -/
theorem norm_paleyWienerIso (hW : IsAbstractWienerSpace j μ) (h : H) :
    ‖hW.paleyWienerIso h‖ = ‖h‖ :=
  hW.paleyWienerIso.norm_map h

/-- Inner-product preservation for `paleyWienerIso` in `Lp ℝ 2 μ`. -/
theorem inner_paleyWienerIso (hW : IsAbstractWienerSpace j μ) (h₁ h₂ : H) :
    ⟪hW.paleyWienerIso h₁, hW.paleyWienerIso h₂⟫ = ⟪h₁, h₂⟫ :=
  hW.paleyWienerIso.inner_map_map h₁ h₂

/-- `L^2` inner product formula `∫ x, I(h₁)(x) * I(h₂)(x) ∂μ = ⟪h₁, h₂⟫`. -/
theorem integral_paleyWienerIso_mul (hW : IsAbstractWienerSpace j μ) (h₁ h₂ : H) :
    ∫ x, hW.paleyWienerIso h₁ x * hW.paleyWienerIso h₂ x ∂μ = ⟪h₁, h₂⟫ := by
  have h_eq : ⟪hW.paleyWienerIso h₁, hW.paleyWienerIso h₂⟫ =
      ∫ x, hW.paleyWienerIso h₁ x * hW.paleyWienerIso h₂ x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [mul_comm]
  rw [← h_eq, inner_paleyWienerIso]

/-- Variance / second-moment identity `∫ x, (I(h)(x)) ^ 2 ∂μ = ‖h‖ ^ 2`. -/
theorem integral_paleyWienerIso_sq (hW : IsAbstractWienerSpace j μ) (h : H) :
    ∫ x, (hW.paleyWienerIso h x) ^ 2 ∂μ = ‖h‖ ^ 2 := by
  simpa [sq, real_inner_self_eq_norm_sq] using hW.integral_paleyWienerIso_mul h h

private lemma norm_cexp_mul_I_sub_cexp_mul_I_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have h_fac : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((b : ℂ) * I) * (Complex.exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, ofReal_sub]
    ring_nf
  rw [h_fac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
private lemma integral_norm_Lp_le_norm (f : Lp ℝ 2 μ) [IsProbabilityMeasure μ] :
    ∫ x, ‖f x‖ ∂μ ≤ ‖f‖ := by
  have h_mem1 : MemLp (f : E → ℝ) 1 μ := (Lp.memLp f).mono_exponent (by norm_num)
  have h_int : Integrable (fun x ↦ ‖f x‖) μ := (h_mem1.integrable (by norm_num)).norm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
    h_int.aestronglyMeasurable]
  have h_le : (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ) ≤ eLpNorm (f : E → ℝ) 2 μ := by
    have h_l1 : ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ = eLpNorm (f : E → ℝ) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    rw [h_l1]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  calc
    (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ).toReal ≤ (eLpNorm (f : E → ℝ) 2 μ).toReal :=
      ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) h_le
    _ = ‖f‖ := by simp [Lp.norm_def]

/-- Every Paley–Wiener stochastic integral `hW.paleyWienerIso h` has centered Gaussian law
`gaussianReal 0 (‖h‖₊ ^ 2)`. -/
theorem hasLaw_paleyWienerIso (hW : IsAbstractWienerSpace j μ) (h : H) :
    HasLaw (hW.paleyWienerIso h) (gaussianReal 0 (‖h‖₊ ^ 2)) μ where
  aemeasurable := (Lp.aestronglyMeasurable _).aemeasurable
  map_eq := by
    have := hW.isProbabilityMeasure
    refine Measure.ext_of_charFun ?_
    ext u
    rw [charFun_gaussianReal]
    have h_map : charFun (μ.map (hW.paleyWienerIso h)) u =
        ∫ x, Complex.exp ((u * hW.paleyWienerIso h x : ℝ) * I) ∂μ := by
      rw [charFun_apply_real, integral_map (Lp.aestronglyMeasurable _).aemeasurable (by fun_prop)]
      simp [mul_comm]
    rw [h_map]
    let g : H → ℂ := fun k ↦ Complex.exp (-(u ^ 2 * ‖k‖ ^ 2 : ℂ) / 2)
    have h_rhs : Complex.exp (u * (0 : ℝ) * I - (‖h‖₊ ^ 2 : ℝ≥0) * u ^ 2 / 2) = g h := by
      congrm Complex.exp ?_
      simp [NNReal.coe_pow, coe_nnNorm]
      ring
    rw [h_rhs]
    rw [← dist_le_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hg_cont : Continuous g := Complex.continuous_exp.comp (by fun_prop)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.1 hg_cont h (ε / 2) (half_pos hε)
    set η : ℝ := min δ ((ε / 2) / (|u| + 1))
    have hη_pos : 0 < η := lt_min hδ_pos (div_pos (half_pos hε) (by positivity))
    obtain ⟨l, hl⟩ := Metric.denseRange_iff.1 (denseRange_rieszDual hW.injective) h η hη_pos
    rw [dist_comm] at hl
    have hl_δ : dist (rieszDual j l) h < δ := lt_of_lt_of_le hl (min_le_left _ _)
    have hl_u : dist (rieszDual j l) h < (ε / 2) / (|u| + 1) :=
      lt_of_lt_of_le hl (min_le_right _ _)
    have hg_diff : ‖g (rieszDual j l) - g h‖ < ε / 2 := by
      simpa [dist_eq_norm] using hδ (rieszDual j l) hl_δ
    have h_int_l :
        ∫ x, Complex.exp ((u * hW.paleyWienerIso (rieszDual j l) x : ℝ) * I) ∂μ =
          g (rieszDual j l) := by
      have h_ae : (fun x ↦ Complex.exp ((u * hW.paleyWienerIso (rieszDual j l) x : ℝ) * I)) =ᵐ[μ]
          fun x ↦ Complex.exp ((u * l x : ℝ) * I) := by
        filter_upwards [hW.paleyWienerIso_rieszDual l] with x hx
        rw [hx]
      rw [integral_congr_ae h_ae]
      have h_cf : ∫ x, Complex.exp ((u * l x : ℝ) * I) ∂μ = charFun (μ.map l) u := by
        rw [charFun_apply_real, integral_map l.continuous.measurable.aemeasurable (by fun_prop)]
        simp [mul_comm]
      rw [h_cf, charFun_map_eq_charFunDual_smul, hW.charFunDual_eq (u • l)]
      have h_norm : ‖rieszDual j (u • l)‖ ^ 2 = u ^ 2 * ‖rieszDual j l‖ ^ 2 := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      congrm Complex.exp ?_
      rw [← ofReal_pow, h_norm]
      push_cast
      ring
    have h_int_bound (k : H) :
        Integrable (fun x ↦ Complex.exp ((u * hW.paleyWienerIso k x : ℝ) * I)) μ := by
      refine Integrable.of_bound
        ((by fun_prop :
          Continuous (fun r : ℝ ↦ Complex.exp ((u * r : ℝ) * I))).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _)) 1 (ae_of_all _ fun x ↦ ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    let dLp : Lp ℝ 2 μ := hW.paleyWienerIso (rieszDual j l) - hW.paleyWienerIso h
    have h_diff_int : Integrable (fun x ↦ |u| * ‖dLp x‖) μ := by
      have h1 : MemLp (dLp : E → ℝ) 1 μ := (Lp.memLp dLp).mono_exponent (by norm_num)
      exact (h1.integrable (by norm_num)).norm.const_mul _
    have h_int_diff :
        ‖∫ x, Complex.exp ((u * hW.paleyWienerIso h x : ℝ) * I) ∂μ - g (rieszDual j l)‖ <
          ε / 2 := by
      rw [← h_int_l, ← integral_sub (h_int_bound h) (h_int_bound (rieszDual j l))]
      have h_pt :
          ∀ᵐ x ∂μ,
            ‖Complex.exp ((u * hW.paleyWienerIso h x : ℝ) * I) -
              Complex.exp ((u * hW.paleyWienerIso (rieszDual j l) x : ℝ) * I)‖ ≤
              |u| * ‖dLp x‖ := by
        filter_upwards [Lp.coeFn_sub (hW.paleyWienerIso (rieszDual j l))
          (hW.paleyWienerIso h)] with x hx
        refine (norm_cexp_mul_I_sub_cexp_mul_I_le _ _).trans ?_
        have h_eq : u * hW.paleyWienerIso h x - u * hW.paleyWienerIso (rieszDual j l) x =
            -(u * dLp x) := by
          rw [hx, Pi.sub_apply]
          ring
        rw [h_eq, abs_neg, abs_mul, Real.norm_eq_abs]
      calc
        ‖∫ x, Complex.exp ((u * hW.paleyWienerIso h x : ℝ) * I) -
            Complex.exp ((u * hW.paleyWienerIso (rieszDual j l) x : ℝ) * I) ∂μ‖
          ≤ ∫ x, ‖Complex.exp ((u * hW.paleyWienerIso h x : ℝ) * I) -
              Complex.exp ((u * hW.paleyWienerIso (rieszDual j l) x : ℝ) * I)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, |u| * ‖dLp x‖ ∂μ :=
            integral_mono_ae ((h_int_bound h).sub (h_int_bound _)).norm h_diff_int h_pt
        _ = |u| * ∫ x, ‖dLp x‖ ∂μ := integral_const_mul _ _
        _ ≤ |u| * ‖dLp‖ := by gcongr; exact integral_norm_Lp_le_norm dLp
        _ = |u| * dist (rieszDual j l) h := by
            congr 1
            dsimp only [dLp]
            rw [← map_sub hW.paleyWienerIso, norm_paleyWienerIso, dist_eq_norm]
        _ ≤ |u| * ((ε / 2) / (|u| + 1)) := mul_le_mul_of_nonneg_left hl_u.le (abs_nonneg _)
        _ < ε / 2 := by
            rw [← mul_div_assoc, mul_comm |u| (ε / 2), mul_div_assoc]
            have h1 : |u| / (|u| + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
            exact mul_lt_of_lt_one_right (half_pos hε) h1
    have h_dist_lt :
        dist (∫ x, Complex.exp ((u * hW.paleyWienerIso h x : ℝ) * I) ∂μ) (g h) < ε := by
      rw [dist_eq_norm]
      calc
        ‖∫ x, Complex.exp ((u * hW.paleyWienerIso h x : ℝ) * I) ∂μ - g h‖
          = ‖(∫ x, Complex.exp ((u * hW.paleyWienerIso h x : ℝ) * I) ∂μ - g (rieszDual j l)) +
              (g (rieszDual j l) - g h)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖∫ x, Complex.exp ((u * hW.paleyWienerIso h x : ℝ) * I) ∂μ - g (rieszDual j l)‖ +
              ‖g (rieszDual j l) - g h‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add h_int_diff hg_diff
        _ = ε := add_halves ε
    exact h_dist_lt.le

/-- Every Paley–Wiener integral lies in `ℒ^p(μ)` for all `p ≠ ∞`. -/
theorem memLp_paleyWienerIso (hW : IsAbstractWienerSpace j μ) (h : H)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (hW.paleyWienerIso h) p μ :=
  (hW.hasLaw_paleyWienerIso h).memLp (memLp_id_gaussianReal' p hp)

/-- Every Paley–Wiener integral has mean zero under `μ`. -/
theorem integral_paleyWienerIso_eq_zero (hW : IsAbstractWienerSpace j μ) (h : H) :
    ∫ x, hW.paleyWienerIso h x ∂μ = 0 := by
  have h_eq := (hW.hasLaw_paleyWienerIso h).integral_eq
  simpa using h_eq

/-- Exponential integrability of any real multiple of a Paley–Wiener stochastic integral. -/
theorem integrable_exp_mul_paleyWienerIso (hW : IsAbstractWienerSpace j μ) (h : H) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * hW.paleyWienerIso h x)) μ :=
  (hW.hasLaw_paleyWienerIso h).integrable_fun_comp (integrable_exp_mul_gaussianReal t)

/-- Exponential moment identity for a Paley–Wiener stochastic integral. -/
theorem integral_exp_mul_paleyWienerIso (hW : IsAbstractWienerSpace j μ) (h : H) (t : ℝ) :
    ∫ x, Real.exp (t * hW.paleyWienerIso h x) ∂μ = Real.exp (t ^ 2 * ‖h‖ ^ 2 / 2) := by
  have h_mgf := mgf_gaussianReal (hW.hasLaw_paleyWienerIso h) t
  simpa [mgf, NNReal.coe_pow, coe_nnNorm, mul_comm (t ^ 2)] using h_mgf

/-- Complex exponential integrability of any complex multiple of a Paley–Wiener integral. -/
theorem integrable_cexp_mul_paleyWienerIso (hW : IsAbstractWienerSpace j μ) (h : H) (z : ℂ) :
    Integrable (fun x ↦ Complex.exp (z * hW.paleyWienerIso h x)) μ := by
  refine (integrable_norm_iff ?_).1 ?_
  · have hc : Continuous fun r : ℝ ↦ Complex.exp (z * r) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  · refine (hW.integrable_exp_mul_paleyWienerIso h z.re).congr (ae_of_all _ fun x ↦ ?_)
    simp [Complex.norm_exp, mul_re]

/-- Complex moment-generating identity for a Paley–Wiener stochastic integral. -/
theorem integral_cexp_mul_paleyWienerIso (hW : IsAbstractWienerSpace j μ) (h : H) (z : ℂ) :
    ∫ x, Complex.exp (z * hW.paleyWienerIso h x) ∂μ =
      Complex.exp (z ^ 2 * (‖h‖ ^ 2 : ℂ) / 2) := by
  have h_cmgf := complexMGF_gaussianReal (hW.hasLaw_paleyWienerIso h) z
  simpa [complexMGF, NNReal.coe_pow, coe_nnNorm, mul_comm (z ^ 2)] using h_cmgf

/-- Orthogonal elements of `H` yield independent Paley–Wiener stochastic integrals under `μ`. -/
theorem indepFun_paleyWienerIso_of_inner_eq_zero (hW : IsAbstractWienerSpace j μ) {h₁ h₂ : H}
    (h_orth : ⟪h₁, h₂⟫ = 0) :
    hW.paleyWienerIso h₁ ⟂ᵢ[μ] hW.paleyWienerIso h₂ := by
  have := hW.isProbabilityMeasure
  rw [indepFun_iff_hasLaw_prodMk_prod (hW.hasLaw_paleyWienerIso h₁) (hW.hasLaw_paleyWienerIso h₂)]
  refine ⟨(Lp.aestronglyMeasurable _).aemeasurable.prodMk
    (Lp.aestronglyMeasurable _).aemeasurable, ?_⟩
  refine (charFunDual_eq_prod_iff (E := ℝ) (F := ℝ) (μ := gaussianReal 0 (‖h₁‖₊ ^ 2))
    (ν := gaussianReal 0 (‖h₂‖₊ ^ 2))
    (ξ := μ.map (fun x ↦ (hW.paleyWienerIso h₁ x, hW.paleyWienerIso h₂ x)))).1 fun L ↦ ?_
  let a : ℝ := L (1, 0)
  let b : ℝ := L (0, 1)
  have hL : ∀ u v : ℝ, L (u, v) = a * u + b * v := fun u v ↦ by
    have h_eq : (u, v) = u • (1, 0) + v • (0, 1) := by ext <;> simp
    rw [h_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [a, b, mul_comm]
  have h_lin : hW.paleyWienerIso (a • h₁ + b • h₂) =ᵐ[μ]
      fun x ↦ a * hW.paleyWienerIso h₁ x + b * hW.paleyWienerIso h₂ x := by
    rw [map_add, map_smul, map_smul]
    filter_upwards [Lp.coeFn_add (a • hW.paleyWienerIso h₁) (b • hW.paleyWienerIso h₂),
      Lp.coeFn_smul a (hW.paleyWienerIso h₁),
      Lp.coeFn_smul b (hW.paleyWienerIso h₂)] with x hadd hsm1 hsm2
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h_norm_sq : ‖a • h₁ + b • h₂‖ ^ 2 = a ^ 2 * ‖h₁‖ ^ 2 + b ^ 2 * ‖h₂‖ ^ 2 := by
    have h_orth_ab : ⟪a • h₁, b • h₂⟫ = 0 := by
      simp [inner_smul_left, inner_smul_right, h_orth]
    rw [norm_add_sq_real, h_orth_ab, mul_zero, add_zero, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  have h_lhs :
      charFunDual (μ.map (fun x ↦ (hW.paleyWienerIso h₁ x, hW.paleyWienerIso h₂ x))) L =
        Complex.exp (-((a ^ 2 * ‖h₁‖ ^ 2 + b ^ 2 * ‖h₂‖ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFunDual_apply, integral_map
      ((Lp.aestronglyMeasurable _).aemeasurable.prodMk (Lp.aestronglyMeasurable _).aemeasurable)
      (by fun_prop)]
    have h_ae :
        (fun x ↦ Complex.exp ((L (hW.paleyWienerIso h₁ x, hW.paleyWienerIso h₂ x) : ℂ) * I)) =ᵐ[μ]
        fun x ↦ Complex.exp ((I : ℂ) * hW.paleyWienerIso (a • h₁ + b • h₂) x) := by
      filter_upwards [h_lin] with x hx
      rw [hL, ← hx]
      ring_nf
    rw [integral_congr_ae h_ae, hW.integral_cexp_mul_paleyWienerIso (a • h₁ + b • h₂) I]
    congrm Complex.exp ?_
    rw [I_sq, ← ofReal_pow, h_norm_sq]
    push_cast
    ring
  have h_rhs1 :
      charFunDual (gaussianReal 0 (‖h₁‖₊ ^ 2)) (L.comp (.inl ℝ ℝ ℝ)) =
        Complex.exp (-((a ^ 2 * ‖h₁‖ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFunDual_apply]
    have h_inl : ∀ u : ℝ, L.comp (.inl ℝ ℝ ℝ) u = a * u := fun u ↦ by
      simp [a, hL u 0]
    simp_rw [h_inl, ofReal_mul]
    have h_cf := charFun_gaussianReal (μ := 0) (v := ‖h₁‖₊ ^ 2) a
    rw [charFun_apply_real] at h_cf
    have h_eq : (∫ x, Complex.exp ((a : ℂ) * (x : ℂ) * I) ∂gaussianReal 0 (‖h₁‖₊ ^ 2)) =
        Complex.exp (-((a ^ 2 * ‖h₁‖ ^ 2 : ℝ) : ℂ) / 2) := by
      rw [h_cf]
      congrm Complex.exp ?_
      simp [NNReal.coe_pow, coe_nnNorm]
      ring
    simpa [mul_assoc] using h_eq
  have h_rhs2 :
      charFunDual (gaussianReal 0 (‖h₂‖₊ ^ 2)) (L.comp (.inr ℝ ℝ ℝ)) =
        Complex.exp (-((b ^ 2 * ‖h₂‖ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFunDual_apply]
    have h_inr : ∀ v : ℝ, L.comp (.inr ℝ ℝ ℝ) v = b * v := fun v ↦ by
      simp [b, hL 0 v]
    simp_rw [h_inr, ofReal_mul]
    have h_cf := charFun_gaussianReal (μ := 0) (v := ‖h₂‖₊ ^ 2) b
    rw [charFun_apply_real] at h_cf
    have h_eq : (∫ x, Complex.exp ((b : ℂ) * (x : ℂ) * I) ∂gaussianReal 0 (‖h₂‖₊ ^ 2)) =
        Complex.exp (-((b ^ 2 * ‖h₂‖ ^ 2 : ℝ) : ℂ) / 2) := by
      rw [h_cf]
      congrm Complex.exp ?_
      simp [NNReal.coe_pow, coe_nnNorm]
      ring
    simpa [mul_assoc] using h_eq
  rw [h_lhs, h_rhs1, h_rhs2, ← Complex.exp_add]
  congrm Complex.exp ?_
  push_cast
  ring

end PaleyWiener

/-! ### Cameron–Martin–Segal Quasi-Invariance -/

section CameronMartinQuasiInvariance

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {j : H →L[ℝ] E} {μ : Measure E}

/-- The Cameron–Martin Radon–Nikodym density `ENNReal.ofReal (exp (I(k)(x) - ‖k‖ ^ 2 / 2))`
associated with a shift `j k` (`k : H`). -/
noncomputable def cameronMartinDensity (hW : IsAbstractWienerSpace j μ) (k : H) (x : E) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (hW.paleyWienerIso k x - ‖k‖ ^ 2 / 2))

/-- Definitional formula for `cameronMartinDensity`. -/
theorem cameronMartinDensity_def (hW : IsAbstractWienerSpace j μ) (k : H) :
    hW.cameronMartinDensity k =
      fun x ↦ ENNReal.ofReal (Real.exp (hW.paleyWienerIso k x - ‖k‖ ^ 2 / 2)) := by
  rfl

/-- Pointwise evaluation formula for `cameronMartinDensity`. -/
@[simp, grind =]
theorem cameronMartinDensity_apply (hW : IsAbstractWienerSpace j μ) (k : H) (x : E) :
    hW.cameronMartinDensity k x =
      ENNReal.ofReal (Real.exp (hW.paleyWienerIso k x - ‖k‖ ^ 2 / 2)) := by
  rfl

/-- The Cameron–Martin density is strictly positive everywhere. -/
theorem cameronMartinDensity_pos (hW : IsAbstractWienerSpace j μ) (k : H) (x : E) :
    0 < hW.cameronMartinDensity k x := by
  rw [cameronMartinDensity_apply, ENNReal.ofReal_pos]
  exact Real.exp_pos _

/-- The Cameron–Martin density integrates to `1` against `μ`. -/
theorem lintegral_cameronMartinDensity (hW : IsAbstractWienerSpace j μ) (k : H) :
    ∫⁻ x, hW.cameronMartinDensity k x ∂μ = 1 := by
  let f : E → ℝ := fun x ↦ Real.exp (hW.paleyWienerIso k x - ‖k‖ ^ 2 / 2)
  have hf_eq : f = fun x ↦ Real.exp (-(‖k‖ ^ 2 / 2)) * Real.exp (1 * hW.paleyWienerIso k x) := by
    ext x
    dsimp only [f]
    rw [← Real.exp_add]
    ring_nf
  have hf_int : Integrable f μ := by
    rw [hf_eq]
    exact (hW.integrable_exp_mul_paleyWienerIso k 1).const_mul _
  have hf_val : ∫ x, f x ∂μ = 1 := by
    rw [hf_eq, integral_const_mul, hW.integral_exp_mul_paleyWienerIso k 1, ← Real.exp_add]
    simp
  rw [← ENNReal.ofReal_one, ← hf_val, ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  rfl

/-- **Cameron–Martin–Segal Quasi-Invariance**: shifting `μ` by `j k` (`k : H`) equals
`μ.withDensity (hW.cameronMartinDensity k)`. -/
theorem map_add_cameronMartin_eq_withDensity [SecondCountableTopology E] [CompleteSpace E]
    (hW : IsAbstractWienerSpace j μ) (k : H) :
    μ.map (fun x ↦ x + j k) = μ.withDensity (hW.cameronMartinDensity k) := by
  have := hW.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map (fun x ↦ x + j k)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 hW.isProbabilityMeasure
  have : IsFiniteMeasure (μ.withDensity (hW.cameronMartinDensity k)) :=
    isFiniteMeasure_withDensity (by rw [hW.lintegral_cameronMartinDensity k]; simp)
  refine Measure.ext_of_charFunDual (funext fun l ↦ ?_)
  rw [charFunDual_map_add_const, hW.charFunDual_eq l, charFunDual_apply]
  have hd_meas : AEMeasurable (hW.cameronMartinDensity k) μ :=
    ((Lp.aestronglyMeasurable _).aemeasurable.sub_const _).exp.ennreal_ofReal
  have hd_top : ∀ᵐ x ∂μ, hW.cameronMartinDensity k x < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd_meas hd_top]
  have h_toReal : ∀ x, (hW.cameronMartinDensity k x).toReal =
      Real.exp (hW.paleyWienerIso k x - ‖k‖ ^ 2 / 2) := fun x ↦
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  simp_rw [h_toReal, Complex.real_smul]
  by_cases hk : k = 0
  · subst hk
    have h_ae : (fun x ↦ (Real.exp (hW.paleyWienerIso (0 : H) x - ‖(0 : H)‖ ^ 2 / 2) : ℂ) *
        Complex.exp ((l x : ℂ) * I)) =ᵐ[μ] fun x ↦ Complex.exp ((l x : ℂ) * I) :=
      ae_of_all _ fun x ↦ by simp
    rw [integral_congr_ae h_ae, ← charFunDual_apply, hW.charFunDual_eq l]
    simp
  · let u : H := rieszDual j l
    let c : ℝ := ⟪u, k⟫ / ‖k‖ ^ 2
    let hPerp : H := u - c • k
    have hk_ne : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk)
    have h_orth : ⟪k, hPerp⟫ = 0 := by
      simp only [hPerp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, c]
      rw [real_inner_comm k u, div_mul_cancel₀ _ hk_ne, sub_self]
    have hu_split : u = c • k + hPerp := by simp [hPerp]
    have h_pyth : ‖u‖ ^ 2 = c ^ 2 * ‖k‖ ^ 2 + ‖hPerp‖ ^ 2 := by
      have h_orth' : ⟪c • k, hPerp⟫ = 0 := by simp [inner_smul_left, h_orth]
      rw [hu_split, norm_add_sq_real, h_orth', mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
    have h_ljk : l (j k) = c * ‖k‖ ^ 2 := by
      have h_in : l (j k) = ⟪u, k⟫ := (inner_rieszDual_left j l k).symm
      rw [h_in]
      simp [c, div_mul_cancel₀ _ hk_ne]
    have h_indep : hW.paleyWienerIso k ⟂ᵢ[μ] hW.paleyWienerIso hPerp :=
      hW.indepFun_paleyWienerIso_of_inner_eq_zero h_orth
    have h_lin : hW.paleyWienerIso u =ᵐ[μ]
        fun x ↦ c * hW.paleyWienerIso k x + hW.paleyWienerIso hPerp x := by
      rw [hu_split, map_add, map_smul]
      filter_upwards [Lp.coeFn_add (c • hW.paleyWienerIso k) (hW.paleyWienerIso hPerp),
        Lp.coeFn_smul c (hW.paleyWienerIso k)] with x hadd hsm
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
    have h_ae :
        (fun x ↦ (Real.exp (hW.paleyWienerIso k x - ‖k‖ ^ 2 / 2) : ℂ) *
            Complex.exp ((l x : ℂ) * I)) =ᵐ[μ]
          fun x ↦ Complex.exp (-(‖k‖ ^ 2 / 2 : ℂ)) *
            (Complex.exp ((1 + (c : ℂ) * I) * hW.paleyWienerIso k x) *
              Complex.exp (I * hW.paleyWienerIso hPerp x)) := by
      filter_upwards [hW.paleyWienerIso_rieszDual l, h_lin] with x hxl hxu
      have h_l_eq : l x = c * hW.paleyWienerIso k x + hW.paleyWienerIso hPerp x := by
        rw [← hxl, hxu]
      rw [h_l_eq]
      push_cast [Complex.ofReal_exp]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congrm Complex.exp ?_
      ring
    rw [integral_congr_ae h_ae, integral_const_mul]
    have h_mul := h_indep.integral_fun_comp_mul_comp
      (f := fun t : ℝ ↦ Complex.exp ((1 + (c : ℂ) * I) * t))
      (g := fun t : ℝ ↦ Complex.exp (I * t))
      (Lp.aestronglyMeasurable _).aemeasurable
      (Lp.aestronglyMeasurable _).aemeasurable
      (by fun_prop) (by fun_prop)
    rw [h_mul, hW.integral_cexp_mul_paleyWienerIso k (1 + (c : ℂ) * I),
      hW.integral_cexp_mul_paleyWienerIso hPerp I, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congrm Complex.exp ?_
    have h_pythC : (‖rieszDual j l‖ : ℂ) ^ 2 =
        (c : ℂ) ^ 2 * (‖k‖ : ℂ) ^ 2 + (‖hPerp‖ : ℂ) ^ 2 := by
      exact_mod_cast h_pyth
    rw [h_pythC, h_ljk]
    push_cast
    ring_nf
    rw [I_sq]
    ring

/-- Translations by vectors in `Set.range j` are absolutely continuous with respect to `μ`. -/
theorem map_add_cameronMartin_absolutelyContinuous [SecondCountableTopology E] [CompleteSpace E]
    (hW : IsAbstractWienerSpace j μ) (k : H) :
    μ.map (fun x ↦ x + j k) ≪ μ := by
  rw [hW.map_add_cameronMartin_eq_withDensity k]
  exact withDensity_absolutelyContinuous _ _

/-- `μ` is absolutely continuous with respect to its translation by any `j k` (`k : H`). -/
theorem absolutelyContinuous_map_add_cameronMartin [SecondCountableTopology E] [CompleteSpace E]
    (hW : IsAbstractWienerSpace j μ) (k : H) :
    μ ≪ μ.map (fun x ↦ x + j k) := by
  rw [hW.map_add_cameronMartin_eq_withDensity k]
  refine withDensity_absolutelyContinuous' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((Lp.aestronglyMeasurable _).aemeasurable.sub_const _).exp.ennreal_ofReal
  · exact (hW.cameronMartinDensity_pos k x).ne'

end CameronMartinQuasiInvariance

/-! ### Cameron–Martin–Segal Singularity Dichotomy -/

section CameronMartinDichotomy

private noncomputable def sepDualSeq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] (n : ℕ) : StrongDual ℝ E :=
  (exists_dual_vector'' ℝ (TopologicalSpace.denseSeq E n)).choose

private lemma sepDualSeq_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] (n : ℕ) : ‖sepDualSeq E n‖ ≤ 1 :=
  (exists_dual_vector'' ℝ (TopologicalSpace.denseSeq E n)).choose_spec.1

private lemma sepDualSeq_apply_denseSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] (n : ℕ) :
    sepDualSeq E n (TopologicalSpace.denseSeq E n) = ‖TopologicalSpace.denseSeq E n‖ :=
  (exists_dual_vector'' ℝ (TopologicalSpace.denseSeq E n)).choose_spec.2

private lemma eq_zero_of_forall_sepDualSeq_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] {z : E}
    (hz : ∀ n : ℕ, sepDualSeq E n z = 0) : z = 0 := by
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 (TopologicalSpace.denseRange_denseSeq E)
    z (ε / 2) (half_pos hε)
  set x : E := TopologicalSpace.denseSeq E n
  have hx_norm : ‖x‖ < ε / 2 := by
    have h1 : ‖x‖ = sepDualSeq E n (x - z) := by
      rw [map_sub, hz n, sub_zero, sepDualSeq_apply_denseSeq n]
    have h2 : |sepDualSeq E n (x - z)| ≤ ‖sepDualSeq E n‖ * ‖x - z‖ :=
      (sepDualSeq E n).le_opNorm (x - z)
    have h3 : ‖x‖ ≤ ‖x - z‖ := by
      calc
        ‖x‖ = |sepDualSeq E n (x - z)| := by rw [← h1, abs_of_nonneg (norm_nonneg _)]
        _ ≤ ‖sepDualSeq E n‖ * ‖x - z‖ := h2
        _ ≤ 1 * ‖x - z‖ := by gcongr; exact sepDualSeq_norm_le n
        _ = ‖x - z‖ := one_mul _
    exact h3.trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hn)
  calc
    ‖z‖ = ‖z - x + x‖ := by abel_nf
    _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
    _ = dist z x + ‖x‖ := by rw [dist_eq_norm]
    _ ≤ ε / 2 + ε / 2 := add_le_add hn.le hx_norm.le
    _ = ε := add_halves ε

private noncomputable def dualGS {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : H →L[ℝ] E) (φ : ℕ → StrongDual ℝ E) : ℕ → StrongDual ℝ E
  | n => φ n - ∑ i : Finset.Iio n,
      (⟪rieszDual j (dualGS j φ i.val), rieszDual j (φ n)⟫ /
        ‖rieszDual j (dualGS j φ i.val)‖ ^ 2) • dualGS j φ i.val
termination_by n => n
decreasing_by exact Finset.mem_Iio.1 i.property

private lemma dualGS_eq {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : H →L[ℝ] E) (φ : ℕ → StrongDual ℝ E) (n : ℕ) :
    dualGS j φ n = φ n - ∑ i ∈ Finset.Iio n,
      (⟪rieszDual j (dualGS j φ i), rieszDual j (φ n)⟫ /
        ‖rieszDual j (dualGS j φ i)‖ ^ 2) • dualGS j φ i := by
  conv_lhs => rw [dualGS]; dsimp only
  rw [Finset.sum_coe_sort (Finset.Iio n) (fun i ↦
    (⟪rieszDual j (dualGS j φ i), rieszDual j (φ n)⟫ /
      ‖rieszDual j (dualGS j φ i)‖ ^ 2) • dualGS j φ i)]

private lemma rieszDual_dualGS {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : H →L[ℝ] E) (φ : ℕ → StrongDual ℝ E) (n : ℕ) :
    rieszDual j (dualGS j φ n) =
      InnerProductSpace.gramSchmidt ℝ (fun k ↦ rieszDual j (φ k)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [dualGS_eq, InnerProductSpace.gramSchmidt_def]
    simp only [map_sub, map_sum, map_smul]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ih i (Finset.mem_Iio.1 hi), Submodule.starProjection_singleton]
    rfl

private lemma forall_dualGS_eq_zero_imp {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : H →L[ℝ] E} {φ : ℕ → StrongDual ℝ E} {z : E}
    (hz : ∀ k : ℕ, dualGS j φ k z = 0) (n : ℕ) : φ n z = 0 := by
  have h := congrArg (fun l : StrongDual ℝ E ↦ l z) (dualGS_eq j φ n)
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, hz,
    mul_zero, Finset.sum_const_zero, sub_zero] at h
  exact h.symm

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {j : H →L[ℝ] E} {μ : Measure E}

/-- **Cameron–Martin–Segal Singularity**: if `y : E` does not belong to `Set.range j`, then the
shifted measure `μ.map (· + y)` is mutually singular with respect to `μ`. -/
theorem mutuallySingular_map_add_of_notMem_range [SecondCountableTopology E] [BorelSpace E]
    (hW : IsAbstractWienerSpace j μ) {y : E} (hy : y ∉ Set.range j) :
    μ.map (fun x ↦ x + y) ⟂ₘ μ := by
  have := hW.isProbabilityMeasure
  let φ : ℕ → StrongDual ℝ E := sepDualSeq E
  let g : ℕ → StrongDual ℝ E := dualGS j φ
  let I : Type := { n : ℕ // rieszDual j (g n) ≠ 0 }
  let mRaw : ℕ → StrongDual ℝ E := fun n ↦ ‖rieszDual j (g n)‖⁻¹ • g n
  let e : I → H := fun i ↦ rieszDual j (mRaw i.val)
  have he_ortho : Orthonormal ℝ e := by
    refine ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
    · simp only [e, mRaw, map_smul]
      exact norm_smul_inv_norm i.property
    · have hne1 : i₁.val ≠ i₂.val := fun h ↦ hne (Subtype.ext h)
      simp only [e, mRaw, map_smul, inner_smul_left, inner_smul_right]
      have hg_orth : ⟪rieszDual j (g i₁.val), rieszDual j (g i₂.val)⟫ = 0 := by
        simp only [g, rieszDual_dualGS]
        exact InnerProductSpace.gramSchmidt_orthogonal ℝ (fun k ↦ rieszDual j (φ k)) hne1
      simp [hg_orth]
  have hz_of_mRaw : ∀ z : E, (∀ i : I, mRaw i.val z = 0) → z = 0 := by
    intro z hz
    refine eq_zero_of_forall_sepDualSeq_eq_zero (forall_dualGS_eq_zero_imp (j := j) fun k ↦ ?_)
    by_cases hk : rieszDual j (g k) = 0
    · have hgk0 : g k = 0 := rieszDual_injective hW.denseRange (by simpa using hk)
      change g k z = 0
      simp [hgk0]
    · have hk' : ‖rieszDual j (g k)‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hk)
      have hm := hz ⟨k, hk⟩
      simp only [mRaw, smul_apply, smul_eq_mul, mul_eq_zero, hk', false_or] at hm
      exact hm
  let c : I → ℝ := fun i ↦ mRaw i.val y
  have h_not_sum : ¬ Summable (fun i : I ↦ c i ^ 2) := by
    intro hs
    have h_orth_fam :
        OrthogonalFamily ℝ (fun _ : I ↦ ℝ)
          (fun i : I ↦ LinearIsometry.toSpanSingleton ℝ H (he_ortho.1 i)) :=
      he_ortho.orthogonalFamily
    have h_sum_e : Summable (fun i : I ↦ c i • e i) := by
      have h_eq : (fun i : I ↦ LinearIsometry.toSpanSingleton ℝ H (he_ortho.1 i) (c i)) =
          fun i : I ↦ c i • e i := rfl
      rw [← h_eq, h_orth_fam.summable_iff_norm_sq_summable]
      simpa [c] using hs
    let h : H := ∑' i : I, c i • e i
    have hy_eq : y - j h = 0 := by
      refine hz_of_mRaw (y - j h) fun i ↦ ?_
      rw [map_sub, sub_eq_zero]
      have h_inner : mRaw i.val (j h) = ⟪e i, h⟫ := (inner_rieszDual_left j (mRaw i.val) h).symm
      rw [h_inner]
      have h_map := ((innerSL ℝ (e i)).map_tsum h_sum_e).symm
      simp only [innerSL_apply_apply] at h_map
      rw [← h_map]
      have h_ite : (fun k : I ↦ ⟪e i, c k • e k⟫) = fun k : I ↦ if k = i then c i else 0 := by
        ext k
        by_cases hki : k = i
        · subst hki
          simp [inner_smul_right, he_ortho.norm_eq_one]
        · simp [inner_smul_right, he_ortho.inner_eq_zero (Ne.symm hki), hki]
      rw [h_ite, tsum_ite_eq]
    exact hy ⟨h, (sub_eq_zero.1 hy_eq).symm⟩
  have h_unbdd : ¬ BddAbove (Set.range fun s : Finset I ↦ ∑ i ∈ s, c i ^ 2) := by
    rintro ⟨M, hM⟩
    exact h_not_sum (summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ hM ⟨s, rfl⟩)
  have h_pick : ∀ m : ℕ, ∃ T : Finset I, (2 : ℝ) ^ m < ∑ i ∈ T, c i ^ 2 := fun m ↦ by
    obtain ⟨_, ⟨T, rfl⟩, hT⟩ := not_bddAbove_iff.1 h_unbdd ((2 : ℝ) ^ m)
    exact ⟨T, hT⟩
  choose T hT using h_pick
  let σ2 : ℕ → ℝ := fun m ↦ ∑ i ∈ T m, c i ^ 2
  have hσ2_gt : ∀ m : ℕ, (2 : ℝ) ^ m < σ2 m := hT
  have hσ2_pos : ∀ m : ℕ, 0 < σ2 m := fun m ↦ lt_trans (by positivity) (hσ2_gt m)
  let L : ℕ → StrongDual ℝ E := fun m ↦ (σ2 m)⁻¹ • ∑ i ∈ T m, c i • mRaw i.val
  have hLy : ∀ m : ℕ, L m y = 1 := fun m ↦ by
    simp only [L, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    have h_sum_eq : (∑ i ∈ T m, c i * mRaw i.val y) = σ2 m := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [c, sq]
    rw [h_sum_eq, inv_mul_cancel₀ (hσ2_pos m).ne']
  have hL_norm_sq : ∀ m : ℕ, ‖rieszDual j (L m)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    have h_sum_norm : ‖∑ i ∈ T m, c i • e i‖ ^ 2 = σ2 m := by
      rw [← real_inner_self_eq_norm_sq, he_ortho.inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]
    have h_eq : ‖rieszDual j (L m)‖ ^ 2 = (σ2 m)⁻¹ := by
      simp only [L, map_smul, map_sum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      change (σ2 m)⁻¹ ^ 2 * ‖∑ i ∈ T m, c i • e i‖ ^ 2 = (σ2 m)⁻¹
      rw [h_sum_norm, sq, mul_assoc, inv_mul_cancel₀ (hσ2_pos m).ne', mul_one]
    rw [h_eq, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (hσ2_gt m).le
  let A : ℕ → Set E := fun m ↦ { x : E | (1 / 4 : ℝ) ≤ (L m x) ^ 2 }
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦
    (L m).continuous.measurable.pow_const 2 measurableSet_Ici
  have hA_bound : ∀ m : ℕ, μ (A m) ≤ ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ m) := fun m ↦ by
    have h_int : Integrable (fun x ↦ (L m x) ^ 2) μ := by
      simpa using ((hW.memLp_dual (L m) 2 (by simp)).integrable_sq)
    have h_markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg (L m x))
      h_int (1 / 4 : ℝ)
    rw [hW.integral_dual_sq (L m)] at h_markov
    have h_real_le : μ.real (A m) ≤ 4 * (1 / 2 : ℝ) ^ m := by
      have h1 : (1 / 4 : ℝ) * μ.real (A m) ≤ (1 / 2 : ℝ) ^ m := h_markov.trans (hL_norm_sq m)
      linarith
    rw [← ofReal_measureReal (measure_ne_top μ (A m))]
    exact ENNReal.ofReal_le_ofReal h_real_le
  have h_tsum_ne_top : ∑' m : ℕ, μ (A m) ≠ ∞ := by
    have h_geom : Summable (fun m : ℕ ↦ 4 * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 4
    have h_sum_lt : (∑' m : ℕ, ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ m)) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h_geom]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top h_sum_lt (tsum_le_tsum hA_bound)
  have h_limsup : μ (limsup A atTop) = 0 := measure_limsup_atTop_eq_zero h_tsum_ne_top
  let S : Set E := (limsup A atTop)ᶜ
  have hS_meas : MeasurableSet S := by
    dsimp only [S]
    rw [limsup_eq_iInf_iSup_of_nat]
    exact (MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iUnion fun _ ↦ hA_meas m).compl
  have hS_compl : μ Sᶜ = 0 := by simpa [S] using h_limsup
  have hS_map : (μ.map (fun x ↦ x + y)) S = 0 := by
    rw [Measure.map_apply (by fun_prop) hS_meas]
    refine measure_mono_null (fun x hx ↦ ?_) hS_compl
    by_contra hxS
    have hx1 : x ∈ S := by simpa [S] using hxS
    have hx2 : x + y ∈ S := hx
    simp only [S, Set.mem_compl_iff, mem_limsup_iff_frequently_mem, not_frequently, not_le, A,
      Set.mem_ofPred_eq] at hx1 hx2
    obtain ⟨m, hm1, hm2⟩ := (hx1.and hx2).exists
    have h_abs1 : |L m x| < 1 / 2 := by
      have : |L m x| ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).1 this
    have h_abs2 : |L m (x + y)| < 1 / 2 := by
      have : |L m (x + y)| ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).1 this
    have h_add : L m (x + y) = L m x + 1 := by rw [map_add, hLy m]
    have h_one : (1 : ℝ) ≤ |L m (x + y)| + |L m x| := by
      have : (1 : ℝ) = |L m (x + y) - L m x| := by rw [h_add]; norm_num
      rw [this]
      simpa [sub_eq_add_neg] using abs_add_le (L m (x + y)) (-L m x)
    linarith
  exact ⟨S, hS_meas, hS_map, hS_compl⟩

/-- **Cameron–Martin–Segal Dichotomy** (`μ.map (· + y) ≪ μ` characterization): the shifted
Gaussian measure `μ.map (· + y)` is absolutely continuous with respect to `μ` if and only if
`y ∈ Set.range j`. -/
theorem map_add_absolutelyContinuous_iff [SecondCountableTopology E] [CompleteSpace E]
    [BorelSpace E] (hW : IsAbstractWienerSpace j μ) (y : E) :
    μ.map (fun x ↦ x + y) ≪ μ ↔ y ∈ Set.range j := by
  refine ⟨fun h_ac ↦ ?_, ?_⟩
  · by_contra hy
    have h_sing := hW.mutuallySingular_map_add_of_notMem_range hy
    have h_zero : μ.map (fun x ↦ x + y) = 0 :=
      Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h_ac h_sing
    have : IsProbabilityMeasure (μ.map (fun x ↦ x + y)) :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_id.add continuous_const).measurable.aemeasurable).2
        hW.isProbabilityMeasure
    have h1 : (1 : ℝ≥0∞) = 0 := by simpa [h_zero] using measure_univ (μ := μ.map (fun x ↦ x + y))
    exact one_ne_zero h1
  · rintro ⟨k, rfl⟩
    exact hW.map_add_cameronMartin_absolutelyContinuous k

/-- **Cameron–Martin–Segal Dichotomy** (`μ ≪ μ.map (· + y)` characterization): `μ` is absolutely
continuous with respect to `μ.map (· + y)` if and only if `y ∈ Set.range j`. -/
theorem absolutelyContinuous_map_add_iff [SecondCountableTopology E] [CompleteSpace E]
    [BorelSpace E] (hW : IsAbstractWienerSpace j μ) (y : E) :
    μ ≪ μ.map (fun x ↦ x + y) ↔ y ∈ Set.range j := by
  refine ⟨fun h_ac ↦ ?_, ?_⟩
  · by_contra hy
    have h_sing := (hW.mutuallySingular_map_add_of_notMem_range hy).symm
    have h_zero : μ = 0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h_ac h_sing
    have := hW.isProbabilityMeasure
    have h1 : (1 : ℝ≥0∞) = 0 := by simpa [h_zero] using measure_univ (μ := μ)
    exact one_ne_zero h1
  · rintro ⟨k, rfl⟩
    exact hW.absolutelyContinuous_map_add_cameronMartin k

/-- **Cameron–Martin–Segal Dichotomy** (singularity characterization): `μ.map (· + y)` and `μ`
are mutually singular if and only if `y ∉ Set.range j`. -/
theorem mutuallySingular_map_add_iff [SecondCountableTopology E] [CompleteSpace E]
    [BorelSpace E] (hW : IsAbstractWienerSpace j μ) (y : E) :
    μ.map (fun x ↦ x + y) ⟂ₘ μ ↔ y ∉ Set.range j := by
  refine ⟨fun h_sing hy ↦ ?_, hW.mutuallySingular_map_add_of_notMem_range⟩
  rcases hy with ⟨k, rfl⟩
  have h_ac := hW.map_add_cameronMartin_absolutelyContinuous k
  have h_zero : μ.map (fun x ↦ x + j k) = 0 :=
    Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h_ac h_sing
  have : IsProbabilityMeasure (μ.map (fun x ↦ x + j k)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_id.add continuous_const).measurable.aemeasurable).2
      hW.isProbabilityMeasure
  have h1 : (1 : ℝ≥0∞) = 0 := by
    simpa [h_zero] using measure_univ (μ := μ.map (fun x ↦ x + j k))
  exact one_ne_zero h1

end CameronMartinDichotomy

end IsAbstractWienerSpace

/-! ### Standard Gaussian Witnesses -/

section StdGaussianWitness

/-- Every finite-dimensional real inner product space `E` equipped with `stdGaussian E` and the
identity embedding `ContinuousLinearMap.id ℝ E` forms an Abstract Wiener Space. -/
theorem isAbstractWienerSpace_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsAbstractWienerSpace (ContinuousLinearMap.id ℝ E) (stdGaussian E) where
  injective := Function.injective_id
  denseRange := Function.surjective_id.denseRange
  isProbabilityMeasure := inferInstance
  charFunDual_eq l := by
    rw [charFunDual_stdGaussian]
    have h_norm : ‖rieszDual (ContinuousLinearMap.id ℝ E) l‖ = ‖l‖ := by
      rw [rieszDual_apply]
      simp
    rw [h_norm, neg_div]

/-- Non-degenerate `2`-dimensional witness of an Abstract Wiener Space on
`EuclideanSpace ℝ (Fin 2)` with `stdGaussian`. -/
theorem isAbstractWienerSpace_stdGaussian_fin2 :
    IsAbstractWienerSpace (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
  isAbstractWienerSpace_stdGaussian

/-- Explicit evaluation of `paleyWienerIso` on the `2`-dimensional standard Gaussian witness. -/
theorem stdGaussian_fin2_paleyWienerIso_ae (h : EuclideanSpace ℝ (Fin 2)) :
    isAbstractWienerSpace_stdGaussian_fin2.paleyWienerIso h =ᵐ[
      stdGaussian (EuclideanSpace ℝ (Fin 2))] fun x ↦ ⟪h, x⟫ := by
  let l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := InnerProductSpace.toDual ℝ _ h
  have hl_eq : rieszDual (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) l = h := by
    ext1
    rw [rieszDual_apply]
    simp [l]
  have h_ae := isAbstractWienerSpace_stdGaussian_fin2.paleyWienerIso_rieszDual l
  rw [hl_eq] at h_ae
  filter_upwards [h_ae] with x hx
  simpa [l, InnerProductSpace.toDual_apply_apply] using hx

/-- Explicit Cameron–Martin translation density formula on `EuclideanSpace ℝ (Fin 2)`. -/
theorem stdGaussian_fin2_map_add_eq_withDensity (k : EuclideanSpace ℝ (Fin 2)) :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun x ↦ x + k) =
      (stdGaussian (EuclideanSpace ℝ (Fin 2))).withDensity
        (isAbstractWienerSpace_stdGaussian_fin2.cameronMartinDensity k) :=
  isAbstractWienerSpace_stdGaussian_fin2.map_add_cameronMartin_eq_withDensity k

end StdGaussianWitness

end ProbabilityTheory
