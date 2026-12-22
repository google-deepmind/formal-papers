module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DecouplingBound
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Analysis.NonlinearKineticDecoupling.LpDecoupling
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Fourier Localization, Affine Invariance, Multipliers, and Reproducing Kernels

Harmonic-analytic Fourier localization infrastructure on `EuclideanSpace ℝ (Fin d)` and
`𝓢(EuclideanSpace ℝ (Fin d), ℂ)` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Affine frequency transformations and decoupling invariance**: Hilbert-space adjoint
  equivalences (`cleAdjoint`, `adjointCLE`, `det_adjoint_eq`), modulation (`schwartzMod`),
  spatial/frequency affine transformations (`sepSchTrans`, `schwartzAffine`, `schwartzFreqCLE`,
  `schwartzFreqAffine`, `sepSchFreqAff`), and exact invariance of `ℓ^q(L^p)` decoupling
  inequalities (`decoupling_schwartzFreqAffine_iff`, `hypersurfaceDecouplingBound_freqAffine`).
* **Schwartz Fourier multipliers and Young's inequality**: `schwartzFreqMult`,
  `eLpNorm_conv_le_of_integrable`, `eLpNorm_schwartzFreqMult_le`, and affine invariance of the
  `L^1` kernel norm (`integral_norm_fourierInv_schwartzAffine`).
* **Smooth tensor-product cube cutoffs**: `std1DBump`, `stdCubeCutoff`, `cubeCutoffL1Norm`,
  `affineCubeCutoff`, and `cubeCutoff`.
* **Spatial localizing bumps, Schwartz multiplication, and reproducing kernels**: `unitLocBump`,
  `locBump`, `schwartzMul`, `unitReproducingKernel`, and the universal affine reproducing kernel
  inequality `norm_sq_le_reproducing_kernel`.

## Main definitions

* `PaperLib.MeasureTheory.cleAdjoint`, `PaperLib.MeasureTheory.adjointCLE`,
  `PaperLib.MeasureTheory.schwartzMod`, `PaperLib.MeasureTheory.schwartzFreqCLE`,
  `PaperLib.MeasureTheory.schwartzFreqAffine`, `PaperLib.MeasureTheory.sepSchTrans`,
  `PaperLib.MeasureTheory.schwartzAffine`, `PaperLib.MeasureTheory.sepSchFreqAff`
* `PaperLib.MeasureTheory.schwartzFreqMult`
* `PaperLib.MeasureTheory.std1DBump`, `PaperLib.MeasureTheory.stdCubeCutoff`,
  `PaperLib.MeasureTheory.cubeCutoffL1Norm`, `PaperLib.MeasureTheory.affineCubeCutoff`,
  `PaperLib.MeasureTheory.cubeCutoff`
* `PaperLib.MeasureTheory.unitLocBump`, `PaperLib.MeasureTheory.locBump`,
  `PaperLib.MeasureTheory.schwartzMul`, `PaperLib.MeasureTheory.unitReproducingKernel`

## Main results

* `PaperLib.MeasureTheory.decoupling_schwartzFreqAffine_iff`,
  `PaperLib.MeasureTheory.hypersurfaceDecouplingBound_freqAffine`
* `PaperLib.MeasureTheory.eLpNorm_conv_le_of_integrable`,
  `PaperLib.MeasureTheory.eLpNorm_schwartzFreqMult_le`,
  `PaperLib.MeasureTheory.integral_norm_fourierInv_schwartzAffine`
* `PaperLib.MeasureTheory.cubeCutoffL1Norm_pos`,
  `PaperLib.MeasureTheory.tsupport_cubeCutoff_subset`,
  `PaperLib.MeasureTheory.integral_norm_fourierInv_cubeCutoff`
* `PaperLib.MeasureTheory.tsupport_fourier_locBump_mul_subset`,
  `PaperLib.MeasureTheory.norm_sq_le_reproducing_kernel`

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Annals of
  Mathematics **182** (2015), 351–389, `DOI:10.4007/annals.2015.182.1.9`.
* J. Bourgain and C. Demeter, *A study guide for the $l^2$ decoupling theorem*, Chinese Annals
  of Mathematics, Series B **38** (2017), 173–200, `DOI:10.1007/s11401-016-1066-1`.
* C. Demeter, *Fourier Restriction, Decoupling, and Applications*, Cambridge University Press,
  2019, `DOI:10.1017/9781108584401`.
* L. Grafakos, *Classical Fourier Analysis*, Graduate Texts in Mathematics **249**, Springer,
  2014, `DOI:10.1007/978-1-4939-1194-3`.
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory FourierTransform
open scoped ENNReal NNReal ContDiff FourierTransform RealInnerProductSpace Convolution Pointwise
open scoped SchwartzMap
open Complex Real

/-! ### Section 1: Adjoint Equivalences and Affine Frequency Transformations -/

section AffineInvariance

variable {d : ℕ}

/-- Continuous real linear equivalence given by the Hilbert-space adjoint of `A`. -/
@[expose] noncomputable def cleAdjoint
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearEquiv :=
    { toFun := ContinuousLinearMap.adjoint A.toContinuousLinearMap
      invFun := ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun r x ↦ map_smul _ r x
      left_inv := fun x ↦ by
        change (ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.adjoint A.toContinuousLinearMap) x = x
        rw [← ContinuousLinearMap.adjoint_comp]
        have h : A.toContinuousLinearMap ∘L A.symm.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ _ := by
          ext y; simp
        rw [h, ContinuousLinearMap.adjoint_id]
        rfl
      right_inv := fun x ↦ by
        change (ContinuousLinearMap.adjoint A.toContinuousLinearMap ∘L
          ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap) x = x
        rw [← ContinuousLinearMap.adjoint_comp]
        have h : A.symm.toContinuousLinearMap ∘L A.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ _ := by
          ext y; simp
        rw [h, ContinuousLinearMap.adjoint_id]
        rfl }
  continuous_toFun := (ContinuousLinearMap.adjoint A.toContinuousLinearMap).continuous
  continuous_invFun := (ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap).continuous

/-- Evaluation of `cleAdjoint A` as the Hilbert-space adjoint of `A`. -/
@[simp]
lemma cleAdjoint_apply (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    cleAdjoint A x = ContinuousLinearMap.adjoint A.toContinuousLinearMap x := rfl

/-- The inverse of `cleAdjoint A` is `cleAdjoint A.symm`. -/
@[simp]
lemma cleAdjoint_symm (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (cleAdjoint A).symm = cleAdjoint A.symm := by
  ext x; rfl

/-- Adjoint inner-product identity `⟪cleAdjoint A x, y⟫ = ⟪x, A y⟫`. -/
lemma cleAdjoint_inner_left (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪cleAdjoint A x, y⟫ = ⟪x, A y⟫ :=
  ContinuousLinearMap.adjoint_inner_left A.toContinuousLinearMap y x

/-- The Hilbert-space adjoint of `(cleAdjoint A).symm` equals `A.symm`. -/
lemma adjoint_cleAdjoint_symm (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    ContinuousLinearMap.adjoint ((cleAdjoint A).symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _) y =
      A.symm y := by
  have heq : ((cleAdjoint A).symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _) =
      ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap := by
    ext x; rfl
  rw [heq, ContinuousLinearMap.adjoint_adjoint]
  rfl

/-- The adjoint of a real continuous linear automorphism on `ℝⁿ` as a continuous linear
automorphism (synonym for `cleAdjoint`). -/
@[expose] noncomputable def adjointCLE {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  cleAdjoint L

/-- Pointwise evaluation of `adjointCLE L` as the Hilbert-space adjoint of `L`. -/
@[simp]
lemma adjointCLE_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    adjointCLE L x = ContinuousLinearMap.adjoint L.toContinuousLinearMap x := rfl

/-- Pointwise evaluation of `(adjointCLE L).symm` as the Hilbert-space adjoint of `L.symm`. -/
@[simp]
lemma adjointCLE_symm_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (adjointCLE L).symm x = ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap x := rfl

/-- The determinant of the real adjoint equals the determinant of the operator. -/
lemma det_adjoint_eq {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (ContinuousLinearMap.adjoint A).toLinearMap =
      LinearMap.det A.toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have heq : (ContinuousLinearMap.adjoint A).toLinearMap = LinearMap.adjoint A.toLinearMap :=
    LinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ by
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_right,
        LinearMap.adjoint_inner_right]
      rfl
  rw [heq, ← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis]
  have hadj : LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint A.toLinearMap) =
      Matrix.conjTranspose (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap) := by
    simpa using LinearMap.toMatrix_adjoint b b A.toLinearMap
  rw [hadj, Matrix.det_conjTranspose, star_trivial]

/-- The determinant of `(adjointCLE L).symm` equals `(LinearMap.det L.toLinearMap)⁻¹`. -/
lemma det_adjointCLE_symm_eq {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (adjointCLE L).symm.toLinearMap =
      (LinearMap.det L.toLinearMap)⁻¹ := by
  have h1 : LinearMap.det (adjointCLE L).symm.toLinearMap =
      LinearMap.det L.symm.toLinearMap := det_adjoint_eq L.symm.toContinuousLinearMap
  rw [h1]
  have hmul : LinearMap.det L.symm.toLinearMap * LinearMap.det L.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hc : L.symm.toLinearMap ∘ₗ L.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hc, LinearMap.det_id]
  exact eq_inv_of_mul_eq_one_left hmul

/-- Temperate growth of the Fourier character `x ↦ 𝐞 ⟪x, b⟫` on `ℝ^d`. -/
lemma hpHasTemperateGrowth_fourierChar_inn (b : EuclideanSpace ℝ (Fin d)) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪x, b⟫ : ℂ)).HasTemperateGrowth := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪x, b⟫ : ℂ)) =
      (fun t : ℝ ↦ Complex.exp (t * Complex.I)) ∘ (fun x ↦ (2 * Real.pi) * ⟪x, b⟫) := by
    ext x
    simp [Real.fourierChar_apply]
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
      (Function.hasTemperateGrowth_inner_left b))

/-- Frequency translation (modulation) on Schwartz space:
`(schwartzMod b f) x = 𝐞 ⟪x, b⟫ • f x`. -/
@[expose] noncomputable def schwartzMod (b : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪x, b⟫ : ℂ))

/-- Pointwise evaluation of the frequency modulation `schwartzMod b f`. -/
@[simp]
lemma schwartzMod_apply (b : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    schwartzMod b f x = 𝐞 ⟪x, b⟫ • f x := by
  rw [schwartzMod, SchwartzMap.smulLeftCLM_apply_apply (hpHasTemperateGrowth_fourierChar_inn b)]
  rfl

/-- Modulation `schwartzMod b` preserves pointwise norms. -/
lemma norm_schwartzMod_apply (b : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖schwartzMod b f x‖ = ‖f x‖ := by
  rw [schwartzMod_apply, Circle.norm_smul]

/-- Fourier transform of `schwartzMod b f` translates frequency by `b`. -/
lemma fourier_schwartzMod (b : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (schwartzMod b f : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ - b) := by
  have hfn : (schwartzMod b f : EuclideanSpace ℝ (Fin d) → ℂ) =
      fun x ↦ 𝐞 ⟪x, b⟫ • f x := funext (schwartzMod_apply b f)
  rw [hfn, TauCeti.fourier_fourierChar_smul]

/-- Linear frequency transformation on Schwartz space:
`(schwartzFreqCLE A f) x = f (cleAdjoint A x)`, pushing forward Fourier supports by `A`. -/
@[expose] noncomputable def schwartzFreqCLE
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (cleAdjoint A)

/-- Pointwise evaluation of `schwartzFreqCLE A f`. -/
@[simp]
lemma schwartzFreqCLE_apply (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    schwartzFreqCLE A f x = f (cleAdjoint A x) := rfl

/-- Fourier transform of `schwartzFreqCLE A f` pulls back frequency by `A.symm`. -/
lemma fourier_schwartzFreqCLE (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (schwartzFreqCLE A f : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      |(cleAdjoint A).toLinearEquiv.toLinearMap.det|⁻¹ •
        𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (A.symm ξ) := by
  change 𝓕 ((f : EuclideanSpace ℝ (Fin d) → ℂ) ∘ cleAdjoint A) ξ = _
  rw [(cleAdjoint A).fourier_comp, adjoint_cleAdjoint_symm]

/-- Affine frequency transformation on Schwartz space pushing forward Fourier supports by
`η ↦ A η + b`. -/
@[expose] noncomputable def schwartzFreqAffine
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (schwartzMod b).comp (schwartzFreqCLE A)

/-- Pointwise evaluation of `schwartzFreqAffine A b f`. -/
@[simp]
lemma schwartzFreqAffine_apply (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    schwartzFreqAffine A b f x = 𝐞 ⟪x, b⟫ • f (cleAdjoint A x) := by
  simp [schwartzFreqAffine]

/-- Fourier transform of `schwartzFreqAffine A b f` pulls back frequency by `ξ ↦ A⁻¹(ξ - b)`. -/
lemma fourier_schwartzFreqAffine (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (schwartzFreqAffine A b f : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      |(cleAdjoint A).toLinearEquiv.toLinearMap.det|⁻¹ •
        𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (A.symm (ξ - b)) := by
  simp only [schwartzFreqAffine, ContinuousLinearMap.comp_apply, fourier_schwartzMod,
    fourier_schwartzFreqCLE]

/-- Frequency support of `schwartzFreqAffine A b f` is the affine image `η ↦ A η + b`. -/
lemma tsupport_fourier_schwartzFreqAffine
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    tsupport (𝓕 (schwartzFreqAffine A b f : EuclideanSpace ℝ (Fin d) → ℂ)) =
      (fun η ↦ A η + b) '' tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) := by
  have hdet : |(cleAdjoint A).toLinearEquiv.toLinearMap.det|⁻¹ ≠ 0 := by
    simp [(cleAdjoint A).toLinearEquiv.isUnit_det'.ne_zero]
  let h : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    A.toHomeomorph.trans (Homeomorph.addRight b)
  have hsupp : Function.support (𝓕 (schwartzFreqAffine A b f : EuclideanSpace ℝ (Fin d) → ℂ)) =
      h '' Function.support (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) := by
    ext ξ
    simp only [Function.mem_support, fourier_schwartzFreqAffine, smul_ne_zero_iff_right hdet,
      Set.mem_image]
    constructor
    · intro hne
      exact ⟨A.symm (ξ - b), hne, by simp [h]⟩
    · rintro ⟨η, hη, rfl⟩
      simpa [h] using hη
  rw [tsupport, hsupp, ← h.image_closure]
  rfl

/-- Exact `L^p` Jacobian scaling of a finite sum under `schwartzFreqAffine A b`. -/
lemma eLpNorm_sum_schwartzFreqAffine {ι : Type*}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞) (s : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (∑ c ∈ s, (schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ)) p volume =
      ENNReal.ofReal |(cleAdjoint A).toLinearEquiv.toLinearMap.det|⁻¹ ^ (1 / p.toReal) *
        eLpNorm (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) p volume := by
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖(∑ c ∈ s, (schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ)) x‖ =
        ‖((∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) ∘ cleAdjoint A) x‖ := by
    intro x
    simp only [Finset.sum_apply, schwartzFreqAffine_apply, Function.comp_apply,
      ← Finset.smul_sum, Circle.norm_smul]
  have hsm1 : AEStronglyMeasurable
      (∑ c ∈ s, (schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ)) volume := by
    have hcont : Continuous
        (∑ c ∈ s, (schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ)) := by
      have heq : (∑ c ∈ s, (schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ)) =
          fun x ↦ ∑ c ∈ s, schwartzFreqAffine A b (f c) x := by ext x; simp
      rw [heq]
      exact continuous_finsetSum s fun c _ ↦ (schwartzFreqAffine A b (f c)).continuous
    exact hcont.aestronglyMeasurable
  have hsm2 : AEStronglyMeasurable
      ((∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) ∘ cleAdjoint A) volume := by
    have hcont : Continuous (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) := by
      have heq : (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) =
          fun x ↦ ∑ c ∈ s, f c x := by ext x; simp
      rw [heq]
      exact continuous_finsetSum s fun c _ ↦ (f c).continuous
    exact (hcont.comp (cleAdjoint A).continuous).aestronglyMeasurable
  have heq : eLpNorm (∑ c ∈ s, (schwartzFreqAffine A b (f c) : _ → ℂ)) p volume =
      eLpNorm ((∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) ∘ cleAdjoint A) p volume :=
    eLpNorm_congr_norm_ae hsm1 hsm2 (Filter.Eventually.of_forall hnorm)
  rw [heq]
  have hdet : (cleAdjoint A).toLinearEquiv.toLinearMap.det ≠ 0 :=
    (cleAdjoint A).toLinearEquiv.isUnit_det'.ne_zero
  have hmap : Measure.map (cleAdjoint A).toHomeomorph.toMeasurableEquiv volume =
      ENNReal.ofReal |(cleAdjoint A).toLinearEquiv.toLinearMap.det|⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    simpa using Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hdet
  exact eLpNorm_comp_measurableEquiv_of_map_eq_smul (cleAdjoint A).toHomeomorph.toMeasurableEquiv
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top hmap p _

/-- Exact `L^p` Jacobian scaling of a single Schwartz function under `schwartzFreqAffine A b`. -/
lemma eLpNorm_schwartzFreqAffine
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (schwartzFreqAffine A b f : EuclideanSpace ℝ (Fin d) → ℂ) p volume =
      ENNReal.ofReal |(cleAdjoint A).toLinearEquiv.toLinearMap.det|⁻¹ ^ (1 / p.toReal) *
        eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) p volume := by
  simpa using eLpNorm_sum_schwartzFreqAffine A b p ({()} : Finset Unit) (fun _ ↦ f)

/-- Exact invariance of `ℓ^q(L^p)` decoupling inequalities under affine frequency changes. -/
theorem decoupling_schwartzFreqAffine_iff {ι : Type*}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞) {q : ℝ} (hq : 0 < q) (C : ℝ≥0∞)
    (s : Finset ι) (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (∑ c ∈ s, (schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ)) p volume ≤
        C * (∑ c ∈ s, eLpNorm (schwartzFreqAffine A b (f c) :
          EuclideanSpace ℝ (Fin d) → ℂ) p volume ^ q) ^ (1 / q) ↔
      eLpNorm (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) p volume ≤
        C * (∑ c ∈ s, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume ^ q) ^ (1 / q) := by
  set α : ℝ≥0∞ :=
    ENNReal.ofReal |(cleAdjoint A).toLinearEquiv.toLinearMap.det|⁻¹ ^ (1 / p.toReal)
  have hdet : (cleAdjoint A).toLinearEquiv.toLinearMap.det ≠ 0 :=
    (cleAdjoint A).toLinearEquiv.isUnit_det'.ne_zero
  have hα0 : α ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
    ENNReal.ofReal_ne_top).ne'
  have hαtop : α ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  rw [eLpNorm_sum_schwartzFreqAffine]
  have hrhs : (∑ c ∈ s, eLpNorm (schwartzFreqAffine A b (f c) :
        EuclideanSpace ℝ (Fin d) → ℂ) p volume ^ q) ^ (1 / q) =
      α * (∑ c ∈ s, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume ^ q) ^ (1 / q) := by
    simp_rw [eLpNorm_schwartzFreqAffine, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← Finset.mul_sum]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  rw [hrhs, ← mul_assoc, mul_comm C α, mul_assoc]
  exact ENNReal.mul_le_mul_iff_right hα0 hαtop

/-- Spatial translation `(x ↦ f (x + a))` as a continuous linear map on Schwartz space. -/
@[expose] noncomputable def sepSchTrans {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x ↦ x + a)
    (by fun_prop) (isometry_add_right a).antilipschitzWith

/-- Pointwise evaluation formula for spatial Schwartz translation `sepSchTrans`. -/
@[simp]
lemma sepSchTrans_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    sepSchTrans a f x = f (x + a) := rfl

/-- Spatial affine precomposition `(x ↦ f (L x + b))` on Schwartz space. -/
@[expose] noncomputable def schwartzAffine {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L).comp (sepSchTrans b)

/-- Pointwise evaluation formula for affine Schwartz precomposition `schwartzAffine`. -/
@[simp]
lemma schwartzAffine_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    schwartzAffine L b f x = f (L x + b) := rfl

/-- Frequency-side affine pullback: `𝓕 (sepSchFreqAff L b f) ξ = 𝓕 f (L ξ + b)`. -/
@[expose] noncomputable def sepSchFreqAff {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).comp
    ((schwartzAffine L b).comp (fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)))

/-- Fourier transform of `sepSchFreqAff L b f` evaluates `𝓕 f` at the affine point `L ξ + b`. -/
@[simp]
lemma fourier_schwartzFreqAffine_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (𝓕 (sepSchFreqAff L b f) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ = 𝓕 f (L ξ + b) := by
  change (𝓕 (𝓕⁻ (schwartzAffine L b (𝓕 f))) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ = _
  rw [FourierTransform.fourier_fourierInv_eq]
  rfl

/-- Topological Fourier support of `sepSchFreqAff L b f` lies in the affine preimage
`(fun ξ ↦ L ξ + b) ⁻¹' tsupport (𝓕 f)`. -/
lemma tsupport_fourier_schwartzFreqAffine_subset {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    tsupport (𝓕 (sepSchFreqAff L b f : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆
      (fun ξ ↦ L ξ + b) ⁻¹' tsupport (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) := by
  have heq : 𝓕 (sepSchFreqAff L b f : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun ξ ↦ 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (L ξ + b) := by
    ext ξ
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
    exact fourier_schwartzFreqAffine_apply L b f ξ
  rw [heq]
  exact closure_minimal (fun ξ hξ ↦ subset_tsupport _ hξ)
    ((isClosed_tsupport _).preimage (L.continuous.add continuous_const))

/-- Space-domain pointwise formula for `𝓕⁻ (fun ξ ↦ g (L ξ + b))`. -/
lemma fourierInv_affine_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (fun ξ ↦ g (L ξ + b)) x =
      |LinearMap.det L.toLinearMap|⁻¹ •
        (𝐞 (-⟪b, (adjointCLE L).symm x⟫) • 𝓕⁻ g ((adjointCLE L).symm x)) := by
  have htrans : ∀ u : EuclideanSpace ℝ (Fin n),
      𝓕⁻ (fun ξ ↦ g (ξ + b)) u = 𝐞 (-⟪b, u⟫) • 𝓕⁻ g u := fun u ↦ by
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ 𝐞 ⟪ξ - b, u⟫ • g ξ) b
    simp_rw [add_sub_cancel_right] at hshift
    rw [hshift, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    rw [inner_sub_left]
    push_cast
    ring
  have hcomp : (fun ξ ↦ g (L ξ + b)) = (fun ξ ↦ g (ξ + b)) ∘ L := rfl
  rw [hcomp, L.fourierInv_comp]
  exact congr_arg (|LinearMap.det L.toLinearMap|⁻¹ • ·) (htrans ((adjointCLE L).symm x))

/-- Exact pointwise norm of `sepSchFreqAff L b f`. -/
lemma norm_schwartzFreqAffine_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖sepSchFreqAff L b f x‖ =
      |LinearMap.det L.toLinearMap|⁻¹ * ‖f ((adjointCLE L).symm x)‖ := by
  have h1 : sepSchFreqAff L b f x = 𝓕⁻ (fun ξ ↦ 𝓕 (f : _ → ℂ) (L ξ + b)) x := by
    change (𝓕⁻ (schwartzAffine L b (𝓕 f)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) x = _
    rw [SchwartzMap.fourierInv_coe]
    rfl
  rw [h1, fourierInv_affine_apply L b (𝓕 (f : _ → ℂ)) x]
  have hinv : 𝓕⁻ (𝓕 (f : _ → ℂ)) ((adjointCLE L).symm x) = f ((adjointCLE L).symm x) := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  rw [hinv, norm_smul, Circle.norm_smul, Real.norm_eq_abs, abs_inv, abs_abs]

/-- Exact $L^p$ scaling law for `sepSchFreqAff`: the scaling factor depends only on `L` and
`p`, never on `b` or `f`. -/
lemma eLpNorm_sepSchFreqAff {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (p : ℝ≥0∞) :
    eLpNorm (sepSchFreqAff L b f : EuclideanSpace ℝ (Fin n) → ℂ) p volume =
      ENNReal.ofReal (|LinearMap.det L.toLinearMap|⁻¹) *
        ENNReal.ofReal |LinearMap.det L.toLinearMap| ^ (1 / p).toReal *
        eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
  have hnorm : ∀ x, ‖sepSchFreqAff L b f x‖ =
      ‖((|LinearMap.det L.toLinearMap|⁻¹ : ℝ) •
        ((f : _ → ℂ) ∘ (adjointCLE L).symm)) x‖ := fun x ↦ by
    simp only [Pi.smul_apply, Function.comp_apply, norm_schwartzFreqAffine_apply, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_abs]
  have hm1 : AEStronglyMeasurable
      (sepSchFreqAff L b f : EuclideanSpace ℝ (Fin n) → ℂ) volume :=
    (sepSchFreqAff L b f).continuous.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      ((|LinearMap.det L.toLinearMap|⁻¹ : ℝ) •
        ((f : _ → ℂ) ∘ (adjointCLE L).symm)) volume :=
    ((f.continuous.comp (adjointCLE L).symm.continuous).const_smul _).aestronglyMeasurable
  rw [eLpNorm_congr_norm_ae hm1 hm2 (Filter.Eventually.of_forall hnorm), eLpNorm_const_smul,
    Measure.eLpNorm_comp_continuousLinearEquiv, det_adjointCLE_symm_eq, inv_inv,
    eNorm_eq_ofReal (by positivity), mul_assoc]

/-- Exact invariance of `HypersurfaceDecouplingBound` under invertible frequency-space affine
transformations `L ξ + b`. -/
theorem hypersurfaceDecouplingBound_freqAffine {ι : Type*} {n : ℕ} {𝓣 : Finset ι}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {p q C : ℝ} (hq : 0 < q)
    (hb : HypersurfaceDecouplingBound 𝓣 (fun c ↦ sepSchFreqAff L b (f c)) p q C) :
    HypersurfaceDecouplingBound 𝓣 f p q C := by
  have hdet_pos : 0 < |LinearMap.det L.toLinearMap| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  let c₀ : ℝ≥0∞ :=
    ENNReal.ofReal (|LinearMap.det L.toLinearMap|⁻¹) *
      ENNReal.ofReal |LinearMap.det L.toLinearMap| ^ (1 / ENNReal.ofReal p).toReal
  have hc₀_pos : c₀ ≠ 0 := by
    refine mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hdet_pos)).ne' ?_
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hdet_pos) ENNReal.ofReal_ne_top).ne'
  have hc₀_top : c₀ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
  rw [hypersurfaceDecouplingBound_iff] at hb ⊢
  have hlhs : eLpNorm (∑ c ∈ 𝓣, (sepSchFreqAff L b (f c) : _ → ℂ))
        (ENNReal.ofReal p) volume =
      c₀ * eLpNorm (∑ c ∈ 𝓣, (f c : _ → ℂ)) (ENNReal.ofReal p) volume := by
    have hsum1 : (∑ c ∈ 𝓣, (sepSchFreqAff L b (f c) : _ → ℂ)) =
        (sepSchFreqAff L b (∑ c ∈ 𝓣, f c) : _ → ℂ) := by
      rw [map_sum]; ext x; simp
    have hsum2 : (∑ c ∈ 𝓣, (f c : _ → ℂ)) = ((∑ c ∈ 𝓣, f c : 𝓢(_, ℂ)) : _ → ℂ) := by
      ext x; simp
    rw [hsum1, hsum2, eLpNorm_sepSchFreqAff]
  have hrhs : (∑ c ∈ 𝓣, eLpNorm (sepSchFreqAff L b (f c) : _ → ℂ)
          (ENNReal.ofReal p) volume ^ q) ^ (1 / q) =
      c₀ * (∑ c ∈ 𝓣, eLpNorm (f c : _ → ℂ) (ENNReal.ofReal p) volume ^ q) ^ (1 / q) := by
    have hterm : ∀ c ∈ 𝓣, eLpNorm (sepSchFreqAff L b (f c) : _ → ℂ)
          (ENNReal.ofReal p) volume ^ q =
        c₀ ^ q * eLpNorm (f c : _ → ℂ) (ENNReal.ofReal p) volume ^ q := fun c _ ↦ by
      rw [eLpNorm_sepSchFreqAff, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  rw [hlhs, hrhs, mul_left_comm] at hb
  exact (ENNReal.mul_le_mul_iff_right hc₀_pos hc₀_top).mp hb

end AffineInvariance

/-! ### Section 2: Schwartz Fourier Multipliers and Young's Convolution Inequality -/

section SchwartzMultipliers

/-- Schwartz Fourier multiplier `P_m f = 𝓕⁻ (m · 𝓕 f) = (𝓕⁻ m) ⋆ f`. -/
@[expose] noncomputable def schwartzFreqMult {n : ℕ}
    (m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.convolution (.mul ℂ ℂ) (𝓕⁻ m)

/-- Fourier transform of the multiplier `schwartzFreqMult m f` is the pointwise product
`m * 𝓕 f`. -/
@[simp]
lemma fourier_schwartzFreqMult_apply {n : ℕ}
    (m f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    (𝓕 (schwartzFreqMult m f) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ = m ξ * 𝓕 f ξ := by
  rw [schwartzFreqMult, SchwartzMap.fourier_convolution, FourierTransform.fourier_fourierInv_eq]
  rfl

/-- Convolution representation of the Schwartz Fourier multiplier `schwartzFreqMult m f`. -/
lemma schwartzFreqMult_apply {n : ℕ}
    (m f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    schwartzFreqMult m f x = ∫ y, (𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y) * f y := by
  rw [schwartzFreqMult, SchwartzMap.convolution_apply, convolution]
  simpa only [ContinuousLinearMap.mul_apply', sub_sub_cancel] using
    (integral_sub_left_eq_self
      (fun t ↦ (𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) t * f (x - t)) volume x).symm

/-- If `m = 1` on `tsupport (𝓕 f)`, then `schwartzFreqMult m f = f`. -/
lemma schwartzFreqMult_eq_self_of_eq_one_on_tsupport {n : ℕ}
    {m f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hm : ∀ ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)), m ξ = 1) :
    schwartzFreqMult m f = f := by
  have hF : (𝓕 (schwartzFreqMult m f) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) = 𝓕 f := by
    ext ξ
    rw [fourier_schwartzFreqMult_apply]
    by_cases hξ : (𝓕 f : 𝓢(_, ℂ)) ξ = 0
    · simp [hξ]
    · have hmem : ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
        subset_tsupport _ (by rwa [← SchwartzMap.fourier_coe])
      rw [hm ξ hmem, one_mul]
  have hinv := congr_arg
    (𝓕⁻ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) hF
  simpa only [FourierTransform.fourierInv_fourier_eq] using hinv

/-- Topological Fourier support of `schwartzFreqMult m f` lies in `tsupport m ∩ tsupport (𝓕 f)`. -/
lemma tsupport_fourier_schwartzFreqMult_subset {n : ℕ}
    (m f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    tsupport (𝓕 (schwartzFreqMult m f : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆
      tsupport (m : EuclideanSpace ℝ (Fin n) → ℂ) ∩
        tsupport (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) := by
  have heq : 𝓕 (schwartzFreqMult m f : EuclideanSpace ℝ (Fin n) → ℂ) =
      (m : EuclideanSpace ℝ (Fin n) → ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
    ext ξ
    rw [Pi.mul_apply, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
    exact fourier_schwartzFreqMult_apply m f ξ
  rw [heq]
  exact Set.subset_inter tsupport_mul_subset_left tsupport_mul_subset_right

/-- Young's convolution inequality for an $L^1$ kernel `K` across $1 \le p \le \infty$, deduced
from `TauCeti.eLpNorm_lintegral_mul_le`. -/
theorem eLpNorm_conv_le_of_integrable {n : ℕ}
    {K g : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Integrable K volume)
    (hg : AEStronglyMeasurable g volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, K (x - y) * g y) p volume ≤
      ENNReal.ofReal (∫ z, ‖K z‖) * eLpNorm g p volume := by
  let A : ℝ≥0∞ := ENNReal.ofReal (∫ z, ‖K z‖)
  have hA_eq : ∫⁻ z, ‖K z‖ₑ = A := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hK]
  have hKsub : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ K (p.1 - p.2))
      (volume.prod volume) :=
    (hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).comp_measurePreserving
      (measurePreserving_sub_prod volume volume)
  have hk_meas : AEMeasurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦ ‖K (x - y)‖ₑ)
      (volume.prod volume) := hKsub.eNorm
  have hconv_meas : AEStronglyMeasurable (fun x ↦ ∫ y, K (x - y) * g y) volume :=
    (hKsub.mul
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).integral_prod_right'
  have hrow : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∫⁻ y, ‖K (x - y)‖ₑ ≤ A := Filter.Eventually.of_forall fun x ↦ by
    rw [lintegral_sub_left_eq_self (fun z ↦ ‖K z‖ₑ) x, hA_eq]
  have hcol : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∫⁻ x, ‖K (x - y)‖ₑ ≤ A := Filter.Eventually.of_forall fun y ↦ by
    rw [lintegral_sub_right_eq_self (fun z ↦ ‖K z‖ₑ) y, hA_eq]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖∫ y, K (x - y) * g y‖ₑ ≤ ∫⁻ y, ‖K (x - y)‖ₑ * ‖g y‖ₑ := fun x ↦
    (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp [eNorm_mul])
  have hschur := TauCeti.eLpNorm_lintegral_mul_le hk_meas hg.eNorm hp hrow hcol
  have hA_pow : A ^ (1 - p.toReal⁻¹) * A ^ p.toReal⁻¹ = A := by
    have hnn : 0 ≤ 1 - p.toReal⁻¹ := by
      rcases eq_or_ne p ⊤ with rfl | htop
      · simp
      · have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
    rw [← ENNReal.rpow_add_of_nonneg _ _ hnn (inv_nonneg.mpr ENNReal.toReal_nonneg),
      sub_add_cancel, ENNReal.rpow_one]
  calc eLpNorm (fun x ↦ ∫ y, K (x - y) * g y) p volume
      ≤ eLpNorm (fun x ↦ ∫⁻ y, ‖K (x - y)‖ₑ * ‖g y‖ₑ) p volume :=
        eLpNorm_mono_eNorm hconv_meas fun x ↦ by simpa only [eNorm_eq_self] using hpt x
    _ ≤ A ^ (1 - p.toReal⁻¹) * A ^ p.toReal⁻¹ * eLpNorm (fun y ↦ ‖g y‖ₑ) p volume := hschur
    _ = A * eLpNorm g p volume := by rw [hA_pow, eLpNorm_eNorm g hg]

/-- $L^p$ boundedness of a Schwartz Fourier multiplier for $1 \le p \le \infty$. -/
theorem eLpNorm_schwartzFreqMult_le {n : ℕ}
    (m f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (schwartzFreqMult m f : EuclideanSpace ℝ (Fin n) → ℂ) p volume ≤
      ENNReal.ofReal (∫ z, ‖(𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖) *
        eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
  have heq : (schwartzFreqMult m f : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x ↦ ∫ y, (𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y) * f y :=
    funext (schwartzFreqMult_apply m f)
  rw [heq]
  exact eLpNorm_conv_le_of_integrable (𝓕⁻ m).integrable f.continuous.aestronglyMeasurable hp

/-- Affine invariance of the $L^1$ kernel norm $\int \lVert \mathcal{F}^{-1} m \rVert$. -/
theorem integral_norm_fourierInv_schwartzAffine {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ z, ‖(𝓕⁻ (schwartzAffine L b m) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖ =
      ∫ z, ‖(𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖ := by
  have hdet_pos : 0 < |LinearMap.det L.toLinearMap| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hpt : ∀ z, ‖(𝓕⁻ (schwartzAffine L b m) : 𝓢(_, ℂ)) z‖ =
      |LinearMap.det L.toLinearMap|⁻¹ * ‖(𝓕⁻ m : 𝓢(_, ℂ)) ((adjointCLE L).symm z)‖ := fun z ↦ by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
    change ‖𝓕⁻ (fun ξ ↦ (m : _ → ℂ) (L ξ + b)) z‖ = _
    rw [fourierInv_affine_apply L b (m : _ → ℂ) z, norm_smul, Circle.norm_smul,
      Real.norm_eq_abs, abs_inv, abs_abs]
  simp_rw [hpt, integral_const_mul]
  let e := (adjointCLE L).symm
  have hcov := integral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    e.toHomeomorph.toMeasurableEquiv (fun u ↦ ‖(𝓕⁻ m : 𝓢(_, ℂ)) u‖)
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  rw [← hcov, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
    det_adjointCLE_symm_eq, inv_inv, ← mul_assoc, inv_mul_cancel₀ hdet_pos.ne', one_mul]

end SchwartzMultipliers

/-! ### Section 3: Standard Smooth Cube Cutoffs and Affine Cube Cutoffs -/

section CubeCutoffs

/-- 1D smooth bump on `ℝ` equal to `1` on `[-1/2, 1/2]` and supported in `[-3/4, 3/4]`. -/
@[expose] noncomputable def std1DBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The tensor product of `n` copies of `std1DBump` has compact support in `ℝⁿ`. -/
lemma stdCubeCutoff_hasCompactSupport (n : ℕ) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∏ i : Fin n, ((std1DBump (x i) : ℝ) : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n)).of_isClosed_subset
      (isClosed_hypersurfaceCube 0 (3 / 2)) fun x hx ↦ ?_) ?_
  · rw [Metric.mem_closedBall, dist_zero_right]
    refine nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg n) ?_
    rw [← sq, Real.mul_self_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hi : |x i| ≤ 3 / 4 := by
              simpa [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] using hx i
            rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x i)]
      _ = (n : ℝ) := by simp
  · intro x hx i
    rw [Function.mem_support] at hx
    have hi_ne : (std1DBump (x i) : ℝ) ≠ 0 := by
      intro h0
      exact hx (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
    have hlt : ‖x i‖ < 3 / 4 := by
      simpa [std1DBump, Metric.mem_ball] using
        std1DBump.support_eq.subset (Function.mem_support.mpr hi_ne)
    simpa [Real.norm_eq_abs, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] using hlt.le

/-- The tensor product of `n` copies of `std1DBump` is $C^\infty$-smooth on `ℝⁿ`. -/
lemma stdCubeCutoff_contDiff (n : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∏ i : Fin n, ((std1DBump (x i) : ℝ) : ℂ)) :=
  contDiff_prod fun i _ ↦
    Complex.ofRealCLM.contDiff.comp
      ((std1DBump.contDiff (n := (⊤ : ℕ∞))).comp
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff)

/-- Standard smooth tensor-product cube cutoff on `ℝⁿ`, equal to `1` on `[-1/2, 1/2]ⁿ` and
supported inside `[-3/4, 3/4]ⁿ`. -/
@[expose] noncomputable def stdCubeCutoff (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (stdCubeCutoff_hasCompactSupport n).toSchwartzMap (stdCubeCutoff_contDiff n)

/-- Pointwise evaluation formula for `stdCubeCutoff n`. -/
@[simp]
lemma stdCubeCutoff_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    stdCubeCutoff n x = ∏ i : Fin n, ((std1DBump (x i) : ℝ) : ℂ) := rfl

/-- `stdCubeCutoff n` equals `1` on the unit cube `hypersurfaceCube 0 1`. -/
lemma stdCubeCutoff_eq_one_of_mem {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ hypersurfaceCube 0 1) : stdCubeCutoff n x = 1 := by
  rw [stdCubeCutoff_apply]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hi : x i ∈ Metric.closedBall (0 : ℝ) std1DBump.rIn := by
    simpa [std1DBump, Metric.mem_closedBall, Real.norm_eq_abs] using hx i
  rw [std1DBump.one_of_mem_closedBall hi, Complex.ofReal_one]

/-- Topological support of `stdCubeCutoff n` is contained in `hypersurfaceCube 0 (3 / 2)`. -/
lemma tsupport_stdCubeCutoff_subset (n : ℕ) :
    tsupport (stdCubeCutoff n : EuclideanSpace ℝ (Fin n) → ℂ) ⊆ hypersurfaceCube 0 (3 / 2) := by
  refine closure_minimal (fun x hx i ↦ ?_) (isClosed_hypersurfaceCube 0 (3 / 2))
  rw [Function.mem_support, stdCubeCutoff_apply] at hx
  have hi_ne : (std1DBump (x i) : ℝ) ≠ 0 := fun h0 ↦
    hx (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
  have hlt : ‖x i‖ < 3 / 4 := by
    simpa [std1DBump, Metric.mem_ball] using
      std1DBump.support_eq.subset (Function.mem_support.mpr hi_ne)
  simpa [Real.norm_eq_abs, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] using hlt.le

/-- Universal dimensional $L^1$ kernel norm $\int_{\mathbb{R}^n} \lVert \mathcal{F}^{-1}
\chi_{\mathrm{std}} \rVert$ of `stdCubeCutoff n`. -/
@[expose] noncomputable def cubeCutoffL1Norm (n : ℕ) : ℝ :=
  ∫ z, ‖(𝓕⁻ (stdCubeCutoff n) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖

/-- The universal $L^1$ kernel norm `cubeCutoffL1Norm n` is strictly positive. -/
lemma cubeCutoffL1Norm_pos (n : ℕ) : 0 < cubeCutoffL1Norm n := by
  have hcont : Continuous (fun z ↦ ‖(𝓕⁻ (stdCubeCutoff n) : 𝓢(_, ℂ)) z‖) :=
    (𝓕⁻ (stdCubeCutoff n)).continuous.norm
  have hint : Integrable (fun z ↦ ‖(𝓕⁻ (stdCubeCutoff n) : 𝓢(_, ℂ)) z‖) volume :=
    (𝓕⁻ (stdCubeCutoff n)).integrable.norm
  have hne : ∃ z, ‖(𝓕⁻ (stdCubeCutoff n) : 𝓢(_, ℂ)) z‖ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (𝓕⁻ (stdCubeCutoff n) : 𝓢(_, ℂ)) = 0 := by
      ext z; exact norm_eq_zero.mp (hall z)
    have h1 : stdCubeCutoff n 0 = 0 := by
      have hf0 : stdCubeCutoff n = 0 := by
        have hF := congr_arg
          (𝓕 : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) h0
        have hFz : (𝓕 (0 : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))) = 0 := by
          ext z; rw [SchwartzMap.fourier_coe]; simp [Real.fourier_eq]
        simpa only [FourierTransform.fourier_fourierInv_eq, hFz] using hF
      rw [hf0]; rfl
    have h2 : stdCubeCutoff n 0 = 1 :=
      stdCubeCutoff_eq_one_of_mem (by intro i; simp)
    exact one_ne_zero (h2.symm.trans h1)
  obtain ⟨z, hz⟩ := hne
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint (fun _ ↦ norm_nonneg _) hz

/-- Smooth cutoff equal to `1` on `L⁻¹(Q(0, 1) - b)` and supported in `L⁻¹(Q(0, 3/2) - b)`. -/
@[expose] noncomputable def affineCubeCutoff {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzAffine L b (stdCubeCutoff n)

/-- Pointwise evaluation formula for `affineCubeCutoff L b`. -/
@[simp]
lemma affineCubeCutoff_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b x : EuclideanSpace ℝ (Fin n)) :
    affineCubeCutoff L b x = stdCubeCutoff n (L x + b) := rfl

/-- `affineCubeCutoff L b` equals `1` whenever `L x + b ∈ hypersurfaceCube 0 1`. -/
lemma affineCubeCutoff_eq_one {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b x : EuclideanSpace ℝ (Fin n)) (hx : L x + b ∈ hypersurfaceCube 0 1) :
    affineCubeCutoff L b x = 1 :=
  stdCubeCutoff_eq_one_of_mem hx

/-- The $L^1$ norm of `𝓕⁻ (affineCubeCutoff L b)` equals the universal constant
`cubeCutoffL1Norm n`. -/
lemma integral_norm_fourierInv_affineCubeCutoff {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) :
    ∫ z, ‖(𝓕⁻ (affineCubeCutoff L b) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖ =
      cubeCutoffL1Norm n :=
  integral_norm_fourierInv_schwartzAffine L b (stdCubeCutoff n)

/-- Axis-parallel cube cutoff equal to `1` on `Q(c, r)` and supported in `Q(c, (3/2) r)`. -/
@[expose] noncomputable def cubeCutoff {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  affineCubeCutoff (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
    (-(r⁻¹ • c))

/-- Pointwise evaluation formula for the axis-parallel cutoff `cubeCutoff c hr`. -/
lemma cubeCutoff_apply {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    cubeCutoff c hr x = stdCubeCutoff n (r⁻¹ • (x - c)) := by
  simp only [cubeCutoff, affineCubeCutoff_apply, ContinuousLinearEquiv.smulLeft_apply_apply,
    Units.smul_def, Units.val_mk0, sub_eq_add_neg, smul_add, smul_neg]

/-- `cubeCutoff c hr` equals `1` on the cube `hypersurfaceCube c r`. -/
lemma cubeCutoff_eq_one_of_mem {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ hypersurfaceCube c r) : cubeCutoff c hr x = 1 := by
  rw [cubeCutoff_apply]
  refine stdCubeCutoff_eq_one_of_mem fun i ↦ ?_
  have hi : |x i - c i| ≤ r / 2 := hx i
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    WithLp.ofLp_zero, Pi.zero_apply, sub_zero, abs_mul, abs_inv, abs_of_pos hr]
  rw [inv_mul_le_iff₀ hr]; linarith

/-- Topological support of `cubeCutoff c hr` is contained in
`hypersurfaceCube c ((3 / 2) * r)`. -/
lemma tsupport_cubeCutoff_subset {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    tsupport (cubeCutoff c hr : EuclideanSpace ℝ (Fin n) → ℂ) ⊆
      hypersurfaceCube c ((3 / 2) * r) := by
  refine closure_minimal (fun x hx i ↦ ?_) (isClosed_hypersurfaceCube c ((3 / 2) * r))
  rw [Function.mem_support, cubeCutoff_apply] at hx
  have hmem := tsupport_stdCubeCutoff_subset n (subset_tsupport _ hx) i
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    WithLp.ofLp_zero, Pi.zero_apply, sub_zero, abs_mul, abs_inv, abs_of_pos hr] at hmem
  rw [inv_mul_le_iff₀ hr] at hmem
  linarith

/-- The $L^1$ norm of `𝓕⁻ (cubeCutoff c hr)` equals the universal constant
`cubeCutoffL1Norm n`. -/
lemma integral_norm_fourierInv_cubeCutoff {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    ∫ z, ‖(𝓕⁻ (cubeCutoff c hr) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖ =
      cubeCutoffL1Norm n :=
  integral_norm_fourierInv_affineCubeCutoff _ _

end CubeCutoffs

/-! ### Section 4: Spatial Localizing Bumps, Schwartz Multiplication, and Reproducing Kernels -/

section LocalizingBumpAndKernel

variable {d : ℕ}

/-- Fixed Schwartz function `η ∈ 𝓢(ℝ^d, ℂ)` with `tsupport (𝓕 η) ⊆ ball 0 1` and
`1 ≤ ‖η z‖` on `closedBall 0 1`. -/
@[expose] noncomputable def unitLocBump (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  have hΦ := (bourgainDemeterExistsFreqEnvelope d zero_lt_one).choose_spec
  𝓕⁻ (hΦ.hasCompactSupport.toSchwartzMap hΦ.contDiff)

/-- Frequency support of `unitLocBump d` is contained in the open unit ball `ball 0 1`. -/
lemma tsupport_fourier_unitLocBump (d : ℕ) :
    tsupport (𝓕 (unitLocBump d : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ Metric.ball 0 1 := by
  let hΦ := (bourgainDemeterExistsFreqEnvelope d zero_lt_one).choose_spec
  have heq : 𝓕 (unitLocBump d : EuclideanSpace ℝ (Fin d) → ℂ) =
      (bourgainDemeterExistsFreqEnvelope d zero_lt_one).choose := by
    rw [← SchwartzMap.fourier_coe]
    change ⇑(𝓕 (𝓕⁻ (hΦ.hasCompactSupport.toSchwartzMap hΦ.contDiff) :
      𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) = _
    rw [FourierTransform.fourier_fourierInv_eq]
    ext ξ; exact hΦ.hasCompactSupport.toSchwartzMap_toFun hΦ.contDiff ξ
  rw [heq]
  exact hΦ.tsupport_subset_ball

/-- Lower bound `1 ≤ ‖unitLocBump d z‖` on the closed unit ball `‖z‖ ≤ 1`. -/
lemma one_le_norm_unitLocBump {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ 1) :
    1 ≤ ‖unitLocBump d z‖ := by
  let hΦ := (bourgainDemeterExistsFreqEnvelope d zero_lt_one).choose_spec
  have hmem : z ∈ unitFreqCube d := by
    rw [mem_unitFreqCube_iff_abs_le]
    intro i
    exact (PiLp.norm_apply_le z i).trans hz
  have heq : unitLocBump d z = 𝓕⁻ (bourgainDemeterExistsFreqEnvelope d zero_lt_one).choose z := by
    change ⇑(𝓕⁻ (hΦ.hasCompactSupport.toSchwartzMap hΦ.contDiff) :
      𝓢(EuclideanSpace ℝ (Fin d), ℂ)) z = _
    rw [SchwartzMap.fourierInv_coe]
    have hcoe : ⇑(hΦ.hasCompactSupport.toSchwartzMap hΦ.contDiff) =
        (bourgainDemeterExistsFreqEnvelope d zero_lt_one).choose :=
      funext (hΦ.hasCompactSupport.toSchwartzMap_toFun hΦ.contDiff)
    rw [hcoe]
  rw [heq]
  exact hΦ.one_le_norm_fourierInv z hmem

/-- Rapid polynomial decay bound `‖unitLocBump d z‖ ≤ C * (1 + ‖z‖) ^ (-N)` for any order `N`. -/
lemma exists_norm_unitLocBump_le (d N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : EuclideanSpace ℝ (Fin d),
      ‖unitLocBump d z‖ ≤ C * (1 + ‖z‖) ^ (-(N : ℝ)) := by
  let M : ℝ := 2 ^ N * (Finset.Iic (N, 0)).sup
    (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) (unitLocBump d)
  refine ⟨M + 1, by positivity, fun z ↦ ?_⟩
  have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0))
    le_rfl le_rfl (unitLocBump d) z
  rw [norm_iteratedFDeriv_zero] at hsem
  have hpos : 0 < (1 + ‖z‖) ^ N := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

/-- Spatial localizing bump at center `y` and scale `R > 0`:
`(locBump R hR y) x = unitLocBump d (R⁻¹ • (x - y))`. -/
@[expose] noncomputable def locBump {R : ℝ} (hR : 0 < R) (y : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ R⁻¹ • (x - y)
  have hg_temp : g.HasTemperateGrowth := by
    have heq : g = fun x ↦ R⁻¹ • x + (-(R⁻¹ • y)) := by ext x; simp [g, sub_eq_add_neg]
    rw [heq]
    exact ((R⁻¹ • ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin d))).hasTemperateGrowth).add (Function.HasTemperateGrowth.const _)
  have hg_anti : AntilipschitzWith (Real.toNNReal R) g := by
    refine AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ ?_
    simp only [Real.coe_toNNReal R hR.le, dist_eq_norm, g, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  SchwartzMap.compCLMOfAntilipschitz ℂ hg_temp hg_anti (unitLocBump d)

/-- Pointwise evaluation of the scaled localizing bump `locBump hR y`. -/
@[simp]
lemma locBump_apply {R : ℝ} (hR : 0 < R) (y x : EuclideanSpace ℝ (Fin d)) :
    locBump hR y x = unitLocBump d (R⁻¹ • (x - y)) := rfl

/-- Lower bound `1 ≤ ‖locBump hR y x‖` on the closed ball `‖x - y‖ ≤ R`. -/
lemma one_le_norm_locBump {R : ℝ} (hR : 0 < R) {y x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x - y‖ ≤ R) :
    1 ≤ ‖locBump hR y x‖ := by
  rw [locBump_apply]
  refine one_le_norm_unitLocBump ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
  exact (div_le_one hR).mpr hx

/-- Uniform polynomial decay bound `‖locBump hR y x‖ ≤ C * (1 + ‖x - y‖ / R) ^ (-N)`. -/
lemma exists_norm_locBump_le (d N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ} (hR : 0 < R) (y x : EuclideanSpace ℝ (Fin d)),
      ‖locBump hR y x‖ ≤ C * (1 + ‖x - y‖ / R) ^ (-(N : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_unitLocBump_le d N
  refine ⟨C, hC0, fun {R} hR y x ↦ ?_⟩
  simpa [locBump_apply, norm_smul, abs_of_pos hR, div_eq_inv_mul] using
    hC (R⁻¹ • (x - y))

/-- Frequency support of `locBump hR y` is contained in `closedBall 0 R⁻¹`. -/
lemma tsupport_fourier_locBump {R : ℝ} (hR : 0 < R) (y : EuclideanSpace ℝ (Fin d)) :
    tsupport (𝓕 (locBump hR y : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ Metric.closedBall 0 R⁻¹ := by
  have hF : ∀ ξ : EuclideanSpace ℝ (Fin d),
      𝓕 (locBump hR y : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
        𝐞 (-⟪y, ξ⟫) • (|(R⁻¹) ^ d|⁻¹ •
          𝓕 (unitLocBump d : EuclideanSpace ℝ (Fin d) → ℂ) (R • ξ)) := by
    intro ξ
    have htr : 𝓕 (locBump hR y : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
        𝐞 (-⟪y, ξ⟫) • 𝓕 (fun u ↦ unitLocBump d (R⁻¹ • u)) ξ := by
      simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
      rw [← integral_sub_right_eq_self (fun x ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) * locBump hR y x) (-y)]
      congr 1 with u
      simp only [locBump_apply, sub_neg_eq_add, add_sub_cancel_right]
      rw [← mul_assoc]
      congr 1
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left, neg_add, add_comm]
    rw [htr, TauCeti.fourier_comp_smul, finrank_euclideanSpace_fin, inv_inv]
  refine closure_minimal (fun ξ hξ ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support, hF] at hξ
  have hne : 𝓕 (unitLocBump d : EuclideanSpace ℝ (Fin d) → ℂ) (R • ξ) ≠ 0 := by
    intro h0; apply hξ; simp [h0]
  have hmem := tsupport_fourier_unitLocBump d (subset_tsupport _ hne)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at hmem
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ((lt_div_iff₀' hR).mpr (by simpa using hmem)).le.trans_eq (one_div R)

/-- Pointwise product of two Schwartz functions as a Schwartz function. -/
@[expose] noncomputable def schwartzMul (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (f : EuclideanSpace ℝ (Fin d) → ℂ) g

/-- Pointwise evaluation of the Schwartz product `schwartzMul f g`. -/
@[simp]
lemma schwartzMul_apply (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    schwartzMul f g x = f x * g x := by
  rw [schwartzMul, SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth]
  rfl

/-- Fourier transform of the pointwise product `schwartzMul f g` is the convolution `𝓕 f ⋆ 𝓕 g`. -/
lemma fourier_schwartzMul (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (schwartzMul f g : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      ((𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ))) ξ := by
  let F : EuclideanSpace ℝ (Fin d) → ℂ := 𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)
  let G : EuclideanSpace ℝ (Fin d) → ℂ := 𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ)
  have hF_eq : F = ⇑(𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := (SchwartzMap.fourier_coe f).symm
  have hG_eq : G = ⇑(𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := (SchwartzMap.fourier_coe g).symm
  have hF_int : Integrable F volume :=
    hF_eq ▸ (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)).integrable
  have hG_int : Integrable G volume :=
    hG_eq ▸ (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)).integrable
  have hFG_int : Integrable (F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) volume :=
    memLp_one_iff_integrable.mp <|
      hF_int.memLp_convolution (ContinuousLinearMap.mul ℂ ℂ)
        (memLp_one_iff_integrable.mpr hG_int) le_rfl
  have hFG_cont : Continuous (F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) := by
    obtain ⟨C, _, hC⟩ := (𝓕 g).decay 0 0
    have hGbdd : ∀ u, ‖G u‖ ≤ C := fun u ↦ by
      have hu := hC u
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, ← hG_eq] at hu
      exact hu
    rw [continuous_iff_continuousAt]
    intro ξ₀
    refine continuousAt_of_dominated (bound := fun t ↦ C * ‖F t‖) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun ξ' ↦
        (hF_int.aestronglyMeasurable.mul
          (((hG_eq ▸ (𝓕 g).continuous).comp (continuous_const.sub
            continuous_id)).aestronglyMeasurable))
    · exact Filter.Eventually.of_forall fun ξ' ↦ Filter.Eventually.of_forall fun t ↦ by
        simp only [ContinuousLinearMap.mul_apply', norm_mul]
        nlinarith [norm_nonneg (F t), hGbdd (ξ' - t)]
    · exact hF_int.norm.const_mul C
    · exact Filter.Eventually.of_forall fun t ↦
        (continuous_const.mul ((hG_eq ▸ (𝓕 g).continuous).comp
          (continuous_id.sub continuous_const))).continuousAt
  have hinv : 𝓕⁻ (F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) =
      (schwartzMul f g : EuclideanSpace ℝ (Fin d) → ℂ) := by
    ext x
    rw [Real.fourierInv_mul_convolution_eq hF_int hG_int x, schwartzMul_apply]
    have h1 : 𝓕⁻ F x = f x := by
      rw [hF_eq, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
    have h2 : 𝓕⁻ G x = g x := by
      rw [hG_eq, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
    rw [h1, h2]
  have hinv_int : Integrable (𝓕⁻ (F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G)) volume := by
    rw [hinv]; exact (schwartzMul f g).integrable
  have hFG_F_int : Integrable (𝓕 (F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G)) volume := by
    have hneg : 𝓕 (F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) =
        fun x ↦ 𝓕⁻ (F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) (-x) := by
      ext x
      simp only [Real.fourier_eq, Real.fourierInv_eq, inner_neg_right]
    rw [hneg]
    exact hinv_int.comp_neg
  have key := hFG_int.fourier_fourierInv_eq hFG_F_int hFG_cont.continuousAt (v := ξ)
  simpa [hinv] using key

/-- Minkowski-sum frequency support bound for `schwartzMul f g` with `A` closed and `B` compact. -/
lemma tsupport_fourier_schwartzMul_subset (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : IsClosed A) (hB : IsCompact B)
    (hf : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ A)
    (hg : tsupport (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ B) :
    tsupport (𝓕 (schwartzMul f g : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ A + B := by
  refine closure_minimal ?_ (hA.add_right_of_isCompact hB)
  intro ξ hξ
  rw [Function.mem_support, fourier_schwartzMul] at hξ
  by_contra hnot
  apply hξ
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ A
  · have hsub : ξ - t ∉ B := fun hBmem ↦ hnot ⟨t, ht, ξ - t, hBmem, add_sub_cancel t ξ⟩
    have h0 : 𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) (ξ - t) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hsub (hg h))
    simp [h0]
  · have h0 : 𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hf h))
    simp [h0]

/-- Multiplying by `locBump hR y` enlarges the frequency support of `f` by at most `R⁻¹`. -/
lemma tsupport_fourier_locBump_mul_subset {R : ℝ} (hR : 0 < R)
    (y : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    tsupport (𝓕 (schwartzMul (locBump hR y) f : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆
      tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) + Metric.closedBall 0 R⁻¹ := by
  have hsub := tsupport_fourier_schwartzMul_subset f (locBump hR y)
    (isClosed_tsupport _) (isCompact_closedBall 0 R⁻¹) subset_rfl (tsupport_fourier_locBump hR y)
  have heq : schwartzMul (locBump hR y) f = schwartzMul f (locBump hR y) := by
    ext x; simp [mul_comm]
  rwa [heq]

/-- Fixed Schwartz reproducing kernel `Ψ₀ ∈ 𝓢(ℝ^d, ℂ)` with `𝓕 Ψ₀ = 1` on `closedBall 0 4`. -/
@[expose] noncomputable def unitReproducingKernel (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let χ := bourgainDemeterRadialBump d (by norm_num : (0 : ℝ) < 16)
  let Φ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ (χ ξ : ℂ)
  have hΦ_supp : HasCompactSupport Φ := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hΦ_sm : ContDiff ℝ ∞ Φ :=
    Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := (⊤ : ℕ∞)))
  𝓕⁻ (hΦ_supp.toSchwartzMap hΦ_sm)

/-- `𝓕 (unitReproducingKernel d)` equals `1` on the closed ball `‖ξ‖ ≤ 4`. -/
lemma fourier_unitReproducingKernel_eq_one {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 4) :
    𝓕 (unitReproducingKernel d : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 1 := by
  let χ := bourgainDemeterRadialBump d (by norm_num : (0 : ℝ) < 16)
  let Φ : EuclideanSpace ℝ (Fin d) → ℂ := fun w ↦ (χ w : ℂ)
  have hΦ_supp : HasCompactSupport Φ := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hΦ_sm : ContDiff ℝ ∞ Φ :=
    Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := (⊤ : ℕ∞)))
  have hF : 𝓕 (unitReproducingKernel d : EuclideanSpace ℝ (Fin d) → ℂ) ξ = Φ ξ := by
    rw [← SchwartzMap.fourier_coe]
    change (𝓕 (𝓕⁻ (hΦ_supp.toSchwartzMap hΦ_sm) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) ξ = Φ ξ
    rw [FourierTransform.fourier_fourierInv_eq]
    exact hΦ_supp.toSchwartzMap_toFun hΦ_sm ξ
  rw [hF]
  have hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) χ.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, bourgainDemeterRadialBump_rIn]
    linarith
  simp [Φ, χ.one_of_mem_closedBall hmem]

/-- Universal reproducing kernel inequality: if `tsupport (𝓕 f)` lies in the affine ellipsoid
`A '' closedBall 0 4 + {ξ₀}`, then for every `N`,
`‖f x‖^2 ≤ C(d, N) * |det(A†)| * ∫ z, (1 + ‖A† (x - z)‖)^(-N) * ‖f z‖^2 dz`. -/
theorem norm_sq_le_reproducing_kernel (d N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
      (ξ₀ : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      (∀ ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)), ‖A.symm (ξ - ξ₀)‖ ≤ 4) →
      ∀ x : EuclideanSpace ℝ (Fin d),
        ‖f x‖ ^ 2 ≤ C * |(cleAdjoint A).toLinearEquiv.toLinearMap.det| *
          ∫ z : EuclideanSpace ℝ (Fin d),
            (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2 := by
  let Ψ := unitReproducingKernel d
  let L1 : ℝ := ∫ u : EuclideanSpace ℝ (Fin d), ‖Ψ u‖
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ ↦ norm_nonneg _
  let M : ℝ := 2 ^ N * (Finset.Iic (N, 0)).sup
    (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) Ψ
  have hΨ_dec : ∀ u : EuclideanSpace ℝ (Fin d), ‖Ψ u‖ ≤ (M + 1) * (1 + ‖u‖) ^ (-(N : ℝ)) := by
    intro u
    have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0))
      le_rfl le_rfl Ψ u
    rw [norm_iteratedFDeriv_zero] at hsem
    have hpos : 0 < (1 + ‖u‖) ^ N := by positivity
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
    linarith
  refine ⟨(L1 + 1) * (M + 1), by positivity, fun A ξ₀ f hsupp x ↦ ?_⟩
  set J : ℝ := |(cleAdjoint A).toLinearEquiv.toLinearMap.det|
  have hJ_pos : 0 < J := abs_pos.mpr (cleAdjoint A).toLinearEquiv.isUnit_det'.ne_zero
  let K : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := (J : ℂ) • schwartzFreqAffine A ξ₀ Ψ
  have hK_eq : ∀ u, K u = (J : ℂ) * (𝐞 ⟪u, ξ₀⟫ • Ψ (cleAdjoint A u)) := fun u ↦ by
    simp [K, schwartzFreqAffine_apply]
  have hK_norm : ∀ u, ‖K u‖ = J * ‖Ψ (cleAdjoint A u)‖ := fun u ↦ by
    rw [hK_eq u, norm_mul, Complex.norm_real, Real.norm_of_nonneg hJ_pos.le, Circle.norm_smul]
  have hFK : ∀ ξ, 𝓕 (K : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      𝓕 (Ψ : EuclideanSpace ℝ (Fin d) → ℂ) (A.symm (ξ - ξ₀)) := by
    intro ξ
    have hsmul : 𝓕 (K : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
        (J : ℂ) * 𝓕 (schwartzFreqAffine A ξ₀ Ψ : EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
      simp only [Real.fourier_eq, Circle.smul_def, ← integral_const_mul]
      congr 1 with u
      simp only [K, smul_apply, smul_eq_mul]
      ring
    rw [hsmul, fourier_schwartzFreqAffine]
    simp only [Complex.real_smul]
    rw [← mul_assoc]
    have hJinv : (J : ℂ) * ((J⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hJ_pos.ne'
    change ((J : ℂ) * ((J⁻¹ : ℝ) : ℂ)) * _ = _
    rw [hJinv, one_mul]
  have hconv : f x = ((K : EuclideanSpace ℝ (Fin d) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (f : EuclideanSpace ℝ (Fin d) → ℂ)) x := by
    have hFprod : 𝓕 (K : EuclideanSpace ℝ (Fin d) → ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) =
        𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) := by
      ext ξ
      simp only [Pi.mul_apply, hFK]
      by_cases hξ : ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ))
      · rw [fourier_unitReproducingKernel_eq_one (hsupp ξ hξ), one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hξ]
    have hKF_int : Integrable ((K : EuclideanSpace ℝ (Fin d) → ℂ)
        ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : EuclideanSpace ℝ (Fin d) → ℂ)) volume :=
      memLp_one_iff_integrable.mp <|
        K.integrable.memLp_convolution (ContinuousLinearMap.mul ℂ ℂ)
          (memLp_one_iff_integrable.mpr f.integrable) le_rfl
    have hKF_cont : Continuous ((K : EuclideanSpace ℝ (Fin d) → ℂ)
        ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : EuclideanSpace ℝ (Fin d) → ℂ)) := by
      obtain ⟨C₀, _, hC₀⟩ := f.decay 0 0
      rw [continuous_iff_continuousAt]
      intro x₀
      refine continuousAt_of_dominated (bound := fun t ↦ C₀ * ‖K t‖) ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall fun x' ↦
          (K.continuous.mul
            (f.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x' ↦ Filter.Eventually.of_forall fun t ↦ by
          have ht := hC₀ (x' - t); rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at ht
          simp only [ContinuousLinearMap.mul_apply', norm_mul]
          nlinarith [norm_nonneg (K t)]
      · exact K.integrable.norm.const_mul C₀
      · exact Filter.Eventually.of_forall fun t ↦
          (continuous_const.mul
            (f.continuous.comp (continuous_id.sub continuous_const))).continuousAt
    have hF_conv : 𝓕 ((K : EuclideanSpace ℝ (Fin d) → ℂ)
        ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : EuclideanSpace ℝ (Fin d) → ℂ)) =
        𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) := by
      ext ξ
      rw [Real.fourier_mul_convolution_eq K.integrable f.integrable ξ]
      exact congrFun hFprod ξ
    have hF_int : Integrable (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable
    have h1 := congrFun (hKF_cont.fourierInv_fourier_eq hKF_int (hF_conv ▸ hF_int)) x
    have h2 := congrFun (f.continuous.fourierInv_fourier_eq f.integrable hF_int) x
    rw [hF_conv] at h1
    exact h2.symm.trans h1
  have hK_L1 : ∫ u : EuclideanSpace ℝ (Fin d), ‖K u‖ = L1 := by
    simp_rw [hK_norm, integral_const_mul]
    have hcov := integral_map_equiv (μ := volume) (cleAdjoint A).toHomeomorph.toMeasurableEquiv
      (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖Ψ v‖)
    simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (cleAdjoint A).toLinearEquiv.isUnit_det'.ne_zero
    simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
    rw [hmap, integral_smul_measure] at hcov
    simp only [abs_inv, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)),
      smul_eq_mul] at hcov
    rw [← hcov, ← mul_assoc, mul_inv_cancel₀ hJ_pos.ne', one_mul]
  have hnorm_le : ‖f x‖ ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖K (x - z)‖ * ‖f z‖ := by
    rw [hconv, convolution_eq_swap]
    refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_))
    simp
  have hK_shift_int : Integrable (fun z ↦ ‖K (x - z)‖) volume := by
    simpa using K.integrable.norm.comp_sub_left x
  have hK_shift_eq : ∫ z : EuclideanSpace ℝ (Fin d), ‖K (x - z)‖ = L1 := by
    rw [integral_sub_left_eq_self (fun u ↦ ‖K u‖) volume x, hK_L1]
  have hKf2_int : Integrable (fun z ↦ ‖K (x - z)‖ * ‖f z‖ ^ 2) volume := by
    obtain ⟨C₀, _, hC₀⟩ := f.decay 0 0
    refine (hK_shift_int.const_mul (C₀ ^ 2)).mono'
      (hK_shift_int.aestronglyMeasurable.mul (f.continuous.norm.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hz := hC₀ z; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hz
    rw [Real.norm_of_nonneg (by positivity), mul_comm (C₀ ^ 2)]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (f z)]) hz) (norm_nonneg _)
  have hCS : (∫ z : EuclideanSpace ℝ (Fin d), ‖K (x - z)‖ * ‖f z‖) ^ 2 ≤
      L1 * ∫ z : EuclideanSpace ℝ (Fin d), ‖K (x - z)‖ * ‖f z‖ ^ 2 := by
    have hmul : ∀ z, ‖K (x - z)‖ * ‖f z‖ =
        Real.sqrt ‖K (x - z)‖ * (Real.sqrt ‖K (x - z)‖ * ‖f z‖) := fun z ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    simp_rw [hmul]
    have hsqrt_m : AEStronglyMeasurable (fun z ↦ Real.sqrt ‖K (x - z)‖) volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hK_shift_int.aestronglyMeasurable
    have h1 : MemLp (fun z ↦ Real.sqrt ‖K (x - z)‖) (ENNReal.ofReal 2) volume := by
      rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq hsqrt_m]
      exact hK_shift_int.congr (Filter.Eventually.of_forall fun z ↦
        (Real.sq_sqrt (norm_nonneg _)).symm)
    have h2_m : AEStronglyMeasurable (fun z ↦ Real.sqrt ‖K (x - z)‖ * ‖f z‖) volume :=
      hsqrt_m.mul f.continuous.norm.aestronglyMeasurable
    have h2 : MemLp (fun z ↦ Real.sqrt ‖K (x - z)‖ * ‖f z‖) (ENNReal.ofReal 2) volume := by
      rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq h2_m]
      exact hKf2_int.congr (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [mul_pow, Real.sq_sqrt (norm_nonneg _)])
    have hi := _root_.MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) h1 h2
    have hsq1 : ∫ z, (Real.sqrt ‖K (x - z)‖) ^ (2 : ℝ) = L1 := by
      rw [← hK_shift_eq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [Real.rpow_two, Real.sq_sqrt (norm_nonneg _)])
    have hsq2 : ∫ z, (Real.sqrt ‖K (x - z)‖ * ‖f z‖) ^ (2 : ℝ) =
        ∫ z, ‖K (x - z)‖ * ‖f z‖ ^ 2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [Real.rpow_two, mul_pow, Real.sq_sqrt (norm_nonneg _)])
    rw [hsq1, hsq2] at hi
    have hnn : 0 ≤ ∫ z, Real.sqrt ‖K (x - z)‖ * (Real.sqrt ‖K (x - z)‖ * ‖f z‖) :=
      integral_nonneg fun z ↦ by positivity
    calc (∫ z, Real.sqrt ‖K (x - z)‖ * (Real.sqrt ‖K (x - z)‖ * ‖f z‖)) ^ 2
        ≤ (L1 ^ (1 / (2 : ℝ)) * (∫ z, ‖K (x - z)‖ * ‖f z‖ ^ 2) ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hnn hi 2
      _ = L1 * ∫ z, ‖K (x - z)‖ * ‖f z‖ ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL1_nn,
            ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun z ↦ by positivity)]
          norm_num
  have hwf_int : Integrable (fun z ↦ (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2)
      volume := by
    have hf2 : Integrable (fun z ↦ ‖f z‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq f.continuous.norm.aestronglyMeasurable).mp
        (f.memLp 2 two_ne_zero volume).norm
    refine hf2.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact ((Continuous.rpow (continuous_const.add
        ((cleAdjoint A).continuous.comp (continuous_const.sub continuous_id)).norm)
        continuous_const
        (fun z ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne')).mul
        (f.continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hle1 : (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg (cleAdjoint A (x - z))]))
      nlinarith [sq_nonneg ‖f z‖]
  calc ‖f x‖ ^ 2
      ≤ (∫ z, ‖K (x - z)‖ * ‖f z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ L1 * ∫ z, ‖K (x - z)‖ * ‖f z‖ ^ 2 := hCS
    _ ≤ (L1 + 1) * ∫ z, (J * ((M + 1) * (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)))) *
          ‖f z‖ ^ 2 := by
        refine mul_le_mul (by linarith) ?_ (integral_nonneg fun _ ↦ by positivity) (by positivity)
        refine integral_mono hKf2_int ?_ fun z ↦ ?_
        · have heq : (fun z ↦ (J * ((M + 1) * (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)))) *
              ‖f z‖ ^ 2) = fun z ↦ (J * (M + 1)) *
                ((1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2) := by
            ext z; ring
          rw [heq]; exact hwf_int.const_mul _
        · rw [hK_norm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hΨ_dec _) hJ_pos.le) (sq_nonneg _)
    _ = (L1 + 1) * (M + 1) * J *
          ∫ z, (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2 := by
        have heq : (fun z ↦ (J * ((M + 1) * (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)))) *
            ‖f z‖ ^ 2) = fun z ↦ (J * (M + 1)) *
              ((1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2) := by
          ext z; ring
        rw [heq, integral_const_mul]; ring

end LocalizingBumpAndKernel

end PaperLib.MeasureTheory
