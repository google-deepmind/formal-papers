module

public import PaperLib.Geometry.Finsler.VolumeDensity
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Minkowski Indicatrices, Cartan Tensors, Finsler Sprays, Distortion, and Parallel Transport

Coordinate-free and Euclidean-coordinate theory of Minkowski indicatrices, linear equivalence,
conformal, angular, and Cartan tensors, Cartan $1$-forms, Finsler sprays, nonlinear and Berwald
connections, Berwald curvature, horizontal/vertical tangent splitting with almost complex structure,
Shen's distortion and $S$-curvature, and nonlinear parallel transport.

## Main declarations

- **Indicatrix & linear equivalence**: `indicatrix`, `mem_indicatrix`,
  `IsMinkowskiNorm.indicatrix_subset_compl_zero`, `IsMinkowskiNorm.smul_inv_mem_indicatrix`,
  `IsMinkowskiNorm.indicatrix_eq_sphere_of_norm`, `indicatrix_norm`, `MinkowskiEquiv`,
  `MinkowskiEquiv.refl`, `MinkowskiEquiv.symm`, `MinkowskiEquiv.trans`,
  `minkowskiEquiv_iff_exists_linearEquiv_image_indicatrix`.
- **Conformal, angular, and Cartan tensors & Cartan $1$-form**: `conformalTensor`, `angularTensor`,
  `cartanTensor`, `scaledCartanTensor`, `cartanOneForm`, total symmetry and radial vanishing,
  positive homogeneity on `{0}ᶜ`, Jacobi trace formula
  (`IsMinkowskiNorm.cartanOneForm_apply_eq_trace`), and linear pullback invariance
  (`conformalTensor_comp_continuousLinearMap`, `angularTensor_comp_continuousLinearMap`,
  `cartanTensor_comp_continuousLinearMap`, `scaledCartanTensor_comp_continuousLinearMap`,
  `cartanOneForm_comp_continuousLinearEquiv`).
- **Spray, connections, curvature, and splitting**: `posDerivHalfSq`, `velDerivHalfSq`, `sprayRHS`,
  `sprayCoeff`, `nonlinearConn`, `berwaldConn`, `berwaldCurvature`, `meanBerwaldCurvature`,
  `horizLift`, `vertLift`, `almostComplex`, `almostComplex_comp_self`, `horizDeriv_halfSq_eq_zero`.
- **Distortion, $S$-curvature, and nonlinear parallel transport**: `distortion`,
  `IsMinkowskiNorm.distortion_eq_sub`, `IsMinkowskiNorm.distortion_smul_pos`,
  `IsMinkowskiNorm.fderiv_distortion_eq_cartanOneForm`, `sCurvature`,
  `IsSmoothFinslerMetricOn.sCurvature_smul_pos`, `IsNonlinearParallel`,
  `IsNonlinearParallel.smul_pos`, `IsNonlinearParallel.deriv_halfSq_eq_zero`,
  `IsNonlinearParallel.const_norm`.
- **Witnesses**: Euclidean vanishing (`cartanTensor_norm`, `scaledCartanTensor_norm`,
  `cartanOneForm_norm`, `sprayCoeff_euclidean`, `nonlinearConn_euclidean`,
  `berwaldCurvature_euclidean`, `distortion_euclidean`, `sCurvature_euclidean`,
  `isNonlinearParallel_euclidean_const`), separating witnesses
  (`not_minkowskiEquiv_of_finrank_ne`, `not_minkowskiEquiv_matsumoto_norm`,
  `exists_cartanTensor_ne_zero_matsumoto`, `not_isNonlinearParallel_euclidean_linear`).

## References

* Alexandru Oana, *Ricci identities of the Liouville d-vector fields z^(1)alpha and z^(2)alpha*,
  arXiv:1207.6510 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Set Matrix
open PaperLib
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace FinslerGeometry

/-! ### 1. Minkowski Indicatrix and Linear Equivalence -/

section IndicatrixAndEquiv
variable {E E₁ E₂ E₃ : Type*}

/-- The indicatrix `{y | F y = 1}` of a functional `F : E → ℝ`. -/
def indicatrix (F : E → ℝ) : Set E := {y | F y = 1}
/-- Definitional formula for `FinslerGeometry.indicatrix`. -/
theorem indicatrix_def (F : E → ℝ) : indicatrix F = {y | F y = 1} := rfl
@[simp, grind =] theorem mem_indicatrix {F : E → ℝ} {y : E} : y ∈ indicatrix F ↔ F y = 1 := Iff.rfl

/-- The indicatrix of the norm `y ↦ ‖y‖` is the unit sphere `Metric.sphere 0 1`. -/
theorem indicatrix_norm [NormedAddCommGroup E] :
    indicatrix (fun y : E ↦ ‖y‖) = Metric.sphere (0 : E) 1 := by ext y; simp

section MinkowskiIndicatrix
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}

/-- The indicatrix of a Minkowski norm avoids the origin. -/
theorem IsMinkowskiNorm.indicatrix_subset_compl_zero (hF : IsMinkowskiNorm F) :
    indicatrix F ⊆ ({(0 : E)}ᶜ : Set E) := fun _ hy h0 ↦ by
  rw [mem_singleton_iff] at h0; rw [mem_indicatrix, h0, hF.map_zero] at hy; exact zero_ne_one hy

/-- Rescaling any nonzero vector `y` by `(F y)⁻¹` lands on the indicatrix of a Minkowski norm. -/
theorem IsMinkowskiNorm.smul_inv_mem_indicatrix (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0) :
    (F y)⁻¹ • y ∈ indicatrix F := by
  have hpos := hF.pos_of_ne_zero hy
  rw [mem_indicatrix, hF.smul_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- If a Minkowski norm agrees with `‖·‖` off the origin, its indicatrix is the unit sphere. -/
theorem IsMinkowskiNorm.indicatrix_eq_sphere_of_norm (hF : IsMinkowskiNorm F)
    (hnorm : ∀ y ≠ 0, F y = ‖y‖) : indicatrix F = Metric.sphere (0 : E) 1 := by
  ext y; rw [mem_indicatrix, Metric.mem_sphere, dist_zero_right]
  by_cases hy : y = 0
  · subst hy; simp [hF.map_zero]
  · rw [hnorm y hy]
end MinkowskiIndicatrix

section EquivRelation
variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

/-- Two functionals `F₁ : E₁ → ℝ` and `F₂ : E₂ → ℝ` are *Minkowski equivalent* if there is a
continuous linear equivalence `L : E₁ ≃L[ℝ] E₂` satisfying `F₂ (L y) = F₁ y` for all `y`. -/
def MinkowskiEquiv (F₁ : E₁ → ℝ) (F₂ : E₂ → ℝ) : Prop :=
  ∃ L : E₁ ≃L[ℝ] E₂, ∀ y, F₂ (L y) = F₁ y
/-- Definitional formula for `FinslerGeometry.MinkowskiEquiv`. -/
theorem minkowskiEquiv_def (F₁ : E₁ → ℝ) (F₂ : E₂ → ℝ) :
    MinkowskiEquiv F₁ F₂ = (∃ L : E₁ ≃L[ℝ] E₂, ∀ y, F₂ (L y) = F₁ y) := rfl
@[simp, grind =] theorem minkowskiEquiv_iff {F₁ : E₁ → ℝ} {F₂ : E₂ → ℝ} :
    MinkowskiEquiv F₁ F₂ ↔ ∃ L : E₁ ≃L[ℝ] E₂, ∀ y, F₂ (L y) = F₁ y := Iff.rfl

/-- Reflexivity of `MinkowskiEquiv`. -/
theorem MinkowskiEquiv.refl (F : E₁ → ℝ) : MinkowskiEquiv F F :=
  ⟨ContinuousLinearEquiv.refl ℝ E₁, fun _ ↦ rfl⟩

/-- Symmetry of `MinkowskiEquiv`. -/
theorem MinkowskiEquiv.symm {F₁ : E₁ → ℝ} {F₂ : E₂ → ℝ} (h : MinkowskiEquiv F₁ F₂) :
    MinkowskiEquiv F₂ F₁ := by
  obtain ⟨L, hL⟩ := h; exact ⟨L.symm, fun y ↦ by rw [← hL (L.symm y), L.apply_symm_apply]⟩

/-- Transitivity of `MinkowskiEquiv`. -/
theorem MinkowskiEquiv.trans {F₁ : E₁ → ℝ} {F₂ : E₂ → ℝ} {F₃ : E₃ → ℝ}
    (h₁₂ : MinkowskiEquiv F₁ F₂) (h₂₃ : MinkowskiEquiv F₂ F₃) : MinkowskiEquiv F₁ F₃ := by
  obtain ⟨L₁₂, hL₁₂⟩ := h₁₂; obtain ⟨L₂₃, hL₂₃⟩ := h₂₃
  exact ⟨L₁₂.trans L₂₃, fun y ↦ by rw [ContinuousLinearEquiv.trans_apply, hL₂₃, hL₁₂]⟩

/-- **Indicatrix Characterization of Minkowski Equivalence.** Two Minkowski norms `F₁, F₂` are
Minkowski equivalent if and only if some continuous linear equivalence `L : E₁ ≃L[ℝ] E₂` maps
`indicatrix F₁` onto `indicatrix F₂`. -/
theorem minkowskiEquiv_iff_exists_linearEquiv_image_indicatrix {F₁ : E₁ → ℝ} {F₂ : E₂ → ℝ}
    (hF₁ : IsMinkowskiNorm F₁) (hF₂ : IsMinkowskiNorm F₂) :
    MinkowskiEquiv F₁ F₂ ↔ ∃ L : E₁ ≃L[ℝ] E₂, L '' indicatrix F₁ = indicatrix F₂ := by
  constructor
  · rintro ⟨L, hL⟩; refine ⟨L, Set.ext fun z ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩; rw [mem_indicatrix, hL]; exact hy
    · intro hz; refine ⟨L.symm z, ?_, L.apply_symm_apply z⟩
      rw [mem_indicatrix, ← hL, L.apply_symm_apply]; exact hz
  · rintro ⟨L, hL⟩; refine ⟨L, fun y ↦ ?_⟩
    by_cases hy : y = 0
    · subst hy; rw [map_zero, hF₂.map_zero, hF₁.map_zero]
    · have hpos := hF₁.pos_of_ne_zero hy
      have hmem : L ((F₁ y)⁻¹ • y) ∈ indicatrix F₂ := by
        rw [← hL]; exact ⟨(F₁ y)⁻¹ • y, hF₁.smul_inv_mem_indicatrix hy, rfl⟩
      have hLy : L y = F₁ y • L ((F₁ y)⁻¹ • y) := by
        rw [map_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      rw [hLy, hF₂.smul_pos hpos, mem_indicatrix.mp hmem, mul_one]
end EquivRelation
end IndicatrixAndEquiv

/-! ### 2. Conformal, Angular, and Cartan Tensors and Cartan 1-Form -/

section CartanTensors
variable {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The conformal metric tensor `F y ^ (-2) • fundamentalTensor F y` associated to `F : E → ℝ`. -/
noncomputable def conformalTensor (F : E → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (F y ^ 2)⁻¹ • fundamentalTensor F y
/-- Definitional formula for `FinslerGeometry.conformalTensor`. -/
theorem conformalTensor_def (F : E → ℝ) (y : E) :
    conformalTensor F y = (F y ^ 2)⁻¹ • fundamentalTensor F y := rfl
@[simp, grind =] theorem conformalTensor_apply (F : E → ℝ) (y u v : E) :
    conformalTensor F y u v = (F y ^ 2)⁻¹ * fundamentalTensor F y u v := rfl

/-- The angular metric tensor `g_y(u, v) - (F y ^ 2)⁻¹ * g_y(y, u) * g_y(y, v)`. -/
noncomputable def angularTensor (F : E → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fundamentalTensor F y -
    (F y ^ 2)⁻¹ • (fundamentalTensor F y y).smulRight (fundamentalTensor F y y)
/-- Definitional formula for `FinslerGeometry.angularTensor`. -/
theorem angularTensor_def (F : E → ℝ) (y : E) :
    angularTensor F y = fundamentalTensor F y -
      (F y ^ 2)⁻¹ • (fundamentalTensor F y y).smulRight (fundamentalTensor F y y) := rfl
@[simp, grind =] theorem angularTensor_apply (F : E → ℝ) (y u v : E) :
    angularTensor F y u v = fundamentalTensor F y u v -
      (F y ^ 2)⁻¹ * (fundamentalTensor F y y u * fundamentalTensor F y y v) := by
  simp [angularTensor_def, smul_eq_mul]

/-- The coordinate-free Cartan tensor `(1 / 2) • D_y(fundamentalTensor F)(y)`. -/
noncomputable def cartanTensor (F : E → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • fderiv ℝ (fundamentalTensor F) y
/-- Definitional formula for `FinslerGeometry.cartanTensor`. -/
theorem cartanTensor_def (F : E → ℝ) (y : E) :
    cartanTensor F y = (1 / 2 : ℝ) • fderiv ℝ (fundamentalTensor F) y := rfl
@[simp, grind =] theorem cartanTensor_apply (F : E → ℝ) (y u v w : E) :
    cartanTensor F y u v w = (1 / 2 : ℝ) * fderiv ℝ (fundamentalTensor F) y u v w := rfl

/-- The scaled Cartan tensor `(F y ^ 2)⁻¹ • cartanTensor F y` (`\hat{A} = (2 F^2)^{-1} ∇g`). -/
noncomputable def scaledCartanTensor (F : E → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (F y ^ 2)⁻¹ • cartanTensor F y
/-- Definitional formula for `FinslerGeometry.scaledCartanTensor`. -/
theorem scaledCartanTensor_def (F : E → ℝ) (y : E) :
    scaledCartanTensor F y = (F y ^ 2)⁻¹ • cartanTensor F y := rfl
@[simp, grind =] theorem scaledCartanTensor_apply (F : E → ℝ) (y u v w : E) :
    scaledCartanTensor F y u v w = (F y ^ 2)⁻¹ * cartanTensor F y u v w := rfl

private lemma fderiv_bilin_symm_23 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → E →L[ℝ] E →L[ℝ] G} {y : E} (hB : DifferentiableAt ℝ B y)
    (hsym : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v) (u v w : E) :
    fderiv ℝ B y u v w = fderiv ℝ B y u w v := by
  let ev₁ : (E →L[ℝ] E →L[ℝ] G) →L[ℝ] G :=
    (ContinuousLinearMap.apply ℝ G w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] G) v)
  let ev₂ : (E →L[ℝ] E →L[ℝ] G) →L[ℝ] G :=
    (ContinuousLinearMap.apply ℝ G v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] G) w)
  have heq : (ev₁ ∘ B) =ᶠ[𝓝 y] (ev₂ ∘ B) := hsym.mono fun z hz ↦ hz v w
  exact DFunLike.congr_fun ((ev₁.hasFDerivAt.comp y hB.hasFDerivAt).fderiv.symm.trans
    (heq.fderiv_eq.trans (ev₂.hasFDerivAt.comp y hB.hasFDerivAt).fderiv)) u

section MinkowskiTensorProperties
variable {F : E → ℝ}

/-- The fundamental tensor of a Minkowski norm is `C^∞` on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.contDiffOn_fundamentalTensor (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (fundamentalTensor F) ({(0 : E)}ᶜ : Set E) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (halfSq F)) ({(0 : E)}ᶜ : Set E) :=
    hF.contDiffOn_halfSq.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
  rw [show fundamentalTensor F = fderiv ℝ (fderiv ℝ (halfSq F)) from rfl]
  exact h1.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)

/-- Left radial contraction: `fundamentalTensor F y y = fderiv ℝ (halfSq F) y` for `y ≠ 0`. -/
theorem IsMinkowskiNorm.fundamentalTensor_apply_self_left (hF : IsMinkowskiNorm F) {y : E}
    (hy : y ≠ 0) : fundamentalTensor F y y = fderiv ℝ (halfSq F) y := by
  rw [fundamentalTensor_def]
  exact LorentzFinsler.fundamentalTensor_apply_self_left isOpen_compl_singleton
    LorentzFinsler.isPosCone_compl_singleton_zero (hF.contDiffOn_halfSq.of_le (by simp))
    (isPosHomogeneousOn_halfSq hF.isPosHomogeneousOn) hy

/-- Right radial contraction: `fundamentalTensor F y w y = fderiv ℝ (halfSq F) y w` for `y ≠ 0`. -/
theorem IsMinkowskiNorm.fundamentalTensor_apply_self_right (hF : IsMinkowskiNorm F) {y : E}
    (hy : y ≠ 0) (w : E) : fundamentalTensor F y w y = fderiv ℝ (halfSq F) y w := by
  rw [hF.fundamentalTensor_symm hy, hF.fundamentalTensor_apply_self_left hy]

/-- The fundamental tensor of a Minkowski norm is positively `0`-homogeneous on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.isPosHomogeneousOn_fundamentalTensor (hF : IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn 0 ({(0 : E)}ᶜ : Set E) (fundamentalTensor F) := by
  simpa only [funext (fundamentalTensor_def F)] using
    LorentzFinsler.isPosHomogeneousOn_fundamentalTensor isOpen_compl_singleton
      LorentzFinsler.isPosCone_compl_singleton_zero (hF.contDiffOn_halfSq.of_le (by simp))
      (isPosHomogeneousOn_halfSq hF.isPosHomogeneousOn)

/-- The conformal tensor of a Minkowski norm is positively `(-2)`-homogeneous on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.isPosHomogeneousOn_conformalTensor (hF : IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn (-2) ({(0 : E)}ᶜ : Set E) (conformalTensor F) := by
  intro y hy t ht
  have hg : fundamentalTensor F (t • y) = fundamentalTensor F y := by
    simpa only [Real.rpow_zero, one_smul] using hF.isPosHomogeneousOn_fundamentalTensor hy ht
  rw [conformalTensor_def, conformalTensor_def, hg, hF.smul_pos ht, mul_pow, mul_inv,
    smul_smul, Real.rpow_neg ht.le, Real.rpow_two]

/-- Symmetry of the angular tensor of a Minkowski norm at `y ≠ 0`. -/
theorem IsMinkowskiNorm.angularTensor_symm (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    (u v : E) : angularTensor F y u v = angularTensor F y v u := by
  simp only [angularTensor_apply, hF.fundamentalTensor_symm hy u v, mul_comm]

/-- Left radial contraction of the angular tensor vanishes for `y ≠ 0`. -/
theorem IsMinkowskiNorm.angularTensor_apply_self_left (hF : IsMinkowskiNorm F) {y : E}
    (hy : y ≠ 0) (v : E) : angularTensor F y y v = 0 := by
  have hne : F y ^ 2 ≠ 0 := (sq_pos_of_pos (hF.pos_of_ne_zero hy)).ne'
  rw [angularTensor_apply, hF.fundamentalTensor_apply_self_self hy, ← mul_assoc,
    inv_mul_cancel₀ hne, one_mul, sub_self]

/-- Right radial contraction of the angular tensor vanishes for `y ≠ 0`. -/
theorem IsMinkowskiNorm.angularTensor_apply_self_right (hF : IsMinkowskiNorm F) {y : E}
    (hy : y ≠ 0) (u : E) : angularTensor F y u y = 0 := by
  rw [hF.angularTensor_symm hy, hF.angularTensor_apply_self_left hy]

/-- The angular tensor of a Minkowski norm is positively `0`-homogeneous on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.isPosHomogeneousOn_angularTensor (hF : IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn 0 ({(0 : E)}ᶜ : Set E) (angularTensor F) := by
  intro y hy t ht
  have hg : fundamentalTensor F (t • y) = fundamentalTensor F y := by
    simpa only [Real.rpow_zero, one_smul] using hF.isPosHomogeneousOn_fundamentalTensor hy ht
  ext u v
  rw [Real.rpow_zero, one_smul, angularTensor_apply, angularTensor_apply, hg,
    map_smul, smul_apply, smul_apply, hF.smul_pos ht, mul_pow, mul_inv]
  have ht2 : (t ^ 2)⁻¹ * (t * t) = 1 := by field_simp [ht.ne']
  simp only [smul_eq_mul]
  linear_combination -((F y ^ 2)⁻¹ * fundamentalTensor F y y u * fundamentalTensor F y y v) * ht2

/-- Symmetry of the Cartan tensor in its first two arguments at `y ≠ 0`. -/
theorem IsMinkowskiNorm.cartanTensor_symm_12 (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    (u v w : E) : cartanTensor F y u v w = cartanTensor F y v u w := by
  have hcd : ContDiffAt ℝ 2 (fderiv ℝ (halfSq F)) y :=
    ((hF.contDiffOn_halfSq.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  rw [cartanTensor_apply, cartanTensor_apply,
    show fundamentalTensor F = fderiv ℝ (fderiv ℝ (halfSq F)) from rfl,
    (hcd.isSymmSndFDerivAt (by simp)).eq u v]

/-- Symmetry of the Cartan tensor in its last two arguments at `y ≠ 0`. -/
theorem IsMinkowskiNorm.cartanTensor_symm_23 (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    (u v w : E) : cartanTensor F y u v w = cartanTensor F y u w v := by
  have hd := (hF.contDiffOn_fundamentalTensor.contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hsym : ∀ᶠ z in 𝓝 y, ∀ a b, fundamentalTensor F z a b = fundamentalTensor F z b a := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz a b
    exact hF.fundamentalTensor_symm hz a b
  simp only [cartanTensor_apply, fderiv_bilin_symm_23 hd hsym u v w]

/-- Symmetry of the Cartan tensor in its first and third arguments at `y ≠ 0`. -/
theorem IsMinkowskiNorm.cartanTensor_symm_13 (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    (u v w : E) : cartanTensor F y u v w = cartanTensor F y w v u := by
  rw [hF.cartanTensor_symm_12 hy, hF.cartanTensor_symm_23 hy, hF.cartanTensor_symm_12 hy]

/-- Symmetry of `scaledCartanTensor` in its first two arguments at `y ≠ 0`. -/
theorem IsMinkowskiNorm.scaledCartanTensor_symm_12 (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    (u v w : E) : scaledCartanTensor F y u v w = scaledCartanTensor F y v u w := by
  simp only [scaledCartanTensor_apply, hF.cartanTensor_symm_12 hy]

/-- Symmetry of `scaledCartanTensor` in its last two arguments at `y ≠ 0`. -/
theorem IsMinkowskiNorm.scaledCartanTensor_symm_23 (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    (u v w : E) : scaledCartanTensor F y u v w = scaledCartanTensor F y u w v := by
  simp only [scaledCartanTensor_apply, hF.cartanTensor_symm_23 hy]

/-- Symmetry of `scaledCartanTensor` in its first and third arguments at `y ≠ 0`. -/
theorem IsMinkowskiNorm.scaledCartanTensor_symm_13 (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    (u v w : E) : scaledCartanTensor F y u v w = scaledCartanTensor F y w v u := by
  simp only [scaledCartanTensor_apply, hF.cartanTensor_symm_13 hy]

/-- The Cartan tensor of a Minkowski norm is positively `(-1)`-homogeneous on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.isPosHomogeneousOn_cartanTensor (hF : IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn (-1) ({(0 : E)}ᶜ : Set E) (cartanTensor F) := by
  have hf := hF.isPosHomogeneousOn_fundamentalTensor.fderiv isOpen_compl_singleton
    LorentzFinsler.isPosCone_compl_singleton_zero
    (hF.contDiffOn_fundamentalTensor.differentiableOn (by simp))
  simpa only [zero_sub, funext (cartanTensor_def F)] using hf.const_smul (1 / 2 : ℝ)

/-- The scaled Cartan tensor of a Minkowski norm is positively `(-3)`-homogeneous on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.isPosHomogeneousOn_scaledCartanTensor (hF : IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn (-3) ({(0 : E)}ᶜ : Set E) (scaledCartanTensor F) := by
  intro y hy t ht
  rw [scaledCartanTensor_def, scaledCartanTensor_def, hF.isPosHomogeneousOn_cartanTensor hy ht,
    hF.smul_pos ht, mul_pow, mul_inv, smul_smul, smul_smul]
  congr 1
  have hpow : t ^ (-3 : ℝ) = (t ^ 2)⁻¹ * t ^ (-1 : ℝ) := by
    rw [show (-3 : ℝ) = (-2 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add ht,
      show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by rw [Real.rpow_neg ht.le, Real.rpow_two]]
  rw [hpow]; ring

/-- Radial contraction of `cartanTensor` in the first slot vanishes at `y ≠ 0`. -/
theorem IsMinkowskiNorm.cartanTensor_apply_self_1 (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    (v w : E) : cartanTensor F y y v w = 0 := by
  have h0 := LorentzFinsler.fderiv_fundamentalTensor_apply_self isOpen_compl_singleton
    LorentzFinsler.isPosCone_compl_singleton_zero (hF.contDiffOn_halfSq.of_le (by simp))
    (isPosHomogeneousOn_halfSq hF.isPosHomogeneousOn) hy
  simp only [cartanTensor_apply, funext (fundamentalTensor_def F), h0, zero_apply, mul_zero]

/-- Radial contraction of `cartanTensor` in the second slot vanishes at `y ≠ 0`. -/
theorem IsMinkowskiNorm.cartanTensor_apply_self_2 (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    (u w : E) : cartanTensor F y u y w = 0 := by
  rw [hF.cartanTensor_symm_12 hy, hF.cartanTensor_apply_self_1 hy]

/-- Radial contraction of `cartanTensor` in the third slot vanishes at `y ≠ 0`. -/
theorem IsMinkowskiNorm.cartanTensor_apply_self_3 (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    (u v : E) : cartanTensor F y u v y = 0 := by
  rw [hF.cartanTensor_symm_13 hy, hF.cartanTensor_apply_self_1 hy]

/-- Radial contraction of `scaledCartanTensor` in the first slot vanishes at `y ≠ 0`. -/
theorem IsMinkowskiNorm.scaledCartanTensor_apply_self_1 (hF : IsMinkowskiNorm F) {y : E}
    (hy : y ≠ 0) (v w : E) : scaledCartanTensor F y y v w = 0 := by
  rw [scaledCartanTensor_apply, hF.cartanTensor_apply_self_1 hy, mul_zero]

/-- Radial contraction of `scaledCartanTensor` in the second slot vanishes at `y ≠ 0`. -/
theorem IsMinkowskiNorm.scaledCartanTensor_apply_self_2 (hF : IsMinkowskiNorm F) {y : E}
    (hy : y ≠ 0) (u w : E) : scaledCartanTensor F y u y w = 0 := by
  rw [scaledCartanTensor_apply, hF.cartanTensor_apply_self_2 hy, mul_zero]

/-- Radial contraction of `scaledCartanTensor` in the third slot vanishes at `y ≠ 0`. -/
theorem IsMinkowskiNorm.scaledCartanTensor_apply_self_3 (hF : IsMinkowskiNorm F) {y : E}
    (hy : y ≠ 0) (u v : E) : scaledCartanTensor F y u v y = 0 := by
  rw [scaledCartanTensor_apply, hF.cartanTensor_apply_self_3 hy, mul_zero]
end MinkowskiTensorProperties

section LinearPullback
/-- Linear pullback invariance of `conformalTensor`. -/
theorem conformalTensor_comp_continuousLinearMap {F : E₂ → ℝ} (L : E₁ →L[ℝ] E₂) {y : E₁}
    (hF : ContDiffAt ℝ 2 (halfSq F) (L y)) (u v : E₁) :
    conformalTensor (F ∘ L) y u v = conformalTensor F (L y) (L u) (L v) := by
  simp only [conformalTensor_apply, Function.comp_apply,
    fundamentalTensor_comp_continuousLinearMap L hF]

/-- Linear pullback invariance of `angularTensor`. -/
theorem angularTensor_comp_continuousLinearMap {F : E₂ → ℝ} (L : E₁ →L[ℝ] E₂) {y : E₁}
    (hF : ContDiffAt ℝ 2 (halfSq F) (L y)) (u v : E₁) :
    angularTensor (F ∘ L) y u v = angularTensor F (L y) (L u) (L v) := by
  simp only [angularTensor_apply, Function.comp_apply,
    fundamentalTensor_comp_continuousLinearMap L hF]

private lemma differentiableAt_fundamentalTensor_of_contDiffAt {F : E → ℝ} {y : E}
    (hF : ContDiffAt ℝ 3 (halfSq F) y) : DifferentiableAt ℝ (fundamentalTensor F) y := by
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (halfSq F))) y :=
    (hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  rw [show fundamentalTensor F = fderiv ℝ (fderiv ℝ (halfSq F)) from rfl]
  exact h2.differentiableAt one_ne_zero

/-- Linear pullback invariance of `cartanTensor` when `halfSq F` is `C^3` at `L y`. -/
theorem cartanTensor_comp_continuousLinearMap {F : E₂ → ℝ} (L : E₁ →L[ℝ] E₂) {y : E₁}
    (hF : ContDiffAt ℝ 3 (halfSq F) (L y)) (u v w : E₁) :
    cartanTensor (F ∘ L) y u v w = cartanTensor F (L y) (L u) (L v) (L w) := by
  let ev₂ : (E₂ →L[ℝ] E₂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (L w)).comp (ContinuousLinearMap.apply ℝ (E₂ →L[ℝ] ℝ) (L v))
  let ev₁ : (E₁ →L[ℝ] E₁ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E₁ →L[ℝ] ℝ) v)
  have hcomp_cd : ContDiffAt ℝ 3 (halfSq (F ∘ L)) y := by
    change ContDiffAt ℝ 3 (halfSq F ∘ L) y; exact hF.comp y L.contDiff.contDiffAt
  have hdf₂ := differentiableAt_fundamentalTensor_of_contDiffAt hF
  have hdf₁ := differentiableAt_fundamentalTensor_of_contDiffAt hcomp_cd
  have hev : ∀ᶠ z in 𝓝 (L y), ContDiffAt ℝ 2 (halfSq F) z :=
    (hF.eventually (by simp)).mono fun _ hz ↦ hz.of_le (by norm_num)
  have heq : (ev₁ ∘ fundamentalTensor (F ∘ L)) =ᶠ[𝓝 y] (ev₂ ∘ fundamentalTensor F ∘ L) := by
    filter_upwards [L.continuous.continuousAt.eventually hev] with z hz
    exact fundamentalTensor_comp_continuousLinearMap L hz v w
  have h1 := (ev₁.hasFDerivAt.comp y hdf₁.hasFDerivAt).fderiv
  have h2 := ((ev₂.hasFDerivAt.comp (L y) hdf₂.hasFDerivAt).comp y L.hasFDerivAt).fderiv
  simp only [cartanTensor_apply]
  exact congrArg ((1 / 2 : ℝ) * ·) (DFunLike.congr_fun (h1.symm.trans (heq.fderiv_eq.trans h2)) u)

/-- Linear pullback invariance of `scaledCartanTensor` when `halfSq F` is `C^3` at `L y`. -/
theorem scaledCartanTensor_comp_continuousLinearMap {F : E₂ → ℝ} (L : E₁ →L[ℝ] E₂) {y : E₁}
    (hF : ContDiffAt ℝ 3 (halfSq F) (L y)) (u v w : E₁) :
    scaledCartanTensor (F ∘ L) y u v w = scaledCartanTensor F (L y) (L u) (L v) (L w) := by
  simp only [scaledCartanTensor_apply, Function.comp_apply,
    cartanTensor_comp_continuousLinearMap L hF]
end LinearPullback
end CartanTensors

section CartanOneForm
variable {n : ℕ}

private noncomputable def matrixOfCLM (n : ℕ) :
    (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap

private theorem contDiffOn_matrix_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) : ContDiffOn ℝ ∞ A s := by
  have heq : A = matrixOfCLM n ∘ fun x i j ↦ A x i j := by ext x i j; rfl
  rw [heq]; exact (matrixOfCLM n).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr (hA i))

private theorem contDiffOn_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) (hdet : ∀ x ∈ s, (A x).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x)⁻¹) s := by
  have hdet_cd : ContDiffOn ℝ ∞ (fun x ↦ (A x).det) s :=
    (Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn (contDiffOn_matrix_of hA)
  refine contDiffOn_matrix_of fun i j ↦ ?_
  have hentry : (fun x ↦ (A x)⁻¹ i j) =
      fun x ↦ (A x).det⁻¹ * ((A x).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  rw [hentry]
  refine (hdet_cd.inv hdet).mul
    ((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn
      (contDiffOn_matrix_of fun a b ↦ ?_))
  by_cases ha : a = j
  · subst ha; simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne ha] using hA a b

/-- The Cartan $1$-form `η = d_y((1 / 2) * log (det g(y)))` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def cartanOneForm (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  fderiv ℝ (fun v ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix F v).det) y
/-- Definitional formula for `FinslerGeometry.cartanOneForm`. -/
theorem cartanOneForm_def (F : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cartanOneForm F y = fderiv ℝ (fun v ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix F v).det) y :=
  rfl
@[simp, grind =] theorem cartanOneForm_apply (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (y w : EuclideanSpace ℝ (Fin n)) : cartanOneForm F y w =
      fderiv ℝ (fun v ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix F v).det) y w := rfl

section CartanOneFormProps
variable {F : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The coordinate fundamental matrix of a Minkowski norm is `C^∞` on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.contDiffOn_fundamentalMatrix (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (fundamentalMatrix F) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  refine contDiffOn_matrix_of fun i j ↦ ?_
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (EuclideanSpace.single i 1))
  exact ev.contDiff.comp_contDiffOn hF.contDiffOn_fundamentalTensor

/-- The coordinate fundamental matrix of a Minkowski norm is `0`-homogeneous on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.isPosHomogeneousOn_fundamentalMatrix (hF : IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn 0 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      (fundamentalMatrix F) := by
  intro y hy t ht; rw [Real.rpow_zero, one_smul]; ext i j
  have hg : fundamentalTensor F (t • y) = fundamentalTensor F y := by
    simpa only [Real.rpow_zero, one_smul] using hF.isPosHomogeneousOn_fundamentalTensor hy ht
  simp only [fundamentalMatrix_apply, hg]

private lemma IsMinkowskiNorm.halfLogDet_hom (hF : IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn 0 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      (fun v ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix F v).det) := fun y hy t ht ↦ by
  have hg : fundamentalMatrix F (t • y) = fundamentalMatrix F y := by
    simpa only [Real.rpow_zero, one_smul] using hF.isPosHomogeneousOn_fundamentalMatrix hy ht
  simp only [hg, Real.rpow_zero, one_smul]

private lemma IsMinkowskiNorm.halfLogDet_contDiffOn (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (fun v ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix F v).det)
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) :=
  contDiffOn_const.mul (((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn
    hF.contDiffOn_fundamentalMatrix).log fun _ hv ↦ (hF.fundamentalMatrix_posDef hv).det_pos.ne')

/-- The Cartan $1$-form of a Minkowski norm is positively `(-1)`-homogeneous on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.isPosHomogeneousOn_cartanOneForm (hF : IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn (-1) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      (cartanOneForm F) := by
  simpa only [zero_sub, funext (cartanOneForm_def F)] using hF.halfLogDet_hom.fderiv
    isOpen_compl_singleton LorentzFinsler.isPosCone_compl_singleton_zero
    (hF.halfLogDet_contDiffOn.differentiableOn (by simp))

/-- Radial contraction of `cartanOneForm` vanishes at every nonzero `y`. -/
theorem IsMinkowskiNorm.cartanOneForm_apply_self (hF : IsMinkowskiNorm F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) : cartanOneForm F y y = 0 := by
  simpa only [cartanOneForm_apply, zero_mul] using hF.halfLogDet_hom.fderiv_apply_self_real hy
    ((hF.halfLogDet_contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt
      (by simp))

/-- **Jacobi Trace Formula for the Cartan $1$-Form.** For a Minkowski norm `F` on `ℝⁿ` and
`y ≠ 0`, `cartanOneForm F y w = (1 / 2) * trace ((fundamentalMatrix F y)⁻¹ * D_y(g)(y)(w))`. -/
theorem IsMinkowskiNorm.cartanOneForm_apply_eq_trace (hF : IsMinkowskiNorm F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (w : EuclideanSpace ℝ (Fin n)) :
    cartanOneForm F y w = (1 / 2 : ℝ) *
      Matrix.trace ((fundamentalMatrix F y)⁻¹ * fderiv ℝ (fundamentalMatrix F) y w) := by
  have hg_diff := (hF.contDiffOn_fundamentalMatrix.contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hdet_ne : (fundamentalMatrix F y).det ≠ 0 := (hF.fundamentalMatrix_posDef hy).det_pos.ne'
  have hdet_fd := (Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hdet_ne)).comp y
    hg_diff.hasFDerivAt
  have hlog_fd := ((Real.hasDerivAt_log hdet_ne).comp_hasFDerivAt y hdet_fd).const_mul (1 / 2 : ℝ)
  have hval := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L w) hlog_fd.fderiv
  change cartanOneForm F y w = (1 / 2 : ℝ) * ((fundamentalMatrix F y).det⁻¹ *
    ((fundamentalMatrix F y).det * Matrix.trace ((fundamentalMatrix F y)⁻¹ *
      fderiv ℝ (fundamentalMatrix F) y w))) at hval
  rw [hval]; field_simp [hdet_ne]

/-- **Linear Pullback Invariance of the Cartan $1$-Form.** If `L : ℝⁿ ≃L[ℝ] ℝⁿ` is a continuous
linear equivalence and `F₂` is a Minkowski norm, then `cartanOneForm (F₂ ∘ L) y w =
cartanOneForm F₂ (L y) (L w)` for every `y ≠ 0`. -/
theorem cartanOneForm_comp_continuousLinearEquiv {F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF₂ : IsMinkowskiNorm F₂) (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (w : EuclideanSpace ℝ (Fin n)) :
    cartanOneForm (F₂ ∘ L) y w = cartanOneForm F₂ (L y) (L w) := by
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ L (EuclideanSpace.single j 1) i
  have hLP : ∀ v : EuclideanSpace ℝ (Fin n), L v = WithLp.toLp 2 (P.mulVec v.ofLp) := fun v ↦ by
    ext i
    have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, mulVec, dotProduct, P, Matrix.of_apply,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hP_det : P.det ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv_ne (congrArg WithLp.ofLp (L.injective
      ((by rw [hLP, WithLp.ofLp_toLp, hv0]; rfl : L (WithLp.toLp 2 v) = 0).trans
        (map_zero L).symm)))
  have hLy_ne : L y ≠ 0 := fun h0 ↦ hy (L.injective (h0.trans (map_zero L).symm))
  have hF₁_eq : (F₂ ∘ L) = fun u ↦ F₂ (WithLp.toLp 2 (P.mulVec u.ofLp)) :=
    funext fun u ↦ congrArg F₂ (hLP u)
  have heq : (fun v ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F₂ ∘ L) v).det) =ᶠ[𝓝 y]
      fun v ↦ Real.log |P.det| + (1 / 2 : ℝ) * Real.log (fundamentalMatrix F₂ (L v)).det := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with v hv
    have hLv : L v ≠ 0 := fun h0 ↦ hv (L.injective (h0.trans (map_zero L).symm))
    have hmat1 := fundamentalMatrix_comp_mulVec (F := F₂) P
      (by rw [← hLP v]; exact (hF₂.contDiffAt_halfSq hLv).of_le (by simp))
    rw [← hLP v] at hmat1
    have hdet_eq : (fundamentalMatrix (F₂ ∘ L) v).det =
        P.det ^ 2 * (fundamentalMatrix F₂ (L v)).det := by
      rw [hF₁_eq, hmat1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    rw [hdet_eq, Real.log_mul (pow_ne_zero 2 hP_det) (hF₂.fundamentalMatrix_posDef hLv).det_pos.ne',
      Real.log_pow, Nat.cast_ofNat, ← Real.log_abs]; ring
  have hd₂ : DifferentiableAt ℝ
      (fun v ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix F₂ v).det) (L y) := by
    have hg := (hF₂.contDiffOn_fundamentalMatrix.contDiffAt
      (isOpen_compl_singleton.mem_nhds hLy_ne)).differentiableAt (by simp)
    exact (((Matrix.differentiable_det _).comp (L y) hg).log
      (hF₂.fundamentalMatrix_posDef hLy_ne).det_pos.ne').const_mul (1 / 2 : ℝ)
  have hcomp := (hasFDerivAt_const (Real.log |P.det|) y).add
    (hd₂.hasFDerivAt.comp y L.toContinuousLinearMap.hasFDerivAt)
  rw [cartanOneForm_apply, heq.fderiv_eq,
    show (fun v ↦ Real.log |P.det| + (1 / 2 : ℝ) * Real.log (fundamentalMatrix F₂ (L v)).det) =
      (fun _ ↦ Real.log |P.det|) +
        (fun v ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix F₂ v).det) ∘ L from rfl,
    hcomp.fderiv, zero_add]; rfl
end CartanOneFormProps
end CartanOneForm

/-! ### 3. Finsler Spray, Nonlinear & Berwald Connections, Splitting, and Metric Identity -/

section SprayAndConnections

section GeneralPartials
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Position Fréchet derivative `D_x(halfSq (F ·) y)(x)` of the squared-energy functional. -/
noncomputable def posDerivHalfSq (F : E → E → ℝ) (x y : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun z ↦ halfSq (F z) y) x
/-- Definitional formula for `FinslerGeometry.posDerivHalfSq`. -/
theorem posDerivHalfSq_def (F : E → E → ℝ) (x y : E) :
    posDerivHalfSq F x y = fderiv ℝ (fun z ↦ halfSq (F z) y) x := rfl
@[simp, grind =] theorem posDerivHalfSq_apply (F : E → E → ℝ) (x y v : E) :
    posDerivHalfSq F x y v = fderiv ℝ (fun z ↦ halfSq (F z) y) x v := rfl

/-- Velocity Fréchet derivative `D_y(halfSq (F x))(y)` of the squared-energy functional. -/
noncomputable def velDerivHalfSq (F : E → E → ℝ) (x y : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (halfSq (F x)) y
/-- Definitional formula for `FinslerGeometry.velDerivHalfSq`. -/
theorem velDerivHalfSq_def (F : E → E → ℝ) (x y : E) :
    velDerivHalfSq F x y = fderiv ℝ (halfSq (F x)) y := rfl
@[simp, grind =] theorem velDerivHalfSq_apply (F : E → E → ℝ) (x y v : E) :
    velDerivHalfSq F x y v = fderiv ℝ (halfSq (F x)) y v := rfl

/-- The Euler--Lagrange covector `D_x(velDerivHalfSq F · y)(x)(y) - posDerivHalfSq F x y`. -/
noncomputable def sprayRHS (F : E → E → ℝ) (x y : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun z ↦ velDerivHalfSq F z y) x y - posDerivHalfSq F x y
/-- Definitional formula for `FinslerGeometry.sprayRHS`. -/
theorem sprayRHS_def (F : E → E → ℝ) (x y : E) :
    sprayRHS F x y = fderiv ℝ (fun z ↦ velDerivHalfSq F z y) x y - posDerivHalfSq F x y := rfl
@[simp, grind =] theorem sprayRHS_apply (F : E → E → ℝ) (x y w : E) :
    sprayRHS F x y w = fderiv ℝ (fun z ↦ velDerivHalfSq F z y) x y w - posDerivHalfSq F x y w := rfl
end GeneralPartials

section EuclideanSpray
variable {n : ℕ}

section SprayDefs
variable (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
  (x y : EuclideanSpace ℝ (Fin n))

/-- The geodesic spray coefficients `G(x, y) ∈ ℝⁿ`:
`G^i(x, y) = (1 / 2) * g^{ij}(x, y) * (∂_{x^k} ∂_{y^j}(½ F²) y^k - ∂_{x^j}(½ F²))`. -/
noncomputable def sprayCoeff : EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • WithLp.toLp 2
    ((fundamentalMatrix (F x) y)⁻¹ *ᵥ fun j ↦ sprayRHS F x y (EuclideanSpace.single j 1))
/-- Definitional formula for `FinslerGeometry.sprayCoeff`. -/
theorem sprayCoeff_def : sprayCoeff F x y = (1 / 2 : ℝ) • WithLp.toLp 2
    ((fundamentalMatrix (F x) y)⁻¹ *ᵥ fun j ↦ sprayRHS F x y (EuclideanSpace.single j 1)) := rfl
@[simp, grind =] theorem sprayCoeff_apply (i : Fin n) : sprayCoeff F x y i =
    (1 / 2 : ℝ) * ∑ j : Fin n, (fundamentalMatrix (F x) y)⁻¹ i j *
      sprayRHS F x y (EuclideanSpace.single j 1) := by simp [sprayCoeff_def, mulVec, dotProduct]

/-- The nonlinear connection coefficients `N(x, y) = D_y(sprayCoeff F x)(y) : ℝⁿ →L[ℝ] ℝⁿ`. -/
noncomputable def nonlinearConn : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (sprayCoeff F x) y
/-- Definitional formula for `FinslerGeometry.nonlinearConn`. -/
theorem nonlinearConn_def : nonlinearConn F x y = fderiv ℝ (sprayCoeff F x) y := rfl
@[simp, grind =] theorem nonlinearConn_apply (v : EuclideanSpace ℝ (Fin n)) :
    nonlinearConn F x y v = fderiv ℝ (sprayCoeff F x) y v := rfl

/-- The Berwald connection coefficients `Γ(x, y) = D_y(nonlinearConn F x)(y)`. -/
noncomputable def berwaldConn :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (nonlinearConn F x) y
/-- Definitional formula for `FinslerGeometry.berwaldConn`. -/
theorem berwaldConn_def : berwaldConn F x y = fderiv ℝ (nonlinearConn F x) y := rfl
@[simp, grind =] theorem berwaldConn_apply (u v : EuclideanSpace ℝ (Fin n)) :
    berwaldConn F x y u v = fderiv ℝ (nonlinearConn F x) y u v := rfl

/-- The Berwald curvature tensor `B(x, y) = D_y(berwaldConn F x)(y)`. -/
noncomputable def berwaldCurvature :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (berwaldConn F x) y
/-- Definitional formula for `FinslerGeometry.berwaldCurvature`. -/
theorem berwaldCurvature_def : berwaldCurvature F x y = fderiv ℝ (berwaldConn F x) y := rfl
@[simp, grind =] theorem berwaldCurvature_apply (u v w : EuclideanSpace ℝ (Fin n)) :
    berwaldCurvature F x y u v w = fderiv ℝ (berwaldConn F x) y u v w := rfl

/-- The mean Berwald curvature `E(x, y)(v, w) = (1 / 2) * tr(u ↦ B(x, y)(u, v, w))`. -/
noncomputable def meanBerwaldCurvature :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ i : Fin n,
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ)
      (EuclideanSpace.proj i)).comp (berwaldCurvature F x y (EuclideanSpace.single i 1))
/-- Definitional formula for `FinslerGeometry.meanBerwaldCurvature`. -/
theorem meanBerwaldCurvature_def :
    meanBerwaldCurvature F x y = (1 / 2 : ℝ) • ∑ i : Fin n,
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ)
        (EuclideanSpace.proj i)).comp (berwaldCurvature F x y (EuclideanSpace.single i 1)) := rfl
@[simp, grind =] theorem meanBerwaldCurvature_apply (v w : EuclideanSpace ℝ (Fin n)) :
    meanBerwaldCurvature F x y v w =
      (1 / 2 : ℝ) * ∑ i : Fin n, berwaldCurvature F x y (EuclideanSpace.single i 1) v w i := by
  simp [meanBerwaldCurvature_def, smul_eq_mul]

/-- Horizontal lift `v ↦ (v, -nonlinearConn F x y v)` into `ℝⁿ × ℝⁿ`. -/
noncomputable def horizLift :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.id ℝ _).prod (-nonlinearConn F x y)
/-- Definitional formula for `FinslerGeometry.horizLift`. -/
theorem horizLift_def :
    horizLift F x y = (ContinuousLinearMap.id ℝ _).prod (-nonlinearConn F x y) := rfl
@[simp, grind =] theorem horizLift_apply (v : EuclideanSpace ℝ (Fin n)) :
    horizLift F x y v = (v, -nonlinearConn F x y v) := rfl

/-- The Finsler almost complex structure `J` on `T(TM₀)` in local trivialization `ℝⁿ × ℝⁿ`,
determined by `J (horizLift v) = vertLift v` and `J (vertLift w) = -horizLift w`. -/
noncomputable def almostComplex :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  let N := nonlinearConn F x y
  let S := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) +
    N.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  (-S).prod (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) +
    N.comp S)
/-- Definitional formula for `FinslerGeometry.almostComplex`. -/
theorem almostComplex_def : almostComplex F x y =
    let N := nonlinearConn F x y
    let S := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) +
      N.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (-S).prod (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) +
      N.comp S) := rfl
@[simp, grind =] theorem almostComplex_apply (a b : EuclideanSpace ℝ (Fin n)) :
    almostComplex F x y (a, b) =
      (-(b + nonlinearConn F x y a), a + nonlinearConn F x y (b + nonlinearConn F x y a)) := rfl
end SprayDefs

/-- Vertical lift `w ↦ (0, w)` into `ℝⁿ × ℝⁿ`. -/
def vertLift :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
/-- Definitional formula for `FinslerGeometry.vertLift`. -/
theorem vertLift_def : (vertLift (n := n)) =
    ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := rfl
@[simp, grind =] theorem vertLift_apply (w : EuclideanSpace ℝ (Fin n)) : vertLift w = (0, w) := rfl

/-- `almostComplex` maps horizontal lifts to vertical lifts. -/
theorem almostComplex_horizLift
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y v : EuclideanSpace ℝ (Fin n)) :
    almostComplex F x y (horizLift F x y v) = vertLift v := by
  simp [almostComplex_apply, horizLift_apply, vertLift_apply]

/-- `almostComplex` maps vertical lifts to negated horizontal lifts. -/
theorem almostComplex_vertLift
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y w : EuclideanSpace ℝ (Fin n)) :
    almostComplex F x y (vertLift w) = -horizLift F x y w := by
  simp [almostComplex_apply, horizLift_apply, vertLift_apply]

/-- `almostComplex` squares to `-id`. -/
theorem almostComplex_comp_self (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (almostComplex F x y).comp (almostComplex F x y) =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ Prod.ext (by simp [almostComplex_apply]; abel)
    (by simp [almostComplex_apply]; abel)

section SmoothSprayProperties
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))}

private lemma hasFDerivAt_comp_pair_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → G}
    {x y : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun z ↦ g (z, y)) ((fderiv ℝ g (x, y)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) x :=
  hg.hasFDerivAt.comp x (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma hasFDerivAt_comp_pair_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → G}
    {x y : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun w ↦ g (x, w)) ((fderiv ℝ g (x, y)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) y :=
  hg.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma contDiffOn_uncurry_halfSq (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      halfSq (F p.1) p.2) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) :=
  contDiffOn_const.mul (hF.1.pow 2)

private lemma posDerivHalfSq_eq_comp_inl (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    posDerivHalfSq F x y =
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        halfSq (F p.1) p.2) (x, y)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :=
  (hasFDerivAt_comp_pair_left (((contDiffOn_uncurry_halfSq hF).contDiffAt
    ((hU.prod isOpen_compl_singleton).mem_nhds
      (show (x, y) ∈ U ×ˢ ({(0 : _)}ᶜ : Set _) from ⟨hx, hy⟩))).differentiableAt (by simp))).fderiv

private lemma velDerivHalfSq_eq_comp_inr (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    velDerivHalfSq F x y =
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        halfSq (F p.1) p.2) (x, y)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :=
  (hasFDerivAt_comp_pair_right (((contDiffOn_uncurry_halfSq hF).contDiffAt
    ((hU.prod isOpen_compl_singleton).mem_nhds
      (show (x, y) ∈ U ×ˢ ({(0 : _)}ᶜ : Set _) from ⟨hx, hy⟩))).differentiableAt (by simp))).fderiv

private lemma contDiffOn_uncurry_posDerivHalfSq (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      posDerivHalfSq F p.1 p.2) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) :=
  (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ).flip
    (ContinuousLinearMap.inl ℝ _ _)).contDiff.comp_contDiffOn
    ((contDiffOn_uncurry_halfSq hF).fderiv_of_isOpen (hU.prod isOpen_compl_singleton)
      (m := ∞) (by simp))).congr fun _ hp ↦ posDerivHalfSq_eq_comp_inl hU hF hp.1 hp.2

private lemma contDiffOn_uncurry_velDerivHalfSq (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      velDerivHalfSq F p.1 p.2) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) :=
  (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ).flip
    (ContinuousLinearMap.inr ℝ _ _)).contDiff.comp_contDiffOn
    ((contDiffOn_uncurry_halfSq hF).fderiv_of_isOpen (hU.prod isOpen_compl_singleton)
      (m := ∞) (by simp))).congr fun _ hp ↦ velDerivHalfSq_eq_comp_inr hU hF hp.1 hp.2

private lemma contDiffOn_sprayRHS (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ContDiffOn ℝ ∞ (sprayRHS F x) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  have hV_fd := (contDiffOn_uncurry_velDerivHalfSq hU hF).fderiv_of_isOpen
    (hU.prod isOpen_compl_singleton) (m := ∞) (by simp)
  let T := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).flip (ContinuousLinearMap.inl ℝ _ _)
  have h1' : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (fun z ↦ velDerivHalfSq F z y) x y)
      ({(0 : _)}ᶜ : Set _) :=
    (((T.contDiff.comp_contDiffOn hV_fd).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hy ↦ ⟨hx, hy⟩).clm_apply contDiffOn_id).congr fun y hy ↦ by
        have hd := ((contDiffOn_uncurry_velDerivHalfSq hU hF).contDiffAt
          ((hU.prod isOpen_compl_singleton).mem_nhds
            (show (x, y) ∈ U ×ˢ ({(0 : _)}ᶜ : Set _) from ⟨hx, hy⟩))).differentiableAt (by simp)
        exact DFunLike.congr_fun (hasFDerivAt_comp_pair_left hd).fderiv y
  exact h1'.sub ((contDiffOn_uncurry_posDerivHalfSq hU hF).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hy ↦ ⟨hx, hy⟩)

/-- Fundamental defining relation of the spray coefficients: for a Minkowski norm `F x` and `y ≠ 0`,
`fundamentalTensor (F x) y (2 • sprayCoeff F x y) w = sprayRHS F x y w`. -/
theorem fundamentalTensor_two_smul_sprayCoeff {x : EuclideanSpace ℝ (Fin n)}
    (hFx : IsMinkowskiNorm (F x)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (w : EuclideanSpace ℝ (Fin n)) :
    fundamentalTensor (F x) y ((2 : ℝ) • sprayCoeff F x y) w = sprayRHS F x y w := by
  have hunit : IsUnit (fundamentalMatrix (F x) y).det :=
    isUnit_iff_ne_zero.mpr (hFx.fundamentalMatrix_posDef hy).det_pos.ne'
  let r : Fin n → ℝ := fun j ↦ sprayRHS F x y (EuclideanSpace.single j 1)
  have h2G : (2 : ℝ) • sprayCoeff F x y =
      WithLp.toLp 2 ((fundamentalMatrix (F x) y)⁻¹ *ᵥ r) := by
    rw [sprayCoeff_def, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
  rw [h2G, hFx.fundamentalTensor_symm hy, ← WithLp.toLp_ofLp 2 w,
    ← dotProduct_mulVec_fundamentalMatrix_bilinear, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, one_mulVec]
  have hw : WithLp.toLp 2 w.ofLp = ∑ j : Fin n, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [← WithLp.toLp_ofLp 2 w, hw]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, r]

/-- For a smooth Finsler metric on open `U` and `x ∈ U`, `sprayCoeff F x` is `C^∞` on `{0}ᶜ`. -/
theorem IsSmoothFinslerMetricOn.contDiffOn_sprayCoeff (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ContDiffOn ℝ ∞ (sprayCoeff F x) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  have hFx := hF.2 x hx
  have hginv : ContDiffOn ℝ ∞ (fun y ↦ (fundamentalMatrix (F x) y)⁻¹) ({(0 : _)}ᶜ : Set _) := by
    refine contDiffOn_matrix_inv (fun i j ↦ ?_)
      (fun y hy ↦ (hFx.fundamentalMatrix_posDef hy).det_pos.ne')
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single i 1))
    exact ev.contDiff.comp_contDiffOn hFx.contDiffOn_fundamentalTensor
  let toLpCLM : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.toContinuousLinearMap
  have hvec : ContDiffOn ℝ ∞ (fun y i ↦ ∑ j : Fin n, (fundamentalMatrix (F x) y)⁻¹ i j *
      sprayRHS F x y (EuclideanSpace.single j 1)) ({(0 : _)}ᶜ : Set _) := by
    refine contDiffOn_pi.mpr fun i ↦ ContDiffOn.sum fun j _ ↦ ?_
    let evM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      ((LinearMap.proj j).comp ((LinearMap.proj i).comp
        (Matrix.ofLinearEquiv ℝ).symm.toLinearMap)).toContinuousLinearMap
    let evR : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    exact (evM.contDiff.comp_contDiffOn hginv).mul
      (evR.contDiff.comp_contDiffOn (contDiffOn_sprayRHS hU hF hx))
  have hsp : sprayCoeff F x = fun y ↦ (1 / 2 : ℝ) •
      toLpCLM (fun i ↦ ∑ j : Fin n, (fundamentalMatrix (F x) y)⁻¹ i j *
        sprayRHS F x y (EuclideanSpace.single j 1)) := by
    ext y i; simp [sprayCoeff_apply, toLpCLM]
  rw [hsp]; exact (contDiffOn_const (c := (1 / 2 : ℝ))).smul (toLpCLM.contDiff.comp_contDiffOn hvec)

/-- Positive `2`-homogeneity of `sprayCoeff F x` on `{0}ᶜ`. -/
theorem IsSmoothFinslerMetricOn.isPosHomogeneousOn_sprayCoeff (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    LorentzFinsler.IsPosHomogeneousOn 2 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      (sprayCoeff F x) := by
  intro y hy t ht
  have hFx := hF.2 x hx
  have hmem : (x, y) ∈ U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := ⟨hx, hy⟩
  have hginv : (fundamentalMatrix (F x) (t • y))⁻¹ = (fundamentalMatrix (F x) y)⁻¹ := by
    have hg : fundamentalMatrix (F x) (t • y) = fundamentalMatrix (F x) y := by
      simpa only [Real.rpow_zero, one_smul] using hFx.isPosHomogeneousOn_fundamentalMatrix hy ht
    rw [hg]
  have hpos : posDerivHalfSq F x (t • y) = t ^ 2 • posDerivHalfSq F x y := by
    have heq : (fun z ↦ halfSq (F z) (t • y)) =ᶠ[𝓝 x] fun z ↦ t ^ 2 * halfSq (F z) y := by
      filter_upwards [hU.mem_nhds hx] with z hz
      simpa only [Real.rpow_two, smul_eq_mul] using
        isPosHomogeneousOn_halfSq (hF.2 z hz).isPosHomogeneousOn hy ht
    have hd := (hasFDerivAt_comp_pair_left (((contDiffOn_uncurry_halfSq hF).contDiffAt
      ((hU.prod isOpen_compl_singleton).mem_nhds hmem)).differentiableAt (by simp)))
        |>.differentiableAt
    rw [posDerivHalfSq_def, heq.fderiv_eq, fderiv_const_mul hd]; rfl
  have hvel : fderiv ℝ (fun z ↦ velDerivHalfSq F z (t • y)) x (t • y) =
      t ^ 2 • fderiv ℝ (fun z ↦ velDerivHalfSq F z y) x y := by
    have heq : (fun z ↦ velDerivHalfSq F z (t • y)) =ᶠ[𝓝 x] fun z ↦ t • velDerivHalfSq F z y := by
      filter_upwards [hU.mem_nhds hx] with z hz
      simpa only [velDerivHalfSq_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
        (isPosHomogeneousOn_halfSq (hF.2 z hz).isPosHomogeneousOn).fderiv_smul
          isOpen_compl_singleton LorentzFinsler.isPosCone_compl_singleton_zero
          ((hF.2 z hz).contDiffOn_halfSq.differentiableOn (by simp)) hy ht
    have hd : DifferentiableAt ℝ (fun z ↦ velDerivHalfSq F z y) x :=
      (hasFDerivAt_comp_pair_left (((contDiffOn_uncurry_velDerivHalfSq hU hF).contDiffAt
        ((hU.prod isOpen_compl_singleton).mem_nhds hmem)).differentiableAt (by simp)))
          |>.differentiableAt
    have hsm := (hd.hasFDerivAt.const_smul t).fderiv
    change fderiv ℝ (fun z ↦ t • velDerivHalfSq F z y) x = _ at hsm
    rw [heq.fderiv_eq, hsm, smul_apply, map_smul, smul_smul, ← sq]
  have hrhs : sprayRHS F x (t • y) = t ^ 2 • sprayRHS F x y := by
    rw [sprayRHS_def, sprayRHS_def, hvel, hpos, smul_sub]
  ext i
  simp only [sprayCoeff_apply, hginv, hrhs, smul_apply, smul_eq_mul, WithLp.ofLp_smul,
    Pi.smul_apply, Real.rpow_two]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Smoothness of `nonlinearConn F x` on `{0}ᶜ`. -/
theorem IsSmoothFinslerMetricOn.contDiffOn_nonlinearConn (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ContDiffOn ℝ ∞ (nonlinearConn F x) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) :=
  (hF.contDiffOn_sprayCoeff hU hx).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)

/-- Positive `1`-homogeneity of `nonlinearConn F x` on `{0}ᶜ`. -/
theorem IsSmoothFinslerMetricOn.isPosHomogeneousOn_nonlinearConn (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      (nonlinearConn F x) := by
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, funext (nonlinearConn_def F x)] using
    (hF.isPosHomogeneousOn_sprayCoeff hU hx).fderiv isOpen_compl_singleton
      LorentzFinsler.isPosCone_compl_singleton_zero
      ((hF.contDiffOn_sprayCoeff hU hx).differentiableOn (by simp))

/-- Euler contraction: `nonlinearConn F x y y = 2 • sprayCoeff F x y`. -/
theorem IsSmoothFinslerMetricOn.nonlinearConn_apply_self (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    nonlinearConn F x y y = (2 : ℝ) • sprayCoeff F x y :=
  (hF.isPosHomogeneousOn_sprayCoeff hU hx).fderiv_apply_self hy
    (((hF.contDiffOn_sprayCoeff hU hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp))

/-- Smoothness of `berwaldConn F x` on `{0}ᶜ`. -/
theorem IsSmoothFinslerMetricOn.contDiffOn_berwaldConn (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ContDiffOn ℝ ∞ (berwaldConn F x) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) :=
  (hF.contDiffOn_nonlinearConn hU hx).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)

/-- Symmetry of the Berwald connection `berwaldConn F x y u v = berwaldConn F x y v u`. -/
theorem IsSmoothFinslerMetricOn.berwaldConn_symm (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n)) : berwaldConn F x y u v = berwaldConn F x y v u := by
  have hcd : ContDiffAt ℝ 2 (sprayCoeff F x) y :=
    ((hF.contDiffOn_sprayCoeff hU hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  exact (hcd.isSymmSndFDerivAt (by simp)).eq u v

/-- Positive `0`-homogeneity of `berwaldConn F x` on `{0}ᶜ`. -/
theorem IsSmoothFinslerMetricOn.isPosHomogeneousOn_berwaldConn (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    LorentzFinsler.IsPosHomogeneousOn 0 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      (berwaldConn F x) := by
  simpa only [sub_self, funext (berwaldConn_def F x)] using
    (hF.isPosHomogeneousOn_nonlinearConn hU hx).fderiv isOpen_compl_singleton
      LorentzFinsler.isPosCone_compl_singleton_zero
      ((hF.contDiffOn_nonlinearConn hU hx).differentiableOn (by simp))

/-- Euler contraction: `berwaldConn F x y y = nonlinearConn F x y`. -/
theorem IsSmoothFinslerMetricOn.berwaldConn_apply_self (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    berwaldConn F x y y = nonlinearConn F x y := by
  rw [berwaldConn_def]
  simpa only [one_smul] using (hF.isPosHomogeneousOn_nonlinearConn hU hx).fderiv_apply_self hy
    (((hF.contDiffOn_nonlinearConn hU hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp))

/-- Symmetry of `berwaldCurvature` in its first two arguments. -/
theorem IsSmoothFinslerMetricOn.berwaldCurvature_symm_12 (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    berwaldCurvature F x y u v w = berwaldCurvature F x y v u w := by
  have hcd : ContDiffAt ℝ 2 (nonlinearConn F x) y :=
    ((hF.contDiffOn_nonlinearConn hU hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  exact DFunLike.congr_fun ((hcd.isSymmSndFDerivAt (by simp)).eq u v) w

/-- Symmetry of `berwaldCurvature` in its last two arguments. -/
theorem IsSmoothFinslerMetricOn.berwaldCurvature_symm_23 (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    berwaldCurvature F x y u v w = berwaldCurvature F x y u w v := by
  have hd := ((hF.contDiffOn_berwaldConn hU hx).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hsym : ∀ᶠ z in 𝓝 y, ∀ a b, berwaldConn F x z a b = berwaldConn F x z b a := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz a b
    exact hF.berwaldConn_symm hU hx hz a b
  exact fderiv_bilin_symm_23 hd hsym u v w

/-- Symmetry of `berwaldCurvature` in its first and third arguments. -/
theorem IsSmoothFinslerMetricOn.berwaldCurvature_symm_13 (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    berwaldCurvature F x y u v w = berwaldCurvature F x y w v u := by
  rw [hF.berwaldCurvature_symm_12 hU hx hy, hF.berwaldCurvature_symm_23 hU hx hy,
    hF.berwaldCurvature_symm_12 hU hx hy]

/-- Positive `(-1)`-homogeneity of `berwaldCurvature F x` on `{0}ᶜ`. -/
theorem IsSmoothFinslerMetricOn.isPosHomogeneousOn_berwaldCurvature (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    LorentzFinsler.IsPosHomogeneousOn (-1) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      (berwaldCurvature F x) := by
  simpa only [zero_sub, funext (berwaldCurvature_def F x)] using
    (hF.isPosHomogeneousOn_berwaldConn hU hx).fderiv isOpen_compl_singleton
      LorentzFinsler.isPosCone_compl_singleton_zero
      ((hF.contDiffOn_berwaldConn hU hx).differentiableOn (by simp))

/-- Radial contraction of `berwaldCurvature` vanishes at every nonzero `y`. -/
theorem IsSmoothFinslerMetricOn.berwaldCurvature_apply_self (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    berwaldCurvature F x y y = 0 := by
  rw [berwaldCurvature_def]
  simpa only [zero_smul] using (hF.isPosHomogeneousOn_berwaldConn hU hx).fderiv_apply_self hy
    (((hF.contDiffOn_berwaldConn hU hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp))

private lemma fderiv_mixed_symm_pair {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g (x, y))
    (u v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y' ↦ fderiv ℝ g (x, y') (u, 0)) y v =
      fderiv ℝ (fun z ↦ fderiv ℝ g (z, y) (0, v)) x u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) (x, y) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let ev₁ := ContinuousLinearMap.apply ℝ ℝ (u, (0 : EuclideanSpace ℝ (Fin n)))
  let ev₂ := ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), v)
  have h1 := DFunLike.congr_fun
    (hasFDerivAt_comp_pair_right (ev₁.differentiableAt.comp (x, y) hd)).fderiv v
  have h2 := DFunLike.congr_fun
    (hasFDerivAt_comp_pair_left (ev₂.differentiableAt.comp (x, y) hd)).fderiv u
  rw [(ev₁.hasFDerivAt.comp (x, y) hd.hasFDerivAt).fderiv] at h1
  rw [(ev₂.hasFDerivAt.comp (x, y) hd.hasFDerivAt).fderiv] at h2
  exact h1.trans (((hg.isSymmSndFDerivAt (by simp)).eq (0, v) (u, 0)).trans h2.symm)

private lemma horizDeriv_rhs_val (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y' ↦ sprayRHS F x y' y) y v = 2 * posDerivHalfSq F x y v := by
  let E := EuclideanSpace ℝ (Fin n); let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton; have hmem : (x, y) ∈ S := ⟨hx, hy⟩
  let evy : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ y
  let L : E × E → ℝ := fun p ↦ halfSq (F p.1) p.2
  have hL2 : ContDiffAt ℝ 2 L (x, y) :=
    ((contDiffOn_uncurry_halfSq hF).contDiffAt (hS.mem_nhds hmem)).of_le (by simp)
  have hpos_val : fderiv ℝ (fun y' ↦ posDerivHalfSq F x y' y) y v =
      fderiv ℝ (fun z ↦ velDerivHalfSq F z y v) x y := by
    have hA : (fun y' ↦ posDerivHalfSq F x y' y) =ᶠ[𝓝 y] fun y' ↦ fderiv ℝ L (x, y') (y, 0) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy'
      rw [posDerivHalfSq_eq_comp_inl hU hF hx hy']; rfl
    have hB : (fun z ↦ velDerivHalfSq F z y v) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ L (z, y) (0, v) := by
      filter_upwards [hU.mem_nhds hx] with z hz
      rw [velDerivHalfSq_eq_comp_inr hU hF hz hy]; rfl
    rw [hA.fderiv_eq, hB.fderiv_eq]; exact fderiv_mixed_symm_pair hL2 y v
  let M : E × E → ℝ := fun p ↦ velDerivHalfSq F p.1 p.2 y
  have hM_cd : ContDiffOn ℝ ∞ M S :=
    evy.contDiff.comp_contDiffOn (contDiffOn_uncurry_velDerivHalfSq hU hF)
  have hM2 : ContDiffAt ℝ 2 M (x, y) := (hM_cd.contDiffAt (hS.mem_nhds hmem)).of_le (by simp)
  have hdM : DifferentiableAt ℝ (fderiv ℝ M) (x, y) :=
    (hM2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hM_eq : (fun y' ↦ fderiv ℝ (fun z ↦ velDerivHalfSq F z y') x y' y) =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ M (x, y') (ContinuousLinearMap.inl ℝ E E y') := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy'
    have hmem' : (x, y') ∈ S := ⟨hx, hy'⟩
    have hd := (hasFDerivAt_comp_pair_left (((contDiffOn_uncurry_velDerivHalfSq hU hF).contDiffAt
      (hS.mem_nhds hmem')).differentiableAt (by simp))).differentiableAt
    have h1 := (evy.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    have h2 := (hasFDerivAt_comp_pair_left ((hM_cd.contDiffAt
      (hS.mem_nhds hmem')).differentiableAt (by simp))).fderiv
    exact DFunLike.congr_fun (h1.symm.trans h2) y'
  have hM_diff := (hasFDerivAt_comp_pair_right hdM).differentiableAt
  have hM_fd := hM_diff.hasFDerivAt.clm_apply
    ((ContinuousLinearMap.inl ℝ E E).hasFDerivAt (x := y))
  have hM_val1 : fderiv ℝ (fun y' ↦ fderiv ℝ M (x, y')) y v (y, 0) =
      fderiv ℝ (fun z ↦ velDerivHalfSq F z y v) x y := by
    have h1 := DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ (y, (0 : E))).hasFDerivAt.comp y
      hM_diff.hasFDerivAt).fderiv v
    have hC : (fun z ↦ fderiv ℝ M (z, y) (0, v)) =ᶠ[𝓝 x] fun z ↦ velDerivHalfSq F z y v := by
      filter_upwards [hU.mem_nhds hx] with z hz
      have hFz := hF.2 z hz
      have hfd1 := (hasFDerivAt_comp_pair_right ((hM_cd.contDiffAt
        (hS.mem_nhds (show (z, y) ∈ S from ⟨hz, hy⟩))).differentiableAt (by simp))).fderiv
      have hdgz := ((hFz.contDiffOn_halfSq.fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
        (by simp)).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
      exact (DFunLike.congr_fun (hfd1.symm.trans (evy.hasFDerivAt.comp y hdgz.hasFDerivAt).fderiv)
        v).trans (hFz.fundamentalTensor_apply_self_right hy v)
    exact h1.symm.trans ((fderiv_mixed_symm_pair hM2 y v).trans (DFunLike.congr_fun hC.fderiv_eq y))
  have hM_val2 : fderiv ℝ M (x, y) (v, 0) = 2 * posDerivHalfSq F x y v := by
    have hD : (fun z ↦ M (z, y)) =ᶠ[𝓝 x] fun z ↦ 2 * L (z, y) := by
      filter_upwards [hU.mem_nhds hx] with z hz
      have hFz := hF.2 z hz; change fderiv ℝ (halfSq (F z)) y y = 2 * halfSq (F z) y
      rw [← hFz.fundamentalTensor_apply_self_left hy, hFz.fundamentalTensor_apply_self_self hy,
        two_mul_halfSq]
    have hfD := (hasFDerivAt_comp_pair_left ((hM_cd.contDiffAt (hS.mem_nhds hmem)).differentiableAt
      (by simp))).fderiv
    have hdL := (hasFDerivAt_comp_pair_left (hL2.differentiableAt (by simp))).differentiableAt
    exact DFunLike.congr_fun (hfD.symm.trans (hD.fderiv_eq.trans (fderiv_const_mul hdL 2))) v
  have hd_pos : DifferentiableAt ℝ (fun y' ↦ posDerivHalfSq F x y' y) y :=
    evy.differentiableAt.comp y (hasFDerivAt_comp_pair_right
      (((contDiffOn_uncurry_posDerivHalfSq hU hF).contDiffAt (hS.mem_nhds hmem)).differentiableAt
        (by simp))).differentiableAt
  have hsub := DFunLike.congr_fun
    (fderiv_fun_sub (hM_fd.congr_of_eventuallyEq hM_eq).differentiableAt hd_pos) v
  change fderiv ℝ (fun y' ↦ sprayRHS F x y' y) y v = _ at hsub
  rw [hsub, sub_apply, hM_eq.fderiv_eq, hM_fd.fderiv, hpos_val, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inl_apply, hM_val1, hM_val2]; ring

/-- **Horizontal Derivative of Energy Vanishes (`δ/δx^i (½ F²) = 0`).**
For a smooth Finsler metric `F` on open `U` and `x ∈ U`, `y ≠ 0`, the horizontal derivative
`posDerivHalfSq F x y v - velDerivHalfSq F x y (nonlinearConn F x y v)` vanishes for every `v`. -/
theorem horizDeriv_halfSq_eq_zero (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ halfSq (F z) y) x v -
      fderiv ℝ (halfSq (F x)) y (nonlinearConn F x y v) = 0 := by
  have hFx := hF.2 x hx
  have hG_diff := ((hF.contDiffOn_sprayCoeff hU hx).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hg_diff := (hFx.contDiffOn_fundamentalTensor.contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  let evy : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ y
  have hLHS_fd := evy.hasFDerivAt.comp y
    (hg_diff.hasFDerivAt.clm_apply (hG_diff.hasFDerivAt.const_smul (2 : ℝ)))
  have hLHS_val :
      fderiv ℝ (fun y' ↦ fundamentalTensor (F x) y' ((2 : ℝ) • sprayCoeff F x y') y) y v =
      2 * velDerivHalfSq F x y (nonlinearConn F x y v) := by
    have h1 := DFunLike.congr_fun hLHS_fd.fderiv v
    change fderiv ℝ (fun y' ↦ fundamentalTensor (F x) y' ((2 : ℝ) • sprayCoeff F x y') y) y v = _
      at h1
    rw [h1]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Pi.smul_apply,
      ContinuousLinearMap.flip_apply, evy, ContinuousLinearMap.apply_apply, map_smul, smul_eq_mul]
    have hC0 : fderiv ℝ (fundamentalTensor (F x)) y v (sprayCoeff F x y) y = 0 := by
      have hc := hFx.cartanTensor_apply_self_3 hy v (sprayCoeff F x y)
      rw [cartanTensor_apply] at hc; linarith
    rw [hC0, mul_zero, add_zero, hFx.fundamentalTensor_apply_self_right hy]; rfl
  have heq : (fun y' ↦ fundamentalTensor (F x) y' ((2 : ℝ) • sprayCoeff F x y') y) =ᶠ[𝓝 y]
      fun y' ↦ sprayRHS F x y' y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy'
    exact fundamentalTensor_two_smul_sprayCoeff hFx hy' y
  have heq_val := DFunLike.congr_fun (heq.fderiv_eq (𝕜 := ℝ)) v
  rw [hLHS_val, horizDeriv_rhs_val hU hF hx hy v] at heq_val
  change posDerivHalfSq F x y v - velDerivHalfSq F x y (nonlinearConn F x y v) = 0; linarith
end SmoothSprayProperties
end EuclideanSpray
end SprayAndConnections

/-! ### 4. Shen Distortion and $S$-Curvature -/

section DistortionAndSCurvature
variable {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Shen's distortion `τ(x, y) = log (√det(g(x, y)) / σ_BH(F x))` with respect to the
Busemann--Hausdorff volume density. -/
noncomputable def distortion (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (Real.sqrt (fundamentalMatrix (F x) y).det / busemannHausdorffSigma (F x))
/-- Definitional formula for `FinslerGeometry.distortion`. -/
theorem distortion_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : distortion F x y =
      Real.log (Real.sqrt (fundamentalMatrix (F x) y).det / busemannHausdorffSigma (F x)) := rfl

/-- For a Minkowski norm `F x` and `y ≠ 0`, Shen's distortion splits as
`(1 / 2) * log det(g(x, y)) - log σ_BH(F x)`. -/
theorem IsMinkowskiNorm.distortion_eq_sub {x y : EuclideanSpace ℝ (Fin n)}
    (hFx : IsMinkowskiNorm (F x)) (hy : y ≠ 0) : distortion F x y =
      (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F x) y).det -
        Real.log (busemannHausdorffSigma (F x)) := by
  have hdet_pos := (hFx.fundamentalMatrix_posDef hy).det_pos
  rw [distortion_def, Real.log_div (Real.sqrt_pos.mpr hdet_pos).ne'
    hFx.busemannHausdorffSigma_pos.ne', Real.log_sqrt hdet_pos.le, div_eq_inv_mul, one_div]

/-- Positive `0`-homogeneity of Shen's distortion in the velocity argument `y`. -/
theorem IsMinkowskiNorm.distortion_smul_pos {x y : EuclideanSpace ℝ (Fin n)}
    (hFx : IsMinkowskiNorm (F x)) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    distortion F x (t • y) = distortion F x y := by
  have hg : fundamentalMatrix (F x) (t • y) = fundamentalMatrix (F x) y := by
    simpa only [Real.rpow_zero, one_smul] using hFx.isPosHomogeneousOn_fundamentalMatrix hy ht
  rw [distortion_def, distortion_def, hg]

/-- **Vertical Differential of Distortion (`d^V τ = η`).** For a Minkowski norm `F x` and `y ≠ 0`,
the velocity Fréchet derivative of `distortion F x` at `y` equals `cartanOneForm (F x) y`. -/
theorem IsMinkowskiNorm.fderiv_distortion_eq_cartanOneForm {x y : EuclideanSpace ℝ (Fin n)}
    (hFx : IsMinkowskiNorm (F x)) (hy : y ≠ 0) :
    fderiv ℝ (distortion F x) y = cartanOneForm (F x) y := by
  have heq : distortion F x =ᶠ[𝓝 y] fun v ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F x) v).det -
      Real.log (busemannHausdorffSigma (F x)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with v hv; exact hFx.distortion_eq_sub hv
  rw [heq.fderiv_eq, fderiv_sub_const, cartanOneForm_def]

/-- Shen's $S$-curvature `S(x, y) = G(τ)(x, y) = D(τ)(x, y)(y, -2 • G(x, y))`. -/
noncomputable def sCurvature (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (Function.uncurry (distortion F)) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y)
/-- Definitional formula for `FinslerGeometry.sCurvature`. -/
theorem sCurvature_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : sCurvature F x y =
      fderiv ℝ (Function.uncurry (distortion F)) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y) := rfl

/-- Positive `1`-homogeneity of Shen's $S$-curvature in the velocity argument `y`. -/
theorem IsSmoothFinslerMetricOn.sCurvature_smul_pos {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    sCurvature F x (t • y) = t * sCurvature F x y := by
  let E := EuclideanSpace ℝ (Fin n); let τ : E × E → ℝ := Function.uncurry (distortion F)
  let S : (E × E) ≃L[ℝ] (E × E) :=
    { toFun := fun p ↦ (p.1, t • p.2), invFun := fun p ↦ (p.1, t⁻¹ • p.2)
      map_add' := fun p q ↦ Prod.ext rfl (smul_add t p.2 q.2)
      map_smul' := fun c p ↦ Prod.ext rfl (smul_comm t c p.2)
      left_inv := fun p ↦ Prod.ext rfl (inv_smul_smul₀ ht.ne' p.2)
      right_inv := fun p ↦ Prod.ext rfl (smul_inv_smul₀ ht.ne' p.2)
      continuous_toFun := continuous_fst.prodMk (continuous_snd.const_smul t)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.const_smul t⁻¹) }
  have hτ_inv : (τ ∘ S) =ᶠ[𝓝 (x, y)] τ := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds
      (show (x, y) ∈ U ×ˢ ({(0 : E)}ᶜ : Set E) from ⟨hx, hy⟩)] with p hp
    exact (hF.2 p.1 hp.1).distortion_smul_pos hp.2 ht
  have hG : sprayCoeff F x (t • y) = t ^ 2 • sprayCoeff F x y := by
    simpa only [Real.rpow_two] using hF.isPosHomogeneousOn_sprayCoeff hU hx hy ht
  have hvec : (t • y, -(2 : ℝ) • sprayCoeff F x (t • y)) =
      t • S (y, -(2 : ℝ) • sprayCoeff F x y) :=
    Prod.ext rfl (by
      rw [hG]; simp only [S, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.smul_snd, smul_neg, neg_smul, smul_smul]
      rw [show (-2 * t ^ 2 : ℝ) = -(t * (t * 2)) by ring, neg_smul])
  rw [sCurvature_def, sCurvature_def, hvec]
  by_cases hd : DifferentiableAt ℝ τ (x, y)
  · have hτ_inv' : τ =ᶠ[𝓝 (x, t • y)] τ ∘ S.symm := by
      filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds
        (show (x, t • y) ∈ U ×ˢ ({(0 : E)}ᶜ : Set E) from ⟨hx, smul_ne_zero ht.ne' hy⟩)] with p hp
      change distortion F p.1 p.2 = distortion F p.1 (t⁻¹ • p.2)
      have hp2 : p.2 = t • (t⁻¹ • p.2) := (smul_inv_smul₀ ht.ne' p.2).symm
      conv_lhs => rw [hp2]
      exact (hF.2 p.1 hp.1).distortion_smul_pos (smul_ne_zero (inv_ne_zero ht.ne') hp.2) ht
    have hd_ty : DifferentiableAt ℝ τ (x, t • y) := by
      have hsym_pt : S.symm (x, t • y) = (x, y) := Prod.ext rfl (inv_smul_smul₀ ht.ne' y)
      rw [← hsym_pt] at hd
      exact (hd.comp (x, t • y) S.symm.differentiableAt).congr_of_eventuallyEq hτ_inv'
    have hfd : fderiv ℝ τ (x, y) = (fderiv ℝ τ (x, t • y)).comp S.toContinuousLinearMap := by
      rw [← hτ_inv.fderiv_eq]
      exact (hd_ty.hasFDerivAt.comp (x, y) S.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [map_smul, smul_eq_mul, hfd]; rfl
  · have hnd_ty : ¬ DifferentiableAt ℝ τ (x, t • y) := fun hd_ty ↦
      hd ((hd_ty.comp (x, y) S.toContinuousLinearMap.differentiableAt).congr_of_eventuallyEq
        hτ_inv.symm)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd_ty]; simp
end DistortionAndSCurvature

/-! ### 5. Nonlinear Parallel Transport -/

section NonlinearParallelTransport
variable {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {σ V : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}

/-- A vector field `V : ℝ → ℝⁿ` along a curve `σ : ℝ → ℝⁿ` is *nonlinear parallel* on `I : Set ℝ`
with respect to `F` if `V'(t) = -nonlinearConn F (σ t) (V t) (σ'(t))` for every `t ∈ I`. -/
def IsNonlinearParallel (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ V : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt V (-nonlinearConn F (σ t) (V t) (deriv σ t)) t
/-- Definitional formula for `FinslerGeometry.IsNonlinearParallel`. -/
theorem isNonlinearParallel_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ V : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : IsNonlinearParallel F σ V I =
      (∀ t ∈ I, HasDerivAt V (-nonlinearConn F (σ t) (V t) (deriv σ t)) t) := rfl
@[simp, grind =] theorem isNonlinearParallel_iff : IsNonlinearParallel F σ V I ↔
    ∀ t ∈ I, HasDerivAt V (-nonlinearConn F (σ t) (V t) (deriv σ t)) t := Iff.rfl

/-- Positive scaling stability of nonlinear parallel vector fields. -/
theorem IsNonlinearParallel.smul_pos (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσU : ∀ t ∈ I, σ t ∈ U) (hVne : ∀ t ∈ I, V t ≠ 0) (hp : IsNonlinearParallel F σ V I)
    {c : ℝ} (hc : 0 < c) : IsNonlinearParallel F σ (fun t ↦ c • V t) I := fun t ht ↦ by
  have hN : nonlinearConn F (σ t) (c • V t) = c • nonlinearConn F (σ t) (V t) := by
    simpa only [Real.rpow_one] using
      hF.isPosHomogeneousOn_nonlinearConn hU (hσU t ht) (hVne t ht) hc
  refine ((hp t ht).const_smul c).congr_deriv ?_; rw [hN, smul_apply, smul_neg]

/-- Along any nonzero nonlinear parallel vector field `V` along a differentiable curve `σ`,
`t ↦ halfSq (F (σ t)) (V t)` has derivative `0` at every `t ∈ I`. -/
theorem IsNonlinearParallel.hasDerivAt_halfSq_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσU : ∀ t ∈ I, σ t ∈ U) (hVne : ∀ t ∈ I, V t ≠ 0)
    (hσd : ∀ t ∈ I, DifferentiableAt ℝ σ t) (hp : IsNonlinearParallel F σ V I)
    {t : ℝ} (ht : t ∈ I) : HasDerivAt (fun s ↦ halfSq (F (σ s)) (V s)) 0 t := by
  let E := EuclideanSpace ℝ (Fin n); let L : E × E → ℝ := fun p ↦ halfSq (F p.1) p.2
  have hdL : DifferentiableAt ℝ L (σ t, V t) :=
    ((contDiffOn_uncurry_halfSq hF).contDiffAt ((hU.prod isOpen_compl_singleton).mem_nhds
      (show (σ t, V t) ∈ U ×ˢ ({(0 : E)}ᶜ : Set E) from ⟨hσU t ht, hVne t ht⟩))).differentiableAt
      (by simp)
  have hcomp := hdL.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hσd t ht).hasDerivAt (hp t ht))
  have hzero : fderiv ℝ L (σ t, V t) (deriv σ t, -nonlinearConn F (σ t) (V t) (deriv σ t)) = 0 := by
    have hsplit : (deriv σ t, -nonlinearConn F (σ t) (V t) (deriv σ t)) =
        ContinuousLinearMap.inl ℝ E E (deriv σ t) -
          ContinuousLinearMap.inr ℝ E E (nonlinearConn F (σ t) (V t) (deriv σ t)) :=
      Prod.ext (by simp) (by simp)
    rw [hsplit, map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← posDerivHalfSq_eq_comp_inl hU hF (hσU t ht) (hVne t ht),
      ← velDerivHalfSq_eq_comp_inr hU hF (hσU t ht) (hVne t ht)]
    exact horizDeriv_halfSq_eq_zero hU hF (hσU t ht) (hVne t ht) (deriv σ t)
  exact hcomp.congr_deriv hzero

/-- The derivative of `t ↦ halfSq (F (σ t)) (V t)` vanishes along a nonlinear parallel field. -/
theorem IsNonlinearParallel.deriv_halfSq_eq_zero (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσU : ∀ t ∈ I, σ t ∈ U) (hVne : ∀ t ∈ I, V t ≠ 0) (hσd : ∀ t ∈ I, DifferentiableAt ℝ σ t)
    (hp : IsNonlinearParallel F σ V I) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ halfSq (F (σ s)) (V s)) t = 0 :=
  (hp.hasDerivAt_halfSq_eq_zero hU hF hσU hVne hσd ht).deriv

/-- **Norm Preservation under Nonlinear Parallel Transport.** Along a nonzero nonlinear parallel
vector field `V` on a convex set (interval) `I ⊆ ℝ`, `t ↦ F (σ t) (V t)` is constant on `I`. -/
theorem IsNonlinearParallel.const_norm (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hI : Convex ℝ I) (hσU : ∀ t ∈ I, σ t ∈ U) (hVne : ∀ t ∈ I, V t ≠ 0)
    (hσd : ∀ t ∈ I, DifferentiableAt ℝ σ t) (hp : IsNonlinearParallel F σ V I)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : F (σ t₁) (V t₁) = F (σ t₂) (V t₂) := by
  have hnorm : ‖halfSq (F (σ t₁)) (V t₁) - halfSq (F (σ t₂)) (V t₂)‖ ≤ 0 * ‖t₁ - t₂‖ :=
    hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hp.hasDerivAt_halfSq_eq_zero hU hF hσU hVne hσd ht).hasDerivWithinAt)
      (fun _ _ ↦ norm_zero.le) ht₂ ht₁
  have heq : halfSq (F (σ t₁)) (V t₁) = halfSq (F (σ t₂)) (V t₂) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hnorm))
  have hsq : F (σ t₁) (V t₁) ^ 2 = F (σ t₂) (V t₂) ^ 2 := by
    rw [← two_mul_halfSq, ← two_mul_halfSq, heq]
  have h1 := (hF.2 (σ t₁) (hσU t₁ ht₁)).nonneg (V t₁)
  have h2 := (hF.2 (σ t₂) (hσU t₂ ht₂)).nonneg (V t₂)
  nlinarith [sq_nonneg (F (σ t₁) (V t₁) - F (σ t₂) (V t₂))]
end NonlinearParallelTransport

/-! ### 6. Non-Vacuity and Separating Witnesses -/

section Witnesses

/-- For any real inner-product space, `cartanTensor` of the norm vanishes everywhere. -/
theorem cartanTensor_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : E) :
    cartanTensor (fun z : E ↦ ‖z‖) y = 0 := by
  rw [cartanTensor_def, show fundamentalTensor (fun z : E ↦ ‖z‖) = fun _ ↦ innerSL ℝ from
    funext fundamentalTensor_norm, fderiv_const_apply, smul_zero]
/-- For any real inner-product space, `scaledCartanTensor` of the norm vanishes everywhere. -/
theorem scaledCartanTensor_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) : scaledCartanTensor (fun z : E ↦ ‖z‖) y = 0 := by
  ext u v w; simp [scaledCartanTensor_apply, cartanTensor_norm]
/-- On `EuclideanSpace ℝ (Fin n)`, the fundamental matrix of the Euclidean norm is the identity. -/
theorem fundamentalMatrix_norm {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    fundamentalMatrix (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y = 1 := by
  ext i j
  simp only [fundamentalMatrix_apply, fundamentalTensor_norm_apply, Matrix.one_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.single]
  by_cases h : i = j <;> simp [h]
/-- On `EuclideanSpace ℝ (Fin n)`, `cartanOneForm` of the Euclidean norm vanishes everywhere. -/
theorem cartanOneForm_norm {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    cartanOneForm (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y = 0 := by
  rw [cartanOneForm_def, show (fun v : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * Real.log (fundamentalMatrix (fun z ↦ ‖z‖) v).det) = fun _ ↦ 0 from
    funext fun _ ↦ by rw [fundamentalMatrix_norm, Matrix.det_one, Real.log_one, mul_zero],
    fderiv_const_apply]
/-- On `EuclideanSpace ℝ (Fin n)`, the spray coefficients of the Euclidean metric vanish. -/
theorem sprayCoeff_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    sprayCoeff (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x y = 0 := by
  have hpos : posDerivHalfSq (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x y = 0 :=
    fderiv_const_apply _
  have hvel : fderiv ℝ (fun z ↦ velDerivHalfSq
      (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) z y) x = 0 := fderiv_const_apply _
  ext i; simp [sprayCoeff_apply, sprayRHS_apply, hpos, hvel]
/-- On `EuclideanSpace ℝ (Fin n)`, the nonlinear connection of the Euclidean metric vanishes. -/
theorem nonlinearConn_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    nonlinearConn (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x y = 0 := by
  rw [nonlinearConn_def, show sprayCoeff (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x =
    fun _ ↦ 0 from funext (sprayCoeff_euclidean x), fderiv_const_apply]
/-- On `EuclideanSpace ℝ (Fin n)`, the Berwald connection of the Euclidean metric vanishes. -/
theorem berwaldConn_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    berwaldConn (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x y = 0 := by
  rw [berwaldConn_def, show nonlinearConn (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x =
    fun _ ↦ 0 from funext (nonlinearConn_euclidean x), fderiv_const_apply]
/-- On `EuclideanSpace ℝ (Fin n)`, the Berwald curvature of the Euclidean metric vanishes. -/
theorem berwaldCurvature_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    berwaldCurvature (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x y = 0 := by
  rw [berwaldCurvature_def, show berwaldConn (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x =
    fun _ ↦ 0 from funext (berwaldConn_euclidean x), fderiv_const_apply]
/-- On `EuclideanSpace ℝ (Fin n)`, Shen's distortion of the Euclidean metric vanishes. -/
theorem distortion_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    distortion (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x y = 0 := by
  rw [distortion_def, fundamentalMatrix_norm, Matrix.det_one, Real.sqrt_one,
    busemannHausdorffSigma_norm, div_one, Real.log_one]
/-- On `EuclideanSpace ℝ (Fin n)`, Shen's $S$-curvature of the Euclidean metric vanishes. -/
theorem sCurvature_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    sCurvature (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x y = 0 := by
  rw [sCurvature_def, show Function.uncurry (distortion
    (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖)) = fun _ ↦ 0 from
    funext fun p ↦ distortion_euclidean p.1 p.2, fderiv_const_apply]; rfl
/-- Every constant vector field is nonlinear parallel for the Euclidean metric. -/
theorem isNonlinearParallel_euclidean_const {n : ℕ} (σ : ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsNonlinearParallel (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) σ (fun _ ↦ v) I := by
  intro t _; rw [nonlinearConn_euclidean, zero_apply, neg_zero]; exact hasDerivAt_const t v

/-- Separating witness: real normed spaces of distinct `finrank` cannot carry
Minkowski-equivalent functionals. -/
theorem not_minkowskiEquiv_of_finrank_ne {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (hdim : Module.finrank ℝ E₁ ≠ Module.finrank ℝ E₂) (F₁ : E₁ → ℝ) (F₂ : E₂ → ℝ) :
    ¬ MinkowskiEquiv F₁ F₂ := by
  rintro ⟨L, _⟩; exact hdim L.toLinearEquiv.finrank_eq

/-- Separating witness: the non-reversible Matsumoto Minkowski norm `minkowskiMatsumotoNorm 2 (1/4)`
on `ℝ³` is not Minkowski equivalent to the Euclidean norm on `ℝ³`. -/
theorem not_minkowskiEquiv_matsumoto_norm :
    ¬ MinkowskiEquiv (minkowskiMatsumotoNorm 2 (1 / 4))
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) := by
  rintro ⟨L, hL⟩
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  have heq : minkowskiMatsumotoNorm 2 (1 / 4) e₂ = minkowskiMatsumotoNorm 2 (1 / 4) (-e₂) := by
    rw [← hL e₂, ← hL (-e₂)]; change ‖L e₂‖ = ‖L (-e₂)‖; rw [map_neg, norm_neg]
  exact minkowskiMatsumotoNorm_quarter_nonreversible heq

/-- Non-Riemannian Cartan witness: the Matsumoto Minkowski norm `minkowskiMatsumotoNorm 2 (1/4)`
on `ℝ³` has a nonzero Cartan tensor at some nonzero velocity `y`. -/
theorem exists_cartanTensor_ne_zero_matsumoto :
    ∃ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 ∧
      cartanTensor (minkowskiMatsumotoNorm 2 (1 / 4)) y ≠ 0 := by
  by_contra h; push Not at h
  let F := minkowskiMatsumotoNorm 2 (1 / 4)
  have hF : IsMinkowskiNorm F :=
    (isMinkowskiNorm_minkowskiMatsumotoNorm_iff (by norm_num) (1 / 4)).mpr (by norm_num)
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ Real.cos t • e₂ + Real.sin t • e₀
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := fun t h0 ↦ by
    have h2 : (γ t) 2 = 0 := congrFun (congrArg WithLp.ofLp h0) 2
    have h0' : (γ t) 0 = 0 := congrFun (congrArg WithLp.ofLp h0) 0
    simp only [γ, e₀, e₂, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.single] at h2 h0'
    norm_num at h2 h0'
    have hsc := Real.sin_sq_add_cos_sq t; rw [h0', h2] at hsc; norm_num at hsc
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ fundamentalTensor F (γ s)) 0 t := fun t ↦ by
    have hγd := ((Real.hasDerivAt_cos t).smul_const e₂).add ((Real.hasDerivAt_sin t).smul_const e₀)
    have hgd := (hF.contDiffOn_fundamentalTensor.contDiffAt
      (isOpen_compl_singleton.mem_nhds (hγ_ne t))).differentiableAt (by simp)
    have hfd0 : fderiv ℝ (fundamentalTensor F) (γ t) = 0 := by
      have hc := h (γ t) (hγ_ne t); rw [cartanTensor_def] at hc
      exact (smul_eq_zero.mp hc).resolve_left (by norm_num)
    exact (hgd.hasFDerivAt.comp_hasDerivAt t hγd).congr_deriv (by rw [hfd0, zero_apply])
  have hconst : fundamentalTensor F (γ Real.pi) = fundamentalTensor F (γ 0) :=
    is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ (hderiv t).deriv)
      Real.pi 0
  have hγ0 : γ 0 = e₂ := by simp [γ]
  have hγpi : γ Real.pi = -e₂ := by simp [γ]
  have he₂_ne : e₂ ≠ 0 := by simpa [hγ0] using hγ_ne 0
  have hsq : F (-e₂) ^ 2 = F e₂ ^ 2 := by
    rw [← hF.fundamentalTensor_apply_self_self (neg_ne_zero.mpr he₂_ne),
      ← hF.fundamentalTensor_apply_self_self he₂_ne, ← hγpi, ← hγ0, hconst, hγpi, hγ0]; simp
  have hnn1 := hF.nonneg e₂; have hnn2 := hF.nonneg (-e₂)
  exact minkowskiMatsumotoNorm_quarter_nonreversible (by nlinarith [sq_nonneg (F e₂ - F (-e₂))])

/-- Separating witness: on `ℝ²`, the non-constant linear field `t ↦ t • e₀` is not nonlinear
parallel for the Euclidean metric on `Set.univ`. -/
theorem not_isNonlinearParallel_euclidean_linear (σ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsNonlinearParallel (fun (_ y : EuclideanSpace ℝ (Fin 2)) ↦ ‖y‖) σ
      (fun t ↦ t • EuclideanSpace.single (0 : Fin 2) 1) Set.univ := by
  intro hp
  have h1 := hp 0 (mem_univ 0); rw [nonlinearConn_euclidean, zero_apply, neg_zero] at h1
  have h2 : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) 1) 0 := by
    simpa only [one_smul] using
      (hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) 1)
  have hcoord := congrFun (congrArg WithLp.ofLp (h1.unique h2)) 0
  simp [EuclideanSpace.single] at hcoord

end Witnesses

end FinslerGeometry
