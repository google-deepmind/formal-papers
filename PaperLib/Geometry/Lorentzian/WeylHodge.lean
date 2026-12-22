module

public import PaperLib.Geometry.Lorentzian.SelfDualWeyl
public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalEinstein
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Weyl Hodge Duality, Smoothness, Local-Isometry Naturality, and Real-Part Identities

Nowhere-vanishing conformal rescaling laws, `C^∞` regularity of the Lorentzian volume form, right
Hodge dual, self-dual Weyl curvature, and complex Weyl scalars `a`, `b`, `w`, general
`IsLocalIsometry` and open-submanifold transport, and four-dimensional algebraic Weyl Hodge
duality (`(* W)* = -W` and `Re(a) = W · W / 2` in Lorentzian signature `(3, 1)`).

## References

* A. García-Parrado, *An ideal conformally covariant characterization of the Kerr conformal
  structure*, arXiv:2308.04783 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold
open Riemannian.Tensor Set TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open TauCeti.Manifold.Orientation VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Lorentzian

private lemma finrank_eq_four_of_orientation4 {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) : Module.finrank ℝ E = 4 :=
  o.card_eq.symm.trans (Fintype.card_fin 4)

private lemma finrank_ne_two_of_orientation4 {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) : Module.finrank ℝ E ≠ 2 := by
  have h := finrank_eq_four_of_orientation4 o; omega

/-! ### 1. Conformal Rescaling Laws for Nowhere-Vanishing Factors -/

section ConformalScaleNeZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
  (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)

/-- Nowhere-vanishing conformal rescaling law for `lorentzianVolumeForm`. -/
theorem lorentzianVolumeForm_conformalScaleNeZero
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    lorentzianVolumeForm (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x =
      (Θ x ^ 4) • lorentzianVolumeForm g₀ o x :=
  lorentzianVolumeForm_scale_pointwise o (hΘ_ne x) (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)

/-- Inverse nowhere-vanishing conformal rescaling law for `lorentzianVolumeForm`. -/
theorem lorentzianVolumeForm_conformalScaleNeZero_inv
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    lorentzianVolumeForm g₀ o x =
      (Θ x ^ 4)⁻¹ • lorentzianVolumeForm (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x :=
  lorentzianVolumeForm_scale_pointwise_inv o (hΘ_ne x)
    (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)

omit [FiniteDimensional ℝ E] in
/-- Nowhere-vanishing conformal rescaling law for `bivectorMetricG`. -/
theorem bivectorMetricG_conformalScaleNeZero (x : M) :
    bivectorMetricG g₀ x =
      (Θ x ^ 4)⁻¹ • bivectorMetricG (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) x :=
  bivectorMetricG_scale_pointwise (hΘ_ne x) (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)

/-- Nowhere-vanishing conformal rescaling law for `selfDualMetricG`. -/
theorem selfDualMetricG_conformalScaleNeZero
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    selfDualMetricG g₀ o x =
      ((Θ x : ℂ) ^ 4)⁻¹ • selfDualMetricG (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x :=
  selfDualMetricG_scale_pointwise o (hΘ_ne x) (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)

variable [T2Space M]

/-- Nowhere-vanishing conformal rescaling law for `penroseWeylTensor` (`dim E ≠ 2`). -/
theorem penroseWeylTensor_conformalScaleNeZero (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    penroseWeylTensor (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) x =
      (Θ x ^ 2) • penroseWeylTensor g₀ x := by
  ext u v w z
  simp only [penroseWeylTensor_apply, g₀.weylTensor_conformalScaleNeZero Θ hΘ hΘ_ne hn x,
    LinearMap.smul_apply, smul_eq_mul]; ring

private lemma penroseWeyl_scale4 (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    penroseWeylTensor (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) x =
      (Θ x ^ 2) • penroseWeylTensor g₀ x :=
  penroseWeylTensor_conformalScaleNeZero g₀ Θ hΘ hΘ_ne (finrank_ne_two_of_orientation4 o) x

/-- Nowhere-vanishing conformal rescaling law for `weylRightDual`. -/
theorem weylRightDual_conformalScaleNeZero
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylRightDual (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x =
      (Θ x ^ 2) • weylRightDual g₀ o x :=
  weylRightDual_scale_pointwise o (hΘ_ne x) (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)
    (penroseWeyl_scale4 g₀ Θ hΘ hΘ_ne o x)

/-- Nowhere-vanishing conformal rescaling law for `selfDualWeyl`. -/
theorem selfDualWeyl_conformalScaleNeZero
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    selfDualWeyl g₀ o x =
      ((Θ x : ℂ) ^ 2)⁻¹ • selfDualWeyl (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x :=
  selfDualWeyl_scale_pointwise o (hΘ_ne x) (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)
    (penroseWeyl_scale4 g₀ Θ hΘ hΘ_ne o x)

/-- Nowhere-vanishing conformal invariance of `selfDualWeylCompose`. -/
theorem selfDualWeylCompose_conformalScaleNeZero
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    selfDualWeylCompose g₀ o x =
      selfDualWeylCompose (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x :=
  selfDualWeylCompose_scale_pointwise o (hΘ_ne x) (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)
    (penroseWeyl_scale4 g₀ Θ hΘ hΘ_ne o x)

/-- Nowhere-vanishing conformal rescaling law for `weylScalarA`. -/
theorem weylScalarA_conformalScaleNeZero
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylScalarA g₀ o x =
      (Θ x : ℂ) ^ 4 * weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x :=
  weylScalarA_scale_pointwise o (hΘ_ne x) (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)
    (penroseWeyl_scale4 g₀ Θ hΘ hΘ_ne o x)

/-- Nowhere-vanishing conformal rescaling law for `weylScalarB`. -/
theorem weylScalarB_conformalScaleNeZero
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylScalarB g₀ o x =
      (Θ x : ℂ) ^ 6 * weylScalarB (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x :=
  weylScalarB_scale_pointwise o (hΘ_ne x) (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)
    (penroseWeyl_scale4 g₀ Θ hΘ hΘ_ne o x)

/-- Nowhere-vanishing conformal rescaling law for `weylScalarW`. -/
theorem weylScalarW_conformalScaleNeZero
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylScalarW g₀ o x =
      (Θ x : ℂ) ^ 2 * weylScalarW (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x :=
  weylScalarW_scale_pointwise o (hΘ_ne x) (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)
    (penroseWeyl_scale4 g₀ Θ hΘ hΘ_ne o x)

/-- Nowhere-vanishing conformal invariance of `petrovTensorD`. -/
theorem petrovTensorD_conformalScaleNeZero
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    petrovTensorD g₀ o x = petrovTensorD (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x :=
  petrovTensorD_scale_pointwise o (hΘ_ne x) (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)
    (penroseWeyl_scale4 g₀ Θ hΘ hΘ_ne o x)

end ConformalScaleNeZero

/-! ### 2. Smoothness of Volume Form, Self-Dual Weyl Tensors, and Scalars -/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma contDiffAt_sqrt_abs {u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.sqrt |t|) u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · exact ((Real.contDiffAt_sqrt (neg_ne_zero.mpr hu)).comp u
      contDiffAt_id.neg).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hneg) fun _ ht ↦ by simp only [abs_of_neg ht]; rfl)
  · exact (Real.contDiffAt_sqrt hu).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hpos) fun _ ht ↦ by simp only [abs_of_pos ht])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma contMDiffAt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : M → Matrix ι ι ℝ} {x : M}
    (hA : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ A y i j) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (A y).det) x := by
  classical
  rw [show (fun y : M ↦ (A y).det) =
      fun y ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, A y (σ i) i by
    funext y; rw [Matrix.det_apply]; simp [Units.smul_def]]
  exact contMDiffAt_finsetSum fun σ _ ↦
    contMDiffAt_const.mul (contMDiffAt_finsetProd fun i _ ↦ hA (σ i) i)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma contMDiffAt_complex_mul {f h : M → ℂ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) (hh : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ h x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ f y * h y) x :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := ∞)).comp_contMDiffAt (hf.prodMk_space hh)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma contMDiffAt_complex_inv {f : M → ℂ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) (hx : f x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ (f y)⁻¹) x :=
  ((contDiffAt_inv (𝕜 := ℂ) hx (n := ∞)).restrict_scalars ℝ).comp_contMDiffAt hf

/-- The Lorentzian metric volume `4`-form pairs four `C^∞` vector fields at `x` to a function
`C^∞` at `x`. -/
theorem contMDiffAt_lorentzianVolumeForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    {X₀ X₁ X₂ X₃ : Π y : M, TangentSpace I y} {x : M}
    (h₀ : CMDiffAt ∞ (T% X₀) x) (h₁ : CMDiffAt ∞ (T% X₁) x)
    (h₂ : CMDiffAt ∞ (T% X₂) x) (h₃ : CMDiffAt ∞ (T% X₃) x) :
    ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ lorentzianVolumeForm g o y ![X₀ y, X₁ y, X₂ y, X₃ y]) x := by
  classical
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hbase : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
  let bpos := ((Module.finBasis ℝ E).reindex
    (finCongr (finrank_eq_four_of_orientation4 o))).adjustToOrientation
      (e.mapOrientation (Fin 4) hx (o.orientationAt x))
  have hbpos : bpos.orientation = e.mapOrientation (Fin 4) hx (o.orientationAt x) :=
    Module.Basis.orientation_adjustToOrientation _ _
  have hF (i : Fin 4) : CMDiffAt ∞ (T% (e.localFrame bpos i)) x :=
    (e.contMDiffOn_localFrame_baseSet (n := ∞) bpos i).contMDiffAt hbase
  let Gmat : M → Matrix (Fin 4) (Fin 4) ℝ := fun y ↦
    Matrix.of fun i j ↦ g y (e.localFrame bpos i y) (e.localFrame bpos j y)
  have hG (i j : Fin 4) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ Gmat y i j) x := by
    simpa [Gmat] using
      (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hF i) (hF j))).2
  have hdet_ne : (Gmat x).det ≠ 0 := by
    rw [show Gmat x = (g x).toBilinForm.toMatrix (e.basisAt bpos hx) by
      ext i j; simp [Gmat, LinearMap.BilinForm.toMatrix_apply,
        e.localFrame_apply_of_mem_baseSet bpos hx]]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (e.basisAt bpos hx)).1
      (g.nondegenerate x)
  have hsqrt := (contDiffAt_sqrt_abs hdet_ne).contMDiffAt.comp x (contMDiffAt_matrix_det hG)
  have hvec : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (Matrix.of fun i j : Fin 4 ↦
      e.localFrameCoeff I bpos i y (![X₀, X₁, X₂, X₃] j y)).det) x :=
    contMDiffAt_matrix_det fun i j ↦
      contMDiffAt_localFrameCoeff bpos hx (by fin_cases j <;> assumption) i
  refine (hsqrt.mul hvec).congr_of_eventuallyEq ?_
  have hconst := o.toVectorBundleOrientation.eventually_mapOrientation_eq
    (by simp [finrank_eq_four_of_orientation4 o]) e hx
  simp only [TauCeti.Manifold.Orientation.toVectorBundleOrientation_apply] at hconst
  filter_upwards [hconst, hbase] with y hy_ori hyb
  have hby : (e.basisAt bpos hyb).orientation = o.orientationAt y := by
    rw [Trivialization.basisAt, Module.Basis.orientation_map, hbpos, ← hy_ori hyb,
      Trivialization.mapOrientation_apply, ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]
  rw [lorentzianVolumeForm_eq_of_orientation g o y (e.basisAt bpos hyb) hby]
  simp only [Pi.mul_apply, Function.comp_apply, smul_apply, smul_eq_mul, Module.Basis.det_apply]
  congr 1
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ Real.sqrt |M.det|) <| by
      ext i j; simp [Gmat, LinearMap.BilinForm.toMatrix_apply,
        e.localFrame_apply_of_mem_baseSet bpos hyb]
  · exact congrArg Matrix.det <| by
      ext i j
      have hv : ![X₀ y, X₁ y, X₂ y, X₃ y] j = ![X₀, X₁, X₂, X₃] j y := by fin_cases j <;> rfl
      rw [Module.Basis.toMatrix_apply, hv,
        ← e.localFrameCoeff_apply_of_mem_baseSet (I := I) bpos hyb]; rfl

omit [FiniteDimensional ℝ E] in
/-- `bivectorMetricG` pairs four `C^∞` vector fields at `x` to a function `C^∞` at `x`. -/
theorem contMDiffAt_bivectorMetricG_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {X₀ X₁ X₂ X₃ : Π y : M, TangentSpace I y} {x : M}
    (h₀ : CMDiffAt ∞ (T% X₀) x) (h₁ : CMDiffAt ∞ (T% X₁) x)
    (h₂ : CMDiffAt ∞ (T% X₂) x) (h₃ : CMDiffAt ∞ (T% X₃) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ bivectorMetricG g y (X₀ y) (X₁ y) (X₂ y) (X₃ y)) x := by
  have hg {A B : Π y : M, TangentSpace I y} (hA : CMDiffAt ∞ (T% A) x)
      (hB : CMDiffAt ∞ (T% B) x) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g y (A y) (B y)) x := by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ hA hB)).2
  simp only [bivectorMetricG_apply]
  exact ((hg h₀ h₂).mul (hg h₁ h₃)).sub ((hg h₀ h₃).mul (hg h₁ h₂))

/-- `selfDualMetricG` pairs four `C^∞` vector fields at `x` to a complex function `C^∞` at `x`. -/
theorem contMDiffAt_selfDualMetricG_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    {X₀ X₁ X₂ X₃ : Π y : M, TangentSpace I y} {x : M}
    (h₀ : CMDiffAt ∞ (T% X₀) x) (h₁ : CMDiffAt ∞ (T% X₁) x)
    (h₂ : CMDiffAt ∞ (T% X₂) x) (h₃ : CMDiffAt ∞ (T% X₃) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y ↦ selfDualMetricG g o y (X₀ y) (X₁ y) (X₂ y) (X₃ y)) x := by
  simp only [selfDualMetricG_apply]
  exact contMDiffAt_complex_mul contMDiffAt_const
    ((contMDiffAt_complex_mul contMDiffAt_const.neg (Complex.ofRealCLM.contDiff.comp_contMDiffAt
      (contMDiffAt_lorentzianVolumeForm_apply g o h₀ h₁ h₂ h₃))).add
      (Complex.ofRealCLM.contDiff.comp_contMDiffAt
        (contMDiffAt_bivectorMetricG_apply g h₀ h₁ h₂ h₃)))

private def localChartCoordCLM {a : M} (i : Fin (Module.finrank ℝ E)) (y : M) :
    TangentSpace I y →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp
    ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ y)

private lemma localChartCoordCLM_frame (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) (i j : Fin (Module.finrank ℝ E)) :
    localChartCoordCLM (I := I) (a := a) i y (chartLocalFrame (I := I) a j y) =
      if i = j then 1 else 0 := by
  rw [localChartCoordCLM, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    chartLocalFrame_def, TauCeti.Manifold.continuousLinearMapAt_localFrame (Module.finBasis ℝ E)
      hy j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

private def localMetricDualFrame (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M)
    (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
  g.sharp y (localChartCoordCLM (I := I) (a := a) i y)

private lemma chartLocalFrame_eq_basisAt (x : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) (i : Fin (Module.finrank ℝ E)) :
    chartLocalFrame (I := I) x i y =
      (trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E) hy i := by
  simpa only using chartLocalFrame_apply_of_mem_chart_source (I := I) x
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hy) i

private lemma dualBasis_eq_localMetricDualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) :
    ((g y).toBilinForm.dualBasis (g.nondegenerate y)
      ((trivializationAt E (TangentSpace I) a).basisAt (Module.finBasis ℝ E) hy) :
      Fin (Module.finrank ℝ E) → TangentSpace I y) = fun i ↦ localMetricDualFrame g a i y := by
  refine (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate y) _ _).2 fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ← chartLocalFrame_eq_basisAt a hy j,
    localMetricDualFrame, g.apply_sharp_apply, ContinuousLinearMap.coe_coe,
    localChartCoordCLM_frame a hy i j]
  split_ifs <;> simp_all

private lemma contMDiffOn_localMetricDualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (localMetricDualFrame g a i y))
      (trivializationAt E (TangentSpace I) a).baseSet :=
  let e := trivializationAt E (TangentSpace I) a
  let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) a
  g.contMDiffOn_sharp le_rfl <|
    TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e')
      (Module.finBasis ℝ E) contMDiffOn_id
      (fun _ hy ↦ ⟨hy, by simp [e', Bundle.Trivial.eq_trivialization]⟩) fun j y hy ↦
      contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id,
        (contMDiffWithinAt_const (c := if i = j then (1 : ℝ) else 0)).congr
          (fun z hz ↦ by simp [Bundle.Trivial.eq_trivialization, e, ← chartLocalFrame_def,
            localChartCoordCLM_frame a hz i j])
          (by simp [Bundle.Trivial.eq_trivialization, e, ← chartLocalFrame_def,
            localChartCoordCLM_frame a hy i j])⟩

omit [FiniteDimensional ℝ E] in
private lemma nhds_baseSet (x : M) : (trivializationAt E (TangentSpace I) x).baseSet ∈ 𝓝 x :=
  (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x)

private lemma contMDiffAt_chartLocalFrame (x : M) (m : Fin (Module.finrank ℝ E)) :
    CMDiffAt ∞ (T% (chartLocalFrame (I := I) x m)) x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact (contMDiffOn_chartLocalFrame (I := I) (n := ∞) x m).contMDiffAt (nhds_baseSet (I := I) x)

private lemma contMDiffAt_localMetricDualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (m : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (T% (localMetricDualFrame g x m)) x :=
  (contMDiffOn_localMetricDualFrame g x m).contMDiffAt (nhds_baseSet (I := I) x)

variable [T2Space M]

/-- `penroseWeylTensor` pairs four `C^∞` vector fields at `x` to a function `C^∞` at `x`. -/
theorem contMDiffAt_penroseWeylTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {X₀ X₁ X₂ X₃ : Π y : M, TangentSpace I y} {x : M}
    (h₀ : CMDiffAt ∞ (T% X₀) x) (h₁ : CMDiffAt ∞ (T% X₁) x)
    (h₂ : CMDiffAt ∞ (T% X₂) x) (h₃ : CMDiffAt ∞ (T% X₃) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ penroseWeylTensor g y (X₀ y) (X₁ y) (X₂ y) (X₃ y)) x := by
  simpa only [penroseWeylTensor_apply] using
    (g.contMDiffAt_weylTensor_apply g.leviCivitaConnection h₀ h₁ h₂ h₃).neg

/-- `weylRightDual` pairs four `C^∞` vector fields at `x` to a function `C^∞` at `x`. -/
theorem contMDiffAt_weylRightDual_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    {X₀ X₁ X₂ X₃ : Π y : M, TangentSpace I y} {x : M}
    (h₀ : CMDiffAt ∞ (T% X₀) x) (h₁ : CMDiffAt ∞ (T% X₁) x)
    (h₂ : CMDiffAt ∞ (T% X₂) x) (h₃ : CMDiffAt ∞ (T% X₃) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ weylRightDual g o y (X₀ y) (X₁ y) (X₂ y) (X₃ y)) x := by
  let F := chartLocalFrame (I := I) x; let D := localMetricDualFrame g x
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ (1 / 2 : ℝ) * ∑ p, ∑ q,
        lorentzianVolumeForm g o y ![X₂ y, X₃ y, F p y, F q y] *
          penroseWeylTensor g y (X₀ y) (X₁ y) (D p y) (D q y)) x :=
    contMDiffAt_const.mul (contMDiffAt_finsetSum fun p _ ↦ contMDiffAt_finsetSum fun q _ ↦
      (contMDiffAt_lorentzianVolumeForm_apply g o h₂ h₃ (contMDiffAt_chartLocalFrame x p)
        (contMDiffAt_chartLocalFrame x q)).mul
        (contMDiffAt_penroseWeylTensor_apply g h₀ h₁ (contMDiffAt_localMetricDualFrame g x p)
          (contMDiffAt_localMetricDualFrame g x q)))
  refine hsum.congr_of_eventuallyEq (eventually_of_mem (nhds_baseSet (I := I) x) fun y hy ↦ ?_)
  dsimp only; rw [weylRightDual_eq_sum_dualBasis g o y
    ((trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E) hy)]
  congr 1; iterate 2 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp only [F, D, chartLocalFrame_eq_basisAt x hy,
    congrFun (dualBasis_eq_localMetricDualFrame g x hy)]

/-- `selfDualWeyl` pairs four `C^∞` vector fields at `x` to a complex function `C^∞` at `x`. -/
theorem contMDiffAt_selfDualWeyl_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    {X₀ X₁ X₂ X₃ : Π y : M, TangentSpace I y} {x : M}
    (h₀ : CMDiffAt ∞ (T% X₀) x) (h₁ : CMDiffAt ∞ (T% X₁) x)
    (h₂ : CMDiffAt ∞ (T% X₂) x) (h₃ : CMDiffAt ∞ (T% X₃) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ selfDualWeyl g o y (X₀ y) (X₁ y) (X₂ y) (X₃ y)) x := by
  simp only [selfDualWeyl_apply]
  exact contMDiffAt_complex_mul contMDiffAt_const
    ((Complex.ofRealCLM.contDiff.comp_contMDiffAt
      (contMDiffAt_penroseWeylTensor_apply g h₀ h₁ h₂ h₃)).sub
      (contMDiffAt_complex_mul contMDiffAt_const (Complex.ofRealCLM.contDiff.comp_contMDiffAt
        (contMDiffAt_weylRightDual_apply g o h₀ h₁ h₂ h₃))))

/-- Smoothness (`C^∞`) of the quadratic complex Weyl scalar `weylScalarA`. -/
theorem contMDiff_weylScalarA
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (weylScalarA g o) := fun x ↦ by
  let F := chartLocalFrame (I := I) x; let D := localMetricDualFrame g x
  have hF := contMDiffAt_chartLocalFrame (I := I) x
  have hD := contMDiffAt_localMetricDualFrame g x
  have hsum : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y ↦ ∑ i, ∑ j, ∑ k, ∑ l,
        selfDualWeyl g o y (D i y) (D j y) (D k y) (D l y) *
          selfDualWeyl g o y (F i y) (F j y) (F k y) (F l y)) x :=
    contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_finsetSum fun j _ ↦
      contMDiffAt_finsetSum fun k _ ↦ contMDiffAt_finsetSum fun l _ ↦
        contMDiffAt_complex_mul (contMDiffAt_selfDualWeyl_apply g o (hD i) (hD j) (hD k) (hD l))
          (contMDiffAt_selfDualWeyl_apply g o (hF i) (hF j) (hF k) (hF l))
  refine hsum.congr_of_eventuallyEq (eventually_of_mem (nhds_baseSet (I := I) x) fun y hy ↦ ?_)
  dsimp only; rw [weylScalarA_eq_sum_dualBasis g o y
    ((trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E) hy)]
  iterate 4 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp only [F, D, chartLocalFrame_eq_basisAt x hy,
    congrFun (dualBasis_eq_localMetricDualFrame g x hy)]

/-- Continuity of `weylScalarA`. -/
theorem continuous_weylScalarA (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) : Continuous (weylScalarA g o) :=
  (contMDiff_weylScalarA g o).continuous

/-- Smoothness (`C^∞`) of the cubic complex Weyl scalar `weylScalarB`. -/
theorem contMDiff_weylScalarB
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (weylScalarB g o) := fun x ↦ by
  let F := chartLocalFrame (I := I) x; let D := localMetricDualFrame g x
  have hF := contMDiffAt_chartLocalFrame (I := I) x
  have hD := contMDiffAt_localMetricDualFrame g x
  have hsum : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y ↦ ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
        selfDualWeyl g o y (D i y) (D j y) (F k y) (F l y) *
          selfDualWeyl g o y (D k y) (D l y) (F m y) (F n y) *
          selfDualWeyl g o y (D m y) (D n y) (F i y) (F j y)) x :=
    contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_finsetSum fun j _ ↦
      contMDiffAt_finsetSum fun k _ ↦ contMDiffAt_finsetSum fun l _ ↦
        contMDiffAt_finsetSum fun m _ ↦ contMDiffAt_finsetSum fun n _ ↦
          contMDiffAt_complex_mul
            (contMDiffAt_complex_mul
              (contMDiffAt_selfDualWeyl_apply g o (hD i) (hD j) (hF k) (hF l))
              (contMDiffAt_selfDualWeyl_apply g o (hD k) (hD l) (hF m) (hF n)))
            (contMDiffAt_selfDualWeyl_apply g o (hD m) (hD n) (hF i) (hF j))
  refine hsum.congr_of_eventuallyEq (eventually_of_mem (nhds_baseSet (I := I) x) fun y hy ↦ ?_)
  dsimp only; rw [weylScalarB_eq_sum_dualBasis g o y
    ((trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E) hy)]
  iterate 6 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp only [F, D, chartLocalFrame_eq_basisAt x hy,
    congrFun (dualBasis_eq_localMetricDualFrame g x hy)]

/-- Continuity of `weylScalarB`. -/
theorem continuous_weylScalarB (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) : Continuous (weylScalarB g o) :=
  (contMDiff_weylScalarB g o).continuous

/-- Smoothness (`C^∞`) of `weylScalarW` at every point where `weylScalarA g o x ≠ 0`. -/
theorem contMDiffAt_weylScalarW (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M} (ha : weylScalarA g o x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (weylScalarW g o) x := by
  rw [show weylScalarW g o = fun y ↦ -weylScalarB g o y * (2 * weylScalarA g o y)⁻¹ by
    funext y; rw [weylScalarW_def, div_eq_mul_inv]]
  exact contMDiffAt_complex_mul (contMDiff_weylScalarB g o x).neg
    (contMDiffAt_complex_inv
      (contMDiffAt_complex_mul contMDiffAt_const (contMDiff_weylScalarA g o x))
      (mul_ne_zero two_ne_zero ha))

/-- Continuity of `weylScalarW` on `{x : M | weylScalarA g o x ≠ 0}`. -/
theorem continuousOn_weylScalarW (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) :
    ContinuousOn (weylScalarW g o) {x : M | weylScalarA g o x ≠ 0} := by
  rw [show weylScalarW g o = fun y ↦ -weylScalarB g o y / (2 * weylScalarA g o y) by
    funext; exact weylScalarW_def g o _]
  exact (continuous_weylScalarB g o).continuousOn.neg.div
    (continuousOn_const.mul (continuous_weylScalarA g o).continuousOn)
    fun _ hx ↦ mul_ne_zero two_ne_zero hx

end Smoothness

/-! ### 3. General `IsLocalIsometry` and Open-Submanifold Transport -/

section LocalIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
  {f : M → N}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N] in
private lemma basis_map_apply_mfderiv {ι : Type*} {x : M}
    {e : TangentSpace I x ≃L[ℝ] TangentSpace J (f x)}
    (he : (e : TangentSpace I x →L[ℝ] TangentSpace J (f x)) = mfderiv I J f x)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (i : ι) :
    (b.map e.toLinearEquiv) i = mfderiv I J f x (b i) := by
  simp [← he]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma dualBasis_isLocalIsometry {ι : Type*} [Finite ι] [DecidableEq ι]
    (hf : g.IsLocalIsometry g' f) (x : M) (e : TangentSpace I x ≃L[ℝ] TangentSpace J (f x))
    (he : (e : TangentSpace I x →L[ℝ] TangentSpace J (f x)) = mfderiv I J f x)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (i : ι) :
    mfderiv I J f x (((g x).toBilinForm.dualBasis (g.nondegenerate x) b) i) =
      ((g' (f x)).toBilinForm.dualBasis (g'.nondegenerate (f x)) (b.map e.toLinearEquiv)) i := by
  let _ := Fintype.ofFinite ι
  refine congrFun (((LinearMap.BilinForm.dualBasis_eq_iff (g'.nondegenerate (f x))
    (b.map e.toLinearEquiv)
    (fun j ↦ mfderiv I J f x (((g x).toBilinForm.dualBasis (g.nondegenerate x) b) j))).2
    fun j k ↦ ?_).symm) i
  rw [ContinuousLinearMap.toBilinForm_apply, basis_map_apply_mfderiv he b k, hf.apply_mfderiv]
  exact (g x).toBilinForm.apply_dualBasis_left (g.nondegenerate x) b j k

/-- Local isometries preserve `lorentzianVolumeForm` at orientation-preserving points. -/
theorem lorentzianVolumeForm_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4))
    {x : M} (ho : IsOrientationPreservingAt o o' f x) (v : Fin 4 → TangentSpace I x) :
    lorentzianVolumeForm g o x v =
      lorentzianVolumeForm g' o' (f x) (fun i ↦ mfderiv I J f x (v i)) := by
  obtain ⟨e, he, hori⟩ :=
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff o o' f x).mp ho
  let b := (Module.finBasisOfFinrankEq ℝ (TangentSpace I x)
    (by simpa using o.finrank_tangentSpace_eq x)).adjustToOrientation (o.orientationAt x)
  have hb : b.orientation = o.orientationAt x := Module.Basis.orientation_adjustToOrientation _ _
  rw [lorentzianVolumeForm_eq_of_orientation g o x b hb,
    lorentzianVolumeForm_eq_of_orientation g' o' (f x) (b.map e.toLinearEquiv)
      (by rw [Module.Basis.orientation_map, hb, hori])]
  simp only [smul_apply, smul_eq_mul, Module.Basis.det_apply]
  congr 1
  · exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ ↦ Real.sqrt |A.det|) <| by
      ext i j; simp only [LinearMap.BilinForm.toMatrix_apply,
        ContinuousLinearMap.toBilinForm_apply, basis_map_apply_mfderiv he b, hf.apply_mfderiv]
  · exact congrArg Matrix.det <| by
      ext i j; rw [Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply, ← he]
      simp only [Module.Basis.map_repr, LinearEquiv.trans_apply]
      congr 2; exact (e.symm_apply_apply (v j)).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Local isometries preserve `bivectorMetricG`. -/
theorem bivectorMetricG_isLocalIsometry (hf : g.IsLocalIsometry g' f) (x : M)
    (a b c d : TangentSpace I x) :
    bivectorMetricG g x a b c d =
      bivectorMetricG g' (f x) (mfderiv I J f x a) (mfderiv I J f x b)
        (mfderiv I J f x c) (mfderiv I J f x d) := by
  simp only [bivectorMetricG_apply, hf.apply_mfderiv]

/-- Local isometries preserve `selfDualMetricG` at orientation-preserving points. -/
theorem selfDualMetricG_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4))
    {x : M} (ho : IsOrientationPreservingAt o o' f x) (a b c d : TangentSpace I x) :
    selfDualMetricG g o x a b c d =
      selfDualMetricG g' o' (f x) (mfderiv I J f x a) (mfderiv I J f x b)
        (mfderiv I J f x c) (mfderiv I J f x d) := by
  have hvec : (fun i : Fin 4 ↦ mfderiv I J f x (![a, b, c, d] i)) =
      ![mfderiv I J f x a, mfderiv I J f x b, mfderiv I J f x c, mfderiv I J f x d] := by
    ext i; fin_cases i <;> rfl
  simp only [selfDualMetricG_apply, lorentzianVolumeForm_isLocalIsometry hf o o' ho ![a, b, c, d],
    hvec, bivectorMetricG_isLocalIsometry hf]

private lemma curvatureOperator_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    {X Y Z : Π y : N, TangentSpace J y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mfderiv I J f x (g.leviCivitaConnection.curvatureOperator
        (VectorField.mpullback I J f X) (VectorField.mpullback I J f Y)
        (VectorField.mpullback I J f Z) x) =
      g'.leviCivitaConnection.curvatureOperator X Y Z (f x) := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hlc' := g'.isLeviCivitaConnection_leviCivitaConnection
  have hZd : MDiff (T% Z) := hZ.mdifferentiable (by simp)
  have hpull {W : Π y : N, TangentSpace J y} :
      (fun y : M ↦ g.leviCivitaConnection (VectorField.mpullback I J f Z) y
          (VectorField.mpullback I J f W y)) =
        VectorField.mpullback I J f (fun y ↦ g'.leviCivitaConnection Z y (W y)) :=
    funext fun y ↦ hf.mpullback_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hZd (f y))
  have hsmooth {W : Π y : N, TangentSpace J y} (hW : CMDiff ∞ (T% W)) :=
    (g'.leviCivitaConnection.contMDiff_apply hW (by simpa using hZ)).mdifferentiable (by simp)
  have hbracket : mlieBracket I (VectorField.mpullback I J f X)
        (VectorField.mpullback I J f Y) x =
      VectorField.mpullback I J f (mlieBracket J X Y) x := by
    let _ := IsManifold.of_le (I := I) (M := M) (m := minSmoothness ℝ 2) (n := ∞) (by simp)
    let _ := IsManifold.of_le (I := J) (M := N) (m := minSmoothness ℝ 2) (n := ∞) (by simp)
    exact (mpullback_mlieBracket (hX.mdifferentiable (by simp) (f x))
      (hY.mdifferentiable (by simp) (f x)) hf.contMDiff.contMDiffAt (by simp)).symm
  rw [curvatureOperator_apply, curvatureOperator_apply, hpull, hpull, hbracket, map_sub, map_sub,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hsmooth hY (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hsmooth hX (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hZd (f x)),
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]

variable [T2Space M] [T2Space N]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma exists_contMDiff_mpullback (hf : g.IsLocalIsometry g' f) {x : M}
    (u : TangentSpace I x) :
    ∃ X : Π y : N, TangentSpace J y, CMDiff ∞ (T% X) ∧
      VectorField.mpullback I J f X x = u ∧ X (f x) = mfderiv I J f x u := by
  obtain ⟨X, hX, hXu⟩ := exists_contMDiff_section_eq J F ∞ (mfderiv I J f x u)
  exact ⟨X, hX, (hf.isInvertible_mfderiv x).injective
    (by rw [hf.mfderiv_apply_mpullback, hXu]), hXu⟩

/-- Local isometries preserve the lowered `(0, 4)` Riemann curvature tensor. -/
theorem riemannTensor_isLocalIsometry (hf : g.IsLocalIsometry g' f) (x : M)
    (u v w z : TangentSpace I x) :
    g.riemannTensor g.leviCivitaConnection x u v w z =
      g'.riemannTensor g'.leviCivitaConnection (f x)
        (mfderiv I J f x u) (mfderiv I J f x v)
        (mfderiv I J f x w) (mfderiv I J f x z) := by
  obtain ⟨X, hX, hXu, hXf⟩ := exists_contMDiff_mpullback hf u
  obtain ⟨Y, hY, hYv, hYf⟩ := exists_contMDiff_mpullback hf v
  obtain ⟨Z, hZ, hZw, hZf⟩ := exists_contMDiff_mpullback hf w
  let hm {W : Π y : N, TangentSpace J y} (hW : CMDiff ∞ (T% W)) :=
    hW.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (by simp)
  rw [riemannTensor_apply, riemannTensor_apply, ← hf.apply_mfderiv x, ← hXf, ← hYf, ← hZf,
    ← hXu, ← hYv, ← hZw, g.leviCivitaConnection.curvatureTensor_apply x (hm hX) (hm hY) (hm hZ),
    curvatureOperator_isLocalIsometry hf hX hY hZ x,
    ← g'.leviCivitaConnection.curvatureTensor_apply (f x) hX hY hZ]

/-- Local isometries preserve the Levi-Civita Ricci tensor. -/
theorem ricciTensor_isLocalIsometry (hf : g.IsLocalIsometry g' f) (x : M)
    (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v =
      g'.leviCivitaConnection.ricciTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.ricciTensor_eq_sum_riemannTensor_dualBasis _ x b u v,
    g'.ricciTensor_eq_sum_riemannTensor_dualBasis _ (f x) (b.map e.toLinearEquiv)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [riemannTensor_isLocalIsometry hf,
    dualBasis_isLocalIsometry hf x e he b, basis_map_apply_mfderiv he b]

/-- Local isometries preserve scalar curvature. -/
theorem scalarCurvature_isLocalIsometry (hf : g.IsLocalIsometry g' f) (x : M) :
    g.scalarCurvature g.leviCivitaConnection x =
      g'.scalarCurvature g'.leviCivitaConnection (f x) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.scalarCurvature_def, g'.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g'.nondegenerate (f x)) _
      (b.map e.toLinearEquiv)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [ricciTensor_isLocalIsometry hf,
    dualBasis_isLocalIsometry hf x e he b, basis_map_apply_mfderiv he b]

/-- Local isometries preserve the Schouten tensor. -/
theorem schoutenTensor_isLocalIsometry (hf : g.IsLocalIsometry g' f) (x : M)
    (u v : TangentSpace I x) :
    g.schoutenTensor g.leviCivitaConnection x u v =
      g'.schoutenTensor g'.leviCivitaConnection (f x)
        (mfderiv I J f x u) (mfderiv I J f x v) := by
  obtain ⟨e, _⟩ := hf.isInvertible_mfderiv x
  simp only [schoutenTensor_apply, e.toLinearEquiv.finrank_eq, ricciTensor_isLocalIsometry hf,
    scalarCurvature_isLocalIsometry hf, hf.apply_mfderiv]

/-- Local isometries preserve the `(0, 4)` Weyl curvature tensor. -/
theorem weylTensor_isLocalIsometry (hf : g.IsLocalIsometry g' f) (x : M)
    (u v w z : TangentSpace I x) :
    g.weylTensor g.leviCivitaConnection x u v w z =
      g'.weylTensor g'.leviCivitaConnection (f x)
        (mfderiv I J f x u) (mfderiv I J f x v)
        (mfderiv I J f x w) (mfderiv I J f x z) := by
  simp only [weylTensor_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    riemannTensor_isLocalIsometry hf, schoutenTensor_isLocalIsometry hf, hf.apply_mfderiv]

/-- Local isometries preserve the quadratic Weyl scalar `weylScalar`. -/
theorem weylScalar_isLocalIsometry (hf : g.IsLocalIsometry g' f) (x : M) :
    g.weylScalar x = g'.weylScalar (f x) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.weylScalar_eq_sum_dualBasis x b,
    g'.weylScalar_eq_sum_dualBasis (f x) (b.map e.toLinearEquiv)]
  iterate 4 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp only [weylTensor_isLocalIsometry hf, dualBasis_isLocalIsometry hf x e he b,
    basis_map_apply_mfderiv he b]

/-- Local isometries preserve `derivSchoutenTensor`. -/
theorem derivSchoutenTensor_isLocalIsometry (hf : g.IsLocalIsometry g' f) (x : M)
    (u v w : TangentSpace I x) :
    g.derivSchoutenTensor g.leviCivitaConnection x u v w =
      g'.derivSchoutenTensor g'.leviCivitaConnection (f x)
        (mfderiv I J f x u) (mfderiv I J f x v) (mfderiv I J f x w) := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hlc' := g'.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨X, hX, hXu, hXf⟩ := exists_contMDiff_mpullback hf u
  obtain ⟨Y, hY, hYv, hYf⟩ := exists_contMDiff_mpullback hf v
  have hm {W : Π y : N, TangentSpace J y} (hW : CMDiff ∞ (T% W)) :=
    hW.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (by simp)
  have hXf' := (hX (f x)).mdifferentiableAt (by simp)
  have hYf' := (hY (f x)).mdifferentiableAt (by simp)
  have hfun : (fun y : M ↦ g.schoutenTensor g.leviCivitaConnection y
        (VectorField.mpullback I J f X y) (VectorField.mpullback I J f Y y)) =
      (fun z : N ↦ g'.schoutenTensor g'.leviCivitaConnection z (X z) (Y z)) ∘ f :=
    funext fun y ↦ by simp only [Function.comp_apply, schoutenTensor_isLocalIsometry hf,
      hf.mfderiv_apply_mpullback]
  have hd_comp := congr($(mvfderiv_comp x
    (g'.mdifferentiableAt_schoutenTensor_apply g'.leviCivitaConnection hXf' hYf')
    (hf.contMDiff.mdifferentiableAt (by simp))) w)
  simp only [← hfun, ContinuousLinearMap.comp_apply] at hd_comp
  rw [← hXf, ← hYf, ← hXu, ← hYv,
    g.derivSchoutenTensor_apply _ ((hm hX x).mdifferentiableAt (by simp))
      ((hm hY x).mdifferentiableAt (by simp)) w,
    g'.derivSchoutenTensor_apply _ hXf' hYf', hd_comp]
  simp only [schoutenTensor_isLocalIsometry hf, hf.mfderiv_apply_mpullback,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' hXf' w,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' hYf' w]

/-- Local isometries preserve the Cotton tensor. -/
theorem cottonTensor_isLocalIsometry (hf : g.IsLocalIsometry g' f) (x : M)
    (u v w : TangentSpace I x) :
    g.cottonTensor g.leviCivitaConnection x u v w =
      g'.cottonTensor g'.leviCivitaConnection (f x)
        (mfderiv I J f x u) (mfderiv I J f x v) (mfderiv I J f x w) := by
  simp only [cottonTensor_apply, derivSchoutenTensor_isLocalIsometry hf]

/-- Local isometries preserve `penroseWeylTensor`. -/
theorem penroseWeylTensor_isLocalIsometry (hf : g.IsLocalIsometry g' f) (x : M)
    (a b c d : TangentSpace I x) :
    penroseWeylTensor g x a b c d =
      penroseWeylTensor g' (f x)
        (mfderiv I J f x a) (mfderiv I J f x b)
        (mfderiv I J f x c) (mfderiv I J f x d) := by
  simp only [penroseWeylTensor_apply, weylTensor_isLocalIsometry hf]

/-- Local isometries preserve `weylRightDual` at orientation-preserving points. -/
theorem weylRightDual_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4))
    {x : M} (ho : IsOrientationPreservingAt o o' f x) (a u c d : TangentSpace I x) :
    weylRightDual g o x a u c d =
      weylRightDual g' o' (f x) (mfderiv I J f x a) (mfderiv I J f x u)
        (mfderiv I J f x c) (mfderiv I J f x d) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let b := Module.finBasis ℝ (TangentSpace I x)
  rw [weylRightDual_eq_sum_dualBasis g o x b a u c d,
    weylRightDual_eq_sum_dualBasis g' o' (f x) (b.map e.toLinearEquiv)]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hvec : (fun i : Fin 4 ↦ mfderiv I J f x (![c, d, b p, b q] i)) =
      ![mfderiv I J f x c, mfderiv I J f x d,
        mfderiv I J f x (b p), mfderiv I J f x (b q)] := by ext i; fin_cases i <;> rfl
  simp only [lorentzianVolumeForm_isLocalIsometry hf o o' ho ![c, d, b p, b q], hvec,
    penroseWeylTensor_isLocalIsometry hf, dualBasis_isLocalIsometry hf x e he b,
    basis_map_apply_mfderiv he b]

/-- Local isometries preserve `selfDualWeyl` at orientation-preserving points. -/
theorem selfDualWeyl_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4))
    {x : M} (ho : IsOrientationPreservingAt o o' f x) (a b c d : TangentSpace I x) :
    selfDualWeyl g o x a b c d =
      selfDualWeyl g' o' (f x) (mfderiv I J f x a) (mfderiv I J f x b)
        (mfderiv I J f x c) (mfderiv I J f x d) := by
  simp only [selfDualWeyl_apply, penroseWeylTensor_isLocalIsometry hf,
    weylRightDual_isLocalIsometry hf o o' ho]

/-- Local isometries preserve `selfDualWeylCompose` at orientation-preserving points. -/
theorem selfDualWeylCompose_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4))
    {x : M} (ho : IsOrientationPreservingAt o o' f x) (a b h e0 : TangentSpace I x) :
    selfDualWeylCompose g o x a b h e0 =
      selfDualWeylCompose g' o' (f x) (mfderiv I J f x a) (mfderiv I J f x b)
        (mfderiv I J f x h) (mfderiv I J f x e0) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let bl := Module.finBasis ℝ (TangentSpace I x)
  rw [selfDualWeylCompose_eq_sum_dualBasis g o x bl a b h e0,
    selfDualWeylCompose_eq_sum_dualBasis g' o' (f x) (bl.map e.toLinearEquiv)]
  iterate 2 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp only [selfDualWeyl_isLocalIsometry hf o o' ho, dualBasis_isLocalIsometry hf x e he bl,
    basis_map_apply_mfderiv he bl]

/-- Local isometries preserve `weylScalarA` at orientation-preserving points. -/
theorem weylScalarA_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4))
    {x : M} (ho : IsOrientationPreservingAt o o' f x) :
    weylScalarA g o x = weylScalarA g' o' (f x) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let bl := Module.finBasis ℝ (TangentSpace I x)
  rw [weylScalarA_eq_sum_dualBasis g o x bl,
    weylScalarA_eq_sum_dualBasis g' o' (f x) (bl.map e.toLinearEquiv)]
  iterate 4 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp only [selfDualWeyl_isLocalIsometry hf o o' ho, dualBasis_isLocalIsometry hf x e he bl,
    basis_map_apply_mfderiv he bl]

/-- Local isometries preserve `weylScalarB` at orientation-preserving points. -/
theorem weylScalarB_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4))
    {x : M} (ho : IsOrientationPreservingAt o o' f x) :
    weylScalarB g o x = weylScalarB g' o' (f x) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let bl := Module.finBasis ℝ (TangentSpace I x)
  rw [weylScalarB_eq_sum_dualBasis g o x bl,
    weylScalarB_eq_sum_dualBasis g' o' (f x) (bl.map e.toLinearEquiv)]
  iterate 6 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp only [selfDualWeyl_isLocalIsometry hf o o' ho, dualBasis_isLocalIsometry hf x e he bl,
    basis_map_apply_mfderiv he bl]

/-- Local isometries preserve `weylScalarW` at orientation-preserving points. -/
theorem weylScalarW_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4))
    {x : M} (ho : IsOrientationPreservingAt o o' f x) :
    weylScalarW g o x = weylScalarW g' o' (f x) := by
  rw [weylScalarW_def, weylScalarW_def,
    weylScalarA_isLocalIsometry hf o o' ho, weylScalarB_isLocalIsometry hf o o' ho]

/-- Local isometries preserve `petrovTensorD` at orientation-preserving points. -/
theorem petrovTensorD_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4))
    {x : M} (ho : IsOrientationPreservingAt o o' f x) (a b h e0 : TangentSpace I x) :
    petrovTensorD g o x a b h e0 =
      petrovTensorD g' o' (f x) (mfderiv I J f x a) (mfderiv I J f x b)
        (mfderiv I J f x h) (mfderiv I J f x e0) := by
  simp only [petrovTensorD_apply, selfDualWeylCompose_isLocalIsometry hf o o' ho,
    selfDualMetricG_isLocalIsometry hf o o' ho, selfDualWeyl_isLocalIsometry hf o o' ho,
    weylScalarA_isLocalIsometry hf o o' ho, weylScalarB_isLocalIsometry hf o o' ho]

/-- Vanishing of `weylScalarA` is preserved by any local isometry regardless of orientation. -/
theorem weylScalarA_eq_zero_iff_of_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4)) (x : M) :
    weylScalarA g o x = 0 ↔ weylScalarA g' o' (f x) = 0 := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x
  rcases TauCeti.Manifold.Orientation.isOrientationPreservingAt_or_isOrientationReversingAt
      o o' f x e he with ho | ho_rev
  · rw [weylScalarA_isLocalIsometry hf o o' ho]
  · rw [weylScalarA_isLocalIsometry hf o (-o')
      ((TauCeti.Manifold.Orientation.isOrientationPreservingAt_neg_right o o' f x).mpr ho_rev),
      weylScalarA_neg, star_eq_zero]

/-- Vanishing of `petrovTensorD` is preserved by any local isometry regardless of orientation. -/
theorem petrovTensorD_eq_zero_iff_of_isLocalIsometry (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4)) (x : M) :
    petrovTensorD g o x = 0 ↔ petrovTensorD g' o' (f x) = 0 := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x
  have hpres (o₁ : TauCeti.Manifold.Orientation J N (Fin 4))
      (ho : IsOrientationPreservingAt o o₁ f x) :
      petrovTensorD g o x = 0 ↔ petrovTensorD g' o₁ (f x) = 0 :=
    ⟨fun h0 ↦ by ext a' b' u' v'; simpa only [ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, LinearMap.zero_apply, ← he,
        petrovTensorD_isLocalIsometry hf o o₁ ho] using
        congr($(h0) (e.symm a') (e.symm b') (e.symm u') (e.symm v')),
    fun h0 ↦ by ext a b u v; rw [petrovTensorD_isLocalIsometry hf o o₁ ho, h0]; simp⟩
  rcases TauCeti.Manifold.Orientation.isOrientationPreservingAt_or_isOrientationReversingAt
      o o' f x e he with ho | ho_rev
  · exact hpres o' ho
  · exact (hpres (-o') ((TauCeti.Manifold.Orientation.isOrientationPreservingAt_neg_right
      o o' f x).mpr ho_rev)).trans (petrovTensorD_neg_eq_zero_iff g' o' (f x))

end LocalIsometry

section OpenRestriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Restriction of `lorentzianVolumeForm` to an open submanifold `U`. -/
@[simp] theorem lorentzianVolumeForm_restrictOpenTangentSpace
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : TopologicalSpace.Opens M)
    (x : U) (v : Fin 4 → TangentSpace I x) :
    lorentzianVolumeForm (g.restrictOpenTangentSpace U) (o.restrict U) x v =
      lorentzianVolumeForm g o x (fun i ↦ tangentSpaceOpenEquiv x (v i)) := by
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
    lorentzianVolumeForm_isLocalIsometry (g.isLocalIsometry_subtype_val U) (o.restrict U) o
      (o.isOrientationPreservingAt_restrict U x) v

omit [FiniteDimensional ℝ E] in
/-- Restriction of `bivectorMetricG` to an open submanifold `U`. -/
theorem bivectorMetricG_restrictOpenTangentSpace (U : TopologicalSpace.Opens M)
    (x : U) (a b c d : TangentSpace I x) :
    bivectorMetricG (g.restrictOpenTangentSpace U) x a b c d =
      bivectorMetricG g x (tangentSpaceOpenEquiv x a) (tangentSpaceOpenEquiv x b)
        (tangentSpaceOpenEquiv x c) (tangentSpaceOpenEquiv x d) := by
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
    bivectorMetricG_isLocalIsometry (g.isLocalIsometry_subtype_val U) x a b c d

/-- Restriction of `selfDualMetricG` to an open submanifold `U`. -/
theorem selfDualMetricG_restrictOpenTangentSpace
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : TopologicalSpace.Opens M)
    (x : U) (a b c d : TangentSpace I x) :
    selfDualMetricG (g.restrictOpenTangentSpace U) (o.restrict U) x a b c d =
      selfDualMetricG g o x (tangentSpaceOpenEquiv x a) (tangentSpaceOpenEquiv x b)
        (tangentSpaceOpenEquiv x c) (tangentSpaceOpenEquiv x d) := by
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
    selfDualMetricG_isLocalIsometry (g.isLocalIsometry_subtype_val U) (o.restrict U) o
      (o.isOrientationPreservingAt_restrict U x) a b c d

variable [T2Space M]

/-- Restriction of `penroseWeylTensor` to an open submanifold `U`. -/
theorem penroseWeylTensor_restrictOpenTangentSpace (U : TopologicalSpace.Opens M)
    (x : U) (a b c d : TangentSpace I x) :
    penroseWeylTensor (g.restrictOpenTangentSpace U) x a b c d =
      penroseWeylTensor g x (tangentSpaceOpenEquiv x a) (tangentSpaceOpenEquiv x b)
        (tangentSpaceOpenEquiv x c) (tangentSpaceOpenEquiv x d) := by
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
    penroseWeylTensor_isLocalIsometry (g.isLocalIsometry_subtype_val U) x a b c d

/-- Restriction of `weylRightDual` to an open submanifold `U`. -/
@[simp] theorem weylRightDual_restrictOpenTangentSpace
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : TopologicalSpace.Opens M)
    (x : U) (a b c d : TangentSpace I x) :
    weylRightDual (g.restrictOpenTangentSpace U) (o.restrict U) x a b c d =
      weylRightDual g o x (tangentSpaceOpenEquiv x a) (tangentSpaceOpenEquiv x b)
        (tangentSpaceOpenEquiv x c) (tangentSpaceOpenEquiv x d) := by
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
    weylRightDual_isLocalIsometry (g.isLocalIsometry_subtype_val U) (o.restrict U) o
      (o.isOrientationPreservingAt_restrict U x) a b c d

/-- Restriction of `selfDualWeyl` to an open submanifold `U`. -/
theorem selfDualWeyl_restrictOpenTangentSpace
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : TopologicalSpace.Opens M)
    (x : U) (a b c d : TangentSpace I x) :
    selfDualWeyl (g.restrictOpenTangentSpace U) (o.restrict U) x a b c d =
      selfDualWeyl g o x (tangentSpaceOpenEquiv x a) (tangentSpaceOpenEquiv x b)
        (tangentSpaceOpenEquiv x c) (tangentSpaceOpenEquiv x d) := by
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
    selfDualWeyl_isLocalIsometry (g.isLocalIsometry_subtype_val U) (o.restrict U) o
      (o.isOrientationPreservingAt_restrict U x) a b c d

/-- Restriction of `selfDualWeylCompose` to an open submanifold `U`. -/
@[simp] theorem selfDualWeylCompose_restrictOpenTangentSpace
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : TopologicalSpace.Opens M)
    (x : U) (a b h e0 : TangentSpace I x) :
    selfDualWeylCompose (g.restrictOpenTangentSpace U) (o.restrict U) x a b h e0 =
      selfDualWeylCompose g o x (tangentSpaceOpenEquiv x a) (tangentSpaceOpenEquiv x b)
        (tangentSpaceOpenEquiv x h) (tangentSpaceOpenEquiv x e0) := by
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
    selfDualWeylCompose_isLocalIsometry (g.isLocalIsometry_subtype_val U) (o.restrict U) o
      (o.isOrientationPreservingAt_restrict U x) a b h e0

/-- Restriction of `weylScalarA` to an open submanifold `U`. -/
@[simp] theorem weylScalarA_restrictOpenTangentSpace
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : TopologicalSpace.Opens M) (x : U) :
    weylScalarA (g.restrictOpenTangentSpace U) (o.restrict U) x = weylScalarA g o x :=
  weylScalarA_isLocalIsometry (g.isLocalIsometry_subtype_val U) (o.restrict U) o
    (o.isOrientationPreservingAt_restrict U x)

/-- Restriction of `weylScalarB` to an open submanifold `U`. -/
@[simp] theorem weylScalarB_restrictOpenTangentSpace
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : TopologicalSpace.Opens M) (x : U) :
    weylScalarB (g.restrictOpenTangentSpace U) (o.restrict U) x = weylScalarB g o x :=
  weylScalarB_isLocalIsometry (g.isLocalIsometry_subtype_val U) (o.restrict U) o
    (o.isOrientationPreservingAt_restrict U x)

/-- Restriction of `weylScalarW` to an open submanifold `U`. -/
@[simp] theorem weylScalarW_restrictOpenTangentSpace
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : TopologicalSpace.Opens M) (x : U) :
    weylScalarW (g.restrictOpenTangentSpace U) (o.restrict U) x = weylScalarW g o x :=
  weylScalarW_isLocalIsometry (g.isLocalIsometry_subtype_val U) (o.restrict U) o
    (o.isOrientationPreservingAt_restrict U x)

/-- Restriction of `petrovTensorD` to an open submanifold `U`. -/
theorem petrovTensorD_restrictOpenTangentSpace
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : TopologicalSpace.Opens M)
    (x : U) (a b h e0 : TangentSpace I x) :
    petrovTensorD (g.restrictOpenTangentSpace U) (o.restrict U) x a b h e0 =
      petrovTensorD g o x (tangentSpaceOpenEquiv x a) (tangentSpaceOpenEquiv x b)
        (tangentSpaceOpenEquiv x h) (tangentSpaceOpenEquiv x e0) := by
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
    petrovTensorD_isLocalIsometry (g.isLocalIsometry_subtype_val U) (o.restrict U) o
      (o.isOrientationPreservingAt_restrict U x) a b h e0

/-- Vanishing of `petrovTensorD` is preserved under restriction to any open submanifold `U`. -/
@[simp] theorem petrovTensorD_restrictOpenTangentSpace_eq_zero_iff
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : TopologicalSpace.Opens M) (x : U) :
    petrovTensorD (g.restrictOpenTangentSpace U) (o.restrict U) x = 0 ↔
      petrovTensorD g o x = 0 :=
  petrovTensorD_eq_zero_iff_of_isLocalIsometry (g.isLocalIsometry_subtype_val U)
    (o.restrict U) o x

end OpenRestriction

/-! ### 4. Four-Dimensional Algebraic Weyl Hodge Duality -/

section HodgeDuality

private lemma bilin_eq_of_basis {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis ι ℝ V) {B₁ B₂ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h : ∀ i j, B₁ (e i) (e j) = B₂ (e i) (e j)) (u v : V) : B₁ u v = B₂ u v := by
  rw [e.ext fun i ↦ e.ext fun j ↦ h i j]

private lemma update0 {V : Type*} (x a b c d : V) :
    Function.update ![x, b, c, d] 0 a = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma update1 {V : Type*} (x a b c d : V) :
    Function.update ![a, x, c, d] 1 b = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma update2 {V : Type*} (x a b c d : V) :
    Function.update ![a, b, x, d] 2 c = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma update3 {V : Type*} (x a b c d : V) :
    Function.update ![a, b, c, x] 3 d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private def volFirstBilin {V : Type*} [AddCommGroup V] [Module ℝ V] (η : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (p q : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun c d ↦ η ![c, d, p, q])
    (fun c₁ c₂ d ↦ by rw [← update0 0 (c₁ + c₂), η.map_update_add, update0, update0])
    (fun r c d ↦ by rw [← update0 0 (r • c), η.map_update_smul, update0, smul_eq_mul])
    (fun c d₁ d₂ ↦ by rw [← update1 0 c (d₁ + d₂), η.map_update_add, update1, update1])
    (fun r c d ↦ by rw [← update1 0 c (r • d), η.map_update_smul, update1, smul_eq_mul])

private def volLastBilin {V : Type*} [AddCommGroup V] [Module ℝ V] (η : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (c d : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q ↦ η ![c, d, p, q])
    (fun p₁ p₂ q ↦ by rw [← update2 0 c d (p₁ + p₂), η.map_update_add, update2, update2])
    (fun r p q ↦ by rw [← update2 0 c d (r • p), η.map_update_smul, update2, smul_eq_mul])
    (fun p q₁ q₂ ↦ by rw [← update3 0 c d p (q₁ + q₂), η.map_update_add, update3, update3])
    (fun r p q ↦ by rw [← update3 0 c d p (r • q), η.map_update_smul, update3, smul_eq_mul])

private def flipBilin4 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c d : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b ↦ T a b c d) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private lemma sum_dualBasis₂_real_eq' {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) (Φ Ψ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ p, ∑ q, Φ (b₁ p) (b₁ q) * Ψ (g.dualBasis hnd b₁ p) (g.dualBasis hnd b₁ q) =
      ∑ p, ∑ q, Φ (b₂ p) (b₂ q) * Ψ (g.dualBasis hnd b₂ p) (g.dualBasis hnd b₂ q) := by
  let d₁ := g.dualBasis hnd b₁; let d₂ := g.dualBasis hnd b₂
  have htr (L : LinearMap.BilinForm ℝ V) : ∑ i, L (d₁ i) (b₁ i) = ∑ j, L (d₂ j) (b₂ j) :=
    (g.metricTrace_eq_sum_dualBasis hnd L b₁).symm.trans (g.metricTrace_eq_sum_dualBasis hnd L b₂)
  have hq (u₁ u₂ : V) : ∑ q, Φ u₁ (b₁ q) * Ψ u₂ (d₁ q) = ∑ q, Φ u₁ (b₂ q) * Ψ u₂ (d₂ q) := by
    simpa only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm] using
      htr ((Ψ u₂).smulRight (Φ u₁))
  have hp (v₁ v₂ : V) : ∑ p, Φ (b₁ p) v₁ * Ψ (d₁ p) v₂ = ∑ p, Φ (b₂ p) v₁ * Ψ (d₂ p) v₂ := by
    simpa only [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      smul_eq_mul, mul_comm] using htr ((Ψ.flip v₂).smulRight (Φ.flip v₁))
  exact (Finset.sum_congr rfl fun p _ ↦ hq (b₁ p) (d₁ p)).trans <| Finset.sum_comm.trans <|
    (Finset.sum_congr rfl fun q _ ↦ hp (b₂ q) (d₂ q)).trans Finset.sum_comm

private lemma dualBasis_eq_pseudoOrthonormal' {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Finite ι] [DecidableEq ι] (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (i : ι) :
    g.dualBasis hnd b i = ε i • b i := by
  refine congrFun ((g.dualBasis_eq_iff hnd b fun k ↦ ε k • b k).2 fun k j ↦ ?_) i
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb k j]
  split_ifs with h1 h2 h2 <;> simp_all [← sq]

private def delta4Z (i j k l r c : Fin 4) : ℤ := if ![i, j, k, l] c = r then 1 else 0

private lemma basis_det_eq_delta {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis (Fin 4) ℝ V) (i j k l : Fin 4) :
    e.det ![e i, e j, e k, e l] = ((Matrix.of (delta4Z i j k l)).det : ℝ) := by
  rw [e.det_apply, show e.toMatrix ![e i, e j, e k, e l] =
      (Int.castRingHom ℝ).mapMatrix (Matrix.of (delta4Z i j k l)) by
    ext r c; have hv : ![e i, e j, e k, e l] c = e (![i, j, k, l] c) := by fin_cases c <;> rfl
    simp [Module.Basis.toMatrix_apply, hv, delta4Z, Finsupp.single_apply, eq_comm],
    ← RingHom.map_det (Int.castRingHom ℝ)]; rfl

private def dualClosed (ε : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a b c d : Fin 4) : ℝ :=
  match c, d with
  | 0, 1 => ε 2 * ε 3 * f a b 2 3 | 1, 0 => -(ε 2 * ε 3 * f a b 2 3)
  | 0, 2 => -(ε 1 * ε 3 * f a b 1 3) | 2, 0 => ε 1 * ε 3 * f a b 1 3
  | 0, 3 => ε 1 * ε 2 * f a b 1 2 | 3, 0 => -(ε 1 * ε 2 * f a b 1 2)
  | 1, 2 => ε 0 * ε 3 * f a b 0 3 | 2, 1 => -(ε 0 * ε 3 * f a b 0 3)
  | 1, 3 => -(ε 0 * ε 2 * f a b 0 2) | 3, 1 => ε 0 * ε 2 * f a b 0 2
  | 2, 3 => ε 0 * ε 1 * f a b 0 1 | 3, 2 => -(ε 0 * ε 1 * f a b 0 1)
  | _, _ => 0

private lemma dualSum_eq_dualClosed (ε : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hf₂ : ∀ a b p q, f a b p q = -f a b q p) (a b c d : Fin 4) :
    (1 / 2 : ℝ) * ∑ p : Fin 4, ∑ q : Fin 4,
        ε p * ε q * ((Matrix.of (delta4Z c d p q)).det : ℝ) * f a b p q =
      dualClosed ε f a b c d := by
  fin_cases c <;> fin_cases d <;>
    simp only [Fin.sum_univ_four, Fin.isValue, dualClosed, Matrix.det_fin_four,
      Matrix.of_apply, delta4Z] <;> norm_num
  all_goals first
    | (rw [hf₂ a b 3 2]; ring) | (rw [hf₂ a b 3 1]; ring) | (rw [hf₂ a b 2 1]; ring)
    | (rw [hf₂ a b 3 0]; ring) | (rw [hf₂ a b 2 0]; ring) | (rw [hf₂ a b 1 0]; ring)

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private lemma dualClosed_dualClosed (ε : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hf₂ : ∀ a b p q, f a b p q = -f a b q p) (hf₂₃ : ∀ a b p, f a b p p = 0)
    (a b c d : Fin 4) :
    dualClosed ε (dualClosed ε f) a b c d = (ε 0 * ε 1 * ε 2 * ε 3) * f a b c d := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp only [dualClosed, hf₂₃, mul_zero, hf₂ a b 1 0, hf₂ a b 2 0, hf₂ a b 3 0,
      hf₂ a b 2 1, hf₂ a b 3 1, hf₂ a b 3 2] <;> ring

private lemma dualClosed_antisymm_last (ε : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a b c d : Fin 4) : dualClosed ε f a b c d = -dualClosed ε f a b d c := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases d with rfl | rfl | rfl | rfl <;> simp only [dualClosed] <;> ring

private lemma sum_sq_dualClosed (ε : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hf₂ : ∀ a b p q, f a b p q = -f a b q p) (hf₂₃ : ∀ a b p, f a b p p = 0) (a b : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4, ε c * ε d * dualClosed ε f a b c d ^ 2 =
      (ε 0 * ε 1 * ε 2 * ε 3) * ∑ c : Fin 4, ∑ d : Fin 4, ε c * ε d * f a b c d ^ 2 := by
  simp only [Fin.sum_univ_four, Fin.isValue, dualClosed]
  rw [hf₂₃ a b 0, hf₂₃ a b 1, hf₂₃ a b 2, hf₂₃ a b 3,
    hf₂ a b 1 0, hf₂ a b 2 0, hf₂ a b 3 0, hf₂ a b 2 1, hf₂ a b 3 1, hf₂ a b 3 2]; ring

private lemma dualClosed_swap_pairs_lt {ε : Fin 4 → ℝ} {f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hf₀₁ : ∀ i k l, f i i k l = 0) (hf₂₃ : ∀ i j k, f i j k k = 0)
    (hf₁ : ∀ i j k l, f i j k l = -f j i k l) (hf₂ : ∀ i j k l, f i j k l = -f i j l k)
    (hf₃ : ∀ i j k l, f i j k l = f k l i j)
    (htr : ∀ u v : Fin 4, ∑ k : Fin 4, ε k * f k u v k = 0)
    {a b c d : Fin 4} (hab : a < b) (hcd : c < d) (habcd : a < c ∨ (a = c ∧ b < d)) :
    dualClosed ε f a b c d = dualClosed ε f c d a b := by
  have t00 := htr 0 0; have t11 := htr 1 1; have t22 := htr 2 2; have t33 := htr 3 3
  have t01 := htr 0 1; have t02 := htr 0 2; have t03 := htr 0 3
  have t12 := htr 1 2; have t13 := htr 1 3; have t23 := htr 2 3
  simp only [Fin.sum_univ_four, Fin.isValue] at t00 t11 t22 t33 t01 t02 t03 t12 t13 t23
  rw [hf₀₁ 0 0 0, hf₁ 1 0 0 1, hf₁ 2 0 0 2, hf₁ 3 0 0 3] at t00
  rw [hf₂ 0 1 1 0, hf₀₁ 1 1 1, hf₁ 2 1 1 2, hf₁ 3 1 1 3] at t11
  rw [hf₂ 0 2 2 0, hf₂ 1 2 2 1, hf₀₁ 2 2 2, hf₁ 3 2 2 3] at t22
  rw [hf₂ 0 3 3 0, hf₂ 1 3 3 1, hf₂ 2 3 3 2, hf₀₁ 3 3 3] at t33
  rw [hf₀₁ 0 1 0, hf₂₃ 1 0 1, hf₁ 2 0 1 2, hf₁ 3 0 1 3] at t01
  rw [hf₀₁ 0 2 0, hf₁ 1 0 2 1, hf₂ 0 1 2 1, hf₂₃ 2 0 2, hf₁ 3 0 2 3] at t02
  rw [hf₀₁ 0 3 0, hf₁ 1 0 3 1, hf₂ 0 1 3 1, hf₁ 2 0 3 2, hf₂ 0 2 3 2, hf₂₃ 3 0 3] at t03
  rw [hf₂ 0 1 2 0, hf₀₁ 1 2 1, hf₂₃ 2 1 2, hf₁ 3 1 2 3] at t12
  rw [hf₂ 0 1 3 0, hf₀₁ 1 3 1, hf₁ 2 1 3 2, hf₂ 1 2 3 2, hf₂₃ 3 1 3] at t13
  rw [hf₂ 0 2 3 0, hf₂ 1 2 3 1, hf₀₁ 2 3 2, hf₂₃ 3 2 3] at t23
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl <;> (try exact absurd hab (by decide)) <;>
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases d with rfl | rfl | rfl | rfl <;> (try exact absurd hcd (by decide)) <;>
    (try exact absurd habcd (by decide)) <;> simp only [dualClosed]
  · linear_combination -ε 3 * t03
  · linear_combination ε 2 * t02
  · linear_combination -ε 3 * t13
  · linear_combination ε 2 * t12
  · linear_combination -(1 / 2 : ℝ) * (ε 0 * t00 + ε 1 * t11 - ε 2 * t22 - ε 3 * t33)
  · linear_combination -ε 1 * t01
  · linear_combination -ε 3 * t23
  · linear_combination (1 / 2 : ℝ) * (ε 0 * t00 - ε 1 * t11 + ε 2 * t22 - ε 3 * t33)
  · rw [hf₃ 0 2 0 1, hf₃ 2 3 1 3]; linear_combination -ε 1 * t12
  · linear_combination -(1 / 2 : ℝ) * (ε 0 * t00 - ε 1 * t11 - ε 2 * t22 + ε 3 * t33)
  · rw [hf₃ 0 3 0 2, hf₃ 1 3 1 2]; linear_combination ε 2 * t23
  · rw [hf₃ 0 3 0 1, hf₃ 2 3 1 2]; linear_combination -ε 1 * t13
  · rw [hf₃ 1 2 0 2, hf₃ 1 3 0 3]; linear_combination ε 0 * t01
  · rw [hf₃ 1 2 0 1, hf₃ 2 3 0 3]; linear_combination ε 0 * t02
  · rw [hf₃ 1 3 0 1, hf₃ 2 3 0 2]; linear_combination ε 0 * t03

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma exists_oriented_pseudoOrthonormalBasis
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (ε : Fin 4 → ℝ),
      e.orientation = o.orientationAt x ∧ (∀ i, ε i ^ 2 = 1) ∧
        ∀ i j, g x (e i) (e j) = if i = j then ε i else 0 := by
  obtain ⟨b₀, ε₀, hε₀, hb₀⟩ :=
    LinearMap.BilinForm.exists_pseudoOrthonormal_basis (g.symm x) (g.nondegenerate x)
  let eqv := finCongr (by simpa using o.finrank_tangentSpace_eq x :
    Module.finrank ℝ (TangentSpace I x) = 4)
  let b₁ := b₀.reindex eqv; let ε : Fin 4 → ℝ := fun i ↦ ε₀ (eqv.symm i)
  have hb₁ (i j : Fin 4) : g x (b₁ i) (b₁ j) = if i = j then ε i else 0 := by
    simpa [b₁, ε, Equiv.apply_eq_iff_eq] using hb₀ (eqv.symm i) (eqv.symm j)
  let e := b₁.adjustToOrientation (o.orientationAt x)
  refine ⟨e, ε, b₁.orientation_adjustToOrientation (o.orientationAt x), fun i ↦ hε₀ _,
    fun i j ↦ ?_⟩
  have hadj (k) := b₁.adjustToOrientation_apply_eq_or_eq_neg (o.orientationAt x) k
  by_cases hij : i = j
  · subst hij; rcases hadj i with h | h <;> simp [e, h, hb₁]
  · rcases hadj i with hi | hi <;> rcases hadj j with hj | hj <;> simp [e, hi, hj, hb₁, hij]

private lemma lorentzianVolumeForm_eq_det_of_pseudoOrthonormal
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (ε : Fin 4 → ℝ)
    (hori : e.orientation = o.orientationAt x) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (e i) (e j) = if i = j then ε i else 0) :
    lorentzianVolumeForm g o x = e.det := by
  rw [lorentzianVolumeForm_eq_of_orientation g o x e hori]
  have hdet : ((g x).toBilinForm.toMatrix e).det ^ 2 = 1 := by
    have hmat : (g x).toBilinForm.toMatrix e = Matrix.diagonal ε := by
      ext i j; simp [LinearMap.BilinForm.toMatrix_apply, hb i j, Matrix.diagonal]
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_four, mul_pow, mul_pow, mul_pow,
      hε 0, hε 1, hε 2, hε 3]; norm_num
  rcases sq_eq_one_iff.mp hdet with h | h <;> simp [h]

private lemma prod_eps_eq_neg_one_of_signature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (hgx : g.signature x = (3, 1)) (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ε : Fin 4 → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (e i) (e j) = if i = j then ε i else 0) :
    ε 0 * ε 1 * ε 2 * ε 3 = -1 := by
  classical
  have hε_pm (i : Fin 4) : ε i = 1 ∨ ε i = -1 := sq_eq_one_iff.mp (hε i)
  let Sneg : Finset (Fin 4) := Finset.univ.filter (fun i ↦ ε i < 0)
  let Spos : Finset (Fin 4) := Finset.univ.filter (fun i ↦ 0 < ε i)
  have hortho (S : Finset (Fin 4)) : (g x).toBilinForm.iIsOrtho (fun i : S ↦ e i.val) :=
    LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦ by
      simpa [Subtype.coe_ne_coe.mpr hij] using hb i.val j.val
  have hcard_neg : Sneg.card ≤ 1 := by
    simpa [← ContMDiffNondegenerateMetric.signature_snd g x, hgx] using
      LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho (g x).toBilinForm
        (hortho Sneg) fun i ↦ by simpa [hb] using (Finset.mem_filter.mp i.property).2
  have hcard_pos : Spos.card ≤ 3 := by
    simpa [← ContMDiffNondegenerateMetric.signature_fst g x, hgx] using
      LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho (g x).toBilinForm
        (hortho Spos) fun i ↦ by simpa [hb] using (Finset.mem_filter.mp i.property).2
  have hcompl : Spos = Snegᶜ := by
    ext i; rcases hε_pm i with h | h <;> simp [Sneg, Spos, h]; norm_num
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp (by
    rw [hcompl, Finset.card_compl, Fintype.card_fin] at hcard_pos; omega : Sneg.card = 1)
  have hi₀_val : ε i₀ = -1 := (hε_pm i₀).resolve_left fun h ↦ by
    linarith [(Finset.mem_filter.mp (hi₀_eq ▸ Finset.mem_singleton_self i₀)).2]
  have hother {i : Fin 4} (hi : i ≠ i₀) : ε i = 1 := (hε_pm i).resolve_right fun h ↦ hi
    (Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩))
  rw [show ε 0 * ε 1 * ε 2 * ε 3 = ∏ i : Fin 4, ε i by simp [Fin.prod_univ_four, mul_assoc],
    ← Finset.mul_prod_erase Finset.univ ε (Finset.mem_univ i₀), hi₀_val,
    Finset.prod_eq_one (fun i hi ↦ hother (Finset.ne_of_mem_erase hi)), mul_one]

variable [T2Space M]

private lemma weylRightDual_basis_eq_dualClosed
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (ε : Fin 4 → ℝ)
    (hori : e.orientation = o.orientationAt x) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (e i) (e j) = if i = j then ε i else 0) (i j k l : Fin 4) :
    weylRightDual g o x (e i) (e j) (e k) (e l) =
      dualClosed ε (fun a b c d ↦ penroseWeylTensor g x (e a) (e b) (e c) (e d)) i j k l := by
  have ha := isAlgebraicWeyl_penroseWeylTensor g (finrank_ne_two_of_orientation4 o) x
  have hvol := lorentzianVolumeForm_eq_det_of_pseudoOrthonormal g o x e ε hori hε hb
  rw [weylRightDual_eq_sum_dualBasis g o x e]
  refine (congrArg ((1 / 2 : ℝ) * ·) <|
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_).trans
    (dualSum_eq_dualClosed ε _ (fun a b p q ↦ ha.antisymm_last (e a) (e b) (e p) (e q))
      i j k l)
  simp_rw [dualBasis_eq_pseudoOrthonormal' (g x).toBilinForm (g.nondegenerate x) e ε hε hb]
  rw [hvol, basis_det_eq_delta e]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- First-pair antisymmetry of `weylRightDual`. -/
theorem weylRightDual_antisymm_first (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) (a b c d : TangentSpace I x) :
    weylRightDual g o x a b c d = -weylRightDual g o x b a c d := by
  have ha := isAlgebraicWeyl_penroseWeylTensor g (finrank_ne_two_of_orientation4 o) x
  simp only [weylRightDual_def, ha.antisymm_first a b, mul_neg, Finset.sum_neg_distrib]

/-- Last-pair antisymmetry of `weylRightDual`. -/
theorem weylRightDual_antisymm_last (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) (a b c d : TangentSpace I x) :
    weylRightDual g o x a b c d = -weylRightDual g o x a b d c := by
  have hswap (u v : TangentSpace I x) :
      lorentzianVolumeForm g o x ![c, d, u, v] = -lorentzianVolumeForm g o x ![d, c, u, v] := by
    rw [← show ![c, d, u, v] ∘ Equiv.swap (0 : Fin 4) 1 = ![d, c, u, v] by
        ext i; fin_cases i <;> rfl,
      (lorentzianVolumeForm g o x).map_swap ![c, d, u, v] (by decide), neg_neg]
  simp only [weylRightDual_def, hswap, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- Pair-interchange symmetry `W^*_{abcd} = W^*_{cdab}` of `weylRightDual` in dimension `4`. -/
theorem weylRightDual_swap_pairs (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) (a b c d : TangentSpace I x) :
    weylRightDual g o x a b c d = weylRightDual g o x c d a b := by
  obtain ⟨e, ε, hori, hε, hb⟩ := exists_oriented_pseudoOrthonormalBasis g o x
  have ha := isAlgebraicWeyl_penroseWeylTensor g (finrank_ne_two_of_orientation4 o) x
  have hlt {p q r s : Fin 4} (hpq : p < q) (hrs : r < s) :
      weylRightDual g o x (e p) (e q) (e r) (e s) =
        weylRightDual g o x (e r) (e s) (e p) (e q) := by
    have hsw {x₁ y₁ x₂ y₂ : Fin 4} (hxy : x₁ < y₁) (hzw : x₂ < y₂)
        (hord : x₁ < x₂ ∨ (x₁ = x₂ ∧ y₁ < y₂)) :=
      dualClosed_swap_pairs_lt (fun i _ _ ↦ ha.self_first (e i) _ _)
        (fun i j k ↦ ha.self_last (e i) (e j) (e k))
        (fun i j k l ↦ ha.antisymm_first (e i) (e j) (e k) (e l))
        (fun i j k l ↦ ha.antisymm_last (e i) (e j) (e k) (e l))
        (fun i j k l ↦ ha.swap_pairs (e i) (e j) (e k) (e l))
        (fun u v ↦ LinearMap.BilinForm.sum_pseudoOrthonormal_eq_zero_of_isAlgebraicWeyl
          ha e ε hε hb (e u) (e v)) hxy hzw hord
    rw [weylRightDual_basis_eq_dualClosed g o x e ε hori hε hb p q r s,
      weylRightDual_basis_eq_dualClosed g o x e ε hori hε hb r s p q]
    rcases lt_trichotomy p r with hpr | rfl | hrp
    · exact hsw hpq hrs (Or.inl hpr)
    · rcases lt_trichotomy q s with hqs | rfl | hsq
      · exact hsw hpq hrs (Or.inr ⟨rfl, hqs⟩)
      · rfl
      · exact (hsw hrs hpq (Or.inr ⟨rfl, hsq⟩)).symm
    · exact (hsw hrs hpq (Or.inl hrp)).symm
  refine bilin_eq_of_basis e (B₁ := flipBilin4 (weylRightDual g o x) c d)
    (B₂ := weylRightDual g o x c d) (fun i j ↦ bilin_eq_of_basis e
      (B₁ := weylRightDual g o x (e i) (e j))
      (B₂ := flipBilin4 (weylRightDual g o x) (e i) (e j)) (fun k l ↦ ?_) c d) a b
  dsimp only [flipBilin4, LinearMap.mk₂_apply]
  have hsf (p r s) : weylRightDual g o x (e p) (e p) (e r) (e s) = 0 := by
    have := weylRightDual_antisymm_first g o x (e p) (e p) (e r) (e s); linarith
  have hsl (p q r) : weylRightDual g o x (e p) (e q) (e r) (e r) = 0 := by
    have := weylRightDual_antisymm_last g o x (e p) (e q) (e r) (e r); linarith
  rcases lt_trichotomy i j with hij | rfl | hji <;>
    rcases lt_trichotomy k l with hkl | rfl | hlk <;>
    first
    | exact hlt ‹i < j› ‹k < l›
    | rw [weylRightDual_antisymm_last, weylRightDual_antisymm_first g o x (e k) (e l),
        hlt ‹i < j› ‹l < k›]
    | rw [weylRightDual_antisymm_first, weylRightDual_antisymm_last g o x (e k) (e l),
        hlt ‹j < i› ‹k < l›]
    | rw [weylRightDual_antisymm_first, weylRightDual_antisymm_last,
        weylRightDual_antisymm_first g o x (e k) (e l),
        weylRightDual_antisymm_last g o x (e l) (e k), neg_neg, neg_neg, hlt ‹j < i› ‹l < k›]
    | simp only [hsf, hsl]

/-- **Four-dimensional Lorentzian Weyl Hodge involution** `(* W)* = -W` in any finite basis
`b` at a point `x` with Lorentzian signature `g.signature x = (3, 1)`. -/
theorem weylRightDual_weylRightDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (hgx : g.signature x = (3, 1)) (b : Module.Basis ι ℝ (TangentSpace I x))
    (a u c d : TangentSpace I x) :
    (1 / 2 : ℝ) * ∑ p, ∑ q,
        lorentzianVolumeForm g o x ![c, d, b p, b q] *
          weylRightDual g o x a u
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b q) =
      -penroseWeylTensor g x a u c d := by
  obtain ⟨e, ε, hori, hε, hb⟩ := exists_oriented_pseudoOrthonormalBasis g o x
  have hprod := prod_eps_eq_neg_one_of_signature g hgx e ε hε hb
  have ha := isAlgebraicWeyl_penroseWeylTensor g (finrank_ne_two_of_orientation4 o) x
  have hvol := lorentzianVolumeForm_eq_det_of_pseudoOrthonormal g o x e ε hori hε hb
  let dual := (g x).toBilinForm.dualBasis (g.nondegenerate x) e
  let L1 : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := (1 / 2 : ℝ) •
    ∑ p : Fin 4, ∑ q : Fin 4, lorentzianVolumeForm g o x ![c, d, e p, e q] •
      flipBilin4 (weylRightDual g o x) (dual p) (dual q)
  rw [show (1 / 2 : ℝ) * ∑ p, ∑ q, lorentzianVolumeForm g o x ![c, d, b p, b q] *
        weylRightDual g o x a u ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) b q) = L1 a u by
    simpa only [L1, volLastBilin, flipBilin4, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.mk₂_apply, smul_eq_mul] using congrArg ((1 / 2 : ℝ) * ·)
        (sum_dualBasis₂_real_eq' (g x).toBilinForm (g.nondegenerate x)
          (volLastBilin (lorentzianVolumeForm g o x) c d) (weylRightDual g o x a u) b e)]
  refine bilin_eq_of_basis e (B₁ := L1) (B₂ := -flipBilin4 (penroseWeylTensor g x) c d)
    (fun i j ↦ ?_) a u
  let L2 : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := (1 / 2 : ℝ) •
    ∑ p : Fin 4, ∑ q : Fin 4, weylRightDual g o x (e i) (e j) (dual p) (dual q) •
      volFirstBilin (lorentzianVolumeForm g o x) (e p) (e q)
  refine (show L1 (e i) (e j) = L2 c d by
    simp only [L1, L2, flipBilin4, volFirstBilin, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.mk₂_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    ).trans (bilin_eq_of_basis e (B₁ := L2)
    (B₂ := -penroseWeylTensor g x (e i) (e j)) (fun k l ↦ ?_) c d)
  simp only [L2, volFirstBilin, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.neg_apply,
    LinearMap.mk₂_apply, smul_eq_mul]
  rw [show ∑ p : Fin 4, ∑ q : Fin 4, weylRightDual g o x (e i) (e j) (dual p) (dual q) *
        lorentzianVolumeForm g o x ![e k, e l, e p, e q] =
      ∑ p : Fin 4, ∑ q : Fin 4, ε p * ε q * ((Matrix.of (delta4Z k l p q)).det : ℝ) *
        dualClosed ε (fun r s t w ↦ penroseWeylTensor g x (e r) (e s) (e t) (e w)) i j p q by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [dual]
    simp_rw [dualBasis_eq_pseudoOrthonormal' (g x).toBilinForm (g.nondegenerate x) e ε hε hb]
    rw [hvol, basis_det_eq_delta e k l p q]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      weylRightDual_basis_eq_dualClosed g o x e ε hori hε hb]; ring,
    dualSum_eq_dualClosed ε _ (fun p q r s ↦ by rw [dualClosed_antisymm_last]) i j k l,
    dualClosed_dualClosed ε _ (fun p q r s ↦ ha.antisymm_last (e p) (e q) (e r) (e s))
      (fun p q r ↦ ha.self_last (e p) (e q) (e r)) i j k l, hprod, neg_one_mul]

/-- Global `IsLorentzianMetric 3 g` specialization of `weylRightDual_weylRightDual`. -/
theorem weylRightDual_weylRightDual_of_isLorentzianMetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hg : IsLorentzianMetric 3 g)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (a u c d : TangentSpace I x) :
    (1 / 2 : ℝ) * ∑ p, ∑ q,
        lorentzianVolumeForm g o x ![c, d, b p, b q] *
          weylRightDual g o x a u
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b q) =
      -penroseWeylTensor g x a u c d :=
  weylRightDual_weylRightDual g o ((isLorentzianMetric_iff 3 g).mp hg x) b a u c d

/-- **Real part of the quadratic complex Weyl scalar**: at any point `x` with Lorentzian
signature `g.signature x = (3, 1)`, `(weylScalarA g o x).re = (1 / 2) * g.weylScalar x`. -/
theorem re_weylScalarA_eq_half_weylScalar
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (hgx : g.signature x = (3, 1)) :
    (weylScalarA g o x).re = (1 / 2 : ℝ) * g.weylScalar x := by
  obtain ⟨e, ε, hori, hε, hb⟩ := exists_oriented_pseudoOrthonormalBasis g o x
  have hprod := prod_eps_eq_neg_one_of_signature g hgx e ε hε hb
  have ha := isAlgebraicWeyl_penroseWeylTensor g (finrank_ne_two_of_orientation4 o) x
  let f i j k l := penroseWeylTensor g x (e i) (e j) (e k) (e l)
  have hre_term (i j k l : Fin 4) :
      ((ε i * ε j * ε k * ε l : ℝ) • selfDualWeyl g o x (e i) (e j) (e k) (e l) ^ 2).re =
        (1 / 4 : ℝ) * (ε i * ε j * ε k * ε l * (f i j k l ^ 2 - dualClosed ε f i j k l ^ 2)) := by
    rw [selfDualWeyl_apply, weylRightDual_basis_eq_dualClosed g o x e ε hori hε hb,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, sq, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_sub]; ring
  rw [show weylScalarA g o x = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      (ε i * ε j * ε k * ε l : ℝ) • selfDualWeyl g o x (e i) (e j) (e k) (e l) ^ 2 by
    rw [weylScalarA_eq_sum_dualBasis g o x e]
    iterate 4 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
    simp_rw [dualBasis_eq_pseudoOrthonormal' (g x).toBilinForm (g.nondegenerate x) e ε hε hb]
    simp only [map_smul, LinearMap.smul_apply, Complex.real_smul, Complex.ofReal_mul]; ring]
  simp only [Complex.re_sum, hre_term, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  have hdual_sum (i j : Fin 4) :
      ∑ k : Fin 4, ∑ l : Fin 4, ε i * ε j * ε k * ε l * dualClosed ε f i j k l ^ 2 =
        -(∑ k : Fin 4, ∑ l : Fin 4, ε i * ε j * ε k * ε l * f i j k l ^ 2) := by
    have hsq := sum_sq_dualClosed ε f (fun p q r s ↦ ha.antisymm_last (e p) (e q) (e r) (e s))
      (fun p q r ↦ ha.self_last (e p) (e q) (e r)) i j
    rw [hprod, neg_one_mul] at hsq
    simp_rw [mul_assoc (ε i * ε j), ← Finset.mul_sum, hsq, mul_neg]
  simp only [hdual_sum, Finset.sum_neg_distrib, show g.weylScalar x =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ε i * ε j * ε k * ε l * f i j k l ^ 2 by
    rw [g.weylScalar_def x, ← LinearMap.BilinForm.weylQuadScalar_neg (g x).toBilinForm
        (g.nondegenerate x) (g.weylTensor g.leviCivitaConnection x), ← penroseWeylTensor_def,
      LinearMap.BilinForm.weylQuadScalar_eq_sum_pseudoOrthonormal (g x).toBilinForm
        (g.nondegenerate x) (penroseWeylTensor g x) e ε hε hb]]; ring

/-- Global `IsLorentzianMetric 3 g` specialization of `re_weylScalarA_eq_half_weylScalar`. -/
theorem re_weylScalarA_eq_half_weylScalar_of_isLorentzianMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hg : IsLorentzianMetric 3 g)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    (weylScalarA g o x).re = (1 / 2 : ℝ) * g.weylScalar x :=
  re_weylScalarA_eq_half_weylScalar g o ((isLorentzianMetric_iff 3 g).mp hg x)

end HodgeDuality

end Lorentzian

end
