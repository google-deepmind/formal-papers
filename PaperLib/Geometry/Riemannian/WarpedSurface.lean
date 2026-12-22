module


public import PaperLib.Geometry.Riemannian.IsometryLaplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Flat Circles and Two-Dimensional Warped Cylindrical Surfaces

Smooth Riemannian geometry of the flat circle `AddCircle p = ℝ ⧸ pℤ` (`p > 0`) and two-dimensional
warped cylindrical surfaces `ℝ ×_f AddCircle p` with metric `dx² + f(x)² dθ²` (`f > 0` smooth).

## References

* M. P. do Carmo, *Differential Geometry of Curves and Surfaces*, Prentice–Hall, 1976, §4-6.
* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 7.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Ch. 2, 7, 8.
* Davide Buoso, Vladimir Lotoreichik, *A note on the failure of Payne's inequality on manifolds
  with boundary*, arXiv:2610.20097 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold MeasureTheory Set Topology VectorField
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix

namespace TauCeti.Manifold

private lemma measurableEmbedding_ofWithMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
    [BorelSpace M] (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    MeasurableEmbedding (WithMetric.ofWithMetric : WithMetric g → M) := by
  simpa only [WithMetric.coe_homeomorph] using (WithMetric.homeomorph g).measurableEmbedding

private lemma measurableSet_extChartAt_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    (α : M) {s : Set M} (hs : MeasurableSet s) :
    @MeasurableSet E TauCeti.extChartAtMeasurableSpaceE
      ((extChartAt I α) '' (s ∩ (extChartAt I α).source)) := by
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  rw [← Set.image_domRestrict]
  exact (TauCeti.measurableEmbedding_extChartAt_restrict (I := I) α).measurableSet_image.mpr
    (hs.preimage measurable_subtypeVal)

/-! ### Section 1: The Flat Circle `AddCircle p` -/

section FlatAddCircle

variable (p : ℝ) [hp : Fact (0 < p)]

private lemma addCircle_symmL_trivializationAt_apply (θ₀ θ : AddCircle p)
    (hθ : θ ∈ (chartAt ℝ θ₀).source) (v : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ) θ
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).symmL ℝ θ v) = v := by
  have hz := (extChartAt 𝓘(ℝ) θ₀).map_source (by simpa only [extChartAt_source] using hθ)
  have h1 := congrArg (fun L ↦ L v) (TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ)) hθ)
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h1
  change ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).symmL ℝ θ v : ℝ) = v
  rw [h1]; exact congrArg (fun L ↦ L v) (AddCircle.mfderiv_extChartAt_symm θ₀ hz)

private lemma flatAddCircle_descend_compat (t t' : ℝ) (v w : TangentSpace 𝓘(ℝ) t)
    (v' w' : TangentSpace 𝓘(ℝ) t') (_ : (t : AddCircle p) = (t' : AddCircle p))
    (hv : mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) t v =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) t' v')
    (hw : mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) t w =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) t' w') :
    ((riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).inner t v w =
      ((riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).inner t' v' w' := by
  rw [AddCircle.mfderiv_coe, AddCircle.mfderiv_coe] at hv hw
  rw [ContMDiffRiemannianMetric.ofLE_inner]
  change inner ℝ (v : ℝ) (w : ℝ) = inner ℝ (v' : ℝ) (w' : ℝ)
  have hv' : (v : ℝ) = (v' : ℝ) := hv; have hw' : (w : ℝ) = (w' : ℝ) := hw
  rw [hv', hw']; rfl

/-- The canonical flat smooth Riemannian metric `dθ²` on `AddCircle p` (`p > 0`), obtained by
descending the standard Euclidean metric of `ℝ` along the local diffeomorphism `ℝ → AddCircle p`. -/
def flatAddCircleMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun θ : AddCircle p ↦ TangentSpace 𝓘(ℝ) θ) :=
  ((riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).descend
    (f := ((↑) : ℝ → AddCircle p)) (AddCircle.isLocalDiffeomorph_coe p ((∞ : ℕ∞ω) + 1))
    QuotientAddGroup.mk_surjective (flatAddCircle_descend_compat p)

/-- Evaluation of `flatAddCircleMetric` on tangent vectors of `AddCircle p`: `g_θ(v, w) = v * w`. -/
@[simp]
theorem flatAddCircleMetric_inner (θ : AddCircle p) (v w : TangentSpace 𝓘(ℝ) θ) :
    (flatAddCircleMetric p).inner θ v w =
      tangentSpaceCastModel 𝓘(ℝ) θ v * tangentSpaceCastModel 𝓘(ℝ) θ w := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hdesc := ((riemannianMetricVectorSpace ℝ).ofLE
      (le_top : (∞ : ℕ∞ω) ≤ ω)).descend_inner_mfderiv
    (AddCircle.isLocalDiffeomorph_coe p ((∞ : ℕ∞ω) + 1)) QuotientAddGroup.mk_surjective
    (flatAddCircle_descend_compat p) t
    ((NormedSpace.fromTangentSpace t).symm (tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle p) v))
    ((NormedSpace.fromTangentSpace t).symm (tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle p) w))
  rw [AddCircle.mfderiv_coe, ContMDiffRiemannianMetric.ofLE_inner] at hdesc
  have h1 : (flatAddCircleMetric p).inner (t : AddCircle p) v w =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle p) v)
        (tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle p) w) := hdesc
  rw [h1, RCLike.inner_apply, conj_trivial, mul_comm]

/-- `WithMetric (flatAddCircleMetric p)` is Hausdorff. -/
instance instT2SpaceFlatAddCircle : T2Space (WithMetric (flatAddCircleMetric p)) :=
  (WithMetric.homeomorph (flatAddCircleMetric p)).symm.t2Space

/-- `WithMetric (flatAddCircleMetric p)` is second countable. -/
instance instSecondCountableFlatAddCircle :
    SecondCountableTopology (WithMetric (flatAddCircleMetric p)) :=
  (WithMetric.homeomorph (flatAddCircleMetric p)).isInducing.secondCountableTopology

/-- `WithMetric (flatAddCircleMetric p)` is nonempty. -/
instance instNonemptyFlatAddCircle : Nonempty (WithMetric (flatAddCircleMetric p)) :=
  ⟨WithMetric.toWithMetric (flatAddCircleMetric p) 0⟩

/-- `WithMetric (flatAddCircleMetric p)` is connected. -/
instance instConnectedSpaceFlatAddCircle : ConnectedSpace (WithMetric (flatAddCircleMetric p)) :=
  (WithMetric.homeomorph (flatAddCircleMetric p)).symm.connectedSpace_iff.mp inferInstance

private lemma mfderiv_coe_flatAddCircle (t : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ)
      (fun s : ℝ ↦ WithMetric.toWithMetric (flatAddCircleMetric p) (s : AddCircle p)) t =
      ContinuousLinearMap.id ℝ ℝ := by
  have hcomp := mfderiv_comp t
    (WithMetric.contMDiff_toWithMetric (g := flatAddCircleMetric p) (k := 1)
      |>.mdifferentiableAt one_ne_zero) (AddCircle.hasMFDerivAt_coe p t).mdifferentiableAt
  rw [show (fun s : ℝ ↦ WithMetric.toWithMetric (flatAddCircleMetric p) (s : AddCircle p)) =
      WithMetric.toWithMetric (flatAddCircleMetric p) ∘ ((↑) : ℝ → AddCircle p) from rfl,
    hcomp, WithMetric.mfderiv_toWithMetric, AddCircle.mfderiv_coe]; rfl

/-- The universal covering map `ℝ → WithMetric (flatAddCircleMetric p)` sending `t` to `[t]`
is a `C^∞` local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_coe_flatAddCircle :
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ) 𝓘(ℝ)
      (fun t : ℝ ↦ WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) where
  contMDiff := WithMetric.contMDiff_toWithMetric.comp (AddCircle.contMDiff_coe p ∞)
  isInvertible_mfderiv t := by
    rw [mfderiv_coe_flatAddCircle p t]; exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  inner_mfderiv t v w := by
    rw [mfderiv_coe_flatAddCircle p t, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply]
    change (flatAddCircleMetric p).inner (t : AddCircle p)
        ((tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle p)).symm (NormedSpace.fromTangentSpace t v))
        ((tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle p)).symm (NormedSpace.fromTangentSpace t w)) =
      inner ℝ v w
    rw [flatAddCircleMetric_inner, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, inner_tangentSpace_vectorSpace, RCLike.inner_apply,
      conj_trivial, mul_comm]

private lemma mgradient_real_eq_deriv (g : ℝ → ℝ) (t : ℝ) :
    NormedSpace.fromTangentSpace t (mgradient 𝓘(ℝ) g t) = deriv g t := by
  have hi := inner_mgradient (I := 𝓘(ℝ)) (f := g) (x := t) ((NormedSpace.fromTangentSpace t).symm 1)
  rwa [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, RCLike.inner_apply,
    conj_trivial, one_mul, mvfderiv_eq_fderiv_apply, NormedSpace.fromTangentSpace_symm_apply,
    fderiv_apply_one_eq_deriv] at hi

private lemma hessian_real_eq_deriv_deriv {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) :
    hessian 𝓘(ℝ) g t ((NormedSpace.fromTangentSpace t).symm 1)
      ((NormedSpace.fromTangentSpace t).symm 1) = deriv (deriv g) t := by
  have hgrad_eq : gradient g = deriv g := funext fun y ↦ by
    have h1 : inner ℝ (gradient g y) (1 : ℝ) = fderiv ℝ g y 1 := inner_gradient_left
    change (1 : ℝ) * gradient g y = deriv g y at h1; simpa using h1
  rw [hessian_eq_iteratedFDeriv_model_space
      (hgrad_eq ▸ (hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    ContinuousLinearEquiv.apply_symm_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hfd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa only [fderiv_apply_one_eq_deriv] using
    (show deriv (fun y ↦ fderiv ℝ g y 1) t = fderiv ℝ (fderiv ℝ g) t 1 1 by
      simpa using (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℝ) t)).hasDerivAt.deriv).symm

private lemma laplaceBeltrami_real_eq_deriv_deriv {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) :
    laplaceBeltrami 𝓘(ℝ) g t = deriv (deriv g) t := by
  let b : OrthonormalBasis (Fin 1) ℝ (TangentSpace 𝓘(ℝ) t) :=
    OrthonormalBasis.mkOfOrthogonalEqBot (v := fun _ ↦ (NormedSpace.fromTangentSpace t).symm 1)
      (by rw [orthonormal_iff_ite]; intro i j; rw [Fin.eq_zero i, Fin.eq_zero j, ite_eq_left rfl,
            inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
            real_inner_self_eq_norm_sq, norm_one, one_pow])
      (by rw [Submodule.eq_bot_iff]; intro x hx
          have h0 := hx ((NormedSpace.fromTangentSpace t).symm 1) (Submodule.subset_span ⟨0, rfl⟩)
          rw [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply] at h0
          exact (NormedSpace.fromTangentSpace t).injective (by simpa [RCLike.inner_apply] using h0))
  rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ) g t b, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, show b 0 = (NormedSpace.fromTangentSpace t).symm 1 by simp [b],
    hessian_real_eq_deriv_deriv hg]

/-- On `WithMetric (flatAddCircleMetric p)`, the Riemannian gradient of `u` at `[t]` equals
the 1D derivative of the periodic lift `s ↦ u [s]` at `t`. -/
theorem mgradient_flatAddCircleMetric {u : WithMetric (flatAddCircleMetric p) → ℝ} {t : ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) u
      (WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) :
    tangentSpaceCastModel 𝓘(ℝ)
        (WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))
        (mgradient 𝓘(ℝ) u (WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) =
      deriv (fun s : ℝ ↦
        u (WithMetric.toWithMetric (flatAddCircleMetric p) (s : AddCircle p))) t := by
  set θ := WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)
  have hcast : tangentSpaceCastModel 𝓘(ℝ) θ (mgradient 𝓘(ℝ) u θ) =
      NormedSpace.fromTangentSpace t (mgradient 𝓘(ℝ) (u ∘ fun s : ℝ ↦
        WithMetric.toWithMetric (flatAddCircleMetric p) (s : AddCircle p)) t) := by
    rw [← (isLocalRiemannianIsometry_coe_flatAddCircle p).mfderiv_mgradient_comp hu,
      mfderiv_coe_flatAddCircle p t]; rfl
  rw [hcast, mgradient_real_eq_deriv]; rfl

/-- Norm of the Riemannian gradient on `WithMetric (flatAddCircleMetric p)`. -/
theorem norm_mgradient_flatAddCircleMetric {u : WithMetric (flatAddCircleMetric p) → ℝ} {t : ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) u
      (WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) :
    ‖mgradient 𝓘(ℝ) u (WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))‖ =
      |deriv (fun s : ℝ ↦
        u (WithMetric.toWithMetric (flatAddCircleMetric p) (s : AddCircle p))) t| := by
  set θ := WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)
  have hsq : ‖mgradient 𝓘(ℝ) u θ‖ ^ 2 = |deriv (fun s : ℝ ↦
      u (WithMetric.toWithMetric (flatAddCircleMetric p) (s : AddCircle p))) t| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
    change (flatAddCircleMetric p).inner θ.ofWithMetric
        ((tangentSpaceCastModel 𝓘(ℝ) θ.ofWithMetric).symm
          (tangentSpaceCastModel 𝓘(ℝ) θ (mgradient 𝓘(ℝ) u θ)))
        ((tangentSpaceCastModel 𝓘(ℝ) θ.ofWithMetric).symm
          (tangentSpaceCastModel 𝓘(ℝ) θ (mgradient 𝓘(ℝ) u θ))) = _
    rw [flatAddCircleMetric_inner, ContinuousLinearEquiv.apply_symm_apply,
      mgradient_flatAddCircleMetric p hu, sq_abs, sq]
  nlinarith [norm_nonneg (mgradient 𝓘(ℝ) u θ), abs_nonneg (deriv (fun s : ℝ ↦
    u (WithMetric.toWithMetric (flatAddCircleMetric p) (s : AddCircle p))) t)]

/-- On `WithMetric (flatAddCircleMetric p)`, the Laplace–Beltrami operator of a `C²` function `u`
at `[t]` equals the second derivative of its periodic lift `s ↦ u [s]` at `t`. -/
theorem laplaceBeltrami_flatAddCircleMetric {u : WithMetric (flatAddCircleMetric p) → ℝ} {t : ℝ}
    (hu : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 u
      (WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) :
    laplaceBeltrami 𝓘(ℝ) u (WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) =
      deriv (deriv (fun s : ℝ ↦
        u (WithMetric.toWithMetric (flatAddCircleMetric p) (s : AddCircle p)))) t := by
  have _ : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ
      (fun θ : WithMetric (flatAddCircleMetric p) ↦ TangentSpace 𝓘(ℝ) θ) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hiso := isLocalRiemannianIsometry_coe_flatAddCircle p
  rw [← hiso.laplaceBeltrami_comp hu]
  exact laplaceBeltrami_real_eq_deriv_deriv
    (contMDiffAt_iff_contDiffAt.mp (hu.comp t (hiso.contMDiff.contMDiffAt.of_le (by simp))))

private lemma volume_addCircle_image_eq {A : Set ℝ} (hA : MeasurableSet A)
    (hinj : Set.InjOn ((↑) : ℝ → AddCircle p) A) :
    (volume : Measure (AddCircle p)) (((↑) : ℝ → AddCircle p) '' A) = volume A := by
  let I : ℤ → Set ℝ := fun k ↦ Ioc (k * p) (k * p + p)
  have hI_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂)) := fun k₁ k₂ hne ↦ by
    change Disjoint (I k₁) (I k₂); rw [Set.disjoint_left]; intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with h | h
    · have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Int.add_one_le_iff.mpr h
      nlinarith [hp.out, hx₁.2, hx₂.1]
    · have : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast Int.add_one_le_iff.mpr h
      nlinarith [hp.out, hx₁.1, hx₂.2]
  have hA_eq : A = ⋃ k : ℤ, (A ∩ I k) := by
    rw [← inter_iUnion, show (⋃ k : ℤ, I k) = univ by
      ext x; simp only [mem_iUnion, mem_univ, iff_true, I]; refine ⟨⌈x / p⌉ - 1, ?_, ?_⟩
      · have := (lt_div_iff₀ hp.out).mp (show (⌈x / p⌉ : ℝ) - 1 < x / p by
          linarith [Int.ceil_lt_add_one (x / p)]); push_cast; linarith
      · have := (div_le_iff₀ hp.out).mp (Int.le_ceil (x / p)); push_cast; linarith, inter_univ]
  have himg_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (((↑) : ℝ → AddCircle p) '' (A ∩ I k₁))
      (((↑) : ℝ → AddCircle p) '' (A ∩ I k₂))) := fun k₁ k₂ hne ↦ by
    change Disjoint _ _; rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    exact Set.disjoint_left.mp (hI_disj hne) hx₁.2 ((hinj hx₁.1 hx₂.1 heq.symm) ▸ hx₂.2)
  have himg_meas (k : ℤ) : MeasurableSet (((↑) : ℝ → AddCircle p) '' (A ∩ I k)) := by
    let e := (AddCircle.measurableEquivIoc p (k * p)).symm
    rw [show ((↑) : ℝ → AddCircle p) '' (A ∩ I k) = e '' (Subtype.val ⁻¹' (A ∩ I k)) by
      ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx.2⟩, hx, h⟩, fun ⟨⟨x, _⟩, hx, h⟩ ↦ ⟨x, hx, h⟩⟩]
    exact e.measurableEmbedding.measurableSet_image.mpr
      ((hA.inter measurableSet_Ioc).preimage measurable_subtypeVal)
  rw [show ((↑) : ℝ → AddCircle p) '' A = ⋃ k : ℤ, ((↑) : ℝ → AddCircle p) '' (A ∩ I k) by
      conv_lhs => rw [hA_eq]; exact Set.image_iUnion, measure_iUnion himg_disj himg_meas]
  conv_rhs => rw [hA_eq]
  rw [measure_iUnion (fun _ _ h ↦ (hI_disj h).mono inter_subset_right inter_subset_right)
    fun _ ↦ hA.inter measurableSet_Ioc]
  refine tsum_congr fun k ↦ ?_
  rw [AddCircle.add_projection_respects_measure p (k * p) (himg_meas k)]
  congr 1; ext x; simp only [mem_inter_iff, mem_preimage, mem_image]
  refine ⟨fun ⟨⟨y, ⟨hyA, hyI⟩, hyx⟩, hxI⟩ ↦ ?_, fun ⟨hxA, hxI⟩ ↦ ⟨⟨x, ⟨hxA, hxI⟩, rfl⟩, hxI⟩⟩
  have h1 := congrArg (AddCircle.equivIoc p (k * p)) hyx
  rw [AddCircle.equivIoc_coe_eq hyI, AddCircle.equivIoc_coe_eq hxI] at h1
  cases congrArg Subtype.val h1; exact ⟨hyA, hxI⟩

private lemma volume_addCircle_extChartAt_image (α : AddCircle p) {s : Set (AddCircle p)}
    (hs : MeasurableSet s) :
    (volume : Measure ℝ) ((extChartAt 𝓘(ℝ) α) '' (s ∩ (extChartAt 𝓘(ℝ) α).source)) =
      (volume : Measure (AddCircle p)) (s ∩ (chartAt ℝ α).source) := by
  set A : Set ℝ := (extChartAt 𝓘(ℝ) α) '' (s ∩ (extChartAt 𝓘(ℝ) α).source)
  have hA_tgt : A ⊆ (extChartAt 𝓘(ℝ) α).target :=
    (Set.image_mono inter_subset_right).trans (extChartAt 𝓘(ℝ) α).image_source_eq_target.subset
  have himg : ((↑) : ℝ → AddCircle p) '' A = s ∩ (chartAt ℝ α).source := by
    ext x; constructor
    · rintro ⟨_, ⟨z, ⟨hzs, hzsrc⟩, rfl⟩, rfl⟩
      rw [AddCircle.coe_extChartAt_apply α hzsrc]
      exact ⟨hzs, by simpa only [extChartAt_source] using hzsrc⟩
    · rintro ⟨hxs, hxsrc⟩
      have hxsrc' : x ∈ (extChartAt 𝓘(ℝ) α).source := by simpa only [extChartAt_source] using hxsrc
      exact ⟨extChartAt 𝓘(ℝ) α x, ⟨x, ⟨hxs, hxsrc'⟩, rfl⟩, AddCircle.coe_extChartAt_apply α hxsrc'⟩
  rw [← himg, volume_addCircle_image_eq p (measurableSet_extChartAt_image α hs)]
  intro y₁ hy₁ y₂ hy₂ heq
  have h := congrArg (extChartAt 𝓘(ℝ) α) ((AddCircle.extChartAt_symm_apply α (hA_tgt hy₁)).trans
    (heq.trans (AddCircle.extChartAt_symm_apply α (hA_tgt hy₂)).symm))
  rwa [(extChartAt 𝓘(ℝ) α).right_inv (hA_tgt hy₁), (extChartAt 𝓘(ℝ) α).right_inv (hA_tgt hy₂)] at h

/-- The pushforward of the Riemannian volume measure of `WithMetric (flatAddCircleMetric p)` along
`WithMetric.ofWithMetric` equals the canonical Haar measure `volume` on `AddCircle p` of total
mass `p`. -/
theorem map_ofWithMetric_riemannianVolume_flatAddCircle :
    Measure.map WithMetric.ofWithMetric
        (TauCeti.riemannianVolume 𝓘(ℝ) (WithMetric (flatAddCircleMetric p))) =
      (volume : Measure (AddCircle p)) := by
  let _ : RiemannianBundle (fun θ : AddCircle p ↦ TangentSpace 𝓘(ℝ) θ) :=
    ⟨(flatAddCircleMetric p).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ℝ (fun θ : AddCircle p ↦ TangentSpace 𝓘(ℝ) θ) :=
    Bundle.instIsContinuousRiemannianBundle (flatAddCircleMetric p).toContinuousRiemannianMetric
  rw [(TauCeti.WithMetric.measurePreserving_ofWithMetric (flatAddCircleMetric p)).map_eq]
  change TauCeti.riemannianVolume 𝓘(ℝ) (AddCircle p) = (volume : Measure (AddCircle p))
  symm; rw [TauCeti.eq_riemannianVolume_iff]; intro α; ext s hs
  rw [Measure.restrict_apply hs, TauCeti.chartRiemannianVolume_apply (I := 𝓘(ℝ)) α hs]
  have hρ_pos := TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ)) α (mem_baseSet_trivializationAt ℝ _ α)
  have hhaar : (Module.finBasis ℝ ℝ).addHaar =
      (TauCeti.chartVolumeDensity (I := 𝓘(ℝ)) α α)⁻¹.toNNReal • (volume : Measure ℝ) :=
    Measure.map_id.symm.trans <| TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume
      (I := 𝓘(ℝ)) (F := ℝ) α (ContinuousLinearEquiv.refl ℝ ℝ) fun v w ↦ by
        change inner ℝ v w = (flatAddCircleMetric p).inner α _ _
        rw [flatAddCircleMetric_inner,
          addCircle_symmL_trivializationAt_apply p α α (mem_chart_source ℝ α),
          addCircle_symmL_trivializationAt_apply p α α (mem_chart_source ℝ α),
          RCLike.inner_apply, conj_trivial, mul_comm]
  set A : Set ℝ := (extChartAt 𝓘(ℝ) α) '' (s ∩ (extChartAt 𝓘(ℝ) α).source)
  have hdens (x : AddCircle p) (hx : x ∈ (chartAt ℝ α).source) :
      TauCeti.chartVolumeDensity (I := 𝓘(ℝ)) α x = TauCeti.chartVolumeDensity (I := 𝓘(ℝ)) α α := by
    simp only [TauCeti.chartVolumeDensity_def]; congr 2; ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL]
    change (flatAddCircleMetric p).inner x _ _ = (flatAddCircleMetric p).inner α _ _
    simp only [flatAddCircleMetric_inner, addCircle_symmL_trivializationAt_apply p α x hx,
      addCircle_symmL_trivializationAt_apply p α α (mem_chart_source ℝ α)]
  rw [setLIntegral_congr_fun (measurableSet_extChartAt_image α hs) (fun y hy ↦
        congrArg ENNReal.ofReal <| hdens _ (by
          simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ) α).map_target
            ((Set.image_mono inter_subset_right).trans
              (extChartAt 𝓘(ℝ) α).image_source_eq_target.subset hy))),
    setLIntegral_const, hhaar, smul_apply, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
  change (volume : Measure (AddCircle p)) (s ∩ (chartAt ℝ α).source) =
    ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ)) α α) *
      ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ)) α α)⁻¹ * volume A
  rw [← ENNReal.ofReal_mul hρ_pos.le, mul_inv_cancel₀ hρ_pos.ne', ENNReal.ofReal_one, one_mul,
    volume_addCircle_extChartAt_image p α hs]

/-- The total Riemannian volume of `WithMetric (flatAddCircleMetric p)` equals `p`. -/
@[simp]
theorem volume_flatAddCircleMetric :
    TauCeti.riemannianVolume 𝓘(ℝ) (WithMetric (flatAddCircleMetric p)) Set.univ =
      ENNReal.ofReal p := by
  have h := congrArg (fun μ : Measure (AddCircle p) ↦ μ Set.univ)
    (map_ofWithMetric_riemannianVolume_flatAddCircle p)
  rwa [Measure.map_apply WithMetric.continuous_ofWithMetric.measurable MeasurableSet.univ,
    Set.preimage_univ, AddCircle.measure_univ] at h

/-- Integration against the Riemannian volume of `WithMetric (flatAddCircleMetric p)` equals
integration over `[0, p]` against Lebesgue measure. -/
theorem integral_flatAddCircleMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : AddCircle p → E) :
    ∫ θ, φ θ.ofWithMetric ∂TauCeti.riemannianVolume 𝓘(ℝ) (WithMetric (flatAddCircleMetric p)) =
      ∫ t in (0 : ℝ)..p, φ (t : AddCircle p) := by
  rw [← (measurableEmbedding_ofWithMetric (flatAddCircleMetric p)).integral_map φ,
    map_ofWithMetric_riemannianVolume_flatAddCircle p]
  simpa only [zero_add] using (AddCircle.intervalIntegral_preimage p 0 φ).symm

end FlatAddCircle

/-! ### Section 2: 2D Sectional Curvature Reduction -/

section DimTwoSectionalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- In a 2-dimensional tangent space, sectional curvature is independent of the choice of
linearly independent spanning pair: if one linearly independent pair `(e₁, e₂)` has sectional
curvature `k`, then `cov` has sectional curvature `k` at `x`. -/
theorem hasSectionalCurvatureAt_of_linearIndependent_of_finrank_eq_two
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (k : ℝ) (hdim : Module.finrank ℝ (TangentSpace I x) = 2)
    (e₁ e₂ : TangentSpace I x) (he : LinearIndependent ℝ ![e₁, e₂])
    (hk : cov.sectionalCurvature hcov x e₁ e₂ = k) :
    cov.HasSectionalCurvatureAt hcov x k := by
  let b := basisOfLinearIndependentOfCardEqFinrank he (by simp [hdim])
  rw [hasSectionalCurvatureAt_iff]; intro u v huv
  let a : ℝ := b.repr u 0; let b' : ℝ := b.repr u 1
  let c : ℝ := b.repr v 0; let d : ℝ := b.repr v 1
  have hu_eq : u = a • e₁ + b' • e₂ := by
    simpa only [b, Fin.sum_univ_two, coe_basisOfLinearIndependentOfCardEqFinrank,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using (b.sum_repr u).symm
  have hv_eq : v = c • e₁ + d • e₂ := by
    simpa only [b, Fin.sum_univ_two, coe_basisOfLinearIndependentOfCardEqFinrank,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using (b.sum_repr v).symm
  have hdet : a * d - b' * c ≠ 0 := fun h0 ↦ by
    have hlin := Fintype.linearIndependent_iff.mp huv
    have ha0 : a = 0 := by
      simpa using hlin ![-c, a] (by simpa [Fin.sum_univ_two] using
        (show (-c) • u + a • v = 0 by rw [hu_eq, hv_eq, ← zero_smul ℝ e₂, ← h0]; module)) 1
    have hb'0 : b' = 0 := neg_eq_zero.mp (by
      simpa using hlin ![d, -b'] (by simpa [Fin.sum_univ_two] using
        (show d • u + (-b') • v = 0 by rw [hu_eq, hv_eq, ← zero_smul ℝ e₁, ← h0]; module)) 1)
    exact huv.ne_zero 0 (by simp [hu_eq, ha0, hb'0])
  have hstep (r s : ℝ) (hr : r ≠ 0) :
      cov.sectionalCurvature hcov x e₂ (r • e₁ + s • e₂) = cov.sectionalCurvature hcov x e₁ e₂ := by
    rw [cov.sectionalCurvature_add_smul_right hcov x e₂ (r • e₁) s]
    conv_lhs => rw [show e₂ = (1 : ℝ) • e₂ from (one_smul ℝ e₂).symm]
    rw [cov.sectionalCurvature_smul_smul hcov x e₂ e₁ 1 r one_ne_zero hr,
      hcov.sectionalCurvature_comm x e₂ e₁]
  rw [← hk]
  by_cases ha : a = 0
  · rw [show u = b' • e₂ by rw [hu_eq, ha, zero_smul, zero_add], hv_eq]
    conv_lhs => rw [show c • e₁ + d • e₂ = (1 : ℝ) • (c • e₁ + d • e₂) from (one_smul _ _).symm]
    rw [cov.sectionalCurvature_smul_smul hcov x e₂ _ b' 1 (fun h ↦ hdet (by simp [ha, h]))
      one_ne_zero, hstep c d (fun h ↦ hdet (by simp [ha, h]))]
  · have hv_elim : v + (-c / a) • u = ((a * d - b' * c) / a) • e₂ := by
      rw [hu_eq, hv_eq]
      calc (c • e₁ + d • e₂) + (-c / a) • (a • e₁ + b' • e₂)
          = (c + -c / a * a) • e₁ + (d + -c / a * b') • e₂ := by module
        _ = ((a * d - b' * c) / a) • e₂ := by
          rw [show c + -c / a * a = 0 by field_simp [ha]; ring,
            show d + -c / a * b' = (a * d - b' * c) / a by field_simp [ha]; ring,
            zero_smul, zero_add]
    rw [← cov.sectionalCurvature_add_smul_right hcov x u v (-c / a), hv_elim]
    conv_lhs => rw [show u = (1 : ℝ) • u from (one_smul _ _).symm]
    rw [cov.sectionalCurvature_smul_smul hcov x u e₂ 1 _ one_ne_zero (div_ne_zero hdet ha),
      hcov.sectionalCurvature_comm x u e₂, hu_eq, hstep a b' ha]

end DimTwoSectionalCurvature

/-! ### Section 3: Warped Cylindrical Surfaces `ℝ ×_f AddCircle p` -/

section WarpedCylinder

variable (p : ℝ) [hp : Fact (0 < p)]

private lemma isLocalRiemannianIsometry_ofWithMetric_gen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g → M) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  ⟨WithMetric.contMDiff_ofWithMetric, fun q ↦ by
      rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
    fun q a b ↦ (WithMetric.inner_def q a b).symm⟩

section GeneralWarpedCylinder

variable (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x)

/-- The smooth warped-product Riemannian metric `dx² + f(x)² dθ²` on the cylinder
`ℝ × WithMetric (flatAddCircleMetric p)` for a smooth strictly positive warping function `f`. -/
def warpedCylinderMetric :
    ContMDiffRiemannianMetric (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × ℝ)
      (fun q : ℝ × WithMetric (flatAddCircleMetric p) ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
  ((riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).warpedProdTangentSpace
    f hf.contMDiff (fun x ↦ (hf_pos x).ne') (WithMetric.metric (flatAddCircleMetric p))

/-- Evaluation of `warpedCylinderMetric` on tangent vectors `(v₁, v₂)` and `(w₁, w₂)`. -/
@[simp]
theorem warpedCylinderMetric_inner
    (q : ℝ × WithMetric (flatAddCircleMetric p)) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :
    (warpedCylinderMetric p f hf hf_pos).inner q v w =
      inner ℝ (tangentSpaceProdEquiv q v).1 (tangentSpaceProdEquiv q w).1 +
        f q.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv q v).2 (tangentSpaceProdEquiv q w).2 := by
  rw [warpedCylinderMetric, ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    ContMDiffRiemannianMetric.ofLE_inner]; rfl

/-- Installing `warpedCylinderMetric` on `ℝ × WithMetric (flatAddCircleMetric p)` yields a
`TauCeti.Manifold.IsWarpedProduct` structure with warping function `f`. -/
theorem isWarpedProduct_warpedCylinderMetric :
    let _ : RiemannianBundle (fun q : ℝ × WithMetric (flatAddCircleMetric p) ↦
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
      ⟨(warpedCylinderMetric p f hf hf_pos).toRiemannianMetric⟩
    IsWarpedProduct 𝓘(ℝ) 𝓘(ℝ) (WithMetric (flatAddCircleMetric p)) f :=
  let _ : RiemannianBundle (fun q : ℝ × WithMetric (flatAddCircleMetric p) ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
    ⟨(warpedCylinderMetric p f hf hf_pos).toRiemannianMetric⟩
  ⟨fun q v w ↦ warpedCylinderMetric_inner p f hf hf_pos q v w⟩

/-- `WithMetric (warpedCylinderMetric p f hf hf_pos)` is Hausdorff. -/
instance instT2SpaceWarpedCylinder :
    T2Space (WithMetric (warpedCylinderMetric p f hf hf_pos)) :=
  (WithMetric.homeomorph (warpedCylinderMetric p f hf hf_pos)).symm.t2Space

/-- `WithMetric (warpedCylinderMetric p f hf hf_pos)` is second countable. -/
instance instSecondCountableWarpedCylinder :
    SecondCountableTopology (WithMetric (warpedCylinderMetric p f hf hf_pos)) :=
  (WithMetric.homeomorph (warpedCylinderMetric p f hf hf_pos)).isInducing.secondCountableTopology

/-- `WithMetric (warpedCylinderMetric p f hf hf_pos)` is nonempty. -/
instance instNonemptyWarpedCylinder :
    Nonempty (WithMetric (warpedCylinderMetric p f hf hf_pos)) :=
  ⟨WithMetric.toWithMetric _ (0, WithMetric.toWithMetric (flatAddCircleMetric p) 0)⟩

/-- `WithMetric (warpedCylinderMetric p f hf hf_pos)` is connected. -/
instance instConnectedSpaceWarpedCylinder :
    ConnectedSpace (WithMetric (warpedCylinderMetric p f hf hf_pos)) :=
  (WithMetric.homeomorph (warpedCylinderMetric p f hf hf_pos)).symm.connectedSpace_iff.mp
    inferInstance

/-- **Gaussian / sectional curvature of a warped cylinder.** At every point `q = (x, θ)` of
`WithMetric (warpedCylinderMetric p f hf hf_pos)`, the Levi–Civita connection has sectional
curvature `-f''(x) / f(x)`. -/
theorem hasSectionalCurvatureAt_warpedCylinderMetric
    (q : WithMetric (warpedCylinderMetric p f hf hf_pos)) :
    (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (warpedCylinderMetric p f hf hf_pos))).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))) q
      (-deriv (deriv f) q.ofWithMetric.1 / f q.ofWithMetric.1) := by
  let _ : RiemannianBundle (fun z : ℝ × WithMetric (flatAddCircleMetric p) ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :=
    ⟨(warpedCylinderMetric p f hf hf_pos).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × ℝ)
      (fun z : ℝ × WithMetric (flatAddCircleMetric p) ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :=
    Bundle.instIsContMDiffRiemannianBundle (warpedCylinderMetric p f hf hf_pos)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  set z := q.ofWithMetric
  let u₁ : TangentSpace 𝓘(ℝ) z.1 := (NormedSpace.fromTangentSpace z.1).symm 1
  let v₁ : TangentSpace 𝓘(ℝ) z.2 := (tangentSpaceCastModel 𝓘(ℝ) z.2).symm 1
  let e₁ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q :=
    (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) z).symm (u₁, 0)
  let e₂ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q :=
    (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) z).symm (0, v₁)
  have hu_ne : u₁ ≠ 0 := fun h0 ↦ by simpa [u₁] using congrArg (NormedSpace.fromTangentSpace z.1) h0
  have hv_ne : v₁ ≠ 0 := fun h0 ↦ by simpa [v₁] using congrArg (tangentSpaceCastModel 𝓘(ℝ) z.2) h0
  have he_li : LinearIndependent ℝ ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hprod := congrArg (fun w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q ↦
      tangentSpaceProdEquiv z
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) WithMetric.ofWithMetric q w))
      (show g 0 • e₁ + g 1 • e₂ = 0 by simpa [Fin.sum_univ_two] using hg)
    rw [map_add, map_smul, map_smul, map_zero, map_add, map_smul, map_smul, map_zero,
      show tangentSpaceProdEquiv z
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) WithMetric.ofWithMetric q e₁) = (u₁, 0) by
        rw [WithMetric.mfderiv_ofWithMetric_apply]
        exact ContinuousLinearEquiv.apply_symm_apply _ _,
      show tangentSpaceProdEquiv z
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) WithMetric.ofWithMetric q e₂) = (0, v₁) by
        rw [WithMetric.mfderiv_ofWithMetric_apply]
        exact ContinuousLinearEquiv.apply_symm_apply _ _] at hprod
    fin_cases i
    · exact (smul_eq_zero.mp (by simpa using congrArg Prod.fst hprod)).resolve_right hu_ne
    · exact (smul_eq_zero.mp (by simpa using congrArg Prod.snd hprod)).resolve_right hv_ne
  refine hasSectionalCurvatureAt_of_linearIndependent_of_finrank_eq_two _ _ q _
    (by rw [TauCeti.finrank_tangentSpace, Module.finrank_prod, Module.finrank_self]) e₁ e₂ he_li ?_
  have hsec := (isLocalRiemannianIsometry_ofWithMetric_gen
    (warpedCylinderMetric p f hf hf_pos)).sectionalCurvature_mfderiv q e₁ e₂
  rw [WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply] at hsec
  have hwarp := isWarpedProduct_warpedCylinderMetric p f hf hf_pos
  rw [← hsec, hwarp.sectionalCurvature_horizontal_vertical hf.contMDiff z u₁ v₁ hv_ne,
    hessian_real_eq_deriv_deriv ((hf.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffAt),
    show ‖u₁‖ ^ 2 = 1 by
      rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace]; simp [u₁],
    mul_one]

/-- **Constant sectional curvature criterion on a warped cylinder.** If the warping function
satisfies `f''(x) = -κ f(x)` everywhere, then `WithMetric (warpedCylinderMetric p f hf hf_pos)`
has constant sectional curvature `κ`. -/
theorem hasConstantSectionalCurvature_warpedCylinderMetric_of_ode
    {κ : ℝ} (hode : ∀ x : ℝ, deriv (deriv f) x = -κ * f x) :
    (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (warpedCylinderMetric p f hf hf_pos))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))) κ := by
  rw [hasConstantSectionalCurvature_iff]; intro q
  have hq := hasSectionalCurvatureAt_warpedCylinderMetric p f hf hf_pos q
  rwa [show -deriv (deriv f) q.ofWithMetric.1 / f q.ofWithMetric.1 = κ by
    rw [hode q.ofWithMetric.1]; field_simp [(hf_pos q.ofWithMetric.1).ne']] at hq

end GeneralWarpedCylinder

/-! ### Section 4: Flat Cylinders, Hyperbolic Cylinders, and Constant Rescaling -/

/-- The flat cylinder metric `dx² + ρ² dθ²` (`ρ > 0`) on
`ℝ × WithMetric (flatAddCircleMetric p)`. -/
@[expose] def flatCylinderMetric (ρ : ℝ) (hρ : 0 < ρ) :
    ContMDiffRiemannianMetric (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × ℝ)
      (fun q : ℝ × WithMetric (flatAddCircleMetric p) ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
  warpedCylinderMetric p (fun _ ↦ ρ) contDiff_const (fun _ ↦ hρ)

/-- `WithMetric (flatCylinderMetric p ρ hρ)` is Hausdorff. -/
instance instT2SpaceFlatCylinder (ρ : ℝ) (hρ : 0 < ρ) :
    T2Space (WithMetric (flatCylinderMetric p ρ hρ)) :=
  (WithMetric.homeomorph (flatCylinderMetric p ρ hρ)).symm.t2Space

/-- Every flat cylinder `dx² + ρ² dθ²` has constant sectional curvature `0`. -/
theorem hasConstantSectionalCurvature_flatCylinderMetric (ρ : ℝ) (hρ : 0 < ρ) :
    (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (flatCylinderMetric p ρ hρ))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))) 0 :=
  hasConstantSectionalCurvature_warpedCylinderMetric_of_ode p (fun _ ↦ ρ) contDiff_const
    (fun _ ↦ hρ) fun _ ↦ by simp

private lemma deriv_deriv_hyperbolicWarp (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ ρ * Real.cosh (Real.sqrt ε * y))) x =
      -(-ε) * (ρ * Real.cosh (Real.sqrt ε * x)) := by
  have hlin (y : ℝ) : HasDerivAt (fun z : ℝ ↦ Real.sqrt ε * z) (Real.sqrt ε) y := by
    simpa using (hasDerivAt_id y).const_mul (Real.sqrt ε)
  have hd1 : deriv (fun y : ℝ ↦ ρ * Real.cosh (Real.sqrt ε * y)) =
      fun y : ℝ ↦ ρ * Real.sqrt ε * Real.sinh (Real.sqrt ε * y) := funext fun y ↦ by
    have h2 : HasDerivAt (fun z : ℝ ↦ ρ * Real.cosh (Real.sqrt ε * z))
        (ρ * (Real.sinh (Real.sqrt ε * y) * Real.sqrt ε)) y :=
      ((Real.hasDerivAt_cosh _).comp y (hlin y)).const_mul ρ
    rw [h2.deriv]; ring
  have h2 : HasDerivAt (fun z : ℝ ↦ ρ * Real.sqrt ε * Real.sinh (Real.sqrt ε * z))
      (ρ * Real.sqrt ε * (Real.cosh (Real.sqrt ε * x) * Real.sqrt ε)) x :=
    ((Real.hasDerivAt_sinh _).comp x (hlin x)).const_mul (ρ * Real.sqrt ε)
  rw [hd1, h2.deriv]
  calc ρ * Real.sqrt ε * (Real.cosh (Real.sqrt ε * x) * Real.sqrt ε)
      = ρ * (Real.sqrt ε * Real.sqrt ε) * Real.cosh (Real.sqrt ε * x) := by ring
    _ = -(-ε) * (ρ * Real.cosh (Real.sqrt ε * x)) := by rw [Real.mul_self_sqrt hε.le]; ring

/-- The hyperbolic cylinder metric `dx² + ρ² cosh²(√ε x) dθ²` (`ρ > 0`, `ε ≥ 0`) on
`ℝ × WithMetric (flatAddCircleMetric p)`. -/
@[expose] def hyperbolicCylinderMetric (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) :
    ContMDiffRiemannianMetric (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × ℝ)
      (fun q : ℝ × WithMetric (flatAddCircleMetric p) ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
  warpedCylinderMetric p (fun x ↦ ρ * Real.cosh (Real.sqrt ε * x))
    (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)))
    (fun _ ↦ mul_pos hρ (Real.cosh_pos _))

/-- `WithMetric (hyperbolicCylinderMetric p ρ hρ ε)` is Hausdorff. -/
instance instT2SpaceHyperbolicCylinder (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) :
    T2Space (WithMetric (hyperbolicCylinderMetric p ρ hρ ε)) :=
  (WithMetric.homeomorph (hyperbolicCylinderMetric p ρ hρ ε)).symm.t2Space

/-- Every hyperbolic cylinder `dx² + ρ² cosh²(√ε x) dθ²` (`ε > 0`) has constant sectional
curvature `-ε`. -/
theorem hasConstantSectionalCurvature_hyperbolicCylinderMetric (ρ : ℝ) (hρ : 0 < ρ)
    (ε : ℝ) (hε : 0 < ε) :
    (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (hyperbolicCylinderMetric p ρ hρ ε))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))) (-ε) :=
  hasConstantSectionalCurvature_warpedCylinderMetric_of_ode p
    (fun x ↦ ρ * Real.cosh (Real.sqrt ε * x))
    (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)))
    (fun _ ↦ mul_pos hρ (Real.cosh_pos _)) (deriv_deriv_hyperbolicWarp ρ hε)

private lemma hasConstantSectionalCurvature_withMetric_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) [T2Space (WithMetric g)]
    (κ : ℝ) :
    (leviCivitaConnection I (WithMetric g)).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) κ ↔
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       (leviCivitaConnection I M).HasConstantSectionalCurvature
         (isMetricCompatible_leviCivitaConnection I) κ) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hsec (q : WithMetric g) (u v : TangentSpace I q) :
      (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q.ofWithMetric u v =
        (leviCivitaConnection I (WithMetric g)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q u v := by
    have h := (isLocalRiemannianIsometry_ofWithMetric_gen g).sectionalCurvature_mfderiv q u v
    rwa [WithMetric.mfderiv_ofWithMetric (g := g)] at h
  simp only [hasConstantSectionalCurvature_iff, hasSectionalCurvatureAt_iff]
  exact ⟨fun h x u v huv ↦ (hsec (WithMetric.toWithMetric g x) u v).trans (h _ u v huv),
    fun h q u v huv ↦ (hsec q u v).symm.trans (h q.ofWithMetric u v huv)⟩

/-- Constant rescaling of `hyperbolicCylinderMetric p ρ hρ ε` by `ε / a` (`ε > 0`, `a > 0`) has
constant sectional curvature `-a`. -/
theorem hasConstantSectionalCurvature_rescale_hyperbolicCylinderMetric
    (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) (hε : 0 < ε) (a : ℝ) (ha : 0 < a) :
    let g := (hyperbolicCylinderMetric p ρ hρ ε).rescale (fun _ ↦ ε / a)
      contMDiff_const (fun _ ↦ div_pos hε ha)
    let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
    (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) (WithMetric g)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))) (-a) := by
  intro g; let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  rw [hasConstantSectionalCurvature_withMetric_iff g (-a),
    ContMDiffRiemannianMetric.hasConstantSectionalCurvature_leviCivitaConnection_rescale_const_iff
      (hyperbolicCylinderMetric p ρ hρ ε) (div_pos hε ha) (-a),
    show ε / a * (-a) = -ε by field_simp [ha.ne']]
  exact (hasConstantSectionalCurvature_withMetric_iff
    (hyperbolicCylinderMetric p ρ hρ ε) (-ε)).mp
    (hasConstantSectionalCurvature_hyperbolicCylinderMetric p ρ hρ ε hε)

/-! ### Section 5: Exact Gradient and Laplace–Beltrami Formulas on Warped Cylinders -/

section WarpedCylinderOperators

private lemma inner_flatAddCircle_cast (θ : WithMetric (flatAddCircleMetric p))
    (v w : TangentSpace 𝓘(ℝ) θ) :
    inner ℝ v w = tangentSpaceCastModel 𝓘(ℝ) θ v * tangentSpaceCastModel 𝓘(ℝ) θ w := by
  rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply]
  change (flatAddCircleMetric p).inner θ.ofWithMetric
      ((tangentSpaceCastModel 𝓘(ℝ) θ.ofWithMetric).symm (tangentSpaceCastModel 𝓘(ℝ) θ v))
      ((tangentSpaceCastModel 𝓘(ℝ) θ.ofWithMetric).symm (tangentSpaceCastModel 𝓘(ℝ) θ w)) = _
  rw [flatAddCircleMetric_inner, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

private def cylPartialX :
    (q : ℝ × WithMetric (flatAddCircleMetric p)) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q :=
  prodVectorField (fun x : ℝ ↦ (NormedSpace.fromTangentSpace x).symm 1)
    (0 : (θ : WithMetric (flatAddCircleMetric p)) → TangentSpace 𝓘(ℝ) θ)

private def cylPartialTheta :
    (q : ℝ × WithMetric (flatAddCircleMetric p)) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q :=
  prodVectorField (0 : (x : ℝ) → TangentSpace 𝓘(ℝ) x)
    (fun θ : WithMetric (flatAddCircleMetric p) ↦ (tangentSpaceCastModel 𝓘(ℝ) θ).symm 1)

private lemma contMDiff_unitRealField :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun x : ℝ ↦ (⟨x, (NormedSpace.fromTangentSpace x).symm 1⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
  fun x₀ ↦ (contMDiffAt_section_iff ..).mpr <| (contMDiffAt_const (c :=
    (1 : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      change ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x₀) ⟨x, (1 : ℝ)⟩).2 = 1
      rw [trivializationAt_model_space_apply])

private lemma withMetric_addCircle_symmL_apply (θ₀ θ : WithMetric (flatAddCircleMetric p))
    (hθ : θ ∈ (chartAt ℝ θ₀).source) (v : ℝ) :
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).symmL ℝ θ v =
      (tangentSpaceCastModel 𝓘(ℝ) θ).symm v := by
  have hθ' := (WithMetric.mem_chartAt_source_iff θ₀ θ).mp hθ
  have hb : θ ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hθ
  have hb' : θ.ofWithMetric ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀.ofWithMetric).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hθ'
  apply (tangentSpaceCastModel 𝓘(ℝ) θ).injective; rw [ContinuousLinearEquiv.apply_symm_apply]
  have h1 : (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).symmL ℝ θ v =
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀.ofWithMetric).symmL ℝ θ.ofWithMetric v := by
    rw [Trivialization.symmL_apply _ hb, Trivialization.symmL_apply _ hb']
    exact WithMetric.trivializationAt_linearEquivAt_symm_apply θ₀ θ hb hb' v
  change tangentSpaceCastModel 𝓘(ℝ) θ.ofWithMetric
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).symmL ℝ θ v) = v
  rw [h1]; exact addCircle_symmL_trivializationAt_apply p θ₀.ofWithMetric θ.ofWithMetric hθ' v

private lemma contMDiff_unitCircleField :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun θ : WithMetric (flatAddCircleMetric p) ↦
        (⟨θ, (tangentSpaceCastModel 𝓘(ℝ) θ).symm 1⟩ :
          TangentBundle 𝓘(ℝ) (WithMetric (flatAddCircleMetric p)))) := fun θ₀ ↦ by
  rw [contMDiffAt_section_iff]
  refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℝ θ₀).open_source.mem_nhds (mem_chart_source ℝ θ₀)] with θ hθ
  have hb : θ ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hθ
  have hsymm' : ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).linearEquivAt ℝ θ hb).symm 1 =
      (tangentSpaceCastModel 𝓘(ℝ) θ).symm 1 := by
    simpa [Trivialization.symmL_apply _ hb] using withMetric_addCircle_symmL_apply p θ₀ θ hθ 1
  simpa only [Trivialization.linearEquivAt_apply _ _ hb] using
    (hsymm' ▸ LinearEquiv.apply_symm_apply
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).linearEquivAt ℝ θ hb) 1)

private lemma mvfderiv_cylPartialX {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    {q : ℝ × WithMetric (flatAddCircleMetric p)}
    (hu : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) u q) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) u q (cylPartialX p q) = deriv (fun x : ℝ ↦ u (x, q.2)) q.1 := by
  rcases q with ⟨x₀, θ₀⟩
  have hcomp := mvfderiv_comp_apply (I := 𝓘(ℝ).prod 𝓘(ℝ)) (I' := 𝓘(ℝ))
    (f := fun x : ℝ ↦ (x, θ₀)) (g := u) x₀ hu
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) ((NormedSpace.fromTangentSpace x₀).symm 1)
  rw [show mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun x : ℝ ↦ (x, θ₀)) x₀
        ((NormedSpace.fromTangentSpace x₀).symm 1) = cylPartialX p (x₀, θ₀) by
      rw [mfderiv_prod_left]; apply (tangentSpaceProdEquiv (x₀, θ₀)).injective
      rw [cylPartialX, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_apply]; rfl]
    at hcomp
  rw [← hcomp, mvfderiv_eq_fderiv_apply, NormedSpace.fromTangentSpace_symm_apply,
    fderiv_apply_one_eq_deriv]; rfl

private lemma mvfderiv_cylPartialTheta {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    {q : ℝ × WithMetric (flatAddCircleMetric p)} {t₀ : ℝ}
    (ht₀ : (t₀ : AddCircle p) = q.2.ofWithMetric)
    (hu : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) u q) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) u q (cylPartialTheta p q) =
      deriv (fun t : ℝ ↦ u (q.1,
        WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) t₀ := by
  rcases q with ⟨x₀, θ₀⟩
  have hθ : WithMetric.toWithMetric (flatAddCircleMetric p) (t₀ : AddCircle p) = θ₀ :=
    WithMetric.ofWithMetric_injective ht₀
  subst hθ; set θ := WithMetric.toWithMetric (flatAddCircleMetric p) (t₀ : AddCircle p)
  have hcoe :=
    (isLocalRiemannianIsometry_coe_flatAddCircle p).contMDiff.mdifferentiable (by simp) t₀
  have hcomp := mvfderiv_comp_apply (I := 𝓘(ℝ).prod 𝓘(ℝ)) (I' := 𝓘(ℝ))
    (f := fun t : ℝ ↦ (x₀, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)))
    (g := u) t₀ hu (mdifferentiableAt_const.prodMk hcoe) ((NormedSpace.fromTangentSpace t₀).symm 1)
  rw [show mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
        (fun t : ℝ ↦ (x₀, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) t₀
        ((NormedSpace.fromTangentSpace t₀).symm 1) = cylPartialTheta p (x₀, θ) by
      rw [mfderiv_prodMk mdifferentiableAt_const hcoe, mfderiv_const, mfderiv_coe_flatAddCircle]
      apply (tangentSpaceProdEquiv (x₀, θ)).injective
      rw [cylPartialTheta, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_apply]; rfl]
    at hcomp
  rw [← hcomp, mvfderiv_eq_fderiv_apply, NormedSpace.fromTangentSpace_symm_apply,
    fderiv_apply_one_eq_deriv]; rfl

private lemma leviCivita_real_unitField (x : ℝ) (u : TangentSpace 𝓘(ℝ) x) :
    leviCivitaConnection 𝓘(ℝ) ℝ (fun s : ℝ ↦ (NormedSpace.fromTangentSpace s).symm 1) x u = 0 := by
  apply (tangentSpaceCastModel 𝓘(ℝ) x).injective; rw [map_zero]
  have heq := leviCivitaConnection_eq_fderiv_model_space (F := ℝ) (x := x)
    (V := fun s : ℝ ↦ (NormedSpace.fromTangentSpace s).symm 1)
    (differentiableAt_const (x := x) (1 : ℝ)) (tangentSpaceCastModel 𝓘(ℝ) x u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at heq
  rw [heq]; change fderiv ℝ (Function.const ℝ (1 : ℝ)) x (tangentSpaceCastModel 𝓘(ℝ) x u) = 0
  rw [fderiv_const]; rfl

private lemma leviCivita_flatAddCircle_unitField (θ : WithMetric (flatAddCircleMetric p))
    (v : TangentSpace 𝓘(ℝ) θ) :
    leviCivitaConnection 𝓘(ℝ) (WithMetric (flatAddCircleMetric p))
      (fun θ' ↦ (tangentSpaceCastModel 𝓘(ℝ) θ').symm 1) θ v = 0 := by
  have _ : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ
      (fun θ' : WithMetric (flatAddCircleMetric p) ↦ TangentSpace 𝓘(ℝ) θ') :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective θ.ofWithMetric
  have hθ_eq : WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p) = θ :=
    WithMetric.ofWithMetric_injective ht
  subst hθ_eq; have hiso := isLocalRiemannianIsometry_coe_flatAddCircle p
  let X : (y : WithMetric (flatAddCircleMetric p)) → TangentSpace 𝓘(ℝ) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ) y).symm 1
  have hpull : VectorField.mpullback 𝓘(ℝ) 𝓘(ℝ)
      (fun s : ℝ ↦ WithMetric.toWithMetric (flatAddCircleMetric p) (s : AddCircle p)) X =
      fun s : ℝ ↦ (NormedSpace.fromTangentSpace s).symm 1 := funext fun s ↦ by
    have h1 := hiso.mfderiv_apply_mpullback X s; rwa [mfderiv_coe_flatAddCircle p s] at h1
  let v₀ : TangentSpace 𝓘(ℝ) t :=
    (NormedSpace.fromTangentSpace t).symm (tangentSpaceCastModel 𝓘(ℝ) _ v)
  have hlc := hiso.mfderiv_leviCivitaConnection_mpullback (Y := X) (x := t)
    ((contMDiff_unitCircleField p).mdifferentiable (by simp) _) v₀
  rw [hpull, leviCivita_real_unitField t v₀, map_zero,
    show mfderiv 𝓘(ℝ) 𝓘(ℝ)
      (fun s : ℝ ↦ WithMetric.toWithMetric (flatAddCircleMetric p) (s : AddCircle p)) t v₀ = v by
      rw [mfderiv_coe_flatAddCircle p t]; rfl] at hlc
  exact hlc.symm

variable (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x)

/-- **Squared gradient norm on a warped cylinder.** For any function
`u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ` differentiable at `q.ofWithMetric`, and any
lift `t₀ : ℝ` of the angular coordinate `q.ofWithMetric.2.ofWithMetric`,
`‖∇u(q)‖² = (∂_x u)² + f(x)⁻² (∂_t u)²`. -/
theorem norm_sq_mgradient_warpedCylinderMetric {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    {q : WithMetric (warpedCylinderMetric p f hf hf_pos)} {t₀ : ℝ}
    (ht₀ : (t₀ : AddCircle p) = q.ofWithMetric.2.ofWithMetric)
    (hu : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) u q.ofWithMetric) :
    ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric) q‖ ^ 2 =
      deriv (fun x : ℝ ↦ u (x, q.ofWithMetric.2)) q.ofWithMetric.1 ^ 2 +
        (f q.ofWithMetric.1)⁻¹ ^ 2 *
          deriv (fun t : ℝ ↦ u (q.ofWithMetric.1,
            WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) t₀ ^ 2 := by
  let _ : RiemannianBundle (fun z : ℝ × WithMetric (flatAddCircleMetric p) ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :=
    ⟨(warpedCylinderMetric p f hf hf_pos).toRiemannianMetric⟩
  have hiso := isLocalRiemannianIsometry_ofWithMetric_gen (warpedCylinderMetric p f hf hf_pos)
  set z := q.ofWithMetric; have hf_ne : f z.1 ≠ 0 := (hf_pos z.1).ne'
  rw [← real_inner_self_eq_norm_sq, ← hiso.inner_mfderiv q, hiso.mfderiv_mgradient_comp (x := q) hu]
  let dx : ℝ := deriv (fun x : ℝ ↦ u (x, z.2)) z.1
  let dt : ℝ := deriv (fun t : ℝ ↦ u (z.1,
    WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) t₀
  let gvec : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z := (tangentSpaceProdEquiv z).symm
    ((NormedSpace.fromTangentSpace z.1).symm dx,
      (tangentSpaceCastModel 𝓘(ℝ) z.2).symm ((f z.1 ^ 2)⁻¹ * dt))
  have hg_eq : mgradient (𝓘(ℝ).prod 𝓘(ℝ)) u z = gvec := by
    symm; rw [eq_mgradient_iff]; intro w
    let w₁ : ℝ := NormedSpace.fromTangentSpace z.1 (tangentSpaceProdEquiv z w).1
    let w₂ : ℝ := tangentSpaceCastModel 𝓘(ℝ) z.2 (tangentSpaceProdEquiv z w).2
    have hw_split : w = w₁ • cylPartialX p z + w₂ • cylPartialTheta p z := by
      apply (tangentSpaceProdEquiv z).injective
      rw [map_add, map_smul, map_smul, cylPartialX, cylPartialTheta,
        tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
      ext <;> simp [w₁, w₂, ← map_smul]
    conv_rhs =>
      rw [hw_split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        mvfderiv_cylPartialX p hu, mvfderiv_cylPartialTheta p ht₀ hu]
    change (warpedCylinderMetric p f hf hf_pos).inner z gvec w = _
    rw [warpedCylinderMetric_inner, ContinuousLinearEquiv.apply_symm_apply,
      inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, RCLike.inner_apply,
      conj_trivial, inner_flatAddCircle_cast p z.2, ContinuousLinearEquiv.apply_symm_apply]
    change w₁ * dx + f z.1 ^ 2 * ((f z.1 ^ 2)⁻¹ * dt * w₂) = w₁ * dx + w₂ * dt; field_simp [hf_ne]
  rw [hg_eq]; change (warpedCylinderMetric p f hf hf_pos).inner z gvec gvec = _
  rw [warpedCylinderMetric_inner, ContinuousLinearEquiv.apply_symm_apply,
    inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, RCLike.inner_apply,
    conj_trivial, inner_flatAddCircle_cast p z.2, ContinuousLinearEquiv.apply_symm_apply]
  change dx * dx + f z.1 ^ 2 * ((f z.1 ^ 2)⁻¹ * dt * ((f z.1 ^ 2)⁻¹ * dt)) =
    dx ^ 2 + (f z.1)⁻¹ ^ 2 * dt ^ 2
  field_simp [hf_ne]

/-- **Exact Laplace–Beltrami operator on a warped cylinder.** For any `C²` function
`u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ` at `q.ofWithMetric` and any lift `t₀ : ℝ` of
the angular coordinate `q.ofWithMetric.2.ofWithMetric`,
`Δu(q) = ∂_x² u + (f'(x) / f(x)) ∂_x u + f(x)⁻² ∂_t² u`. -/
theorem laplaceBeltrami_warpedCylinderMetric {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    {q : WithMetric (warpedCylinderMetric p f hf hf_pos)} {t₀ : ℝ}
    (ht₀ : (t₀ : AddCircle p) = q.ofWithMetric.2.ofWithMetric)
    (hu : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 2 u q.ofWithMetric) :
    laplaceBeltrami (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric) q =
      deriv (deriv (fun x : ℝ ↦ u (x, q.ofWithMetric.2))) q.ofWithMetric.1 +
        (deriv f q.ofWithMetric.1 / f q.ofWithMetric.1) *
          deriv (fun x : ℝ ↦ u (x, q.ofWithMetric.2)) q.ofWithMetric.1 +
        (f q.ofWithMetric.1)⁻¹ ^ 2 *
          deriv (deriv (fun t : ℝ ↦ u (q.ofWithMetric.1,
            WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)))) t₀ := by
  let _ : RiemannianBundle (fun z : ℝ × WithMetric (flatAddCircleMetric p) ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :=
    ⟨(warpedCylinderMetric p f hf hf_pos).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × ℝ)
      (fun z : ℝ × WithMetric (flatAddCircleMetric p) ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :=
    Bundle.instIsContMDiffRiemannianBundle (warpedCylinderMetric p f hf hf_pos)
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) 1 (ℝ × ℝ)
      (fun z : ℝ × WithMetric (flatAddCircleMetric p) ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) 1 (ℝ × ℝ)
      (fun z : WithMetric (warpedCylinderMetric p f hf hf_pos) ↦
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ
      (fun θ : WithMetric (flatAddCircleMetric p) ↦ TangentSpace 𝓘(ℝ) θ) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hwarp := isWarpedProduct_warpedCylinderMetric p f hf hf_pos
  rw [(isLocalRiemannianIsometry_ofWithMetric_gen
    (warpedCylinderMetric p f hf hf_pos)).laplaceBeltrami_comp hu]
  set z := q.ofWithMetric; have hf_ne : f z.1 ≠ 0 := (hf_pos z.1).ne'
  let e₀ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z := cylPartialX p z
  let e₁ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z := (f z.1)⁻¹ • cylPartialTheta p z
  have he₀ : inner ℝ e₀ e₀ = 1 := by
    change (warpedCylinderMetric p f hf hf_pos).inner z (cylPartialX p z) (cylPartialX p z) = 1
    rw [warpedCylinderMetric_inner, cylPartialX, tangentSpaceProdEquiv_prodVectorField]
    simp only [Pi.zero_apply, inner_zero_left, mul_zero, add_zero, inner_tangentSpace_vectorSpace,
      ContinuousLinearEquiv.apply_symm_apply]; simp
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by
    rw [inner_smul_right]
    change (f z.1)⁻¹ * (warpedCylinderMetric p f hf hf_pos).inner z (cylPartialX p z)
      (cylPartialTheta p z) = 0
    rw [warpedCylinderMetric_inner, cylPartialX, cylPartialTheta,
      tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]; simp
  have he₁ : inner ℝ e₁ e₁ = 1 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    change (f z.1)⁻¹ * ((f z.1)⁻¹ *
      (warpedCylinderMetric p f hf hf_pos).inner z (cylPartialTheta p z) (cylPartialTheta p z)) = 1
    rw [warpedCylinderMetric_inner, cylPartialTheta, tangentSpaceProdEquiv_prodVectorField]
    simp only [Pi.zero_apply, inner_zero_left, zero_add, inner_flatAddCircle_cast p z.2,
      ContinuousLinearEquiv.apply_symm_apply, mul_one]; field_simp [hf_ne]
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :=
    OrthonormalBasis.mkOfOrthogonalEqBot (v := ![e₀, e₁])
      (by rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
          · exact he₀
          · exact he₀₁
          · rw [real_inner_comm]; exact he₀₁
          · exact he₁)
      (by rw [Submodule.eq_bot_iff]; intro w hw
          have h0 := hw e₀ (Submodule.subset_span ⟨0, rfl⟩)
          have h1 := hw e₁ (Submodule.subset_span ⟨1, rfl⟩)
          change (warpedCylinderMetric p f hf hf_pos).inner z (cylPartialX p z) w = 0 at h0
          rw [inner_smul_left, RCLike.conj_to_real] at h1
          change (f z.1)⁻¹ * (warpedCylinderMetric p f hf hf_pos).inner z
            (cylPartialTheta p z) w = 0 at h1
          rw [warpedCylinderMetric_inner, cylPartialX, tangentSpaceProdEquiv_prodVectorField] at h0
          rw [warpedCylinderMetric_inner, cylPartialTheta,
            tangentSpaceProdEquiv_prodVectorField] at h1
          apply (tangentSpaceProdEquiv z).injective; rw [map_zero]; ext
          · simp only [Pi.zero_apply, inner_zero_left, mul_zero, add_zero,
              inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
              RCLike.inner_apply, conj_trivial, mul_one] at h0
            exact (NormedSpace.fromTangentSpace z.1).injective (by simpa using h0)
          · simp only [Pi.zero_apply, inner_zero_left, zero_add, inner_flatAddCircle_cast p z.2,
              ContinuousLinearEquiv.apply_symm_apply, one_mul] at h1
            have h1' :
                f z.1 * tangentSpaceCastModel 𝓘(ℝ) z.2 (tangentSpaceProdEquiv z w).2 = 0 := by
              field_simp [hf_ne] at h1; linarith
            exact (tangentSpaceCastModel 𝓘(ℝ) z.2).injective
              (by simpa using (mul_eq_zero.mp h1').resolve_left hf_ne))
  rw [laplaceBeltrami_eq_sum_hessian (𝓘(ℝ).prod 𝓘(ℝ)) u z b, Fin.sum_univ_two,
    show b 0 = e₀ by simp [b], show b 1 = e₁ by simp [b], hessian_smul_left, hessian_smul_right]
  have h1_md := (contMDiff_unitRealField.mdifferentiable (by simp)) z.1
  have h0R_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (fun x : ℝ ↦ (⟨x, (0 : (x : ℝ) → TangentSpace 𝓘(ℝ) x) x⟩ : TangentBundle 𝓘(ℝ) ℝ)) z.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (n := 1) one_ne_zero
  have h0S_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (fun θ : WithMetric (flatAddCircleMetric p) ↦
        (⟨θ, (0 : (θ : WithMetric (flatAddCircleMetric p)) → TangentSpace 𝓘(ℝ) θ) θ⟩ :
          TangentBundle 𝓘(ℝ) (WithMetric (flatAddCircleMetric p)))) z.2 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (n := 1) one_ne_zero
  have h2_md := ((contMDiff_unitCircleField p).mdifferentiable (by simp)) z.2
  have hX_md : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent
      (fun w ↦ (⟨w, cylPartialX p w⟩ :
        TangentBundle (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × WithMetric (flatAddCircleMetric p)))) z :=
    mdifferentiableAt_prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) h1_md h0S_md
  have hT_md : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent
      (fun w ↦ (⟨w, cylPartialTheta p w⟩ :
        TangentBundle (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × WithMetric (flatAddCircleMetric p)))) z :=
    mdifferentiableAt_prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) h0R_md h2_md
  have hlcX : leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × WithMetric (flatAddCircleMetric p))
      (cylPartialX p) z (cylPartialX p z) = 0 := by
    apply (tangentSpaceProdEquiv z).injective
    rw [map_zero, cylPartialX, hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
      (hf.contMDiff.mdifferentiable (by simp) z.1) h1_md]
    exact Prod.ext (leviCivita_real_unitField z.1 _)
      (by rw [tangentSpaceProdEquiv_prodVectorField]; simp)
  have hlcT : leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × WithMetric (flatAddCircleMetric p))
      (cylPartialTheta p) z (cylPartialTheta p z) = -(f z.1 * deriv f z.1) • cylPartialX p z := by
    apply (tangentSpaceProdEquiv z).injective
    rw [map_smul, cylPartialTheta, cylPartialX,
      hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
        (hf.contMDiff.mdifferentiable (by simp) z.1) h0R_md h2_md,
      tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
    ext
    · simp only [Prod.smul_mk, (leviCivitaConnection 𝓘(ℝ) ℝ).isCovariantDerivativeOnUniv.zero,
        inner_flatAddCircle_cast p z.2, ContinuousLinearEquiv.apply_symm_apply, mul_one,
        zero_apply, zero_sub]
      apply (NormedSpace.fromTangentSpace z.1).injective
      rw [map_neg, map_smul, map_smul, mgradient_real_eq_deriv,
        ContinuousLinearEquiv.apply_symm_apply]; simp
    · simp only [Prod.smul_mk, smul_zero, Pi.zero_apply, map_zero, zero_div, zero_smul, add_zero,
        leviCivita_flatAddCircle_unitField p z.2]
  have hu_ev : ∀ᶠ w in 𝓝 z, MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) u w :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by decide : (1 : ℕ∞ω) ≠ (∞ : ℕ∞ω))).mp
      (hu.of_le (by norm_num))).mono fun _ hw ↦ hw.mdifferentiableAt one_ne_zero
  have hXX : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ))
      (fun w ↦ mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) u w (cylPartialX p w)) z (cylPartialX p z) =
      deriv (deriv (fun x : ℝ ↦ u (x, z.2))) z.1 := by
    rw [mvfderiv_cylPartialX p (TauCeti.mdifferentiableAt_mvfderiv_apply hu le_rfl hX_md)]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hu_ev] with _ hx
    exact mvfderiv_cylPartialX p hx
  have hTT : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ))
      (fun w ↦ mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) u w (cylPartialTheta p w)) z (cylPartialTheta p z) =
      deriv (deriv (fun t : ℝ ↦ u (z.1,
        WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)))) t₀ := by
    rw [mvfderiv_cylPartialTheta p ht₀ (TauCeti.mdifferentiableAt_mvfderiv_apply hu le_rfl hT_md)]
    have hcont : ContinuousAt (fun t : ℝ ↦
        (z.1, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) t₀ :=
      continuousAt_const.prodMk
        (isLocalRiemannianIsometry_coe_flatAddCircle p).contMDiff.continuous.continuousAt
    have hθ : (z.1, WithMetric.toWithMetric (flatAddCircleMetric p) (t₀ : AddCircle p)) = z :=
      Prod.ext rfl (WithMetric.ofWithMetric_injective ht₀)
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hcont.preimage_mem_nhds (hθ.symm ▸ hu_ev)] with t ht
    exact mvfderiv_cylPartialTheta p (t₀ := t) rfl ht
  change hessian (𝓘(ℝ).prod 𝓘(ℝ)) u z (cylPartialX p z) (cylPartialX p z) +
      (f z.1)⁻¹ * ((f z.1)⁻¹ *
        hessian (𝓘(ℝ).prod 𝓘(ℝ)) u z (cylPartialTheta p z) (cylPartialTheta p z)) = _
  rw [hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ).prod 𝓘(ℝ)) z hu (cylPartialX p)
      (cylPartialX p) hX_md,
    hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ).prod 𝓘(ℝ)) z hu (cylPartialTheta p)
      (cylPartialTheta p) hT_md,
    hlcX, hlcT, map_zero, sub_zero, map_smul, smul_eq_mul,
    mvfderiv_cylPartialX p (hu.mdifferentiableAt two_ne_zero), hXX, hTT]
  field_simp [hf_ne]; ring

end WarpedCylinderOperators

/-! ### Section 6: Riemannian Volume and Integration on Warped Cylinders -/

section WarpedCylinderVolume

private lemma sigmaFinite_volume_withDensity_cont {f : ℝ → ℝ} (hf_cont : Continuous f) :
    SigmaFinite ((volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
  ⟨⟨{ set := fun n : ℕ ↦ Icc (-(n : ℝ)) (n : ℝ), set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        rw [withDensity_apply _ measurableSet_Icc]
        obtain ⟨xm, -, hxm⟩ := isCompact_Icc.exists_isMaxOn
          (show (Icc (-(n : ℝ)) (n : ℝ)).Nonempty from ⟨0, by simp, by simp⟩) hf_cont.continuousOn
        refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun _ hx ↦
          ENNReal.ofReal_le_ofReal (hxm hx))).trans_lt ?_
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      spanning := by
        ext x; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge |x|; exact ⟨n, neg_le_of_abs_le hn, le_of_abs_le hn⟩ }⟩⟩

private lemma warpedCylinder_symmL_eq (α z : ℝ × WithMetric (flatAddCircleMetric p))
    (hz : z ∈ (chartAt (ModelProd ℝ ℝ) α).source) (v : ℝ × ℝ) :
    tangentSpaceProdEquiv z
        ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α).symmL ℝ z v) =
      ((NormedSpace.fromTangentSpace z.1).symm v.1, (tangentSpaceCastModel 𝓘(ℝ) z.2).symm v.2) := by
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hz]
  exact Prod.ext (by rw [TangentBundle.symmL_model_space]; rfl)
    (withMetric_addCircle_symmL_apply p α.2 z.2 hz.2 v.2)

private lemma chartVolumeDensity_warpedCylinder_eq (f : ℝ → ℝ) (hf_pos : ∀ x, 0 < f x)
    [RiemannianBundle (fun z : ℝ × WithMetric (flatAddCircleMetric p) ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z)]
    (hg : ∀ (z : ℝ × WithMetric (flatAddCircleMetric p))
        (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z),
      inner ℝ v w = inner ℝ (tangentSpaceProdEquiv z v).1 (tangentSpaceProdEquiv z w).1 +
        f z.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv z v).2 (tangentSpaceProdEquiv z w).2)
    (α q : ℝ × WithMetric (flatAddCircleMetric p))
    (hq : q ∈ (chartAt (ModelProd ℝ ℝ) α).source) :
    TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α q =
      f q.1 / f α.1 * TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α := by
  let r : ℝ := f q.1 / f α.1
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prodMap LinearMap.id (r • LinearMap.id)
  have hL_det : L.det = r := by
    rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self,
      pow_one, one_mul, mul_one]
  let b := Module.finBasis ℝ (ℝ × ℝ); let M := LinearMap.toMatrix b b L
  have hgram_eq : Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ).prod 𝓘(ℝ)) α q =
      M.transpose * Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α * M := by
    have hform (v w : ℝ × ℝ) :
        inner ℝ ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α).symmL ℝ q v)
            ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α).symmL ℝ q w) =
          inner ℝ ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α).symmL ℝ α (L v))
            ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α).symmL ℝ α (L w)) := by
      rw [hg, hg, warpedCylinder_symmL_eq p α q hq, warpedCylinder_symmL_eq p α q hq,
        warpedCylinder_symmL_eq p α α (mem_chart_source _ α),
        warpedCylinder_symmL_eq p α α (mem_chart_source _ α)]
      simp only [inner_tangentSpace_vectorSpace, inner_flatAddCircle_cast p,
        ContinuousLinearEquiv.apply_symm_apply, L, LinearMap.prodMap_apply, LinearMap.id_apply,
        LinearMap.smul_apply, smul_eq_mul, r]; field_simp [(hf_pos α.1).ne']
    ext i j
    rw [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL,
      Riemannian.Tensor.chartLocalFrame_eq_symmL, hform]
    have hL_exp (k : Fin (Module.finrank ℝ (ℝ × ℝ))) : L (b k) = ∑ l, M l k • b l := by
      simp [M, LinearMap.toMatrix_apply, b.sum_repr]
    rw [hL_exp i, hL_exp j, map_sum, map_sum, sum_inner]
    simp_rw [inner_sum, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_eq_symmL, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [TauCeti.chartVolumeDensity_def, hgram_eq, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix, hL_det,
    show r * (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α).det * r =
      r ^ 2 * (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α).det by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (div_pos (hf_pos q.1) (hf_pos α.1)).le,
    ← TauCeti.chartVolumeDensity_def]

private lemma finBasis_prod_addHaar_eq_smul_volume (f : ℝ → ℝ) (hf_pos : ∀ x, 0 < f x)
    [RiemannianBundle (fun z : ℝ × WithMetric (flatAddCircleMetric p) ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z)]
    (hg : ∀ (z : ℝ × WithMetric (flatAddCircleMetric p))
        (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z),
      inner ℝ v w = inner ℝ (tangentSpaceProdEquiv z v).1 (tangentSpaceProdEquiv z w).1 +
        f z.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv z v).2 (tangentSpaceProdEquiv z w).2)
    (α : ℝ × WithMetric (flatAddCircleMetric p)) :
    (Module.finBasis ℝ (ℝ × ℝ)).addHaar =
      (Real.toNNReal (f α.1 / TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α)) •
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  let D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (f α.1) (hf_pos α.1).ne'))
  let Φ : (ℝ × ℝ) ≃L[ℝ] ℂ := D.trans Complex.equivRealProdCLM.symm
  have hmap_ext := TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume
    (I := 𝓘(ℝ).prod 𝓘(ℝ)) (F := ℂ) α Φ fun v w ↦ by
      rw [hg, warpedCylinder_symmL_eq p α α (mem_chart_source _ α),
        warpedCylinder_symmL_eq p α α (mem_chart_source _ α)]
      simp only [Φ, D, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0,
        Complex.inner, Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, Complex.add_im, Complex.mul_im, inner_tangentSpace_vectorSpace,
        inner_flatAddCircle_cast p, ContinuousLinearEquiv.apply_symm_apply, RCLike.inner_apply,
        conj_trivial]; ring
  have hmap : Measure.map Φ (Module.finBasis ℝ (ℝ × ℝ)).addHaar =
      (TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α)⁻¹.toNNReal • volume := by
    have hcast : ∀ (m : MeasurableSpace (ℝ × ℝ)) (hb : @BorelSpace (ℝ × ℝ) _ m),
        m = Prod.instMeasurableSpace →
        @Measure.map (ℝ × ℝ) ℂ m _ Φ
            (@Module.Basis.addHaar _ _ _ _ _ m hb (Module.finBasis ℝ (ℝ × ℝ))) =
          (TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α)⁻¹.toNNReal • volume →
        @Measure.map (ℝ × ℝ) ℂ Prod.instMeasurableSpace _ Φ
            (@Module.Basis.addHaar _ _ _ _ _ Prod.instMeasurableSpace inferInstance
              (Module.finBasis ℝ (ℝ × ℝ))) =
          (TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α)⁻¹.toNNReal • volume := by
      rintro _ _ rfl h; exact h
    exact hcast TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE
      (BorelSpace.measurable_eq (α := ℝ × ℝ)).symm hmap_ext
  have hD_map : Measure.map D.symm ((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      ENNReal.ofReal (f α.1) • ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [show (D.symm : ℝ × ℝ → ℝ × ℝ) = Prod.map id (fun y : ℝ ↦ (f α.1)⁻¹ • y) by
        ext ⟨x, y⟩ <;> simp [D, mul_comm],
      ← Measure.map_prod_map volume volume measurable_id (measurable_const_smul _),
      Measure.map_id, Measure.map_addHaar_smul volume (inv_ne_zero (hf_pos α.1).ne'),
      Measure.prod_smul_right, Module.finrank_self, pow_one, inv_inv, abs_of_pos (hf_pos α.1)]
  have hΦ_symm_vol : Measure.map Φ.symm (volume : Measure ℂ) =
      ENNReal.ofReal (f α.1) • ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [show (Φ.symm : ℂ → ℝ × ℝ) = (D.symm : ℝ × ℝ → ℝ × ℝ) ∘ Complex.measurableEquivRealProd from
        rfl,
      ← Measure.map_map D.symm.continuous.measurable Complex.measurableEquivRealProd.measurable,
      Complex.volume_preserving_equiv_real_prod.map_eq,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, hD_map]
  have hρ_pos := TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ).prod 𝓘(ℝ)) α
    (mem_baseSet_trivializationAt _ _ α)
  have hpull : (Module.finBasis ℝ (ℝ × ℝ)).addHaar =
      Measure.map Φ.symm
        ((TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α)⁻¹.toNNReal • volume) := by
    rw [← hmap, Measure.map_map Φ.symm.continuous.measurable Φ.continuous.measurable,
      show (Φ.symm : ℂ → ℝ × ℝ) ∘ (Φ : ℝ × ℝ → ℂ) = id from funext fun _ ↦ Φ.symm_apply_apply _,
      Measure.map_id]
  rw [hpull, Measure.map_smul _ Φ.symm.continuous.measurable.aemeasurable, hΦ_symm_vol]
  ext s _; simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]; congr 1
  change ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α)⁻¹ *
      ENNReal.ofReal (f α.1) =
    ENNReal.ofReal (f α.1 / TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α)
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρ_pos.le), div_eq_inv_mul]

variable (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x)

/-- Pushforward of the Riemannian volume measure of
`WithMetric (warpedCylinderMetric p f hf hf_pos)` along `WithMetric.ofWithMetric`:
it equals `(volume.withDensity f) × Vol_{S¹_p}`. -/
theorem map_ofWithMetric_riemannianVolume_warpedCylinderMetric :
    Measure.map WithMetric.ofWithMetric
        (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ))
          (WithMetric (warpedCylinderMetric p f hf hf_pos))) =
      ((volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (TauCeti.riemannianVolume 𝓘(ℝ) (WithMetric (flatAddCircleMetric p))) := by
  let _ : RiemannianBundle (fun z : ℝ × WithMetric (flatAddCircleMetric p) ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :=
    ⟨(warpedCylinderMetric p f hf hf_pos).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (ℝ × ℝ)
      (fun z : ℝ × WithMetric (flatAddCircleMetric p) ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :=
    Bundle.instIsContinuousRiemannianBundle
      (warpedCylinderMetric p f hf hf_pos).toContinuousRiemannianMetric
  rw [(TauCeti.WithMetric.measurePreserving_ofWithMetric
    (warpedCylinderMetric p f hf hf_pos)).map_eq]
  have hf_cont := hf.continuous
  have _ : SigmaFinite ((volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
    sigmaFinite_volume_withDensity_cont hf_cont
  have _ : IsFiniteMeasure (TauCeti.riemannianVolume 𝓘(ℝ) (WithMetric (flatAddCircleMetric p))) :=
    ⟨by rw [volume_flatAddCircleMetric]; exact ENNReal.ofReal_lt_top⟩
  change TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × WithMetric (flatAddCircleMetric p)) = _
  symm; rw [TauCeti.eq_riemannianVolume_iff]; intro α
  have hρ_pos := TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ).prod 𝓘(ℝ)) α
    (mem_baseSet_trivializationAt _ _ α)
  let e2 := extChartAt 𝓘(ℝ) α.2; let e12 := extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α
  have hms_eq : (Prod.instMeasurableSpace : MeasurableSpace (ℝ × ℝ)) =
      TauCeti.extChartAtMeasurableSpaceE := BorelSpace.measurable_eq
  ext s hs
  have hsrc : (chartAt (ModelProd ℝ ℝ) α).source = (univ : Set ℝ) ×ˢ (chartAt ℝ α.2).source := rfl
  rw [hsrc, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_apply hs,
    show (fun x ↦ ENNReal.ofReal (f x)) = ENNReal.ofReal ∘ f from rfl,
    lintegral_withDensity_eq_lintegral_mul _
      (ENNReal.continuous_ofReal.measurable.comp hf_cont.measurable)
      (measurable_measure_prodMk_left hs),
    TauCeti.chartRiemannianVolume_apply (I := 𝓘(ℝ).prod 𝓘(ℝ)) α hs]
  have himg_meas : MeasurableSet (e12 '' (s ∩ e12.source)) :=
    hms_eq ▸ measurableSet_extChartAt_image (I := 𝓘(ℝ).prod 𝓘(ℝ)) α hs
  have hcast : ∀ (m : MeasurableSpace (ℝ × ℝ)) (hb : @BorelSpace (ℝ × ℝ) _ m),
      m = Prod.instMeasurableSpace →
      @MeasureTheory.lintegral (ℝ × ℝ) m
        ((@Module.Basis.addHaar _ _ _ _ _ m hb (Module.finBasis ℝ (ℝ × ℝ))).restrict
          (e12 '' (s ∩ e12.source)))
        (fun y ↦ ENNReal.ofReal
          (TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α (e12.symm y))) =
      ∫⁻ y, (e12 '' (s ∩ e12.source)).indicator (fun w ↦ ENNReal.ofReal (f w.1)) y
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rintro m hb rfl
    rw [finBasis_prod_addHaar_eq_smul_volume p f hf_pos
        (fun z v w ↦ warpedCylinderMetric_inner p f hf hf_pos z v w) α,
      Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    change ENNReal.ofReal (f α.1 / TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α α) * _ = _
    rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator himg_meas]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ e12 '' (s ∩ e12.source)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have hmem_src : e12.symm y ∈ (chartAt (ModelProd ℝ ℝ) α).source := by
        simpa only [e12, extChartAt_source] using e12.map_target
          ((Set.image_mono inter_subset_right |>.trans e12.image_source_eq_target.subset) hy)
      rw [chartVolumeDensity_warpedCylinder_eq p f hf_pos
            (fun z v w ↦ warpedCylinderMetric_inner p f hf hf_pos z v w) α (e12.symm y) hmem_src,
        ← ENNReal.ofReal_mul (div_nonneg (hf_pos α.1).le hρ_pos.le)]
      congr 1; change f α.1 / _ * (f y.1 / f α.1 * _) = f y.1
      field_simp [(hf_pos α.1).ne', hρ_pos.ne']
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  rw [hcast TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE hms_eq.symm,
    lintegral_prod]
  · refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, Function.comp_apply,
      Measure.restrict_apply (hs.preimage measurable_prodMk_left)]
    have hslice (y : ℝ) :
        (e12 '' (s ∩ e12.source)).indicator (fun w ↦ ENNReal.ofReal (f w.1)) (x, y) =
          ENNReal.ofReal (f x) *
            (e2 '' ((Prod.mk x ⁻¹' s) ∩ e2.source)).indicator (1 : ℝ → ℝ≥0∞) y := by
      have hiff : (x, y) ∈ e12 '' (s ∩ e12.source) ↔ y ∈ e2 '' ((Prod.mk x ⁻¹' s) ∩ e2.source) := by
        rw [show e12.source = (univ : Set ℝ) ×ˢ e2.source by
          simp only [e12, e2, extChartAt_source]; exact hsrc]
        constructor
        · rintro ⟨⟨x', θ'⟩, ⟨hs', -, hθsrc⟩, hxy⟩
          cases congrArg Prod.fst hxy; exact ⟨θ', ⟨hs', hθsrc⟩, congrArg Prod.snd hxy⟩
        · rintro ⟨θ', ⟨hs', hθsrc⟩, hy'⟩
          exact ⟨(x, θ'), ⟨hs', trivial, hθsrc⟩, Prod.ext rfl hy'⟩
      by_cases hy : y ∈ e2 '' ((Prod.mk x ⁻¹' s) ∩ e2.source)
      · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy, mul_zero]
    simp_rw [hslice]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change ENNReal.ofReal (f x) * _ = ENNReal.ofReal (f x) *
        ∫⁻ a : ℝ, (e2 '' (Prod.mk x ⁻¹' s ∩ e2.source)).indicator (1 : ℝ → ℝ≥0∞) a ∂volume
    rw [lintegral_indicator_one
      (measurableSet_extChartAt_image (I := 𝓘(ℝ)) α.2 (hs.preimage measurable_prodMk_left))]
    congr 1
    set sx : Set (AddCircle p) := WithMetric.ofWithMetric '' (Prod.mk x ⁻¹' s)
    have hsx_meas : MeasurableSet sx :=
      (measurableEmbedding_ofWithMetric (flatAddCircleMetric p)).measurableSet_image.mpr
        (hs.preimage measurable_prodMk_left)
    have hmap_vol := congrArg (fun μ : Measure (AddCircle p) ↦
        μ (sx ∩ (chartAt ℝ α.2.ofWithMetric).source))
      (map_ofWithMetric_riemannianVolume_flatAddCircle p)
    rw [Measure.map_apply WithMetric.continuous_ofWithMetric.measurable
        (hsx_meas.inter (chartAt ℝ α.2.ofWithMetric).open_source.measurableSet),
      show WithMetric.ofWithMetric ⁻¹' (sx ∩ (chartAt ℝ α.2.ofWithMetric).source) =
        Prod.mk x ⁻¹' s ∩ (chartAt ℝ α.2).source by ext z; simp [sx]] at hmap_vol
    rw [hmap_vol, ← volume_addCircle_extChartAt_image p α.2.ofWithMetric hsx_meas]
    congr 1; ext y; constructor
    · rintro ⟨_, ⟨⟨z, hzs, rfl⟩, hzsrc⟩, rfl⟩
      refine ⟨z, ⟨hzs, ?_⟩, WithMetric.extChartAt_apply α.2 z⟩
      rw [extChartAt_source] at hzsrc ⊢; exact (WithMetric.mem_chartAt_source_iff α.2 z).mpr hzsrc
    · rintro ⟨z, ⟨hzs, hzsrc⟩, rfl⟩
      refine ⟨z.ofWithMetric, ⟨⟨z, hzs, rfl⟩, ?_⟩, (WithMetric.extChartAt_apply α.2 z).symm⟩
      rw [extChartAt_source] at hzsrc ⊢; exact (WithMetric.mem_chartAt_source_iff α.2 z).mp hzsrc
  · exact ((ENNReal.continuous_ofReal.measurable.comp
      (hf_cont.measurable.comp measurable_fst)).indicator himg_meas).aemeasurable

/-- **Integration on a warped cylinder (Haar circle form).** For any integrable function
`φ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ`,
`∫ q, φ q.ofWithMetric dV = ∫ x, f(x) * (∫ θ : AddCircle p, φ (x, toWithMetric θ) dθ) dx`. -/
theorem integral_warpedCylinderMetric {φ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    (hφ : Integrable (fun q : WithMetric (warpedCylinderMetric p f hf hf_pos) ↦ φ q.ofWithMetric)
      (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (warpedCylinderMetric p f hf hf_pos)))) :
    ∫ q, φ q.ofWithMetric ∂TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (warpedCylinderMetric p f hf hf_pos)) =
      ∫ x : ℝ, f x * (∫ θ : AddCircle p,
        φ (x, WithMetric.toWithMetric (flatAddCircleMetric p) θ) ∂volume) ∂volume := by
  have hemb := measurableEmbedding_ofWithMetric (warpedCylinderMetric p f hf hf_pos)
  have _ : SigmaFinite ((volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
    sigmaFinite_volume_withDensity_cont hf.continuous
  have _ : IsFiniteMeasure (TauCeti.riemannianVolume 𝓘(ℝ) (WithMetric (flatAddCircleMetric p))) :=
    ⟨by rw [volume_flatAddCircleMetric]; exact ENNReal.ofReal_lt_top⟩
  have hφ_int : Integrable φ
      (((volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (TauCeti.riemannianVolume 𝓘(ℝ) (WithMetric (flatAddCircleMetric p)))) := by
    rw [← map_ofWithMetric_riemannianVolume_warpedCylinderMetric p f hf hf_pos]
    exact hemb.integrable_map_iff.mpr hφ
  rw [← hemb.integral_map φ,
    map_ofWithMetric_riemannianVolume_warpedCylinderMetric p f hf hf_pos,
    integral_prod φ hφ_int, show (fun x ↦ ENNReal.ofReal (f x)) = ENNReal.ofReal ∘ f from rfl,
    integral_withDensity_eq_integral_toReal_smul
      (ENNReal.continuous_ofReal.measurable.comp hf.continuous.measurable)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_pos x).le]; congr 1
  have hinner := (measurableEmbedding_ofWithMetric (flatAddCircleMetric p)).integral_map
    (μ := TauCeti.riemannianVolume 𝓘(ℝ) (WithMetric (flatAddCircleMetric p)))
    (fun θ : AddCircle p ↦ φ (x, WithMetric.toWithMetric (flatAddCircleMetric p) θ))
  rw [map_ofWithMetric_riemannianVolume_flatAddCircle p] at hinner
  simpa only [WithMetric.toWithMetric_ofWithMetric] using hinner.symm

/-- **Integration on a warped cylinder (periodic interval form).** For any integrable function
`φ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ`,
`∫ q, φ q.ofWithMetric dV = ∫ x, f(x) * (∫ t in 0..p, φ (x, toWithMetric [t])) dx`. -/
theorem integral_warpedCylinderMetric_intervalIntegral
    {φ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    (hφ : Integrable (fun q : WithMetric (warpedCylinderMetric p f hf hf_pos) ↦ φ q.ofWithMetric)
      (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (warpedCylinderMetric p f hf hf_pos)))) :
    ∫ q, φ q.ofWithMetric ∂TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (warpedCylinderMetric p f hf hf_pos)) =
      ∫ x : ℝ, f x * (∫ t in (0 : ℝ)..p,
        φ (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) ∂volume := by
  rw [integral_warpedCylinderMetric p f hf hf_pos hφ]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; congr 1
  simpa only [zero_add] using (AddCircle.intervalIntegral_preimage p 0
    (fun θ : AddCircle p ↦ φ (x, WithMetric.toWithMetric (flatAddCircleMetric p) θ))).symm

/-- Integration on a warped cylinder for compactly supported continuous functions. -/
theorem integral_warpedCylinderMetric_of_hasCompactSupport
    {φ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    ∫ q, φ q.ofWithMetric ∂TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (warpedCylinderMetric p f hf hf_pos)) =
      ∫ x : ℝ, f x * (∫ t in (0 : ℝ)..p,
        φ (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) ∂volume := by
  have hcomp_supp : HasCompactSupport (fun q : WithMetric (warpedCylinderMetric p f hf hf_pos) ↦
      φ q.ofWithMetric) := by
    simpa only [Function.comp_def, WithMetric.coe_homeomorph] using
      hφ_supp.comp_homeomorph (WithMetric.homeomorph (warpedCylinderMetric p f hf hf_pos))
  exact integral_warpedCylinderMetric_intervalIntegral p f hf hf_pos
    ((hφ_cont.comp WithMetric.continuous_ofWithMetric).integrable_of_hasCompactSupport hcomp_supp)

end WarpedCylinderVolume

end WarpedCylinder

/-! ### Section 7: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable (p : ℝ) [Fact (0 < p)]

/-- **Non-vacuity witness (flat unit cylinder):** `ℝ ×_1 AddCircle p` has constant sectional
curvature `0`. -/
theorem hasConstantSectionalCurvature_unitFlatCylinder :
    (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (flatCylinderMetric p 1 zero_lt_one))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))) 0 :=
  hasConstantSectionalCurvature_flatCylinderMetric p 1 zero_lt_one

/-- **Non-vacuity witness (hyperbolic unit cylinder):** `ℝ ×_{cosh} AddCircle p` has constant
sectional curvature `-1`. -/
theorem hasConstantSectionalCurvature_unitHyperbolicCylinder :
    CovariantDerivative.HasConstantSectionalCurvature
      (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (hyperbolicCylinderMetric p 1 zero_lt_one 1)))
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))) (-1) :=
  hasConstantSectionalCurvature_hyperbolicCylinderMetric p 1 zero_lt_one 1 zero_lt_one

/-- **Sharpness separation (`K = -1 ≠ 0`):** the hyperbolic cylinder `ℝ ×_{cosh} AddCircle p`
does not have sectional curvature `0` at any point. -/
theorem unitHyperbolicCylinder_not_hasSectionalCurvatureAt_zero
    (q : WithMetric (hyperbolicCylinderMetric p 1 zero_lt_one 1)) :
    ¬CovariantDerivative.HasSectionalCurvatureAt
      (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (hyperbolicCylinderMetric p 1 zero_lt_one 1)))
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))) q 0 := by
  intro h0
  have hneg := (hasConstantSectionalCurvature_iff ..).mp
    (hasConstantSectionalCurvature_unitHyperbolicCylinder p) q
  have hdim : 1 < Module.finrank ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) := by
    rw [TauCeti.finrank_tangentSpace, Module.finrank_prod, Module.finrank_self]; omega
  have heq : (-1 : ℝ) = 0 := hneg.eq_of_one_lt_finrank h0 hdim; norm_num at heq

end Witnesses

end TauCeti.Manifold

end
