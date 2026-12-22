/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Flat Riemannian Metric, Differential Operators, and Volume on a Compact Interval

This module under standard Lean axioms constructs the canonical flat smooth Riemannian metric
`flatIccMetric a b` on
a compact interval `[a, b]` (`a < b`) by pulling back the Euclidean metric of `ℝ` along
`Subtype.val : Icc a b → ℝ`. It develops the coordinate map `flatIccCoord`, its clamping inverse
`flatIccClamp`, local Riemannian isometry, gradient, Laplace--Beltrami, outward normal derivative,
and Riemannian volume pushforward identities.

## Main declarations

* `TauCeti.Manifold.flatIccMetric`, `TauCeti.Manifold.flatIccCoord`,
  `TauCeti.Manifold.flatIccCoord_def`, `TauCeti.Manifold.flatIccCoord_toWithMetric`,
  `TauCeti.Manifold.instIsManifoldFlatIcc`, `TauCeti.Manifold.flatIccClamp`,
  `TauCeti.Manifold.flatIccClamp_def`, `TauCeti.Manifold.flatIccCoord_flatIccClamp`,
  `TauCeti.Manifold.flatIccClamp_flatIccCoord`, `TauCeti.Manifold.continuous_flatIccClamp`,
  `TauCeti.Manifold.contMDiff_flatIccCoord`.
* `TauCeti.Manifold.norm_flatIcc_eq`, `TauCeti.Manifold.isLocalRiemannianIsometry_flatIccCoord`,
  `TauCeti.Manifold.inner_mgradient_comp_flatIccCoord`,
  `TauCeti.Manifold.norm_mgradient_comp_flatIccCoord`,
  `TauCeti.Manifold.laplaceBeltrami_comp_flatIccCoord`,
  `TauCeti.Manifold.mem_boundary_flatIcc_iff`,
  `TauCeti.Manifold.inner_mgradient_unitOutwardNormal_flatIcc`.
* `TauCeti.Manifold.map_flatIccCoord_riemannianVolume`,
  `TauCeti.Manifold.integral_flatIcc_eq_intervalIntegral`,
  `TauCeti.Manifold.integral_comp_flatIccCoord`,
  `TauCeti.Manifold.hasDerivAt_comp_flatIccClamp`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology Fact.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

/-! ### Flat Riemannian Interval `WithMetric (flatIccMetric a b)` -/

section FlatInterval

variable (a b : ℝ) [hab : Fact (a < b)]

/-- The canonical flat smooth Riemannian metric on `[a, b]` (`a < b`), obtained by pulling back
the Euclidean metric of `ℝ` along `Subtype.val : Icc a b → ℝ`. -/
def flatIccMetric :
    ContMDiffRiemannianMetric (𝓡∂ 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Icc a b ↦ TangentSpace (𝓡∂ 1) x) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ)
      (V := fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x)).pullback
    Subtype.val (contMDiff_subtypeVal_Icc (x := a) (y := b) (n := (∞ : ℕ∞ω) + 1))
    fun x ↦ (TauCeti.isInvertible_mfderiv_subtypeVal_Icc x).bijective.1

/-- The canonical real coordinate projection `WithMetric (flatIccMetric a b) → ℝ`. -/
def flatIccCoord (x : WithMetric (flatIccMetric a b)) : ℝ := (x.ofWithMetric : ℝ)

/-- Definitional unfolding of `flatIccCoord a b x` as the underlying real number of
`x.ofWithMetric`. -/
theorem flatIccCoord_def (x : WithMetric (flatIccMetric a b)) :
    flatIccCoord a b x = (x.ofWithMetric : ℝ) := by rw [flatIccCoord]

/-- Evaluating `flatIccCoord a b` on `WithMetric.toWithMetric (flatIccMetric a b) x` returns the
underlying real coordinate `(x : ℝ)`. -/
@[simp]
theorem flatIccCoord_toWithMetric (x : Icc a b) :
    flatIccCoord a b (WithMetric.toWithMetric (flatIccMetric a b) x) = (x : ℝ) := by
  rw [flatIccCoord_def, WithMetric.ofWithMetric_toWithMetric]

/-- `WithMetric (flatIccMetric a b)` is a `C^k`-manifold with boundary modeled on `𝓡∂ (0 + 1)`
for every smoothness order `k : ℕ∞ω`. -/
instance instIsManifoldFlatIcc {k : ℕ∞ω} :
    IsManifold (𝓡∂ (0 + 1)) k (WithMetric (flatIccMetric a b)) :=
  inferInstanceAs (IsManifold (𝓡∂ 1) k (WithMetric (flatIccMetric a b)))

variable {a b}

private def flatIccUnit (x : WithMetric (flatIccMetric a b)) : TangentSpace (𝓡∂ 1) x :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Continuous retraction clamping any real number into `WithMetric (flatIccMetric a b)`. -/
def flatIccClamp (t : ℝ) : WithMetric (flatIccMetric a b) :=
  WithMetric.toWithMetric (flatIccMetric a b)
    ⟨max a (min b t), le_max_left a _, max_le hab.out.le (min_le_left b t)⟩

/-- Definitional unfolding of `flatIccClamp t` as the point of `WithMetric (flatIccMetric a b)`
with coordinate `max a (min b t)`. -/
theorem flatIccClamp_def (t : ℝ) :
    flatIccClamp (a := a) (b := b) t =
      WithMetric.toWithMetric (flatIccMetric a b)
        ⟨max a (min b t), le_max_left a _, max_le hab.out.le (min_le_left b t)⟩ := by
  rw [flatIccClamp]

/-- `flatIccCoord a b` is a left inverse to `flatIccClamp` on `[a, b]`. -/
theorem flatIccCoord_flatIccClamp {t : ℝ} (ht : t ∈ Icc a b) :
    flatIccCoord a b (flatIccClamp (a := a) (b := b) t) = t := by
  simp [flatIccClamp, min_eq_right ht.2, max_eq_right ht.1]

/-- `flatIccClamp` is a left inverse to `flatIccCoord a b` on `WithMetric (flatIccMetric a b)`. -/
@[simp]
theorem flatIccClamp_flatIccCoord (x : WithMetric (flatIccMetric a b)) :
    flatIccClamp (flatIccCoord a b x) = x := by
  apply WithMetric.ext; ext
  simp [flatIccClamp, flatIccCoord, min_eq_right x.ofWithMetric.property.2,
    max_eq_right x.ofWithMetric.property.1]

/-- `flatIccClamp` is continuous on `ℝ`. -/
theorem continuous_flatIccClamp : Continuous (flatIccClamp (a := a) (b := b)) :=
  WithMetric.continuous_toWithMetric.comp
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)

/-- `flatIccCoord a b` is `C^k`-smooth for every smoothness order `k`. -/
theorem contMDiff_flatIccCoord {k : ℕ∞ω} : ContMDiff (𝓡∂ 1) 𝓘(ℝ) k (flatIccCoord a b) :=
  (contMDiff_subtypeVal_Icc (x := a) (y := b) (n := k)).comp WithMetric.contMDiff_ofWithMetric

private lemma mfderiv_flatIccCoord_apply (x : WithMetric (flatIccMetric a b))
    (v : TangentSpace (𝓡∂ 1) x) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) x v =
      (if flatIccCoord a b x < b then (1 : ℝ) else -1) *
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 v := by
  have happ := congrArg (fun L ↦ L v) (WithMetric.mfderiv_comp_ofWithMetric (g := flatIccMetric a b)
    (I := 𝓡∂ 1) (I' := 𝓘(ℝ)) (u := (Subtype.val : Icc a b → ℝ)) x)
  rw [ContinuousLinearMap.comp_apply, WithMetric.mfderiv_ofWithMetric_apply] at happ
  change mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val ∘ WithMetric.ofWithMetric) x v = _
  rw [happ, TauCeti.mfderiv_subtypeVal_Icc]; rfl

private lemma inner_flatIcc_eq (x : WithMetric (flatIccMetric a b))
    (v w : TangentSpace (𝓡∂ 1) x) :
    inner ℝ v w =
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 v *
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 w := by
  rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply]
  set y : Icc a b := x.ofWithMetric
  let v' : TangentSpace (𝓡∂ 1) y := v
  let w' : TangentSpace (𝓡∂ 1) y := w
  change (flatIccMetric a b).inner y v' w' = _
  rw [flatIccMetric, ContMDiffRiemannianMetric.pullback_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  change inner ℝ (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) y v')
    (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) y w') = _
  rw [inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial,
    TauCeti.mfderiv_subtypeVal_Icc]
  change ((if (y : ℝ) < b then (1 : ℝ) else -1) * EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 w) *
      ((if (y : ℝ) < b then (1 : ℝ) else -1) * EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 v) = _
  by_cases hx : (y : ℝ) < b <;> simp [hx, mul_comm]

/-- The Riemannian norm of a tangent vector on `WithMetric (flatIccMetric a b)` equals the absolute
value of its single coordinate component. -/
theorem norm_flatIcc_eq (x : WithMetric (flatIccMetric a b)) (v : TangentSpace (𝓡∂ 1) x) :
    ‖v‖ = |EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 v| := by
  have hsq : ‖v‖ ^ 2 = |EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 v| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_flatIcc_eq, sq_abs, sq]
  nlinarith [norm_nonneg v, abs_nonneg (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 v)]

/-- `flatIccCoord a b` is a local Riemannian isometry from `WithMetric (flatIccMetric a b)` to
`ℝ` everywhere on `[a, b]`, including both endpoints. -/
theorem isLocalRiemannianIsometry_flatIccCoord :
    TauCeti.IsLocalRiemannianIsometry (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) where
  contMDiff := contMDiff_flatIccCoord
  isInvertible_mfderiv x := by
    change (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val ∘ WithMetric.ofWithMetric) x).IsInvertible
    rw [WithMetric.mfderiv_comp_ofWithMetric]
    exact (TauCeti.isInvertible_mfderiv_subtypeVal_Icc x.ofWithMetric).comp
      (by rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
  inner_mfderiv x v w := by
    rw [inner_tangentSpace_vectorSpace, inner_flatIcc_eq, RCLike.inner_apply, conj_trivial,
      mfderiv_flatIccCoord_apply, mfderiv_flatIccCoord_apply]
    change ((if flatIccCoord a b x < b then (1 : ℝ) else -1) *
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 w) *
      ((if flatIccCoord a b x < b then (1 : ℝ) else -1) *
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 v) = _
    by_cases hx : flatIccCoord a b x < b <;> simp [hx, mul_comm]

private lemma mgradient_comp_flatIccCoord {h : ℝ → ℝ}
    {x : WithMetric (flatIccMetric a b)} (hh : DifferentiableAt ℝ h (flatIccCoord a b x)) :
    mgradient (𝓡∂ 1) (h ∘ flatIccCoord a b) x =
      ((if flatIccCoord a b x < b then (1 : ℝ) else -1) * deriv h (flatIccCoord a b x)) •
        flatIccUnit x := by
  symm; rw [eq_mgradient_iff]; intro v
  rw [inner_flatIcc_eq,
    TauCeti.mvfderiv_scalar_comp (contMDiff_flatIccCoord.mdifferentiableAt one_ne_zero) hh,
    smul_apply, smul_eq_mul, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, mfderiv_flatIccCoord_apply]
  change ((if flatIccCoord a b x < b then (1 : ℝ) else -1) * deriv h (flatIccCoord a b x) * 1) *
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 v = _
  ring

/-- Inner product of the Riemannian gradient of `h ∘ flatIccCoord a b` with a tangent vector `v` on
`WithMetric (flatIccMetric a b)`. -/
theorem inner_mgradient_comp_flatIccCoord {h : ℝ → ℝ}
    {x : WithMetric (flatIccMetric a b)} (hh : DifferentiableAt ℝ h (flatIccCoord a b x))
    (v : TangentSpace (𝓡∂ 1) x) :
    inner ℝ (mgradient (𝓡∂ 1) (h ∘ flatIccCoord a b) x) v =
      ((if flatIccCoord a b x < b then (1 : ℝ) else -1) * deriv h (flatIccCoord a b x)) *
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 v := by
  rw [mgradient_comp_flatIccCoord hh, inner_flatIcc_eq]
  change ((if flatIccCoord a b x < b then (1 : ℝ) else -1) * deriv h (flatIccCoord a b x) * 1) *
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 v = _
  rw [mul_one]

/-- Norm of the Riemannian gradient of `h ∘ flatIccCoord a b` on
`WithMetric (flatIccMetric a b)`. -/
theorem norm_mgradient_comp_flatIccCoord {h : ℝ → ℝ}
    {x : WithMetric (flatIccMetric a b)} (hh : DifferentiableAt ℝ h (flatIccCoord a b x)) :
    ‖mgradient (𝓡∂ 1) (h ∘ flatIccCoord a b) x‖ = |deriv h (flatIccCoord a b x)| := by
  rw [mgradient_comp_flatIccCoord hh, norm_flatIcc_eq]
  change |(if flatIccCoord a b x < b then (1 : ℝ) else -1) * deriv h (flatIccCoord a b x) * 1| = _
  by_cases hx : flatIccCoord a b x < b <;> simp [hx]

/-- The Laplace--Beltrami operator of `h ∘ flatIccCoord a b` on `WithMetric (flatIccMetric a b)`
equals the ordinary second derivative `h''` evaluated at `flatIccCoord a b x`. -/
theorem laplaceBeltrami_comp_flatIccCoord {h : ℝ → ℝ}
    {x : WithMetric (flatIccMetric a b)} (hh : ContDiff ℝ 2 h) :
    laplaceBeltrami (𝓡∂ 1) (h ∘ flatIccCoord a b) x = deriv (deriv h) (flatIccCoord a b x) := by
  let b₁ : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) x) :=
    OrthonormalBasis.mkOfOrthogonalEqBot (v := fun _ : Fin 1 ↦ flatIccUnit x) (by
      rw [orthonormal_iff_ite]; intro i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, inner_flatIcc_eq]; simp [flatIccUnit]) (by
      rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
      have h0 := (Submodule.mem_orthogonal _ _).mp hv (flatIccUnit x)
        (Submodule.subset_span ⟨0, rfl⟩)
      rw [inner_flatIcc_eq, show EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 (flatIccUnit x) = 1
        by simp [flatIccUnit], one_mul] at h0
      exact PiLp.ext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
  rw [laplaceBeltrami_eq_sum_hessian (𝓡∂ 1) (h ∘ flatIccCoord a b) x b₁, Fin.sum_univ_one,
    show b₁ 0 = flatIccUnit x by simp [b₁],
    (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).hessian_comp
      hh.contMDiff.contMDiffAt,
    hessian_eq_iteratedFDeriv_model_space (by
      rw [show gradient h = deriv h from funext fun y ↦ by
        have h1 : inner ℝ (gradient h y) (1 : ℝ) = fderiv ℝ h y 1 := inner_gradient_left
        change (1 : ℝ) * gradient h y = deriv h y at h1; simpa using h1]
      exact (contDiff_succ_iff_deriv.mp hh).2.2.differentiable one_ne_zero _),
    iteratedFDeriv_two_apply]
  have hvec : NormedSpace.fromTangentSpace (flatIccCoord a b x)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) x (flatIccUnit x)) =
      if flatIccCoord a b x < b then (1 : ℝ) else -1 := by
    rw [NormedSpace.fromTangentSpace_apply, mfderiv_flatIccCoord_apply,
      show EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 (flatIccUnit x) = 1 by simp [flatIccUnit],
      mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hvec]
  have hf2 : fderiv ℝ (fderiv ℝ h) (flatIccCoord a b x) 1 1 =
      deriv (deriv h) (flatIccCoord a b x) :=
    (show deriv (fun y ↦ fderiv ℝ h y 1) (flatIccCoord a b x) = _ by
      simpa using (((contDiff_succ_iff_fderiv.mp hh).2.2.differentiable one_ne_zero
        (flatIccCoord a b x)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (1 : ℝ) (flatIccCoord a b x))).hasDerivAt.deriv).symm
  by_cases hx : flatIccCoord a b x < b
  · simpa [hx] using hf2
  · simp only [hx, ↓reduceIte, map_neg, neg_apply, neg_neg]; exact hf2

/-- The manifold boundary of `WithMetric (flatIccMetric a b)` consists of the two endpoints `⊥` and
`⊤`. -/
theorem mem_boundary_flatIcc_iff (x : WithMetric (flatIccMetric a b)) :
    x ∈ (𝓡∂ 1).boundary (WithMetric (flatIccMetric a b)) ↔
      x = WithMetric.toWithMetric (flatIccMetric a b) ⊥ ∨
      x = WithMetric.toWithMetric (flatIccMetric a b) ⊤ := by
  have hb : x ∈ (𝓡∂ 1).boundary (WithMetric (flatIccMetric a b)) ↔
      x.ofWithMetric ∈ (𝓡∂ 1).boundary (Icc a b) := by
    simp only [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
      WithMetric.extChartAt_apply]
  rw [hb, boundary_Icc]
  exact ⟨fun h ↦ h.imp WithMetric.ext WithMetric.ext, by rintro (rfl | rfl) <;> simp⟩

private lemma unitOutwardNormal_flatIcc {x : WithMetric (flatIccMetric a b)}
    (hx : x ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b))) :
    unitOutwardNormal (n := 0) hx = -(flatIccUnit x : TangentSpace (𝓡∂ (0 + 1)) x) := by
  symm; apply eq_unitOutwardNormal_of_isUnitOutwardNormal hx
  rw [isUnitOutwardNormal_iff]
  refine ⟨by change ‖-(flatIccUnit x)‖ = 1; rw [norm_neg, norm_flatIcc_eq]; simp [flatIccUnit],
    by rw [TauCeti.isOutwardPointing_iff, and_iff_right hx, mfderiv_extChartAt_self]
       change (-(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).ofLp 0 < 0; simp,
    fun v ↦ by rw [show v = 0 from PiLp.ext fun i ↦ Fin.elim0 i, map_zero, inner_zero_right]⟩

/-- Outward normal derivative of `h ∘ flatIccCoord a b` at a boundary point of
`WithMetric (flatIccMetric a b)`: `-h'(a)` at the left endpoint and `h'(b)` at the right. -/
theorem inner_mgradient_unitOutwardNormal_flatIcc {h : ℝ → ℝ}
    {x : WithMetric (flatIccMetric a b)}
    (hx : x ∈ (𝓡∂ (0 + 1)).boundary (WithMetric (flatIccMetric a b)))
    (hh : DifferentiableAt ℝ h (flatIccCoord a b x)) :
    inner ℝ (mgradient (𝓡∂ (0 + 1)) (h ∘ flatIccCoord a b) x) (unitOutwardNormal (n := 0) hx) =
      if flatIccCoord a b x < b then -deriv h (flatIccCoord a b x)
      else deriv h (flatIccCoord a b x) := by
  change inner ℝ (mgradient (𝓡∂ 1) (h ∘ flatIccCoord a b) x) (unitOutwardNormal (n := 0) hx) = _
  rw [mgradient_comp_flatIccCoord hh, unitOutwardNormal_flatIcc hx, inner_flatIcc_eq]
  change ((if flatIccCoord a b x < b then (1 : ℝ) else -1) * deriv h (flatIccCoord a b x) * 1) *
      (-1) = _
  by_cases hlt : flatIccCoord a b x < b <;> simp [hlt]

section FlatIccVolume

attribute [local instance high] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The pushforward of the Riemannian volume measure on `WithMetric (flatIccMetric a b)` under
`flatIccCoord a b` equals Lebesgue measure restricted to `[a, b]`. -/
theorem map_flatIccCoord_riemannianVolume :
    Measure.map (flatIccCoord a b)
        (TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric a b))) =
      volume.restrict (Icc a b) := by
  let M := WithMetric (flatIccMetric a b)
  let α : M := WithMetric.toWithMetric (flatIccMetric a b) ⊥
  let topPt : M := WithMetric.toWithMetric (flatIccMetric a b) ⊤
  have hα_of : α.ofWithMetric = (⊥ : Icc a b) :=
    WithMetric.ofWithMetric_toWithMetric (flatIccMetric a b) ⊥
  let s : Set M := (chartAt (EuclideanHalfSpace 1) α).source
  have hs_eq : s = {x : M | flatIccCoord a b x < b} := by
    ext x; change x ∈ (chartAt (EuclideanHalfSpace 1) α).source ↔ flatIccCoord a b x < b
    rw [WithMetric.mem_chartAt_source_iff, hα_of,
      Icc_chartedSpaceChartAt_of_le_top (by simpa only [Icc.coe_bot] using hab.out)]; rfl
  have hmeas_coord : Measurable (flatIccCoord a b) :=
    (contMDiff_flatIccCoord (a := a) (b := b) (k := 1)).continuous.measurable
  have hrestrict_s :
      (TauCeti.riemannianVolume (𝓡∂ 1) M).restrict s = TauCeti.riemannianVolume (𝓡∂ 1) M :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [MeasureTheory.ae_iff]; change (TauCeti.riemannianVolume (𝓡∂ 1) M) sᶜ = 0
      rw [show sᶜ = {topPt} from by
        ext x; rw [mem_compl_iff, hs_eq, mem_ofPred_eq, not_lt, mem_singleton_iff]
        exact ⟨fun h ↦ WithMetric.ext (Subtype.ext (le_antisymm x.ofWithMetric.property.2 h)),
          fun h ↦ h ▸ le_rfl⟩,
        TauCeti.riemannianVolume_eq_zero_iff_image_of_subset
          (μ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1))).addHaar)
          (singleton_subset_iff.mpr (mem_extChartAt_source topPt))]
      simp)
  rw [← (Measure.restrict_congr_set Ico_ae_eq_Icc.symm).symm, ← hrestrict_s,
    TauCeti.riemannianVolume_restrict_source α]
  let L : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  have hsymm_eq : ∀ (x : M) (hx : x ∈ s) (v : EuclideanSpace ℝ (Fin 1)),
      (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) α).symmL ℝ x v =
        (v : TangentSpace (𝓡∂ 1) x) := fun x hx v ↦ by
    have hx' := (WithMetric.mem_chartAt_source_iff α x).1 hx
    have hx_b : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 1))
        (TangentSpace (𝓡∂ 1)) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hx
    have hx'_b : x.ofWithMetric ∈ (trivializationAt (EuclideanSpace ℝ (Fin 1))
        (TangentSpace (𝓡∂ 1)) α.ofWithMetric).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hx'
    have h1 := WithMetric.trivializationAt_linearEquivAt_symm_apply α x hx_b hx'_b v
    have : (trivializationAt (EuclideanSpace ℝ (Fin 1))
        (TangentSpace (𝓡∂ 1)) α.ofWithMetric).IsLinear ℝ := VectorBundle.trivialization_linear' _
    rw [Trivialization.linearEquivAt_symm_apply, Trivialization.linearEquivAt_symm_apply,
      ← Trivialization.symmL_apply (R := ℝ) _ hx_b,
      ← Trivialization.symmL_apply (R := ℝ) _ hx'_b] at h1
    refine h1.trans ?_
    rw [TangentBundle.symmL_trivializationAt_eq_core hx']
    change tangentCoordChange (𝓡∂ 1) α.ofWithMetric x.ofWithMetric x.ofWithMetric v = v
    rw [TauCeti.tangentCoordChange_Icc α.ofWithMetric x.ofWithMetric x.ofWithMetric
      (by simpa only [extChartAt_source] using hx')]
    have hxlt : (x.ofWithMetric : ℝ) < b := by
      simpa only [hs_eq, mem_ofPred_eq, flatIccCoord_def] using hx
    simp [hxlt, hab.out, hα_of]
  have hL_haar : Measure.map L (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1))).addHaar =
      (TauCeti.chartVolumeDensity (I := 𝓡∂ 1) α α)⁻¹.toNNReal • volume := by
    refine TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume α L fun v w ↦ ?_
    rw [hsymm_eq α (mem_chart_source _ α), hsymm_eq α (mem_chart_source _ α)]
    let v' : TangentSpace (𝓡∂ 1) α := v
    let w' : TangentSpace (𝓡∂ 1) α := w
    change inner ℝ (L v) (L w) = inner ℝ v' w'
    rw [inner_flatIcc_eq]; simp [L, v', w', mul_comm]
  have hdens_const : ∀ x ∈ s,
      TauCeti.chartVolumeDensity (I := 𝓡∂ 1) α x = TauCeti.chartVolumeDensity (I := 𝓡∂ 1) α α := by
    intro x hx; simp only [TauCeti.chartVolumeDensity_def]; congr 2; ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL]
    rw [hsymm_eq x hx, hsymm_eq x hx, hsymm_eq α (mem_chart_source _ α),
      hsymm_eq α (mem_chart_source _ α)]
    let bix : TangentSpace (𝓡∂ 1) x := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1)) i
    let bjx : TangentSpace (𝓡∂ 1) x := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1)) j
    let biα : TangentSpace (𝓡∂ 1) α := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1)) i
    let bjα : TangentSpace (𝓡∂ 1) α := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1)) j
    change inner ℝ bix bjx = inner ℝ biα bjα
    rw [inner_flatIcc_eq, inner_flatIcc_eq]
  ext t ht
  rw [Measure.map_apply hmeas_coord ht, Measure.restrict_apply ht,
    TauCeti.chartRiemannianVolume_apply α (hmeas_coord ht)]
  have himg : extChartAt (𝓡∂ 1) α '' (flatIccCoord a b ⁻¹' t ∩ (extChartAt (𝓡∂ 1) α).source) =
      L ⁻¹' ((· + a) ⁻¹' (t ∩ Ico a b)) := by
    ext z; constructor
    · rintro ⟨x, ⟨hxt, hxs⟩, rfl⟩
      have hxlt : flatIccCoord a b x < b := by
        have hx' : x ∈ s := by simpa only [extChartAt_source] using hxs
        rwa [hs_eq] at hx'
      rw [WithMetric.extChartAt_apply, hα_of, TauCeti.extChartAt_Icc_apply]
      simp only [Icc.coe_bot, hab.out, ↓reduceIte]
      change ((x.ofWithMetric : ℝ) - a) + a ∈ t ∩ Ico a b
      rw [sub_add_cancel]; exact ⟨hxt, x.ofWithMetric.property.1, hxlt⟩
    · intro hz; change z 0 + a ∈ t ∩ Ico a b at hz
      let x : M := WithMetric.toWithMetric (flatIccMetric a b) ⟨z 0 + a, Ico_subset_Icc_self hz.2⟩
      refine ⟨x, ⟨hz.1, by rw [extChartAt_source]; change x ∈ s; rw [hs_eq]; exact hz.2.2⟩, ?_⟩
      rw [WithMetric.extChartAt_apply, hα_of,
        show x.ofWithMetric = ⟨z 0 + a, Ico_subset_Icc_self hz.2⟩ from
          WithMetric.ofWithMetric_toWithMetric (flatIccMetric a b) _,
        TauCeti.extChartAt_Icc_apply]
      simp only [Icc.coe_bot, hab.out, ↓reduceIte, add_sub_cancel_right]
      ext i; rw [Subsingleton.elim i 0]
  rw [himg, setLIntegral_congr_fun
      (L.continuous.measurable ((measurable_add_const a) (ht.inter measurableSet_Ico)))
      (fun z hz ↦ by
        have hzt : z ∈ (extChartAt (𝓡∂ 1) α.ofWithMetric).target := by
          rw [hα_of, TauCeti.extChartAt_Icc_target]
          change z 0 ∈ Ico 0 (b - a); change z 0 + a ∈ t ∩ Ico a b at hz
          exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
        rw [hdens_const _ (by
          rw [WithMetric.extChartAt_symm_apply, WithMetric.mem_chartAt_source_iff,
            WithMetric.ofWithMetric_toWithMetric]
          simpa only [extChartAt_source] using (extChartAt (𝓡∂ 1) α.ofWithMetric).map_target hzt)]),
    setLIntegral_const, ← Measure.map_apply L.continuous.measurable
      ((measurable_add_const a) (ht.inter measurableSet_Ico)),
    hL_haar, smul_apply, ENNReal.smul_def, smul_eq_mul, measure_preimage_add_right, ← mul_assoc]
  have hpos := TauCeti.chartVolumeDensity_pos (I := 𝓡∂ 1) α (mem_chart_source _ α)
  rw [show ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ 1) α α) *
      ((TauCeti.chartVolumeDensity (I := 𝓡∂ 1) α α)⁻¹.toNNReal : ℝ≥0∞) = 1 by
    change ENNReal.ofReal _ * ENNReal.ofReal _ = 1
    rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one], one_mul]

end FlatIccVolume

/-- Integration against the Riemannian volume measure on `WithMetric (flatIccMetric a b)` reduces
to the ordinary interval integral over `a..b` via `flatIccClamp`. -/
theorem integral_flatIcc_eq_intervalIntegral {f : WithMetric (flatIccMetric a b) → ℝ}
    (hf : AEStronglyMeasurable f
      (TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric a b)))) :
    (∫ x, f x ∂(TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric a b)))) =
      ∫ t in a..b, f (flatIccClamp t) := by
  let F : ℝ → ℝ := fun t ↦ f (flatIccClamp t)
  have hmeas_coord : Measurable (flatIccCoord a b) :=
    (contMDiff_flatIccCoord (a := a) (b := b) (k := 1)).continuous.measurable
  have hsub := map_flatIccCoord_riemannianVolume (a := a) (b := b)
  have hF_meas : AEStronglyMeasurable F (Measure.map (flatIccCoord a b)
      (TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric a b)))) := by
    have heq_map : Measure.map (flatIccClamp (a := a) (b := b)) (volume.restrict (Icc a b)) =
        TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric a b)) := by
      rw [← hsub, Measure.map_map continuous_flatIccClamp.measurable hmeas_coord]
      simp only [show flatIccClamp ∘ flatIccCoord a b = id from
        funext flatIccClamp_flatIccCoord, Measure.map_id]
    rw [← heq_map] at hf; rw [hsub]; exact hf.comp_measurable continuous_flatIccClamp.measurable
  simp_rw [show ∀ x, f x = F (flatIccCoord a b x) from fun x ↦ by
    simp only [F, flatIccClamp_flatIccCoord]]
  rw [← integral_map hmeas_coord.aemeasurable hF_meas, hsub,
    intervalIntegral.integral_of_le hab.out.le, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
    simp only [F, flatIccCoord_flatIccClamp (Ioc_subset_Icc_self ht)]

/-- Integration of `h ∘ flatIccCoord a b` against the Riemannian volume measure on
`WithMetric (flatIccMetric a b)` equals `∫ t in a..b, h t`. -/
theorem integral_comp_flatIccCoord (h : ℝ → ℝ) (hh : ContinuousOn h (Icc a b)) :
    (∫ x, h (flatIccCoord a b x)
        ∂(TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric a b)))) =
      ∫ t in a..b, h t := by
  change ∫ x, (h ∘ flatIccCoord a b) x ∂_ = _
  rw [integral_flatIcc_eq_intervalIntegral ((hh.comp_continuous
    (contMDiff_flatIccCoord (k := 1)).continuous
    fun x ↦ x.ofWithMetric.property).aestronglyMeasurable)]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le hab.out.le] at ht; simp only [Function.comp_apply, flatIccCoord_flatIccClamp ht]

/-- At any interior point `t ∈ (a, b)`, the ordinary derivative of `φ ∘ flatIccClamp` equals the
coordinate component of the Riemannian gradient of `φ`. -/
theorem hasDerivAt_comp_flatIccClamp {φ : WithMetric (flatIccMetric a b) → ℝ}
    (hφ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) 1 φ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (φ ∘ flatIccClamp)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 (mgradient (𝓡∂ 1) φ (flatIccClamp t))) t := by
  let x : WithMetric (flatIccMetric a b) := flatIccClamp t
  rw [show EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 (mgradient (𝓡∂ 1) φ x) =
      mvfderiv (𝓡∂ 1) φ x (flatIccUnit x) by
    rw [← inner_mgradient, inner_flatIcc_eq]; simp [flatIccUnit]]
  have hγ_mfderiv : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 1) (flatIccClamp (a := a) (b := b)) t
      (ContinuousLinearMap.toSpanSingleton ℝ (flatIccUnit x)) := by
    refine ⟨continuous_flatIccClamp.continuousAt, ?_⟩
    have hex_eq : writtenInExtChartAt 𝓘(ℝ) (𝓡∂ 1) t (flatIccClamp (a := a) (b := b)) =ᶠ[𝓝 t]
        fun s ↦ (s - a) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, Function.comp_apply, id_eq, WithMetric.extChartAt_apply]
      rw [TauCeti.extChartAt_Icc_apply]
      have htb : ((flatIccClamp (a := a) (b := b) t).ofWithMetric : ℝ) < b := by
        simpa [flatIccCoord_def] using
          (flatIccCoord_flatIccClamp (Ioo_subset_Icc_self ht)).trans_lt ht.2
      have hsc : ((flatIccClamp (a := a) (b := b) s).ofWithMetric : ℝ) = s := by
        simpa [flatIccCoord_def] using flatIccCoord_flatIccClamp (Ioo_subset_Icc_self hs)
      simp only [htb, ↓reduceIte, hsc]; ext i; rw [Subsingleton.elim i 0]; simp
    have hfd : HasFDerivAt (fun s : ℝ ↦ (s - a) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) t := by
      convert (((hasDerivAt_id t).sub_const a).smul_const
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt using 1 <;> [rfl; rw [one_smul]]
    exact (hfd.congr_of_eventuallyEq hex_eq).hasFDerivWithinAt
  have hcomp := (hφ.mdifferentiableAt one_ne_zero (x := x)).hasMFDerivAt.comp t hγ_mfderiv
  rw [hasDerivAt_iff_hasFDerivAt]
  have hf_eq : mfderiv (𝓡∂ 1) 𝓘(ℝ) φ x ∘L ContinuousLinearMap.toSpanSingleton ℝ (flatIccUnit x) =
      ContinuousLinearMap.toSpanSingleton ℝ (mvfderiv (𝓡∂ 1) φ x (flatIccUnit x)) := by
    apply ContinuousLinearMap.ext; intro s
    change mfderiv (𝓡∂ 1) 𝓘(ℝ) φ x (s • flatIccUnit x) = s • mvfderiv (𝓡∂ 1) φ x (flatIccUnit x)
    rw [map_smul, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply]
    rfl
  exact hf_eq ▸ hcomp.hasFDerivAt

end FlatInterval

end TauCeti.Manifold

end
