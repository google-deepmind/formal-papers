/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace

import PaperLib.Geometry.Riemannian.IsometryLaplacian
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Inclusion
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Flat Euclidean Riemannian Metric on the Closed Unit Ball

This module under standard Lean axioms constructs the canonical flat smooth Riemannian metric
`flatClosedBallMetric n` on the compact `(n + 1)`-dimensional closed unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` modeled on the half-space `𝓡∂ (n + 1)`,
by pulling back the standard Euclidean metric `riemannianMetricVectorSpace` along the inclusion
`Subtype.val`. Endowing the ball with this metric via `TauCeti.WithMetric` produces the compact,
connected, Hausdorff Riemannian manifold with boundary `FlatClosedBall n`.

Because the ambient inclusion has an invertible differential at every point of the closed ball
(including boundary points), `flatClosedBallVal n` is a global `IsLocalRiemannianIsometry` into
`EuclideanSpace ℝ (Fin (n + 1))`. From this we immediately deduce:

* the exact identification of the manifold boundary and interior with the unit sphere and open unit
  ball, with explicit non-emptiness witnesses;
* the exact coincidence of the Laplace--Beltrami operator on `FlatClosedBall n` with the flat
  Euclidean Laplacian `Laplacian.laplacian` (and its coordinate second-derivative sum);
* the exact coincidence of the intrinsic Riemannian extended distance `Manifold.riemannianEDist`
  with the ambient Euclidean extended distance (using convexity of the closed unit ball);
* the vanishing of the scalar curvature everywhere on `FlatClosedBall n`.

## Main declarations

* `TauCeti.Manifold.flatClosedBallMetric`, `TauCeti.Manifold.flatClosedBallMetric_inner`:
  the pullback flat smooth Riemannian metric on the closed unit ball of `ℝ^{n+1}`.
* `TauCeti.Manifold.FlatClosedBall`:
  `TauCeti.WithMetric (flatClosedBallMetric n)`, together with `T2Space`, `ConnectedSpace`, and
  `SecondCountableTopology` instances complementing `WithMetric`'s `CompactSpace`, `ChartedSpace`,
  `IsManifold`, `RiemannianBundle`, `IsContMDiffRiemannianBundle`, `MeasurableSpace`, and
  `BorelSpace` instances.
* `TauCeti.Manifold.flatClosedBallVal`, `TauCeti.Manifold.flatClosedBallVal_def`,
  `TauCeti.Manifold.flatClosedBallVal_toWithMetric`, `TauCeti.Manifold.norm_flatClosedBallVal_le`,
  `TauCeti.Manifold.mem_boundary_flatClosedBall_iff`,
  `TauCeti.Manifold.mem_interior_flatClosedBall_iff`,
  `TauCeti.Manifold.boundary_flatClosedBall_nonempty`,
  `TauCeti.Manifold.interior_flatClosedBall_nonempty`:
  ambient Euclidean inclusion and boundary/interior characterization.
* `TauCeti.Manifold.contMDiff_flatClosedBallVal`,
  `TauCeti.Manifold.contMDiff_comp_flatClosedBallVal`,
  `TauCeti.Manifold.isLocalRiemannianIsometry_flatClosedBallVal`:
  smoothness bridge and local Riemannian isometry property.
* `TauCeti.Manifold.laplaceBeltrami_comp_flatClosedBallVal`,
  `TauCeti.Manifold.laplaceBeltrami_comp_flatClosedBallVal_eq_sum`:
  exact flat Laplacian identity on `FlatClosedBall n`.
* `TauCeti.Manifold.edist_flatClosedBallVal_le_riemannianEDist`,
  `TauCeti.Manifold.riemannianEDist_flatClosedBall_eq`:
  exact coincidence of Riemannian and Euclidean extended distances on `FlatClosedBall n`.
* `TauCeti.Manifold.scalarCurvature_flatClosedBall_eq_zero`,
  `TauCeti.Manifold.scalarCurvature_flatClosedBallMetric_eq_zero`:
  vanishing scalar curvature everywhere on `FlatClosedBall n`.
-/

public section

noncomputable section

open Bundle Manifold Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Manifold

namespace TauCeti.Manifold

/-! ### Flat Metric and Carrier `FlatClosedBall n` -/

/-- The canonical flat smooth Riemannian metric on the `(n + 1)`-dimensional closed unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`, obtained by pulling back the standard
Euclidean metric along `Subtype.val`. -/
def flatClosedBallMetric (n : ℕ) :
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        TangentSpace (𝓡∂ (n + 1)) x) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin (n + 1)))).ofLE le_top).pullback
    Subtype.val contMDiff_subtypeVal_closedBall
    (fun x ↦ injective_mfderiv_subtypeVal_closedBall (n := n + 1) x)

/-- Evaluation of `flatClosedBallMetric n` on two tangent vectors as the Euclidean inner product of
their differentials under `Subtype.val`. -/
@[simp]
theorem flatClosedBallMetric_inner (n : ℕ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    (flatClosedBallMetric n).inner x v w =
      inner ℝ
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Subtype.val x v)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Subtype.val x w) := by
  rw [flatClosedBallMetric, ContMDiffRiemannianMetric.pullback_inner,
    ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- The compact smooth `(n + 1)`-dimensional closed unit ball endowed with its canonical flat
Euclidean Riemannian metric `flatClosedBallMetric n`. -/
abbrev FlatClosedBall (n : ℕ) := TauCeti.WithMetric (flatClosedBallMetric n)

/-- `FlatClosedBall n` is a Hausdorff (`T2Space`) topological space. -/
instance instT2SpaceFlatClosedBall (n : ℕ) : T2Space (FlatClosedBall n) :=
  (WithMetric.homeomorph (flatClosedBallMetric n)).isEmbedding.t2Space

/-- `FlatClosedBall n` is connected, being homeomorphic to the convex nonempty closed unit ball in
`ℝ^{n+1}`. -/
instance instConnectedSpaceFlatClosedBall (n : ℕ) : ConnectedSpace (FlatClosedBall n) := by
  have hconn : IsConnected (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨⟨0, by simp⟩, (convex_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).isPreconnected⟩
  have : ConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isConnected_iff_connectedSpace.mp hconn
  exact (WithMetric.homeomorph (flatClosedBallMetric n)).symm.surjective.connectedSpace
    (WithMetric.homeomorph (flatClosedBallMetric n)).symm.continuous

/-- `FlatClosedBall n` is second-countable. -/
instance instSecondCountableTopologyFlatClosedBall (n : ℕ) :
    SecondCountableTopology (FlatClosedBall n) :=
  (WithMetric.homeomorph (flatClosedBallMetric n)).isInducing.secondCountableTopology

/-! ### Ambient Euclidean Inclusion, Boundary, and Interior -/

/-- The canonical ambient Euclidean inclusion
`FlatClosedBall n → EuclideanSpace ℝ (Fin (n + 1))`. -/
def flatClosedBallVal (n : ℕ) : FlatClosedBall n → EuclideanSpace ℝ (Fin (n + 1)) :=
  fun x ↦ x.ofWithMetric.val

/-- Definitional unfolding of `flatClosedBallVal n x` as `x.ofWithMetric.1`. -/
theorem flatClosedBallVal_def (n : ℕ) (x : FlatClosedBall n) :
    flatClosedBallVal n x = x.ofWithMetric.val := by
  rw [flatClosedBallVal]

@[simp]
theorem flatClosedBallVal_toWithMetric (n : ℕ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    flatClosedBallVal n (WithMetric.toWithMetric (flatClosedBallMetric n) x) = x.val := by
  rw [flatClosedBallVal_def, WithMetric.ofWithMetric_toWithMetric]

/-- `flatClosedBallVal n` is injective. -/
theorem flatClosedBallVal_injective (n : ℕ) : Function.Injective (flatClosedBallVal n) :=
  Subtype.val_injective.comp WithMetric.ofWithMetric_injective

@[simp]
theorem flatClosedBallVal_inj {n : ℕ} {x y : FlatClosedBall n} :
    flatClosedBallVal n x = flatClosedBallVal n y ↔ x = y :=
  (flatClosedBallVal_injective n).eq_iff

/-- Every point of `FlatClosedBall n` has ambient Euclidean norm at most `1`. -/
theorem norm_flatClosedBallVal_le (n : ℕ) (x : FlatClosedBall n) :
    ‖flatClosedBallVal n x‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp x.ofWithMetric.property

/-- A point of `FlatClosedBall n` belongs to the manifold boundary `(𝓡∂ (n + 1)).boundary` if and
only if its ambient Euclidean norm equals `1`. -/
@[simp]
theorem mem_boundary_flatClosedBall_iff (n : ℕ) (x : FlatClosedBall n) :
    x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n) ↔ ‖flatClosedBallVal n x‖ = 1 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hb : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n) ↔
      (𝓡∂ (n + 1)).IsBoundaryPoint x.ofWithMetric := by
    simp only [ModelWithCorners.boundary, Set.mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
      WithMetric.extChartAt_apply]
  rw [hb, isBoundaryPoint_closedBall_iff, flatClosedBallVal_def]

/-- A point of `FlatClosedBall n` belongs to the manifold interior `(𝓡∂ (n + 1)).interior` if and
only if its ambient Euclidean norm is strictly less than `1`. -/
@[simp]
theorem mem_interior_flatClosedBall_iff (n : ℕ) (x : FlatClosedBall n) :
    x ∈ (𝓡∂ (n + 1)).interior (FlatClosedBall n) ↔ ‖flatClosedBallVal n x‖ < 1 := by
  have hi : x ∈ (𝓡∂ (n + 1)).interior (FlatClosedBall n) ↔
      x ∉ (𝓡∂ (n + 1)).boundary (FlatClosedBall n) := by
    simp only [ModelWithCorners.interior, ModelWithCorners.boundary, Set.mem_ofPred_eq,
      ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  rw [hi, mem_boundary_flatClosedBall_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne (norm_flatClosedBallVal_le n x) hne, ne_of_lt⟩

/-- The manifold boundary of `FlatClosedBall n` is nonempty, witnessed by the first standard basis
vector `EuclideanSpace.single 0 1`. -/
theorem boundary_flatClosedBall_nonempty (n : ℕ) :
    ((𝓡∂ (n + 1)).boundary (FlatClosedBall n)).Nonempty := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨WithMetric.toWithMetric (flatClosedBallMetric n)
    ⟨e₀, mem_closedBall_zero_iff.mpr he₀.le⟩, ?_⟩
  rw [mem_boundary_flatClosedBall_iff, flatClosedBallVal_toWithMetric]
  exact he₀

/-- The manifold interior of `FlatClosedBall n` is nonempty, witnessed by the origin `0`. -/
theorem interior_flatClosedBall_nonempty (n : ℕ) :
    ((𝓡∂ (n + 1)).interior (FlatClosedBall n)).Nonempty := by
  refine ⟨WithMetric.toWithMetric (flatClosedBallMetric n)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩, ?_⟩
  rw [mem_interior_flatClosedBall_iff, flatClosedBallVal_toWithMetric, norm_zero]
  exact zero_lt_one

/-! ### Smoothness Bridge and Local Riemannian Isometry -/

/-- `flatClosedBallVal n` is `C^k`-smooth for every smoothness order `k : ℕ∞ω`. -/
theorem contMDiff_flatClosedBallVal (n : ℕ) {k : ℕ∞ω} :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) k (flatClosedBallVal n) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_subtypeVal_closedBall.comp WithMetric.contMDiff_ofWithMetric

/-- Precomposing any `C^k` function `f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ` with
`flatClosedBallVal n` yields a `C^k` function on the manifold with boundary `FlatClosedBall n`. -/
theorem contMDiff_comp_flatClosedBallVal {n : ℕ} {k : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : ContDiff ℝ k f) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k (f ∘ flatClosedBallVal n) :=
  hf.contMDiff.comp (contMDiff_flatClosedBallVal n)

private lemma isInvertible_mfderiv_subtypeVal_closedBall (n : ℕ)
    (y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Subtype.val y).IsInvertible := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let e := subtypeValClosedBallTangentEquiv (n := n + 1) y
  let τ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (y : EuclideanSpace ℝ (Fin (n + 1)))
  refine ⟨e.trans τ.symm, ?_⟩
  ext v
  have he := ContinuousLinearMap.ext_iff.mp
    (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := n + 1) y) v
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearMap.comp_apply] at he ⊢
  rw [he]
  exact τ.symm_apply_apply _

/-- `flatClosedBallVal n` is a local Riemannian isometry from `FlatClosedBall n` to
`EuclideanSpace ℝ (Fin (n + 1))` at every point, including the boundary sphere. -/
theorem isLocalRiemannianIsometry_flatClosedBallVal (n : ℕ) :
    TauCeti.IsLocalRiemannianIsometry (𝓡∂ (n + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n) where
  contMDiff := contMDiff_flatClosedBallVal n
  isInvertible_mfderiv x := by
    change (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Subtype.val ∘ WithMetric.ofWithMetric) x).IsInvertible
    rw [WithMetric.mfderiv_comp_ofWithMetric]
    exact (isInvertible_mfderiv_subtypeVal_closedBall n x.ofWithMetric).comp
      (by rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
  inner_mfderiv x v w := by
    change inner ℝ
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (Subtype.val ∘ WithMetric.ofWithMetric) x v)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (Subtype.val ∘ WithMetric.ofWithMetric) x w) =
      inner ℝ v w
    rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, WithMetric.inner_def, flatClosedBallMetric_inner]

/-! ### Exact Flat Laplacian Identity on `FlatClosedBall n` -/

/-- **Exact flat Laplacian identity on `FlatClosedBall n`.** For any function
`f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ` that is `C²` at `flatClosedBallVal n x`, the
Laplace--Beltrami operator of `f ∘ flatClosedBallVal n` at `x` equals the flat Euclidean Laplacian
`Laplacian.laplacian f (flatClosedBallVal n x)`. -/
theorem laplaceBeltrami_comp_flatClosedBallVal {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x : FlatClosedBall n}
    (hf : ContDiffAt ℝ 2 f (flatClosedBallVal n x)) :
    laplaceBeltrami (𝓡∂ (n + 1)) (f ∘ flatClosedBallVal n) x =
      Laplacian.laplacian f (flatClosedBallVal n x) := by
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : FlatClosedBall n ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1
      (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  rw [(isLocalRiemannianIsometry_flatClosedBallVal n).laplaceBeltrami_comp
    (contMDiffAt_iff_contDiffAt.mpr hf)]
  exact laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient
    ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

/-- Coordinate second-derivative sum form of the flat Laplacian identity on `FlatClosedBall n`:
`Δ (f ∘ flatClosedBallVal n) x = ∑ i, D²f(x)(eᵢ, eᵢ)`. -/
theorem laplaceBeltrami_comp_flatClosedBallVal_eq_sum {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x : FlatClosedBall n}
    (hf : ContDiffAt ℝ 2 f (flatClosedBallVal n x)) :
    laplaceBeltrami (𝓡∂ (n + 1)) (f ∘ flatClosedBallVal n) x =
      ∑ i : Fin (n + 1),
        fderiv ℝ (fderiv ℝ f) (flatClosedBallVal n x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [laplaceBeltrami_comp_flatClosedBallVal hf,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) (flatClosedBallVal n x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    EuclideanSpace.basisFun_apply]

/-! ### Exact Coincidence of Riemannian and Euclidean Extended Distances -/

private lemma pathELength_comp_flatClosedBallVal {n : ℕ} {γ : ℝ → FlatClosedBall n}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡∂ (n + 1)) 1 γ (Icc 0 1)) :
    Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n ∘ γ) 0 1 =
      Manifold.pathELength (𝓡∂ (n + 1)) γ 0 1 := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hγt : MDifferentiableAt 𝓘(ℝ) (𝓡∂ (n + 1)) γ t :=
    ((hγ t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
      one_ne_zero
  have hloc := isLocalRiemannianIsometry_flatClosedBallVal n
  rw [mfderiv_comp_apply t (hloc.mdifferentiableAt (γ t)) hγt 1]
  have hnorm :
      ‖mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n) (γ t)
          (mfderiv 𝓘(ℝ) (𝓡∂ (n + 1)) γ t 1)‖ =
        ‖mfderiv 𝓘(ℝ) (𝓡∂ (n + 1)) γ t 1‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hloc.inner_mfderiv]
  rw [← ofReal_norm, ← ofReal_norm, hnorm]

/-- The ambient Euclidean extended distance between two points of `FlatClosedBall n` is at most
their intrinsic Riemannian extended distance. -/
theorem edist_flatClosedBallVal_le_riemannianEDist (n : ℕ) (x y : FlatClosedBall n) :
    edist (flatClosedBallVal n x) (flatClosedBallVal n y) ≤
      Manifold.riemannianEDist (𝓡∂ (n + 1)) x y := by
  apply Manifold.le_riemannianEDist_of_forall_le_pathELength
  intro γ h0 h1 hγ
  have hγ' : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1
      (flatClosedBallVal n ∘ γ) (Icc 0 1) :=
    (contMDiff_flatClosedBallVal n (k := 1)).comp_contMDiffOn hγ
  have hlen := IsRiemannianManifold.edist_le_pathELength
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) hγ' zero_le_one
  simp only [Function.comp_apply, h0, h1] at hlen
  rwa [pathELength_comp_flatClosedBallVal hγ] at hlen

/-- **Exact distance identity on `FlatClosedBall n`.** The intrinsic Riemannian extended distance
between any two points of `FlatClosedBall n` equals the Euclidean extended distance between their
ambient coordinates in `ℝ^{n+1}`. -/
theorem riemannianEDist_flatClosedBall_eq (n : ℕ) (x y : FlatClosedBall n) :
    Manifold.riemannianEDist (𝓡∂ (n + 1)) x y =
      edist (flatClosedBallVal n x) (flatClosedBallVal n y) := by
  refine le_antisymm ?_ (edist_flatClosedBallVal_le_riemannianEDist n x y)
  let c : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousAffineMap.lineMap (R := ℝ) (flatClosedBallVal n x) (flatClosedBallVal n y)
  have hc_mem : ∀ t : ℝ,
      c (projIcc (0 : ℝ) 1 zero_le_one t) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun t ↦ by
    have hseg : c (projIcc (0 : ℝ) 1 zero_le_one t) ∈
        segment ℝ (flatClosedBallVal n x) (flatClosedBallVal n y) := by
      rw [segment_eq_image_lineMap]
      exact ⟨(projIcc (0 : ℝ) 1 zero_le_one t : ℝ), (projIcc (0 : ℝ) 1 zero_le_one t).property, rfl⟩
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).segment_subset
      x.ofWithMetric.property y.ofWithMetric.property hseg
  let γ₀ : ℝ → Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun t ↦ ⟨c (projIcc (0 : ℝ) 1 zero_le_one t), hc_mem t⟩
  let γ : ℝ → FlatClosedBall n := fun t ↦ WithMetric.toWithMetric (flatClosedBallMetric n) (γ₀ t)
  have hval_eq : EqOn (flatClosedBallVal n ∘ γ) c (Icc 0 1) := fun t ht ↦ by
    simp only [Function.comp_apply, γ, γ₀, flatClosedBallVal_toWithMetric,
      projIcc_of_mem zero_le_one ht]
  have hγ₀ : ContMDiffOn 𝓘(ℝ) (𝓡∂ (n + 1)) 1 γ₀ (Icc 0 1) := by
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    rw [contMDiffOn_iff_comp_subtypeVal_closedBall]
    have hc_mdiff : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 c (Icc 0 1) := by
      rw [contMDiffOn_iff_contDiffOn]
      exact (ContinuousAffineMap.lineMap (R := ℝ) (flatClosedBallVal n x)
        (flatClosedBallVal n y)).contDiff.contDiffOn
    exact hc_mdiff.congr fun t ht ↦ hval_eq ht
  have hγ : ContMDiffOn 𝓘(ℝ) (𝓡∂ (n + 1)) 1 γ (Icc 0 1) :=
    (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric n) (k := 1)).comp_contMDiffOn hγ₀
  have h0 : γ 0 = x := by
    apply flatClosedBallVal_injective n
    simpa [c, ContinuousAffineMap.coe_lineMap_eq] using hval_eq (left_mem_Icc.mpr zero_le_one)
  have h1 : γ 1 = y := by
    apply flatClosedBallVal_injective n
    simpa [c, ContinuousAffineMap.coe_lineMap_eq] using hval_eq (right_mem_Icc.mpr zero_le_one)
  calc
    Manifold.riemannianEDist (𝓡∂ (n + 1)) x y
        ≤ Manifold.pathELength (𝓡∂ (n + 1)) γ 0 1 :=
      Manifold.riemannianEDist_le_pathELength hγ h0 h1 zero_le_one
    _ = Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n ∘ γ) 0 1 :=
      (pathELength_comp_flatClosedBallVal hγ).symm
    _ = Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) c 0 1 :=
      Manifold.pathELength_congr hval_eq
    _ = edist (flatClosedBallVal n x) (flatClosedBallVal n y) := by
      rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
      simp only [mfderivWithin_eq_fderivWithin, eNorm_tangentSpace_vectorSpace]
      exact lintegral_fderiv_lineMap_eq_edist

/-! ### Vanishing Scalar Curvature on `FlatClosedBall n` -/

/-- **Zero scalar curvature on `FlatClosedBall n`.** The scalar curvature of the Levi-Civita
connection on `FlatClosedBall n` vanishes identically everywhere, including on the boundary
sphere. -/
theorem scalarCurvature_flatClosedBall_eq_zero (n : ℕ) (x : FlatClosedBall n) :
    (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) (FlatClosedBall n)).scalarCurvature x =
      0 := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  rw [← (isLocalRiemannianIsometry_flatClosedBallVal n).scalarCurvature_map x]
  exact scalarCurvature_leviCivitaConnection_model_space (flatClosedBallVal n x)

/-- The bundled scalar curvature of `flatClosedBallMetric n` vanishes identically on the closed
unit ball. -/
theorem scalarCurvature_flatClosedBallMetric_eq_zero (n : ℕ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (flatClosedBallMetric n).scalarCurvature x = 0 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [flatClosedBallMetric, ContMDiffRiemannianMetric.scalarCurvature_pullback_of_isInvertible _
    contMDiff_subtypeVal_closedBall (isInvertible_mfderiv_subtypeVal_closedBall n) x,
    ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection _
      (by rw [ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]; rfl),
    scalarCurvature_leviCivitaConnection_model_space]

end TauCeti.Manifold

end
