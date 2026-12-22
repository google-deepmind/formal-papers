/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Instances.Sphere.IntUnitsAction
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Classification
import TauCeti.Geometry.Diffeomorphism.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Topology.Covering.Convex

/-!
# Constant-Curvature-`1` Round Riemannian Geometry on Real Projective Space `RPⁿ`

This module under standard Lean axioms equips `TauCeti.RealProjectiveSpace n` with its canonical
analytic manifold structure and descended constant-curvature-`1` round Riemannian metric
`roundMetric n` from `Sⁿ`, establishes that
`projWithMetric n : Sⁿ → TauCeti.WithMetric (roundMetric n)` is a Riemannian covering map (local
Riemannian isometry), computes sectional, Ricci, and scalar curvatures, proves the exact intrinsic
distance and diameter `π / 2` for `1 ≤ n`, verifies `RPⁿ ≄ Sⁿ` for `2 ≤ n`, and computes the total
Riemannian volume `(1 / 2) * TauCeti.roundSphereVolume n`.

## Main declarations

* `TauCeti.RealProjectiveSpace.instChartedSpace`,
  `TauCeti.RealProjectiveSpace.instIsManifold`,
  `TauCeti.RealProjectiveSpace.isLocalDiffeomorph_mk`:
  analytic manifold structure on `RPⁿ` and local diffeomorphism `Sⁿ → RPⁿ`.
* `TauCeti.RealProjectiveSpace.roundMetric`,
  `TauCeti.RealProjectiveSpace.roundMetric_inner_mfderiv`,
  `TauCeti.RealProjectiveSpace.projWithMetric`,
  `TauCeti.RealProjectiveSpace.projWithMetric_def`,
  `TauCeti.RealProjectiveSpace.ofWithMetric_projWithMetric`,
  `TauCeti.RealProjectiveSpace.surjective_projWithMetric`,
  `TauCeti.RealProjectiveSpace.isCoveringMap_projWithMetric`,
  `TauCeti.RealProjectiveSpace.isLocalDiffeomorph_projWithMetric`,
  `TauCeti.RealProjectiveSpace.isLocalRiemannianIsometry_projWithMetric`:
  constant-curvature-`1` round metric on `RPⁿ` and Riemannian covering projection `Sⁿ → RPⁿ`.
* `TauCeti.RealProjectiveSpace.hasConstantSectionalCurvature_roundMetric`,
  `TauCeti.RealProjectiveSpace.ricciTensor_roundMetric`,
  `TauCeti.RealProjectiveSpace.scalarCurvature_roundMetric`:
  sectional curvature `1`, Ricci tensor `(n - 1) g`, and scalar curvature `n (n - 1)`.
* `TauCeti.RealProjectiveSpace.riemannianEDist_projWithMetric_eq_min`,
  `TauCeti.RealProjectiveSpace.dist_roundMetric_le_half_pi`,
  `TauCeti.RealProjectiveSpace.exists_dist_roundMetric_eq_half_pi`,
  `TauCeti.RealProjectiveSpace.diam_roundMetric_eq_half_pi`:
  intrinsic distance formula and exact diameter `π / 2`.
* `TauCeti.RealProjectiveSpace.not_nonempty_homeomorph_sphere`,
  `TauCeti.RealProjectiveSpace.not_nonempty_homeomorph_withMetric_roundMetric_sphere`:
  topological non-homeomorphism obstruction `RPⁿ ≄ Sⁿ` for `n ≥ 2`.
* `TauCeti.RealProjectiveSpace.riemannianTotalVolume_roundMetric`,
  `TauCeti.RealProjectiveSpace.riemannianVolume_roundMetric_univ_real`:
  total Riemannian volume `(1 / 2) * TauCeti.roundSphereVolume n`.

## References

* G. Pacelli Bessa, Vicent Gimeno i Garcia, Vicente Palmer, *Concentration of mean exit times*,
  arXiv:2504.21599 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Real RealInnerProductSpace TauCeti Topology

namespace TauCeti.RealProjectiveSpace

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

section ManifoldAndMetric

/-- The smooth manifold charted space on `RealProjectiveSpace n`, pushed forward from `Sⁿ`. -/
instance instChartedSpace (n : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (RealProjectiveSpace n) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n))
    (MulAction.orbitRel.Quotient ℤˣ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))

/-- Real projective space `RPⁿ` is an analytic manifold of dimension `n`. -/
instance instIsManifold (n : ℕ) : IsManifold (𝓡 n) ω (RealProjectiveSpace n) :=
  inferInstanceAs (IsManifold (𝓡 n) ω
    (MulAction.orbitRel.Quotient ℤˣ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))

/-- The antipodal covering projection `Sⁿ → RPⁿ` is an analytic local diffeomorphism. -/
theorem isLocalDiffeomorph_mk (n : ℕ) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ω (mk n) := by
  rw [mk_def]
  exact TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓡 n) (G := ℤˣ)
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n := ω)

/-- The canonical constant-curvature-`1` round Riemannian metric on `RealProjectiveSpace n`,
descended from the round metric of `Sⁿ` along the antipodal quotient projection. -/
def roundMetric (n : ℕ) :
    Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : RealProjectiveSpace n ↦ TangentSpace (𝓡 n) x) :=
  have hinv (a : ℤˣ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (u v : TangentSpace (𝓡 n) x) :
      ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE (m := ∞)
          le_top).inner (a • x)
          (mfderiv (𝓡 n) (𝓡 n) (a • ·) x u) (mfderiv (𝓡 n) (𝓡 n) (a • ·) x v) =
        ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE (m := ∞)
          le_top).inner x u v := by
    simpa only [Bundle.ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner,
      ← TauCeti.inner_tangentSpace_sphere] using
      TauCeti.Sphere.inner_mfderiv_intUnits_smul (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
        a x u v
  ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE (m := ∞)
    le_top).quotient hinv

/-- Definitional characterization of `roundMetric` at `mk n x`. -/
@[simp]
theorem roundMetric_inner_mfderiv (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v w : TangentSpace (𝓡 n) x) :
    (roundMetric n).inner (mk n x)
        (mfderiv (𝓡 n) (𝓡 n) (mk n) x v) (mfderiv (𝓡 n) (𝓡 n) (mk n) x w) =
      inner ℝ v w := by
  rw [roundMetric, mk_def]
  exact (Bundle.ContMDiffRiemannianMetric.quotient_inner_mfderiv _ _ x v w).trans
    (by rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner,
      ← TauCeti.inner_tangentSpace_sphere])

/-- The antipodal covering projection `Sⁿ → TauCeti.WithMetric (roundMetric n)` into `RPⁿ` equipped
with its constant-curvature-`1` round metric. -/
def projWithMetric (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      TauCeti.WithMetric (roundMetric n) :=
  TauCeti.WithMetric.toWithMetric (roundMetric n) ∘ mk n

/-- Definitional unfolding of `projWithMetric`. -/
theorem projWithMetric_def (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    projWithMetric n x = TauCeti.WithMetric.toWithMetric (roundMetric n) (mk n x) :=
  rfl

@[simp]
theorem ofWithMetric_projWithMetric (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TauCeti.WithMetric.ofWithMetric (projWithMetric n x) = mk n x :=
  rfl

/-- `projWithMetric n` is surjective. -/
theorem surjective_projWithMetric (n : ℕ) : Surjective (projWithMetric n) := by
  rw [projWithMetric, ← TauCeti.WithMetric.coe_homeomorph_symm]
  exact (TauCeti.WithMetric.homeomorph (roundMetric n)).symm.surjective.comp (mk_surjective n)

@[simp]
theorem projWithMetric_neg (n : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    projWithMetric n (-x) = projWithMetric n x := by
  simp [projWithMetric_def]

@[simp]
theorem projWithMetric_eq_projWithMetric_iff (n : ℕ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    projWithMetric n x = projWithMetric n y ↔ x = y ∨ x = -y := by
  simp only [projWithMetric_def, TauCeti.WithMetric.toWithMetric.injEq, mk_eq_mk_iff]

/-- `projWithMetric n : Sⁿ → TauCeti.WithMetric (roundMetric n)` is a covering map. -/
theorem isCoveringMap_projWithMetric (n : ℕ) : IsCoveringMap (projWithMetric n) := by
  rw [projWithMetric, ← TauCeti.WithMetric.coe_homeomorph_symm]
  exact (isCoveringMap_mk n).homeomorph_comp (TauCeti.WithMetric.homeomorph (roundMetric n)).symm

/-- `projWithMetric n : Sⁿ → TauCeti.WithMetric (roundMetric n)` is an analytic local
diffeomorphism. -/
theorem isLocalDiffeomorph_projWithMetric (n : ℕ) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ω (projWithMetric n) := by
  intro x
  rw [projWithMetric, ← TauCeti.WithMetric.coe_diffeomorph_symm (g := roundMetric n) ω]
  exact IsLocalDiffeomorphAt.comp (K := 𝓡 n) (P := TauCeti.WithMetric (roundMetric n))
    (isLocalDiffeomorph_mk n x)
    ((TauCeti.WithMetric.diffeomorph (roundMetric n) ω).symm.isLocalDiffeomorph (mk n x))

/-- `projWithMetric n : Sⁿ → TauCeti.WithMetric (roundMetric n)` is a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_projWithMetric (n : ℕ) :
    TauCeti.IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (projWithMetric n) := by
  have hloc := isLocalDiffeomorph_projWithMetric n
  refine
    { contMDiff := hloc.contMDiff.of_le le_top
      isInvertible_mfderiv := fun x ↦ hloc.isInvertible_mfderiv (by simp) x
      inner_mfderiv := fun x v w ↦ ?_ }
  rw [TauCeti.WithMetric.inner_def]
  have hm := (isLocalDiffeomorph_mk n x).mdifferentiableAt (by simp)
  have hw := (TauCeti.WithMetric.contMDiff_toWithMetric (g := roundMetric n)).mdifferentiable
    one_ne_zero (mk n x)
  have hmf (u : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 n) TauCeti.WithMetric.ofWithMetric (projWithMetric n x)
          (mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) x u) =
        mfderiv (𝓡 n) (𝓡 n) (mk n) x u := by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    exact (DFunLike.congr_fun (mfderiv_comp x hw hm) u).trans
      (TauCeti.WithMetric.mfderiv_toWithMetric_apply (mk n x) _)
  rw [hmf v, hmf w]
  exact roundMetric_inner_mfderiv n x v w

/-- `TauCeti.WithMetric (roundMetric n)` has constant sectional curvature `1`. -/
theorem hasConstantSectionalCurvature_roundMetric (n : ℕ) :
    (leviCivitaConnection (𝓡 n) (TauCeti.WithMetric (roundMetric n))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 n)) 1 := by
  have hloc := isLocalRiemannianIsometry_projWithMetric n
  rw [CovariantDerivative.hasConstantSectionalCurvature_iff]
  intro y
  obtain ⟨x, rfl⟩ := surjective_projWithMetric n y
  rw [CovariantDerivative.hasSectionalCurvatureAt_iff]
  intro u' v' huv'
  obtain ⟨e, he⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv x
  obtain ⟨u, rfl⟩ := e.surjective u'
  obtain ⟨v, rfl⟩ := e.surjective v'
  have huv : LinearIndependent ℝ ![u, v] := by
    have hcomp : e.toLinearMap ∘ ![u, v] = ![e u, e v] := by ext i; fin_cases i <;> simp
    rw [← e.toLinearEquiv.toLinearMap.linearIndependent_iff (LinearEquiv.ker e.toLinearEquiv),
      hcomp]
    exact huv'
  rw [he, he, hloc.sectionalCurvature_mfderiv]
  exact ((TauCeti.hasConstantSectionalCurvature_sphere
    (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).hasSectionalCurvatureAt x).sectionalCurvature_eq
    u v huv

/-- The Ricci tensor of `TauCeti.WithMetric (roundMetric n)` is `(n - 1) g`. -/
theorem ricciTensor_roundMetric (n : ℕ) (y : TauCeti.WithMetric (roundMetric n))
    (u' v' : TangentSpace (𝓡 n) y) :
    (leviCivitaConnection (𝓡 n) (TauCeti.WithMetric (roundMetric n))).ricciTensor y u' v' =
      ((n : ℝ) - 1) * inner ℝ u' v' := by
  have hloc := isLocalRiemannianIsometry_projWithMetric n
  obtain ⟨x, rfl⟩ := surjective_projWithMetric n y
  obtain ⟨e, he⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv x
  obtain ⟨u, rfl⟩ := e.surjective u'
  obtain ⟨v, rfl⟩ := e.surjective v'
  rw [he, he, hloc.ricciTensor_mfderiv,
    TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) x u v,
    hloc.inner_mfderiv]

/-- The scalar curvature of `TauCeti.WithMetric (roundMetric n)` is `n (n - 1)`. -/
theorem scalarCurvature_roundMetric (n : ℕ) (y : TauCeti.WithMetric (roundMetric n)) :
    (leviCivitaConnection (𝓡 n) (TauCeti.WithMetric (roundMetric n))).scalarCurvature y =
      (n : ℝ) * ((n : ℝ) - 1) := by
  have hloc := isLocalRiemannianIsometry_projWithMetric n
  obtain ⟨x, rfl⟩ := surjective_projWithMetric n y
  rw [hloc.scalarCurvature_map,
    TauCeti.scalarCurvature_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) x]

end ManifoldAndMetric

section IntrinsicDistance

/-- On `RPⁿ` with `roundMetric n`, the Riemannian extended distance between `[x]` and `[y]` is
`min (d_{Sⁿ}(x, y)) (d_{Sⁿ}(x, -y))`. -/
theorem riemannianEDist_projWithMetric_eq_min {n : ℕ}
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Manifold.riemannianEDist (𝓡 n) (projWithMetric n x) (projWithMetric n y) =
      min (Manifold.riemannianEDist (𝓡 n) x y) (Manifold.riemannianEDist (𝓡 n) x (-y)) := by
  have hloc := isLocalRiemannianIsometry_projWithMetric n
  have hlen_proj (γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1)) :
      Manifold.pathELength (𝓡 n) (projWithMetric n ∘ γ) 0 1 =
        Manifold.pathELength (𝓡 n) γ 0 1 := by
    rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
      Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hcomp := mfderivWithin_comp t (hloc.mdifferentiableAt (γ t))
      ((hγ.mdifferentiableOn one_ne_zero) t ht) (mapsTo_univ _ _)
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
    rw [hcomp, ContinuousLinearMap.comp_apply, mfderivWithin_univ, ← ofReal_norm, ← ofReal_norm,
      norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hloc.inner_mfderiv]
  have hle_pt (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      Manifold.riemannianEDist (𝓡 n) (projWithMetric n x) (projWithMetric n z) ≤
        Manifold.riemannianEDist (𝓡 n) x z := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨r, hr1, hr2⟩ := exists_between hlt
    obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr1
    have hγ' : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (projWithMetric n ∘ γ) (Icc 0 1) :=
      (hloc.contMDiff.of_le (by simp)).comp_contMDiffOn hγ
    have hbound := (Manifold.riemannianEDist_le_pathELength (I := 𝓡 n)
      hγ' (congrArg (projWithMetric n) h0) (congrArg (projWithMetric n) h1) zero_le_one).trans_lt
      ((hlen_proj γ hγ).symm ▸ hlen)
    exact lt_irrefl _ (hbound.trans hr2)
  refine le_antisymm (le_min (hle_pt y) (by simpa [projWithMetric_neg] using hle_pt (-y))) ?_
  refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  have hcont_sub : Continuous (fun t : Icc (0 : ℝ) 1 ↦ γ t.val) :=
    hγ.continuousOn.comp_continuous continuous_subtypeVal fun t ↦ t.property
  have hex := (isCoveringMap_projWithMetric n).existsUnique_continuousMap_lifts_of_convex
    (convex_Icc (0 : ℝ) 1) ⟨fun t ↦ γ t.val, hcont_sub⟩
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ x (by simpa using h0.symm)
  obtain ⟨F, ⟨hF0, hFp⟩, _⟩ := hex
  let gammaLift : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun t ↦ F (Set.projIcc 0 1 zero_le_one t)
  have hcont_lift : Continuous gammaLift := F.continuous.comp continuous_projIcc
  have hproj_eq : EqOn (projWithMetric n ∘ gammaLift) γ (Icc 0 1) := fun t ht ↦ by
    simpa [gammaLift, Set.projIcc_of_mem zero_le_one ht] using congrFun hFp ⟨t, ht⟩
  have h0_lift : gammaLift 0 = x := by
    simpa [gammaLift, Set.projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)] using hF0
  have hcmd_lift : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 gammaLift (Icc 0 1) := by
    intro t₀ ht₀
    have hloc_t := isLocalDiffeomorph_projWithMetric n (gammaLift t₀)
    have htgt_mem : gammaLift t₀ ∈ hloc_t.localInverse.target := hloc_t.localInverse_mem_target
    have hnhds2 : ∀ᶠ t in 𝓝[Icc 0 1] t₀, gammaLift t ∈ hloc_t.localInverse.target :=
      (hcont_lift.continuousWithinAt).preimage_mem_nhdsWithin
        (hloc_t.localInverse.open_target.mem_nhds htgt_mem)
    have hev : gammaLift =ᶠ[𝓝[Icc 0 1] t₀] hloc_t.localInverse ∘ γ := by
      filter_upwards [self_mem_nhdsWithin, hnhds2] with t ht_icc ht_tgt
      have h1t : hloc_t.localInverse (projWithMetric n (gammaLift t)) = gammaLift t :=
        hloc_t.localInverse_left_inv ht_tgt
      change gammaLift t = hloc_t.localInverse (γ t)
      rw [← hproj_eq ht_icc, Function.comp_apply, h1t]
    have hinv_cmd : ContMDiffAt (𝓡 n) (𝓡 n) 1 hloc_t.localInverse (γ t₀) := by
      rw [← (hproj_eq ht₀ : projWithMetric n (gammaLift t₀) = γ t₀)]
      exact hloc_t.contMDiffAt_localInverse.of_le le_top
    refine (hinv_cmd.comp_contMDiffWithinAt t₀ (hγ t₀ ht₀)).congr_of_eventuallyEq hev ?_
    dsimp only [Function.comp_apply]
    rw [← (hproj_eq ht₀ : projWithMetric n (gammaLift t₀) = γ t₀)]
    exact (hloc_t.localInverse_left_inv htgt_mem).symm
  have hlen_eq : Manifold.pathELength (𝓡 n) gammaLift 0 1 = Manifold.pathELength (𝓡 n) γ 0 1 := by
    rw [← hlen_proj gammaLift hcmd_lift, Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
      Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hcast : ∀ (y₁ y₂ : TauCeti.WithMetric (roundMetric n)) (hy : y₁ = y₂)
        (v : TangentSpace (𝓡 n) y₁),
        ‖((tangentSpaceCast (𝓡 n) y₁ y₂ :
          TangentSpace (𝓡 n) y₁ →L[ℝ] TangentSpace (𝓡 n) y₂)) v‖ₑ = ‖v‖ₑ := by
      rintro y₁ _ rfl v; rfl
    rw [mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
      (fun r hr ↦ (hproj_eq hr).symm) ht]
    exact (hcast _ _ (hproj_eq ht) _).symm
  have h1_lift : gammaLift 1 = y ∨ gammaLift 1 = -y := by
    rw [← projWithMetric_eq_projWithMetric_iff n (gammaLift 1) y]
    exact (hproj_eq (right_mem_Icc.mpr zero_le_one)).trans h1
  rw [← hlen_eq]
  rcases h1_lift with h1y | h1ny
  · exact (min_le_left _ _).trans
      (Manifold.riemannianEDist_le_pathELength hcmd_lift h0_lift h1y zero_le_one)
  · exact (min_le_right _ _).trans
      (Manifold.riemannianEDist_le_pathELength hcmd_lift h0_lift h1ny zero_le_one)

/-- On `RPⁿ` (`1 ≤ n`) with `roundMetric n`, every pair of points has distance at most `π / 2`. -/
theorem dist_roundMetric_le_half_pi {n : ℕ} (hn : 1 ≤ n)
    (p q : TauCeti.WithMetric (roundMetric n)) :
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) (TauCeti.WithMetric (roundMetric n))
    @dist _ ms.toDist p q ≤ Real.pi / 2 := by
  intro ms
  obtain ⟨x, rfl⟩ := surjective_projWithMetric n p
  obtain ⟨y, rfl⟩ := surjective_projWithMetric n q
  have hed : Manifold.riemannianEDist (𝓡 n) (projWithMetric n x) (projWithMetric n y) ≤
      ENNReal.ofReal (Real.pi / 2) := by
    rw [riemannianEDist_projWithMetric_eq_min,
      TauCeti.Manifold.riemannianEDist_sphere_eq_arccos hn,
      TauCeti.Manifold.riemannianEDist_sphere_eq_arccos hn]
    by_cases hnn : 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin (n + 1))),
        (y : EuclideanSpace ℝ (Fin (n + 1)))⟫
    · exact (min_le_left _ _).trans (ENNReal.ofReal_le_ofReal (Real.arccos_le_pi_div_two.mpr hnn))
    · have hnn' : 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin (n + 1))),
          ((-y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
            EuclideanSpace ℝ (Fin (n + 1)))⟫ := by
        change 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin (n + 1))),
          -(y : EuclideanSpace ℝ (Fin (n + 1)))⟫
        rw [inner_neg_right]; linarith
      exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal (Real.arccos_le_pi_div_two.mpr hnn'))
  have h := congrArg ENNReal.toReal
    (@edist_dist _ ms.toPseudoMetricSpace (projWithMetric n x) (projWithMetric n y))
  rw [ENNReal.toReal_ofReal (@dist_nonneg _ ms.toPseudoMetricSpace _ _)] at h
  change (Manifold.riemannianEDist (𝓡 n) (projWithMetric n x) (projWithMetric n y)).toReal = _ at h
  rw [← h]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hed

/-- On `RPⁿ` (`1 ≤ n`) with `roundMetric n`, orthogonal unit vectors realize `dist p q = π / 2`. -/
theorem exists_dist_roundMetric_eq_half_pi {n : ℕ} (hn : 1 ≤ n) :
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) (TauCeti.WithMetric (roundMetric n))
    ∃ p q : TauCeti.WithMetric (roundMetric n), @dist _ ms.toDist p q = Real.pi / 2 := by
  intro ms
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  let x : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single i₀ 1, mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 i₀)⟩
  let y : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single i₁ 1, mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 i₁)⟩
  have hxy : ⟪(x : E), (y : E)⟫ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).2 (by simp [i₀, i₁])
  refine ⟨projWithMetric n x, projWithMetric n y, ?_⟩
  have h := @edist_dist _ ms.toPseudoMetricSpace (projWithMetric n x) (projWithMetric n y)
  change Manifold.riemannianEDist (𝓡 n) (projWithMetric n x) (projWithMetric n y) = _ at h
  rw [riemannianEDist_projWithMetric_eq_min,
    TauCeti.Manifold.riemannianEDist_sphere_eq_arccos hn,
    TauCeti.Manifold.riemannianEDist_sphere_eq_arccos hn] at h
  have hcoe : ((-y : Metric.sphere (0 : E) 1) : E) = -(y : E) := rfl
  rw [hcoe, inner_neg_right, hxy, neg_zero, Real.arccos_zero, min_self] at h
  have hfin := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (@dist_nonneg _ ms.toPseudoMetricSpace _ _)] at hfin
  exact hfin.symm

/-- On `RPⁿ` (`1 ≤ n`) with `roundMetric n`, the diameter is `π / 2`. -/
theorem diam_roundMetric_eq_half_pi {n : ℕ} (hn : 1 ≤ n) :
    @Metric.diam (TauCeti.WithMetric (roundMetric n))
      (TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n)
        (TauCeti.WithMetric (roundMetric n))).toPseudoMetricSpace Set.univ = Real.pi / 2 := by
  let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) (TauCeti.WithMetric (roundMetric n))
  obtain ⟨p, q, hpq⟩ := exists_dist_roundMetric_eq_half_pi hn
  refine le_antisymm ?_ ?_
  · exact @Metric.diam_le_of_forall_dist_le _ Set.univ ms.toPseudoMetricSpace (Real.pi / 2)
      (by positivity) fun a _ b _ ↦ dist_roundMetric_le_half_pi hn a b
  · rw [← hpq]
    let _ := ms.toPseudoMetricSpace
    exact Metric.dist_le_diam_of_mem
      (@isCompact_univ _ ms.toUniformSpace.toTopologicalSpace _).isBounded
      (mem_univ p) (mem_univ q)

end IntrinsicDistance

section TopologyObstruction

/-- For `2 ≤ n`, `RPⁿ` is not homeomorphic to `Sⁿ`. -/
theorem not_nonempty_homeomorph_sphere {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty (RealProjectiveSpace n ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  rintro ⟨e⟩
  have hrank : 2 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 2 < n + 1)
  have := TauCeti.simplyConnectedSpace_sphere hrank 0 zero_le_one
  exact not_simplyConnectedSpace n hn e.toHomotopyEquiv.simplyConnectedSpace

/-- For `2 ≤ n`, `TauCeti.WithMetric (roundMetric n)` is not homeomorphic to `Sⁿ`. -/
theorem not_nonempty_homeomorph_withMetric_roundMetric_sphere {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty (TauCeti.WithMetric (roundMetric n) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  rintro ⟨e⟩
  exact not_nonempty_homeomorph_sphere hn
    ⟨(TauCeti.WithMetric.homeomorph (roundMetric n)).symm.trans e⟩

end TopologyObstruction

section VolumeOfProjectiveSpace

private lemma riemannianVolume_sphere_equator_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TauCeti.riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      {x | ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), (e₀ : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 0} =
      0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  let E0 : Set S := {x : S | ⟪(x : E), (e₀ : E)⟫ = 0}
  have hE0_sphereDist : E0 = {x : S | TauCeti.sphereDist x e₀ = Real.pi / 2} := by
    ext x
    simp only [E0, mem_ofPred_eq, TauCeti.sphereDist_def]
    refine ⟨fun hx ↦ by rw [hx, Real.arccos_zero], fun hx ↦ ?_⟩
    have hcos := congrArg Real.cos hx
    have habs : |⟪(x : E), (e₀ : E)⟫| ≤ 1 := by
      simpa [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp e₀.property] using
        abs_real_inner_le_norm (x : E) (e₀ : E)
    rwa [Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2, Real.cos_pi_div_two] at hcos
  have hcd : Continuous (fun x : S ↦ TauCeti.sphereDist x e₀) := by
    simp_rw [TauCeti.sphereDist_def]
    exact Real.continuous_arccos.comp
      ((continuous_subtypeVal (X := E) (p := (· ∈ S))).inner (continuous_const (y := (e₀ : E))))
  have hnull : (volume.restrict (Ioo (0 : ℝ) Real.pi)) {Real.pi / 2} = 0 := by simp
  change TauCeti.riemannianVolume (𝓡 n) S E0 = 0
  rw [hE0_sphereDist, show {x : S | TauCeti.sphereDist x e₀ = Real.pi / 2} =
      (fun x : S ↦ TauCeti.sphereDist x e₀) ⁻¹' {Real.pi / 2} from rfl,
    ← Measure.map_apply hcd.measurable (measurableSet_singleton _),
    TauCeti.map_sphereDist_riemannianVolume hn e₀, smul_apply, smul_eq_mul,
    withDensity_apply _ (measurableSet_singleton _), setLIntegral_measure_zero _ _ hnull,
    mul_zero]

private lemma two_mul_riemannianVolume_sphere_upperHemisphere {n : ℕ} (hn : 1 ≤ n) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let S := Metric.sphere (0 : E) 1
    (2 : ℝ≥0∞) * TauCeti.riemannianVolume (𝓡 n) S {x : S | 0 < (x : E) 0} =
      TauCeti.riemannianVolume (𝓡 n) S univ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  let e₀ : S := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0)⟩
  let Upos : Set S := {x : S | 0 < (x : E) 0}
  let Uneg : Set S := {x : S | (x : E) 0 < 0}
  let E0 : Set S := {x : S | (x : E) 0 = 0}
  have hcont0 : Continuous (fun x : S ↦ (x : E) 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_subtypeVal
  have hUpos_open : IsOpen Upos := isOpen_lt continuous_const hcont0
  have hE0_closed : IsClosed E0 := isClosed_eq hcont0 continuous_const
  have hE0_eq : E0 = {x : S | ⟪(x : E), (e₀ : E)⟫ = 0} := by
    ext x
    have hinner : ⟪(x : E), (e₀ : E)⟫ = (x : E) 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single 0]
      · simp [e₀]
      · intro j _ hj; simp [e₀, hj]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    simp only [E0, mem_ofPred_eq, hinner]
  have hμS_E0 : TauCeti.riemannianVolume (𝓡 n) S E0 = 0 := by
    rw [hE0_eq]; exact riemannianVolume_sphere_equator_eq_zero hn e₀
  have hmp := TauCeti.measurePreserving_unitSphereEquiv_riemannianVolume (n := n)
    (LinearIsometryEquiv.neg ℝ (E := E))
  have hpre : (LinearIsometryEquiv.unitSphereEquiv
      (LinearIsometryEquiv.neg ℝ (E := E))) ⁻¹' Upos = Uneg := by
    ext x
    have h0 : ((LinearIsometryEquiv.unitSphereEquiv
        (LinearIsometryEquiv.neg ℝ (E := E)) x : E) 0) = -((x : E) 0) := by
      simp; rfl
    change 0 < ((LinearIsometryEquiv.unitSphereEquiv
        (LinearIsometryEquiv.neg ℝ (E := E)) x : E) 0) ↔ (x : E) 0 < 0
    rw [h0]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hUeq : TauCeti.riemannianVolume (𝓡 n) S Upos = TauCeti.riemannianVolume (𝓡 n) S Uneg := by
    rw [← hpre, hmp.measure_preimage hUpos_open.measurableSet.nullMeasurableSet]
  have hunion : Upos ∪ Uneg ∪ E0 = univ := by
    ext x
    simp only [Upos, Uneg, E0, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    rcases lt_trichotomy ((x : E) 0) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hd1 : Disjoint Upos Uneg := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [Upos, Uneg, mem_ofPred_eq] at h1 h2; linarith
  have hd2 : Disjoint (Upos ∪ Uneg) E0 := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases h1 with h1 | h1 <;> simp only [Upos, Uneg, E0, mem_ofPred_eq] at h1 h2 <;> linarith
  change (2 : ℝ≥0∞) * TauCeti.riemannianVolume (𝓡 n) S Upos =
    TauCeti.riemannianVolume (𝓡 n) S univ
  rw [← hunion, measure_union hd2 hE0_closed.measurableSet, hμS_E0, add_zero,
    measure_union hd1 (isOpen_lt hcont0 continuous_const).measurableSet, ← hUeq, two_mul]

private lemma riemannianVolume_projWithMetric_equator_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let S := Metric.sphere (0 : E) 1
    let E0 : Set S := {x : S | (x : E) 0 = 0}
    TauCeti.riemannianVolume (𝓡 n) (TauCeti.WithMetric (roundMetric n))
      (projWithMetric n '' E0) = 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  let RP := TauCeti.WithMetric (roundMetric n)
  let pproj := projWithMetric n
  let μS := TauCeti.riemannianVolume (𝓡 n) S
  let μR := TauCeti.riemannianVolume (𝓡 n) RP
  let hloc := isLocalRiemannianIsometry_projWithMetric n
  let e₀ : S := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0)⟩
  let E0 : Set S := {x : S | (x : E) 0 = 0}
  have hcont0 : Continuous (fun x : S ↦ (x : E) 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_subtypeVal
  have hE0_closed : IsClosed E0 := isClosed_eq hcont0 continuous_const
  have hμS_E0 : μS E0 = 0 := by
    have hE0_eq : E0 = {x : S | ⟪(x : E), (e₀ : E)⟫ = 0} := by
      ext x
      have hinner : ⟪(x : E), (e₀ : E)⟫ = (x : E) 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single 0]
        · simp [e₀]
        · intro j _ hj; simp [e₀, hj]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      simp only [E0, mem_ofPred_eq, hinner]
    rw [hE0_eq]; exact riemannianVolume_sphere_equator_eq_zero hn e₀
  have hrad : ∀ z : S, ∃ r > 0, Metric.closedBall z r ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) z).source ∩ Metric.ball z (1 / 2) ∩
        pproj ⁻¹' (chartAt (EuclideanSpace ℝ (Fin n)) (pproj z)).source := fun z ↦ by
    refine Metric.nhds_basis_closedBall.mem_iff.mp ?_
    exact Filter.inter_mem
      (Filter.inter_mem
        (IsOpen.mem_nhds (chartAt (EuclideanSpace ℝ (Fin n)) z).open_source
          (mem_chart_source _ z))
        (Metric.ball_mem_nhds z (by norm_num)))
      ((isCoveringMap_projWithMetric n).continuous.continuousAt.preimage_mem_nhds
        (IsOpen.mem_nhds (chartAt (EuclideanSpace ℝ (Fin n)) (pproj z)).open_source
          (mem_chart_source _ (pproj z))))
  choose r hr_pos hr_sub using hrad
  obtain ⟨t, hcover⟩ := hE0_closed.isCompact.elim_finite_subcover
    (fun z ↦ Metric.ball z (r z)) (fun _ ↦ Metric.isOpen_ball)
    fun z _ ↦ mem_iUnion.2 ⟨z, Metric.mem_ball_self (hr_pos z)⟩
  have himg : pproj '' E0 ⊆ ⋃ z ∈ t, pproj '' (E0 ∩ Metric.closedBall z (r z)) := by
    rintro y ⟨x, hxE, rfl⟩
    obtain ⟨z, hzt, hzB⟩ := mem_iUnion₂.1 (hcover hxE)
    exact mem_iUnion₂.2 ⟨z, hzt, x, ⟨hxE, Metric.ball_subset_closedBall hzB⟩, rfl⟩
  refine measure_mono_null himg ((measure_biUnion_null_iff t.countable_toSet).2 fun z _ ↦ ?_)
  let C : Set S := E0 ∩ Metric.closedBall z (r z)
  have hC_meas : MeasurableSet C :=
    hE0_closed.measurableSet.inter isClosed_closedBall.measurableSet
  have hC_inj : InjOn pproj C := fun a (ha : a ∈ C) b (hb : b ∈ C) hab ↦ by
    rcases (projWithMetric_eq_projWithMetric_iff n a b).1 hab with rfl | hneg
    · rfl
    · exfalso
      have hda : dist a z < 1 / 2 := (hr_sub z ha.2).1.2
      have hdb : dist b z < 1 / 2 := (hr_sub z hb.2).1.2
      rw [dist_comm] at hdb
      have h1 : dist a b < 1 := (dist_triangle a z b).trans_lt (by linarith)
      have h2 : dist a b = 2 := by
        rw [hneg, Subtype.dist_eq, dist_eq_norm]
        have hsub : ((-b : S) : E) - (b : E) = (-2 : ℝ) • (b : E) := by
          change -(b : E) - (b : E) = _; rw [neg_smul, two_smul]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), mem_sphere_zero_iff_norm.mp b.property, mul_one]
      linarith
  have hchart_eq :=
    TauCeti.chartRiemannianVolume_image_of_inner_mfderiv (I := 𝓡 n) (I' := 𝓡 n)
      (α := z) (β := pproj z) hC_meas hC_inj
      (fun a (ha : a ∈ C) ↦ (hr_sub z ha.2).1.1) (fun a (ha : a ∈ C) ↦ (hr_sub z ha.2).2)
      (fun a _ ↦ hloc.inner_mfderiv a) rfl
  change μR (pproj '' C) = 0
  rw [TauCeti.riemannianVolume_apply_of_subset (I := 𝓡 n) (α := pproj z)
      (image_subset_iff.2 fun a (ha : a ∈ C) ↦ (hr_sub z ha.2).2),
    hchart_eq, ← TauCeti.riemannianVolume_apply_of_subset (I := 𝓡 n) (α := z)
      (fun a (ha : a ∈ C) ↦ (hr_sub z ha.2).1.1)]
  exact measure_mono_null inter_subset_left hμS_E0

private lemma riemannianVolume_projWithMetric_open_eq {n : ℕ} :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let S := Metric.sphere (0 : E) 1
    let Upos : Set S := {x : S | 0 < (x : E) 0}
    TauCeti.riemannianVolume (𝓡 n) (TauCeti.WithMetric (roundMetric n))
      (projWithMetric n '' Upos) =
      TauCeti.riemannianVolume (𝓡 n) S Upos := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  let RP := TauCeti.WithMetric (roundMetric n)
  let pproj := projWithMetric n
  let μS := TauCeti.riemannianVolume (𝓡 n) S
  let μR := TauCeti.riemannianVolume (𝓡 n) RP
  let hloc := isLocalRiemannianIsometry_projWithMetric n
  let e₀ : S := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0)⟩
  let Upos : Set S := {x : S | 0 < (x : E) 0}
  let V : Set RP := pproj '' Upos
  have hcont0 : Continuous (fun x : S ↦ (x : E) 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_subtypeVal
  have hUpos_open : IsOpen Upos := isOpen_lt continuous_const hcont0
  have hUpos_chart : Upos ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) e₀).source := by
    intro x hx
    change x ∈ (stereographic' n (-e₀)).source
    rw [stereographic'_source, mem_compl_singleton_iff]
    intro hxe
    have hne : (x : E) 0 = ((-e₀ : S) : E) 0 := congrArg (fun p : S ↦ (p : E) 0) hxe
    have hneg0 : ((-e₀ : S) : E) 0 = -(e₀ : E) 0 := rfl
    change 0 < (x : E) 0 at hx
    rw [hneg0, show (e₀ : E) 0 = 1 by simp [e₀]] at hne
    linarith
  have hUpos_inj : InjOn pproj Upos := by
    intro x hx y hy hxy
    rcases (projWithMetric_eq_projWithMetric_iff n x y).1 hxy with rfl | hneg
    · rfl
    · rw [hneg] at hx; change 0 < -(y : E) 0 at hx; change 0 < (y : E) 0 at hy; linarith
  have hV_open : IsOpen V := by
    rw [show V = (TauCeti.WithMetric.homeomorph (roundMetric n)).symm '' (mk n '' Upos) by
      ext; simp [V, pproj, projWithMetric]]
    exact (TauCeti.WithMetric.homeomorph (roundMetric n)).symm.isOpenMap _
      (isOpenMap_mk n _ hUpos_open)
  obtain ⟨tR, hcovR⟩ := isCompact_univ.elim_finite_subcover
    (fun β : RP ↦ (chartAt (EuclideanSpace ℝ (Fin n)) β).source)
    (fun β ↦ (chartAt _ β).open_source)
    fun β _ ↦ mem_iUnion.2 ⟨β, mem_chart_source _ β⟩
  let βs : Fin tR.card → RP := fun i ↦ (tR.equivFin.symm i : RP)
  let D : Fin tR.card → Set RP := fun i ↦
    (V ∩ (chartAt (EuclideanSpace ℝ (Fin n)) (βs i)).source) \
      (⋃ j : Fin tR.card, ⋃ (_ : j < i),
        (chartAt (EuclideanSpace ℝ (Fin n)) (βs j)).source)
  have hD_meas : ∀ i, MeasurableSet (D i) := fun i ↦
    (hV_open.measurableSet.inter (chartAt _ (βs i)).open_source.measurableSet).diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
        (chartAt _ (βs j)).open_source.measurableSet)
  have hD_disj : Pairwise (Disjoint on D) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact Set.disjoint_left.mpr fun y hyi hyj ↦ hyj.2 (mem_iUnion₂.2 ⟨i, hlt, hyi.1.2⟩)
  have hD_union : ⋃ i, D i = V := by
    ext y
    refine ⟨fun hy ↦ let ⟨_, hi⟩ := mem_iUnion.1 hy; hi.1.1, fun hy ↦ ?_⟩
    have hyU : ∃ i : Fin tR.card, y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (βs i)).source := by
      obtain ⟨β, hβt, hβy⟩ := mem_iUnion₂.1 (hcovR (mem_univ y))
      exact ⟨tR.equivFin ⟨β, hβt⟩, by simpa [βs] using hβy⟩
    classical
    let p : Fin tR.card → Prop := fun i ↦ y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (βs i)).source
    refine mem_iUnion.2 ⟨Fin.find p hyU, ⟨hy, Fin.find_spec (p := p) hyU⟩, fun hyb ↦ ?_⟩
    obtain ⟨j, hjlt, hjy⟩ := mem_iUnion₂.1 hyb
    exact absurd (Fin.find_min hyU hjlt) (not_not.2 hjy)
  let A : Fin tR.card → Set S := fun i ↦ Upos ∩ pproj ⁻¹' (D i)
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    hUpos_open.measurableSet.inter ((hD_meas i).preimage
      (isCoveringMap_projWithMetric n).continuous.measurable)
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦
    (hD_disj hij).preimage pproj |>.mono inter_subset_right inter_subset_right
  have hA_union : ⋃ i, A i = Upos := by
    rw [← inter_iUnion, ← preimage_iUnion, hD_union]
    exact inter_eq_left.2 fun x hx ↦ ⟨x, hx, rfl⟩
  have hA_img : ∀ i, pproj '' (A i) = D i := fun i ↦ by
    rw [image_inter_preimage]
    refine inter_eq_right.2 fun y hy ↦ ?_
    have hyV : y ∈ V := hD_union ▸ mem_iUnion.2 ⟨i, hy⟩
    exact hyV
  have hstep (i : Fin tR.card) : μR (D i) = μS (A i) := by
    rw [TauCeti.riemannianVolume_apply_of_subset (I := 𝓡 n) (α := βs i) (s := D i)
        (fun _ hy ↦ hy.1.2),
      ← hA_img i,
      TauCeti.chartRiemannianVolume_image_of_inner_mfderiv (I := 𝓡 n) (I' := 𝓡 n)
        (α := e₀) (β := βs i) (hA_meas i)
        (hUpos_inj.mono inter_subset_left) (inter_subset_left.trans hUpos_chart)
        (fun x hx ↦ (mem_preimage.1 hx.2).1.2)
        (fun x _ ↦ hloc.inner_mfderiv x) rfl,
      ← TauCeti.riemannianVolume_apply_of_subset (I := 𝓡 n) (α := e₀) (s := A i)
        (inter_subset_left.trans hUpos_chart)]
  change μR V = μS Upos
  rw [← hD_union, measure_iUnion hD_disj hD_meas, ← hA_union, measure_iUnion hA_disj hA_meas]
  exact tsum_congr hstep

/-- For `1 ≤ n`, the total Riemannian volume of `RPⁿ` with `roundMetric n` equals
`(1 / 2) * TauCeti.roundSphereVolume n`. -/
theorem riemannianTotalVolume_roundMetric {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.riemannianTotalVolume (𝓡 n) (TauCeti.WithMetric (roundMetric n)) =
      (1 / 2 : ℝ) * TauCeti.roundSphereVolume n := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  let Upos : Set S := {x : S | 0 < (x : E) 0}
  let E0 : Set S := {x : S | (x : E) 0 = 0}
  let V : Set (TauCeti.WithMetric (roundMetric n)) := projWithMetric n '' Upos
  have hUpos_open : IsOpen Upos :=
    isOpen_lt continuous_const ((EuclideanSpace.proj 0).continuous.comp continuous_subtypeVal)
  have hV_open : IsOpen V := by
    rw [show V = (TauCeti.WithMetric.homeomorph (roundMetric n)).symm '' (mk n '' Upos) by
      ext; simp [V, projWithMetric]]
    exact (TauCeti.WithMetric.homeomorph (roundMetric n)).symm.isOpenMap _
      (isOpenMap_mk n _ hUpos_open)
  have hVc : Vᶜ ⊆ projWithMetric n '' E0 := by
    intro y hy
    obtain ⟨x, rfl⟩ := surjective_projWithMetric n y
    rcases lt_trichotomy ((x : E) 0) 0 with hx | hx | hx
    · refine absurd ⟨-x, ?_, projWithMetric_neg n x⟩ hy
      change 0 < -(x : E) 0; linarith
    · exact ⟨x, hx, rfl⟩
    · exact absurd ⟨x, hx, rfl⟩ hy
  have hμR_univ :
      TauCeti.riemannianVolume (𝓡 n) (TauCeti.WithMetric (roundMetric n)) univ =
        TauCeti.riemannianVolume (𝓡 n) S Upos := by
    rw [← union_compl_self V, measure_union disjoint_compl_right hV_open.measurableSet.compl,
      measure_mono_null hVc (riemannianVolume_projWithMetric_equator_eq_zero hn),
      add_zero, riemannianVolume_projWithMetric_open_eq]
  have h2R : (2 : ℝ≥0∞) *
      TauCeti.riemannianVolume (𝓡 n) (TauCeti.WithMetric (roundMetric n)) univ =
      TauCeti.riemannianVolume (𝓡 n) S univ := by
    rw [hμR_univ]
    exact two_mul_riemannianVolume_sphere_upperHemisphere hn
  have hreal : (2 : ℝ) * TauCeti.riemannianTotalVolume (𝓡 n) (TauCeti.WithMetric (roundMetric n)) =
      TauCeti.riemannianTotalVolume (𝓡 n) S := by
    have h2R' := congrArg ENNReal.toReal h2R
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← TauCeti.ofReal_riemannianTotalVolume,
      ← TauCeti.ofReal_riemannianTotalVolume,
      ENNReal.toReal_ofReal TauCeti.riemannianTotalVolume_nonneg,
      ENNReal.toReal_ofReal TauCeti.riemannianTotalVolume_nonneg] at h2R'
    exact h2R'
  rw [TauCeti.riemannianTotalVolume_sphere_eq_roundSphereVolume] at hreal
  linarith

/-- Real-valued mass formulation of `riemannianTotalVolume_roundMetric`. -/
theorem riemannianVolume_roundMetric_univ_real {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.riemannianVolume (𝓡 n) (TauCeti.WithMetric (roundMetric n))).real Set.univ =
      (1 / 2 : ℝ) * TauCeti.roundSphereVolume n := by
  rw [← TauCeti.riemannianTotalVolume_def, riemannianTotalVolume_roundMetric hn]

end VolumeOfProjectiveSpace

end TauCeti.RealProjectiveSpace

end
