/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ProjectiveSpaceCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Topology.Algebra.Projectivization

import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Unit-Curvature Fubini–Study Metric, Complex Structure, and Curvature on `ℂℙᵈ`

This module equips complex projective space `ℙ ℂ (Fin (d + 1) → ℂ)` with its unit-curvature
Fubini–Study Riemannian metric `g₁ = 2 g_FS`, normalized so that the sectional curvature satisfies
`1 / 4 ≤ K ≤ 1` (holomorphic sectional curvature `1`, totally real sectional curvature `1 / 4`),
constructs the canonical complex structure `unitCPJ` and transitive unitary isometry action
`unitaryUnitCP`, computes the affine Christoffel symbol and along-curve covariant derivative, and
proves the exact sectional curvature formula and pinching bounds.

## Main declarations

- `ComplexProjective.fubiniStudyUnitMetric`: constant rescaling `2 • fubiniStudyMetric d`.
- `ComplexProjective.UnitCurvatureCP`: `TauCeti.WithMetric (fubiniStudyUnitMetric d)`, carrying the
  unit-curvature Fubini–Study `RiemannianBundle`, `MetricSpace`, and `IsRiemannianManifold`
  instances, together with the canonical complex structure `ComplexProjective.unitCPJ`.
- `ComplexProjective.unitaryUnitCP`, `ComplexProjective.exists_unitaryUnitCP_eq`,
  `ComplexProjective.exists_unitary_pair`:
  global `RiemannianIsometry` of `UnitCurvatureCP d` induced by `U ∈ U(d + 1)`, acting
  transitively on points and orthonormal pairs and commuting with `unitCPJ`.
- `ComplexProjective.unitCPAffineMap`, `ComplexProjective.fsAffineChristoffel`,
  `ComplexProjective.alongCurveWithin_unitCPAffineMap`: affine chart embedding, Christoffel symbol
  `Γ_z(u, v) = -(1 + ‖z‖²)⁻¹ (⟪u, z⟫ v + ⟪v, z⟫ u)`, and exact along-curve covariant derivative
  formula in affine coordinates.
- `ComplexProjective.unitCP_inner_curvatureTensor_eq`,
  `ComplexProjective.unitCP_sectionalCurvature_eq`,
  `ComplexProjective.unitCP_sectionalCurvature_bounds`,
  `ComplexProjective.unitCP_sectionalCurvature_holomorphic`,
  `ComplexProjective.unitCP_sectionalCurvature_totallyReal`: exact curvature formula
  `K(u, v) = 1 / 4 + (3 / 4) * ⟪J u, v⟫² / (‖u‖²‖v‖² - ⟪u, v⟫²)` and pinching `1 / 4 ≤ K ≤ 1`.

## References

* Mikhail G. Katz, *Mutually unbiased bases via complex projective trigonometry*,
  arXiv:2405.20873 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter Finset Function Manifold Matrix
open Module Projectivization Set Topology VectorField
open scoped ContDiff ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix MatrixGroups Real RealInnerProductSpace TauCeti.ComplexManifold

namespace ComplexProjective
open TauCeti
open SmoothAlmostComplexStructure

private abbrev instFinDimRealFinComplex (d : ℕ) : FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

attribute [local instance] instFinDimRealFinComplex

/-! ### Part 1: Unit-Curvature Fubini–Study Metric and `UnitCurvatureCP` -/

section UnitCurvatureMetric

/-- The **unit-curvature Fubini–Study Riemannian metric** `g₁ = 2 g_FS` on
`ℙ ℂ (Fin (d + 1) → ℂ)`, normalized so that sectional curvature satisfies `1 / 4 ≤ K ≤ 1`
(holomorphic sectional curvature `1`, totally real sectional curvature `1 / 4`). -/
def fubiniStudyUnitMetric (d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : ℙ ℂ (Fin (d + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
  (fubiniStudyMetric d).rescale (fun _ ↦ (2 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)

/-- Definitional unfolding of `ComplexProjective.fubiniStudyUnitMetric`. -/
theorem fubiniStudyUnitMetric_def (d : ℕ) :
    fubiniStudyUnitMetric d =
      (fubiniStudyMetric d).rescale (fun _ ↦ (2 : ℝ)) contMDiff_const (fun _ ↦ by norm_num) := rfl

/-- Pointwise inner product of `fubiniStudyUnitMetric d` is twice `fubiniStudyMetric d`. -/
@[simp, grind =]
theorem fubiniStudyUnitMetric_inner {d : ℕ} (x : ℙ ℂ (Fin (d + 1) → ℂ))
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (fubiniStudyUnitMetric d).inner x u v = 2 * inner ℝ u v := by
  rw [fubiniStudyUnitMetric_def, ContMDiffRiemannianMetric.rescale_inner]
  rfl

/-- Complex projective space `ℂℙᵈ` equipped with the unit-curvature Fubini–Study metric
`g₁ = 2 g_FS` (`1 / 4 ≤ K ≤ 1`). -/
abbrev UnitCurvatureCP (d : ℕ) := TauCeti.WithMetric (fubiniStudyUnitMetric d)

/-- `UnitCurvatureCP d` is Hausdorff. -/
instance instT2SpaceUnitCurvatureCP (d : ℕ) : T2Space (UnitCurvatureCP d) :=
  (WithMetric.homeomorph (fubiniStudyUnitMetric d)).isEmbedding.t2Space

/-- `UnitCurvatureCP d` is path-connected. -/
instance instPathConnectedSpaceUnitCurvatureCP (d : ℕ) :
    PathConnectedSpace (UnitCurvatureCP d) :=
  (WithMetric.homeomorph (fubiniStudyUnitMetric d)).symm.surjective.pathConnectedSpace
    (WithMetric.homeomorph (fubiniStudyUnitMetric d)).symm.continuous

/-- `UnitCurvatureCP d` is `C^2` Riemannian. -/
instance instIsContMDiffRiemannianBundleTwoUnitCurvatureCP (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) 2 (Fin d → ℂ)
      (fun x : UnitCurvatureCP d ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-- `UnitCurvatureCP d` is `C^1` Riemannian. -/
instance instIsContMDiffRiemannianBundleOneUnitCurvatureCP (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) 1 (Fin d → ℂ)
      (fun x : UnitCurvatureCP d ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-- The canonical intrinsic Riemannian metric space structure on `UnitCurvatureCP d`. -/
instance instMetricSpaceUnitCurvatureCP (d : ℕ) : MetricSpace (UnitCurvatureCP d) :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)

/-- `UnitCurvatureCP d` is a Riemannian manifold for its canonical distance. -/
instance instIsRiemannianManifoldUnitCurvatureCP (d : ℕ) :
    IsRiemannianManifold 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d) :=
  inferInstance

/-- Constructor from a nonzero vector in `ℂ^{d+1}` into `UnitCurvatureCP d`. -/
def unitCPMk {d : ℕ} (v : EuclideanSpace ℂ (Fin (d + 1))) (hv : v ≠ 0) : UnitCurvatureCP d :=
  WithMetric.toWithMetric (fubiniStudyUnitMetric d)
    (Projectivization.mk ℂ (WithLp.ofLp v) fun h ↦ hv (WithLp.ofLp_injective 2 h))

/-- Definitional unfolding of `ComplexProjective.unitCPMk`. -/
theorem unitCPMk_def {d : ℕ} (v : EuclideanSpace ℂ (Fin (d + 1))) (hv : v ≠ 0) :
    unitCPMk v hv =
      WithMetric.toWithMetric (fubiniStudyUnitMetric d)
        (Projectivization.mk ℂ (WithLp.ofLp v) fun h ↦ hv (WithLp.ofLp_injective 2 h)) := rfl

/-- Projective equality criterion for `unitCPMk`. -/
theorem unitCPMk_eq_iff {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))} (hu : u ≠ 0) (hv : v ≠ 0) :
    unitCPMk u hu = unitCPMk v hv ↔ ∃ c : ℂ, c ≠ 0 ∧ c • u = v := by
  simp only [unitCPMk_def, WithMetric.toWithMetric_inj, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at ha
      exact hu (WithLp.ofLp_injective 2 ha.symm)
    refine ⟨a⁻¹, inv_ne_zero ha_ne, WithLp.ofLp_injective 2 ?_⟩
    change a⁻¹ • WithLp.ofLp u = WithLp.ofLp v
    rw [← ha, inv_smul_smul₀ ha_ne]
  · rintro ⟨c, hc, hcu⟩
    refine ⟨c⁻¹, ?_⟩
    rw [← hcu]
    change c⁻¹ • (c • WithLp.ofLp u) = WithLp.ofLp u
    rw [inv_smul_smul₀ hc]

/-- Scaling by a nonzero complex number does not change `unitCPMk`. -/
@[simp, grind =]
theorem unitCPMk_smul {d : ℕ} {c : ℂ} (hc : c ≠ 0) {v : EuclideanSpace ℂ (Fin (d + 1))}
    (hv : v ≠ 0) :
    unitCPMk (c • v) (smul_ne_zero hc hv) = unitCPMk v hv :=
  (unitCPMk_eq_iff _ _).mpr ⟨c⁻¹, inv_ne_zero hc, by simp [inv_smul_smul₀ hc]⟩

/-- Every point of `UnitCurvatureCP d` is represented by a unit vector in `ℂ^{d+1}`. -/
theorem exists_unit_rep_unitCP {d : ℕ} (p : UnitCurvatureCP d) :
    ∃ u : EuclideanSpace ℂ (Fin (d + 1)), ∃ hu : ‖u‖ = 1,
      unitCPMk u (by intro h; simp [h] at hu) = p := by
  rcases p with ⟨x⟩
  induction x using Projectivization.ind with
  | h v hv =>
    let vE : EuclideanSpace ℂ (Fin (d + 1)) := WithLp.toLp 2 v
    have hvE : vE ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    have hpos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE
    let u : EuclideanSpace ℂ (Fin (d + 1)) := ((‖vE‖ : ℂ)⁻¹) • vE
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
    refine ⟨u, hu, ?_⟩
    rw [unitCPMk_def]
    congr 1
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨(‖vE‖ : ℂ)⁻¹, rfl⟩

/-- Standard coordinate basepoint `[e₀]` of `UnitCurvatureCP d`. -/
def unitCPBasepoint (d : ℕ) : UnitCurvatureCP d :=
  WithMetric.toWithMetric (fubiniStudyUnitMetric d) (fubiniStudyBasepoint d)

/-- Definitional unfolding of `ComplexProjective.unitCPBasepoint`. -/
theorem unitCPBasepoint_def (d : ℕ) :
    unitCPBasepoint d =
      WithMetric.toWithMetric (fubiniStudyUnitMetric d) (fubiniStudyBasepoint d) := rfl

/-- `unitCPBasepoint d` equals `unitCPMk (EuclideanSpace.single 0 1)`. -/
theorem unitCPBasepoint_eq_mk (d : ℕ) :
    unitCPBasepoint d =
      unitCPMk (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ))
        (by
          intro h
          have := congrArg (fun x : EuclideanSpace ℂ (Fin (d + 1)) ↦ x 0) h
          simp at this) := by
  rw [unitCPBasepoint_def, unitCPMk_def, fubiniStudyBasepoint_def]
  congr 2

/-- Canonical almost complex structure `J` on `UnitCurvatureCP d`, transported from
`ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))` along `WithMetric.ofWithMetric`. -/
def unitCPJ {d : ℕ} (p : UnitCurvatureCP d) :
    TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p :=
  (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric (fubiniStudyUnitMetric d))
      p.ofWithMetric).comp
    (((ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))).toEndomorphism p.ofWithMetric).comp
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric p))

/-- Definitional unfolding of `ComplexProjective.unitCPJ`. -/
theorem unitCPJ_def {d : ℕ} (p : UnitCurvatureCP d) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    unitCPJ p v =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric (fubiniStudyUnitMetric d))
        p.ofWithMetric
        (ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ)) p.ofWithMetric
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric p v)) := rfl

/-- `J² = -id` on `UnitCurvatureCP d`. -/
@[simp, grind =]
theorem unitCPJ_apply_apply {d : ℕ} (p : UnitCurvatureCP d) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    unitCPJ p (unitCPJ p v) = -v := by
  rw [unitCPJ_def, unitCPJ_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    (ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))).apply_apply, map_neg,
    WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric]

/-- `unitCPJ` is an orthogonal transformation of `T_p (UnitCurvatureCP d)`. -/
theorem inner_unitCPJ_unitCPJ {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    inner ℝ (unitCPJ p u) (unitCPJ p v) = inner ℝ u v := by
  rw [WithMetric.inner_def, WithMetric.inner_def, fubiniStudyUnitMetric_inner,
    fubiniStudyUnitMetric_inner, unitCPJ_def, unitCPJ_def,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
  congr 1
  exact (isKahlerStructure_fubiniStudy d).1 p.ofWithMetric _ _

/-- `unitCPJ` is skew-adjoint: `⟪J u, v⟫ = -⟪u, J v⟫`. -/
theorem inner_unitCPJ_left {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    inner ℝ (unitCPJ p u) v = -inner ℝ u (unitCPJ p v) := by
  have h := inner_unitCPJ_unitCPJ p (unitCPJ p u) v
  rw [unitCPJ_apply_apply, inner_neg_left] at h
  linarith

/-- `J u` is orthogonal to `u`. -/
@[simp, grind =]
theorem inner_unitCPJ_self {d : ℕ} (p : UnitCurvatureCP d) (u : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    inner ℝ (unitCPJ p u) u = 0 := by
  have h := inner_unitCPJ_left p u u
  have hc : inner ℝ u (unitCPJ p u) = inner ℝ (unitCPJ p u) u := real_inner_comm _ _
  linarith

/-- `J` preserves tangent norms. -/
@[simp, grind =]
theorem norm_unitCPJ {d : ℕ} (p : UnitCurvatureCP d) (u : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    ‖unitCPJ p u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_unitCPJ_unitCPJ]

/-- Global `RiemannianIsometry` of `UnitCurvatureCP d` induced by `U ∈ U(d + 1)`. -/
def unitaryUnitCP (d : ℕ) (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) :
    RiemannianIsometry 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (UnitCurvatureCP d) (UnitCurvatureCP d) where
  toDiffeomorph :=
    (WithMetric.diffeomorph (fubiniStudyUnitMetric d) ∞).trans
      ((PaperLib.Diffeomorph.toRealDiffHom (unitaryBiholomorph d U)).trans
        (WithMetric.diffeomorph (fubiniStudyUnitMetric d) ∞).symm)
  inner_mfderiv' p u v := by
    let Φ : UnitCurvatureCP d → UnitCurvatureCP d :=
      WithMetric.toWithMetric (fubiniStudyUnitMetric d) ∘ unitaryBiholomorph d U ∘
        WithMetric.ofWithMetric
    have hΦ_eq : ⇑((WithMetric.diffeomorph (fubiniStudyUnitMetric d) ∞).trans
        ((PaperLib.Diffeomorph.toRealDiffHom (unitaryBiholomorph d U)).trans
          (WithMetric.diffeomorph (fubiniStudyUnitMetric d) ∞).symm)) = Φ := by
      rw [Diffeomorph.coe_trans, Diffeomorph.coe_trans, WithMetric.coe_diffeomorph,
        WithMetric.coe_diffeomorph_symm, PaperLib.Diffeomorph.coe_toRealDiffHom]
      rfl
    rw [hΦ_eq, WithMetric.inner_def, WithMetric.inner_def, fubiniStudyUnitMetric_inner,
      fubiniStudyUnitMetric_inner]
    have hU_mdiff : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (unitaryBiholomorph d U) p.ofWithMetric := by
      rw [← PaperLib.Diffeomorph.coe_toRealDiffHom]
      exact ((PaperLib.Diffeomorph.toRealDiffHom (unitaryBiholomorph d U)).contMDiff.mdifferentiable
        (by simp)) p.ofWithMetric
    have hmf (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric (Φ p)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ p w) =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryBiholomorph d U) p.ofWithMetric
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric p w) := by
      have hc1 := mfderiv_comp p
        (WithMetric.hasMFDerivAt_toWithMetric (g := fubiniStudyUnitMetric d)
          (unitaryBiholomorph d U p.ofWithMetric)).mdifferentiableAt
        (hU_mdiff.comp p (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt)
      have hc2 := mfderiv_comp p hU_mdiff (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt
      change mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric
        (WithMetric.toWithMetric (fubiniStudyUnitMetric d) (unitaryBiholomorph d U p.ofWithMetric))
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (WithMetric.toWithMetric (fubiniStudyUnitMetric d) ∘
            (unitaryBiholomorph d U ∘ WithMetric.ofWithMetric)) p w) = _
      rw [hc1, ContinuousLinearMap.comp_apply]
      dsimp only [Function.comp_apply]
      rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, hc2, ContinuousLinearMap.comp_apply]
    rw [hmf u, hmf v, unitaryAction_isRiemannianIsometry]

/-- Evaluation of `unitaryUnitCP` on underlying points. -/
@[grind =]
theorem unitaryUnitCP_apply {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (p : UnitCurvatureCP d) :
    unitaryUnitCP d U p =
      WithMetric.toWithMetric (fubiniStudyUnitMetric d)
        (unitaryBiholomorph d U p.ofWithMetric) := by
  change ((WithMetric.diffeomorph (fubiniStudyUnitMetric d) ∞).trans
    ((PaperLib.Diffeomorph.toRealDiffHom (unitaryBiholomorph d U)).trans
      (WithMetric.diffeomorph (fubiniStudyUnitMetric d) ∞).symm)) p = _
  rw [Diffeomorph.coe_trans, Diffeomorph.coe_trans, WithMetric.coe_diffeomorph,
    WithMetric.coe_diffeomorph_symm, PaperLib.Diffeomorph.coe_toRealDiffHom]
  rfl

/-- Evaluation of `unitaryUnitCP` on homogeneous coordinates `unitCPMk`. -/
@[simp, grind =]
theorem unitaryUnitCP_mk {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (v : EuclideanSpace ℂ (Fin (d + 1))) (hv : v ≠ 0) :
    unitaryUnitCP d U (unitCPMk v hv) =
      unitCPMk (WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp v))
        (by
          intro h0
          have hinj := (Matrix.UnitaryGroup.toLinearEquiv U).injective
          have hv0 : WithLp.ofLp v = 0 :=
            hinj (by simpa [Matrix.UnitaryGroup.toLinearEquiv_apply] using congrArg WithLp.ofLp h0)
          exact hv (WithLp.ofLp_injective 2 hv0)) := by
  simp only [unitaryUnitCP_apply, unitCPMk_def, unitaryBiholomorph_mk]

/-- The differential of `unitaryUnitCP d U` commutes with `unitCPJ`. -/
theorem mfderiv_unitaryUnitCP_unitCPJ {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (p : UnitCurvatureCP d) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) p (unitCPJ p v) =
      unitCPJ (unitaryUnitCP d U p)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) p v) := by
  have hU_mdiff : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (unitaryBiholomorph d U) p.ofWithMetric := by
    rw [← PaperLib.Diffeomorph.coe_toRealDiffHom]
    exact ((PaperLib.Diffeomorph.toRealDiffHom (unitaryBiholomorph d U)).contMDiff.mdifferentiable
      (by simp)) p.ofWithMetric
  have hfun : ⇑(unitaryUnitCP d U) =
      WithMetric.toWithMetric (fubiniStudyUnitMetric d) ∘
        (unitaryBiholomorph d U ∘ WithMetric.ofWithMetric) :=
    funext (unitaryUnitCP_apply U)
  have hmf (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) p w =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (WithMetric.toWithMetric (fubiniStudyUnitMetric d))
          (unitaryBiholomorph d U p.ofWithMetric)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryBiholomorph d U) p.ofWithMetric
            (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric p w)) := by
    rw [hfun,
      mfderiv_comp p
        (WithMetric.hasMFDerivAt_toWithMetric (g := fubiniStudyUnitMetric d) _).mdifferentiableAt
        (hU_mdiff.comp p (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt),
      ContinuousLinearMap.comp_apply,
      mfderiv_comp p hU_mdiff (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt,
      ContinuousLinearMap.comp_apply]
    rfl
  have hJ := PaperLib.Diffeomorph.isPseudoholomorphic_ofComplexManifold (unitaryBiholomorph d U)
  have hcomm := (isPseudoholomorphic_iff.mp hJ p.ofWithMetric).mfderiv_apply_commute
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric p v)
  rw [unitCPJ_def (unitaryUnitCP d U p), hmf (unitCPJ p v), hmf v, unitCPJ_def p v,
    unitaryUnitCP_apply, WithMetric.ofWithMetric_toWithMetric,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, hcomm]

/-- Transitivity of `U(d + 1)` on `UnitCurvatureCP d`. -/
theorem exists_unitaryUnitCP_eq {d : ℕ} (p : UnitCurvatureCP d) :
    ∃ U : Matrix.unitaryGroup (Fin (d + 1)) ℂ,
      unitaryUnitCP d U (unitCPBasepoint d) = p := by
  obtain ⟨U, hU⟩ := exists_unitaryAction_eq p.ofWithMetric
  refine ⟨U, ?_⟩
  rw [unitaryUnitCP_apply, unitCPBasepoint_def, WithMetric.ofWithMetric_toWithMetric, hU,
    WithMetric.toWithMetric_ofWithMetric]

/-- Left multiplication by a unitary matrix preserves the Hermitian inner product on
`EuclideanSpace ℂ (Fin (d + 1))`. -/
theorem inner_unitary_mulVec {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (x y : EuclideanSpace ℂ (Fin (d + 1))) :
    ⟪WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp x),
      WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp y)⟫_ℂ =
      ⟪x, y⟫_ℂ := by
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := U
  have hM : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hdot (a b : EuclideanSpace ℂ (Fin (d + 1))) :
      ⟪a, b⟫_ℂ = star (WithLp.ofLp a) ⬝ᵥ WithLp.ofLp b := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hdot, hdot, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  change star (M *ᵥ WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp y) = star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp y
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]

/-- Left multiplication by a unitary matrix preserves norms on `EuclideanSpace ℂ (Fin (d + 1))`. -/
theorem norm_unitary_mulVec {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (x : EuclideanSpace ℂ (Fin (d + 1))) :
    ‖WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp x)‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := inner_unitary_mulVec U x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-- Given any orthonormal basis `b` of `EuclideanSpace ℂ (Fin (d + 1))`, there exists
`U ∈ U(d + 1)` sending the `k`-th standard basis vector `EuclideanSpace.single k 1` to `b k`. -/
theorem exists_unitary_mulVec_single {d : ℕ}
    (b : OrthonormalBasis (Fin (d + 1)) ℂ (EuclideanSpace ℂ (Fin (d + 1)))) :
    ∃ U : Matrix.unitaryGroup (Fin (d + 1)) ℂ,
      ∀ k : Fin (d + 1),
        WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
          WithLp.ofLp (EuclideanSpace.single k (1 : ℂ))) = b k := by
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Matrix.of fun r k ↦ (b k) r
  have hM_mem : M ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ r : Fin (d + 1), conj ((b i) r) * (b j) r = ⟪b i, b j⟫_ℂ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
    have hsum : ∑ r : Fin (d + 1), (star M) i r * M r j = ⟪b i, b j⟫_ℂ := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, M, Matrix.of_apply,
        Complex.star_def] using hinner
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      norm_num
    · rw [ite_eq_right hij, b.orthonormal.2 hij]
  refine ⟨⟨M, hM_mem⟩, fun k ↦ ?_⟩
  ext r
  change (M *ᵥ WithLp.ofLp (EuclideanSpace.single k (1 : ℂ))) r = (b k) r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · simp [M]
  · intro j _ hjk
    have h0 : WithLp.ofLp (EuclideanSpace.single k (1 : ℂ)) j = 0 := by
      simp [hjk]
    rw [h0, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Given any orthonormal pair `u, v ∈ ℂ^{d+1}` (with `1 ≤ d`), there exists `U ∈ U(d + 1)`
sending `e₀ ↦ u` and `e₁ ↦ v`. -/
theorem exists_unitary_pair {d : ℕ} (hd : 1 ≤ d) {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) :
    ∃ U : Matrix.unitaryGroup (Fin (d + 1)) ℂ,
      WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
        WithLp.ofLp (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ))) = u ∧
      WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
        WithLp.ofLp (EuclideanSpace.single (⟨1, by omega⟩ : Fin (d + 1)) (1 : ℂ))) = v := by
  let i₀ : Fin (d + 1) := 0
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let fam : Fin (d + 1) → EuclideanSpace ℂ (Fin (d + 1)) := fun i ↦ if i = i₀ then u else v
  have horth : Orthonormal ℂ (({i₀, i₁} : Set (Fin (d + 1))).domRestrict fam) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rcases mem_insert_iff.mp ha with rfl | rfl <;> rcases mem_insert_iff.mp hb with rfl | rfl
    · simp [fam, inner_self_eq_norm_sq_to_K, hu]
    · simp [fam, h01, h01.symm, huv]
    · have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
      simp [fam, h01.symm, hvu]
    · simp [fam, h01.symm, inner_self_eq_norm_sq_to_K, hv]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  obtain ⟨U, hU⟩ := exists_unitary_mulVec_single b
  refine ⟨U, ?_, ?_⟩
  · rw [hU i₀, hb i₀ (mem_insert i₀ _)]; simp [fam]
  · rw [hU i₁, hb i₁ (mem_insert_of_mem _ (mem_singleton i₁))]; simp [fam, h01.symm]

end UnitCurvatureMetric

/-! ### Part 2: Affine Chart Christoffel Symbol, Along-Curve Derivative, and Exact Curvature -/

section AffineChartAndCurvature

/-- The `i`-th affine chart embedding `(Fin d → ℂ) → UnitCurvatureCP d`. -/
def unitCPAffineMap {d : ℕ} (i : Fin (d + 1)) : (Fin d → ℂ) → UnitCurvatureCP d :=
  WithMetric.toWithMetric (fubiniStudyUnitMetric d) ∘ (affineChart (K := ℂ) i).symm

/-- Definitional unfolding of `ComplexProjective.unitCPAffineMap`. -/
theorem unitCPAffineMap_def {d : ℕ} (i : Fin (d + 1)) (z : Fin d → ℂ) :
    unitCPAffineMap i z =
      WithMetric.toWithMetric (fubiniStudyUnitMetric d) ((affineChart (K := ℂ) i).symm z) := rfl

/-- `unitCPAffineMap 0` sends `0` to `unitCPBasepoint d`. -/
@[simp, grind =]
theorem unitCPAffineMap_zero_apply_zero (d : ℕ) :
    unitCPAffineMap (d := d) 0 0 = unitCPBasepoint d := by
  rw [unitCPAffineMap_def, affineChart_symm_zero_eq_basepoint, unitCPBasepoint_def]

/-- Affine Fubini–Study Christoffel symbol `Γ_z(u, v) = -(1 + ‖z‖²)⁻¹ (⟪u, z⟫ v + ⟪v, z⟫ u)`
(identical for `g_FS` and its constant multiple `g₁ = 2 g_FS`). -/
def fsAffineChristoffel {d : ℕ} (z u v : Fin d → ℂ) : Fin d → ℂ :=
  -((fsR2 z : ℂ)⁻¹) • (fsHinner u z • v + fsHinner v z • u)

/-- Definitional unfolding of `ComplexProjective.fsAffineChristoffel`. -/
theorem fsAffineChristoffel_def {d : ℕ} (z u v : Fin d → ℂ) :
    fsAffineChristoffel z u v =
      -((fsR2 z : ℂ)⁻¹) • (fsHinner u z • v + fsHinner v z • u) := rfl

/-- Symmetry of `fsAffineChristoffel` in `u, v`. -/
theorem fsAffineChristoffel_symm {d : ℕ} (z u v : Fin d → ℂ) :
    fsAffineChristoffel z u v = fsAffineChristoffel z v u := by
  simp only [fsAffineChristoffel_def, add_comm]

/-- At `z = 0`, `fsAffineChristoffel` vanishes. -/
@[simp, grind =]
theorem fsAffineChristoffel_zero {d : ℕ} (u v : Fin d → ℂ) :
    fsAffineChristoffel 0 u v = 0 := by
  simp [fsAffineChristoffel_def]

private def fsUnitReProj {d : ℕ} (j : Fin d) : (Fin d → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)

private def fsUnitImProj {d : ℕ} (j : Fin d) : (Fin d → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)

private def fsUnitEuclidForm (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ j : Fin d, ((fsUnitReProj j).smulRight (fsUnitReProj j) +
    (fsUnitImProj j).smulRight (fsUnitImProj j))

private def fsUnitProjReL {d : ℕ} (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ j : Fin d, ((z j).re • fsUnitReProj j + (z j).im • fsUnitImProj j)

private def fsUnitProjImL {d : ℕ} (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ j : Fin d, ((z j).re • fsUnitImProj j - (z j).im • fsUnitReProj j)

private def fsUnitBilinForm (d : ℕ) (z : Fin d → ℂ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  (4 * (fsR2 z)⁻¹) • fsUnitEuclidForm d -
    (4 * ((fsR2 z) ^ 2)⁻¹) •
      ((fsUnitProjReL z).smulRight (fsUnitProjReL z) +
        (fsUnitProjImL z).smulRight (fsUnitProjImL z))

private theorem fsUnitBilinForm_apply {d : ℕ} (z u v : Fin d → ℂ) :
    fsUnitBilinForm d z u v = 2 * fsMetric z u v := by
  have heuc : fsUnitEuclidForm d u v = (fsHinner u v).re := by
    simp only [fsUnitEuclidForm, fsUnitReProj, fsUnitImProj, fsHinner_def, sum_apply, add_apply,
      _root_.smul_apply, smulRight_apply, ContinuousLinearMap.comp_apply, proj_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpre (x : Fin d → ℂ) : fsUnitProjReL z x = (fsHinner x z).re := by
    simp only [fsUnitProjReL, fsUnitReProj, fsUnitImProj, fsHinner_def, sum_apply, add_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, proj_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpim (x : Fin d → ℂ) : fsUnitProjImL z x = (fsHinner x z).im := by
    simp only [fsUnitProjImL, fsUnitReProj, fsUnitImProj, fsHinner_def, sum_apply, sub_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, proj_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [fsUnitBilinForm, sub_apply, _root_.smul_apply, add_apply, smulRight_apply, heuc, hpre,
    hpim, smul_eq_mul, fsMetric_def, fsHerm_def]
  rw [show fsHinner z v = conj (fsHinner v z) from (conj_fsHinner v z).symm,
    div_eq_mul_inv, div_eq_mul_inv, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private theorem contDiff_fsR2_aux (d : ℕ) : ContDiff ℝ ∞ (fsR2 (d := d)) := by
  have heq : fsR2 (d := d) = fun z : Fin d → ℂ ↦
      1 + ∑ j : Fin d, (fsUnitReProj j z * fsUnitReProj j z +
        fsUnitImProj j z * fsUnitImProj j z) := by
    funext z; rw [fsR2_def]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl
  rw [heq]
  exact contDiff_const.add (ContDiff.sum fun j _ ↦
    ((fsUnitReProj j).contDiff.mul (fsUnitReProj j).contDiff).add
      ((fsUnitImProj j).contDiff.mul (fsUnitImProj j).contDiff))

private theorem contDiff_fsUnitBilinForm (d : ℕ) : ContDiff ℝ ∞ (fsUnitBilinForm d) := by
  have hre : ContDiff ℝ ∞ (fsUnitProjReL (d := d)) :=
    ContDiff.sum fun j _ ↦
      ((fsUnitReProj j).contDiff.smul_const (fsUnitReProj j)).add
        ((fsUnitImProj j).contDiff.smul_const (fsUnitImProj j))
  have him : ContDiff ℝ ∞ (fsUnitProjImL (d := d)) :=
    ContDiff.sum fun j _ ↦
      ((fsUnitReProj j).contDiff.smul_const (fsUnitImProj j)).sub
        ((fsUnitImProj j).contDiff.smul_const (fsUnitReProj j))
  have hr1 : ContDiff ℝ ∞ fun z : Fin d → ℂ ↦ 4 * (fsR2 z)⁻¹ :=
    contDiff_const.mul ((contDiff_fsR2_aux d).inv fsR2_ne_zero)
  have hr2 : ContDiff ℝ ∞ fun z : Fin d → ℂ ↦ 4 * ((fsR2 z) ^ 2)⁻¹ :=
    contDiff_const.mul (((contDiff_fsR2_aux d).pow 2).inv fun z ↦ pow_ne_zero 2 (fsR2_ne_zero z))
  exact (hr1.smul_const (fsUnitEuclidForm d)).sub
    (hr2.smul ((hre.smulRight hre).add (him.smulRight him)))

/-- The pullback unit-curvature Fubini–Study metric on the affine model space `Fin d → ℂ`. -/
def affineUnitFSMetric (d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
  ((isKahler_fubiniStudyKahlerForm d).mpullback_of_isLocalDiffeomorph
      (isLocalDiffeomorph_affineChart_symm (d := d) 0)).toContMDiffRiemannianMetric.rescale
    (fun _ ↦ (2 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)

/-- Pointwise inner product of `affineUnitFSMetric d` equals `2 * fsMetric z u v`. -/
theorem affineUnitFSMetric_inner {d : ℕ} (z : Fin d → ℂ)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    (affineUnitFSMetric d).inner z u v =
      2 * fsMetric z (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z u)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z v) := by
  rw [affineUnitFSMetric, ContMDiffRiemannianMetric.rescale_inner,
    SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
  congr 1
  have heval := mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂ z u
    (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) z v)
  have hJ : NormedSpace.fromTangentSpace z (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) z v) =
      Complex.I • NormedSpace.fromTangentSpace z v :=
    ofComplexManifold_apply (E := Fin d → ℂ) z v
  change (SmoothForm.mpullback (affineChart (K := ℂ) 0).symm
      (contMDiff_affineChart_symm_real 0 ∞) (fubiniStudyKahlerForm d)).eval₂ z u
      (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) z v) = _
  rw [heval, hJ, fsHerm_smul_right, Complex.conj_I, fsMetric_def]
  simp only [NormedSpace.fromTangentSpace, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem hasFDerivAt_fsHinner_left_aux {d : ℕ} (v z : Fin d → ℂ) :
    HasFDerivAt (fun q : Fin d → ℂ ↦ fsHinner q v)
      (∑ j : Fin d, ((conj (v j) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) z := by
  have heq : (fun q : Fin d → ℂ ↦ fsHinner q v) = fun q ↦ ∑ j : Fin d, q j * conj (v j) :=
    funext fun q ↦ fsHinner_def q v
  rw [heq]
  exact HasFDerivAt.fun_sum fun j _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt.mul_const
      (conj (v j))).congr_fderiv (by ext y; simp [smul_eq_mul, mul_comm])

private theorem hasFDerivAt_fsHinner_right_aux {d : ℕ} (u z : Fin d → ℂ) :
    HasFDerivAt (fun q : Fin d → ℂ ↦ fsHinner u q)
      (∑ j : Fin d, ((u j • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
        (Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j))) z := by
  have heq : (fun q : Fin d → ℂ ↦ fsHinner u q) = fun q ↦ ∑ j : Fin d, u j * conj (q j) :=
    funext fun q ↦ fsHinner_def u q
  rw [heq]
  exact HasFDerivAt.fun_sum fun j _ ↦
    (((Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)).hasFDerivAt).const_mul
      (u j)).congr_fderiv (by ext y; simp [smul_eq_mul])

/-- Fréchet derivative of `z ↦ (fsR2 z : ℂ)`. -/
theorem hasFDerivAt_fsR2_complex {d : ℕ} (z : Fin d → ℂ) :
    HasFDerivAt (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ))
      (∑ j : Fin d,
        (z j • (Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) +
          conj (z j) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) z := by
  have hterm (j : Fin d) :
      HasFDerivAt (fun q : Fin d → ℂ ↦ q j * conj (q j))
        (z j • (Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) +
          conj (z j) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j) z := by
    have pj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt (x := z)
    exact pj.mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z pj)
  exact ((hasFDerivAt_const (1 : ℂ) z).add (HasFDerivAt.fun_sum fun j _ ↦ hterm j))
    |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        simp [fsR2_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    |>.congr_fderiv (zero_add _)

/-- Value of the Fréchet derivative of `q ↦ (fsR2 q : ℂ)` along `w`. -/
theorem fderiv_fsR2_complex_apply {d : ℕ} (z w : Fin d → ℂ) :
    fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)) z w = fsHinner w z + fsHinner z w := by
  rw [(hasFDerivAt_fsR2_complex z).fderiv]
  simp only [sum_apply, add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, proj_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, fsHinner_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem hasFDerivAt_fsR2_inv_complex_aux {d : ℕ} (z : Fin d → ℂ) :
    HasFDerivAt (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)⁻¹)
      ((-(fsR2 z : ℂ) ^ 2)⁻¹ •
        fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)) z) z := by
  have hne : (fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsR2_ne_zero z)
  have hinv : HasDerivAt (fun t : ℂ ↦ t⁻¹) (-((fsR2 z : ℂ) ^ 2)⁻¹) (fsR2 z : ℂ) := by
    simpa [neg_div, one_div] using hasDerivAt_inv hne
  have hcomp := (hinv.hasFDerivAt.restrictScalars ℝ).comp z
    ((hasFDerivAt_fsR2_complex z).congr_fderiv (hasFDerivAt_fsR2_complex z).fderiv.symm)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, coe_restrictScalars', toSpanSingleton_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

private theorem hasFDerivAt_fsR2_sq_inv_complex_aux {d : ℕ} (z : Fin d → ℂ) :
    HasFDerivAt (fun q : Fin d → ℂ ↦ ((fsR2 q : ℂ) ^ 2)⁻¹)
      ((-2 * ((fsR2 z : ℂ) ^ 3)⁻¹) •
        fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)) z) z := by
  have hr : (fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsR2_ne_zero z)
  have h1 := hasFDerivAt_fsR2_inv_complex_aux z
  have hfun : (fun q : Fin d → ℂ ↦ ((fsR2 q : ℂ) ^ 2)⁻¹) =
      (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)⁻¹) * fun q ↦ (fsR2 q : ℂ)⁻¹ := by
    funext q; simp only [Pi.mul_apply, sq, mul_inv]
  rw [hfun]
  refine (h1.mul h1).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, _root_.smul_apply, smul_eq_mul]; field_simp [hr]; ring

private theorem fderiv_fsUnitBilinForm_apply {d : ℕ} (z w u v : Fin d → ℂ) :
    fderiv ℝ (fsUnitBilinForm d) z w u v =
      2 * (fsMetric z (fsAffineChristoffel z w u) v +
        fsMetric z u (fsAffineChristoffel z w v)) := by
  have hr : (fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsR2_ne_zero z)
  have h1 := (hasFDerivAt_fsR2_inv_complex_aux z).differentiableAt.hasFDerivAt
  have h2 := (hasFDerivAt_fsR2_sq_inv_complex_aux z).differentiableAt.hasFDerivAt
  have h3 := (hasFDerivAt_fsHinner_right_aux u z).differentiableAt.hasFDerivAt
  have h4 := (hasFDerivAt_fsHinner_left_aux v z).differentiableAt.hasFDerivAt
  have hr1 : fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)⁻¹) z w =
      -((fsR2 z : ℂ) ^ 2)⁻¹ * (fsHinner w z + fsHinner z w) := by
    rw [(hasFDerivAt_fsR2_inv_complex_aux z).fderiv]
    simp only [_root_.smul_apply, fderiv_fsR2_complex_apply, smul_eq_mul]; ring
  have hr2 : fderiv ℝ (fun q : Fin d → ℂ ↦ ((fsR2 q : ℂ) ^ 2)⁻¹) z w =
      -2 * ((fsR2 z : ℂ) ^ 3)⁻¹ * (fsHinner w z + fsHinner z w) := by
    rw [(hasFDerivAt_fsR2_sq_inv_complex_aux z).fderiv]
    simp only [_root_.smul_apply, fderiv_fsR2_complex_apply, smul_eq_mul]
  have h3a : fderiv ℝ (fun q : Fin d → ℂ ↦ fsHinner u q) z w = fsHinner u w := by
    rw [(hasFDerivAt_fsHinner_right_aux u z).fderiv]; simp [fsHinner_def, smul_eq_mul]
  have h4a : fderiv ℝ (fun q : Fin d → ℂ ↦ fsHinner q v) z w = fsHinner w v := by
    rw [(hasFDerivAt_fsHinner_left_aux v z).fderiv]
    simp only [sum_apply, ContinuousLinearMap.comp_apply, coe_restrictScalars', _root_.smul_apply,
      id_apply, proj_apply, smul_eq_mul, fsHinner_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hA : HasFDerivAt (fun q : Fin d → ℂ ↦ (4 * fsHinner u v) * (fsR2 q : ℂ)⁻¹)
      ((4 * fsHinner u v) • fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)⁻¹) z) z :=
    (h1.const_mul (4 * fsHinner u v)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul])
  have hB : HasFDerivAt
      (fun q : Fin d → ℂ ↦
        (((4 : ℂ) * ((fsR2 q : ℂ) ^ 2)⁻¹) * fsHinner u q) * fsHinner q v) _ z :=
    ((h2.const_mul (4 : ℂ)).mul h3).mul h4
  have hsub : HasFDerivAt (fun q : Fin d → ℂ ↦ (2 : ℂ) * fsHerm q u v) _ z :=
    (hA.sub hB).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
      simp only [Pi.sub_apply, fsHerm_def, div_eq_mul_inv]; ring)
  have hf_herm : fderiv ℝ (fun q : Fin d → ℂ ↦ (2 : ℂ) * fsHerm q u v) z w =
      2 * (fsHerm z (fsAffineChristoffel z w u) v +
        fsHerm z u (fsAffineChristoffel z w v)) := by
    rw [hsub.fderiv, fsAffineChristoffel_def, fsAffineChristoffel_def, fsHerm_smul_left,
      fsHerm_add_left, fsHerm_smul_left, fsHerm_smul_left, fsHerm_smul_right, fsHerm_add_right,
      fsHerm_smul_right, fsHerm_smul_right]
    simp only [sub_apply, add_apply, _root_.smul_apply, smul_eq_mul, Pi.mul_apply, hr1, hr2, h3a,
      h4a, map_neg, map_inv₀, Complex.conj_ofReal, conj_fsHinner, fsHerm_def]
    field_simp [hr]; ring
  have h1' : fderiv ℝ (fsUnitBilinForm d) z w u v =
      fderiv ℝ (fun q ↦ fsUnitBilinForm d q u v) z w :=
    (TauCeti.fderiv_clm_apply_const_apply₂
      ((contDiff_fsUnitBilinForm d).differentiable (by simp) z) u v w).symm
  have h2' : (fun q : Fin d → ℂ ↦ fsUnitBilinForm d q u v) =
      Complex.reCLM ∘ fun q : Fin d → ℂ ↦ (2 : ℂ) * fsHerm q u v := by
    funext q; rw [fsUnitBilinForm_apply, fsMetric_def]; simp
  rw [h1', h2', fderiv_comp z Complex.reCLM.differentiableAt hsub.differentiableAt,
    Complex.reCLM.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, hf_herm]
  simp [fsMetric_def]

section LocalAffineInstances

private abbrev instRiemannianBundleAffineUnitFS (d : ℕ) :
    RiemannianBundle (fun z : Fin d → ℂ ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
  ⟨(affineUnitFSMetric d).toRiemannianMetric⟩

attribute [local instance 2000] instRiemannianBundleAffineUnitFS

private theorem instIsContMDiffRiemannianBundleAffineUnitFS (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
  Bundle.instIsContMDiffRiemannianBundle (affineUnitFSMetric d)

private theorem instIsContMDiffRiemannianBundleAffineUnitFS_two (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) 2 (Fin d → ℂ)
      (fun z : Fin d → ℂ ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
  let _ := instIsContMDiffRiemannianBundleAffineUnitFS d
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

private theorem instIsContMDiffRiemannianBundleAffineUnitFS_one (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) 1 (Fin d → ℂ)
      (fun z : Fin d → ℂ ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
  let _ := instIsContMDiffRiemannianBundleAffineUnitFS d
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

attribute [local instance 2000] instIsContMDiffRiemannianBundleAffineUnitFS
  instIsContMDiffRiemannianBundleAffineUnitFS_two instIsContMDiffRiemannianBundleAffineUnitFS_one

private theorem isLocalRiemannianIsometry_unitCPAffineMap_local {d : ℕ} (i : Fin (d + 1)) :
    IsLocalRiemannianIsometry 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) := by
  have hf := isLocalDiffeomorph_affineChart_symm (d := d) i
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (affineChart (K := ℂ) i).symm := hf.restrictScalars ℝ
  have hcomp_eq : unitCPAffineMap i =
      (WithMetric.diffeomorph (fubiniStudyUnitMetric d) ∞).symm ∘
        (affineChart (K := ℂ) i).symm := by
    funext z
    simp only [unitCPAffineMap_def, Function.comp_apply, WithMetric.coe_diffeomorph_symm]
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (unitCPAffineMap i) := by
    intro z
    rw [hcomp_eq]
    exact IsLocalDiffeomorphAt.comp (hf := hfR z)
      (hg := (WithMetric.diffeomorph (fubiniStudyUnitMetric d) ∞).symm.isLocalDiffeomorph _)
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  refine
    { contMDiff := hloc.contMDiff
      isInvertible_mfderiv := fun z ↦ hloc.isInvertible_mfderiv (by simp) z
      inner_mfderiv := fun z u v ↦ ?_ }
  rw [WithMetric.inner_def, fubiniStudyUnitMetric_inner, fubiniStudy_inner_eq_eval₂_J]
  have hmf (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric (unitCPAffineMap i z)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) z w) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (affineChart (K := ℂ) i).symm z w := by
    have ha := hfR.contMDiff.mdifferentiable (by simp) z
    have hc := mfderiv_comp z
      (WithMetric.hasMFDerivAt_toWithMetric (g := fubiniStudyUnitMetric d)
        ((affineChart (K := ℂ) i).symm z)).mdifferentiableAt ha
    change mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric
      (WithMetric.toWithMetric (fubiniStudyUnitMetric d) ((affineChart (K := ℂ) i).symm z))
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.toWithMetric (fubiniStudyUnitMetric d) ∘ (affineChart (K := ℂ) i).symm) z w) = _
    rw [hc, ContinuousLinearMap.comp_apply, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
  change 2 * (fubiniStudyKahlerForm d).eval₂ ((affineChart (K := ℂ) i).symm z)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric (unitCPAffineMap i z)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) z u))
      (ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ)) ((affineChart (K := ℂ) i).symm z)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric (unitCPAffineMap i z)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) z v))) =
    (affineUnitFSMetric d).inner z u v
  rw [hmf u, hmf v,
    ← (isPseudoholomorphic_iff.mp hJ z).mfderiv_apply_commute v,
    ← SmoothForm.eval₂_mpullback (affineChart (K := ℂ) i).symm
      (contMDiff_affineChart_symm_real i ∞) (fubiniStudyKahlerForm d),
    mpullback_affineChart_symm_fubiniStudyKahlerForm_eval₂, affineUnitFSMetric_inner]
  have hJv : NormedSpace.fromTangentSpace z (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) z v) =
      Complex.I • NormedSpace.fromTangentSpace z v :=
    ofComplexManifold_apply (E := Fin d → ℂ) z v
  rw [hJv, fsHerm_smul_right, Complex.conj_I, fsMetric_def]
  simp only [NormedSpace.fromTangentSpace, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem leviCivitaConnection_affineUnitFS_local {d : ℕ} (z : Fin d → ℂ)
    (V : Π q : Fin d → ℂ, TangentSpace 𝓘(ℝ, Fin d → ℂ) q)
    (hV : DifferentiableAt ℝ
      (fun q : Fin d → ℂ ↦ tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q (V q)) z)
    (u : Fin d → ℂ) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z
        (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) V z
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z).symm u)) =
      fderiv ℝ (fun q : Fin d → ℂ ↦ tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q (V q)) z u +
        fsAffineChristoffel z u (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z (V z)) := by
  have hg (y : Fin d → ℂ) (a b : TangentSpace 𝓘(ℝ, Fin d → ℂ) y) : inner ℝ a b =
      fsUnitBilinForm d y (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) y a)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) y b) :=
    (affineUnitFSMetric_inner y a b).trans (fsUnitBilinForm_apply _ _ _).symm
  refine TauCeti.Manifold.leviCivitaConnection_model_space_eq_fderiv_add
    (F := Fin d → ℂ) (g := fsUnitBilinForm d) (x := z) (V := V) hg hV u _ fun w ↦ ?_
  let v : Fin d → ℂ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z (V z)
  change 2 * fsUnitBilinForm d z (fsAffineChristoffel z u v) w =
    fderiv ℝ (fsUnitBilinForm d) z u v w + fderiv ℝ (fsUnitBilinForm d) z v w u -
      fderiv ℝ (fsUnitBilinForm d) z w u v
  rw [fsUnitBilinForm_apply, fderiv_fsUnitBilinForm_apply, fderiv_fsUnitBilinForm_apply,
    fderiv_fsUnitBilinForm_apply, fsAffineChristoffel_symm z v u, fsAffineChristoffel_symm z u w,
    fsAffineChristoffel_symm z v w, fsMetric_symm z w (fsAffineChristoffel z u v),
    fsMetric_symm z u (fsAffineChristoffel z w v), fsMetric_symm z v (fsAffineChristoffel z w u)]
  ring

private theorem alongCurveWithin_affineUnitFS_local {d : ℕ}
    (γ V : ℝ → Fin d → ℂ) (s : Set ℝ) (t : ℝ) :
    alongCurveWithin (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)) γ
        (fun r ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (γ r)).symm (V r)) s t =
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (γ t)).symm
        (derivWithin V s t + fsAffineChristoffel (γ t) (derivWithin γ s t) (V t)) := by
  have hchrist (x v u : Fin d → ℂ) :
      TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (Fin d → ℂ))
        ((leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).isCovariantDerivativeOn
          (s := (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) x).baseSet))
        x v u = fsAffineChristoffel x u v := by
    rw [TauCeti.Manifold.christoffelMap_model_space]
    have h := leviCivitaConnection_affineUnitFS_local x
      (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm v)
      (differentiableAt_const v) u
    simp only [ContinuousLinearEquiv.apply_symm_apply, fderiv_const_apply, zero_apply,
      zero_add] at h
    exact h
  rw [alongCurveWithin_apply, alongCurveInChartWithin_apply, TangentBundle.symmL_model_space]
  have hsec : TauCeti.Manifold.sectionCoord ℝ (F := Fin d → ℂ)
      γ (fun r ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (γ r)).symm (V r)) (γ t) = V := by
    funext r
    rw [TauCeti.Manifold.sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  have hchart : extChartAt 𝓘(ℝ, Fin d → ℂ) (γ t) ∘ γ = γ := rfl
  rw [hsec, hchart, hchrist]
  rfl

private theorem curvatureTensor_affineUnitFS_zero {d : ℕ}
    (u v w : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
    let J₀ := ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) (0 : Fin d → ℂ)
    (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).curvatureTensor 0 u v w =
      ((4 : ℝ)⁻¹ * inner ℝ v w) • u - ((4 : ℝ)⁻¹ * inner ℝ u w) • v +
        ((4 : ℝ)⁻¹ * inner ℝ (J₀ v) w) • J₀ u -
        ((4 : ℝ)⁻¹ * inner ℝ (J₀ u) w) • J₀ v -
        ((2 : ℝ)⁻¹ * inner ℝ (J₀ u) v) • J₀ w := by
  let J₀ := ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) (0 : Fin d → ℂ)
  let a : Fin d → ℂ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 u
  let b : Fin d → ℂ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 v
  let c : Fin d → ℂ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 w
  let constV (x : Fin d → ℂ) : Π q : Fin d → ℂ, TangentSpace 𝓘(ℝ, Fin d → ℂ) q :=
    fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm x
  have hconst_sm (x : Fin d → ℂ) :
      ContMDiff 𝓘(ℝ, Fin d → ℂ) (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
        (fun q : Fin d → ℂ ↦
          (⟨q, constV x q⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ))) :=
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := fun _ : Fin d → ℂ ↦ x)).2
      contDiff_const
  have ha : constV a 0 = u := ContinuousLinearEquiv.symm_apply_apply _ _
  have hb : constV b 0 = v := ContinuousLinearEquiv.symm_apply_apply _ _
  have hc : constV c 0 = w := ContinuousLinearEquiv.symm_apply_apply _ _
  have hbr : mlieBracket 𝓘(ℝ, Fin d → ℂ) (constV a) (constV b) 0 = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).injective
    rw [map_zero]; exact mlieBracket_const_model_space (F := Fin d → ℂ) a b 0
  have hcov (x y : Fin d → ℂ) :
      (fun q : Fin d → ℂ ↦
        leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) (constV y) q (constV x q)) =
      fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm (fsAffineChristoffel q x y) := by
    funext q; apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simpa only [constV, ContinuousLinearEquiv.apply_symm_apply, fderiv_const_apply, zero_apply,
      zero_add] using
      leviCivitaConnection_affineUnitFS_local q (constV y) (differentiableAt_const y) x
  have hdiff (x y : Fin d → ℂ) :
      DifferentiableAt ℝ (fun q : Fin d → ℂ ↦ fsAffineChristoffel q x y) 0 :=
    (hasFDerivAt_fsR2_inv_complex_aux 0).differentiableAt.neg.smul
      (((hasFDerivAt_fsHinner_right_aux x 0).differentiableAt.smul_const y).add
        ((hasFDerivAt_fsHinner_right_aux y 0).differentiableAt.smul_const x))
  have hfderiv_chr (x y t : Fin d → ℂ) :
      fderiv ℝ (fun q : Fin d → ℂ ↦ fsAffineChristoffel q y t) 0 x =
        -(fsHinner y x • t + fsHinner t x • y) := by
    have h1 : HasFDerivAt (fun q : Fin d → ℂ ↦ -((fsR2 q : ℂ)⁻¹))
        (-(fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)⁻¹) 0)) 0 :=
      (hasFDerivAt_fsR2_inv_complex_aux 0).differentiableAt.hasFDerivAt.neg
    have h2 : HasFDerivAt (fun q : Fin d → ℂ ↦ fsHinner y q • t + fsHinner t q • y)
        ((fderiv ℝ (fun q : Fin d → ℂ ↦ fsHinner y q) 0).smulRight t +
          (fderiv ℝ (fun q : Fin d → ℂ ↦ fsHinner t q) 0).smulRight y) 0 :=
      ((hasFDerivAt_fsHinner_right_aux y 0).differentiableAt.hasFDerivAt.smul_const t).add
        ((hasFDerivAt_fsHinner_right_aux t 0).differentiableAt.hasFDerivAt.smul_const y)
    have hsmul : HasFDerivAt (fun q : Fin d → ℂ ↦ fsAffineChristoffel q y t) _ 0 := h1.smul h2
    have hr (p : Fin d → ℂ) : fderiv ℝ (fun q : Fin d → ℂ ↦ fsHinner p q) 0 x = fsHinner p x := by
      rw [(hasFDerivAt_fsHinner_right_aux p 0).fderiv]; simp [fsHinner_def, smul_eq_mul]
    rw [hsmul.fderiv]
    simp only [add_apply, _root_.neg_apply, smulRight_apply, hr, fsHinner_zero_right, fsR2_zero,
      Complex.ofReal_one, inv_one, zero_smul, add_zero, smul_zero, neg_smul, one_smul]
  apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).injective
  rw [← ha, ← hb, ← hc,
    (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).curvatureTensor_apply 0
      (hconst_sm a) (hconst_sm b) (hconst_sm c),
    CovariantDerivative.curvatureOperator_apply, hbr, map_zero, sub_zero, hcov b c, hcov a c,
    map_sub]
  have h1 := leviCivitaConnection_affineUnitFS_local (0 : Fin d → ℂ)
    (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm (fsAffineChristoffel q b c))
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hdiff b c) a
  have h2 := leviCivitaConnection_affineUnitFS_local (0 : Fin d → ℂ)
    (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm (fsAffineChristoffel q a c))
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hdiff a c) b
  simp only [ContinuousLinearEquiv.apply_symm_apply, fsAffineChristoffel_zero, add_zero] at h1 h2
  let va := constV a 0; let vb := constV b 0; let vc := constV c 0
  change tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0
      (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)
        (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm (fsAffineChristoffel q b c)) 0
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0).symm a)) -
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0
      (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)
        (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm (fsAffineChristoffel q a c)) 0
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0).symm b)) =
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0
      (((4 : ℝ)⁻¹ * inner ℝ vb vc) • va - ((4 : ℝ)⁻¹ * inner ℝ va vc) • vb +
        ((4 : ℝ)⁻¹ * inner ℝ (J₀ vb) vc) • J₀ va -
        ((4 : ℝ)⁻¹ * inner ℝ (J₀ va) vc) • J₀ vb -
        ((2 : ℝ)⁻¹ * inner ℝ (J₀ va) vb) • J₀ vc)
  rw [h1, h2, hfderiv_chr, hfderiv_chr]
  have hJ_cast (y : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
      tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 (J₀ y) =
        Complex.I • tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 y :=
    ofComplexManifold_apply (E := Fin d → ℂ) 0 y
  have hinner_eq (x y : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
      inner ℝ x y = 2 * fsMetric 0 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 x)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 y) := affineUnitFSMetric_inner 0 x y
  simp only [map_sub, map_add, map_smul, hJ_cast, hinner_eq, va, vb, vc, constV,
    ContinuousLinearEquiv.apply_symm_apply]
  have hI_im (x y : Fin d → ℂ) : fsMetric 0 (Complex.I • x) y = -(fsHerm 0 x y).im := by
    rw [fsMetric_def, fsHerm_smul_left, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
  have hsmul (z : ℂ) (x : Fin d → ℂ) : z • x = z.re • x + z.im • (Complex.I • x) := by
    conv_lhs => rw [(Complex.re_add_im z).symm]
    rw [add_smul, mul_smul]; rfl
  have hcurv : -((fsHinner b a • c + fsHinner c a • b)) -
      -((fsHinner a b • c + fsHinner c b • a)) =
      ((2 : ℂ)⁻¹ * fsHerm 0 c b) • a - ((2 : ℂ)⁻¹ * fsHerm 0 c a) • b +
        ((2 : ℂ)⁻¹ * (fsHerm 0 a b - fsHerm 0 b a)) • c := by
    simp only [fsHerm_zero]; ext j
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcurv]
  have hrhs (x y : Fin d → ℂ) : ((2 : ℂ)⁻¹ * fsHerm 0 c x) • y =
      ((4 : ℝ)⁻¹ * (2 * fsMetric 0 x c)) • y +
        ((4 : ℝ)⁻¹ * (2 * fsMetric 0 (Complex.I • x) c)) • (Complex.I • y) := by
    rw [hsmul, hI_im, fsMetric_def, ← conj_fsHerm 0 c x]
    congr 2 <;> (simp; ring)
  have hrhs3 : ((2 : ℂ)⁻¹ * (fsHerm 0 a b - fsHerm 0 b a)) • c =
      -((2 : ℝ)⁻¹ * (2 * fsMetric 0 (Complex.I • a) b)) • (Complex.I • c) := by
    rw [hsmul, hI_im, ← conj_fsHerm 0 a b]
    have hre0 : ((2 : ℂ)⁻¹ * (fsHerm 0 a b - conj (fsHerm 0 a b))).re = 0 := by simp
    have him0 : ((2 : ℂ)⁻¹ * (fsHerm 0 a b - conj (fsHerm 0 a b))).im = (fsHerm 0 a b).im := by
      simp [Complex.mul_im]; ring
    rw [hre0, zero_smul, zero_add, him0]
    congr 1; ring
  rw [hrhs b a, hrhs a b, hrhs3]; ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_neg,
    smul_eq_mul]
  ring

/-- Inner product of pushed-forward tangent vectors in the `i`-th affine chart of
`UnitCurvatureCP d`. -/
theorem unitCPAffineMap_inner_mfderiv {d : ℕ} (i : Fin (d + 1)) (z : Fin d → ℂ)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    inner ℝ
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) z u)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) z v) =
      2 * fsMetric z (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z u)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z v) := by
  rw [(isLocalRiemannianIsometry_unitCPAffineMap_local i).inner_mfderiv z u v]
  exact affineUnitFSMetric_inner z u v

/-- **Along-curve covariant derivative in the `i`-th affine chart of `UnitCurvatureCP d`**:
for a differentiable curve `z : ℝ → Fin d → ℂ` and vector field `V : ℝ → Fin d → ℂ`,
`D(d(unitCPAffineMap i)(V)) / dt = d(unitCPAffineMap i)(V' + fsAffineChristoffel z z' V)`. -/
theorem alongCurveWithin_unitCPAffineMap {d : ℕ} (i : Fin (d + 1))
    {z V : ℝ → Fin d → ℂ} {s : Set ℝ} {t : ℝ}
    (hz : DifferentiableWithinAt ℝ z s t) (hV : DifferentiableWithinAt ℝ V s t) :
    alongCurveWithin (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d))
        (unitCPAffineMap i ∘ z)
        (fun r ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) (z r)
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z r)).symm (V r))) s t =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) (z t)
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z t)).symm
          (derivWithin V s t + fsAffineChristoffel (z t) (derivWithin z s t) (V t))) := by
  have hloc := isLocalRiemannianIsometry_unitCPAffineMap_local (d := d) i
  have hsec : TauCeti.Manifold.sectionCoord ℝ (F := Fin d → ℂ)
      z (fun r ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z r)).symm (V r)) (z t) = V := by
    funext r
    rw [TauCeti.Manifold.sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  have hV' : DifferentiableWithinAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := Fin d → ℂ)
        z (fun r ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z r)).symm (V r)) (z t)) s t := by
    rwa [hsec]
  rw [← hloc.mfderiv_alongCurveWithin hz.mdifferentiableWithinAt hV',
    alongCurveWithin_affineUnitFS_local]

/-- `unitCPAffineMap i` is `C^∞` as a real manifold map. -/
theorem contMDiff_unitCPAffineMap {d : ℕ} (i : Fin (d + 1)) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (unitCPAffineMap i) :=
  (isLocalRiemannianIsometry_unitCPAffineMap_local i).contMDiff

/-- The differential of `unitCPAffineMap i` is invertible at every point. -/
theorem isInvertible_mfderiv_unitCPAffineMap {d : ℕ} (i : Fin (d + 1)) (z : Fin d → ℂ) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) z).IsInvertible :=
  (isLocalRiemannianIsometry_unitCPAffineMap_local i).isInvertible_mfderiv z

/-- `unitCPAffineMap i` preserves the geodesic equation: a `C²` curve `z` on an open set `s` is
a geodesic in `UnitCurvatureCP d` after composing with `unitCPAffineMap i` iff
`z'' + fsAffineChristoffel z z' z' = 0` on `s`. -/
theorem isGeodesicCurveOn_unitCPAffineMap_of_isOpen {d : ℕ} (i : Fin (d + 1))
    {z : ℝ → Fin d → ℂ} {s : Set ℝ} (hs : IsOpen s) (hz : ContDiffOn ℝ 2 z s)
    (hode : ∀ t ∈ s, deriv (deriv z) t + fsAffineChristoffel (z t) (deriv z t) (deriv z t) = 0) :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i ∘ z) s := by
  have hloc := isLocalRiemannianIsometry_unitCPAffineMap_local (d := d) i
  refine hloc.isGeodesicCurveOn_comp ?_
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen hs]
  refine ⟨hz.contMDiffOn, fun t ht ↦ ?_⟩
  have hvel : ∀ r ∈ s, TauCeti.Manifold.curveVelocity 𝓘(ℝ, Fin d → ℂ) z r =
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z r)).symm (deriv z r) := fun r _ ↦ by
    rw [TauCeti.Manifold.curveVelocity_eq_deriv]; rfl
  rw [acceleration_def,
    alongCurve_congr _ _ _ (Filter.Eventually.mono (hs.mem_nhds ht) hvel),
    ← alongCurveWithin_univ, alongCurveWithin_affineUnitFS_local, derivWithin_univ,
    derivWithin_univ, hode t ht, map_zero]

private theorem inner_curvatureTensor_affineUnitFS_zero {d : ℕ}
    (u0 v0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
    let J₀ := ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) (0 : Fin d → ℂ)
    inner ℝ ((leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).curvatureTensor 0 u0 v0 v0) u0 =
      (1 / 4 : ℝ) * (‖u0‖ ^ 2 * ‖v0‖ ^ 2 - inner ℝ u0 v0 ^ 2) +
        (3 / 4 : ℝ) * inner ℝ (J₀ u0) v0 ^ 2 := by
  let J₀ := ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) (0 : Fin d → ℂ)
  have hJ_skew (x y : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
      inner ℝ (J₀ x) y = -inner ℝ x (J₀ y) := by
    change (affineUnitFSMetric d).inner 0 (J₀ x) y = -(affineUnitFSMetric d).inner 0 x (J₀ y)
    rw [affineUnitFSMetric_inner, affineUnitFSMetric_inner]
    have hx : tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 (J₀ x) =
        Complex.I • tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 x :=
      ofComplexManifold_apply (E := Fin d → ℂ) 0 x
    have hy : tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 (J₀ y) =
        Complex.I • tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 y :=
      ofComplexManifold_apply (E := Fin d → ℂ) 0 y
    rw [hx, hy, fsMetric_def, fsMetric_def, fsHerm_smul_left, fsHerm_smul_right, Complex.conj_I]
    simp [Complex.mul_re]
  have hJvv : inner ℝ (J₀ v0) v0 = 0 := by
    have h := hJ_skew v0 v0
    have hc : inner ℝ v0 (J₀ v0) = inner ℝ (J₀ v0) v0 := real_inner_comm _ _
    linarith
  have hJu_Jv : inner ℝ (J₀ v0) u0 = -inner ℝ (J₀ u0) v0 := by
    rw [hJ_skew v0 u0, real_inner_comm v0 (J₀ u0)]
  have hJ_u_u : inner ℝ (J₀ u0) u0 = 0 := by
    have h := hJ_skew u0 u0
    have hc : inner ℝ u0 (J₀ u0) = inner ℝ (J₀ u0) u0 := real_inner_comm _ _
    linarith
  change inner ℝ
    ((leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).curvatureTensor 0 u0 v0 v0) u0 = _
  rw [curvatureTensor_affineUnitFS_zero u0 v0 v0]
  change inner ℝ (((4 : ℝ)⁻¹ * inner ℝ v0 v0) • u0 - ((4 : ℝ)⁻¹ * inner ℝ u0 v0) • v0 +
      ((4 : ℝ)⁻¹ * inner ℝ (J₀ v0) v0) • J₀ u0 -
      ((4 : ℝ)⁻¹ * inner ℝ (J₀ u0) v0) • J₀ v0 -
      ((2 : ℝ)⁻¹ * inner ℝ (J₀ u0) v0) • J₀ v0) u0 = _
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hJvv, hJu_Jv, hJ_u_u, real_inner_comm v0 u0]
  ring

private theorem unitCPJ_mfderiv_unitCPAffineMap {d : ℕ} (i : Fin (d + 1)) (z : Fin d → ℂ)
    (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    unitCPJ (unitCPAffineMap i z)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) z w) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) z
        (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) z w) := by
  have hf := isLocalDiffeomorph_affineChart_symm (d := d) i
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr
    (hf.contMDiff.mdifferentiable (by simp))
  have hcomm := (isPseudoholomorphic_iff.mp hJ z).mfderiv_apply_commute w
  have ha := (hf.restrictScalars ℝ).contMDiff.mdifferentiable (by simp) z
  have hmf (x : TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) z x =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (WithMetric.toWithMetric (fubiniStudyUnitMetric d))
          ((affineChart (K := ℂ) i).symm z)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (affineChart (K := ℂ) i).symm z x) := by
    have hc := mfderiv_comp z
      (WithMetric.hasMFDerivAt_toWithMetric (g := fubiniStudyUnitMetric d)
        ((affineChart (K := ℂ) i).symm z)).mdifferentiableAt ha
    change mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric (fubiniStudyUnitMetric d) ∘ (affineChart (K := ℂ) i).symm) z x = _
    rw [hc, ContinuousLinearMap.comp_apply]
  rw [unitCPJ_def (unitCPAffineMap i z), hmf w, hmf,
    unitCPAffineMap_def, WithMetric.ofWithMetric_toWithMetric,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, hcomm]

private theorem unitCP_inner_curvatureTensor_affine_zero {d : ℕ}
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap (d := d) 0 0)) :
    inner ℝ
      ((leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)).curvatureTensor
        (unitCPAffineMap (d := d) 0 0) u v v) u =
      (1 / 4 : ℝ) * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) +
        (3 / 4 : ℝ) * inner ℝ (unitCPJ (unitCPAffineMap (d := d) 0 0) u) v ^ 2 := by
  have hψ_isom := isLocalRiemannianIsometry_unitCPAffineMap_local (d := d) 0
  obtain ⟨u0, rfl⟩ := (hψ_isom.isInvertible_mfderiv 0).surjective u
  obtain ⟨v0, rfl⟩ := (hψ_isom.isInvertible_mfderiv 0).surjective v
  have hcurv := hψ_isom.inner_curvatureTensor_mfderiv (x := (0 : Fin d → ℂ)) u0 v0 v0 u0
  have hnu : ‖mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap (d := d) 0) 0 u0‖ ^ 2 =
      ‖u0‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hψ_isom.inner_mfderiv, real_inner_self_eq_norm_sq]
  have hnv : ‖mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap (d := d) 0) 0 v0‖ ^ 2 =
      ‖v0‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hψ_isom.inner_mfderiv, real_inner_self_eq_norm_sq]
  have huv := hψ_isom.inner_mfderiv (x := (0 : Fin d → ℂ)) u0 v0
  have hJuv :
      inner ℝ (unitCPJ (unitCPAffineMap (d := d) 0 0)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap (d := d) 0) 0 u0))
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap (d := d) 0) 0 v0) =
      inner ℝ (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) 0 u0) v0 := by
    rw [unitCPJ_mfderiv_unitCPAffineMap, hψ_isom.inner_mfderiv]
  rw [hcurv, hnu, hnv, huv, hJuv]
  exact inner_curvatureTensor_affineUnitFS_zero u0 v0

end LocalAffineInstances

/-- **Exact curvature inner-product formula on `UnitCurvatureCP d`**:
`⟪R(u, v) v, u⟫ = (1 / 4) (‖u‖² ‖v‖² - ⟪u, v⟫²) + (3 / 4) ⟪J u, v⟫²`. -/
theorem unitCP_inner_curvatureTensor_eq {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    inner ℝ
      ((leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)).curvatureTensor p u v v) u =
      (1 / 4 : ℝ) * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) +
        (3 / 4 : ℝ) * inner ℝ (unitCPJ p u) v ^ 2 := by
  obtain ⟨U, rfl⟩ := exists_unitaryUnitCP_eq p
  let Φ := unitaryUnitCP d U
  obtain ⟨u_base, rfl⟩ :=
    (Φ.isLocalRiemannianIsometry.isInvertible_mfderiv (unitCPBasepoint d)).surjective u
  obtain ⟨v_base, rfl⟩ :=
    (Φ.isLocalRiemannianIsometry.isInvertible_mfderiv (unitCPBasepoint d)).surjective v
  rw [Φ.isLocalRiemannianIsometry.inner_curvatureTensor_mfderiv,
    Φ.norm_mfderiv, Φ.norm_mfderiv, Φ.inner_mfderiv,
    ← mfderiv_unitaryUnitCP_unitCPJ, Φ.inner_mfderiv]
  have hψ0 : unitCPBasepoint d = unitCPAffineMap (d := d) 0 0 :=
    (unitCPAffineMap_zero_apply_zero d).symm
  revert u_base v_base; rw [hψ0]; intro u_base v_base
  exact unitCP_inner_curvatureTensor_affine_zero u_base v_base

private theorem gram_det_pos_of_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hlin : LinearIndependent ℝ ![u, v]) :
    0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := by
  have hu : u ≠ 0 := hlin.ne_zero (0 : Fin 2)
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hne : ‖u‖ ^ 2 • v - inner ℝ u v • u ≠ 0 := by
    intro h0
    have hcomb : ∑ i : Fin 2, (![-inner ℝ u v, ‖u‖ ^ 2] i) • (![u, v] i) = 0 := by
      rw [Fin.sum_univ_two]
      simpa [sub_eq_add_neg, add_comm] using h0
    have h1 := Fintype.linearIndependent_iff.mp hlin _ hcomb (1 : Fin 2)
    change ‖u‖ ^ 2 = 0 at h1
    linarith
  have hpos : 0 < ‖‖u‖ ^ 2 • v - inner ℝ u v • u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [← real_inner_self_eq_norm_sq] at hpos
  have hvu : inner ℝ v u = inner ℝ u v := real_inner_comm u v
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hvu] at hpos
  have hfac : 0 < ‖u‖ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) := by
    nlinarith [hpos]
  nlinarith

/-- **Exact sectional curvature formula on `UnitCurvatureCP d`**:
`K(u, v) = 1 / 4 + (3 / 4) * ⟪J u, v⟫² / (‖u‖² ‖v‖² - ⟪u, v⟫²)`. -/
theorem unitCP_sectionalCurvature_eq {d : ℕ} (p : UnitCurvatureCP d)
    {u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p} (hlin : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)) p u v =
      1 / 4 + (3 / 4) * (inner ℝ (unitCPJ p u) v ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2)) := by
  have hden_pos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := gram_det_pos_of_linearIndependent hlin
  rw [CovariantDerivative.sectionalCurvature_apply, Matrix.real_det_gram_fin_two,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, unitCP_inner_curvatureTensor_eq]
  field_simp [hden_pos.ne']

/-- **Quarter-pinching bounds on `UnitCurvatureCP d`**: `1 / 4 ≤ K(u, v) ≤ 1`. -/
theorem unitCP_sectionalCurvature_bounds {d : ℕ} (p : UnitCurvatureCP d)
    {u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p} (hlin : LinearIndependent ℝ ![u, v]) :
    let K := (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)) p u v
    (1 / 4 : ℝ) ≤ K ∧ K ≤ 1 := by
  intro K
  have hden_pos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := gram_det_pos_of_linearIndependent hlin
  have hcs : inner ℝ u v ^ 2 + inner ℝ (unitCPJ p u) v ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have hv_decomp : 0 ≤
        ‖‖u‖ ^ 2 • v - inner ℝ u v • u - inner ℝ (unitCPJ p u) v • unitCPJ p u‖ ^ 2 :=
      sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at hv_decomp
    have hJu_u : inner ℝ (unitCPJ p u) u = 0 := inner_unitCPJ_self p u
    have hu_Ju : inner ℝ u (unitCPJ p u) = 0 := (real_inner_comm _ _).trans hJu_u
    have hvu : inner ℝ v u = inner ℝ u v := real_inner_comm _ _
    have hvJu : inner ℝ v (unitCPJ p u) = inner ℝ (unitCPJ p u) v := real_inner_comm _ _
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_unitCPJ,
      hJu_u, hu_Ju, hvu, hvJu] at hv_decomp
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hlin.ne_zero (0 : Fin 2)))
    have hfac :
        0 ≤ ‖u‖ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 - inner ℝ (unitCPJ p u) v ^ 2) := by
      nlinarith [hv_decomp]
    nlinarith
  have hfrac_nn : 0 ≤ inner ℝ (unitCPJ p u) v ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) :=
    div_nonneg (sq_nonneg _) hden_pos.le
  have hfrac_le : inner ℝ (unitCPJ p u) v ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) ≤ 1 := by
    rw [div_le_one hden_pos]; linarith
  dsimp only [K]
  rw [unitCP_sectionalCurvature_eq p hlin]
  exact ⟨by linarith, by linarith⟩

/-- **Holomorphic sectional curvature equals `1`**: for any nonzero tangent vector `u`,
`K(u, J u) = 1`. -/
theorem unitCP_sectionalCurvature_holomorphic {d : ℕ} (p : UnitCurvatureCP d)
    {u : TangentSpace 𝓘(ℝ, Fin d → ℂ) p} (hu : u ≠ 0) :
    (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)) p u (unitCPJ p u) = 1 := by
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have huJu : inner ℝ u (unitCPJ p u) = 0 := by rw [real_inner_comm, inner_unitCPJ_self]
  have hJuu : inner ℝ (unitCPJ p u) u = 0 := inner_unitCPJ_self p u
  have hlin : LinearIndependent ℝ ![u, unitCPJ p u] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 • u + g 1 • unitCPJ p u = 0 := by simpa [Fin.sum_univ_two] using hg
    have hi0 := congrArg (fun x ↦ inner ℝ x u) h0
    have hi1 := congrArg (fun x ↦ inner ℝ x (unitCPJ p u)) h0
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
      hJuu, huJu, norm_unitCPJ, mul_zero, add_zero, zero_add] at hi0 hi1
    intro i; fin_cases i
    · exact (mul_eq_zero.mp hi0).resolve_right hu_pos.ne'
    · exact (mul_eq_zero.mp hi1).resolve_right hu_pos.ne'
  rw [unitCP_sectionalCurvature_eq p hlin, norm_unitCPJ, huJu, inner_unitCPJ_unitCPJ,
    real_inner_self_eq_norm_sq]
  field_simp [hu_pos.ne']
  ring

/-- **Totally real sectional curvature equals `1 / 4`**: when `⟪J u, v⟫ = 0`, `K(u, v) = 1 / 4`. -/
theorem unitCP_sectionalCurvature_totallyReal {d : ℕ} (p : UnitCurvatureCP d)
    {u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p} (hlin : LinearIndependent ℝ ![u, v])
    (hreal : inner ℝ (unitCPJ p u) v = 0) :
    (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)) p u v = 1 / 4 := by
  rw [unitCP_sectionalCurvature_eq p hlin, hreal]
  ring

end AffineChartAndCurvature

end ComplexProjective
