/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Geometry.Riemannian.LatticeTorus
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace

/-!
# Lattice Flat Tori: Covering Map and Lattice Riemannian Metric

This module specializes the canonical lattice flat torus carrier `UnitAddTorus.LatticeTorus`
(from `PaperLib.Geometry.Riemannian.LatticeTorus`) to invertible real matrices
$B \in \mathrm{GL}_d(\mathbb{R})$ via `mulVecEuclideanCLE hB`, providing the matrix-indexed
lattice covering map `latticeCoveringMap B`, flat metric `latticeFlatMetric hB`, compact carrier
`LatticeFlatTorus hB`, topological covering lifting, local Riemannian isometry, and vanishing
scalar curvature properties under standard Lean axioms.

## Main declarations

* `UnitAddTorus.TorusModel`: canonical smooth boundaryless model with corners
  `ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)` for `UnitAddTorus (Fin d)`.
* `UnitAddTorus.mulVecEuclideanCLM`, `UnitAddTorus.mulVecEuclideanCLE`,
  `UnitAddTorus.adjoint_mulVecEuclideanCLM`: real `d × d` matrix action as continuous linear map
  and equivalence on `EuclideanSpace ℝ (Fin d)`.
* `UnitAddTorus.latticeCoveringMap`: the lattice covering projection `x ↦ π(B⁻¹ x)` from
  `EuclideanSpace ℝ (Fin d)` onto `UnitAddTorus (Fin d)`.
* `UnitAddTorus.surjective_latticeCoveringMap`,
  `UnitAddTorus.isLocalDiffeomorph_latticeCoveringMap`,
  `UnitAddTorus.hasMFDerivAt_latticeCoveringMap`,
  `UnitAddTorus.mfderiv_latticeCoveringMap_apply`,
  `UnitAddTorus.contMDiff_iff_contDiff_comp_latticeCoveringMap`,
  `UnitAddTorus.isCoveringMap_ofEuclidean`,
  `UnitAddTorus.isCoveringMap_latticeCoveringMap`,
  `UnitAddTorus.existsUnique_continuousMap_lift_latticeCoveringMap`: local diffeomorphism,
  differential `B⁻¹`, smoothness lifting, and unique covering lifting along `latticeCoveringMap B`.
* `UnitAddTorus.latticeFlatMetric`, `UnitAddTorus.LatticeFlatTorus`,
  `UnitAddTorus.latticeFlatMetric_inner`, `UnitAddTorus.latticeFlatMetric_inner_eq_dotProduct`,
  `UnitAddTorus.latticeFlatMetric_one`, `UnitAddTorus.latticeFlatMetric_smul`,
  `UnitAddTorus.latticeCoveringMapLift`,
  `UnitAddTorus.isLocalRiemannianIsometry_latticeCoveringMapLift`,
  `UnitAddTorus.scalarCurvature_latticeFlatMetric`: lattice flat metric `g_B`, compact carrier
  `LatticeFlatTorus hB`, scaling under `B ↦ c • B`, local Riemannian isometry of
  `latticeCoveringMapLift hB`, and vanishing scalar curvature.

## References

* Chiu-Yen Kao, Braxton Osting, Jackson C. Turner, *Flat tori with large Laplacian eigenvalues
  in dimensions up to eight*, arXiv:2202.08351 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Function Matrix Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Real Topology

namespace UnitAddTorus

/-- The canonical smooth boundaryless model with corners for `UnitAddTorus (Fin d)`. -/
abbrev TorusModel (d : ℕ) := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)

/-! ### Continuous linear helpers for real matrices on Euclidean space -/

section MatrixLinear

variable {d : ℕ}

private lemma mulVec_inv_mulVec {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (v : Fin d → ℝ) :
    B⁻¹ *ᵥ (B *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), one_mulVec]

private lemma mulVec_mulVec_inv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (v : Fin d → ℝ) :
    B *ᵥ (B⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), one_mulVec]

/-- Multiplication by a real `d × d` matrix as a continuous linear map `ℝ^d →L[ℝ] ℝ^d` on
`EuclideanSpace ℝ (Fin d)`. -/
def mulVecEuclideanCLM (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (Matrix.toLin' M).toContinuousLinearMap).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

/-- Unfolding formula for `UnitAddTorus.mulVecEuclideanCLM`. -/
theorem mulVecEuclideanCLM_def (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mulVecEuclideanCLM M x = (EuclideanSpace.equiv (Fin d) ℝ).symm (M *ᵥ x.ofLp) := (rfl)

@[simp]
theorem mulVecEuclideanCLM_ofLp (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (mulVecEuclideanCLM M x).ofLp = M *ᵥ x.ofLp := (rfl)

@[simp]
theorem mulVecEuclideanCLM_one : mulVecEuclideanCLM (1 : Matrix (Fin d) (Fin d) ℝ) =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext x i; simp

@[simp]
theorem mulVecEuclideanCLM_mul (M N : Matrix (Fin d) (Fin d) ℝ) :
    mulVecEuclideanCLM (M * N) = (mulVecEuclideanCLM M).comp (mulVecEuclideanCLM N) := by
  ext x i; simp [Matrix.mulVec_mulVec]

/-- The Hilbert-space adjoint of `mulVecEuclideanCLM M` is `mulVecEuclideanCLM Mᵀ`. -/
theorem adjoint_mulVecEuclideanCLM (M : Matrix (Fin d) (Fin d) ℝ) :
    ContinuousLinearMap.adjoint (mulVecEuclideanCLM M) = mulVecEuclideanCLM Mᵀ := by
  refine ContinuousLinearMap.ext fun b ↦ ext_inner_left ℝ fun a ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecEuclideanCLM_ofLp, star_trivial]
  rw [← Matrix.vecMul_transpose M a.ofLp, dotProduct_comm b.ofLp, ← Matrix.dotProduct_mulVec,
    dotProduct_comm]

/-- Continuous linear equivalence induced on `EuclideanSpace ℝ (Fin d)` by a matrix `B` with
`B.det ≠ 0`. -/
def mulVecEuclideanCLE {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (mulVecEuclideanCLM B) (mulVecEuclideanCLM B⁻¹)
    (by ext x i; exact congrFun (mulVec_mulVec_inv hB x.ofLp) i)
    (by ext x i; exact congrFun (mulVec_inv_mulVec hB x.ofLp) i)

@[simp]
theorem coe_mulVecEuclideanCLE {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    (mulVecEuclideanCLE hB : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      mulVecEuclideanCLM B := (rfl)

@[simp]
theorem coe_symm_mulVecEuclideanCLE {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    ((mulVecEuclideanCLE hB).symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      mulVecEuclideanCLM B⁻¹ := (rfl)

end MatrixLinear

/-! ### Lattice covering map and topological covering property -/

section Covering

variable {d : ℕ}

/-- The lattice covering map `π_B : ℝ^d → 𝕋^d` defined by `π_B(x) = π(B⁻¹ x)`. -/
def latticeCoveringMap (B : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus (Fin d) :=
  ofEuclidean d (mulVecEuclideanCLM B⁻¹ x)

/-- Definition unfolding lemma for `UnitAddTorus.latticeCoveringMap`. -/
theorem latticeCoveringMap_def (B : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    latticeCoveringMap B x = ofEuclidean d (mulVecEuclideanCLM B⁻¹ x) := (rfl)

@[simp]
theorem latticeCoveringMap_apply (B : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    latticeCoveringMap B x i = ((B⁻¹ *ᵥ x.ofLp) i : UnitAddCircle) := by
  rw [latticeCoveringMap_def, ofEuclidean_apply]; rfl

@[simp]
theorem latticeCoveringMap_one :
    latticeCoveringMap (1 : Matrix (Fin d) (Fin d) ℝ) = ofEuclidean d := by
  ext x i; simp

@[simp]
theorem latticeCoveringMap_zero (B : Matrix (Fin d) (Fin d) ℝ) :
    latticeCoveringMap B 0 = 0 := by
  ext i; simp [latticeCoveringMap]

@[simp]
theorem latticeCoveringMap_add (B : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    latticeCoveringMap B (x + y) = latticeCoveringMap B x + latticeCoveringMap B y := by
  rw [latticeCoveringMap_def, map_add, ofEuclidean_add]; rfl

@[simp]
theorem latticeCoveringMap_sub (B : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    latticeCoveringMap B (x - y) = latticeCoveringMap B x - latticeCoveringMap B y := by
  rw [latticeCoveringMap_def, map_sub, ofEuclidean_sub]; rfl

@[simp]
theorem latticeCoveringMap_neg (B : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    latticeCoveringMap B (-x) = -latticeCoveringMap B x := by
  rw [latticeCoveringMap_def, map_neg, ofEuclidean_neg]; rfl

/-- Applying `latticeCoveringMap B` to `B y` recovers `ofEuclidean d y` when `B.det ≠ 0`. -/
theorem latticeCoveringMap_mulVec_of_det_ne_zero {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    latticeCoveringMap B (mulVecEuclideanCLM B y) = ofEuclidean d y := by
  rw [latticeCoveringMap_def]
  change ofEuclidean d ((mulVecEuclideanCLE hB).symm (mulVecEuclideanCLE hB y)) = ofEuclidean d y
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Expression of `latticeCoveringMap B` as `ofEuclidean d ∘ mulVecEuclideanCLM B⁻¹`. -/
theorem latticeCoveringMap_eq_ofEuclidean_comp {B : Matrix (Fin d) (Fin d) ℝ} :
    latticeCoveringMap B = ofEuclidean d ∘ mulVecEuclideanCLM B⁻¹ := (rfl)

/-- For `B.det ≠ 0`, `latticeCoveringMap B : ℝ^d → 𝕋^d` is surjective. -/
theorem surjective_latticeCoveringMap {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    Surjective (latticeCoveringMap B) :=
  (surjective_ofEuclidean d).comp (mulVecEuclideanCLE hB).symm.surjective

/-- The lattice covering map `latticeCoveringMap B` is continuous. -/
theorem continuous_latticeCoveringMap (B : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (latticeCoveringMap B) :=
  (continuous_ofEuclidean d).comp (mulVecEuclideanCLM B⁻¹).continuous

/-- The lattice covering map `latticeCoveringMap B` is `C^k` for every smoothness exponent. -/
theorem contMDiff_latticeCoveringMap (B : Matrix (Fin d) (Fin d) ℝ) (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) k (latticeCoveringMap B) :=
  (contMDiff_ofEuclidean k).comp (mulVecEuclideanCLM B⁻¹).contMDiff

/-- At every `x ∈ ℝ^d`, the manifold derivative of `latticeCoveringMap B` is
`(Matrix.toLin' B⁻¹) ∘ EuclideanSpace.equiv (Fin d) ℝ`. -/
theorem hasMFDerivAt_latticeCoveringMap (B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMap B) x
      ((Matrix.toLin' B⁻¹).toContinuousLinearMap.comp
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap) := by
  have hc := (hasMFDerivAt_ofEuclidean (mulVecEuclideanCLM B⁻¹ x)).comp x
    (mulVecEuclideanCLM B⁻¹).hasMFDerivAt
  refine hc.congr_mfderiv ?_
  exact ContinuousLinearMap.ext fun _ ↦ rfl

/-- The manifold derivative of `latticeCoveringMap B` at `x` applied to `v` is `B⁻¹ *ᵥ v.ofLp`. -/
@[simp]
theorem mfderiv_latticeCoveringMap_apply (B : Matrix (Fin d) (Fin d) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMap B) x v =
      B⁻¹ *ᵥ v.ofLp := by
  rw [(hasMFDerivAt_latticeCoveringMap B x).mfderiv]; rfl

/-- For `B.det ≠ 0`, `latticeCoveringMap B : ℝ^d → 𝕋^d` is a `C^k` local diffeomorphism for every
smoothness exponent `k : ℕ∞ω`. -/
theorem isLocalDiffeomorph_latticeCoveringMap {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (k : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) k (latticeCoveringMap B) := by
  intro x
  have hΦ := ((mulVecEuclideanCLE hB).symm.toContDiffDiffeomorph k).isLocalDiffeomorph x
  rw [ContinuousLinearEquiv.coe_toContDiffDiffeomorph] at hΦ
  exact hΦ.comp _ _ ((isLocalDiffeomorph_ofEuclidean k) (mulVecEuclideanCLM B⁻¹ x))

/-- A map `u : UnitAddTorus (Fin d) → F` is `C^k` if and only if `u ∘ latticeCoveringMap B` is `C^k`
whenever `B.det ≠ 0`. -/
theorem contMDiff_iff_contDiff_comp_latticeCoveringMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ∞ω} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {u : UnitAddTorus (Fin d) → F} :
    ContMDiff (TorusModel d) 𝓘(ℝ, F) k u ↔ ContDiff ℝ k (u ∘ latticeCoveringMap B) := by
  rw [← contMDiff_iff_contDiff,
    (isLocalDiffeomorph_latticeCoveringMap hB k).contMDiff_comp_iff
      (surjective_latticeCoveringMap hB) le_rfl]

/-- The standard unit covering map `ofEuclidean d : ℝ^d → 𝕋^d` is a topological covering map. -/
theorem isCoveringMap_ofEuclidean (d : ℕ) : IsCoveringMap (ofEuclidean d) := by
  let φ : EuclideanSpace ℝ (Fin d) →+ UnitAddTorus (Fin d) :=
    { toFun := ofEuclidean d
      map_zero' := ofEuclidean_zero
      map_add' := ofEuclidean_add }
  have hquot : Topology.IsQuotientMap φ :=
    (isLocalDiffeomorph_ofEuclidean (n := d) 1).isOpenMap.isQuotientMap
      (continuous_ofEuclidean d) (surjective_ofEuclidean d)
  have hdisc : IsDiscrete (φ.ker : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    refine ⟨Metric.ball x (1 / 2), Metric.isOpen_ball, ?_⟩
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨hyB, hyker⟩
      have hsub : ofEuclidean d (y - x) = 0 := φ.ker.sub_mem hyker hx
      have hdist : ‖y - x‖ < 1 / 2 := by simpa [dist_eq_norm] using hyB
      suffices y = x by simp [this]
      apply (EuclideanSpace.equiv (Fin d) ℝ).injective
      ext i
      have hi : ((y - x).ofLp i : AddCircle (1 : ℝ)) = 0 := by
        simpa [ofEuclidean_apply] using congrFun hsub i
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hi)
      have h1 : |(y - x).ofLp i| ≤ ‖y - x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
      have hk_abs : |(k : ℝ)| < 1 := by
        simpa [← hk, zsmul_eq_mul] using (by linarith : |(y - x).ofLp i| < 1)
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk_abs)
      have h0 : (y - x).ofLp i = 0 := by rw [← hk, hk0, zero_zsmul]
      rw [PiLp.sub_apply, sub_eq_zero] at h0
      exact h0
    · rintro rfl
      exact ⟨Metric.mem_ball_self (by norm_num), hx⟩
  exact (hquot.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom hdisc).isCoveringMap

/-- For `B.det ≠ 0`, `latticeCoveringMap B : ℝ^d → 𝕋^d` is a topological covering map. -/
theorem isCoveringMap_latticeCoveringMap {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    IsCoveringMap (latticeCoveringMap B) :=
  (isCoveringMap_ofEuclidean d).comp_homeomorph (mulVecEuclideanCLE hB).symm.toHomeomorph

/-- Unique continuous lifting property along `latticeCoveringMap B` for any continuous map from
a simply connected, locally path-connected space `Y`. -/
theorem existsUnique_continuousMap_lift_latticeCoveringMap {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (f : C(Y, UnitAddTorus (Fin d))) (y₀ : Y)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : latticeCoveringMap B x₀ = f y₀) :
    ∃! F : C(Y, EuclideanSpace ℝ (Fin d)), F y₀ = x₀ ∧ latticeCoveringMap B ∘ F = f :=
  (isCoveringMap_latticeCoveringMap hB).existsUnique_continuousMap_lifts f y₀ x₀ hx₀

end Covering

/-! ### Lattice flat Riemannian metric and `LatticeFlatTorus` carrier -/

section LatticeMetric

variable {d : ℕ}

/-- The smooth flat Riemannian metric `g_B` on `UnitAddTorus (Fin d)`, specializing the canonical
`UnitAddTorus.latticeMetric` to the invertible matrix `B` via `mulVecEuclideanCLE hB`. -/
abbrev latticeFlatMetric {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    Bundle.ContMDiffRiemannianMetric (TorusModel d) ∞ (Fin d → ℝ)
      (fun x : UnitAddTorus (Fin d) ↦ TangentSpace (TorusModel d) x) :=
  latticeMetric (mulVecEuclideanCLE hB)

/-- Evaluation of `latticeFlatMetric hB`: `(g_B)_z(v, w) = ∑ i, (B *ᵥ v) i * (B *ᵥ w) i`. -/
theorem latticeFlatMetric_inner {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (x : UnitAddTorus (Fin d)) (v w : Fin d → ℝ) :
    (latticeFlatMetric hB).inner x v w = ∑ i, (B *ᵥ v) i * (B *ᵥ w) i := by
  rw [latticeFlatMetric, latticeMetric_inner, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, mul_comm]
  rfl

/-- Quadratic-form expression `(g_B)_z(v, w) = v ⬝ᵥ ((Bᵀ * B) *ᵥ w)`. -/
theorem latticeFlatMetric_inner_eq_dotProduct {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (x : UnitAddTorus (Fin d)) (v w : Fin d → ℝ) :
    (latticeFlatMetric hB).inner x v w = v ⬝ᵥ ((Bᵀ * B) *ᵥ w) := by
  rw [latticeFlatMetric_inner]
  calc ∑ i, (B *ᵥ v) i * (B *ᵥ w) i
      = ∑ i, (∑ j, B i j * v j) * (∑ k, B i k * w k) := rfl
    _ = ∑ i, ∑ j, ∑ k, v j * ((B i j * B i k) * w k) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j, ∑ i, ∑ k, v j * ((B i j * B i k) * w k) := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, v j * ((B i j * B i k) * w k) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = v ⬝ᵥ ((Bᵀ * B) *ᵥ w) := by
        simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]

@[simp]
theorem latticeFlatMetric_one (d : ℕ) :
    latticeFlatMetric (d := d) (by simp : (1 : Matrix (Fin d) (Fin d) ℝ).det ≠ 0) =
      flatMetric d := by
  ext x v w
  let v' : Fin d → ℝ := v
  let w' : Fin d → ℝ := w
  exact (latticeFlatMetric_inner (by simp) x v' w').trans (by
    simp only [Matrix.one_mulVec]; exact (flatMetric_inner x v' w').symm)

/-- Metric scaling under lattice dilation `B ↦ c • B`. -/
theorem latticeFlatMetric_smul {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {c : ℝ}
    (hcB : (c • B).det ≠ 0) (x : UnitAddTorus (Fin d)) (v w : Fin d → ℝ) :
    (latticeFlatMetric hcB).inner x v w = c ^ 2 * (latticeFlatMetric hB).inner x v w := by
  rw [latticeFlatMetric_inner, latticeFlatMetric_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  ring

/-- The compact smooth boundaryless lattice flat torus `(𝕋^d, g_B)`, specializing the canonical
`UnitAddTorus.LatticeTorus` carrier to `mulVecEuclideanCLE hB`. -/
abbrev LatticeFlatTorus {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :=
  LatticeTorus (mulVecEuclideanCLE hB)

/-- Tangent inner product on `LatticeFlatTorus hB`. -/
theorem inner_latticeTorus {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (x : LatticeFlatTorus hB) (v w : TangentSpace (TorusModel d) x) :
    inner ℝ v w = ∑ i, (B *ᵥ (v : Fin d → ℝ)) i * (B *ᵥ (w : Fin d → ℝ)) i := by
  rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply]
  exact latticeFlatMetric_inner hB x.ofWithMetric v w

/-- Tangent inner product on `LatticeFlatTorus hB` expressed via `mulVecEuclideanCLM B`. -/
theorem inner_latticeTorus_eq_euclidean {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (x : LatticeFlatTorus hB) (v w : TangentSpace (TorusModel d) x) :
    inner ℝ v w =
      inner ℝ (mulVecEuclideanCLM B ((EuclideanSpace.equiv (Fin d) ℝ).symm v))
        (mulVecEuclideanCLM B ((EuclideanSpace.equiv (Fin d) ℝ).symm w)) := by
  rw [inner_latticeTorus, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]
  rfl

/-- Squared tangent norm on `LatticeFlatTorus hB`. -/
theorem norm_sq_latticeTorus {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (x : LatticeFlatTorus hB) (v : TangentSpace (TorusModel d) x) :
    ‖v‖ ^ 2 = ∑ i, (B *ᵥ (v : Fin d → ℝ)) i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_latticeTorus]
  simp [sq]

/-- Lifted lattice covering projection `ℝ^d → LatticeFlatTorus hB`, delegating to
`UnitAddTorus.mkLatticeTorus (mulVecEuclideanCLE hB)`. -/
def latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : LatticeFlatTorus hB :=
  mkLatticeTorus (mulVecEuclideanCLE hB) x

/-- Definition unfolding lemma for `UnitAddTorus.latticeCoveringMapLift`. -/
theorem latticeCoveringMapLift_def {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    latticeCoveringMapLift hB x =
      WithMetric.toWithMetric (latticeFlatMetric hB) (latticeCoveringMap B x) := by
  rw [latticeCoveringMapLift, mkLatticeTorus_apply, ofLattice_eq_ofEuclidean]
  rfl

/-- Expression of `latticeCoveringMapLift hB` as
`(WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) ∘ mulVecEuclideanCLM B⁻¹`. -/
theorem latticeCoveringMapLift_eq_ofEuclidean_comp {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    latticeCoveringMapLift hB =
      (WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) ∘
        mulVecEuclideanCLM B⁻¹ := by
  funext x
  rw [latticeCoveringMapLift_def, latticeCoveringMap_eq_ofEuclidean_comp]
  rfl

@[simp]
theorem ofWithMetric_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    (latticeCoveringMapLift hB x).ofWithMetric = latticeCoveringMap B x := by
  rw [latticeCoveringMapLift_def]

/-- Evaluating `latticeCoveringMapLift hB` at `B y` recovers `toWithMetric (ofEuclidean d y)`. -/
theorem latticeCoveringMapLift_mulVec {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    latticeCoveringMapLift hB (mulVecEuclideanCLM B y) =
      WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y) := by
  rw [latticeCoveringMapLift_def, latticeCoveringMap_mulVec_of_det_ne_zero hB y]

/-- `latticeCoveringMapLift hB` is `C^k` for every smoothness exponent `k : ℕ∞ω`. -/
theorem contMDiff_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) k (latticeCoveringMapLift hB) :=
  contMDiff_mkLatticeTorus (mulVecEuclideanCLE hB) k

/-- Surjectivity of `latticeCoveringMapLift hB : ℝ^d → LatticeFlatTorus hB`. -/
theorem surjective_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    Surjective (latticeCoveringMapLift hB) :=
  surjective_mkLatticeTorus (mulVecEuclideanCLE hB)

/-- Manifold derivative of `latticeCoveringMapLift hB` at `x`. -/
theorem hasMFDerivAt_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMapLift hB) x
      ((Matrix.toLin' B⁻¹).toContinuousLinearMap.comp
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap) := by
  refine (hasMFDerivAt_mkLatticeTorus (mulVecEuclideanCLE hB) x).congr_mfderiv ?_
  ext v i
  rfl

/-- The manifold derivative of `latticeCoveringMapLift hB` at `x` applied to `v` is
`B⁻¹ *ᵥ v.ofLp`. -/
@[simp]
theorem mfderiv_latticeCoveringMapLift_apply {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (x v : EuclideanSpace ℝ (Fin d)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMapLift hB) x v =
      B⁻¹ *ᵥ v.ofLp := by
  rw [(hasMFDerivAt_latticeCoveringMapLift hB x).mfderiv]; rfl

/-- `latticeCoveringMapLift hB` is a `C^k` local diffeomorphism for every `k : ℕ∞ω`. -/
theorem isLocalDiffeomorph_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (k : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) k
      (latticeCoveringMapLift hB) :=
  isLocalDiffeomorph_mkLatticeTorus (mulVecEuclideanCLE hB) k

/-- The lifted covering map `latticeCoveringMapLift hB : ℝ^d → LatticeFlatTorus hB` is a smooth
local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_latticeCoveringMapLift {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
      (latticeCoveringMapLift hB) :=
  isLocalRiemannianIsometry_mkLatticeTorus (mulVecEuclideanCLE hB)

/-- The lattice flat torus `LatticeFlatTorus hB` has identically zero scalar curvature. -/
theorem scalarCurvature_latticeFlatMetric {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (x : UnitAddTorus (Fin d)) :
    (latticeFlatMetric hB).scalarCurvature x = 0 :=
  scalarCurvature_latticeMetric (mulVecEuclideanCLE hB) x

end LatticeMetric

end UnitAddTorus
