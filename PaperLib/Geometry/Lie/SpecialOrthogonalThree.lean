module

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Geometry.Riemannian.ProjectiveRoundMetric
public import PaperLib.Topology.Covering.DoubleCover
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import TauCeti.Topology.Algebra.OrthogonalGroup
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# The Special Orthogonal Group `SO(3)`, Quaternionic Double Cover, and Stiefel Model

This module develops the topological, analytic-manifold, and Lie-group structures on the
three-dimensional special orthogonal group `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, bridging
Hamilton's unit quaternions, real projective `3`-space, and orthonormal `2`-frames:

1. **Quaternionic double cover and quotient presentation**:
   `Quaternion.finFourLinearIsometryEquiv` identifies `EuclideanSpace ℝ (Fin 4)` isometrically
   with `ℍ[ℝ]`; `Quaternion.toSO3Hom_surjective`, `Quaternion.continuous_toSO3Hom`,
   `Quaternion.unitaryQuotientKerToSO3`, `Quaternion.isCoveringMap_toSO3Hom`, and
   `Quaternion.isDoubleCover_toSO3Hom` prove that
   `Quaternion.toSO3Hom : unitary ℍ[ℝ] →* SO(3)` is a surjective two-sheeted covering map
   inducing `unitary ℍ[ℝ] ⧸ {±1} ≃ₜ* SO(3)`.
2. **Real projective `3`-space identification and analytic Lie group structure**:
   `Matrix.specialOrthogonalGroup.realProjectiveSpaceThreeHomeomorphSO3` identifies
   `TauCeti.RealProjectiveSpace 3 ≃ₜ SO(3)`, and transporting the analytic atlas installs
   `ChartedSpace (EuclideanSpace ℝ (Fin 3))`, `IsManifold (𝓡 3) ω`, and `LieGroup (𝓡 3) ω` on
   `Matrix.specialOrthogonalGroup (Fin 3) ℝ`.
3. **Analytic matrix embedding, sphere action, and Stiefel diffeomorphism**:
   `Matrix.specialOrthogonalGroup.isSmoothEmbedding_coe` proves that the matrix inclusion
   `SO(3) → (Fin 3 → Fin 3 → ℝ)` is a `C^ω` embedding;
   `Matrix.specialOrthogonalGroup.contMDiff_mulVec_euclideanSpace` and `contMDiff_smul_sphereTwo`
   establish analyticity of the rotation actions on `ℝ³` and `S²`; and
   `Matrix.specialOrthogonalGroup.stiefelTwoDiffeomorphSO3` upgrades
   `TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup` to an analytic diffeomorphism
   `V₂(ℝ³) ≃ₘ^ω SO(3)`.

## Main declarations

* `Quaternion.finFourLinearIsometryEquiv`, `Quaternion.sphereFourEquivUnitary`,
  `Quaternion.toSO3Hom_surjective`, `Quaternion.continuous_toSO3Hom`,
  `Quaternion.unitaryQuotientKerToSO3`, `Quaternion.isCoveringMap_toSO3Hom`,
  `Quaternion.isDoubleCover_toSO3Hom`
* `Matrix.specialOrthogonalGroup.realProjectiveSpaceThreeHomeomorphSO3`,
  `Matrix.specialOrthogonalGroup.realProjectiveSpaceThreeDiffeomorphSO3`,
  `Matrix.specialOrthogonalGroup.instChartedSpaceFinThreeReal`,
  `Matrix.specialOrthogonalGroup.instIsManifoldFinThreeReal`,
  `Matrix.specialOrthogonalGroup.instLieGroupFinThreeReal`
* `Matrix.specialOrthogonalGroup.coeEntries`, `Matrix.specialOrthogonalGroup.contMDiff_coe`,
  `Matrix.specialOrthogonalGroup.isImmersion_coe`,
  `Matrix.specialOrthogonalGroup.isSmoothEmbedding_coe`,
  `Matrix.specialOrthogonalGroup.contMDiff_entry_coe`,
  `Matrix.specialOrthogonalGroup.contMDiff_mulVec_euclideanSpace`,
  `Matrix.specialOrthogonalGroup.contMDiff_smul_sphereTwo`,
  `Matrix.specialOrthogonalGroup.stiefelTwoDiffeomorphSO3`

## References

* Andrea Bianchi, *On two quotients of $S^2\times S^2$*, arXiv:2401.05953 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Matrix Metric Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace Quaternion

/-! ### 1. Euclidean–Quaternion Isometry and `unitary ℍ[ℝ] → SO(3)` Double Cover -/

/-- Isometric `ℝ`-linear equivalence `EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] ℍ[ℝ]`, mapping `v` to
`⟨v 0, v 1, v 2, v 3⟩`. -/
def finFourLinearIsometryEquiv : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] ℍ[ℝ] where
  __ := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans finFourLinearEquiv
  norm_map' v := by
    have hsq : ‖(WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans finFourLinearEquiv v‖ ^ 2 =
        ‖v‖ ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
      change Quaternion.normSq (finFourLinearEquiv (WithLp.ofLp v)) = _
      rw [← sum_sq_eq_normSq, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans finFourLinearEquiv v),
      norm_nonneg v]

/-- Definitional formula for `finFourLinearIsometryEquiv`. -/
theorem finFourLinearIsometryEquiv_apply (v : EuclideanSpace ℝ (Fin 4)) :
    finFourLinearIsometryEquiv v = ⟨v 0, v 1, v 2, v 3⟩ := by
  change finFourLinearEquiv (WithLp.ofLp v) = ⟨v 0, v 1, v 2, v 3⟩
  rw [finFourLinearEquiv_apply]

@[simp, grind =]
theorem finFourLinearIsometryEquiv_symm_apply (q : ℍ[ℝ]) :
    finFourLinearIsometryEquiv.symm q = WithLp.toLp 2 ![q.re, q.imI, q.imJ, q.imK] := by
  ext i
  change (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm (finFourLinearEquiv.symm q) i = _
  rw [finFourLinearEquiv_symm_apply]
  fin_cases i <;> rfl

@[simp, grind =]
theorem re_finFourLinearIsometryEquiv (v : EuclideanSpace ℝ (Fin 4)) :
    (finFourLinearIsometryEquiv v).re = v 0 := by
  rw [finFourLinearIsometryEquiv_apply]

@[simp, grind =]
theorem imI_finFourLinearIsometryEquiv (v : EuclideanSpace ℝ (Fin 4)) :
    (finFourLinearIsometryEquiv v).imI = v 1 := by
  rw [finFourLinearIsometryEquiv_apply]

@[simp, grind =]
theorem imJ_finFourLinearIsometryEquiv (v : EuclideanSpace ℝ (Fin 4)) :
    (finFourLinearIsometryEquiv v).imJ = v 2 := by
  rw [finFourLinearIsometryEquiv_apply]

@[simp, grind =]
theorem imK_finFourLinearIsometryEquiv (v : EuclideanSpace ℝ (Fin 4)) :
    (finFourLinearIsometryEquiv v).imK = v 3 := by
  rw [finFourLinearIsometryEquiv_apply]

/-- Homeomorphism between the Euclidean `3`-sphere `S³ ⊂ ℝ⁴` and the unit quaternion group
`unitary ℍ[ℝ]`. -/
def sphereFourEquivUnitary :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ unitary ℍ[ℝ] where
  toFun x := unitaryHomeomorphSphere.symm
    ⟨finFourLinearIsometryEquiv x.val, by simp⟩
  invFun q := ⟨finFourLinearIsometryEquiv.symm q.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
      ← coe_unitaryHomeomorphSphere_apply q]
    exact mem_sphere_zero_iff_norm.mp (unitaryHomeomorphSphere q).property⟩
  left_inv x := Subtype.ext (by simp)
  right_inv q := by
    apply Subtype.ext
    change (unitaryHomeomorphSphere.symm
      ⟨finFourLinearIsometryEquiv (finFourLinearIsometryEquiv.symm q.val), _⟩ : ℍ[ℝ]) = q.val
    rw [coe_unitaryHomeomorphSphere_symm_apply]
    exact LinearIsometryEquiv.apply_symm_apply _ _
  continuous_toFun :=
    unitaryHomeomorphSphere.symm.continuous.comp
      ((finFourLinearIsometryEquiv.continuous.comp continuous_subtypeVal).subtype_mk
        fun x ↦ by simp)
  continuous_invFun :=
    (finFourLinearIsometryEquiv.symm.continuous.comp continuous_subtypeVal).subtype_mk
      fun q ↦ by
        rw [Function.comp_apply, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
          ← coe_unitaryHomeomorphSphere_apply q]
        exact mem_sphere_zero_iff_norm.mp (unitaryHomeomorphSphere q).property

@[simp, grind =]
theorem coe_sphereFourEquivUnitary_apply (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereFourEquivUnitary x : ℍ[ℝ]) = finFourLinearIsometryEquiv x.val := by
  rw [sphereFourEquivUnitary]
  exact coe_unitaryHomeomorphSphere_symm_apply _

@[simp, grind =]
theorem coe_sphereFourEquivUnitary_symm_apply (q : unitary ℍ[ℝ]) :
    (sphereFourEquivUnitary.symm q : EuclideanSpace ℝ (Fin 4)) =
      finFourLinearIsometryEquiv.symm q.val := by
  rw [sphereFourEquivUnitary]
  rfl

@[simp, grind =]
theorem sphereFourEquivUnitary_neg (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereFourEquivUnitary (-x) = -sphereFourEquivUnitary x := by
  apply Subtype.ext
  rw [Unitary.coe_neg, coe_sphereFourEquivUnitary_apply, coe_sphereFourEquivUnitary_apply]
  simp [map_neg]

/-- The reflection permutation matrix swapping the first and third coordinates of `ℝ³`. -/
private def pauliSwapFrame : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]

private lemma pauliSwapFrame_mulVec (x : Fin 3 → ℝ) :
    pauliSwapFrame *ᵥ x = ![x 2, x 1, x 0] := by
  ext i
  fin_cases i <;> simp [pauliSwapFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma pauliSwapFrame_mul_self : pauliSwapFrame * pauliSwapFrame = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliSwapFrame, Matrix.mul_apply, Fin.sum_univ_three]

private lemma pauliSwapFrame_transpose : pauliSwapFrameᵀ = pauliSwapFrame := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliSwapFrame]

private lemma neg_I_mul_toComplexMatrix_pureOfVec (x : Fin 3 → ℝ) :
    (-Complex.I) • toComplexMatrix (pureOfVec x) = TauCeti.pauli (pauliSwapFrame *ᵥ x) := by
  rw [toComplexMatrix_apply, pauliSwapFrame_mulVec, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

private lemma pauliSwapFrame_conj_mem_specialOrthogonalGroup
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    pauliSwapFrame * R.val * pauliSwapFrame ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [_root_.Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨(_root_.Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩
  · have hR := (_root_.Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.property.1
    calc
      (pauliSwapFrame * R.val * pauliSwapFrame)ᵀ * (pauliSwapFrame * R.val * pauliSwapFrame)
        = pauliSwapFrame * (R.valᵀ * (pauliSwapFrame * pauliSwapFrame) * R.val) *
            pauliSwapFrame := by
          simp [Matrix.transpose_mul, pauliSwapFrame_transpose, Matrix.mul_assoc]
      _ = pauliSwapFrame * (R.valᵀ * R.val) * pauliSwapFrame := by
          rw [pauliSwapFrame_mul_self, Matrix.mul_one]
      _ = pauliSwapFrame * pauliSwapFrame := by rw [hR, Matrix.mul_one]
      _ = 1 := pauliSwapFrame_mul_self
  · have hdet : (pauliSwapFrame * R.val * pauliSwapFrame).det =
        (pauliSwapFrame * pauliSwapFrame).det * R.val.det := by
      simp only [Matrix.det_mul]
      ring
    rw [hdet, pauliSwapFrame_mul_self, Matrix.det_one, one_mul]
    simpa using R.property.2

/-- **Surjectivity of the quaternionic double cover** `Quaternion.toSO3Hom : unitary ℍ[ℝ] →* SO(3)`.
-/
theorem toSO3Hom_surjective : Function.Surjective toSO3Hom := by
  intro R
  let R' : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨pauliSwapFrame * R.val * pauliSwapFrame, pauliSwapFrame_conj_mem_specialOrthogonalGroup R⟩
  obtain ⟨U, hU⟩ := TauCeti.SU2.toSO3_surjective R'
  let q : unitary ℍ[ℝ] := unitaryEquivSpecialUnitaryGroup.symm U
  refine ⟨q, Subtype.ext ?_⟩
  have hUq : (U : Matrix (Fin 2) (Fin 2) ℂ) = toComplexMatrix q.val := by
    have hq := congrArg Subtype.val (unitaryEquivSpecialUnitaryGroup.apply_symm_apply U)
    rw [coe_unitaryEquivSpecialUnitaryGroup_apply] at hq
    exact hq.symm
  have hmat : rotMatrix q.val = pauliSwapFrame * R'.val * pauliSwapFrame := by
    refine Matrix.ext_of_mulVec_single fun k ↦ ?_
    refine Matrix.mulVec_injective_of_isUnit (A := pauliSwapFrame) (by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hd : pauliSwapFrame.det * pauliSwapFrame.det = 1 := by
        rw [← Matrix.det_mul, pauliSwapFrame_mul_self, Matrix.det_one]
      exact IsUnit.of_mul_eq_one _ hd) ?_
    refine TauCeti.pauli_injective ?_
    have hq_rot := congrArg (fun z ↦ (-Complex.I) • toComplexMatrix z)
      (pureOfVec_rotMatrix_mulVec q.val (Pi.single k 1))
    rw [neg_I_mul_toComplexMatrix_pureOfVec] at hq_rot
    have hconj : toComplexMatrix (q.val * pureOfVec (Pi.single k 1) * star q.val) =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * toComplexMatrix (pureOfVec (Pi.single k 1)) *
          star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hUq, map_mul, map_mul, map_star]
    have hmove :
        (-Complex.I) • toComplexMatrix (q.val * pureOfVec (Pi.single k 1) * star q.val) =
        (U : Matrix (Fin 2) (Fin 2) ℂ) *
          ((-Complex.I) • toComplexMatrix (pureOfVec (Pi.single k 1))) *
          star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hconj, ← smul_mul_assoc, ← mul_smul_comm]
    rw [hmove, neg_I_mul_toComplexMatrix_pureOfVec] at hq_rot
    have hpauli := TauCeti.pauli_pauliRotation_mulVec
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup U)
      (pauliSwapFrame *ᵥ Pi.single k 1)
    rw [← TauCeti.SU2.coe_toSO3 U, hU] at hpauli
    simp only [Submonoid.coe_inclusion] at hpauli
    have hrhs : pauliSwapFrame *ᵥ ((pauliSwapFrame * R'.val * pauliSwapFrame) *ᵥ Pi.single k 1) =
        R'.val *ᵥ (pauliSwapFrame *ᵥ Pi.single k 1) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc pauliSwapFrame (pauliSwapFrame * R'.val),
        ← Matrix.mul_assoc pauliSwapFrame pauliSwapFrame R'.val, pauliSwapFrame_mul_self,
        Matrix.one_mul, Matrix.mulVec_mulVec]
    rw [hrhs, hpauli]
    exact hq_rot
  rw [toSO3Hom_val, hmat]
  have hR' : R'.val = pauliSwapFrame * R.val * pauliSwapFrame := rfl
  rw [hR']
  calc
    pauliSwapFrame * (pauliSwapFrame * R.val * pauliSwapFrame) * pauliSwapFrame
      = (pauliSwapFrame * pauliSwapFrame) * R.val * (pauliSwapFrame * pauliSwapFrame) := by
        simp only [Matrix.mul_assoc]
    _ = R.val := by simp [pauliSwapFrame_mul_self]

/-- Continuity of the quaternionic double cover `Quaternion.toSO3Hom : unitary ℍ[ℝ] → SO(3)`. -/
@[fun_prop]
theorem continuous_toSO3Hom : Continuous toSO3Hom := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  have hsub : Continuous (Subtype.val : unitary ℍ[ℝ] → ℍ[ℝ]) := continuous_subtypeVal
  have hc : ∀ k : Fin 4, Continuous fun q : unitary ℍ[ℝ] ↦
      finFourLinearIsometryEquiv.symm q.val k := fun k ↦
    ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).comp
      (finFourLinearIsometryEquiv.symm.continuous.comp hsub)
  have hre : Continuous fun q : unitary ℍ[ℝ] ↦ q.val.re := by simpa using hc 0
  have himI : Continuous fun q : unitary ℍ[ℝ] ↦ q.val.imI := by simpa using hc 1
  have himJ : Continuous fun q : unitary ℍ[ℝ] ↦ q.val.imJ := by simpa using hc 2
  have himK : Continuous fun q : unitary ℍ[ℝ] ↦ q.val.imK := by simpa using hc 3
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp_rw [Function.comp_def, toSO3Hom_val, rotMatrix_zero_zero]; fun_prop
  · simp_rw [Function.comp_def, toSO3Hom_val, rotMatrix_zero_one]; fun_prop
  · simp_rw [Function.comp_def, toSO3Hom_val, rotMatrix_zero_two]; fun_prop
  · simp_rw [Function.comp_def, toSO3Hom_val, rotMatrix_one_zero]; fun_prop
  · simp_rw [Function.comp_def, toSO3Hom_val, rotMatrix_one_one]; fun_prop
  · simp_rw [Function.comp_def, toSO3Hom_val, rotMatrix_one_two]; fun_prop
  · simp_rw [Function.comp_def, toSO3Hom_val, rotMatrix_two_zero]; fun_prop
  · simp_rw [Function.comp_def, toSO3Hom_val, rotMatrix_two_one]; fun_prop
  · simp_rw [Function.comp_def, toSO3Hom_val, rotMatrix_two_two]; fun_prop

/-- Topological group isomorphism `unitary ℍ[ℝ] ⧸ Quaternion.toSO3Hom.ker ≃ₜ* SO(3)`. -/
def unitaryQuotientKerToSO3 :
    unitary ℍ[ℝ] ⧸ toSO3Hom.ker ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  let _ : CompactSpace (unitary ℍ[ℝ]) := unitaryHomeomorphSphere.symm.compactSpace
  ContinuousMonoidHom.quotientKerEquivOfSurjective ⟨toSO3Hom, continuous_toSO3Hom⟩
    toSO3Hom_surjective

@[simp]
theorem unitaryQuotientKerToSO3_mk (q : unitary ℍ[ℝ]) :
    unitaryQuotientKerToSO3 (q : unitary ℍ[ℝ] ⧸ toSO3Hom.ker) = toSO3Hom q := by
  let _ : CompactSpace (unitary ℍ[ℝ]) := unitaryHomeomorphSphere.symm.compactSpace
  exact ContinuousMonoidHom.quotientKerEquivOfSurjective_apply_mk ⟨toSO3Hom, continuous_toSO3Hom⟩
    toSO3Hom_surjective q

@[simp]
theorem unitaryQuotientKerToSO3_symm_apply (q : unitary ℍ[ℝ]) :
    unitaryQuotientKerToSO3.symm (toSO3Hom q) = (q : unitary ℍ[ℝ] ⧸ toSO3Hom.ker) := by
  let _ : CompactSpace (unitary ℍ[ℝ]) := unitaryHomeomorphSphere.symm.compactSpace
  exact ContinuousMonoidHom.quotientKerEquivOfSurjective_symm_apply ⟨toSO3Hom, continuous_toSO3Hom⟩
    toSO3Hom_surjective q

/-- `Quaternion.toSO3Hom : unitary ℍ[ℝ] → SO(3)` is a covering map. -/
theorem isCoveringMap_toSO3Hom : IsCoveringMap toSO3Hom := by
  let _ : CompactSpace (unitary ℍ[ℝ]) := unitaryHomeomorphSphere.symm.compactSpace
  have hfin : (toSO3Hom.ker : Set (unitary ℍ[ℝ])).Finite := by
    have hsub : (toSO3Hom.ker : Set (unitary ℍ[ℝ])) ⊆ ({1, -1} : Set (unitary ℍ[ℝ])) := by
      intro q hq
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (mem_ker_toSO3Hom_iff q).1 hq
    exact (Set.toFinite ({1, -1} : Set (unitary ℍ[ℝ]))).subset hsub
  have hquot : Topology.IsQuotientMap toSO3Hom :=
    Topology.IsQuotientMap.of_surjective_continuous toSO3Hom_surjective continuous_toSO3Hom
  exact (hquot.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hfin.isDiscrete).isCoveringMap

/-- `Quaternion.toSO3Hom : unitary ℍ[ℝ] → SO(3)` is a two-sheeted covering map (`IsDoubleCover`).
-/
theorem isDoubleCover_toSO3Hom : IsDoubleCover toSO3Hom := by
  classical
  refine IsDoubleCover.of_natCard_fiber_eq_two isCoveringMap_toSO3Hom (x₀ := 1) ?_
  have hpre : toSO3Hom ⁻¹' {1} = ({1, -1} : Set (unitary ℍ[ℝ])) := by
    ext q
    simp [toSO3Hom_eq_one_iff]
  rw [hpre]
  have hne : (1 : unitary ℍ[ℝ]) ≠ -1 := by
    intro h
    have hre := congrArg (fun q : unitary ℍ[ℝ] ↦ (q : ℍ[ℝ]).re) h
    simp only [OneMemClass.coe_one, Unitary.coe_neg, Quaternion.re_one, Quaternion.re_neg] at hre
    linarith
  have hfin : (({1, -1} : Finset (unitary ℍ[ℝ])) : Set (unitary ℍ[ℝ])) = {1, -1} := by simp
  rw [← hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]

end Quaternion

/-! ### 2. `RP³ ≃ₜ SO(3)` and Analytic Lie Group Structure on `SO(3)` -/

namespace Matrix.specialOrthogonalGroup

/-- Canonical homeomorphism
`TauCeti.RealProjectiveSpace 3 ≃ₜ Matrix.specialOrthogonalGroup (Fin 3) ℝ`, induced by
`x ↦ Quaternion.toSO3Hom (Quaternion.sphereFourEquivUnitary x)`. -/
def realProjectiveSpaceThreeHomeomorphSO3 :
    TauCeti.RealProjectiveSpace 3 ≃ₜ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    fun x ↦ Quaternion.toSO3Hom (Quaternion.sphereFourEquivUnitary x)
  have hf_neg : ∀ x, f (-x) = f x := fun x ↦ by
    simp only [f, Quaternion.sphereFourEquivUnitary_neg]
    exact (Quaternion.toSO3Hom_eq_iff _ _).2 (Or.inr rfl)
  have hf_cont : Continuous f :=
    Quaternion.continuous_toSO3Hom.comp Quaternion.sphereFourEquivUnitary.continuous
  have hbij : Function.Bijective (TauCeti.RealProjectiveSpace.lift 3 f hf_neg) := by
    refine ⟨fun x y hxy ↦ ?_, fun A ↦ ?_⟩
    · induction x using TauCeti.RealProjectiveSpace.inductionOn with | h x =>
      induction y using TauCeti.RealProjectiveSpace.inductionOn with | h y =>
      simp only [TauCeti.RealProjectiveSpace.lift_mk, f] at hxy
      rw [TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
      rcases (Quaternion.toSO3Hom_eq_iff _ _).1 hxy with h | h
      · exact Or.inl (Quaternion.sphereFourEquivUnitary.injective h)
      · exact Or.inr (Quaternion.sphereFourEquivUnitary.injective
          (by simpa [Quaternion.sphereFourEquivUnitary_neg] using h))
    · obtain ⟨q, rfl⟩ := Quaternion.toSO3Hom_surjective A
      refine ⟨TauCeti.RealProjectiveSpace.mk 3 (Quaternion.sphereFourEquivUnitary.symm q), ?_⟩
      simp [f]
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (TauCeti.RealProjectiveSpace.lift 3 f hf_neg) hbij)
    (continuous_iff_continuousAt.2 fun x ↦ by
      induction x using TauCeti.RealProjectiveSpace.inductionOn with | h x =>
      exact TauCeti.RealProjectiveSpace.continuousAt_lift 3 hf_neg hf_cont.continuousAt)

@[simp, grind =]
theorem realProjectiveSpaceThreeHomeomorphSO3_mk
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    realProjectiveSpaceThreeHomeomorphSO3 (TauCeti.RealProjectiveSpace.mk 3 x) =
      Quaternion.toSO3Hom (Quaternion.sphereFourEquivUnitary x) :=
  TauCeti.RealProjectiveSpace.lift_mk 3
    (fun x ↦ Quaternion.toSO3Hom (Quaternion.sphereFourEquivUnitary x)) _ x

/-- Analytic `EuclideanSpace ℝ (Fin 3)`-charted space structure on `SO(3)`, pulled back from
`TauCeti.RealProjectiveSpace 3` along
`Matrix.specialOrthogonalGroup.realProjectiveSpaceThreeHomeomorphSO3.symm`. -/
@[instance_reducible]
instance instChartedSpaceFinThreeReal :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  realProjectiveSpaceThreeHomeomorphSO3.symm.pullbackChartedSpace

/-- `SO(3)` is an analytic (`C^ω`) manifold of dimension `3`. -/
instance instIsManifoldFinThreeReal :
    IsManifold (𝓡 3) ω (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  realProjectiveSpaceThreeHomeomorphSO3.symm.pullback_isManifold (𝓡 3) ω

/-- Canonical analytic (`C^ω`) diffeomorphism `RP³ ≃ₘ^ω SO(3)`. -/
def realProjectiveSpaceThreeDiffeomorphSO3 :
    TauCeti.RealProjectiveSpace 3 ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (realProjectiveSpaceThreeHomeomorphSO3.symm.pullbackDiffeomorph (𝓡 3) ω).symm

@[simp, grind =]
theorem realProjectiveSpaceThreeDiffeomorphSO3_apply (x : TauCeti.RealProjectiveSpace 3) :
    realProjectiveSpaceThreeDiffeomorphSO3 x = realProjectiveSpaceThreeHomeomorphSO3 x :=
  congrFun (Homeomorph.coe_pullbackDiffeomorph_symm (I := 𝓡 3) (n := ω)
    realProjectiveSpaceThreeHomeomorphSO3.symm) x

@[simp, grind =]
theorem realProjectiveSpaceThreeDiffeomorphSO3_toHomeomorph :
    realProjectiveSpaceThreeDiffeomorphSO3.toHomeomorph =
      realProjectiveSpaceThreeHomeomorphSO3 :=
  Homeomorph.ext realProjectiveSpaceThreeDiffeomorphSO3_apply

@[simp, grind =]
theorem realProjectiveSpaceThreeDiffeomorphSO3_symm_apply
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    realProjectiveSpaceThreeDiffeomorphSO3.symm A =
      realProjectiveSpaceThreeHomeomorphSO3.symm A :=
  congrFun (Homeomorph.coe_pullbackDiffeomorph (I := 𝓡 3) (n := ω)
    realProjectiveSpaceThreeHomeomorphSO3.symm) A

/-- The quaternionic double-cover projection `S³ → SO(3)` as a map from the Euclidean `3`-sphere.
-/
def toSO3Sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Quaternion.toSO3Hom (Quaternion.sphereFourEquivUnitary x)

theorem toSO3Sphere_def (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    toSO3Sphere x = Quaternion.toSO3Hom (Quaternion.sphereFourEquivUnitary x) := rfl

theorem toSO3Sphere_eq_comp_mk :
    toSO3Sphere =
      realProjectiveSpaceThreeDiffeomorphSO3 ∘ TauCeti.RealProjectiveSpace.mk 3 := by
  ext x
  simp [toSO3Sphere_def]

theorem toSO3Sphere_surjective : Function.Surjective toSO3Sphere := fun A ↦ by
  obtain ⟨q, rfl⟩ := Quaternion.toSO3Hom_surjective A
  exact ⟨Quaternion.sphereFourEquivUnitary.symm q, by simp [toSO3Sphere_def]⟩

/-- The quaternionic double cover `S³ → SO(3)` is an analytic (`C^ω`) local diffeomorphism. -/
theorem isLocalDiffeomorph_toSO3Sphere :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ω toSO3Sphere := by
  rw [toSO3Sphere_eq_comp_mk]
  intro x
  exact IsLocalDiffeomorphAt.comp (K := 𝓡 3)
    (P := Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (TauCeti.RealProjectiveSpace.isLocalDiffeomorph_mk 3 x)
    (realProjectiveSpaceThreeDiffeomorphSO3.isLocalDiffeomorph _)

/-- `SO(3)` is an analytic (`C^ω`) Lie group modelled on `EuclideanSpace ℝ (Fin 3)`. -/
instance instLieGroupFinThreeReal :
    LieGroup (𝓡 3) ω (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hpi := isLocalDiffeomorph_toSO3Sphere
  have hsurj := toSO3Sphere_surjective
  have hmul : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ω
      (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
          Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ p.1 * p.2) := by
    refine ((IsLocalDiffeomorph.prodMap hpi hpi).contMDiff_comp_iff
      (hsurj.prodMap hsurj) (m := ω) le_rfl).mp ?_
    let qmul : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
      fun p ↦ Quaternion.finFourLinearIsometryEquiv.symm
        (Quaternion.finFourLinearIsometryEquiv p.1 * Quaternion.finFourLinearIsometryEquiv p.2)
    have hqmul_cd : ContDiff ℝ ω qmul :=
      Quaternion.finFourLinearIsometryEquiv.symm.contDiff.comp
        ((Quaternion.finFourLinearIsometryEquiv.contDiff.comp contDiff_fst).mul
          (Quaternion.finFourLinearIsometryEquiv.contDiff.comp contDiff_snd))
    have hqmul_sphere : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ω
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          (⟨qmul (p.1.val, p.2.val), by
            rw [mem_sphere_zero_iff_norm, ← Quaternion.finFourLinearIsometryEquiv.norm_map]
            change ‖Quaternion.finFourLinearIsometryEquiv (qmul (p.1.val, p.2.val))‖ = 1
            simp only [qmul, LinearIsometryEquiv.apply_symm_apply, norm_mul,
              LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere, mul_one]⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
      refine (hqmul_cd.comp_contMDiff
        ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space
          (contMDiff_coe_sphere.comp contMDiff_snd))).codRestrict_sphere _
    refine (hpi.contMDiff.comp hqmul_sphere).congr fun p ↦ ?_
    apply Subtype.ext
    change (toSO3Sphere p.1 * toSO3Sphere p.2).val = (toSO3Sphere ⟨qmul (p.1.val, p.2.val), _⟩).val
    rw [Submonoid.coe_mul, toSO3Sphere_def, toSO3Sphere_def, toSO3Sphere_def,
      Quaternion.toSO3Hom_val, Quaternion.toSO3Hom_val, Quaternion.toSO3Hom_val,
      Quaternion.coe_sphereFourEquivUnitary_apply, Quaternion.coe_sphereFourEquivUnitary_apply,
      Quaternion.coe_sphereFourEquivUnitary_apply]
    simp only [qmul, LinearIsometryEquiv.apply_symm_apply, Quaternion.rotMatrix_mul]
  have hinv : ContMDiff (𝓡 3) (𝓡 3) ω
      (fun A : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ A⁻¹) := by
    refine (hpi.contMDiff_comp_iff hsurj (m := ω) le_rfl).mp ?_
    let qstar : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      { toFun := fun v ↦ WithLp.toLp 2 ![v 0, -v 1, -v 2, -v 3]
        map_add' := fun u v ↦ by
          ext i
          fin_cases i <;> simp [add_comm]
        map_smul' := fun r v ↦ by
          ext i
          fin_cases i <;> simp
        cont := by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.neg
          · exact (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.neg
          · exact (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.neg }
    let qstarSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      fun x ↦ ⟨qstar x.val, by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖qstar x.val‖ ^ 2 = ‖x.val‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
            Fin.sum_univ_four]
          simp only [qstar, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            Real.norm_eq_abs, sq_abs]
          change (x.val 0) ^ 2 + (-x.val 1) ^ 2 + (-x.val 2) ^ 2 + (-x.val 3) ^ 2 = _
          ring
        rw [norm_eq_of_mem_sphere, one_pow] at hsq
        nlinarith [norm_nonneg (qstar x.val)]⟩
    have hqstar_sphere : ContMDiff (𝓡 3) (𝓡 3) ω qstarSphere :=
      (qstar.contDiff.comp_contMDiff contMDiff_coe_sphere).codRestrict_sphere _
    refine (hpi.contMDiff.comp hqstar_sphere).congr fun x ↦ ?_
    have hxnorm : (x.val 0) ^ 2 + (x.val 1) ^ 2 + (x.val 2) ^ 2 + (x.val 3) ^ 2 = 1 := by
      have hsq : ‖x.val‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hqinv : (Quaternion.sphereFourEquivUnitary x)⁻¹ =
        Quaternion.sphereFourEquivUnitary (qstarSphere x) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      apply Subtype.ext
      rw [Submonoid.coe_mul, OneMemClass.coe_one, Quaternion.coe_sphereFourEquivUnitary_apply,
        Quaternion.coe_sphereFourEquivUnitary_apply]
      ext <;> simp [qstarSphere, qstar, Quaternion.finFourLinearIsometryEquiv_apply]
      · linarith
      · ring
      · ring
      · ring
    change (toSO3Sphere x)⁻¹ = toSO3Sphere (qstarSphere x)
    rw [toSO3Sphere_def, toSO3Sphere_def, ← map_inv Quaternion.toSO3Hom, hqinv]
  have : ContMDiffMul (𝓡 3) ω (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := ⟨hmul⟩
  exact ⟨hinv⟩

/-! ### 3. Analytic Matrix Embedding, Sphere Action, and Stiefel Diffeomorphism -/

/-- Entrywise matrix coercion `SO(3) → (Fin 3 → Fin 3 → ℝ)` into the ambient `9`-dimensional
Euclidean matrix space. -/
def coeEntries (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j ↦ A.val i j

theorem coeEntries_def (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    coeEntries A = fun i j ↦ A.val i j := rfl

@[simp, grind =]
theorem coeEntries_apply (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 3) :
    coeEntries A i j = A.val i j := rfl

private noncomputable def rotMatrixVec (v : EuclideanSpace ℝ (Fin 4)) : Fin 3 → Fin 3 → ℝ :=
  fun i j ↦ Quaternion.rotMatrix (Quaternion.finFourLinearIsometryEquiv v) i j

private lemma contDiff_rotMatrixVec : ContDiff ℝ ω rotMatrixVec := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  have hc : ∀ k : Fin 4, ContDiff ℝ ω fun v : EuclideanSpace ℝ (Fin 4) ↦ v k := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hre : ContDiff ℝ ω fun v : EuclideanSpace ℝ (Fin 4) ↦
      (Quaternion.finFourLinearIsometryEquiv v).re := by
    simpa only [Quaternion.re_finFourLinearIsometryEquiv] using hc 0
  have himI : ContDiff ℝ ω fun v : EuclideanSpace ℝ (Fin 4) ↦
      (Quaternion.finFourLinearIsometryEquiv v).imI := by
    simpa only [Quaternion.imI_finFourLinearIsometryEquiv] using hc 1
  have himJ : ContDiff ℝ ω fun v : EuclideanSpace ℝ (Fin 4) ↦
      (Quaternion.finFourLinearIsometryEquiv v).imJ := by
    simpa only [Quaternion.imJ_finFourLinearIsometryEquiv] using hc 2
  have himK : ContDiff ℝ ω fun v : EuclideanSpace ℝ (Fin 4) ↦
      (Quaternion.finFourLinearIsometryEquiv v).imK := by
    simpa only [Quaternion.imK_finFourLinearIsometryEquiv] using hc 3
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp_rw [rotMatrixVec, Quaternion.rotMatrix_zero_zero]; fun_prop
  · simp_rw [rotMatrixVec, Quaternion.rotMatrix_zero_one]; fun_prop
  · simp_rw [rotMatrixVec, Quaternion.rotMatrix_zero_two]; fun_prop
  · simp_rw [rotMatrixVec, Quaternion.rotMatrix_one_zero]; fun_prop
  · simp_rw [rotMatrixVec, Quaternion.rotMatrix_one_one]; fun_prop
  · simp_rw [rotMatrixVec, Quaternion.rotMatrix_one_two]; fun_prop
  · simp_rw [rotMatrixVec, Quaternion.rotMatrix_two_zero]; fun_prop
  · simp_rw [rotMatrixVec, Quaternion.rotMatrix_two_one]; fun_prop
  · simp_rw [rotMatrixVec, Quaternion.rotMatrix_two_two]; fun_prop

private lemma coeEntries_toSO3Sphere_eq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    coeEntries (toSO3Sphere x) = rotMatrixVec x.val := by
  ext i j
  simp [coeEntries_apply, toSO3Sphere_def, rotMatrixVec]

/-- The entrywise matrix inclusion `SO(3) → (Fin 3 → Fin 3 → ℝ)` is analytic (`C^ω`). -/
theorem contMDiff_coe :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ω coeEntries := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [← isLocalDiffeomorph_toSO3Sphere.contMDiff_comp_iff toSO3Sphere_surjective (m := ω) le_rfl]
  exact (contDiff_rotMatrixVec.comp_contMDiff contMDiff_coe_sphere).congr fun x ↦
    coeEntries_toSO3Sphere_eq x

private lemma injOn_fderiv_rotMatrixVec_one :
    ∀ u : EuclideanSpace ℝ (Fin 4), u 0 = 0 →
      fderiv ℝ rotMatrixVec (EuclideanSpace.single 0 1) u = 0 → u = 0 := by
  intro u hu0 hDf
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let hc := ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add e₀
  rw [one_smul] at hc
  have hd : HasDerivAt (fun t : ℝ ↦ rotMatrixVec (e₀ + t • u)) 0 (0 : ℝ) := by
    have hD : HasFDerivAt rotMatrixVec (fderiv ℝ rotMatrixVec e₀) (e₀ + (0 : ℝ) • u) := by
      simpa only [zero_smul, add_zero] using
        (contDiff_rotMatrixVec.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hD.comp_hasDerivAt (0 : ℝ) hc
    rw [hDf] at hcomp
    exact hcomp
  have hentry (i j : Fin 3) :
      HasDerivAt (fun t : ℝ ↦ rotMatrixVec (e₀ + t • u) i j) 0 (0 : ℝ) :=
    (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hd) i)) j
  have he12 : HasDerivAt (fun t : ℝ ↦ rotMatrixVec (e₀ + t • u) 1 2) (-2 * u 1) (0 : ℝ) := by
    have hfun : (fun t : ℝ ↦ rotMatrixVec (e₀ + t • u) 1 2) =
        fun t ↦ 2 * ((t * u 2) * (t * u 3) - (1 + t * u 0) * (t * u 1)) := by
      funext t
      simp [rotMatrixVec, e₀]
    rw [hfun]
    have h23 : HasDerivAt (fun t : ℝ ↦ (t * u 2) * (t * u 3)) 0 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 2)).fun_mul
        ((hasDerivAt_id (0 : ℝ)).mul_const (u 3))
    have h01 : HasDerivAt (fun t : ℝ ↦ (1 + t * u 0) * (t * u 1)) (u 1) (0 : ℝ) := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (u 0)).const_add 1).fun_mul
        ((hasDerivAt_id (0 : ℝ)).mul_const (u 1))
    convert (h23.fun_sub h01).const_mul 2 using 1
    ring
  have he02 : HasDerivAt (fun t : ℝ ↦ rotMatrixVec (e₀ + t • u) 0 2) (2 * u 2) (0 : ℝ) := by
    have hfun : (fun t : ℝ ↦ rotMatrixVec (e₀ + t • u) 0 2) =
        fun t ↦ 2 * ((t * u 1) * (t * u 3) + (1 + t * u 0) * (t * u 2)) := by
      funext t
      simp [rotMatrixVec, e₀]
    rw [hfun]
    have h13 : HasDerivAt (fun t : ℝ ↦ (t * u 1) * (t * u 3)) 0 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 1)).fun_mul
        ((hasDerivAt_id (0 : ℝ)).mul_const (u 3))
    have h02 : HasDerivAt (fun t : ℝ ↦ (1 + t * u 0) * (t * u 2)) (u 2) (0 : ℝ) := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (u 0)).const_add 1).fun_mul
        ((hasDerivAt_id (0 : ℝ)).mul_const (u 2))
    convert (h13.fun_add h02).const_mul 2 using 1
    ring
  have he10 : HasDerivAt (fun t : ℝ ↦ rotMatrixVec (e₀ + t • u) 1 0) (2 * u 3) (0 : ℝ) := by
    have hfun : (fun t : ℝ ↦ rotMatrixVec (e₀ + t • u) 1 0) =
        fun t ↦ 2 * ((t * u 1) * (t * u 2) + (1 + t * u 0) * (t * u 3)) := by
      funext t
      simp [rotMatrixVec, e₀]
    rw [hfun]
    have h12 : HasDerivAt (fun t : ℝ ↦ (t * u 1) * (t * u 2)) 0 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 1)).fun_mul
        ((hasDerivAt_id (0 : ℝ)).mul_const (u 2))
    have h03 : HasDerivAt (fun t : ℝ ↦ (1 + t * u 0) * (t * u 3)) (u 3) (0 : ℝ) := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (u 0)).const_add 1).fun_mul
        ((hasDerivAt_id (0 : ℝ)).mul_const (u 3))
    convert (h12.fun_add h03).const_mul 2 using 1
    ring
  have hu1 : -2 * u 1 = 0 := he12.unique (hentry 1 2)
  have hu2 : 2 * u 2 = 0 := he02.unique (hentry 0 2)
  have hu3 : 2 * u 3 = 0 := he10.unique (hentry 1 0)
  ext k
  fin_cases k
  · simpa using hu0
  · simp; linarith
  · simp; linarith
  · simp; linarith

/-- The differential of `coeEntries : SO(3) → (Fin 3 → Fin 3 → ℝ)` is injective everywhere. -/
theorem injective_mfderiv_coe (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) coeEntries A) := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨e₀, by simp [e₀]⟩
  have hx₀ : toSO3Sphere x₀ = 1 := by
    apply Subtype.ext
    have hq : Quaternion.finFourLinearIsometryEquiv x₀.val = 1 := by
      ext <;> simp [x₀, e₀, Quaternion.finFourLinearIsometryEquiv_apply]
    rw [toSO3Sphere_def, Quaternion.toSO3Hom_val, Quaternion.coe_sphereFourEquivUnitary_apply,
      hq, Quaternion.rotMatrix_one, OneMemClass.coe_one]
  have hinj_x₀ :
      Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) coeEntries (toSO3Sphere x₀)) := by
    have hcomp_deriv :
        (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) coeEntries (toSO3Sphere x₀)).comp
          (mfderiv (𝓡 3) (𝓡 3) toSO3Sphere x₀) =
        (fderiv ℝ rotMatrixVec x₀.val).comp
          (mvfderiv (𝓡 3)
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
              EuclideanSpace ℝ (Fin 4)) x₀) := by
      have h1 : coeEntries ∘ toSO3Sphere =
          rotMatrixVec ∘
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) :=
        funext coeEntries_toSO3Sphere_eq
      have hcd_rot : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ω
          rotMatrixVec := contDiff_rotMatrixVec.contMDiff
      have hcd_sph : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ω
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) :=
        contMDiff_coe_sphere
      rw [← mfderiv_comp x₀ (contMDiff_coe.mdifferentiable (by simp) (toSO3Sphere x₀))
        ((isLocalDiffeomorph_toSO3Sphere x₀).mdifferentiableAt (by simp)), h1,
        mfderiv_comp x₀ (hcd_rot.mdifferentiable (by simp) x₀.val)
          (hcd_sph.mdifferentiable (by simp) x₀)]
      congr 1
      exact mfderiv_eq_fderiv
    have hinv := (isLocalDiffeomorph_toSO3Sphere x₀).isInvertible_mfderiv (by simp)
    intro v₁ v₂ hv
    obtain ⟨w₁, rfl⟩ := hinv.surjective v₁
    obtain ⟨w₂, rfl⟩ := hinv.surjective v₂
    suffices w₁ = w₂ by rw [this]
    have hdiff : (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) coeEntries (toSO3Sphere x₀))
        (mfderiv (𝓡 3) (𝓡 3) toSO3Sphere x₀ (w₁ - w₂)) = 0 := by
      rw [map_sub, map_sub, hv, sub_self]
    have hcomp_sub : (fderiv ℝ rotMatrixVec x₀.val)
        (mvfderiv (𝓡 3)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x₀
          (w₁ - w₂)) = 0 := by
      have h := DFunLike.congr_fun hcomp_deriv (w₁ - w₂)
      simp only [ContinuousLinearMap.comp_apply] at h
      exact h.symm.trans hdiff
    have hu0 : (mvfderiv (𝓡 3)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x₀
        (w₁ - w₂)) 0 = 0 := by
      have horth := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere x₀ (w₁ - w₂)
      rw [show (x₀ : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 0 1 from rfl,
        EuclideanSpace.inner_single_left, map_one, one_mul] at horth
      exact horth
    have hu_zero := injOn_fderiv_rotMatrixVec_one _ hu0 hcomp_sub
    have hw_zero := _root_.injective_mvfderiv_subtypeVal_sphere x₀
      (hu_zero.trans (map_zero _).symm)
    exact sub_eq_zero.mp hw_zero
  have hinj_one : Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) coeEntries 1) := by
    rwa [← hx₀]
  -- Translate from `1` to `A` via left multiplication by `A`.
  let LA : (Fin 3 → Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → Fin 3 → ℝ) :=
    { toFun := fun M ↦ Matrix.of.symm (A.val * Matrix.of M)
      invFun := fun M ↦ Matrix.of.symm (A.valᵀ * Matrix.of M)
      left_inv := fun M ↦ by
        change (A.valᵀ * (A.val * Matrix.of M)) = Matrix.of M
        rw [← Matrix.mul_assoc, (_root_.Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp A.property.1,
          Matrix.one_mul]
      right_inv := fun M ↦ by
        change (A.val * (A.valᵀ * Matrix.of M)) = Matrix.of M
        rw [← Matrix.mul_assoc, (_root_.Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp A.property.1,
          Matrix.one_mul]
      map_add' := fun M₁ M₂ ↦ by
        change A.val * (Matrix.of M₁ + Matrix.of M₂) = A.val * Matrix.of M₁ + A.val * Matrix.of M₂
        exact Matrix.mul_add _ _ _
      map_smul' := fun r M ↦ by
        change A.val * (r • Matrix.of M) = r • (A.val * Matrix.of M)
        exact Matrix.mul_smul _ _ _
      continuous_toFun := continuous_const.matrix_mul continuous_id
      continuous_invFun := continuous_const.matrix_mul continuous_id }
  let Lgrp : Matrix.specialOrthogonalGroup (Fin 3) ℝ ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    { toFun := fun B ↦ A * B
      invFun := fun B ↦ A⁻¹ * B
      left_inv := fun B ↦ by simp [← mul_assoc]
      right_inv := fun B ↦ by simp [← mul_assoc]
      contMDiff_toFun := contMDiff_const.mul contMDiff_id
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }
  have hcomm : coeEntries ∘ Lgrp = LA ∘ coeEntries := by
    ext B i j
    rfl
  have h1 : Lgrp 1 = A := mul_one A
  have hd_comm :
      (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) coeEntries A).comp
        (mfderiv (𝓡 3) (𝓡 3) Lgrp 1) =
      (mfderiv 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) LA (coeEntries 1)).comp
        (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) coeEntries 1) := by
    have hcd_LA : ContMDiff 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ω LA :=
      LA.contDiff.contMDiff
    rw [← h1, ← mfderiv_comp (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (contMDiff_coe.mdifferentiable (by simp) (Lgrp 1))
      (Lgrp.contMDiff.mdifferentiable (by simp) 1), hcomm,
      mfderiv_comp (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (hcd_LA.mdifferentiable (by simp) (coeEntries 1))
        (contMDiff_coe.mdifferentiable (by simp) 1)]
  have hinj_LA : Function.Injective
      (mfderiv 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) LA (coeEntries 1)) := by
    rw [mfderiv_eq_fderiv, LA.fderiv]
    exact LA.injective
  have hsurj_Lgrp : Function.Surjective (mfderiv (𝓡 3) (𝓡 3) Lgrp 1) :=
    (Lgrp.isLocalDiffeomorph 1).isInvertible_mfderiv (by simp) |>.surjective
  intro v₁ v₂ hv
  obtain ⟨u₁, rfl⟩ := hsurj_Lgrp v₁
  obtain ⟨u₂, rfl⟩ := hsurj_Lgrp v₂
  have hleft : ((mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) coeEntries A).comp
      (mfderiv (𝓡 3) (𝓡 3) Lgrp 1)) u₁ =
      ((mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) coeEntries A).comp
        (mfderiv (𝓡 3) (𝓡 3) Lgrp 1)) u₂ := hv
  rw [hd_comm] at hleft
  have hu : u₁ = u₂ := hinj_one (hinj_LA hleft)
  rw [hu]

/-- The matrix inclusion `coeEntries : SO(3) → (Fin 3 → Fin 3 → ℝ)` is an analytic immersion. -/
theorem isImmersion_coe :
    Manifold.IsImmersion (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ω coeEntries :=
  contMDiff_coe.isImmersion_of_injective_mfderiv (by simp) injective_mfderiv_coe

/-- The matrix inclusion `coeEntries : SO(3) → (Fin 3 → Fin 3 → ℝ)` is an analytic smooth
embedding. -/
theorem isSmoothEmbedding_coe :
    Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ω coeEntries :=
  ⟨isImmersion_coe, Topology.IsEmbedding.subtypeVal⟩

/-- Each matrix entry `(A ↦ A.1 i j)` on `SO(3)` is analytic (`C^ω`). -/
theorem contMDiff_entry_coe (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ω
      (fun A : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ (A : Matrix (Fin 3) (Fin 3) ℝ) i j) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ)
      i)).contDiff.comp_contMDiff contMDiff_coe

end Matrix.specialOrthogonalGroup

namespace ContMDiff

/-- A `C^n` map into `Matrix (Fin 3) (Fin 3) ℝ` whose entries are `C^n` and which takes values in
`SO(3)` is `C^n` as a map into `SO(3)`. -/
theorem codRestrict_specialOrthogonalGroup_of_entries {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {g : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) n (fun x ↦ g x i j))
    (hgmem : ∀ x, g x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ContMDiff I (𝓡 3) n (fun x ↦ (⟨g x, hgmem x⟩ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :=
  (Matrix.specialOrthogonalGroup.isSmoothEmbedding_coe.of_le le_top).contMDiff_iff_comp.2
    (contMDiff_pi_module_iff.2 fun i ↦ contMDiff_pi_module_iff.2 fun j ↦ hg i j)

end ContMDiff

namespace Matrix.specialOrthogonalGroup

/-- The rotation action `SO(3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)` given by
`(A, v) ↦ WithLp.toLp 2 (A.1 *ᵥ v.ofLp)` is analytic (`C^ω`). -/
theorem contMDiff_mulVec_euclideanSpace :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ω
      (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 (p.1.val *ᵥ WithLp.ofLp p.2)) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContMDiff ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, Fin 3 → ℝ) ω
      (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
        p.1.val *ᵥ WithLp.ofLp p.2) := by
    refine contMDiff_pi_module_iff.2 fun i ↦ ?_
    have hterm (j : Fin 3) :
        ContMDiff ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, ℝ) ω
          (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
            p.1.val i j * p.2 j) :=
      ((contMDiff_entry_coe i j).comp contMDiff_fst).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff).comp contMDiff_snd)
    have hsum :
        (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
          (p.1.val *ᵥ WithLp.ofLp p.2) i) =
        fun p ↦ p.1.val i 0 * p.2 0 + p.1.val i 1 * p.2 1 + p.1.val i 2 * p.2 2 := by
      funext p
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [hsum]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  exact ((e.contDiff (n := ω)).contMDiff.comp hpi).congr fun p ↦ rfl

private lemma norm_toLp_mulVec_eq (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (A.val *ᵥ WithLp.ofLp u)‖ = ‖u‖ := by
  have hsq : ‖WithLp.toLp 2 (A.val *ᵥ WithLp.ofLp u)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hdot : (A.val *ᵥ WithLp.ofLp u) ⬝ᵥ (A.val *ᵥ WithLp.ofLp u) =
        WithLp.ofLp u ⬝ᵥ WithLp.ofLp u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        (_root_.Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp A.property.1, Matrix.one_mulVec]
    simp only [Real.norm_eq_abs, sq_abs]
    simpa [dotProduct, sq] using hdot
  nlinarith [norm_nonneg (WithLp.toLp 2 (A.val *ᵥ WithLp.ofLp u)), norm_nonneg u]

/-- The rotation action of `SO(3)` on `S²` (`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`) is
analytic (`C^ω`). -/
theorem contMDiff_smul_sphereTwo :
    ContMDiff ((𝓡 3).prod (𝓡 2)) (𝓡 2) ω
      (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (⟨WithLp.toLp 2 (p.1.val *ᵥ WithLp.ofLp p.2.val), by
          rw [mem_sphere_zero_iff_norm, norm_toLp_mulVec_eq, norm_eq_of_mem_sphere]⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (contMDiff_mulVec_euclideanSpace.comp
    (contMDiff_fst.prodMk (contMDiff_coe_sphere.comp contMDiff_snd))).codRestrict_sphere _

/-- **Analytic Stiefel–`SO(3)` diffeomorphism**: `TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2` is
analytically diffeomorphic to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
def stiefelTwoDiffeomorphSO3 :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 ≃ₘ^ω⟮
      𝓘(ℝ, Fin (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - (2 + 1).choose 2) → ℝ),
      𝓡 3⟯ Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toEquiv := TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup.toEquiv
  contMDiff_toFun := by
    refine ContMDiff.codRestrict_specialOrthogonalGroup_of_entries (fun i j ↦ ?_) fun v ↦
      (TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup v).property
    have hcomp : ContMDiff 𝓘(ℝ, Fin 2 → EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ω
        (fun w : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦
          TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
            (WithLp.ofLp (w 0)) (WithLp.ofLp (w 1)) i j) := by
      have hc (a : Fin 2) (b : Fin 3) :
          ContMDiff 𝓘(ℝ, Fin 2 → EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ω
            (fun w : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ (w a).ofLp b) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) b).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) a)).contDiff.contMDiff
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact (hc 0 i).congr fun w ↦
          congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero
            (w 0).ofLp (w 1).ofLp) i
      · exact (hc 1 i).congr fun w ↦
          congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one
            (w 0).ofLp (w 1).ofLp) i
      · have hcol2 : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin 3),
            TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
              (w 0).ofLp (w 1).ofLp i 2 =
              ((w 0).ofLp ⨯₃ (w 1).ofLp) i := fun w ↦
          congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two
            (w 0).ofLp (w 1).ofLp) i
        simp_rw [hcol2]
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact (((hc 0 1).mul (hc 1 2)).sub ((hc 0 2).mul (hc 1 1))).congr fun w ↦ by
            simp [cross_apply]
        · exact (((hc 0 2).mul (hc 1 0)).sub ((hc 0 0).mul (hc 1 2))).congr fun w ↦ by
            simp [cross_apply]
        · exact (((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).congr fun w ↦ by
            simp [cross_apply]
    exact (hcomp.comp (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin 3)) 2 (r := ω))).congr
      fun v ↦ by simp [TauCeti.coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_apply]
  contMDiff_invFun := by
    have hinv_coe :
        (fun A : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
          (TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup.symm A :
            Fin 2 → EuclideanSpace ℝ (Fin 3))) =
        fun A : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
          ![WithLp.toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col 0),
            WithLp.toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col 1)] := by
      ext A i j
      rw [TauCeti.coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_apply]
    refine ContMDiff.codRestrict_stiefel ?_ fun A ↦
      (TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup.symm A).property
    have hcol (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ω
        (fun A : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
          WithLp.toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col k)) := by
      let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
      exact e.contDiff.contMDiff.comp (contMDiff_pi_module_iff.2 fun i ↦
        contMDiff_entry_coe i k)
    have hpi : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 2 → EuclideanSpace ℝ (Fin 3)) ω
        (fun A : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
          ![WithLp.toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col 0),
            WithLp.toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col 1)]) := by
      refine contMDiff_pi_module_iff.2 fun i ↦ ?_
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · exact (hcol 0).congr fun A ↦ rfl
      · exact (hcol 1).congr fun A ↦ rfl
    exact hpi.congr fun A ↦ congrFun hinv_coe A

@[simp, grind =]
theorem stiefelTwoDiffeomorphSO3_toHomeomorph :
    stiefelTwoDiffeomorphSO3.toHomeomorph =
      TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup := by
  ext v
  rfl

@[simp, grind =]
theorem stiefelTwoDiffeomorphSO3_apply (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    stiefelTwoDiffeomorphSO3 v = TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup v := rfl

@[simp, grind =]
theorem stiefelTwoDiffeomorphSO3_symm_apply (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    stiefelTwoDiffeomorphSO3.symm A =
      TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup.symm A := rfl

end Matrix.specialOrthogonalGroup
