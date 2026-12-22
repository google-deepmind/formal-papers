module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Contractive Linear Projections and Isometric Involutions

This module develops the operator-theoretic theory of contractive bounded linear projections
(`NormedSpace.IsContractiveProjection`), their closed ranges and fixed-point subspaces, their
correspondence with isometric linear involutions `U = 2 • P - id` on real normed spaces, and the
unconditional Hilbert-space theorem that every contractive linear projection on a real inner
product space is orthogonal, has a contractive complementary projection `id - P`, and induces an
isometric reflection `2 • P - id`, proved under standard Lean axioms.

## Main declarations

* `NormedSpace.IsContractiveProjection`: predicate on `P : E →L[𝕜] E` asserting idempotence
  (`IsIdempotentElem P`) and operator-norm contractivity (`‖P‖ ≤ 1`).
* `NormedSpace.isIdempotentElem_id_sub_iff`, `NormedSpace.isClosed_range_of_isIdempotentElem`,
  `NormedSpace.IsContractiveProjection.fixedPoints_eq_range`,
  `NormedSpace.IsContractiveProjection.lipschitzWith_one`: algebraic and topological API for
  idempotent and contractive projections.
* `NormedSpace.isometry_of_comp_self_eq_id_of_opNorm_le_one`,
  `NormedSpace.linearIsometryEquivOfInvolution`,
  `NormedSpace.isContractiveProjection_inv_two_smul_id_add`,
  `NormedSpace.two_smul_sub_id_comp_self`,
  `NormedSpace.isContractiveProjection_and_id_sub_and_opNorm_le_one_iff`,
  `NormedSpace.isContractiveProjection_and_id_sub_and_opNorm_iff_linearIsometryEquiv`:
  correspondence between contractive projections `P` with `‖2 • P - id‖ ≤ 1` and isometric linear
  involutions `U` via `P = (2 : ℝ)⁻¹ • (id + U)` and `U = 2 • P - id`.
* `NormedSpace.IsContractiveProjection.inner_apply_sub_apply_eq_zero`,
  `NormedSpace.IsContractiveProjection.id_sub`,
  `NormedSpace.IsContractiveProjection.norm_two_smul_sub_id_apply`,
  `NormedSpace.isContractiveProjection_iff_exists_linearIsometryEquiv_inner`: unconditional
  orthogonality, contractive complement, and isometric reflection theorems on real inner product
  spaces.
* `NormedSpace.exists_isContractiveProjection_not_id_sub_pi_fin_two`: sharpness witness on
  `Fin 2 → ℝ` showing that a contractive projection on a general Banach space need not have a
  contractive complement or induce an isometry `2 • P - id`.

## References

* Arian Bërdëllima, Gabriele Steidl, *On $α$-Firmly Nonexpansive Operators in $r$-Uniformly
  Convex Spaces*, arXiv:2104.05304 (2021) (source licensed under CC BY 4.0).
-/

public section

open Function Set

namespace NormedSpace

/-! ### Idempotent continuous linear operators -/

section Idempotent

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Idempotence of a continuous linear endomorphism `P` is equivalent to `P.comp P = P`. -/
theorem isIdempotentElem_iff_comp_self {P : E →L[𝕜] E} :
    IsIdempotentElem P ↔ P.comp P = P := by
  rfl

/-- Idempotence of `P : E →L[𝕜] E` is equivalent to pointwise idempotence `∀ x, P (P x) = P x`. -/
theorem isIdempotentElem_iff_forall_apply {P : E →L[𝕜] E} :
    IsIdempotentElem P ↔ ∀ x : E, P (P x) = P x := by
  rw [isIdempotentElem_iff_comp_self, ContinuousLinearMap.ext_iff]
  rfl

/-- The complementary operator `id - P` is idempotent if and only if `P` is idempotent. -/
theorem isIdempotentElem_id_sub_iff {P : E →L[𝕜] E} :
    IsIdempotentElem (ContinuousLinearMap.id 𝕜 E - P) ↔ IsIdempotentElem P := by
  simp only [isIdempotentElem_iff_forall_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub]
  exact ⟨fun h x ↦ (sub_eq_zero.mp (sub_eq_self.mp (h x))).symm,
    fun h x ↦ by rw [h x, sub_self, sub_zero]⟩

/-- The fixed-point set of an idempotent continuous linear map coincides with its range. -/
theorem fixedPoints_eq_range_of_isIdempotentElem {P : E →L[𝕜] E} (hP : IsIdempotentElem P) :
    fixedPoints P = range P := by
  ext x
  simp only [mem_fixedPoints, IsFixedPt, mem_range]
  exact ⟨fun hx ↦ ⟨x, hx⟩, fun ⟨y, hy⟩ ↦ hy ▸ isIdempotentElem_iff_forall_apply.mp hP y⟩

/-- The fixed-point set of an idempotent continuous linear map coincides with the underlying set
of `LinearMap.range P.toLinearMap`. -/
theorem fixedPoints_eq_linearMap_range_of_isIdempotentElem {P : E →L[𝕜] E}
    (hP : IsIdempotentElem P) :
    fixedPoints P = (LinearMap.range P.toLinearMap : Set E) := by
  rw [fixedPoints_eq_range_of_isIdempotentElem hP]
  rfl

end Idempotent

section ClosedRange

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a normed space, the range of any idempotent continuous linear map `P : E →L[𝕜] E` is closed
in the norm topology because `Set.range P = {x | P x = x}`. -/
theorem isClosed_range_of_isIdempotentElem {P : E →L[𝕜] E} (hP : IsIdempotentElem P) :
    IsClosed (range P) := by
  rw [← fixedPoints_eq_range_of_isIdempotentElem hP]
  exact isClosed_eq P.continuous continuous_id

/-- On a normed space, `(LinearMap.range P.toLinearMap : Set E)` is closed for any idempotent
`P : E →L[𝕜] E`. -/
theorem isClosed_linearMap_range_of_isIdempotentElem {P : E →L[𝕜] E} (hP : IsIdempotentElem P) :
    IsClosed (LinearMap.range P.toLinearMap : Set E) :=
  isClosed_range_of_isIdempotentElem hP

end ClosedRange

/-! ### Contractive bounded linear projections -/

section ContractiveProjection

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A bounded linear endomorphism `P : E →L[𝕜] E` is a **contractive projection** if `P` is
idempotent (`P.comp P = P`) and has operator norm `‖P‖ ≤ 1`. -/
def IsContractiveProjection (P : E →L[𝕜] E) : Prop :=
  IsIdempotentElem P ∧ ‖P‖ ≤ 1

/-- Definitional equality for `NormedSpace.IsContractiveProjection`. -/
theorem isContractiveProjection_def (P : E →L[𝕜] E) :
    IsContractiveProjection P = (IsIdempotentElem P ∧ ‖P‖ ≤ 1) := by
  rfl

@[simp, grind =]
theorem isContractiveProjection_iff {P : E →L[𝕜] E} :
    IsContractiveProjection P ↔ IsIdempotentElem P ∧ ‖P‖ ≤ 1 := by
  rfl

/-- Extract idempotence from `IsContractiveProjection`. -/
theorem IsContractiveProjection.isIdempotentElem {P : E →L[𝕜] E}
    (hP : IsContractiveProjection P) : IsIdempotentElem P :=
  hP.1

/-- Extract the operator-norm bound `‖P‖ ≤ 1` from `IsContractiveProjection`. -/
theorem IsContractiveProjection.opNorm_le_one {P : E →L[𝕜] E}
    (hP : IsContractiveProjection P) : ‖P‖ ≤ 1 :=
  hP.2

/-- Self-composition identity `P.comp P = P` for a contractive projection. -/
theorem IsContractiveProjection.comp_self {P : E →L[𝕜] E}
    (hP : IsContractiveProjection P) : P.comp P = P :=
  hP.isIdempotentElem

/-- Pointwise idempotence `P (P x) = P x` for a contractive projection. -/
theorem IsContractiveProjection.apply_idem {P : E →L[𝕜] E}
    (hP : IsContractiveProjection P) (x : E) : P (P x) = P x :=
  isIdempotentElem_iff_forall_apply.mp hP.isIdempotentElem x

/-- Pointwise norm contractivity `‖P x‖ ≤ ‖x‖` for a contractive projection. -/
theorem IsContractiveProjection.norm_apply_le {P : E →L[𝕜] E}
    (hP : IsContractiveProjection P) (x : E) : ‖P x‖ ≤ ‖x‖ :=
  (P.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hP.opNorm_le_one)

/-- Pointwise characterization of `IsContractiveProjection` via `P (P x) = P x` and
`‖P x‖ ≤ ‖x‖`. -/
theorem isContractiveProjection_iff_forall_norm_le {P : E →L[𝕜] E} :
    IsContractiveProjection P ↔ (∀ x : E, P (P x) = P x) ∧ ∀ x : E, ‖P x‖ ≤ ‖x‖ := by
  rw [isContractiveProjection_iff, isIdempotentElem_iff_forall_apply]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ (P.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) h), fun h ↦ P.opNorm_le_bound zero_le_one fun x ↦ ?_⟩
  rw [one_mul]
  exact h x

/-- Every contractive linear projection is `1`-Lipschitz (`LipschitzWith 1 P`), i.e.
nonexpansive. -/
theorem IsContractiveProjection.lipschitzWith_one {P : E →L[𝕜] E}
    (hP : IsContractiveProjection P) : LipschitzWith 1 P := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hP.norm_apply_le (x - y)

/-- The fixed-point set of a contractive linear projection equals `Set.range P`. -/
theorem IsContractiveProjection.fixedPoints_eq_range {P : E →L[𝕜] E}
    (hP : IsContractiveProjection P) : fixedPoints P = range P :=
  fixedPoints_eq_range_of_isIdempotentElem hP.isIdempotentElem

/-- The fixed-point set of a contractive linear projection equals
`(LinearMap.range P.toLinearMap : Set E)`. -/
theorem IsContractiveProjection.fixedPoints_eq_linearMap_range {P : E →L[𝕜] E}
    (hP : IsContractiveProjection P) : fixedPoints P = (LinearMap.range P.toLinearMap : Set E) :=
  fixedPoints_eq_linearMap_range_of_isIdempotentElem hP.isIdempotentElem

/-- Characterization of contractivity of the complementary operator `id - P`. -/
theorem isContractiveProjection_id_sub_iff {P : E →L[𝕜] E} :
    IsContractiveProjection (ContinuousLinearMap.id 𝕜 E - P) ↔
      IsIdempotentElem P ∧ ‖ContinuousLinearMap.id 𝕜 E - P‖ ≤ 1 := by
  rw [isContractiveProjection_iff, isIdempotentElem_id_sub_iff]

/-- The zero operator is a contractive linear projection. -/
theorem isContractiveProjection_zero :
    IsContractiveProjection (0 : E →L[𝕜] E) := by
  rw [isContractiveProjection_iff]
  exact ⟨IsIdempotentElem.zero, by simp⟩

/-- The identity operator `ContinuousLinearMap.id 𝕜 E` is a contractive linear projection. -/
theorem isContractiveProjection_id :
    IsContractiveProjection (ContinuousLinearMap.id 𝕜 E) := by
  rw [isContractiveProjection_iff]
  exact ⟨IsIdempotentElem.one, ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)⟩

end ContractiveProjection

section ClosedRangeContractive

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a normed space, the range of a contractive linear projection is closed. -/
theorem IsContractiveProjection.isClosed_range {P : E →L[𝕜] E}
    (hP : IsContractiveProjection P) : IsClosed (range P) :=
  isClosed_range_of_isIdempotentElem hP.isIdempotentElem

/-- On a normed space, `(LinearMap.range P.toLinearMap : Set E)` is closed for a contractive
projection `P`. -/
theorem IsContractiveProjection.isClosed_linearMap_range {P : E →L[𝕜] E}
    (hP : IsContractiveProjection P) : IsClosed (LinearMap.range P.toLinearMap : Set E) :=
  isClosed_linearMap_range_of_isIdempotentElem hP.isIdempotentElem

end ClosedRangeContractive

/-! ### Correspondence with isometric linear involutions on real spaces -/

section RealInvolution

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any bounded real-linear involution `U : E →L[ℝ] E` (`U.comp U = id`) with `‖U‖ ≤ 1` is
norm-preserving (`∀ x, ‖U x‖ = ‖x‖`). -/
theorem isometry_of_comp_self_eq_id_of_opNorm_le_one {U : E →L[ℝ] E}
    (hU : U.comp U = ContinuousLinearMap.id ℝ E) (hn : ‖U‖ ≤ 1) (x : E) :
    ‖U x‖ = ‖x‖ := by
  have hle : ∀ y : E, ‖U y‖ ≤ ‖y‖ := fun y ↦
    (U.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hn)
  have hxx : U (U x) = x := DFunLike.congr_fun hU x
  refine le_antisymm (hle x) ?_
  calc
    ‖x‖ = ‖U (U x)‖ := by rw [hxx]
    _ ≤ ‖U x‖ := hle (U x)

/-- Package a norm-preserving continuous linear involution `U : E →L[ℝ] E` (`U.comp U = id`,
`∀ x, ‖U x‖ = ‖x‖`) as a self-inverse `LinearIsometryEquiv` (`E ≃ₗᵢ[ℝ] E`). -/
def linearIsometryEquivOfInvolution (U : E →L[ℝ] E)
    (hU_idem : U.comp U = ContinuousLinearMap.id ℝ E)
    (hU_norm : ∀ x : E, ‖U x‖ = ‖x‖) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv :=
    { toLinearMap := U.toLinearMap
      invFun := U
      left_inv := fun x ↦ DFunLike.congr_fun hU_idem x
      right_inv := fun x ↦ DFunLike.congr_fun hU_idem x }
  norm_map' := hU_norm

@[simp]
theorem linearIsometryEquivOfInvolution_apply (U : E →L[ℝ] E)
    (hU_idem : U.comp U = ContinuousLinearMap.id ℝ E)
    (hU_norm : ∀ x : E, ‖U x‖ = ‖x‖) (x : E) :
    linearIsometryEquivOfInvolution U hU_idem hU_norm x = U x := by
  rfl

@[simp]
theorem linearIsometryEquivOfInvolution_symm (U : E →L[ℝ] E)
    (hU_idem : U.comp U = ContinuousLinearMap.id ℝ E)
    (hU_norm : ∀ x : E, ‖U x‖ = ‖x‖) :
    (linearIsometryEquivOfInvolution U hU_idem hU_norm).symm =
      linearIsometryEquivOfInvolution U hU_idem hU_norm := by
  ext x
  rfl

/-- For any norm-preserving continuous linear involution `U : E →L[ℝ] E`, the half-sum
`P = (2 : ℝ)⁻¹ • (id + U)` is a contractive linear projection. -/
theorem isContractiveProjection_inv_two_smul_id_add {U : E →L[ℝ] E}
    (hU_idem : U.comp U = ContinuousLinearMap.id ℝ E)
    (hU_norm : ∀ x : E, ‖U x‖ = ‖x‖) :
    IsContractiveProjection ((2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E + U)) := by
  rw [isContractiveProjection_iff_forall_norm_le]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hxx : U (U x) = x := DFunLike.congr_fun hU_idem x
    simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply, map_smul, map_add, hxx]
    module
  · simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
    calc
      (2 : ℝ)⁻¹ * ‖x + U x‖ ≤ (2 : ℝ)⁻¹ * (‖x‖ + ‖U x‖) := by
        gcongr
        exact norm_add_le x (U x)
      _ = ‖x‖ := by
        rw [hU_norm x]
        ring

/-- For any norm-preserving continuous linear involution `U : E →L[ℝ] E`, the half-difference
`(2 : ℝ)⁻¹ • (id - U)` is a contractive linear projection. -/
theorem isContractiveProjection_inv_two_smul_id_sub {U : E →L[ℝ] E}
    (hU_idem : U.comp U = ContinuousLinearMap.id ℝ E)
    (hU_norm : ∀ x : E, ‖U x‖ = ‖x‖) :
    IsContractiveProjection ((2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E - U)) := by
  have hneg_idem : (-U).comp (-U) = ContinuousLinearMap.id ℝ E := by
    ext x
    simpa using DFunLike.congr_fun hU_idem x
  have hneg_norm : ∀ x : E, ‖(-U) x‖ = ‖x‖ := fun x ↦ by
    simpa using hU_norm x
  simpa [sub_eq_add_neg] using isContractiveProjection_inv_two_smul_id_add hneg_idem hneg_norm

/-- Algebraic identity identifying `id - (2 : ℝ)⁻¹ • (id + U)` with `(2 : ℝ)⁻¹ • (id - U)` and
`2 • ((2 : ℝ)⁻¹ • (id + U)) - id` with `U`, together with simultaneous contractivity. -/
theorem isContractiveProjection_and_id_sub_inv_two_smul_id_add {U : E →L[ℝ] E}
    (hU_idem : U.comp U = ContinuousLinearMap.id ℝ E)
    (hU_norm : ∀ x : E, ‖U x‖ = ‖x‖) :
    IsContractiveProjection ((2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E + U)) ∧
      IsContractiveProjection
        (ContinuousLinearMap.id ℝ E - (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E + U)) ∧
      2 • ((2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E + U)) - ContinuousLinearMap.id ℝ E = U := by
  refine ⟨isContractiveProjection_inv_two_smul_id_add hU_idem hU_norm, ?_, ?_⟩
  · have hsub :
        ContinuousLinearMap.id ℝ E - (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E + U) =
          (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E - U) := by
      ext x
      simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply]
      module
    rw [hsub]
    exact isContractiveProjection_inv_two_smul_id_sub hU_idem hU_norm
  · rw [two_nsmul]
    ext x
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply]
    module

/-- For any idempotent `P : E →L[ℝ] E`, the reflection operator `U = 2 • P - id` is an algebraic
involution satisfying `U.comp U = id`. -/
theorem two_smul_sub_id_comp_self {P : E →L[ℝ] E} (hP : IsIdempotentElem P) :
    (2 • P - ContinuousLinearMap.id ℝ E).comp (2 • P - ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ E := by
  rw [two_nsmul]
  ext x
  have hx : P (P x) = P x := isIdempotentElem_iff_forall_apply.mp hP x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, map_sub, map_add, hx]
  abel

/-- Reconstruction identity `P = (2 : ℝ)⁻¹ • (id + (2 • P - id))` for any `P : E →L[ℝ] E`. -/
theorem eq_inv_two_smul_id_add_two_smul_sub_id (P : E →L[ℝ] E) :
    P = (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E + (2 • P - ContinuousLinearMap.id ℝ E)) := by
  rw [two_nsmul]
  ext x
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply]
  module

/-- Complementary reconstruction identity `id - P = (2 : ℝ)⁻¹ • (id - (2 • P - id))`. -/
theorem id_sub_eq_inv_two_smul_id_sub_two_smul_sub_id (P : E →L[ℝ] E) :
    ContinuousLinearMap.id ℝ E - P =
      (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E - (2 • P - ContinuousLinearMap.id ℝ E)) := by
  rw [two_nsmul]
  ext x
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply]
  module

/-- Universal real-normed-space characterization: `P` and `id - P` are contractive projections with
`‖2 • P - id‖ ≤ 1` if and only if `P = (2 : ℝ)⁻¹ • (id + U)` for a norm-preserving continuous
linear involution `U : E →L[ℝ] E`. -/
theorem isContractiveProjection_and_id_sub_and_opNorm_le_one_iff {P : E →L[ℝ] E} :
    (IsContractiveProjection P ∧
        IsContractiveProjection (ContinuousLinearMap.id ℝ E - P) ∧
        ‖2 • P - ContinuousLinearMap.id ℝ E‖ ≤ 1) ↔
      ∃ U : E →L[ℝ] E, (∀ x : E, ‖U x‖ = ‖x‖) ∧
        U.comp U = ContinuousLinearMap.id ℝ E ∧
        P = (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E + U) := by
  constructor
  · rintro ⟨hP, -, hnorm⟩
    have hU_idem := two_smul_sub_id_comp_self hP.isIdempotentElem
    refine ⟨2 • P - ContinuousLinearMap.id ℝ E,
      isometry_of_comp_self_eq_id_of_opNorm_le_one hU_idem hnorm, hU_idem,
      eq_inv_two_smul_id_add_two_smul_sub_id P⟩
  · rintro ⟨U, hU_norm, hU_idem, rfl⟩
    rcases isContractiveProjection_and_id_sub_inv_two_smul_id_add hU_idem hU_norm with
      ⟨hP, hPc, h2P⟩
    refine ⟨hP, hPc, ?_⟩
    rw [h2P]
    exact U.opNorm_le_bound zero_le_one fun x ↦ by rw [one_mul, hU_norm x]

/-- Universal real-normed-space characterization packaged with `LinearIsometryEquiv` (`E ≃ₗᵢ[ℝ] E`):
`P` and `id - P` are contractive projections with `‖2 • P - id‖ ≤ 1` if and only if there exists a
self-inverse linear isometric equivalence `U : E ≃ₗᵢ[ℝ] E` such that
`∀ x, P x = (2 : ℝ)⁻¹ • (x + U x)`. -/
theorem isContractiveProjection_and_id_sub_and_opNorm_iff_linearIsometryEquiv {P : E →L[ℝ] E} :
    (IsContractiveProjection P ∧
        IsContractiveProjection (ContinuousLinearMap.id ℝ E - P) ∧
        ‖2 • P - ContinuousLinearMap.id ℝ E‖ ≤ 1) ↔
      ∃ U : E ≃ₗᵢ[ℝ] E, (∀ x : E, U (U x) = x) ∧
        ∀ x : E, P x = (2 : ℝ)⁻¹ • (x + U x) := by
  rw [isContractiveProjection_and_id_sub_and_opNorm_le_one_iff]
  constructor
  · rintro ⟨U, hU_norm, hU_idem, hP_eq⟩
    refine ⟨linearIsometryEquivOfInvolution U hU_idem hU_norm,
      fun x ↦ DFunLike.congr_fun hU_idem x, fun x ↦ ?_⟩
    have hx := DFunLike.congr_fun hP_eq x
    simpa using hx
  · rintro ⟨U, hU_idem, hP_eq⟩
    let U_clm : E →L[ℝ] E := U.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨U_clm, fun x ↦ U.norm_map x, ?_, ?_⟩
    · ext x
      exact hU_idem x
    · ext x
      exact hP_eq x

end RealInvolution

/-! ### Unconditional Hilbert-space orthogonality and isometric reflection -/

section InnerProduct

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every contractive linear projection `P : H →L[ℝ] H` on a real inner product space has range
orthogonal to its kernel: `inner ℝ (P x) (y - P y) = 0` for all `x, y : H`. -/
theorem IsContractiveProjection.inner_apply_sub_apply_eq_zero {P : H →L[ℝ] H}
    (hP : IsContractiveProjection P) (x y : H) :
    inner ℝ (P x) (y - P y) = 0 := by
  set u : H := P x
  set v : H := y - P y
  have hPv : P v = 0 := by
    simp [v, map_sub, hP.apply_idem y]
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * inner ℝ u v + t ^ 2 * ‖v‖ ^ 2 := by
    intro t
    have hfixed : P (u + t • v) = u := by
      rw [map_add, map_smul, hP.apply_idem x, hPv, smul_zero, add_zero]
    have hle : ‖u‖ ≤ ‖u + t • v‖ := by
      simpa [hfixed] using hP.norm_apply_le (u + t • v)
    have hsq : ‖u‖ ^ 2 ≤ ‖u + t • v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg u) hle 2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hsq
    linarith
  set a : ℝ := inner ℝ u v
  set b : ℝ := ‖v‖ ^ 2
  have hb : 0 ≤ b := sq_nonneg ‖v‖
  rcases eq_or_lt_of_le hb with hb0 | hb_pos
  · have h := hquad (-a)
    rw [← hb0, mul_zero, add_zero] at h
    nlinarith
  · have h := hquad (-a / b)
    have hcalc : 2 * (-a / b) * a + (-a / b) ^ 2 * b = -(a ^ 2 / b) := by
      field_simp [hb_pos.ne']
      ring
    rw [hcalc] at h
    have hdiv : a ^ 2 / b ≤ 0 := by linarith
    have ha2_le : a ^ 2 ≤ 0 := by
      have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv hb
      rwa [div_mul_cancel₀ _ hb_pos.ne'] at hmul
    nlinarith [sq_nonneg a]

/-- Every contractive linear projection on a real inner product space is symmetric:
`inner ℝ (P x) y = inner ℝ x (P y)`. -/
theorem IsContractiveProjection.inner_apply_eq_inner_apply_left {P : H →L[ℝ] H}
    (hP : IsContractiveProjection P) (x y : H) :
    inner ℝ (P x) y = inner ℝ x (P y) := by
  have hy : y = P y + (y - P y) := by abel
  have hx : x = P x + (x - P x) := by abel
  have h1 : inner ℝ (P x) y = inner ℝ (P x) (P y) := by
    conv_lhs => rw [hy]
    rw [inner_add_right, hP.inner_apply_sub_apply_eq_zero x y, add_zero]
  have h2 : inner ℝ x (P y) = inner ℝ (P x) (P y) := by
    rw [real_inner_comm]
    conv_lhs => rw [hx]
    rw [inner_add_right, hP.inner_apply_sub_apply_eq_zero y x, add_zero, real_inner_comm]
  exact h1.trans h2.symm

/-- Pythagorean decomposition `‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2` for any contractive linear
projection on a real inner product space. -/
theorem IsContractiveProjection.norm_sq_eq_add_norm_sub_sq {P : H →L[ℝ] H}
    (hP : IsContractiveProjection P) (x : H) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have hx : x = P x + (x - P x) := by abel
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, hP.inner_apply_sub_apply_eq_zero x x]
  ring

/-- On a real inner product space, the complement `id - P` of any contractive linear projection `P`
is automatically a contractive linear projection. -/
theorem IsContractiveProjection.id_sub {P : H →L[ℝ] H}
    (hP : IsContractiveProjection P) :
    IsContractiveProjection (ContinuousLinearMap.id ℝ H - P) := by
  rw [isContractiveProjection_id_sub_iff]
  refine ⟨hP.isIdempotentElem,
    (ContinuousLinearMap.id ℝ H - P).opNorm_le_bound zero_le_one fun x ↦ ?_⟩
  rw [one_mul, sub_apply, ContinuousLinearMap.id_apply]
  have hsq : ‖x - P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hP.norm_sq_eq_add_norm_sub_sq x]
    nlinarith [sq_nonneg ‖P x‖]
  nlinarith [norm_nonneg (x - P x), norm_nonneg x]

/-- On a real inner product space, for every contractive linear projection `P`, the reflection
`2 • P - id` is norm-preserving (`∀ x, ‖(2 • P - id) x‖ = ‖x‖`) without assuming contractivity of
`id - P`. -/
theorem IsContractiveProjection.norm_two_smul_sub_id_apply {P : H →L[ℝ] H}
    (hP : IsContractiveProjection P) (x : H) :
    ‖(2 • P - ContinuousLinearMap.id ℝ H) x‖ = ‖x‖ := by
  have hrew : (2 • P - ContinuousLinearMap.id ℝ H) x = P x - (x - P x) := by
    rw [two_nsmul]
    simp only [sub_apply, add_apply, ContinuousLinearMap.id_apply]
    abel
  have hsq : ‖(2 • P - ContinuousLinearMap.id ℝ H) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [hrew, norm_sub_sq_real, hP.inner_apply_sub_apply_eq_zero x x,
      hP.norm_sq_eq_add_norm_sub_sq x]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Complete characterization of contractive linear projections on real inner product spaces:
`IsContractiveProjection P` holds (alone, without assuming `IsContractiveProjection (id - P)`) if
and only if `P` is the half-sum `(2 : ℝ)⁻¹ • (id + U)` of the identity and a self-inverse linear
isometric equivalence `U : H ≃ₗᵢ[ℝ] H`. -/
theorem isContractiveProjection_iff_exists_linearIsometryEquiv_inner {P : H →L[ℝ] H} :
    IsContractiveProjection P ↔
      ∃ U : H ≃ₗᵢ[ℝ] H, (∀ x : H, U (U x) = x) ∧
        ∀ x : H, P x = (2 : ℝ)⁻¹ • (x + U x) := by
  rw [← isContractiveProjection_and_id_sub_and_opNorm_iff_linearIsometryEquiv]
  refine ⟨fun hP ↦ ⟨hP, hP.id_sub, ?_⟩, fun h ↦ h.1⟩
  exact (2 • P - ContinuousLinearMap.id ℝ H).opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul, hP.norm_two_smul_sub_id_apply x]

end InnerProduct

/-! ### Non-Hilbert sharpness witness on `Fin 2 → ℝ` -/

section Sharpness

private def piFinTwoFirstBroadcast : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj (0 : Fin 2)

/-- On the two-dimensional Banach space `Fin 2 → ℝ` equipped with the supremum norm, there exists
a contractive linear projection `Q` whose complement `id - Q` is not contractive and whose
associated involution `2 • Q - id` fails to preserve norms. -/
theorem exists_isContractiveProjection_not_id_sub_pi_fin_two :
    ∃ Q : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      IsContractiveProjection Q ∧
      ¬ IsContractiveProjection (ContinuousLinearMap.id ℝ (Fin 2 → ℝ) - Q) ∧
      ∃ x : Fin 2 → ℝ, ‖(2 • Q - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x‖ ≠ ‖x‖ := by
  refine ⟨piFinTwoFirstBroadcast, ?_, ?_, ?_⟩
  · rw [isContractiveProjection_iff_forall_norm_le]
    refine ⟨fun v ↦ by ext i; rfl, fun v ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro i
    exact norm_le_pi_norm v 0
  · intro hQc
    let x : Fin 2 → ℝ := ![1, -1]
    have hx_norm : ‖x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> norm_num [x]
    have hle := hQc.norm_apply_le x
    have hcoord := (norm_le_pi_norm ((ContinuousLinearMap.id ℝ (Fin 2 → ℝ) -
      piFinTwoFirstBroadcast) x) 1).trans (hle.trans hx_norm)
    have hval : ‖((ContinuousLinearMap.id ℝ (Fin 2 → ℝ) -
        piFinTwoFirstBroadcast) x) 1‖ = 2 := by
      change ‖x 1 - x 0‖ = 2
      norm_num [x]
    linarith
  · let x : Fin 2 → ℝ := ![1, -1]
    refine ⟨x, fun heq ↦ ?_⟩
    have hx_norm : ‖x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> norm_num [x]
    have hcoord : ‖((2 • piFinTwoFirstBroadcast -
        ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x) 1‖ ≤ ‖x‖ := by
      rw [← heq]
      exact norm_le_pi_norm _ 1
    have hval : ‖((2 • piFinTwoFirstBroadcast -
        ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x) 1‖ = 3 := by
      rw [two_nsmul]
      change ‖(x 0 + x 0) - x 1‖ = 3
      norm_num [x]
    linarith

end Sharpness

end NormedSpace
