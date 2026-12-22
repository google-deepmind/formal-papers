module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Background Blaschke Geometry of Smooth Strictly Convex Domains

This file defines symmetric positive definite operator inverse square roots (`posDefInvSqrt`) on
`EuclideanSpace ℝ (Fin n)` and builds the background Cheng–Yau Blaschke-metric geometry of a
smooth strictly convex bounded domain `Ω = {x | ρ x < 0} ⊂ ℝⁿ`:

- `TauCeti.posDefInvSqrt`: symmetric positive definite inverse square root of a symmetric positive
  definite operator on `EuclideanSpace ℝ (Fin n)`.
- `TauCeti.SmoothStrictlyConvexDomain`: bounded smooth strictly convex domain `{x | ρ x < 0}` with
  automatic openness, convexity, closure/frontier characterizations, and nonvanishing boundary
  gradient.
- Background potential `u₀(x) = -√(-ρ(x))`, Blaschke metric `g₀(x) = (-u₀(x))⁻¹ D²u₀(x)`,
  Monge–Ampère density `F₀(x) = (-u₀(x))^(n+2) det(D²u₀(x))`, and exact boundary-smooth formula
  for `F₀`.
- Affine Blaschke charts `T_{x₀}(y) = x₀ + g₀(x₀)^{-1/2} y`, pulled-back metric `G_{x₀}`,
  rescaled defining function `chartScaledRho`, and `ChartRadius` / `IsUniformChartRadius`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace TauCeti

section PosDefOperators

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Coordinate matrix of a continuous linear endomorphism of `EuclideanSpace ℝ (Fin n)` in the
standard orthonormal basis. -/
def coordMatrix (A : E →L[ℝ] E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ⟪A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ

/-- Continuous linear endomorphism of `EuclideanSpace ℝ (Fin n)` associated to an `n × n` real
matrix in the standard orthonormal basis. -/
def ofCoordMatrix (M : Matrix (Fin n) (Fin n) ℝ) : E →L[ℝ] E :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

@[simp]
lemma coordMatrix_apply (A : E →L[ℝ] E) (i j : Fin n) :
    coordMatrix A i j = ⟪A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := rfl

@[simp]
lemma ofCoordMatrix_apply (M : Matrix (Fin n) (Fin n) ℝ) (v : E) (i : Fin n) :
    ofCoordMatrix M v i = ∑ j : Fin n, M i j * v j := by
  simp [ofCoordMatrix, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

lemma coordMatrix_apply_eq (A : E →L[ℝ] E) (i j : Fin n) :
    coordMatrix A i j = (A (EuclideanSpace.single j 1)) i := by
  rw [coordMatrix_apply, EuclideanSpace.inner_single_right]
  simp

lemma coordMatrix_mulVec (A : E →L[ℝ] E) (v : E) (i : Fin n) :
    (coordMatrix A *ᵥ v) i = A v i := by
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct, coordMatrix_apply_eq, map_smul, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

@[simp]
lemma ofCoordMatrix_coordMatrix (A : E →L[ℝ] E) : ofCoordMatrix (coordMatrix A) = A := by
  ext v i
  rw [ofCoordMatrix_apply]
  exact coordMatrix_mulVec A v i

@[simp]
lemma coordMatrix_ofCoordMatrix (M : Matrix (Fin n) (Fin n) ℝ) :
    coordMatrix (ofCoordMatrix M) = M := by
  ext i j
  rw [coordMatrix_apply_eq, ofCoordMatrix_apply]
  simp [EuclideanSpace.single]

lemma coordMatrix_comp (A B : E →L[ℝ] E) :
    coordMatrix (A.comp B) = coordMatrix A * coordMatrix B := by
  ext i j
  rw [coordMatrix_apply_eq, ContinuousLinearMap.comp_apply, ← coordMatrix_mulVec]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, coordMatrix_apply_eq]

@[simp]
lemma coordMatrix_id : coordMatrix (ContinuousLinearMap.id ℝ E) = 1 := by
  ext i j
  rw [coordMatrix_apply_eq, ContinuousLinearMap.id_apply, Matrix.one_apply]
  simp [EuclideanSpace.single]

lemma inner_eq_dotProduct_coordMatrix (A : E →L[ℝ] E) (v w : E) :
    ⟪A v, w⟫_ℝ = w.ofLp ⬝ᵥ (coordMatrix A *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordMatrix_mulVec]

lemma coordMatrix_isHermitian_iff (A : E →L[ℝ] E) :
    (coordMatrix A).IsHermitian ↔ A.toLinearMap.IsSymmetric := by
  constructor
  · intro h v w
    change ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ
    rw [inner_eq_dotProduct_coordMatrix, real_inner_comm, inner_eq_dotProduct_coordMatrix]
    have hT : (coordMatrix A)ᵀ = coordMatrix A := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  · intro h
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, coordMatrix_apply]
    have hij := h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    change ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ⟪EuclideanSpace.single i 1, A (EuclideanSpace.single j 1)⟫_ℝ at hij
    rwa [real_inner_comm (A (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)] at hij

lemma coordMatrix_posDef_iff (A : E →L[ℝ] E) :
    (coordMatrix A).PosDef ↔ A.toLinearMap.IsSymmetric ∧ ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hP⟩
    refine ⟨(coordMatrix_isHermitian_iff A).mp hH, fun v hv ↦ ?_⟩
    rw [inner_eq_dotProduct_coordMatrix]
    have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
    simpa [star_trivial] using hP hv'
  · rintro ⟨hS, hP⟩
    refine ⟨(coordMatrix_isHermitian_iff A).mpr hS, fun {x} hx ↦ ?_⟩
    let v : E := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h0 ↦ hx (by simpa [v] using congrArg WithLp.ofLp h0)
    have hpos := hP v hv
    rw [inner_eq_dotProduct_coordMatrix] at hpos
    simpa [star_trivial, v] using hpos

lemma det_toLinearMap_eq_coordMatrix_det (A : E →L[ℝ] E) :
    A.det = (coordMatrix A).det := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap = coordMatrix A := by
    ext i j
    rw [LinearMap.toMatrix_apply, coordMatrix_apply_eq]
    simp [b, EuclideanSpace.basisFun_apply]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis, hmat]

lemma trace_toLinearMap_eq_coordMatrix_trace (A : E →L[ℝ] E) :
    LinearMap.trace ℝ E A.toLinearMap = (coordMatrix A).trace := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap = coordMatrix A := by
    ext i j
    rw [LinearMap.toMatrix_apply, coordMatrix_apply_eq]
    simp [b, EuclideanSpace.basisFun_apply]
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis A.toLinearMap, hmat]

lemma isUnit_of_forall_inner_pos {A : E →L[ℝ] E} (hP : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) :
    IsUnit A := by
  have hinj : Function.Injective A.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hpos := hP v hv0
    change A v = 0 at hv
    rw [hv, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo A.toLinearMap hinj
  let eC : E ≃L[ℝ] E := e.toContinuousLinearEquiv
  refine ⟨⟨A, eC.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · exact ContinuousLinearMap.ext fun v ↦ eC.apply_symm_apply v
  · exact ContinuousLinearMap.ext fun v ↦ eC.symm_apply_apply v

private lemma ringInverse_comp_self {A : E →L[ℝ] E} (hU : IsUnit A) :
    Ring.inverse A ∘L A = ContinuousLinearMap.id ℝ E :=
  Ring.inverse_mul_cancel A hU

private lemma self_comp_ringInverse {A : E →L[ℝ] E} (hU : IsUnit A) :
    A ∘L Ring.inverse A = ContinuousLinearMap.id ℝ E :=
  Ring.mul_inverse_cancel A hU

lemma isSymmetric_ringInverse {A : E →L[ℝ] E} (hS : A.toLinearMap.IsSymmetric) (hU : IsUnit A) :
    (Ring.inverse A).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪Ring.inverse A v, w⟫_ℝ = ⟪v, Ring.inverse A w⟫_ℝ
  have hv : A (Ring.inverse A v) = v := by
    simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (self_comp_ringInverse hU) v
  have hw : A (Ring.inverse A w) = w := by
    simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (self_comp_ringInverse hU) w
  calc ⟪Ring.inverse A v, w⟫_ℝ
      = ⟪Ring.inverse A v, A (Ring.inverse A w)⟫_ℝ := by rw [hw]
    _ = ⟪A (Ring.inverse A v), Ring.inverse A w⟫_ℝ := (hS _ _).symm
    _ = ⟪v, Ring.inverse A w⟫_ℝ := by rw [hv]

lemma posDef_ringInverse {A : E →L[ℝ] E}
    (hP : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) :
    ∀ v : E, v ≠ 0 → 0 < ⟪Ring.inverse A v, v⟫_ℝ := by
  have hU := isUnit_of_forall_inner_pos hP
  intro v hv
  have hv' : Ring.inverse A v ≠ 0 := by
    intro h0
    have h1 : A (Ring.inverse A v) = v := by
      simpa [ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (self_comp_ringInverse hU) v
    rw [h0, map_zero] at h1
    exact hv h1.symm
  have hpos := hP (Ring.inverse A v) hv'
  have h1 : A (Ring.inverse A v) = v := by
    simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (self_comp_ringInverse hU) v
  rw [h1, real_inner_comm] at hpos
  exact hpos

lemma norm_le_of_isSymmetric_of_inner_le {A : E →L[ℝ] E} (hS : A.toLinearMap.IsSymmetric)
    {M : ℝ} (hM : 0 ≤ M) (hle : ∀ v : E, |⟪A v, v⟫_ℝ| ≤ M * ‖v‖ ^ 2) :
    ‖A‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound A hM fun v ↦ ?_
  by_cases hAv : A v = 0
  · rw [hAv, norm_zero]; positivity
  by_cases hv : v = 0
  · rw [hv, map_zero, norm_zero, mul_zero]
  let t : ℝ := ‖A v‖ / ‖v‖
  have ht : 0 < t := div_pos (norm_pos_iff.mpr hAv) (norm_pos_iff.mpr hv)
  have h1 := hle (t • v + A v)
  have h2 := hle (t • v - A v)
  have hpol : ⟪A (t • v + A v), t • v + A v⟫_ℝ - ⟪A (t • v - A v), t • v - A v⟫_ℝ =
      4 * t * ‖A v‖ ^ 2 := by
    have hsym : ⟪A (A v), v⟫_ℝ = ‖A v‖ ^ 2 := by
      have hs := hS (A v) v
      change ⟪A (A v), v⟫_ℝ = ⟪A v, A v⟫_ℝ at hs
      rw [hs, real_inner_self_eq_norm_sq]
    have hsym' : ⟪A v, A v⟫_ℝ = ‖A v‖ ^ 2 := real_inner_self_eq_norm_sq _
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hsym, hsym']
    ring
  have hpar : ‖t • v + A v‖ ^ 2 + ‖t • v - A v‖ ^ 2 = 2 * (‖t • v‖ ^ 2 + ‖A v‖ ^ 2) := by
    have h := parallelogram_law_with_norm ℝ (t • v) (A v)
    linarith
  have htv : ‖t • v‖ = ‖A v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
  have htv_sq : ‖t • v‖ ^ 2 = ‖A v‖ ^ 2 := by rw [htv]
  have h4 : 4 * t * ‖A v‖ ^ 2 ≤ 4 * M * ‖A v‖ ^ 2 := by
    have hle1 : ⟪A (t • v + A v), t • v + A v⟫_ℝ ≤ M * ‖t • v + A v‖ ^ 2 :=
      (le_abs_self _).trans h1
    have hle2 : -⟪A (t • v - A v), t • v - A v⟫_ℝ ≤ M * ‖t • v - A v‖ ^ 2 :=
      (neg_le_abs _).trans h2
    nlinarith [hpol, hpar, htv_sq]
  have hAv_sq : 0 < ‖A v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hAv)
  have htM : t ≤ M := by nlinarith
  exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mp htM

/-- Symmetric positive definite inverse square root of a symmetric positive definite operator on
`EuclideanSpace ℝ (Fin n)`. Returns `0` when the operator is not symmetric positive definite. -/
def posDefInvSqrt (A : E →L[ℝ] E) : E →L[ℝ] E := by
  classical
  exact if h : (coordMatrix A).PosDef then
    let hH : (coordMatrix A).IsHermitian := h.isHermitian
    let Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹
    ofCoordMatrix (Q * D * Qᴴ)
  else 0

lemma coordMatrix_posDefInvSqrt {A : E →L[ℝ] E} (h : (coordMatrix A).PosDef) :
    let hH := h.isHermitian
    let Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹
    coordMatrix (posDefInvSqrt A) = Q * D * Qᴴ := by
  classical
  simp [posDefInvSqrt, h]

lemma isSymmetric_posDefInvSqrt {A : E →L[ℝ] E} (hS : A.toLinearMap.IsSymmetric)
    (hP : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) :
    (posDefInvSqrt A).toLinearMap.IsSymmetric := by
  have hPD : (coordMatrix A).PosDef := (coordMatrix_posDef_iff A).mpr ⟨hS, hP⟩
  rw [← coordMatrix_isHermitian_iff, coordMatrix_posDefInvSqrt hPD]
  set hH := hPD.isHermitian
  set Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹
  change (Q * D * Qᴴ)ᴴ = Q * D * Qᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hDstar : star (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹) =
      fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹ := by
    ext i
    simp
  rw [hDstar]

lemma posDefInvSqrt_comp_self_comp_posDefInvSqrt {A : E →L[ℝ] E}
    (hS : A.toLinearMap.IsSymmetric) (hP : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) :
    posDefInvSqrt A ∘L A ∘L posDefInvSqrt A = ContinuousLinearMap.id ℝ E := by
  have hPD : (coordMatrix A).PosDef := (coordMatrix_posDef_iff A).mpr ⟨hS, hP⟩
  set hH := hPD.isHermitian
  set Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹
  have hQQ : Qᴴ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    exact h
  have hQQ' : Q * Qᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    exact h
  have hspec : coordMatrix A = Q * Matrix.diagonal hH.eigenvalues * Qᴴ := by
    simpa [Q, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hD : D * Matrix.diagonal hH.eigenvalues * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    have hev : 0 < hH.eigenvalues i := hPD.eigenvalues_pos i
    have hsq : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hev).ne'
    have hsq2 : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i :=
      Real.mul_self_sqrt hev.le
    calc (Real.sqrt (hH.eigenvalues i))⁻¹ * hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹
        = (Real.sqrt (hH.eigenvalues i))⁻¹ *
            (Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i)) *
            (Real.sqrt (hH.eigenvalues i))⁻¹ := by rw [hsq2]
      _ = 1 := by field_simp [hsq]
  rw [← ofCoordMatrix_coordMatrix (posDefInvSqrt A ∘L A ∘L posDefInvSqrt A),
    ← ofCoordMatrix_coordMatrix (ContinuousLinearMap.id ℝ E)]
  congr 1
  rw [coordMatrix_comp, coordMatrix_comp, coordMatrix_id]
  have hSmat : coordMatrix (posDefInvSqrt A) = Q * D * Qᴴ := coordMatrix_posDefInvSqrt hPD
  rw [hSmat]
  conv_lhs => arg 2; arg 1; rw [hspec]
  calc (Q * D * Qᴴ) * ((Q * Matrix.diagonal hH.eigenvalues * Qᴴ) * (Q * D * Qᴴ))
      = Q * D * (Qᴴ * Q) * Matrix.diagonal hH.eigenvalues * (Qᴴ * Q) * D * Qᴴ := by
        simp only [Matrix.mul_assoc]
    _ = Q * (D * Matrix.diagonal hH.eigenvalues * D) * Qᴴ := by
        rw [hQQ, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one, hQQ']

lemma posDef_posDefInvSqrt {A : E →L[ℝ] E} (hS : A.toLinearMap.IsSymmetric)
    (hP : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) :
    ∀ v : E, v ≠ 0 → 0 < ⟪posDefInvSqrt A v, v⟫_ℝ := by
  have hPD : (coordMatrix A).PosDef := (coordMatrix_posDef_iff A).mpr ⟨hS, hP⟩
  set hH := hPD.isHermitian
  set Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹
  have hQQ' : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  intro v hv
  rw [inner_eq_dotProduct_coordMatrix, coordMatrix_posDefInvSqrt hPD]
  set w : Fin n → ℝ := Qᴴ *ᵥ v.ofLp
  have hw : w ≠ 0 := by
    intro h0
    have h1 : Q *ᵥ (Qᴴ *ᵥ v.ofLp) = 0 := by
      change Q *ᵥ w = 0
      rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hQQ', Matrix.one_mulVec] at h1
    exact hv (WithLp.ofLp_injective 2 h1)
  have hval : v.ofLp ⬝ᵥ ((Q * D * Qᴴ) *ᵥ v.ofLp) =
      ∑ i : Fin n, (Real.sqrt (hH.eigenvalues i))⁻¹ * (w i) ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hQv : v.ofLp ᵥ* Q = w := by
      rw [← Matrix.mulVec_transpose]
      rfl
    rw [hQv, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, D, w, sq]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hval]
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · have := hPD.eigenvalues_pos j
    positivity
  · have := hPD.eigenvalues_pos i
    have : 0 < (w i) ^ 2 := sq_pos_of_ne_zero hi
    positivity

lemma posDefInvSqrt_sq_eq_ringInverse {A : E →L[ℝ] E} (hS : A.toLinearMap.IsSymmetric)
    (hP : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) :
    posDefInvSqrt A ∘L posDefInvSqrt A = Ring.inverse A := by
  have hU : IsUnit A := isUnit_of_forall_inner_pos hP
  have hSU : IsUnit (posDefInvSqrt A) := isUnit_of_forall_inner_pos (posDef_posDefInvSqrt hS hP)
  have hcomp := posDefInvSqrt_comp_self_comp_posDefInvSqrt hS hP
  have hleft : (posDefInvSqrt A ∘L posDefInvSqrt A) ∘L A = ContinuousLinearMap.id ℝ E := by
    have h1 : (posDefInvSqrt A ∘L A ∘L posDefInvSqrt A) ∘L Ring.inverse (posDefInvSqrt A) =
        Ring.inverse (posDefInvSqrt A) := by
      rw [hcomp, ContinuousLinearMap.id_comp]
    have h2 : posDefInvSqrt A ∘L A = Ring.inverse (posDefInvSqrt A) := by
      simpa [ContinuousLinearMap.comp_assoc, self_comp_ringInverse hSU] using h1
    calc (posDefInvSqrt A ∘L posDefInvSqrt A) ∘L A
        = posDefInvSqrt A ∘L (posDefInvSqrt A ∘L A) := ContinuousLinearMap.comp_assoc _ _ _
      _ = posDefInvSqrt A ∘L Ring.inverse (posDefInvSqrt A) := by rw [h2]
      _ = ContinuousLinearMap.id ℝ E := self_comp_ringInverse hSU
  calc posDefInvSqrt A ∘L posDefInvSqrt A
      = (posDefInvSqrt A ∘L posDefInvSqrt A) ∘L (A ∘L Ring.inverse A) := by
        rw [self_comp_ringInverse hU, ContinuousLinearMap.comp_id]
    _ = ((posDefInvSqrt A ∘L posDefInvSqrt A) ∘L A) ∘L Ring.inverse A :=
        (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = Ring.inverse A := by rw [hleft, ContinuousLinearMap.id_comp]

lemma inner_posDefInvSqrt_sq {A : E →L[ℝ] E} (hS : A.toLinearMap.IsSymmetric)
    (hP : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (v : E) :
    ‖posDefInvSqrt A v‖ ^ 2 = ⟪Ring.inverse A v, v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  have hs := isSymmetric_posDefInvSqrt hS hP v (posDefInvSqrt A v)
  change ⟪posDefInvSqrt A v, posDefInvSqrt A v⟫_ℝ =
    ⟪v, posDefInvSqrt A (posDefInvSqrt A v)⟫_ℝ at hs
  rw [hs, real_inner_comm]
  change ⟪(posDefInvSqrt A ∘L posDefInvSqrt A) v, v⟫_ℝ = _
  rw [posDefInvSqrt_sq_eq_ringInverse hS hP]

lemma inner_self_posDefInvSqrt {A : E →L[ℝ] E} (hS : A.toLinearMap.IsSymmetric)
    (hP : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (v : E) :
    ⟪A (posDefInvSqrt A v), posDefInvSqrt A v⟫_ℝ = ‖v‖ ^ 2 := by
  have hs := isSymmetric_posDefInvSqrt hS hP (A (posDefInvSqrt A v)) v
  change ⟪posDefInvSqrt A (A (posDefInvSqrt A v)), v⟫_ℝ =
    ⟪A (posDefInvSqrt A v), posDefInvSqrt A v⟫_ℝ at hs
  rw [← hs]
  change ⟪(posDefInvSqrt A ∘L A ∘L posDefInvSqrt A) v, v⟫_ℝ = _
  rw [posDefInvSqrt_comp_self_comp_posDefInvSqrt hS hP, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]

lemma norm_posDefInvSqrt_apply_le {A : E →L[ℝ] E} (hS : A.toLinearMap.IsSymmetric)
    (hP : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) (v : E) :
    ‖posDefInvSqrt A v‖ ≤ (Real.sqrt c)⁻¹ * ‖v‖ := by
  have hsq : c * ‖posDefInvSqrt A v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    calc c * ‖posDefInvSqrt A v‖ ^ 2
        ≤ ⟪A (posDefInvSqrt A v), posDefInvSqrt A v⟫_ℝ := hlow _
      _ = ‖v‖ ^ 2 := inner_self_posDefInvSqrt hS hP v
  have hle : ‖posDefInvSqrt A v‖ ^ 2 ≤ ((Real.sqrt c)⁻¹ * ‖v‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hc.le]
    exact (le_inv_mul_iff₀ hc).mpr hsq
  have hr : 0 ≤ (Real.sqrt c)⁻¹ * ‖v‖ := by positivity
  nlinarith [sq_nonneg (‖posDefInvSqrt A v‖ - (Real.sqrt c)⁻¹ * ‖v‖),
    norm_nonneg (posDefInvSqrt A v)]

end PosDefOperators

/-! ### Smooth Strictly Convex Bounded Domains and Background Blaschke Geometry -/

/-- A bounded smooth strictly convex domain `Ω = {x | ρ x < 0} ⊂ ℝⁿ` given by a smooth globally
convex defining function `ρ` whose Hessian is uniformly positive definite on `closure Ω`. -/
structure SmoothStrictlyConvexDomain (n : ℕ) where
  /-- Smooth defining function `ρ : ℝⁿ → ℝ`. -/
  ρ : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Global smoothness of `ρ`. -/
  smooth : ContDiff ℝ ∞ ρ
  /-- The sublevel set `{x | ρ x < 0}` is nonempty. -/
  nonempty : ({x | ρ x < 0}).Nonempty
  /-- The sublevel set `{x | ρ x < 0}` is bounded. -/
  bounded : Bornology.IsBounded {x | ρ x < 0}
  /-- Global convexity of `ρ` (ensuring connectedness and `closure Ω = {x | ρ x ≤ 0}`). -/
  convexOn : ConvexOn ℝ Set.univ ρ
  /-- Uniform strict-convexity lower bound on `closure Ω`. -/
  c₀ : ℝ
  /-- Positivity of the strict-convexity constant. -/
  hc₀ : 0 < c₀
  /-- Uniform positive definiteness of `D²ρ` on `closure Ω`. -/
  strictConvex : ∀ x ∈ closure {y | ρ y < 0}, ∀ v : EuclideanSpace ℝ (Fin n),
    c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ

private lemma strongConvex_quad_of_hessian_ge {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (smooth : ContDiff ℝ ∞ ρ) {c₀ : ℝ}
    (strictConvex : ∀ x v : EuclideanSpace ℝ (Fin n),
      c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ρ x + ⟪∇ ρ x, v⟫_ℝ + (c₀ / 2) * ‖v‖ ^ 2 ≤ ρ (x + v) := by
  let E := EuclideanSpace ℝ (Fin n)
  let φ : ℝ → ℝ := fun t ↦ ρ (x + t • v) - (ρ x + t * ⟪∇ ρ x, v⟫_ℝ + (c₀ / 2) * t ^ 2 * ‖v‖ ^ 2)
  have hφ1 : ∀ t, HasDerivAt φ
      (⟪∇ ρ (x + t • v), v⟫_ℝ - (⟪∇ ρ x, v⟫_ℝ + c₀ * t * ‖v‖ ^ 2)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add x
    have hρ : HasFDerivAt ρ (fderiv ℝ ρ (x + t • v)) (x + t • v) :=
      (smooth.differentiable (by simp) _).hasFDerivAt
    have h1 : HasDerivAt (fun s ↦ ρ (x + s • v)) ⟪∇ ρ (x + t • v), v⟫_ℝ t := by
      have hc := hρ.comp_hasDerivAt t hlin
      rw [inner_gradient_left]
      exact hc
    have h2 : HasDerivAt (fun s : ℝ ↦ ρ x + s * ⟪∇ ρ x, v⟫_ℝ + (c₀ / 2) * s ^ 2 * ‖v‖ ^ 2)
        (⟪∇ ρ x, v⟫_ℝ + c₀ * t * ‖v‖ ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ ρ x + s * ⟪∇ ρ x, v⟫_ℝ) ⟪∇ ρ x, v⟫_ℝ t := by
        simpa using ((hasDerivAt_id t).mul_const ⟪∇ ρ x, v⟫_ℝ).const_add (ρ x)
      have hb : HasDerivAt (fun s : ℝ ↦ (c₀ / 2) * s ^ 2 * ‖v‖ ^ 2) (c₀ * t * ‖v‖ ^ 2) t := by
        have hs := (hasDerivAt_pow 2 t).const_mul (c₀ / 2) |>.mul_const (‖v‖ ^ 2)
        convert hs using 1
        ring
      exact ha.add hb
    exact h1.sub h2
  have hψ : ∀ t, HasDerivAt (fun s ↦ ⟪∇ ρ (x + s • v), v⟫_ℝ - (⟪∇ ρ x, v⟫_ℝ + c₀ * s * ‖v‖ ^ 2))
      (⟪fderiv ℝ (∇ ρ) (x + t • v) v, v⟫_ℝ - c₀ * ‖v‖ ^ 2) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add x
    have hgr : ContDiff ℝ ∞ (∇ ρ) :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (smooth.fderiv_right (m := ∞) (by simp))
    have h1 := ((hgr.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin).inner ℝ
      (hasDerivAt_const t v)
    have h2 : HasDerivAt (fun s : ℝ ↦ ⟪∇ ρ x, v⟫_ℝ + c₀ * s * ‖v‖ ^ 2) (c₀ * ‖v‖ ^ 2) t := by
      have := ((hasDerivAt_id t).const_mul c₀).mul_const (‖v‖ ^ 2) |>.const_add ⟪∇ ρ x, v⟫_ℝ
      simpa using this
    have hsub := h1.sub h2
    simp only [Function.comp_apply, inner_zero_right, zero_add] at hsub
    exact hsub
  have hderiv_nonneg : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ ⟪∇ ρ (x + t • v), v⟫_ℝ - (⟪∇ ρ x, v⟫_ℝ + c₀ * t * ‖v‖ ^ 2) := by
    intro t ht
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (hψ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ by rw [(hψ s).deriv]; linarith [strictConvex (x + s • v) v])
    have h0 := hmono (left_mem_Icc.mpr zero_le_one) ht ht.1
    simpa using h0
  have hφ_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun s _ ↦ (hφ1 s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hφ1 s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hφ1 s).deriv]; exact hderiv_nonneg s (interior_subset hs))
  have h01 := hφ_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [φ, zero_smul, add_zero, zero_mul, sq, mul_zero, sub_self, one_smul, one_mul,
    mul_one] at h01
  linarith

/-- Global convexity of a smooth function whose Hessian satisfies `c₀ ‖v‖² ≤ ⟪D²ρ(x) v, v⟫`. -/
lemma convexOn_of_global_strictConvex {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (smooth : ContDiff ℝ ∞ ρ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (strictConvex : ∀ x v : EuclideanSpace ℝ (Fin n),
      c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) :
    ConvexOn ℝ Set.univ ρ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hx := strongConvex_quad_of_hessian_ge smooth strictConvex z (x - z)
  have hy := strongConvex_quad_of_hessian_ge smooth strictConvex z (y - z)
  rw [add_sub_cancel] at hx hy
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z)
        = (a • x + b • y) - (a + b) • z := by
          rw [smul_sub, smul_sub, add_smul]
          abel
      _ = z - z := by rw [hab, one_smul]
      _ = 0 := sub_self z
  have hinner : a * ⟪∇ ρ z, x - z⟫_ℝ + b * ⟪∇ ρ z, y - z⟫_ℝ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]
  have hq1 : ρ z + ⟪∇ ρ z, x - z⟫_ℝ ≤ ρ x := by
    linarith [mul_nonneg (half_pos hc₀).le (sq_nonneg ‖x - z‖)]
  have hq2 : ρ z + ⟪∇ ρ z, y - z⟫_ℝ ≤ ρ y := by
    linarith [mul_nonneg (half_pos hc₀).le (sq_nonneg ‖y - z‖)]
  have hmul := add_le_add (mul_le_mul_of_nonneg_left hq1 ha) (mul_le_mul_of_nonneg_left hq2 hb)
  have hsum : a * (ρ z + ⟪∇ ρ z, x - z⟫_ℝ) + b * (ρ z + ⟪∇ ρ z, y - z⟫_ℝ) = ρ z := by
    have : a * ρ z + b * ρ z = (a + b) * ρ z := (add_mul a b (ρ z)).symm
    rw [hab, one_mul] at this
    linarith
  simp only [smul_eq_mul]
  linarith

/-- Boundedness of the negative sublevel set `{x | ρ x < 0}` for globally strongly convex `ρ`. -/
lemma isBounded_sublevel_of_global_strictConvex {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (smooth : ContDiff ℝ ∞ ρ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (strictConvex : ∀ x v : EuclideanSpace ℝ (Fin n),
      c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) :
    Bornology.IsBounded {x | ρ x < 0} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  let R : ℝ := (4 * ‖∇ ρ 0‖ + 2 * Real.sqrt (c₀ * (|ρ 0| + 1))) / c₀ + 1
  refine ⟨R, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hq := strongConvex_quad_of_hessian_ge smooth strictConvex 0 x
  rw [zero_add] at hq
  have hcs : -‖∇ ρ 0‖ * ‖x‖ ≤ ⟪∇ ρ 0, x⟫_ℝ := by
    have := abs_real_inner_le_norm (∇ ρ 0) x
    linarith [(neg_le_abs _).trans this]
  have hneg : ρ x < 0 := hx
  have hquad_ineq : (c₀ / 2) * ‖x‖ ^ 2 - ‖∇ ρ 0‖ * ‖x‖ - |ρ 0| ≤ 0 := by
    linarith [neg_abs_le (ρ 0)]
  by_contra hlt
  push Not at hlt
  have hR_split : R = 4 * ‖∇ ρ 0‖ / c₀ + 2 * Real.sqrt (c₀ * (|ρ 0| + 1)) / c₀ + 1 := by
    simp only [R, add_div]
  have h1 : 4 * ‖∇ ρ 0‖ / c₀ < ‖x‖ := by
    have : 0 ≤ 2 * Real.sqrt (c₀ * (|ρ 0| + 1)) / c₀ := by positivity
    linarith [hlt, hR_split]
  have h3 : 2 * Real.sqrt (c₀ * (|ρ 0| + 1)) / c₀ < ‖x‖ := by
    have : 0 ≤ 4 * ‖∇ ρ 0‖ / c₀ := by positivity
    linarith [hlt, hR_split]
  have h1' : 4 * ‖∇ ρ 0‖ < c₀ * ‖x‖ := by
    have := (div_lt_iff₀ hc₀).mp h1
    linarith
  have h3' : 2 * Real.sqrt (c₀ * (|ρ 0| + 1)) < c₀ * ‖x‖ := by
    have := (div_lt_iff₀ hc₀).mp h3
    linarith
  have h4 : |ρ 0| < (c₀ / 4) * ‖x‖ ^ 2 := by
    have hnn : 0 ≤ 2 * Real.sqrt (c₀ * (|ρ 0| + 1)) := by positivity
    have hsq := mul_self_lt_mul_self hnn h3'
    have hsq' : (2 * Real.sqrt (c₀ * (|ρ 0| + 1))) * (2 * Real.sqrt (c₀ * (|ρ 0| + 1))) =
        4 * (c₀ * (|ρ 0| + 1)) := by
      have hnonneg : 0 ≤ c₀ * (|ρ 0| + 1) := by positivity
      calc (2 * Real.sqrt (c₀ * (|ρ 0| + 1))) * (2 * Real.sqrt (c₀ * (|ρ 0| + 1)))
          = 4 * (Real.sqrt (c₀ * (|ρ 0| + 1)) * Real.sqrt (c₀ * (|ρ 0| + 1))) := by ring
        _ = 4 * (c₀ * (|ρ 0| + 1)) := by rw [Real.mul_self_sqrt hnonneg]
    nlinarith
  have hpos_x : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) h1
  have h5 : 0 < ‖x‖ * ((c₀ / 4) * ‖x‖ - ‖∇ ρ 0‖) := mul_pos hpos_x (by linarith)
  nlinarith

namespace SmoothStrictlyConvexDomain

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n)

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Smart constructor from a smooth globally strongly convex defining function `ρ`. -/
def ofGlobalStrictConvex (ρ : E → ℝ) (smooth : ContDiff ℝ ∞ ρ)
    (nonempty : ({x | ρ x < 0}).Nonempty) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (strictConvex : ∀ x v : E, c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) :
    SmoothStrictlyConvexDomain n :=
  ⟨ρ, smooth, nonempty,
    isBounded_sublevel_of_global_strictConvex smooth hc₀ strictConvex,
    convexOn_of_global_strictConvex smooth hc₀ strictConvex,
    c₀, hc₀, fun x _ v ↦ strictConvex x v⟩

/-- The open domain `Ω = {x | D.ρ x < 0}`. -/
def domain : Set E := {x | D.ρ x < 0}

@[simp]
lemma mem_domain_iff (x : E) : x ∈ D.domain ↔ D.ρ x < 0 := Iff.rfl

lemma isOpen_domain : IsOpen D.domain :=
  isOpen_lt D.smooth.continuous continuous_const

lemma convex_domain : Convex ℝ D.domain := by
  simpa [domain] using D.convexOn.convex_lt 0

lemma isCompact_closure_domain : IsCompact (closure D.domain) :=
  D.bounded.isCompact_closure

lemma closure_domain_eq : closure D.domain = {x | D.ρ x ≤ 0} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x hx ↦ show D.ρ x ≤ 0 from le_of_lt hx)
      (isClosed_le D.smooth.continuous continuous_const)
  · intro x hx
    obtain ⟨x₀, hx₀⟩ := D.nonempty
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k : ℕ ↦ (1 - (1 / ((k : ℝ) + 1))) • x + (1 / ((k : ℝ) + 1)) • x₀,
      fun k ↦ ?_, ?_⟩
    · have ht0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have ht1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hconv := D.convexOn.2 (mem_univ x) (mem_univ x₀) (sub_nonneg.mpr ht1) ht0.le
        (sub_add_cancel 1 _)
      simp only [smul_eq_mul] at hconv
      have hx' : D.ρ x ≤ 0 := hx
      have hx₀' : D.ρ x₀ < 0 := hx₀
      change D.ρ ((1 - 1 / ((k : ℝ) + 1)) • x + (1 / ((k : ℝ) + 1)) • x₀) < 0
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hx']
    · have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) • x +
          ((1 : ℝ) / ((k : ℝ) + 1)) • x₀) atTop (𝓝 (((1 : ℝ) - 0) • x + (0 : ℝ) • x₀)) :=
        ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0).smul_const x).add (h0.smul_const x₀)
      simpa using h1

lemma frontier_domain_eq : frontier D.domain = {x | D.ρ x = 0} := by
  rw [frontier, D.closure_domain_eq, D.isOpen_domain.interior_eq]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_domain_iff, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- First-order convexity inequality `D.ρ y ≥ D.ρ x + ⟪∇ D.ρ x, y - x⟫`. -/
lemma le_add_inner_gradient_sub (x y : E) :
    D.ρ x + ⟪∇ D.ρ x, y - x⟫_ℝ ≤ D.ρ y := by
  let g : ℝ → ℝ := fun t ↦ D.ρ (x + t • (y - x))
  have hg : ∀ t, HasDerivAt g ⟪∇ D.ρ (x + t • (y - x)), y - x⟫_ℝ t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using (hasDerivAt_id t).smul_const (y - x) |>.const_add x
    have hρ : HasFDerivAt D.ρ (fderiv ℝ D.ρ (x + t • (y - x))) (x + t • (y - x)) :=
      (D.smooth.differentiable (by simp) _).hasFDerivAt
    have hcomp := hρ.comp_hasDerivAt t hlin
    rw [inner_gradient_left]
    exact hcomp
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have heq : x + (a * s + b * t) • (y - x) =
        a • (x + s • (y - x)) + b • (x + t • (y - x)) := by
      calc x + (a * s + b * t) • (y - x)
          = (a + b) • x + (a * s + b * t) • (y - x) := by rw [hab, one_smul]
        _ = a • (x + s • (y - x)) + b • (x + t • (y - x)) := by
            rw [add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul]
            abel
    have hcv := D.convexOn.2 (mem_univ (x + s • (y - x))) (mem_univ (x + t • (y - x))) ha hb hab
    simpa only [g, smul_eq_mul, heq] using hcv
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1, (g t - g 0) / t ≤ g 1 - g 0 := fun t ht ↦ by
    have hsec := hg_conv.secant_mono (mem_univ 0) (mem_univ t) (mem_univ 1) ht.1.ne'
      one_ne_zero ht.2.le
    simpa [sub_zero, div_one] using hsec
  have hlim : Tendsto (fun t ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 (⟪∇ D.ρ x, y - x⟫_ℝ)) := by
    have h0 := (hg 0).tendsto_slope_zero_right
    simpa [g, smul_eq_mul, div_eq_inv_mul] using h0
  have hle : ⟪∇ D.ρ x, y - x⟫_ℝ ≤ g 1 - g 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hslope t ht
  have hg1 : g 1 = D.ρ y := by simp [g]
  have hg0 : g 0 = D.ρ x := by simp [g]
  linarith

lemma gradient_ne_zero_of_mem_frontier {x : E} (hx : x ∈ frontier D.domain) :
    ∇ D.ρ x ≠ 0 := by
  rw [D.frontier_domain_eq] at hx
  obtain ⟨x₀, hx₀⟩ := D.nonempty
  have hle := D.le_add_inner_gradient_sub x x₀
  have hx' : D.ρ x = 0 := hx
  have hx₀' : D.ρ x₀ < 0 := hx₀
  intro h0
  rw [h0, inner_zero_left, hx', add_zero] at hle
  linarith

/-- Background Cheng–Yau potential `u₀(x) = -√(-ρ(x))`. -/
def u₀ (x : E) : ℝ := -Real.sqrt (-D.ρ x)

@[simp]
lemma neg_u₀ (x : E) : -D.u₀ x = Real.sqrt (-D.ρ x) := by
  simp [u₀]

lemma u₀_neg_of_mem {x : E} (hx : x ∈ D.domain) : D.u₀ x < 0 := by
  have hpos : 0 < -D.ρ x := neg_pos.mpr hx
  simp [u₀, Real.sqrt_pos.mpr hpos]

lemma neg_u₀_pos_of_mem {x : E} (hx : x ∈ D.domain) : 0 < -D.u₀ x :=
  neg_pos.mpr (D.u₀_neg_of_mem hx)

lemma contDiffAt_u₀ {x : E} (hx : x ∈ D.domain) : ContDiffAt ℝ ∞ D.u₀ x := by
  have hpos : -D.ρ x ≠ 0 := (neg_pos.mpr hx).ne'
  exact ((Real.contDiffAt_sqrt hpos).comp x D.smooth.contDiffAt.neg).neg

lemma contDiffOn_u₀ : ContDiffOn ℝ ∞ D.u₀ D.domain :=
  fun _ hx ↦ (D.contDiffAt_u₀ hx).contDiffWithinAt

lemma hasFDerivAt_u₀ {x : E} (hx : x ∈ D.domain) :
    HasFDerivAt D.u₀ ((2 * Real.sqrt (-D.ρ x))⁻¹ • fderiv ℝ D.ρ x) x := by
  have hpos : 0 < -D.ρ x := neg_pos.mpr hx
  have hρ : HasFDerivAt (fun y ↦ -D.ρ y) (-(fderiv ℝ D.ρ x)) x :=
    (D.smooth.differentiable (by simp) x).hasFDerivAt.neg
  have hsq : HasDerivAt Real.sqrt (2 * Real.sqrt (-D.ρ x))⁻¹ (-D.ρ x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hpos.ne'
  have hcomp := (hsq.comp_hasFDerivAt x hρ).neg
  have hfun : (fun y ↦ -Real.sqrt (-D.ρ y)) = D.u₀ := rfl
  have hderiv : -((2 * Real.sqrt (-D.ρ x))⁻¹ • -(fderiv ℝ D.ρ x)) =
      (2 * Real.sqrt (-D.ρ x))⁻¹ • fderiv ℝ D.ρ x := by
    rw [smul_neg, neg_neg]
  rw [hderiv] at hcomp
  exact hcomp

lemma gradient_u₀ {x : E} (hx : x ∈ D.domain) :
    ∇ D.u₀ x = (2 * (-D.u₀ x))⁻¹ • ∇ D.ρ x := by
  simp only [gradient, (D.hasFDerivAt_u₀ hx).fderiv, neg_u₀, map_smul]

lemma contDiffAt_gradient_rho (x : E) : ContDiffAt ℝ ∞ (∇ D.ρ) x :=
  ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    (D.smooth.fderiv_right (m := ∞) (by simp))).contDiffAt

lemma isSymmetric_fderiv_gradient_rho (x : E) :
    (fderiv ℝ (∇ D.ρ) x).toLinearMap.IsSymmetric := by
  intro v w
  have hsym := (D.smooth.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) v w
  have hfg : ∀ z, fderiv ℝ (∇ D.ρ) x z = (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fderiv ℝ D.ρ) x z) := fun z ↦ by
    have hd : DifferentiableAt ℝ (fderiv ℝ D.ρ) x :=
      (D.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    change fderiv ℝ ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ D.ρ) x z = _
    rw [fderiv_comp x (InnerProductSpace.toDual ℝ E).symm.differentiableAt hd,
      ContinuousLinearMap.comp_apply, (InnerProductSpace.toDual ℝ E).symm.fderiv]
    rfl
  change ⟪fderiv ℝ (∇ D.ρ) x v, w⟫_ℝ = ⟪v, fderiv ℝ (∇ D.ρ) x w⟫_ℝ
  rw [hfg v, hfg w, real_inner_comm ((InnerProductSpace.toDual ℝ E).symm _) v]
  change (InnerProductSpace.toDual ℝ E) ((InnerProductSpace.toDual ℝ E).symm _) w =
    (InnerProductSpace.toDual ℝ E) ((InnerProductSpace.toDual ℝ E).symm _) v
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact hsym

lemma fderiv_gradient_u₀_apply {x : E} (hx : x ∈ D.domain) (v : E) :
    fderiv ℝ (∇ D.u₀) x v =
      (2 * Real.sqrt (-D.ρ x))⁻¹ • fderiv ℝ (∇ D.ρ) x v +
        ((4 * Real.sqrt (-D.ρ x) ^ 3)⁻¹ * ⟪∇ D.ρ x, v⟫_ℝ) • ∇ D.ρ x := by
  have hpos : 0 < -D.ρ x := neg_pos.mpr hx
  have hsq_pos : 0 < Real.sqrt (-D.ρ x) := Real.sqrt_pos.mpr hpos
  have heq : ∇ D.u₀ =ᶠ[𝓝 x] fun y ↦ (2 * Real.sqrt (-D.ρ y))⁻¹ • ∇ D.ρ y := by
    filter_upwards [D.isOpen_domain.mem_nhds hx] with y hy
    rw [D.gradient_u₀ hy, neg_u₀]
  have hf : HasFDerivAt (fun y ↦ (2 * Real.sqrt (-D.ρ y))⁻¹)
      ((4 * Real.sqrt (-D.ρ x) ^ 3)⁻¹ • fderiv ℝ D.ρ x) x := by
    have hρ : HasFDerivAt (fun y ↦ -D.ρ y) (-(fderiv ℝ D.ρ x)) x :=
      (D.smooth.differentiable (by simp) x).hasFDerivAt.neg
    have hsq_deriv : HasDerivAt Real.sqrt (2 * Real.sqrt (-D.ρ x))⁻¹ (-D.ρ x) := by
      simpa [one_div] using Real.hasDerivAt_sqrt hpos.ne'
    have hsq : HasFDerivAt (fun y ↦ Real.sqrt (-D.ρ y))
        ((2 * Real.sqrt (-D.ρ x))⁻¹ • -(fderiv ℝ D.ρ x)) x :=
      hsq_deriv.comp_hasFDerivAt x hρ
    have h2 : HasFDerivAt (fun y ↦ 2 * Real.sqrt (-D.ρ y))
        ((2 : ℝ) • ((2 * Real.sqrt (-D.ρ x))⁻¹ • -(fderiv ℝ D.ρ x))) x :=
      hsq.const_mul (2 : ℝ)
    have hinv := (hasDerivAt_inv (by positivity : 2 * Real.sqrt (-D.ρ x) ≠ 0)).comp_hasFDerivAt x h2
    refine hinv.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [smul_apply, neg_apply, smul_eq_mul]
    field_simp [hsq_pos.ne']
    ring
  have hgr : HasFDerivAt (∇ D.ρ) (fderiv ℝ (∇ D.ρ) x) x :=
    ((D.contDiffAt_gradient_rho x).differentiableAt (by simp)).hasFDerivAt
  have hsmul : HasFDerivAt (fun y ↦ (2 * Real.sqrt (-D.ρ y))⁻¹ • ∇ D.ρ y)
      ((2 * Real.sqrt (-D.ρ x))⁻¹ • fderiv ℝ (∇ D.ρ) x +
        ((4 * Real.sqrt (-D.ρ x) ^ 3)⁻¹ • fderiv ℝ D.ρ x).smulRight (∇ D.ρ x)) x :=
    hf.smul hgr
  rw [heq.fderiv_eq, hsmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_gradient_left,
    smul_eq_mul]

/-- Background Blaschke metric `g₀(x) = (-u₀(x))⁻¹ • D²u₀(x)`. -/
def blaschkeMetric (x : E) : E →L[ℝ] E :=
  (-D.u₀ x)⁻¹ • fderiv ℝ (∇ D.u₀) x

lemma blaschkeMetric_apply {x : E} (hx : x ∈ D.domain) (v : E) :
    D.blaschkeMetric x v =
      (2 * (-D.ρ x))⁻¹ • fderiv ℝ (∇ D.ρ) x v +
        ((4 * (-D.ρ x) ^ 2)⁻¹ * ⟪∇ D.ρ x, v⟫_ℝ) • ∇ D.ρ x := by
  have hpos : 0 < -D.ρ x := neg_pos.mpr hx
  have hsq : Real.sqrt (-D.ρ x) ^ 2 = -D.ρ x := Real.sq_sqrt hpos.le
  have hsq_pos : 0 < Real.sqrt (-D.ρ x) := Real.sqrt_pos.mpr hpos
  have hρne : D.ρ x ≠ 0 := hx.ne
  simp only [blaschkeMetric, smul_apply, neg_u₀, D.fderiv_gradient_u₀_apply hx v, smul_add,
    smul_smul]
  congr 1
  · congr 1
    field_simp [hsq_pos.ne', hpos.ne', hρne]
    rw [hsq]
    field_simp [hρne]
  · congr 1
    have h4 : Real.sqrt (-D.ρ x) ^ 4 = (-D.ρ x) ^ 2 := by
      calc Real.sqrt (-D.ρ x) ^ 4 = (Real.sqrt (-D.ρ x) ^ 2) ^ 2 := by ring
        _ = (-D.ρ x) ^ 2 := by rw [hsq]
    field_simp [hsq_pos.ne', hpos.ne', hρne]
    rw [h4]
    field_simp [hρne]

lemma inner_blaschkeMetric_apply {x : E} (hx : x ∈ D.domain) (v w : E) :
    ⟪D.blaschkeMetric x v, w⟫_ℝ =
      (2 * (-D.ρ x))⁻¹ * ⟪fderiv ℝ (∇ D.ρ) x v, w⟫_ℝ +
        (4 * (-D.ρ x) ^ 2)⁻¹ * ⟪∇ D.ρ x, v⟫_ℝ * ⟪∇ D.ρ x, w⟫_ℝ := by
  rw [D.blaschkeMetric_apply hx v, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real, mul_assoc]

lemma isSymmetric_blaschkeMetric {x : E} (hx : x ∈ D.domain) :
    (D.blaschkeMetric x).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪D.blaschkeMetric x v, w⟫_ℝ = ⟪v, D.blaschkeMetric x w⟫_ℝ
  rw [real_inner_comm (D.blaschkeMetric x w) v, D.inner_blaschkeMetric_apply hx v w,
    D.inner_blaschkeMetric_apply hx w v]
  have hs := D.isSymmetric_fderiv_gradient_rho x v w
  change ⟪fderiv ℝ (∇ D.ρ) x v, w⟫_ℝ = ⟪v, fderiv ℝ (∇ D.ρ) x w⟫_ℝ at hs
  rw [real_inner_comm (fderiv ℝ (∇ D.ρ) x w) v] at hs
  rw [hs]
  ring

lemma inner_blaschkeMetric_lower {x : E} (hx : x ∈ D.domain) (v : E) :
    D.c₀ / (2 * (-D.ρ x)) * ‖v‖ ^ 2 ≤ ⟪D.blaschkeMetric x v, v⟫_ℝ := by
  have hpos : 0 < -D.ρ x := neg_pos.mpr hx
  rw [D.inner_blaschkeMetric_apply hx v v]
  have h1 := D.strictConvex x (subset_closure hx) v
  have h2 : 0 ≤ (4 * (-D.ρ x) ^ 2)⁻¹ * ⟪∇ D.ρ x, v⟫_ℝ * ⟪∇ D.ρ x, v⟫_ℝ := by
    have : (4 * (-D.ρ x) ^ 2)⁻¹ * ⟪∇ D.ρ x, v⟫_ℝ * ⟪∇ D.ρ x, v⟫_ℝ =
        (4 * (-D.ρ x) ^ 2)⁻¹ * ⟪∇ D.ρ x, v⟫_ℝ ^ 2 := by ring
    rw [this]; positivity
  have h3 : D.c₀ / (2 * (-D.ρ x)) * ‖v‖ ^ 2 = (2 * (-D.ρ x))⁻¹ * (D.c₀ * ‖v‖ ^ 2) := by ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * (-D.ρ x)))
  linarith

lemma posDef_blaschkeMetric {x : E} (hx : x ∈ D.domain) :
    ∀ v : E, v ≠ 0 → 0 < ⟪D.blaschkeMetric x v, v⟫_ℝ := fun v hv ↦ by
  have hpos : 0 < -D.ρ x := neg_pos.mpr hx
  have h1 : 0 < D.c₀ / (2 * (-D.ρ x)) * ‖v‖ ^ 2 := by
    have := D.hc₀
    have : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    positivity
  exact lt_of_lt_of_le h1 (D.inner_blaschkeMetric_lower hx v)

lemma gradient_log_neg_u₀ {x : E} (hx : x ∈ D.domain) :
    ∇ (fun y ↦ Real.log (-D.u₀ y)) x = -((2 * (-D.ρ x))⁻¹ • ∇ D.ρ x) := by
  have hpos : 0 < -D.ρ x := neg_pos.mpr hx
  have hnu : 0 < -D.u₀ x := D.neg_u₀_pos_of_mem hx
  have hd : HasFDerivAt (fun y ↦ -D.u₀ y) (-((2 * Real.sqrt (-D.ρ x))⁻¹ • fderiv ℝ D.ρ x)) x :=
    (D.hasFDerivAt_u₀ hx).neg
  have hlog := hd.log hnu.ne'
  rw [gradient, hlog.fderiv]
  have hsq : Real.sqrt (-D.ρ x) ^ 2 = -D.ρ x := Real.sq_sqrt hpos.le
  have hsq_pos : 0 < Real.sqrt (-D.ρ x) := Real.sqrt_pos.mpr hpos
  have hρne : D.ρ x ≠ 0 := hx.ne
  simp only [neg_u₀, map_smul, map_neg, smul_neg]
  rw [smul_smul]
  congr 1
  congr 1
  field_simp [hsq_pos.ne', hpos.ne', hρne]
  rw [hsq]
  field_simp [hρne]

/-- Fundamental Blaschke-gradient bound `‖g₀(x)^{-1/2} ∇(log(-u₀))(x)‖ < 1` on `Ω`. -/
lemma norm_posDefInvSqrt_blaschkeMetric_gradient_log_lt_one {x : E} (hx : x ∈ D.domain) :
    ‖posDefInvSqrt (D.blaschkeMetric x) (∇ (fun y ↦ Real.log (-D.u₀ y)) x)‖ < 1 := by
  set w := ∇ (fun y ↦ Real.log (-D.u₀ y)) x
  set g := D.blaschkeMetric x
  have hS := D.isSymmetric_blaschkeMetric hx
  have hP := D.posDef_blaschkeMetric hx
  have hU := isUnit_of_forall_inner_pos hP
  set z := posDefInvSqrt g w
  set ξ := Ring.inverse g w
  have hzw : ‖z‖ ^ 2 = ⟪w, ξ⟫_ℝ := by
    rw [real_inner_comm, inner_posDefInvSqrt_sq hS hP w]
  have hgξ : g ξ = w := by
    simpa [ξ, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (self_comp_ringInverse hU) w
  have hpos : 0 < -D.ρ x := neg_pos.mpr hx
  have hsplit : ⟪g ξ, ξ⟫_ℝ = (2 * (-D.ρ x))⁻¹ * ⟪fderiv ℝ (∇ D.ρ) x ξ, ξ⟫_ℝ + ⟪w, ξ⟫_ℝ ^ 2 := by
    rw [D.inner_blaschkeMetric_apply hx ξ ξ]
    congr 1
    rw [show w = -((2 * (-D.ρ x))⁻¹ • ∇ D.ρ x) from D.gradient_log_neg_u₀ hx,
      inner_neg_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  rw [hgξ, ← hzw] at hsplit
  have hA : D.c₀ / (2 * (-D.ρ x)) * ‖ξ‖ ^ 2 ≤
      (2 * (-D.ρ x))⁻¹ * ⟪fderiv ℝ (∇ D.ρ) x ξ, ξ⟫_ℝ := by
    have h1 := D.strictConvex x (subset_closure hx) ξ
    have h2 : D.c₀ / (2 * (-D.ρ x)) * ‖ξ‖ ^ 2 = (2 * (-D.ρ x))⁻¹ * (D.c₀ * ‖ξ‖ ^ 2) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity))
  by_cases hw : w = 0
  · simp [z, hw]
  · have hξ0 : ξ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hgξ
      exact hw hgξ.symm
    have hApos : 0 < (2 * (-D.ρ x))⁻¹ * ⟪fderiv ℝ (∇ D.ρ) x ξ, ξ⟫_ℝ := by
      have : 0 < D.c₀ / (2 * (-D.ρ x)) * ‖ξ‖ ^ 2 := by
        have := D.hc₀
        have : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ0)
        positivity
      exact lt_of_lt_of_le this hA
    have hlt : ‖z‖ ^ 2 < 1 := by nlinarith [sq_nonneg (‖z‖ ^ 2)]
    nlinarith [norm_nonneg z]

/-- Background Monge–Ampère density `F₀(x) = (-u₀(x))^(n+2) * det (D²u₀(x))`. -/
def F₀ (x : E) : ℝ :=
  (-D.u₀ x) ^ (n + 2) * (fderiv ℝ (∇ D.u₀) x).det

/-- Exact algebraic formula for `F₀` in terms of `ρ`, `∇ρ`, and `D²ρ`. -/
theorem F₀_eq_formula {x : E} (hx : x ∈ D.domain) :
    D.F₀ x = (2⁻¹ : ℝ) ^ n * (fderiv ℝ (∇ D.ρ) x).det *
      (-D.ρ x + (1 / 2) * ⟪Ring.inverse (fderiv ℝ (∇ D.ρ) x) (∇ D.ρ x), ∇ D.ρ x⟫_ℝ) := by
  have hpos : 0 < -D.ρ x := neg_pos.mpr hx
  have hsq_pos : 0 < Real.sqrt (-D.ρ x) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (-D.ρ x) ^ 2 = -D.ρ x := Real.sq_sqrt hpos.le
  set s := -D.ρ x
  set r := Real.sqrt s
  set H := fderiv ℝ (∇ D.ρ) x
  have hHS : H.toLinearMap.IsSymmetric := D.isSymmetric_fderiv_gradient_rho x
  have hHP : ∀ v : E, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ := fun v hv ↦
    lt_of_lt_of_le (mul_pos D.hc₀ (sq_pos_of_pos (norm_pos_iff.mpr hv)))
      (D.strictConvex x (subset_closure hx) v)
  have hHU : IsUnit H := isUnit_of_forall_inner_pos hHP
  set Hinv := Ring.inverse H
  set q := ∇ D.ρ x
  set p := Hinv q
  let R : E →L[ℝ] E := ContinuousLinearMap.id ℝ E +
    ((2 * s)⁻¹ • (InnerProductSpace.toDual ℝ E q).smulRight p)
  have hfac : fderiv ℝ (∇ D.u₀) x = (2 * r)⁻¹ • (H ∘L R) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [D.fderiv_gradient_u₀_apply hx v]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply, R, map_add, map_smul, smul_add, smul_smul]
    have hHp : H p = q := by
      simpa [p, Hinv, ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (self_comp_ringInverse hHU) q
    rw [hHp]
    congr 1
    congr 1
    have hr3 : r ^ 3 = r * s := by
      calc r ^ 3 = r * r ^ 2 := by ring
        _ = r * s := by rw [hsq]
    change (4 * r ^ 3)⁻¹ * ⟪q, v⟫_ℝ = (2 * r)⁻¹ * ((2 * s)⁻¹ * ⟪q, v⟫_ℝ)
    rw [hr3]
    field_simp [hsq_pos.ne', hpos.ne']
    ring
  have hdetR : R.det = 1 + (2 * s)⁻¹ * ⟪p, q⟫_ℝ := by
    rw [det_toLinearMap_eq_coordMatrix_det]
    have hM : coordMatrix R = 1 + Matrix.replicateCol Unit (fun i ↦ (2 * s)⁻¹ * p i) *
        Matrix.replicateRow Unit (fun j ↦ q j) := by
      ext i j
      rw [coordMatrix_apply_eq]
      simp only [R, add_apply, ContinuousLinearMap.id_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
        WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
        Matrix.replicateRow_apply, Fintype.sum_unique, EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      by_cases h : i = j <;> simp [h] <;> ring
    rw [hM, Matrix.det_one_add_mul_comm, Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdet_u₀ : (fderiv ℝ (∇ D.u₀) x).det = (2 * r)⁻¹ ^ n * H.det * R.det := by
    rw [hfac, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, finrank_euclideanSpace_fin]
    simp [ContinuousLinearMap.det, mul_assoc]
  rw [F₀, neg_u₀, hdet_u₀, hdetR]
  have hr_pow : r ^ (n + 2) * (2 * r)⁻¹ ^ n = (2⁻¹ : ℝ) ^ n * s := by
    rw [pow_add, mul_inv, mul_pow, hsq]
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hsq_pos.ne'
    calc r ^ n * s * (2⁻¹ ^ n * r⁻¹ ^ n)
        = (2⁻¹ : ℝ) ^ n * s * (r ^ n * (r ^ n)⁻¹) := by rw [inv_pow]; ring
      _ = (2⁻¹ : ℝ) ^ n * s := by rw [mul_inv_cancel₀ hrn, mul_one]
  calc r ^ (n + 2) * ((2 * r)⁻¹ ^ n * H.det * (1 + (2 * s)⁻¹ * ⟪p, q⟫_ℝ))
      = (r ^ (n + 2) * (2 * r)⁻¹ ^ n) * H.det * (1 + (2 * s)⁻¹ * ⟪p, q⟫_ℝ) := by ring
    _ = (2⁻¹ : ℝ) ^ n * s * H.det * (1 + (2 * s)⁻¹ * ⟪p, q⟫_ℝ) := by rw [hr_pow]
    _ = (2⁻¹ : ℝ) ^ n * H.det * (s + (1 / 2) * ⟪p, q⟫_ℝ) := by
        field_simp [hpos.ne']

/-- Smooth extension of `F₀` to a neighborhood of `closure Ω`, positive and bounded on
`closure Ω`. -/
theorem exists_F₀_smooth_and_bounds :
    ∃ (U : Set E) (F_ext : E → ℝ) (c_F C_F : ℝ),
      IsOpen U ∧ closure D.domain ⊆ U ∧ ContDiffOn ℝ ∞ F_ext U ∧
      0 < c_F ∧ (∀ x ∈ D.domain, F_ext x = D.F₀ x) ∧
      ∀ x ∈ closure D.domain, c_F ≤ F_ext x ∧ F_ext x ≤ C_F := by
  let F_ext : E → ℝ := fun x ↦ (2⁻¹ : ℝ) ^ n * (fderiv ℝ (∇ D.ρ) x).det *
    (-D.ρ x + (1 / 2) * ⟪Ring.inverse (fderiv ℝ (∇ D.ρ) x) (∇ D.ρ x), ∇ D.ρ x⟫_ℝ)
  let U : Set E := {x | (fderiv ℝ (∇ D.ρ) x).det ≠ 0}
  have hgr_smooth : ContDiff ℝ ∞ (fderiv ℝ (∇ D.ρ)) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (D.smooth.fderiv_right (m := ∞) (by simp))).fderiv_right (m := ∞) (by simp)
  have hdet_smooth : ContDiff ℝ ∞ (fun y ↦ (fderiv ℝ (∇ D.ρ) y).det) :=
    ContinuousLinearMap.contDiff_det.comp hgr_smooth
  have hU_open : IsOpen U := isOpen_ne.preimage hdet_smooth.continuous
  have hU_sub : closure D.domain ⊆ U := fun x hx ↦ by
    have hHP : ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ D.ρ) x v, v⟫_ℝ := fun v hv ↦
      lt_of_lt_of_le (mul_pos D.hc₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))) (D.strictConvex x hx v)
    change (fderiv ℝ (∇ D.ρ) x).det ≠ 0
    rw [det_toLinearMap_eq_coordMatrix_det]
    exact ((coordMatrix_posDef_iff _).mpr ⟨D.isSymmetric_fderiv_gradient_rho x, hHP⟩).det_pos.ne'
  have hF_smooth : ContDiffOn ℝ ∞ F_ext U := by
    intro x hx
    have hH : ContDiffAt ℝ ∞ (fderiv ℝ (∇ D.ρ)) x := hgr_smooth.contDiffAt
    have hunit : IsUnit (fderiv ℝ (∇ D.ρ) x) := by
      have hdet_ne : LinearMap.det (fderiv ℝ (∇ D.ρ) x).toLinearMap ≠ 0 := hx
      have hlin : IsUnit (fderiv ℝ (∇ D.ρ) x).toLinearMap :=
        (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
      obtain ⟨eL, heL⟩ := hlin
      let eC : E ≃L[ℝ] E :=
        (LinearEquiv.ofLinearMap (fderiv ℝ (∇ D.ρ) x).toLinearMap (↑eL⁻¹ : E →ₗ[ℝ] E)
          (by rw [← heL]; exact eL.mul_inv)
          (by rw [← heL]; exact eL.inv_mul)).toContinuousLinearEquiv
      exact ⟨⟨fderiv ℝ (∇ D.ρ) x, eC.symm.toContinuousLinearMap,
        ContinuousLinearMap.ext fun v ↦ eC.apply_symm_apply v,
        ContinuousLinearMap.ext fun v ↦ eC.symm_apply_apply v⟩, rfl⟩
    have hinv : ContDiffAt ℝ ∞ (fun y ↦ Ring.inverse (fderiv ℝ (∇ D.ρ) y)) x := hH.inverse hunit
    have hdet : ContDiffAt ℝ ∞ (fun y ↦ (fderiv ℝ (∇ D.ρ) y).det) x := hdet_smooth.contDiffAt
    have hq : ContDiffAt ℝ ∞ (∇ D.ρ) x := D.contDiffAt_gradient_rho x
    have hquad : ContDiffAt ℝ ∞
        (fun y ↦ ⟪Ring.inverse (fderiv ℝ (∇ D.ρ) y) (∇ D.ρ y), ∇ D.ρ y⟫_ℝ) x :=
      (hinv.clm_apply hq).inner ℝ hq
    exact ((contDiffAt_const.mul hdet).mul
      (D.smooth.contDiffAt.neg.add (contDiffAt_const.mul hquad))).contDiffWithinAt
  have hF_pos : ∀ x ∈ closure D.domain, 0 < F_ext x := by
    intro x hx
    have hHP : ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ D.ρ) x v, v⟫_ℝ := fun v hv ↦
      lt_of_lt_of_le (mul_pos D.hc₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))) (D.strictConvex x hx v)
    have hdet_pos : 0 < (fderiv ℝ (∇ D.ρ) x).det := by
      rw [det_toLinearMap_eq_coordMatrix_det]
      exact ((coordMatrix_posDef_iff _).mpr ⟨D.isSymmetric_fderiv_gradient_rho x, hHP⟩).det_pos
    have hinvP := posDef_ringInverse hHP
    have hterm : 0 < -D.ρ x + (1 / 2) *
        ⟪Ring.inverse (fderiv ℝ (∇ D.ρ) x) (∇ D.ρ x), ∇ D.ρ x⟫_ℝ := by
      have hle : D.ρ x ≤ 0 := by rwa [D.closure_domain_eq] at hx
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hnn : 0 ≤ ⟪Ring.inverse (fderiv ℝ (∇ D.ρ) x) (∇ D.ρ x), ∇ D.ρ x⟫_ℝ := by
          by_cases h0 : ∇ D.ρ x = 0
          · simp [h0]
          · exact (hinvP _ h0).le
        linarith
      · have hfr : x ∈ frontier D.domain := by rw [D.frontier_domain_eq]; exact heq
        have hq0 : ∇ D.ρ x ≠ 0 := D.gradient_ne_zero_of_mem_frontier hfr
        have hqp := hinvP _ hq0
        linarith
    have h2 : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
    exact mul_pos (mul_pos h2 hdet_pos) hterm
  have hK_ne : (closure D.domain).Nonempty := D.nonempty.mono subset_closure
  have hF_cont : ContinuousOn F_ext (closure D.domain) := hF_smooth.continuousOn.mono hU_sub
  obtain ⟨x_min, hx_min, hmin⟩ := D.isCompact_closure_domain.exists_isMinOn hK_ne hF_cont
  obtain ⟨x_max, hx_max, hmax⟩ := D.isCompact_closure_domain.exists_isMaxOn hK_ne hF_cont
  exact ⟨U, F_ext, F_ext x_min, F_ext x_max, hU_open, hU_sub, hF_smooth, hF_pos x_min hx_min,
    fun x hx ↦ (D.F₀_eq_formula hx).symm, fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

/-! ### Background Blaschke Charts and Uniform Chart Geometry -/

/-- Inverse square root of the background Blaschke metric at `x₀`. -/
def chartInvSqrt (x₀ : E) : E →L[ℝ] E :=
  posDefInvSqrt (D.blaschkeMetric x₀)

/-- Affine Blaschke-metric chart centered at `x₀`: `T_{x₀}(y) = x₀ + g₀(x₀)^{-1/2} y`. -/
def chartMap (x₀ : E) (y : E) : E :=
  x₀ + D.chartInvSqrt x₀ y

@[simp]
lemma chartMap_zero (x₀ : E) : D.chartMap x₀ 0 = x₀ := by
  simp [chartMap]

lemma contDiff_chartMap (x₀ : E) : ContDiff ℝ ∞ (D.chartMap x₀) :=
  contDiff_const.add (D.chartInvSqrt x₀).contDiff

lemma fderiv_chartMap (x₀ y : E) : fderiv ℝ (D.chartMap x₀) y = D.chartInvSqrt x₀ := by
  have h : HasFDerivAt (D.chartMap x₀) (D.chartInvSqrt x₀) y :=
    ((D.chartInvSqrt x₀).hasFDerivAt (x := y)).const_add x₀
  exact h.fderiv

lemma norm_chartInvSqrt_apply_le {x₀ : E} (hx₀ : x₀ ∈ D.domain) (v : E) :
    ‖D.chartInvSqrt x₀ v‖ ≤ Real.sqrt (2 * (-D.ρ x₀) / D.c₀) * ‖v‖ := by
  have hpos : 0 < -D.ρ x₀ := neg_pos.mpr hx₀
  dsimp only [chartInvSqrt]
  have hle := norm_posDefInvSqrt_apply_le (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀) (div_pos D.hc₀ (by positivity))
    (D.inner_blaschkeMetric_lower hx₀) v
  have hsq : (Real.sqrt (D.c₀ / (2 * (-D.ρ x₀))))⁻¹ = Real.sqrt (2 * (-D.ρ x₀) / D.c₀) := by
    rw [← Real.sqrt_inv, inv_div]
  rwa [hsq] at hle

lemma abs_inner_gradient_rho_chartInvSqrt_le {x₀ : E} (hx₀ : x₀ ∈ D.domain) (v : E) :
    |⟪∇ D.ρ x₀, D.chartInvSqrt x₀ v⟫_ℝ| ≤ 2 * (-D.ρ x₀) * ‖v‖ := by
  have hpos : 0 < -D.ρ x₀ := neg_pos.mpr hx₀
  dsimp only [chartInvSqrt]
  have h1 := inner_self_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀) v
  rw [D.inner_blaschkeMetric_apply hx₀] at h1
  have hhess : 0 ≤ (2 * (-D.ρ x₀))⁻¹ *
      ⟪fderiv ℝ (∇ D.ρ) x₀ (posDefInvSqrt (D.blaschkeMetric x₀) v),
        posDefInvSqrt (D.blaschkeMetric x₀) v⟫_ℝ := by
    have := D.strictConvex x₀ (subset_closure hx₀) (posDefInvSqrt (D.blaschkeMetric x₀) v)
    have hnn : 0 ≤ D.c₀ * ‖posDefInvSqrt (D.blaschkeMetric x₀) v‖ ^ 2 :=
      mul_nonneg D.hc₀.le (sq_nonneg _)
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (hnn.trans this)
  have hsq : ⟪∇ D.ρ x₀, posDefInvSqrt (D.blaschkeMetric x₀) v⟫_ℝ ^ 2 ≤
      (2 * (-D.ρ x₀) * ‖v‖) ^ 2 := by
    have hle : (4 * (-D.ρ x₀) ^ 2)⁻¹ *
        ⟪∇ D.ρ x₀, posDefInvSqrt (D.blaschkeMetric x₀) v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
      nlinarith [h1, hhess]
    have h4 : (0 : ℝ) < 4 * (-D.ρ x₀) ^ 2 := by positivity
    have := (inv_mul_le_iff₀ h4).mp hle
    linarith [show 4 * (-D.ρ x₀) ^ 2 * ‖v‖ ^ 2 = (2 * (-D.ρ x₀) * ‖v‖) ^ 2 by ring]
  rw [← sq_abs] at hsq
  have hr : 0 ≤ 2 * (-D.ρ x₀) * ‖v‖ := by positivity
  nlinarith [sq_nonneg (|⟪∇ D.ρ x₀, posDefInvSqrt (D.blaschkeMetric x₀) v⟫_ℝ| -
    2 * (-D.ρ x₀) * ‖v‖), abs_nonneg ⟪∇ D.ρ x₀, posDefInvSqrt (D.blaschkeMetric x₀) v⟫_ℝ]

/-- Pulled-back background Blaschke metric `G_{x₀}(y) = S_{x₀} ∘ g₀(T_{x₀}(y)) ∘ S_{x₀}`. -/
def pulledBackMetric (x₀ y : E) : E →L[ℝ] E :=
  D.chartInvSqrt x₀ ∘L D.blaschkeMetric (D.chartMap x₀ y) ∘L D.chartInvSqrt x₀

@[simp]
lemma pulledBackMetric_zero {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    D.pulledBackMetric x₀ 0 = ContinuousLinearMap.id ℝ E := by
  rw [pulledBackMetric, chartMap_zero]
  exact posDefInvSqrt_comp_self_comp_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)

/-- Rescaled defining function `\tilde{ρ}_{x₀}(y) = (-ρ(x₀))⁻¹ * (-ρ(T_{x₀}(y)))` in a Blaschke
chart centered at `x₀`. -/
def chartScaledRho (x₀ y : E) : ℝ :=
  (-D.ρ x₀)⁻¹ * (-D.ρ (D.chartMap x₀ y))

@[simp]
lemma chartScaledRho_zero {x₀ : E} (hx₀ : x₀ ∈ D.domain) : D.chartScaledRho x₀ 0 = 1 := by
  rw [chartScaledRho, chartMap_zero, inv_mul_cancel₀ (neg_pos.mpr hx₀).ne']

lemma contDiff_chartScaledRho (x₀ : E) : ContDiff ℝ ∞ (D.chartScaledRho x₀) :=
  contDiff_const.mul (D.smooth.comp (D.contDiff_chartMap x₀)).neg

lemma fderiv_chartScaledRho (x₀ y : E) :
    fderiv ℝ (D.chartScaledRho x₀) y =
      -((-D.ρ x₀)⁻¹ • (fderiv ℝ D.ρ (D.chartMap x₀ y) ∘L D.chartInvSqrt x₀)) := by
  have hd1 : HasFDerivAt (fun z ↦ -D.ρ (D.chartMap x₀ z))
      (-(fderiv ℝ D.ρ (D.chartMap x₀ y) ∘L D.chartInvSqrt x₀)) y :=
    ((D.smooth.differentiable (by simp) (D.chartMap x₀ y)).hasFDerivAt.comp y
      (((D.chartInvSqrt x₀).hasFDerivAt (x := y)).const_add x₀)).neg
  have hd2 : HasFDerivAt (D.chartScaledRho x₀)
      ((-D.ρ x₀)⁻¹ • -(fderiv ℝ D.ρ (D.chartMap x₀ y) ∘L D.chartInvSqrt x₀)) y :=
    hd1.const_mul (-D.ρ x₀)⁻¹
  rw [hd2.fderiv, smul_neg]

lemma gradient_chartScaledRho {x₀ : E} (hx₀ : x₀ ∈ D.domain) (y : E) :
    ∇ (D.chartScaledRho x₀) y =
      -((-D.ρ x₀)⁻¹ • D.chartInvSqrt x₀ (∇ D.ρ (D.chartMap x₀ y))) := by
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left,
    D.fderiv_chartScaledRho, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    inner_neg_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  have hs := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀) (∇ D.ρ (D.chartMap x₀ y)) v
  change ⟪D.chartInvSqrt x₀ (∇ D.ρ (D.chartMap x₀ y)), v⟫_ℝ =
    ⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ v⟫_ℝ at hs
  rw [hs, inner_gradient_left]

lemma fderiv_gradient_chartScaledRho {x₀ : E} (hx₀ : x₀ ∈ D.domain) (y : E) :
    fderiv ℝ (∇ (D.chartScaledRho x₀)) y =
      -((-D.ρ x₀)⁻¹ •
        (D.chartInvSqrt x₀ ∘L fderiv ℝ (∇ D.ρ) (D.chartMap x₀ y) ∘L D.chartInvSqrt x₀)) := by
  have heq : ∇ (D.chartScaledRho x₀) =
      fun z ↦ -((-D.ρ x₀)⁻¹ • D.chartInvSqrt x₀ (∇ D.ρ (D.chartMap x₀ z))) :=
    funext (D.gradient_chartScaledRho hx₀)
  have hd1 : HasFDerivAt (fun z ↦ ∇ D.ρ (D.chartMap x₀ z))
      (fderiv ℝ (∇ D.ρ) (D.chartMap x₀ y) ∘L D.chartInvSqrt x₀) y :=
    ((D.contDiffAt_gradient_rho (D.chartMap x₀ y)).differentiableAt (by simp)).hasFDerivAt.comp y
      (((D.chartInvSqrt x₀).hasFDerivAt (x := y)).const_add x₀)
  have hd2 : HasFDerivAt (fun z ↦ -((-D.ρ x₀)⁻¹ • D.chartInvSqrt x₀ (∇ D.ρ (D.chartMap x₀ z))))
      (-((-D.ρ x₀)⁻¹ • (D.chartInvSqrt x₀ ∘L fderiv ℝ (∇ D.ρ) (D.chartMap x₀ y) ∘L
        D.chartInvSqrt x₀))) y :=
    ((D.chartInvSqrt x₀).hasFDerivAt.comp y hd1).const_smul (-D.ρ x₀)⁻¹ |>.neg
  rw [heq, hd2.fderiv]

/-- A positive chart radius `r₀` such that every Blaschke chart maps `closedBall 0 (2 * r₀)` into
`D.domain`. -/
structure ChartRadius (D : SmoothStrictlyConvexDomain n) where
  /-- The positive radius value. -/
  val : ℝ
  /-- Strict positivity of the radius. -/
  pos : 0 < val
  /-- Every Blaschke chart maps the doubled closed ball into `Ω`. -/
  mapsTo : ∀ x₀ ∈ D.domain, MapsTo (D.chartMap x₀) (closedBall 0 (2 * val)) D.domain

/-- Predicate expressing that `r₀` satisfies the uniform Blaschke chart geometry:
equivalence of `-ρ`, uniform ellipticity of `G_{x₀}`, and uniform `C²` bounds on `G_{x₀}`. -/
structure IsUniformChartRadius (r₀ : ChartRadius D) : Prop where
  /-- `-ρ` varies by at most a factor of `2` on `closedBall 0 (2 * r₀)`. -/
  equiv_rho : ∀ x₀ ∈ D.domain, ∀ y ∈ closedBall 0 (2 * r₀.val),
    (-D.ρ x₀) / 2 ≤ -D.ρ (D.chartMap x₀ y) ∧ -D.ρ (D.chartMap x₀ y) ≤ 2 * (-D.ρ x₀)
  /-- Pulled-back Blaschke metric is uniformly elliptic with constants `1/2` and `2`. -/
  elliptic : ∀ x₀ ∈ D.domain, ∀ y ∈ closedBall 0 (2 * r₀.val), ∀ v : E,
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪D.pulledBackMetric x₀ y v, v⟫_ℝ ∧
      ⟪D.pulledBackMetric x₀ y v, v⟫_ℝ ≤ 2 * ‖v‖ ^ 2
  /-- Pulled-back Blaschke metric has uniformly bounded `C²` norm on `closedBall 0 (2 * r₀)`. -/
  metric_C2 : ∃ M_G : ℝ, ∀ x₀ ∈ D.domain, ∀ y ∈ closedBall 0 (2 * r₀.val),
    ‖D.pulledBackMetric x₀ y‖ ≤ M_G ∧
    ‖fderiv ℝ (D.pulledBackMetric x₀) y‖ ≤ M_G ∧
    ‖iteratedFDeriv ℝ 2 (D.pulledBackMetric x₀) y‖ ≤ M_G

end SmoothStrictlyConvexDomain

end TauCeti
