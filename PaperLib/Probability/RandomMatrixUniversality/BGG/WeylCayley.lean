module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Topology.Algebra.UnitaryGroup
public import PaperLib.Probability.RandomMatrixUniversality.BGG.SymCoord

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Instances.Matrix

/-!
# Global Cayley Chart and Weyl Jacobian

Constructs the global Cayley transform on real skew-symmetric matrices, the open identity
neighborhood `cayleyNbhd N` in `O(N)` with diagonal lower bound `Q_{ii} > 1 / 2`, the
orthogonal-eigenvalue chart `weylChart U`, its injectivity on `dysonWeylChamber N ×ˢ cayleyBox N`,
and its exact factored Fréchet derivative and Jacobian determinant.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### Skew-symmetric coordinates, global Cayley transform, and open neighborhood `cayleyNbhd` -/

/-- Reconstruct a real skew-symmetric `N × N` matrix from its strict-upper coordinates. -/
def skewOfCoord {N : ℕ} (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if h : i = j then 0
    else if hlt : i < j then k ⟨(i, j), hlt⟩
    else -k ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩

/-- Definitional expansion of `ProbabilityTheory.skewOfCoord`. -/
theorem skewOfCoord_def {N : ℕ} (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    skewOfCoord k =
      Matrix.of fun i j ↦
        if h : i = j then 0
        else if hlt : i < j then k ⟨(i, j), hlt⟩
        else -k ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩ := (rfl)

/-- `skewOfCoord k` is skew-symmetric. -/
theorem skewOfCoord_transpose {N : ℕ} (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    (skewOfCoord k)ᵀ = -skewOfCoord k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewOfCoord_def, Matrix.of_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp only [hlt.ne', hlt.ne, not_lt.mpr hlt.le, hlt, ↓reduceDIte]
  · simp only [↓reduceDIte, neg_zero]
  · simp only [hgt.ne, hgt.ne', hgt, not_lt.mpr hgt.le, ↓reduceDIte, neg_neg]

/-- `skewOfCoord` is linear. -/
theorem skewOfCoord_add {N : ℕ} (a b : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    skewOfCoord (a + b) = skewOfCoord a + skewOfCoord b := by
  ext i j
  simp only [skewOfCoord_def, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

/-- `skewOfCoord` commutes with scalar multiplication. -/
theorem skewOfCoord_smul {N : ℕ} (r : ℝ) (a : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    skewOfCoord (r • a) = r • skewOfCoord a := by
  ext i j
  simp only [skewOfCoord_def, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Any real skew-symmetric matrix `K` satisfies `IsUnit (1 - K).det`. -/
theorem isUnit_det_one_sub_of_skew {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : Kᵀ = -K) :
    IsUnit (1 - K).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : (1 - K) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  have hKv : K *ᵥ (v - w) = v - w := by
    have : (v - w) - K *ᵥ (v - w) = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h0
    exact (sub_eq_zero.mp this).symm
  have hdot_neg : dotProduct (v - w) (K *ᵥ (v - w)) = -dotProduct (v - w) (K *ᵥ (v - w)) := by
    calc dotProduct (v - w) (K *ᵥ (v - w))
        = dotProduct (Kᵀ *ᵥ (v - w)) (v - w) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct ((-K) *ᵥ (v - w)) (v - w) := by rw [hK]
      _ = -dotProduct (K *ᵥ (v - w)) (v - w) := by rw [Matrix.neg_mulVec, neg_dotProduct]
      _ = -dotProduct (v - w) (K *ᵥ (v - w)) := by rw [dotProduct_comm]
  have hdot0 : dotProduct (v - w) (v - w) = 0 := by
    have h0' : dotProduct (v - w) (K *ᵥ (v - w)) = 0 := by linarith
    rwa [hKv] at h0'
  have hsub0 : v - w = 0 := by
    funext i
    have hsum : ∑ j : Fin N, (v j - w j) ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot0
    have hsq0 : (v i - w i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp hsub0

/-- Any real skew-symmetric matrix `K` satisfies `IsUnit (1 + K).det`. -/
theorem isUnit_det_one_add_of_skew {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : Kᵀ = -K) :
    IsUnit (1 + K).det := by
  have hneg : (-K)ᵀ = -(-K) := by rw [Matrix.transpose_neg, hK]
  simpa [sub_neg_eq_add] using isUnit_det_one_sub_of_skew hneg

/-- The Cayley transform `C(K) = 2 (1 - K)⁻¹ - 1` on `N × N` real matrices. -/
def cayleyMatrix {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ) • (1 - K)⁻¹ - 1

/-- Definitional expansion of `ProbabilityTheory.cayleyMatrix`. -/
theorem cayleyMatrix_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    cayleyMatrix K = (2 : ℝ) • (1 - K)⁻¹ - 1 := (rfl)

/-- For skew-symmetric `K`, `cayleyMatrix K = (1 - K)⁻¹ * (1 + K)`. -/
theorem cayleyMatrix_eq_inv_mul {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : Kᵀ = -K) :
    cayleyMatrix K = (1 - K)⁻¹ * (1 + K) := by
  have hu := isUnit_det_one_sub_of_skew hK
  have hmul : (1 - K) * cayleyMatrix K = 1 + K := by
    rw [cayleyMatrix_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hu,
      Matrix.mul_one, two_smul]
    abel
  calc cayleyMatrix K = (1 - K)⁻¹ * ((1 - K) * cayleyMatrix K) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
    _ = (1 - K)⁻¹ * (1 + K) := by rw [hmul]

/-- For skew-symmetric `K`, `cayleyMatrix K = (1 + K) * (1 - K)⁻¹`. -/
theorem cayleyMatrix_eq_mul_inv {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : Kᵀ = -K) :
    cayleyMatrix K = (1 + K) * (1 - K)⁻¹ := by
  have hu := isUnit_det_one_sub_of_skew hK
  have hmul : cayleyMatrix K * (1 - K) = 1 + K := by
    rw [cayleyMatrix_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu,
      one_mul, two_smul]
    abel
  calc cayleyMatrix K = cayleyMatrix K * (1 - K) * (1 - K)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (1 + K) * (1 - K)⁻¹ := by rw [hmul]

/-- For skew-symmetric `K`, `(cayleyMatrix K)ᵀ = (1 + K)⁻¹ * (1 - K)`. -/
theorem cayleyMatrix_transpose_eq_inv_mul {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : Kᵀ = -K) :
    (cayleyMatrix K)ᵀ = (1 + K)⁻¹ * (1 - K) := by
  have hu := isUnit_det_one_add_of_skew hK
  have ht : (1 - K)ᵀ = 1 + K := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hK, sub_neg_eq_add]
  have hinv : ((1 - K)⁻¹)ᵀ = (1 + K)⁻¹ := by
    have hmul : (1 + K) * ((1 - K)⁻¹)ᵀ = 1 := by
      rw [← ht, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul _ (isUnit_det_one_sub_of_skew hK), Matrix.transpose_one]
    calc ((1 - K)⁻¹)ᵀ = (1 + K)⁻¹ * ((1 + K) * ((1 - K)⁻¹)ᵀ) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (1 + K)⁻¹ := by rw [hmul, Matrix.mul_one]
  rw [cayleyMatrix_eq_inv_mul hK, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one,
    hK, hinv, ← sub_eq_add_neg]
  have hcomm : (1 - K) * (1 + K)⁻¹ = (1 + K)⁻¹ * (1 - K) := by
    have h1 : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by
      simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      abel
    calc (1 - K) * (1 + K)⁻¹ = (1 + K)⁻¹ * ((1 + K) * (1 - K)) * (1 + K)⁻¹ := by
          rw [← Matrix.mul_assoc (1 + K)⁻¹, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (1 + K)⁻¹ * ((1 - K) * (1 + K)) * (1 + K)⁻¹ := by rw [h1]
      _ = (1 + K)⁻¹ * (1 - K) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  exact hcomm

/-- For skew-symmetric `K`, `cayleyMatrix K` is an orthogonal matrix. -/
theorem cayleyMatrix_mem_unitaryGroup {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : Kᵀ = -K) :
    cayleyMatrix K ∈ Matrix.unitaryGroup (Fin N) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change cayleyMatrix K * (cayleyMatrix K)ᵀ = 1
  rw [cayleyMatrix_transpose_eq_inv_mul hK, cayleyMatrix_eq_mul_inv hK]
  have hu1 := isUnit_det_one_sub_of_skew hK
  have hu2 := isUnit_det_one_add_of_skew hK
  have hcomm : (1 - K)⁻¹ * (1 + K)⁻¹ = (1 + K)⁻¹ * (1 - K)⁻¹ := by
    have h1 : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by
      simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      abel
    calc (1 - K)⁻¹ * (1 + K)⁻¹
        = (1 + K)⁻¹ * (1 - K)⁻¹ * ((1 - K) * (1 + K)) * ((1 - K)⁻¹ * (1 + K)⁻¹) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (1 - K)⁻¹, Matrix.nonsing_inv_mul _ hu1, one_mul,
            ← Matrix.mul_assoc (1 + K)⁻¹, Matrix.nonsing_inv_mul _ hu2, one_mul]
      _ = (1 + K)⁻¹ * (1 - K)⁻¹ * ((1 + K) * (1 - K)) * ((1 - K)⁻¹ * (1 + K)⁻¹) := by
          rw [h1]
      _ = (1 + K)⁻¹ * (1 - K)⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (1 - K), Matrix.mul_nonsing_inv _ hu1, one_mul,
            Matrix.mul_nonsing_inv _ hu2, Matrix.mul_one]
  calc (1 + K) * (1 - K)⁻¹ * ((1 + K)⁻¹ * (1 - K))
      = (1 + K) * ((1 - K)⁻¹ * (1 + K)⁻¹) * (1 - K) := by simp only [Matrix.mul_assoc]
    _ = (1 + K) * ((1 + K)⁻¹ * (1 - K)⁻¹) * (1 - K) := by rw [hcomm]
    _ = ((1 + K) * (1 + K)⁻¹) * ((1 - K)⁻¹ * (1 - K)) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu2, Matrix.nonsing_inv_mul _ hu1, mul_one]

/-- Orthogonal matrix produced by the Cayley transform of strict-upper skew coordinates `k`. -/
def cayleyUnitary {N : ℕ} (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    Matrix.unitaryGroup (Fin N) ℝ :=
  ⟨cayleyMatrix (skewOfCoord k), cayleyMatrix_mem_unitaryGroup (skewOfCoord_transpose k)⟩

/-- Definitional expansion of `ProbabilityTheory.cayleyUnitary`. -/
theorem cayleyUnitary_def {N : ℕ} (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    (cayleyUnitary k).val = cayleyMatrix (skewOfCoord k) := (rfl)

/-- Inverse Cayley transform `Q ↦ (Q - 1) * (Q + 1)⁻¹`. -/
def invCayleyMatrix {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (Q - 1) * (Q + 1)⁻¹

/-- Definitional expansion of `ProbabilityTheory.invCayleyMatrix`. -/
theorem invCayleyMatrix_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    invCayleyMatrix Q = (Q - 1) * (Q + 1)⁻¹ := (rfl)

/-- `invCayleyMatrix` is the left inverse of `cayleyMatrix` on skew-symmetric matrices. -/
theorem invCayleyMatrix_cayleyMatrix {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : Kᵀ = -K) :
    invCayleyMatrix (cayleyMatrix K) = K := by
  have hu := isUnit_det_one_sub_of_skew hK
  have hQadd : cayleyMatrix K + 1 = (2 : ℝ) • (1 - K)⁻¹ := by
    rw [cayleyMatrix_def]; abel
  have hQsub : cayleyMatrix K - 1 = K * ((2 : ℝ) • (1 - K)⁻¹) := by
    rw [cayleyMatrix_eq_mul_inv hK, Matrix.mul_smul]
    calc (1 + K) * (1 - K)⁻¹ - 1
        = (1 + K) * (1 - K)⁻¹ - (1 - K) * (1 - K)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hu]
      _ = ((1 + K) - (1 - K)) * (1 - K)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = (2 : ℝ) • (K * (1 - K)⁻¹) := by
          rw [show (1 + K) - (1 - K) = (2 : ℝ) • K by rw [two_smul]; abel, Matrix.smul_mul]
  have hdet2 : IsUnit ((2 : ℝ) • (1 - K)⁻¹).det := by
    have hmul : ((2 : ℝ) • (1 - K)⁻¹) * ((2 : ℝ)⁻¹ • (1 - K)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
        Matrix.nonsing_inv_mul _ hu]
    have hdet := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact Ne.isUnit (left_ne_zero_of_mul_eq_one hdet)
  rw [invCayleyMatrix_def, hQsub, hQadd, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet2,
    Matrix.mul_one]

/-- For `Q ∈ O(N)` with `det(1 + Q) ≠ 0`, `invCayleyMatrix Q` is skew-symmetric and
`invCayleyMatrix Qᵀ = -invCayleyMatrix Q`. -/
theorem invCayleyMatrix_skew_and_transpose {N : ℕ} {Q : Matrix.unitaryGroup (Fin N) ℝ}
    (hdet : (1 + Q.val).det ≠ 0) :
    (invCayleyMatrix Q.val)ᵀ = -invCayleyMatrix Q.val ∧
      (1 + Q.valᵀ).det ≠ 0 ∧ invCayleyMatrix Q.valᵀ = -invCayleyMatrix Q.val := by
  have hQQ : Q.val * Q.valᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp Q.property
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQtQ : Q.valᵀ * Q.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp Q.property
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hu : IsUnit (Q.val + 1).det := by
    rw [add_comm]; exact Ne.isUnit hdet
  have hQt_add : Q.valᵀ + 1 = Q.valᵀ * (Q.val + 1) := by
    rw [Matrix.mul_add, hQtQ, Matrix.mul_one, add_comm]
  have hu_t : IsUnit (Q.valᵀ + 1).det := by
    rw [hQt_add, Matrix.det_mul]
    have hQt_det := congr_arg Matrix.det hQtQ
    rw [Matrix.det_mul, Matrix.det_one] at hQt_det
    have hQ_unit : IsUnit Q.valᵀ.det := Ne.isUnit (left_ne_zero_of_mul_eq_one hQt_det)
    exact hQ_unit.mul hu
  have hinv_t : (Q.valᵀ + 1)⁻¹ = (Q.val + 1)⁻¹ * Q.val := by
    have hmul : (Q.valᵀ + 1) * ((Q.val + 1)⁻¹ * Q.val) = 1 := by
      rw [hQt_add, Matrix.mul_assoc, ← Matrix.mul_assoc (Q.val + 1),
        Matrix.mul_nonsing_inv _ hu, one_mul, hQtQ]
    calc (Q.valᵀ + 1)⁻¹ = (Q.valᵀ + 1)⁻¹ * ((Q.valᵀ + 1) * ((Q.val + 1)⁻¹ * Q.val)) := by
          rw [hmul, Matrix.mul_one]
      _ = (Q.val + 1)⁻¹ * Q.val := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu_t, one_mul]
  have hQt_sub : Q.valᵀ - 1 = -(Q.valᵀ * (Q.val - 1)) := by
    rw [Matrix.mul_sub, hQtQ, Matrix.mul_one]; abel
  have hcomm : (Q.val - 1) * (Q.val + 1)⁻¹ = (Q.val + 1)⁻¹ * (Q.val - 1) := by
    have h1 : (Q.val + 1) * (Q.val - 1) = (Q.val - 1) * (Q.val + 1) := by
      simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      abel
    calc (Q.val - 1) * (Q.val + 1)⁻¹
        = (Q.val + 1)⁻¹ * ((Q.val + 1) * (Q.val - 1)) * (Q.val + 1)⁻¹ := by
          rw [← Matrix.mul_assoc (Q.val + 1)⁻¹, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (Q.val + 1)⁻¹ * ((Q.val - 1) * (Q.val + 1)) * (Q.val + 1)⁻¹ := by rw [h1]
      _ = (Q.val + 1)⁻¹ * (Q.val - 1) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have htr_inv : ((Q.val + 1)⁻¹)ᵀ = (Q.valᵀ + 1)⁻¹ := by
    have hmul : (Q.valᵀ + 1) * ((Q.val + 1)⁻¹)ᵀ = 1 := by
      have : (Q.val + 1)ᵀ = Q.valᵀ + 1 := by rw [Matrix.transpose_add, Matrix.transpose_one]
      rw [← this, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
    calc ((Q.val + 1)⁻¹)ᵀ = (Q.valᵀ + 1)⁻¹ * ((Q.valᵀ + 1) * ((Q.val + 1)⁻¹)ᵀ) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu_t, one_mul]
      _ = (Q.valᵀ + 1)⁻¹ := by rw [hmul, Matrix.mul_one]
  have hskew : (invCayleyMatrix Q.val)ᵀ = -invCayleyMatrix Q.val := by
    calc (invCayleyMatrix Q.val)ᵀ
        = ((Q.val + 1)⁻¹)ᵀ * (Q.val - 1)ᵀ := by rw [invCayleyMatrix_def, Matrix.transpose_mul]
      _ = ((Q.val + 1)⁻¹ * Q.val) * (-(Q.valᵀ * (Q.val - 1))) := by
          rw [htr_inv, hinv_t, Matrix.transpose_sub, Matrix.transpose_one, hQt_sub]
      _ = -((Q.val + 1)⁻¹ * (Q.val * Q.valᵀ) * (Q.val - 1)) := by
          rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = -((Q.val + 1)⁻¹ * (Q.val - 1)) := by rw [hQQ, Matrix.mul_one]
      _ = -invCayleyMatrix Q.val := by rw [← hcomm, invCayleyMatrix_def]
  have hinv_Qt : invCayleyMatrix Q.valᵀ = -invCayleyMatrix Q.val := by
    rw [invCayleyMatrix_def, hQt_sub, hinv_t, Matrix.neg_mul, Matrix.mul_assoc]
    have hQcomm : (Q.val - 1) * ((Q.val + 1)⁻¹ * Q.val) =
        Q.val * ((Q.val - 1) * (Q.val + 1)⁻¹) := by
      have h2 : (Q.val + 1) * Q.val = Q.val * (Q.val + 1) := by
          simp [Matrix.mul_add, Matrix.add_mul]
      have h3 : (Q.val + 1)⁻¹ * Q.val = Q.val * (Q.val + 1)⁻¹ := by
        calc (Q.val + 1)⁻¹ * Q.val = (Q.val + 1)⁻¹ * (Q.val * (Q.val + 1)) * (Q.val + 1)⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
          _ = (Q.val + 1)⁻¹ * ((Q.val + 1) * Q.val) * (Q.val + 1)⁻¹ := by rw [h2]
          _ = Q.val * (Q.val + 1)⁻¹ := by
              rw [← Matrix.mul_assoc (Q.val + 1)⁻¹, Matrix.nonsing_inv_mul _ hu, one_mul]
      have h4 : (Q.val - 1) * Q.val = Q.val * (Q.val - 1) := by
          simp [Matrix.mul_sub, Matrix.sub_mul]
      rw [h3, ← Matrix.mul_assoc, h4, Matrix.mul_assoc]
    rw [hQcomm, ← Matrix.mul_assoc, hQtQ, one_mul, invCayleyMatrix_def]
  refine ⟨hskew, ?_, hinv_Qt⟩
  rw [add_comm]
  exact hu_t.ne_zero

/-- `cayleyMatrix` is the left inverse of `invCayleyMatrix` on `{Q ∈ O(N) | det(1 + Q) ≠ 0}`. -/
theorem cayleyMatrix_invCayleyMatrix {N : ℕ} {Q : Matrix.unitaryGroup (Fin N) ℝ}
    (hdet : (1 + Q.val).det ≠ 0) :
    cayleyMatrix (invCayleyMatrix Q.val) = Q.val := by
  have hu : IsUnit (Q.val + 1).det := by rw [add_comm]; exact Ne.isUnit hdet
  have h1sub : 1 - invCayleyMatrix Q.val = (2 : ℝ) • (Q.val + 1)⁻¹ := by
    rw [invCayleyMatrix_def]
    calc 1 - (Q.val - 1) * (Q.val + 1)⁻¹
        = (Q.val + 1) * (Q.val + 1)⁻¹ - (Q.val - 1) * (Q.val + 1)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hu]
      _ = ((Q.val + 1) - (Q.val - 1)) * (Q.val + 1)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = (2 : ℝ) • (Q.val + 1)⁻¹ := by
          rw [show (Q.val + 1) - (Q.val - 1) = (2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) by
            rw [two_smul]; abel, Matrix.smul_mul, one_mul]
  have hinv : (1 - invCayleyMatrix Q.val)⁻¹ = (2 : ℝ)⁻¹ • (Q.val + 1) := by
    have hmul : (1 - invCayleyMatrix Q.val) * ((2 : ℝ)⁻¹ • (Q.val + 1)) = 1 := by
      rw [h1sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero,
        one_smul, Matrix.nonsing_inv_mul _ hu]
    have hu1 : IsUnit (1 - invCayleyMatrix Q.val).det :=
      isUnit_det_one_sub_of_skew (invCayleyMatrix_skew_and_transpose hdet).1
    calc (1 - invCayleyMatrix Q.val)⁻¹
        = (1 - invCayleyMatrix Q.val)⁻¹ *
            ((1 - invCayleyMatrix Q.val) * ((2 : ℝ)⁻¹ • (Q.val + 1))) := by
          rw [hmul, Matrix.mul_one]
      _ = (2 : ℝ)⁻¹ • (Q.val + 1) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu1, one_mul]
  rw [cayleyMatrix_def, hinv, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  abel

/-- Open coordinate box `|k_{ij}| < (4 N)⁻¹` in skew-symmetric coordinates. -/
def cayleyBox (N : ℕ) : Set ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
  {k | ∀ p, |k p| < (4 * (N : ℝ))⁻¹}

/-- Definitional expansion of `ProbabilityTheory.cayleyBox`. -/
theorem cayleyBox_def (N : ℕ) :
    cayleyBox N = {k | ∀ p, |k p| < (4 * (N : ℝ))⁻¹} := (rfl)

/-- `cayleyBox N` is open. -/
theorem isOpen_cayleyBox (N : ℕ) : IsOpen (cayleyBox N) := by
  have heq : cayleyBox N = ⋂ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      {k | |k p| < (4 * (N : ℝ))⁻¹} := by
    ext k; simp [cayleyBox_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦
    isOpen_lt (continuous_abs.comp (continuous_apply p)) continuous_const

/-- Open neighborhood of the identity in `O(N)` parametrized by `cayleyBox N`. -/
def cayleyNbhd (N : ℕ) : Set (Matrix.unitaryGroup (Fin N) ℝ) :=
  {Q | (1 + Q.val).det ≠ 0 ∧
    ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      |invCayleyMatrix Q.val p.val.1 p.val.2| < (4 * (N : ℝ))⁻¹}

/-- Definitional expansion of `ProbabilityTheory.cayleyNbhd`. -/
theorem cayleyNbhd_def (N : ℕ) :
    cayleyNbhd N = {Q | (1 + Q.val).det ≠ 0 ∧
      ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        |invCayleyMatrix Q.val p.val.1 p.val.2| < (4 * (N : ℝ))⁻¹} := (rfl)

/-- `cayleyNbhd N` is open in `O(N)`. -/
theorem isOpen_cayleyNbhd (N : ℕ) : IsOpen (cayleyNbhd N) := by
  let U0 : Set (Matrix.unitaryGroup (Fin N) ℝ) := {Q | (1 + Q.val).det ≠ 0}
  have hcont_val : Continuous (fun Q : Matrix.unitaryGroup (Fin N) ℝ ↦ Q.val) :=
    continuous_subtypeVal
  have hcont_det : Continuous (fun Q : Matrix.unitaryGroup (Fin N) ℝ ↦ (1 + Q.val).det) :=
    (continuous_const.add hcont_val).matrix_det
  have hU0_open : IsOpen U0 := isOpen_ne_fun hcont_det continuous_const
  rw [isOpen_iff_mem_nhds]
  intro Q hQ
  have hQ0 : Q ∈ U0 := hQ.1
  have hcont_inv :
      ContinuousAt (fun R : Matrix.unitaryGroup (Fin N) ℝ ↦ invCayleyMatrix R.val) Q := by
    have hfun : (fun R : Matrix.unitaryGroup (Fin N) ℝ ↦ invCayleyMatrix R.val) =
        fun R ↦ (R.val - 1) * (((R.val + 1).det)⁻¹ • (R.val + 1).adjugate) := by
      funext R
      rw [invCayleyMatrix_def, Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hfun]
    have hdetQ : (Q.val + 1).det ≠ 0 := by rw [add_comm]; exact hQ.1
    have h1 : ContinuousAt (fun R : Matrix.unitaryGroup (Fin N) ℝ ↦ R.val - 1) Q :=
      (hcont_val.sub continuous_const).continuousAt
    have h2 : ContinuousAt (fun R : Matrix.unitaryGroup (Fin N) ℝ ↦ ((R.val + 1).det)⁻¹) Q :=
      ((hcont_val.add continuous_const).matrix_det.continuousAt).inv₀ hdetQ
    have h3 : ContinuousAt (fun R : Matrix.unitaryGroup (Fin N) ℝ ↦ (R.val + 1).adjugate) Q :=
      (hcont_val.add continuous_const).matrix_adjugate.continuousAt
    exact h1.mul (h2.smul h3)
  have hmem_p : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      {R : Matrix.unitaryGroup (Fin N) ℝ |
        |invCayleyMatrix R.val p.val.1 p.val.2| < (4 * (N : ℝ))⁻¹} ∈ 𝓝 Q := fun p ↦ by
    have hent : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦ |M p.val.1 p.val.2|) :=
      continuous_abs.comp ((continuous_apply p.val.2).comp (continuous_apply p.val.1))
    have hcp : ContinuousAt (fun R : Matrix.unitaryGroup (Fin N) ℝ ↦
        |invCayleyMatrix R.val p.val.1 p.val.2|) Q :=
      hent.continuousAt.comp hcont_inv
    exact hcp.eventually (Iio_mem_nhds (hQ.2 p))
  have hinter : (U0 ∩ ⋂ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      {R | |invCayleyMatrix R.val p.val.1 p.val.2| < (4 * (N : ℝ))⁻¹}) ∈ 𝓝 Q :=
    Filter.inter_mem (hU0_open.mem_nhds hQ0) (Filter.iInter_mem.mpr hmem_p)
  refine Filter.mem_of_superset hinter fun R hR ↦ ?_
  exact ⟨hR.1, fun p ↦ by simpa using Set.mem_iInter.mp hR.2 p⟩

/-- `1 ∈ cayleyNbhd N` for `N ≥ 1`. -/
theorem one_mem_cayleyNbhd {N : ℕ} (hN : 1 ≤ N) :
    (1 : Matrix.unitaryGroup (Fin N) ℝ) ∈ cayleyNbhd N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨?_, fun p ↦ ?_⟩
  · change ((1 : Matrix (Fin N) (Fin N) ℝ) + 1).det ≠ 0
    have h2 : (1 : Matrix (Fin N) (Fin N) ℝ) + 1 =
        (2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [two_smul]
    rw [h2, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    positivity
  · change |invCayleyMatrix (1 : Matrix (Fin N) (Fin N) ℝ) p.val.1 p.val.2| < (4 * (N : ℝ))⁻¹
    rw [invCayleyMatrix_def, sub_self, Matrix.zero_mul, Matrix.zero_apply, abs_zero]
    positivity

/-- `cayleyNbhd N` is symmetric under group inversion in `O(N)`. -/
theorem inv_mem_cayleyNbhd_iff {N : ℕ} (Q : Matrix.unitaryGroup (Fin N) ℝ) :
    Q⁻¹ ∈ cayleyNbhd N ↔ Q ∈ cayleyNbhd N := by
  have himp (R : Matrix.unitaryGroup (Fin N) ℝ) (hR : R ∈ cayleyNbhd N) :
      R⁻¹ ∈ cayleyNbhd N := by
    have hinv_val : (R⁻¹).val = R.valᵀ := by
      change star R.val = R.valᵀ
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hst := invCayleyMatrix_skew_and_transpose hR.1
    refine ⟨?_, fun p ↦ ?_⟩
    · rw [hinv_val]; exact hst.2.1
    · rw [hinv_val, hst.2.2, Matrix.neg_apply, abs_neg]; exact hR.2 p
  exact ⟨fun h ↦ by simpa using himp Q⁻¹ h, himp Q⟩

/-- `cayleyUnitary k ∈ cayleyNbhd N` iff `k ∈ cayleyBox N`. -/
@[simp] theorem cayleyUnitary_mem_cayleyNbhd_iff {N : ℕ}
    (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    cayleyUnitary k ∈ cayleyNbhd N ↔ k ∈ cayleyBox N := by
  have hK := skewOfCoord_transpose k
  have h1add : (1 + (cayleyUnitary k).val).det ≠ 0 := by
    rw [cayleyUnitary_def, cayleyMatrix_def]
    have hsum : (1 : Matrix (Fin N) (Fin N) ℝ) + ((2 : ℝ) • (1 - skewOfCoord k)⁻¹ - 1) =
        (2 : ℝ) • (1 - skewOfCoord k)⁻¹ := by abel
    rw [hsum, Matrix.det_smul, Fintype.card_fin]
    have hu := isUnit_det_one_sub_of_skew hK
    have hinv_ne : ((1 - skewOfCoord k)⁻¹).det ≠ 0 := by
      intro h0
      have := Matrix.det_mul (1 - skewOfCoord k) (1 - skewOfCoord k)⁻¹
      rw [Matrix.mul_nonsing_inv _ hu, Matrix.det_one, h0, mul_zero] at this
      exact one_ne_zero this
    exact mul_ne_zero (by positivity) hinv_ne
  have hinv_eq : invCayleyMatrix (cayleyUnitary k).val = skewOfCoord k :=
    invCayleyMatrix_cayleyMatrix hK
  constructor
  · intro hQ p
    have hp := hQ.2 p
    rw [hinv_eq, skewOfCoord_def, Matrix.of_apply] at hp
    simpa [p.property.ne, p.property] using hp
  · intro hk
    refine ⟨h1add, fun p ↦ ?_⟩
    rw [hinv_eq, skewOfCoord_def, Matrix.of_apply]
    simpa [p.property.ne, p.property] using hk p

/-- Every orthogonal matrix in `cayleyNbhd N` has every diagonal entry strictly greater than
`1 / 2`. -/
theorem cayleyNbhd_diag_gt_half {N : ℕ} (hN : 1 ≤ N) {Q : Matrix.unitaryGroup (Fin N) ℝ}
    (hQ : Q ∈ cayleyNbhd N) (i : Fin N) :
    (1 : ℝ) / 2 < Q.val i i := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set K := invCayleyMatrix Q.val
  have hskew : Kᵀ = -K := (invCayleyMatrix_skew_and_transpose hQ.1).1
  have hKdiag : ∀ j : Fin N, K j j = 0 := fun j ↦ by
    have := congr_fun (congr_fun hskew j) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    linarith
  have hKbd : ∀ j l : Fin N, |K j l| < (4 * (N : ℝ))⁻¹ := fun j l ↦ by
    rcases lt_trichotomy j l with hlt | rfl | hgt
    · exact hQ.2 ⟨(j, l), hlt⟩
    · rw [hKdiag j, abs_zero]; positivity
    · have htr : K j l = -K l j := by
        have := congr_fun (congr_fun hskew l) j
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
      rw [htr, abs_neg]
      exact hQ.2 ⟨(l, j), hgt⟩
  have hQentry : ∀ j : Fin N, |Q.val j i| ≤ 1 := fun j ↦ by
    have hQtQ : Q.valᵀ * Q.val = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp Q.property
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hcol : ∑ l : Fin N, (Q.val l i) ^ 2 = 1 := by
      have h := congr_fun (congr_fun hQtQ i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h
    have hle : (Q.val j i) ^ 2 ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (fun l _ ↦ sq_nonneg (Q.val l i)) (Finset.mem_univ j)
    exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hle)
  have hu : IsUnit (Q.val + 1).det := by rw [add_comm]; exact Ne.isUnit hQ.1
  have hrel : Q.val - 1 = K * (Q.val + 1) := by
    rw [show K = (Q.val - 1) * (Q.val + 1)⁻¹ from rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hdiff : Q.val i i - 1 =
      ∑ j : Fin N, K i j * (Q.val j i + (1 : Matrix (Fin N) (Fin N) ℝ) j i) := by
    have h := congr_fun (congr_fun hrel i) i
    simpa [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply] using h
  have hterm_le : ∀ j : Fin N,
      |K i j * (Q.val j i + (1 : Matrix (Fin N) (Fin N) ℝ) j i)| ≤
        (4 * (N : ℝ))⁻¹ * 2 := fun j ↦ by
    rw [abs_mul]
    have h2 : |Q.val j i + (1 : Matrix (Fin N) (Fin N) ℝ) j i| ≤ 2 := by
      calc |Q.val j i + (1 : Matrix (Fin N) (Fin N) ℝ) j i|
          ≤ |Q.val j i| + |(1 : Matrix (Fin N) (Fin N) ℝ) j i| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (hQentry j) (by
            rw [Matrix.one_apply]; split_ifs <;> norm_num)
        _ = 2 := by norm_num
    exact mul_le_mul (hKbd i j).le h2 (abs_nonneg _) (by positivity)
  have hterm_lt : |K i i * (Q.val i i + (1 : Matrix (Fin N) (Fin N) ℝ) i i)| <
      (4 * (N : ℝ))⁻¹ * 2 := by
    rw [hKdiag i, zero_mul, abs_zero]; positivity
  have habs_lt : |Q.val i i - 1| < 1 / 2 := by
    calc |Q.val i i - 1|
        ≤ ∑ j : Fin N, |K i j * (Q.val j i + (1 : Matrix (Fin N) (Fin N) ℝ) j i)| := by
          rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _j : Fin N, (4 * (N : ℝ))⁻¹ * 2 :=
          Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨i, Finset.mem_univ i, hterm_lt⟩
      _ = 1 / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp; ring
  linarith [(abs_lt.mp habs_lt).1]

/-- Diagonal sign matrix `diag(±1)` in `O(N)`. -/
def diagSign {N : ℕ} (s : Fin N → Bool) : Matrix.unitaryGroup (Fin N) ℝ :=
  ⟨Matrix.diagonal fun i ↦ if s i then (1 : ℝ) else -1, by
    rw [Matrix.mem_unitaryGroup_iff]
    change Matrix.diagonal (fun i ↦ if s i then (1 : ℝ) else -1) *
      (Matrix.diagonal (fun i ↦ if s i then (1 : ℝ) else -1))ᵀ = 1
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num⟩

/-- Definitional expansion of `ProbabilityTheory.diagSign`. -/
theorem diagSign_def {N : ℕ} (s : Fin N → Bool) :
    (diagSign s).val = Matrix.diagonal fun i ↦ if s i then (1 : ℝ) else -1 := (rfl)

/-- The `2^N` sign translates `diagSign s * cayleyNbhd N` are pairwise disjoint and uniquely
determine `(s, Q)`. -/
theorem diagSign_mul_cayleyNbhd_eq_iff {N : ℕ} (hN : 1 ≤ N)
    {s₁ s₂ : Fin N → Bool} {Q₁ Q₂ : Matrix.unitaryGroup (Fin N) ℝ}
    (hQ₁ : Q₁ ∈ cayleyNbhd N) (hQ₂ : Q₂ ∈ cayleyNbhd N) :
    diagSign s₁ * Q₁ = diagSign s₂ * Q₂ ↔ s₁ = s₂ ∧ Q₁ = Q₂ := by
  constructor
  · intro heq
    have hs : s₁ = s₂ := by
      funext i
      have hval := congr_fun (congr_fun (congr_arg Subtype.val heq) i) i
      change (Matrix.diagonal (fun j ↦ if s₁ j then (1 : ℝ) else -1) * Q₁.val) i i =
        (Matrix.diagonal (fun j ↦ if s₂ j then (1 : ℝ) else -1) * Q₂.val) i i at hval
      simp only [Matrix.diagonal_mul] at hval
      have h1 : 0 < Q₁.val i i := by linarith [cayleyNbhd_diag_gt_half hN hQ₁ i]
      have h2 : 0 < Q₂.val i i := by linarith [cayleyNbhd_diag_gt_half hN hQ₂ i]
      cases h1b : s₁ i <;> cases h2b : s₂ i
      · rfl
      · simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] at hval
        linarith
      · simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] at hval
        linarith
      · rfl
    subst hs
    exact ⟨rfl, mul_left_cancel heq⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-! ### Weyl chart `weylChart U`, injectivity, and exact factored Jacobian -/

/-- Orthogonal-eigenvalue chart `Ψ_U(x, k) = symCoordOfReal (V diag(x) Vᵀ)` where
`V = U * cayleyUnitary k`. -/
def weylChart {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (xk : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
  symCoordOfReal ((U * cayleyUnitary xk.2).val * Matrix.diagonal xk.1 *
      (U * cayleyUnitary xk.2).valᵀ)

/-- Definitional expansion of `ProbabilityTheory.weylChart`. -/
theorem weylChart_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (xk : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    weylChart U xk =
      symCoordOfReal
        ((U * cayleyUnitary xk.2).val * Matrix.diagonal xk.1 * (U * cayleyUnitary xk.2).valᵀ) :=
            (rfl)

/-- Matrix form of `weylChart U xk`. -/
theorem realSymOfCoord_weylChart {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (xk : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    realSymOfCoord (weylChart U xk) =
      (U * cayleyUnitary xk.2).val * Matrix.diagonal xk.1 * (U * cayleyUnitary xk.2).valᵀ :=
  realSymOfCoord_symCoordOfReal
    (bgg_isHerm_conj_unitary (Matrix.isHermitian_diagonal xk.1) (U * cayleyUnitary xk.2))

/-- Equivariance: `weylChart U xk = adSymCLM U (weylChart 1 xk)`. -/
theorem weylChart_eq_adSymCLM {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (xk : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    weylChart U xk = adSymCLM U (weylChart 1 xk) := by
  rw [adSymCLM_def, realSymOfCoord_weylChart, weylChart_def]
  simp only [one_mul]
  change symCoordOfReal (U.val * (cayleyUnitary xk.2).val * Matrix.diagonal xk.1 *
    (U.val * (cayleyUnitary xk.2).val)ᵀ) = _
  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- The Weyl chart `weylChart U` is injective on `dysonWeylChamber N ×ˢ cayleyBox N`. -/
theorem injOn_weylChart {N : ℕ} (hN : 1 ≤ N) (U : Matrix.unitaryGroup (Fin N) ℝ) :
    Set.InjOn (weylChart U) (dysonWeylChamber N ×ˢ cayleyBox N) := by
  rintro ⟨x₁, k₁⟩ ⟨hx₁, hk₁⟩ ⟨x₂, k₂⟩ ⟨hx₂, hk₂⟩ heq
  have hx₁' : StrictMono x₁ := mem_dysonWeylChamber_iff.mp hx₁
  have hx₂' : StrictMono x₂ := mem_dysonWeylChamber_iff.mp hx₂
  have hmat : realSymOfCoord (weylChart U (x₁, k₁)) =
      realSymOfCoord (weylChart U (x₂, k₂)) :=
    congr_arg realSymOfCoord heq
  rw [realSymOfCoord_weylChart, realSymOfCoord_weylChart] at hmat
  have hx_eq : x₁ = x₂ := by
    have h1 := realIncreasingEigenvalues_conj (Matrix.isHermitian_diagonal x₁)
      (U * cayleyUnitary k₁)
    have h2 := realIncreasingEigenvalues_conj (Matrix.isHermitian_diagonal x₂)
      (U * cayleyUnitary k₂)
    rw [realIncreasingEigenvalues_diagonal hx₁'.monotone] at h1
    rw [realIncreasingEigenvalues_diagonal hx₂'.monotone] at h2
    calc x₁ = realIncreasingEigenvalues _ (bgg_isHerm_conj_unitary
            (Matrix.isHermitian_diagonal x₁) (U * cayleyUnitary k₁)) := h1.symm
      _ = realIncreasingEigenvalues _ (bgg_isHerm_conj_unitary
            (Matrix.isHermitian_diagonal x₂) (U * cayleyUnitary k₂)) := by
          congr 1
      _ = x₂ := h2
  subst hx_eq
  set Q₁ := cayleyUnitary k₁
  set Q₂ := cayleyUnitary k₂
  set W := Q₁⁻¹ * Q₂
  have hcomm : W.val * Matrix.diagonal x₁ = Matrix.diagonal x₁ * W.val := by
    have hQ1t : (U * Q₁).valᵀ * (U * Q₁).val = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp (U * Q₁).property
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hQ2t : (U * Q₂).valᵀ * (U * Q₂).val = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp (U * Q₂).property
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hWval : W.val = (U * Q₁).valᵀ * (U * Q₂).val := by
      change Q₁.valᵀ * Q₂.val = (U.val * Q₁.val)ᵀ * (U.val * Q₂.val)
      have hUtU : U.valᵀ * U.val = 1 := by
        have h := Matrix.mem_unitaryGroup_iff'.mp U.property
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᵀ, hUtU, one_mul]
    rw [hWval]
    have hright := congr_arg (fun M ↦ (U * Q₁).valᵀ * M * (U * Q₂).val) hmat
    dsimp only at hright
    have hl : (U * Q₁).valᵀ * ((U * Q₁).val * Matrix.diagonal x₁ * (U * Q₁).valᵀ) *
        (U * Q₂).val = Matrix.diagonal x₁ * ((U * Q₁).valᵀ * (U * Q₂).val) := by
      calc (U * Q₁).valᵀ * ((U * Q₁).val * Matrix.diagonal x₁ * (U * Q₁).valᵀ) * (U * Q₂).val
          = ((U * Q₁).valᵀ * (U * Q₁).val) * Matrix.diagonal x₁ *
              ((U * Q₁).valᵀ * (U * Q₂).val) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal x₁ * ((U * Q₁).valᵀ * (U * Q₂).val) := by rw [hQ1t, one_mul]
    have hr : (U * Q₁).valᵀ * ((U * Q₂).val * Matrix.diagonal x₁ * (U * Q₂).valᵀ) *
        (U * Q₂).val = ((U * Q₁).valᵀ * (U * Q₂).val) * Matrix.diagonal x₁ := by
      calc (U * Q₁).valᵀ * ((U * Q₂).val * Matrix.diagonal x₁ * (U * Q₂).valᵀ) * (U * Q₂).val
          = ((U * Q₁).valᵀ * (U * Q₂).val) * Matrix.diagonal x₁ *
              ((U * Q₂).valᵀ * (U * Q₂).val) := by
            simp only [Matrix.mul_assoc]
        _ = ((U * Q₁).valᵀ * (U * Q₂).val) * Matrix.diagonal x₁ := by rw [hQ2t, Matrix.mul_one]
    rw [hl, hr] at hright
    exact hright.symm
  have hW_off : ∀ i j : Fin N, i ≠ j → W.val i j = 0 := fun i j hij ↦ by
    have h := congr_fun (congr_fun hcomm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hx_ne : x₁ i ≠ x₁ j := hx₁'.injective.ne hij
    have hmul : (x₁ j - x₁ i) * W.val i j = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx_ne.symm)
  have hW_diag : ∀ i : Fin N, W.val i i = 1 ∨ W.val i i = -1 := fun i ↦ by
    have hWtW : W.valᵀ * W.val = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp W.property
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have h1 := congr_fun (congr_fun hWtW i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single i (fun l _ hli ↦ by rw [hW_off l i hli, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), ← sq] at h1
    exact sq_eq_one_iff.mp h1
  let s : Fin N → Bool := fun i ↦ decide (W.val i i = 1)
  have hW_eq : W = diagSign s := by
    apply Subtype.ext
    ext i j
    rw [diagSign_def, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rcases hW_diag i with h1 | hm1
      · simp [s, h1]
      · have hne : W.val i i ≠ 1 := by linarith
        simpa [s, hne] using hm1
    · simp [hij, hW_off i j hij]
  have hQinv_eq : diagSign (fun _ ↦ true) * Q₂⁻¹ = diagSign s * Q₁⁻¹ := by
    have hone : diagSign (fun _ : Fin N ↦ true) = 1 := by
      apply Subtype.ext; ext i j
      change (diagSign (fun _ : Fin N ↦ true)).val i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j
      rw [diagSign_def, Matrix.diagonal_apply, Matrix.one_apply]
      simp
    rw [hone, one_mul, ← hW_eq]
    have : W⁻¹ = Q₂⁻¹ * Q₁ := by simp [W, mul_inv_rev]
    have hW_self : W⁻¹ = W := by
      rw [hW_eq]
      apply Subtype.ext; ext i j
      change (diagSign s).valᵀ i j = (diagSign s).val i j
      rw [diagSign_def, Matrix.diagonal_transpose]
    rw [← hW_self, this, mul_assoc, mul_inv_cancel, mul_one]
  have hQ1_mem : Q₁⁻¹ ∈ cayleyNbhd N :=
    (inv_mem_cayleyNbhd_iff Q₁).mpr ((cayleyUnitary_mem_cayleyNbhd_iff k₁).mpr hk₁)
  have hQ2_mem : Q₂⁻¹ ∈ cayleyNbhd N :=
    (inv_mem_cayleyNbhd_iff Q₂).mpr ((cayleyUnitary_mem_cayleyNbhd_iff k₂).mpr hk₂)
  have hQ_eq : Q₁ = Q₂ := inv_injective
    ((diagSign_mul_cayleyNbhd_eq_iff hN hQ2_mem hQ1_mem).mp hQinv_eq).2.symm
  have hk_eq : k₁ = k₂ := by
    funext p
    have h1 := invCayleyMatrix_cayleyMatrix (skewOfCoord_transpose k₁)
    have h2 := invCayleyMatrix_cayleyMatrix (skewOfCoord_transpose k₂)
    have hskew_eq : skewOfCoord k₁ = skewOfCoord k₂ := by
      rw [← h1, ← h2]
      exact congr_arg (fun R : Matrix.unitaryGroup (Fin N) ℝ ↦ invCayleyMatrix R.val) hQ_eq
    have hp := congr_fun (congr_fun hskew_eq p.val.1) p.val.2
    simp only [skewOfCoord_def, Matrix.of_apply, p.property.ne, p.property, ↓reduceDIte] at hp
    exact hp
  exact Prod.ext rfl hk_eq

/-! ### Exact Fréchet derivative and factored Jacobian determinant of `weylChart` -/

private lemma norm_matMul_le {N : ℕ} (A B : Fin N → Fin N → ℝ) :
    ‖Matrix.of.symm (Matrix.of A * Matrix.of B)‖ ≤ (N : ℝ) * ‖A‖ * ‖B‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs]
  change |((Matrix.of A * Matrix.of B) i j)| ≤ _
  rw [Matrix.mul_apply]
  calc |∑ l : Fin N, A i l * B l j|
      ≤ ∑ l : Fin N, |A i l * B l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin N, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul]
        exact mul_le_mul ((norm_le_pi_norm (A i) l).trans (norm_le_pi_norm A i))
          ((norm_le_pi_norm (B l) j).trans (norm_le_pi_norm B l)) (abs_nonneg _) (norm_nonneg _)
    _ = (N : ℝ) * ‖A‖ * ‖B‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma continuousAt_matrix_inv {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUnit A.det) :
    ContinuousAt (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M⁻¹) A := by
  have hfun : (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M⁻¹) =
      fun M ↦ (M.det)⁻¹ • M.adjugate := by
    funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfun]
  exact ((continuous_id.matrix_det.continuousAt).inv₀ hA.ne_zero).smul
    continuous_id.matrix_adjugate.continuousAt

private lemma continuous_matrix_of (N : ℕ) :
    Continuous (Matrix.of : (Fin N → Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)

private lemma continuous_matrix_of_symm (N : ℕ) :
    Continuous (Matrix.of.symm : Matrix (Fin N) (Fin N) ℝ → (Fin N → Fin N → ℝ)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)

private def matInvDerivCLM {N : ℕ} (A : Fin N → Fin N → ℝ) :
    (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ Matrix.of.symm (-(Matrix.of A)⁻¹ * Matrix.of H * (Matrix.of A)⁻¹)
      map_add' := fun H₁ H₂ ↦ by
        have h : -(Matrix.of A)⁻¹ * Matrix.of (H₁ + H₂) * (Matrix.of A)⁻¹ =
            -(Matrix.of A)⁻¹ * Matrix.of H₁ * (Matrix.of A)⁻¹ +
            -(Matrix.of A)⁻¹ * Matrix.of H₂ * (Matrix.of A)⁻¹ := by
          have hadd : Matrix.of (H₁ + H₂) = Matrix.of H₁ + Matrix.of H₂ := by ext i j; rfl
          rw [hadd, Matrix.mul_add, Matrix.add_mul]
        ext i j; exact congr_fun (congr_fun h i) j
      map_smul' := fun r H ↦ by
        have h : -(Matrix.of A)⁻¹ * Matrix.of (r • H) * (Matrix.of A)⁻¹ =
            r • (-(Matrix.of A)⁻¹ * Matrix.of H * (Matrix.of A)⁻¹) := by
          have hsm : Matrix.of (r • H) = r • Matrix.of H := by ext i j; rfl
          rw [hsm, Matrix.mul_smul, Matrix.smul_mul]
        ext i j; exact congr_fun (congr_fun h i) j }

private lemma hasFDerivAt_matInv {N : ℕ} {A : Fin N → Fin N → ℝ}
    (hA : IsUnit (Matrix.of A).det) :
    HasFDerivAt (fun M : Fin N → Fin N → ℝ ↦ Matrix.of.symm ((Matrix.of M)⁻¹))
      (matInvDerivCLM A) A := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hadd_cont : Continuous (fun H : Fin N → Fin N → ℝ ↦ Matrix.of (A + H)) :=
    (continuous_matrix_of N).comp (continuous_const.add continuous_id)
  have hdet_open : ∀ᶠ H : Fin N → Fin N → ℝ in 𝓝 0,
      IsUnit (Matrix.of (A + H)).det := by
    have hcont : ContinuousAt (fun H : Fin N → Fin N → ℝ ↦ (Matrix.of (A + H)).det) 0 :=
      hadd_cont.matrix_det.continuousAt
    have hne : ∀ᶠ H in 𝓝 0, (Matrix.of (A + H)).det ≠ 0 := by
      refine hcont.eventually (isOpen_ne.mem_nhds ?_)
      simpa using hA.ne_zero
    exact hne.mono fun H hH ↦ Ne.isUnit hH
  have hcont_inv : Tendsto (fun H : Fin N → Fin N → ℝ ↦
      Matrix.of.symm ((Matrix.of (A + H))⁻¹) - Matrix.of.symm ((Matrix.of A)⁻¹))
      (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun H : Fin N → Fin N → ℝ ↦
        Matrix.of.symm ((Matrix.of (A + H))⁻¹)) (𝓝 0)
        (𝓝 (Matrix.of.symm ((Matrix.of A)⁻¹))) := by
      have h0 : Tendsto (fun H : Fin N → Fin N → ℝ ↦ Matrix.of (A + H))
          (𝓝 0) (𝓝 (Matrix.of A)) := by
        simpa using (hadd_cont.continuousAt (x := (0 : Fin N → Fin N → ℝ))).tendsto
      exact ((continuous_matrix_of_symm N).continuousAt.tendsto.comp
        (continuousAt_matrix_inv hA).tendsto).comp h0
    simpa using h1.sub_const (Matrix.of.symm ((Matrix.of A)⁻¹))
  set Ainv : Fin N → Fin N → ℝ := Matrix.of.symm ((Matrix.of A)⁻¹)
  set cN : ℝ := (N : ℝ) * (N : ℝ) * ‖Ainv‖ + 1
  have hcN_pos : 0 < cN := by positivity
  have hsmall : ∀ᶠ H : Fin N → Fin N → ℝ in 𝓝 0,
      ‖Matrix.of.symm ((Matrix.of (A + H))⁻¹) - Ainv‖ ≤ ε / cN := by
    have hmem : Metric.closedBall (0 : Fin N → Fin N → ℝ) (ε / cN) ∈ 𝓝 0 :=
      Metric.closedBall_mem_nhds 0 (div_pos hε hcN_pos)
    exact Filter.Eventually.mono (hcont_inv hmem) fun H hH ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hH
  refine (hdet_open.and hsmall).mono fun H ⟨hHu, hHbd⟩ ↦ ?_
  have hdiff : (Matrix.of (A + H))⁻¹ - (Matrix.of A)⁻¹ =
      -((Matrix.of (A + H))⁻¹ * Matrix.of H * (Matrix.of A)⁻¹) := by
    have hsub : Matrix.of A - Matrix.of (A + H) = -Matrix.of H := by
      ext i j; simp
    calc (Matrix.of (A + H))⁻¹ - (Matrix.of A)⁻¹
        = (Matrix.of (A + H))⁻¹ * (Matrix.of A - Matrix.of (A + H)) * (Matrix.of A)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_assoc (Matrix.of (A + H))⁻¹ (Matrix.of A),
            Matrix.mul_nonsing_inv _ hA, Matrix.mul_one, Matrix.nonsing_inv_mul _ hHu, one_mul]
      _ = -((Matrix.of (A + H))⁻¹ * Matrix.of H * (Matrix.of A)⁻¹) := by
          rw [hsub, Matrix.mul_neg, Matrix.neg_mul]
  set D : Fin N → Fin N → ℝ := Matrix.of.symm ((Matrix.of (A + H))⁻¹) - Ainv
  have hD_of : Matrix.of D = (Matrix.of (A + H))⁻¹ - (Matrix.of A)⁻¹ := by ext i j; rfl
  have hAinv_of : Matrix.of Ainv = (Matrix.of A)⁻¹ := by ext i j; rfl
  have hrem : Matrix.of.symm ((Matrix.of (A + H))⁻¹) - Ainv - matInvDerivCLM A H =
      -(Matrix.of.symm (Matrix.of D * Matrix.of H * Matrix.of Ainv)) := by
    have hmat : (Matrix.of (A + H))⁻¹ - (Matrix.of A)⁻¹ -
          (-(Matrix.of A)⁻¹ * Matrix.of H * (Matrix.of A)⁻¹) =
        -(Matrix.of D * Matrix.of H * Matrix.of Ainv) := by
      calc (Matrix.of (A + H))⁻¹ - (Matrix.of A)⁻¹ -
            (-(Matrix.of A)⁻¹ * Matrix.of H * (Matrix.of A)⁻¹)
          = -((Matrix.of (A + H))⁻¹ * Matrix.of H * (Matrix.of A)⁻¹) +
              (Matrix.of A)⁻¹ * Matrix.of H * (Matrix.of A)⁻¹ := by
            rw [hdiff, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add]
        _ = -(((Matrix.of (A + H))⁻¹ - (Matrix.of A)⁻¹) * Matrix.of H *
              (Matrix.of A)⁻¹) := by
            rw [Matrix.sub_mul, Matrix.sub_mul]; abel
        _ = -(Matrix.of D * Matrix.of H * Matrix.of Ainv) := by rw [hD_of, hAinv_of]
    ext i j
    exact congr_fun (congr_fun hmat i) j
  rw [hrem, norm_neg]
  calc ‖Matrix.of.symm (Matrix.of D * Matrix.of H * Matrix.of Ainv)‖
      ≤ (N : ℝ) * ‖Matrix.of.symm (Matrix.of D * Matrix.of H)‖ * ‖Ainv‖ :=
        norm_matMul_le _ _
    _ ≤ (N : ℝ) * ((N : ℝ) * ‖D‖ * ‖H‖) * ‖Ainv‖ := by
        gcongr; exact norm_matMul_le _ _
    _ = ((N : ℝ) * (N : ℝ) * ‖Ainv‖) * ‖D‖ * ‖H‖ := by ring
    _ ≤ cN * (ε / cN) * ‖H‖ := by
        gcongr
        linarith
    _ = ε * ‖H‖ := by field_simp [hcN_pos.ne']

private def matMulBilinCLM (N : ℕ) :
    (Fin N → Fin N → ℝ) →L[ℝ]
      (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ Matrix.of.symm (Matrix.of A * Matrix.of B)
          map_add' := fun B₁ B₂ ↦ by
            have hadd : Matrix.of (B₁ + B₂) = Matrix.of B₁ + Matrix.of B₂ := by ext i j; rfl
            have h := Matrix.mul_add (Matrix.of A) (Matrix.of B₁) (Matrix.of B₂)
            rw [← hadd] at h
            ext i j; exact congr_fun (congr_fun h i) j
          map_smul' := fun r B ↦ by
            have hsm : Matrix.of (r • B) = r • Matrix.of B := by ext i j; rfl
            have h := Matrix.mul_smul (Matrix.of A) r (Matrix.of B)
            rw [← hsm] at h
            ext i j; exact congr_fun (congr_fun h i) j }
      map_add' := fun A₁ A₂ ↦ by
        refine ContinuousLinearMap.ext fun B ↦ ?_
        have hadd : Matrix.of (A₁ + A₂) = Matrix.of A₁ + Matrix.of A₂ := by ext i j; rfl
        have h := Matrix.add_mul (Matrix.of A₁) (Matrix.of A₂) (Matrix.of B)
        rw [← hadd] at h
        ext i j; exact congr_fun (congr_fun h i) j
      map_smul' := fun r A ↦ by
        refine ContinuousLinearMap.ext fun B ↦ ?_
        have hsm : Matrix.of (r • A) = r • Matrix.of A := by ext i j; rfl
        have h := Matrix.smul_mul r (Matrix.of A) (Matrix.of B)
        rw [← hsm] at h
        ext i j; exact congr_fun (congr_fun h i) j }

private def cayleyFDerivCLM {N : ℕ} (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dk ↦
        Matrix.of.symm ((2 : ℝ) •
          ((1 - skewOfCoord k)⁻¹ * skewOfCoord dk * (1 - skewOfCoord k)⁻¹))
      map_add' := fun a b ↦ by
        have h : (2 : ℝ) • ((1 - skewOfCoord k)⁻¹ * skewOfCoord (a + b) *
              (1 - skewOfCoord k)⁻¹) =
            (2 : ℝ) • ((1 - skewOfCoord k)⁻¹ * skewOfCoord a * (1 - skewOfCoord k)⁻¹) +
            (2 : ℝ) • ((1 - skewOfCoord k)⁻¹ * skewOfCoord b *
              (1 - skewOfCoord k)⁻¹) := by
          rw [skewOfCoord_add, Matrix.mul_add, Matrix.add_mul, smul_add]
        ext i j
        exact congr_fun (congr_fun h i) j
      map_smul' := fun r a ↦ by
        have h : (2 : ℝ) • ((1 - skewOfCoord k)⁻¹ * skewOfCoord (r • a) *
              (1 - skewOfCoord k)⁻¹) =
            r • ((2 : ℝ) • ((1 - skewOfCoord k)⁻¹ * skewOfCoord a *
              (1 - skewOfCoord k)⁻¹)) := by
          rw [skewOfCoord_smul, Matrix.mul_smul, Matrix.smul_mul, smul_comm]
        ext i j
        exact congr_fun (congr_fun h i) j }

private lemma hasFDerivAt_cayleyUnitary_val {N : ℕ}
    (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    HasFDerivAt (fun k' ↦ Matrix.of.symm (cayleyUnitary k').val)
      (cayleyFDerivCLM k) k := by
  let Lskew : ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun a ↦ Matrix.of.symm (skewOfCoord a)
        map_add' := fun a b ↦ by
          ext i j; exact congr_fun (congr_fun (skewOfCoord_add a b) i) j
        map_smul' := fun r a ↦ by
          ext i j; exact congr_fun (congr_fun (skewOfCoord_smul r a) i) j }
  let f1sub : ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) → (Fin N → Fin N → ℝ) :=
    fun k' ↦ Matrix.of.symm (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.of.symm (skewOfCoord k')
  have hf1sub_of : ∀ k', Matrix.of (f1sub k') = 1 - skewOfCoord k' := fun _ ↦ by ext i j; rfl
  have h1sub : HasFDerivAt f1sub (-Lskew) k := by
    have h : HasFDerivAt f1sub (0 - Lskew) k :=
      (hasFDerivAt_const (Matrix.of.symm (1 : Matrix (Fin N) (Fin N) ℝ)) k).sub
        Lskew.hasFDerivAt
    have hz : (0 : ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) →L[ℝ]
        (Fin N → Fin N → ℝ)) - Lskew = -Lskew := zero_sub Lskew
    rw [← hz]
    exact h
  have hinv : HasFDerivAt
      (fun k' ↦ Matrix.of.symm ((Matrix.of (f1sub k'))⁻¹))
      ((matInvDerivCLM (f1sub k)).comp (-Lskew)) k := by
    have hu : IsUnit (Matrix.of (f1sub k)).det := by
      rw [hf1sub_of k]; exact isUnit_det_one_sub_of_skew (skewOfCoord_transpose k)
    exact (hasFDerivAt_matInv hu).comp k h1sub
  have hcay : HasFDerivAt
      (fun k' ↦ (2 : ℝ) • Matrix.of.symm ((Matrix.of (f1sub k'))⁻¹) -
          Matrix.of.symm (1 : Matrix (Fin N) (Fin N) ℝ))
      ((2 : ℝ) • ((matInvDerivCLM (f1sub k)).comp (-Lskew))) k :=
    (hinv.const_smul (2 : ℝ)).sub_const _
  have hfun : (fun k' ↦ Matrix.of.symm (cayleyUnitary k').val) =
      fun k' ↦ (2 : ℝ) • Matrix.of.symm ((Matrix.of (f1sub k'))⁻¹) -
        Matrix.of.symm (1 : Matrix (Fin N) (Fin N) ℝ) := by
    funext k'
    have hmat : (cayleyUnitary k').val = (2 : ℝ) • (Matrix.of (f1sub k'))⁻¹ - 1 := by
      rw [hf1sub_of k', cayleyUnitary_def, cayleyMatrix_def]
    ext i j
    exact congr_fun (congr_fun hmat i) j
  have hderiv : cayleyFDerivCLM k =
      (2 : ℝ) • ((matInvDerivCLM (f1sub k)).comp (-Lskew)) := by
    refine ContinuousLinearMap.ext fun dk ↦ ?_
    have hmat : (2 : ℝ) • ((1 - skewOfCoord k)⁻¹ * skewOfCoord dk *
          (1 - skewOfCoord k)⁻¹) =
        (2 : ℝ) • (-(Matrix.of (f1sub k))⁻¹ * Matrix.of (-Matrix.of.symm (skewOfCoord dk)) *
          (Matrix.of (f1sub k))⁻¹) := by
      have hneg : Matrix.of (-Matrix.of.symm (skewOfCoord dk)) = -skewOfCoord dk := by
        ext i j; rfl
      rw [hf1sub_of k, hneg]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    ext i j
    exact congr_fun (congr_fun hmat i) j
  rw [hfun, hderiv]
  exact hcay

/-- Diagonal derivative factor `L_x(dx, ω) = (dx, p ↦ (x p.1.2 - x p.1.1) * ω p)`. -/
def weylDiagCLM {N : ℕ} (x : Fin N → ℝ) :
    ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ]
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (v.1, fun p ↦ (x p.val.2 - x p.val.1) * v.2 p)
      map_add' := fun a b ↦ Prod.ext rfl (funext fun p ↦ mul_add _ _ _)
      map_smul' := fun r a ↦ Prod.ext rfl (funext fun p ↦ by
        simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }

/-- Definitional expansion of `ProbabilityTheory.weylDiagCLM`. -/
theorem weylDiagCLM_def {N : ℕ} (x : Fin N → ℝ)
    (v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    weylDiagCLM x v = (v.1, fun p ↦ (x p.val.2 - x p.val.1) * v.2 p) := (rfl)

/-- Exact determinant of `weylDiagCLM x` is the Vandermonde product `∏_{p < q} (x q - x p)`. -/
theorem det_weylDiagCLM {N : ℕ} (x : Fin N → ℝ) :
    (weylDiagCLM x).det = ∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (x p.val.2 - x p.val.1) := by
  let b := symCoordBasis N
  change LinearMap.det (weylDiagCLM x).toLinearMap = _
  rw [← LinearMap.det_toMatrix b]
  let d : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ :=
    Sum.elim (fun _ ↦ 1) (fun p ↦ x p.val.2 - x p.val.1)
  have hmat : LinearMap.toMatrix b b (weylDiagCLM x).toLinearMap = Matrix.diagonal d := by
    ext α β
    rw [LinearMap.toMatrix_apply, symCoordBasis_repr_apply, Matrix.diagonal_apply]
    cases α with
    | inl i =>
      cases β with
      | inl j => simp [b, symCoordBasis_def, weylDiagCLM_def, d, Pi.single_apply]
      | inr q => simp [b, symCoordBasis_def, weylDiagCLM_def, d]
    | inr p =>
      cases β with
      | inl j => simp [b, symCoordBasis_def, weylDiagCLM_def, d]
      | inr q =>
        simp [b, symCoordBasis_def, weylDiagCLM_def, d, Pi.single_apply, eq_comm]
  rw [hmat, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp [d]

/-- Cayley tangent block linear map
`T_k(dx, dk) = (dx, p ↦ (2 (1 + K)⁻¹ skew(dk) (1 - K)⁻¹)_{p})`. -/
def cayleyTangentCLM {N : ℕ} (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ]
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (v.1, fun p ↦ ((2 : ℝ) • ((1 + skewOfCoord k)⁻¹ * skewOfCoord v.2 *
          (1 - skewOfCoord k)⁻¹)) p.val.1 p.val.2)
      map_add' := fun a b ↦ Prod.ext rfl (funext fun p ↦ by
        simp only [Prod.snd_add, Pi.add_apply, skewOfCoord_add, Matrix.mul_add,
          Matrix.add_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring)
      map_smul' := fun r a ↦ Prod.ext rfl (funext fun p ↦ by
        simp only [Prod.smul_snd, skewOfCoord_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring) }

/-- Definitional expansion of `ProbabilityTheory.cayleyTangentCLM`. -/
theorem cayleyTangentCLM_def {N : ℕ} (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)
    (v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    cayleyTangentCLM k v =
      (v.1, fun p ↦ ((2 : ℝ) • ((1 + skewOfCoord k)⁻¹ * skewOfCoord v.2 *
        (1 - skewOfCoord k)⁻¹)) p.val.1 p.val.2) := (rfl)

/-- Jacobian factor `det(cayleyTangentCLM k)` coming purely from the orthogonal Cayley chart. -/
def cayleyJacDet {N : ℕ} (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) : ℝ :=
  (cayleyTangentCLM k).det

/-- Definitional expansion of `ProbabilityTheory.cayleyJacDet`. -/
theorem cayleyJacDet_def {N : ℕ} (k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    cayleyJacDet k = (cayleyTangentCLM k).det := (rfl)

/-- `cayleyJacDet` is continuous on skew-symmetric coordinates. -/
theorem continuous_cayleyJacDet (N : ℕ) : Continuous (cayleyJacDet (N := N)) := by
  let b := symCoordBasis N
  have hfun : cayleyJacDet (N := N) =
      fun k ↦ (LinearMap.toMatrix b b (cayleyTangentCLM k).toLinearMap).det := by
    funext k
    rw [cayleyJacDet_def]
    change LinearMap.det (cayleyTangentCLM k).toLinearMap = _
    exact (LinearMap.det_toMatrix b _).symm
  rw [hfun]
  refine Continuous.matrix_det (continuous_pi fun α ↦ continuous_pi fun β ↦ ?_)
  have hK_cont : Continuous (fun k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ ↦
      skewOfCoord k) :=
    (LinearMap.toContinuousLinearMap
      { toFun := skewOfCoord
        map_add' := skewOfCoord_add
        map_smul' := skewOfCoord_smul }).continuous
  have hinv_sub : Continuous (fun k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ ↦
      (1 - skewOfCoord k)⁻¹) :=
    continuous_iff_continuousAt.mpr fun k ↦
      ContinuousAt.comp (g := fun M : Matrix (Fin N) (Fin N) ℝ ↦ M⁻¹)
        (continuousAt_matrix_inv (isUnit_det_one_sub_of_skew (skewOfCoord_transpose k)))
        (continuous_const.sub hK_cont).continuousAt
  have hinv_add : Continuous (fun k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ ↦
      (1 + skewOfCoord k)⁻¹) :=
    continuous_iff_continuousAt.mpr fun k ↦
      ContinuousAt.comp (g := fun M : Matrix (Fin N) (Fin N) ℝ ↦ M⁻¹)
        (continuousAt_matrix_inv (isUnit_det_one_add_of_skew (skewOfCoord_transpose k)))
        (continuous_const.add hK_cont).continuousAt
  cases α with
  | inl i =>
    have hc : (fun k ↦ LinearMap.toMatrix b b (cayleyTangentCLM k).toLinearMap (Sum.inl i) β) =
        fun _ ↦ (b β).1 i := by
      funext k
      rw [LinearMap.toMatrix_apply, symCoordBasis_repr_apply, Sum.elim_inl,
        ContinuousLinearMap.coe_coe, cayleyTangentCLM_def]
    rw [hc]
    exact continuous_const
  | inr p =>
    have hc : (fun k ↦ LinearMap.toMatrix b b (cayleyTangentCLM k).toLinearMap (Sum.inr p) β) =
        fun k ↦ ((2 : ℝ) • ((1 + skewOfCoord k)⁻¹ * skewOfCoord (b β).2 *
          (1 - skewOfCoord k)⁻¹)) p.val.1 p.val.2 := by
      funext k
      rw [LinearMap.toMatrix_apply, symCoordBasis_repr_apply, Sum.elim_inr,
        ContinuousLinearMap.coe_coe, cayleyTangentCLM_def]
    rw [hc]
    have hmul : Continuous (fun k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ ↦
        (2 : ℝ) • ((1 + skewOfCoord k)⁻¹ * skewOfCoord (b β).2 *
          (1 - skewOfCoord k)⁻¹)) :=
      ((hinv_add.mul continuous_const).mul hinv_sub).const_smul (2 : ℝ)
    exact ((continuous_apply p.val.2).comp (continuous_apply p.val.1)).comp hmul

/-- At `k = 0`, `cayleyJacDet 0 = 2 ^ (N (N - 1) / 2) > 0`. -/
theorem cayleyJacDet_zero_pos (N : ℕ) :
    0 < cayleyJacDet (0 : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) := by
  let b := symCoordBasis N
  rw [cayleyJacDet_def]
  change 0 < LinearMap.det (cayleyTangentCLM 0).toLinearMap
  rw [← LinearMap.det_toMatrix b]
  have hskew0 : skewOfCoord (0 : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) = 0 := by
    ext i j; simp [skewOfCoord_def]
  let d : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ :=
    Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
  have hmat : LinearMap.toMatrix b b (cayleyTangentCLM 0).toLinearMap = Matrix.diagonal d := by
    ext α β
    rw [LinearMap.toMatrix_apply, symCoordBasis_repr_apply, Matrix.diagonal_apply]
    cases α with
    | inl i =>
      cases β with
      | inl j => simp [b, symCoordBasis_def, cayleyTangentCLM_def, d, Pi.single_apply]
      | inr q => simp [b, symCoordBasis_def, cayleyTangentCLM_def, d]
    | inr p =>
      cases β with
      | inl j =>
        simp [b, symCoordBasis_def, cayleyTangentCLM_def, hskew0, d]
      | inr q =>
        simp [b, symCoordBasis_def, cayleyTangentCLM_def, hskew0, d, skewOfCoord_def,
          p.property.ne, p.property, Pi.single_apply, eq_comm]
  rw [hmat, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp only [d, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, one_pow, one_mul]
  positivity

/-- Factored Fréchet derivative of `weylChart U` at `(x, k)`:
`DΨ_U(x, k) = Ad_{U Q(k)} ∘ L_x ∘ T_k`. -/
def weylChartFDeriv {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (xk : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ]
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
  (adSymCLM (U * cayleyUnitary xk.2)).comp ((weylDiagCLM xk.1).comp (cayleyTangentCLM xk.2))

/-- Definitional expansion of `ProbabilityTheory.weylChartFDeriv`. -/
theorem weylChartFDeriv_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (xk : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    weylChartFDeriv U xk =
      (adSymCLM (U * cayleyUnitary xk.2)).comp
        ((weylDiagCLM xk.1).comp (cayleyTangentCLM xk.2)) := (rfl)

/-- `weylChart U` has Fréchet derivative `weylChartFDeriv U xk` at every point `xk`. -/
theorem hasFDerivAt_weylChart {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (xk : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    HasFDerivAt (weylChart U) (weylChartFDeriv U xk) xk := by
  have heq_fun : weylChart U = fun p ↦ adSymCLM U (weylChart 1 p) :=
    funext (weylChart_eq_adSymCLM U)
  suffices h1 : HasFDerivAt (weylChart 1) (weylChartFDeriv 1 xk) xk by
    have hcomp : HasFDerivAt (fun p ↦ adSymCLM U (weylChart 1 p))
        ((adSymCLM U).comp (weylChartFDeriv 1 xk)) xk :=
      (adSymCLM U).hasFDerivAt.comp xk h1
    have hder : weylChartFDeriv U xk = (adSymCLM U).comp (weylChartFDeriv 1 xk) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [weylChartFDeriv_def, ContinuousLinearMap.comp_apply, one_mul]
      rw [adSymCLM_mul]
    rw [heq_fun, hder]
    exact hcomp
  let Q := cayleyUnitary xk.2
  let K := skewOfCoord xk.2
  have hK : Kᵀ = -K := skewOfCoord_transpose xk.2
  let Lsym : (Fin N → Fin N → ℝ) →L[ℝ]
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ symCoordOfReal (Matrix.of M)
        map_add' := fun A B ↦ Prod.ext (funext fun i ↦ by simp [symCoordOfReal_def])
          (funext fun p ↦ by simp [symCoordOfReal_def])
        map_smul' := fun r A ↦ Prod.ext (funext fun i ↦ by simp [symCoordOfReal_def])
          (funext fun p ↦ by simp [symCoordOfReal_def]) }
  let Ldiag : (Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun a ↦ Matrix.of.symm (Matrix.diagonal a)
        map_add' := fun a b ↦ by
          ext i j; exact congr_fun (congr_fun (Matrix.diagonal_add a b).symm i) j
        map_smul' := fun r a ↦ by
          ext i j; exact congr_fun (congr_fun (Matrix.diagonal_smul r a) i) j }
  let Ltr : (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ Matrix.of.symm ((Matrix.of A)ᵀ)
        map_add' := fun A B ↦ by
          have hadd : Matrix.of (A + B) = Matrix.of A + Matrix.of B := by ext i j; rfl
          have h := Matrix.transpose_add (Matrix.of A) (Matrix.of B)
          rw [← hadd] at h
          ext i j; exact congr_fun (congr_fun h i) j
        map_smul' := fun r A ↦ by
          have hsm : Matrix.of (r • A) = r • Matrix.of A := by ext i j; rfl
          have h := Matrix.transpose_smul r (Matrix.of A)
          rw [← hsm] at h
          ext i j; exact congr_fun (congr_fun h i) j }
  have hQ : HasFDerivAt
      (fun p : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
        Matrix.of.symm (cayleyUnitary p.2).val)
      ((cayleyFDerivCLM xk.2).comp (ContinuousLinearMap.snd ℝ _ _)) xk :=
    (hasFDerivAt_cayleyUnitary_val xk.2).comp xk hasFDerivAt_snd
  have hD : HasFDerivAt
      (fun p : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
        Matrix.of.symm (Matrix.diagonal p.1))
      (Ldiag.comp (ContinuousLinearMap.fst ℝ _ _)) xk :=
    Ldiag.hasFDerivAt.comp xk hasFDerivAt_fst
  have hQt : HasFDerivAt
      (fun p : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
        Matrix.of.symm (cayleyUnitary p.2).valᵀ)
      (Ltr.comp ((cayleyFDerivCLM xk.2).comp (ContinuousLinearMap.snd ℝ _ _))) xk :=
    Ltr.hasFDerivAt.comp xk hQ
  have hQD : HasFDerivAt
      (fun p : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
        Matrix.of.symm ((cayleyUnitary p.2).val * Matrix.diagonal p.1)) _ xk :=
    ((matMulBilinCLM N).hasFDerivAt.comp xk hQ).clm_apply hD
  have hQDQ : HasFDerivAt
      (fun p : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
        Matrix.of.symm ((cayleyUnitary p.2).val * Matrix.diagonal p.1 *
          (cayleyUnitary p.2).valᵀ)) _ xk :=
    ((matMulBilinCLM N).hasFDerivAt.comp xk hQD).clm_apply hQt
  have hW1 : HasFDerivAt
      (fun p : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
        Lsym (Matrix.of.symm ((cayleyUnitary p.2).val * Matrix.diagonal p.1 *
          (cayleyUnitary p.2).valᵀ))) _ xk :=
    Lsym.hasFDerivAt.comp xk hQDQ
  have hW1_fun : weylChart 1 = fun p ↦ Lsym (Matrix.of.symm ((cayleyUnitary p.2).val *
      Matrix.diagonal p.1 * (cayleyUnitary p.2).valᵀ)) := by
    funext p
    rw [weylChart_def]
    simp only [one_mul, Lsym, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Equiv.apply_symm_apply]
  rw [hW1_fun]
  convert hW1 using 1
  refine ContinuousLinearMap.ext fun ⟨dx, dk⟩ ↦ ?_
  simp only [weylChartFDeriv_def, one_mul, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    adSymCLM_def, weylDiagCLM_def, cayleyTangentCLM_def, Lsym, Ldiag, Ltr, matMulBilinCLM,
    cayleyFDerivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.apply_symm_apply]
  set dQ := (2 : ℝ) • ((1 - K)⁻¹ * skewOfCoord dk * (1 - K)⁻¹)
  set Ω := (2 : ℝ) • ((1 + K)⁻¹ * skewOfCoord dk * (1 - K)⁻¹)
  have hQΩ : Q.val * Ω = dQ := by
    change cayleyMatrix K * Ω = dQ
    rw [cayleyMatrix_eq_inv_mul hK]
    simp only [Ω, dQ, Matrix.mul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 + K), Matrix.mul_nonsing_inv _ (isUnit_det_one_add_of_skew hK),
      one_mul]
  have hΩ_skew : Ωᵀ = -Ω := by
    have ht_inv_sub : ((1 - K)⁻¹)ᵀ = (1 + K)⁻¹ := by
      have ht : (1 - K)ᵀ = 1 + K := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, hK, sub_neg_eq_add]
      have hu1 := isUnit_det_one_sub_of_skew hK
      have hu2 := isUnit_det_one_add_of_skew hK
      have hmul : (1 + K) * ((1 - K)⁻¹)ᵀ = 1 := by
        rw [← ht, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu1, Matrix.transpose_one]
      calc ((1 - K)⁻¹)ᵀ = (1 + K)⁻¹ * ((1 + K) * ((1 - K)⁻¹)ᵀ) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu2, one_mul]
        _ = (1 + K)⁻¹ := by rw [hmul, Matrix.mul_one]
    have ht_inv_add : ((1 + K)⁻¹)ᵀ = (1 - K)⁻¹ := by
      have ht : (1 + K)ᵀ = 1 - K := by
        rw [Matrix.transpose_add, Matrix.transpose_one, hK, sub_eq_add_neg]
      have hu1 := isUnit_det_one_sub_of_skew hK
      have hu2 := isUnit_det_one_add_of_skew hK
      have hmul : (1 - K) * ((1 + K)⁻¹)ᵀ = 1 := by
        rw [← ht, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu2, Matrix.transpose_one]
      calc ((1 + K)⁻¹)ᵀ = (1 - K)⁻¹ * ((1 - K) * ((1 + K)⁻¹)ᵀ) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu1, one_mul]
        _ = (1 - K)⁻¹ := by rw [hmul, Matrix.mul_one]
    simp only [Ω, Matrix.transpose_smul, Matrix.transpose_mul, ht_inv_sub, ht_inv_add,
      skewOfCoord_transpose, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
  have hmid : realSymOfCoord (dx, fun p ↦ (xk.1 p.val.2 - xk.1 p.val.1) * Ω p.val.1 p.val.2) =
      Matrix.diagonal dx + Ω * Matrix.diagonal xk.1 - Matrix.diagonal xk.1 * Ω := by
    ext i j
    simp only [realSymOfCoord_def, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [hlt.ne, hlt, ↓reduceDIte, ↓reduceIte, zero_add]; ring
    · simp only [↓reduceDIte, ↓reduceIte]; ring
    · simp only [hgt.ne', not_lt.mpr hgt.le, ↓reduceDIte, ↓reduceIte, zero_add]
      have htr : Ω i j = -Ω j i := by
        have := congr_fun (congr_fun hΩ_skew j) i
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
      rw [htr]; ring
  have hmat_eq : Q.val * realSymOfCoord (dx, fun p ↦ (xk.1 p.val.2 -
      xk.1 p.val.1) * Ω p.val.1 p.val.2) *
      Q.valᵀ = (dQ * Matrix.diagonal xk.1 + Q.val * Matrix.diagonal dx) * Q.valᵀ +
        Q.val * Matrix.diagonal xk.1 * dQᵀ := by
    have hdQt : dQᵀ = -Ω * Q.valᵀ := by
      rw [← hQΩ, Matrix.transpose_mul, hΩ_skew, Matrix.neg_mul]
    rw [hmid, hdQt]
    calc Q.val * (Matrix.diagonal dx + Ω * Matrix.diagonal xk.1 - Matrix.diagonal xk.1 * Ω) * Q.valᵀ
        = Q.val * Matrix.diagonal dx * Q.valᵀ + (Q.val * Ω) * Matrix.diagonal xk.1 * Q.valᵀ -
            Q.val * Matrix.diagonal xk.1 * (Ω * Q.valᵀ) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = (dQ * Matrix.diagonal xk.1 + Q.val * Matrix.diagonal dx) * Q.valᵀ +
            Q.val * Matrix.diagonal xk.1 * (-Ω * Q.valᵀ) := by
          rw [hQΩ, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg]; abel
  refine congr_arg symCoordOfReal ?_
  have hof_add : ∀ U V : Fin N → Fin N → ℝ, Matrix.of (U + V) = Matrix.of U + Matrix.of V :=
    fun _ _ ↦ by ext i j; rfl
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, hof_add, Equiv.apply_symm_apply]
  change Q.val * realSymOfCoord (dx, fun p ↦ (xk.1 p.val.2 -
      xk.1 p.val.1) * Ω p.val.1 p.val.2) * Q.valᵀ =
    Q.val * Matrix.diagonal xk.1 * dQᵀ +
      (Q.val * Matrix.diagonal dx + dQ * Matrix.diagonal xk.1) * Q.valᵀ
  rw [add_comm (Q.val * Matrix.diagonal xk.1 * dQᵀ), add_comm (Q.val * Matrix.diagonal dx)]
  exact hmat_eq

/-- Exact factored Jacobian determinant `|(DΨ_U(x, k)).det|` on the Weyl chamber. -/
theorem abs_det_weylChartFDeriv {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    {xk : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)}
    (hx : xk.1 ∈ dysonWeylChamber N) :
    |(weylChartFDeriv U xk).det| =
      |cayleyJacDet xk.2| *
        ∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (xk.1 p.val.2 - xk.1 p.val.1) := by
  rw [weylChartFDeriv_def]
  change |LinearMap.det ((adSymCLM (U * cayleyUnitary xk.2)).toLinearMap.comp
    ((weylDiagCLM xk.1).toLinearMap.comp (cayleyTangentCLM xk.2).toLinearMap))| = _
  rw [LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul]
  change |(adSymCLM (U * cayleyUnitary xk.2)).det| *
    (|(weylDiagCLM xk.1).det| * |(cayleyTangentCLM xk.2).det|) = _
  rw [abs_det_adSymCLM, one_mul, det_weylDiagCLM, ← cayleyJacDet_def, mul_comm]
  congr 1
  refine abs_of_nonneg (Finset.prod_nonneg fun p _ ↦ ?_)
  exact sub_nonneg.mpr ((mem_dysonWeylChamber_iff.mp hx) p.property).le

end ProbabilityTheory
