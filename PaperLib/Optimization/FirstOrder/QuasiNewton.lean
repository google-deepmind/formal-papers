module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Inertia
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Quotient
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank

/-!
# Quasi-Newton BFGS Updates and Powell Damping

Matrix-theoretic foundations for primal and inverse BFGS quasi-Newton Hessian updates and Powell's
$\eta$-damped BFGS safeguard over arbitrary finite index types `ι` (`[Fintype ι]`).

## Main declarations

* **Primal & inverse BFGS**: `Optimization.bfgsUpdate`, `Optimization.bfgsInvUpdate` (`_def`,
  `@[simp, grind =]` `_apply`, `bfgsInvUpdate_eq_add_rankTwo`), symmetry (`isSymm_bfgsUpdate`,
  `isSymm_bfgsInvUpdate`), secant equations (`bfgsUpdate_mulVec`, `bfgsInvUpdate_mulVec`), traces
  (`trace_bfgsUpdate`, `trace_bfgsInvUpdate`), `H`-inner-product Cauchy–Schwarz
  (`sq_dotProduct_mulVec_le_of_posDef`), hereditary positive definiteness (`posDef_bfgsUpdate`,
  `posDef_bfgsInvUpdate`).
* **Inverse duality, Pearson determinant & descent**: `Optimization.inv_bfgsUpdate`,
  `Optimization.bfgsUpdate_mul_bfgsInvUpdate`, `Optimization.bfgsInvUpdate_mul_bfgsUpdate` (via
  `Matrix.inv_add_vecMulVec` / `Matrix.isUnit_add_vecMulVec_iff` from
  `TauCeti.LinearAlgebra.Matrix.SchurComplement`), `Optimization.det_bfgsUpdate_of_isSymm`,
  `Optimization.det_bfgsUpdate`, `Optimization.dotProduct_neg_inv_mulVec_lt_zero`,
  `Optimization.bfgsUpdate_descent`.
* **Powell $\eta$-damped BFGS**: `Optimization.powellDampingTheta`, `Optimization.powellDampedVec`,
  `Optimization.dampedBfgsUpdate`, damping bounds (`powellDampingTheta_nonneg`, `_pos`, `_le_one`,
  `_eq_one_iff`, `_mem_Icc`, `_mem_Ioc`), curvature (`powellDampedVec_dotProduct_eq_of_lt`, `_ge`,
  `_pos`), `posDef_dampedBfgsUpdate`, `inv_dampedBfgsUpdate`,
  `mul_dotProduct_le_dotProduct_dampedBfgsUpdate_mulVec`, `det_dampedBfgsUpdate_ge`, and
  `dampedBfgsUpdate_descent`.
* **Spectral bounds & `Fin 2` witnesses**:
  `Optimization.minEigenvalue_dampedBfgsUpdate_ge_of_unique` (1D),
  `Optimization.exists_undamped_dampedBfgsUpdate_minEigenvalue_lt` ($n \ge 2$),
  `Optimization.exists_finTwo_dampedBfgs_eigenvalue_decay_witness`,
  `Optimization.exists_finTwo_strictly_damped_witness`,
  `Optimization.powellDampingTheta_one_eq_zero_witness`.

## References

* Anugrah Jo Joshy, John T. Hwang, *OpenSQP: A Reconfigurable Open-Source SQP Algorithm in
  Python for Nonlinear Optimization*, arXiv:2512.05392 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace Optimization

private lemma quad_pos {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (H *ᵥ x) := by
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hx

private lemma quad_nonneg {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (H *ᵥ x) := by
  simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg x

/-! ### Primal and Inverse BFGS Updates -/

section BFGS

variable {ι : Type*} [Fintype ι]

/-- Primal **BFGS quasi-Newton update**:
`H⁺ = H - (1 / (d ⬝ᵥ (H *ᵥ d))) • (H *ᵥ d) ⊗ (H *ᵥ d) + (1 / (w ⬝ᵥ d)) • w ⊗ w`. -/
noncomputable def bfgsUpdate (H : Matrix ι ι ℝ) (d w : ι → ℝ) : Matrix ι ι ℝ :=
  H - (1 / (d ⬝ᵥ (H *ᵥ d))) • Matrix.vecMulVec (H *ᵥ d) (H *ᵥ d) +
    (1 / (w ⬝ᵥ d)) • Matrix.vecMulVec w w

/-- Definitional unfolding of `Optimization.bfgsUpdate`. -/
theorem bfgsUpdate_def (H : Matrix ι ι ℝ) (d w : ι → ℝ) :
    bfgsUpdate H d w =
      H - (1 / (d ⬝ᵥ (H *ᵥ d))) • Matrix.vecMulVec (H *ᵥ d) (H *ᵥ d) +
        (1 / (w ⬝ᵥ d)) • Matrix.vecMulVec w w := rfl

@[simp, grind =]
theorem bfgsUpdate_apply (H : Matrix ι ι ℝ) (d w : ι → ℝ) (i j : ι) :
    bfgsUpdate H d w i j =
      H i j - (1 / (d ⬝ᵥ (H *ᵥ d))) * ((H *ᵥ d) i * (H *ᵥ d) j) +
        (1 / (w ⬝ᵥ d)) * (w i * w j) := rfl

/-- Matrix-vector action of `Optimization.bfgsUpdate`. -/
theorem bfgsUpdate_mulVec_eq (H : Matrix ι ι ℝ) (d w v : ι → ℝ) :
    bfgsUpdate H d w *ᵥ v =
      H *ᵥ v - ((H *ᵥ d ⬝ᵥ v) / (d ⬝ᵥ (H *ᵥ d))) • (H *ᵥ d) +
        ((w ⬝ᵥ v) / (w ⬝ᵥ d)) • w := by
  rw [bfgsUpdate_def, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec,
    vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul, smul_smul, smul_smul]
  simp only [one_div, inv_mul_eq_div]

/-- Bilinear form identity for `Optimization.bfgsUpdate`. -/
theorem dotProduct_bfgsUpdate_mulVec (H : Matrix ι ι ℝ) (d w u v : ι → ℝ) :
    u ⬝ᵥ (bfgsUpdate H d w *ᵥ v) =
      u ⬝ᵥ (H *ᵥ v) - ((u ⬝ᵥ (H *ᵥ d)) * (H *ᵥ d ⬝ᵥ v)) / (d ⬝ᵥ (H *ᵥ d)) +
        ((u ⬝ᵥ w) * (w ⬝ᵥ v)) / (w ⬝ᵥ d) := by
  rw [bfgsUpdate_mulVec_eq, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]; ring

/-- Quadratic form identity for `Optimization.bfgsUpdate`. -/
theorem dotProduct_bfgsUpdate_mulVec_self (H : Matrix ι ι ℝ) (d w v : ι → ℝ) :
    v ⬝ᵥ (bfgsUpdate H d w *ᵥ v) =
      v ⬝ᵥ (H *ᵥ v) - (v ⬝ᵥ (H *ᵥ d)) ^ 2 / (d ⬝ᵥ (H *ᵥ d)) + (w ⬝ᵥ v) ^ 2 / (w ⬝ᵥ d) := by
  rw [dotProduct_bfgsUpdate_mulVec, dotProduct_comm (H *ᵥ d) v, dotProduct_comm v w]; ring

/-- Symmetry preservation of `Optimization.bfgsUpdate`. -/
theorem isSymm_bfgsUpdate {H : Matrix ι ι ℝ} (hH : H.IsSymm) (d w : ι → ℝ) :
    (bfgsUpdate H d w).IsSymm :=
  IsSymm.ext fun i j ↦ by simp only [bfgsUpdate_apply, hH.apply]; ring

/-- Hermitian preservation of `Optimization.bfgsUpdate` over `ℝ`. -/
theorem isHermitian_bfgsUpdate {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (d w : ι → ℝ) :
    (bfgsUpdate H d w).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_bfgsUpdate hH.isSymm d w)

/-- **Primal BFGS secant equation**: `bfgsUpdate H d w *ᵥ d = w`. -/
theorem bfgsUpdate_mulVec {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hd : d ⬝ᵥ (H *ᵥ d) ≠ 0) (hwd : w ⬝ᵥ d ≠ 0) : bfgsUpdate H d w *ᵥ d = w := by
  rw [bfgsUpdate_mulVec_eq, dotProduct_comm (H *ᵥ d) d, div_self hd, div_self hwd, one_smul,
    one_smul, sub_self, zero_add]

/-- Exact trace identity for `Optimization.bfgsUpdate`. -/
theorem trace_bfgsUpdate (H : Matrix ι ι ℝ) (d w : ι → ℝ) :
    (bfgsUpdate H d w).trace =
      H.trace - (H *ᵥ d) ⬝ᵥ (H *ᵥ d) / (d ⬝ᵥ (H *ᵥ d)) + (w ⬝ᵥ w) / (w ⬝ᵥ d) := by
  simp only [bfgsUpdate_def, trace_add, trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul,
    one_div, inv_mul_eq_div]

private lemma dotProduct_sub_proj_mulVec {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    {d : ι → ℝ} (hs : d ⬝ᵥ (H *ᵥ d) ≠ 0) (v : ι → ℝ) :
    let t : ℝ := (v ⬝ᵥ (H *ᵥ d)) / (d ⬝ᵥ (H *ᵥ d))
    (v - t • d) ⬝ᵥ (H *ᵥ (v - t • d)) =
      v ⬝ᵥ (H *ᵥ v) - (v ⬝ᵥ (H *ᵥ d)) ^ 2 / (d ⬝ᵥ (H *ᵥ d)) := by
  intro t
  have hsym : d ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ d) := by
    rw [dotProduct_comm, ← hH.dotProduct_mulVec_comm, dotProduct_comm]
  rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, hsym]
  dsimp only [t]; field_simp [hs]; ring

/-- **Cauchy–Schwarz inequality** in the `H`-inner product of a positive definite matrix `H`. -/
theorem sq_dotProduct_mulVec_le_of_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef) (v d : ι → ℝ) :
    (v ⬝ᵥ (H *ᵥ d)) ^ 2 ≤ (v ⬝ᵥ (H *ᵥ v)) * (d ⬝ᵥ (H *ᵥ d)) := by
  by_cases hd : d = 0
  · simp [hd]
  · have hs := quad_pos hH hd
    let t : ℝ := (v ⬝ᵥ (H *ᵥ d)) / (d ⬝ᵥ (H *ᵥ d))
    have hnn := quad_nonneg hH.posSemidef (v - t • d)
    rw [dotProduct_sub_proj_mulVec hH.isHermitian.isSymm hs.ne'] at hnn
    exact (div_le_iff₀ hs).mp (sub_nonneg.mp hnn)

/-- **Hereditary positive definiteness of the primal BFGS update**. -/
theorem posDef_bfgsUpdate {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hH : H.PosDef) (hd : d ≠ 0) (hwd : 0 < w ⬝ᵥ d) : (bfgsUpdate H d w).PosDef := by
  have hs := quad_pos hH hd
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_bfgsUpdate hH.isHermitian d w) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_bfgsUpdate_mulVec_self,
    ← dotProduct_sub_proj_mulVec hH.isHermitian.isSymm hs.ne' v]
  set t : ℝ := (v ⬝ᵥ (H *ᵥ d)) / (d ⬝ᵥ (H *ᵥ d)); set u : ι → ℝ := v - t • d
  have h1 := quad_nonneg hH.posSemidef u
  have h2 : 0 ≤ (w ⬝ᵥ v) ^ 2 / (w ⬝ᵥ d) := div_nonneg (sq_nonneg _) hwd.le
  by_cases hu : u = 0
  · have hvt : v = t • d := sub_eq_zero.mp hu
    have ht : t ≠ 0 := fun ht0 ↦ hv (by simp [hvt, ht0])
    have hwv : w ⬝ᵥ v ≠ 0 := by rw [hvt, dotProduct_smul, smul_eq_mul]; exact mul_ne_zero ht hwd.ne'
    linarith [div_pos (sq_pos_of_ne_zero hwv) hwd]
  · linarith [quad_pos hH hu]

section InvBFGS

variable [DecidableEq ι]

/-- Inverse **BFGS quasi-Newton update**:
`B⁺ = (1 - ρ d wᵀ) B (1 - ρ w dᵀ) + ρ d dᵀ` with `ρ = 1 / (w ⬝ᵥ d)`. -/
noncomputable def bfgsInvUpdate (B : Matrix ι ι ℝ) (d w : ι → ℝ) : Matrix ι ι ℝ :=
  (1 - (1 / (w ⬝ᵥ d)) • Matrix.vecMulVec d w) * B *
    (1 - (1 / (w ⬝ᵥ d)) • Matrix.vecMulVec w d) + (1 / (w ⬝ᵥ d)) • Matrix.vecMulVec d d

/-- Definitional unfolding of `Optimization.bfgsInvUpdate`. -/
theorem bfgsInvUpdate_def (B : Matrix ι ι ℝ) (d w : ι → ℝ) :
    bfgsInvUpdate B d w =
      (1 - (1 / (w ⬝ᵥ d)) • Matrix.vecMulVec d w) * B *
        (1 - (1 / (w ⬝ᵥ d)) • Matrix.vecMulVec w d) + (1 / (w ⬝ᵥ d)) • Matrix.vecMulVec d d := rfl

/-- Expanded rank-two form of `Optimization.bfgsInvUpdate`. -/
theorem bfgsInvUpdate_eq_add_rankTwo (B : Matrix ι ι ℝ) (d w : ι → ℝ) :
    bfgsInvUpdate B d w =
      B - (1 / (w ⬝ᵥ d)) • Matrix.vecMulVec d (w ᵥ* B) -
        (1 / (w ⬝ᵥ d)) • Matrix.vecMulVec (B *ᵥ w) d +
        ((1 / (w ⬝ᵥ d)) * (1 + (1 / (w ⬝ᵥ d)) * (w ⬝ᵥ (B *ᵥ w)))) • Matrix.vecMulVec d d := by
  rw [bfgsInvUpdate_def]; set ρ : ℝ := 1 / (w ⬝ᵥ d)
  have h1 : (1 - ρ • Matrix.vecMulVec d w) * B = B - ρ • Matrix.vecMulVec d (w ᵥ* B) := by
    rw [sub_mul, Matrix.one_mul, smul_mul_assoc, vecMulVec_mul]
  have h2 : Matrix.vecMulVec d (w ᵥ* B) * Matrix.vecMulVec w d =
      (w ⬝ᵥ (B *ᵥ w)) • Matrix.vecMulVec d d := by
    rw [vecMulVec_mul_vecMulVec, dotProduct_mulVec]
    ext i j; simp [Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc, mul_comm]
  rw [h1, mul_sub, Matrix.mul_one, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    mul_vecMulVec, h2]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem bfgsInvUpdate_apply (B : Matrix ι ι ℝ) (d w : ι → ℝ) (i j : ι) :
    bfgsInvUpdate B d w i j =
      B i j - (1 / (w ⬝ᵥ d)) * (d i * (w ᵥ* B) j) - (1 / (w ⬝ᵥ d)) * ((B *ᵥ w) i * d j) +
        (1 / (w ⬝ᵥ d)) * (1 + (1 / (w ⬝ᵥ d)) * (w ⬝ᵥ (B *ᵥ w))) * (d i * d j) := by
  rw [bfgsInvUpdate_eq_add_rankTwo]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- Symmetry preservation of `Optimization.bfgsInvUpdate`. -/
theorem isSymm_bfgsInvUpdate {B : Matrix ι ι ℝ} (hB : B.IsSymm) (d w : ι → ℝ) :
    (bfgsInvUpdate B d w).IsSymm := by
  rw [IsSymm, bfgsInvUpdate_def]
  simp only [transpose_add, transpose_mul, transpose_sub, transpose_one, transpose_smul,
    transpose_vecMulVec, hB.eq, Matrix.mul_assoc]

/-- Hermitian preservation of `Optimization.bfgsInvUpdate` over `ℝ`. -/
theorem isHermitian_bfgsInvUpdate {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (d w : ι → ℝ) :
    (bfgsInvUpdate B d w).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_bfgsInvUpdate hB.isSymm d w)

/-- **Inverse BFGS secant equation**: `bfgsInvUpdate B d w *ᵥ w = d` when `w ⬝ᵥ d ≠ 0`. -/
theorem bfgsInvUpdate_mulVec (B : Matrix ι ι ℝ) {d w : ι → ℝ} (hwd : w ⬝ᵥ d ≠ 0) :
    bfgsInvUpdate B d w *ᵥ w = d := by
  rw [bfgsInvUpdate_def]; set ρ : ℝ := 1 / (w ⬝ᵥ d)
  have hkill : (1 - ρ • Matrix.vecMulVec w d) *ᵥ w = 0 := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
      dotProduct_comm d w]
    simp only [ρ, one_div, inv_mul_cancel₀ hwd, one_smul, sub_self]
  rw [add_mulVec, ← mulVec_mulVec, hkill, mulVec_zero, zero_add, smul_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, smul_smul, dotProduct_comm d w]
  simp only [ρ, one_div, inv_mul_cancel₀ hwd, one_smul]

/-- Quadratic form decomposition `uᵀ B⁺ u = zᵀ B z + (dᵀ u)² / (wᵀ d)`. -/
theorem dotProduct_bfgsInvUpdate_mulVec_self (B : Matrix ι ι ℝ) (d w u : ι → ℝ) :
    let z : ι → ℝ := u - ((d ⬝ᵥ u) / (w ⬝ᵥ d)) • w
    u ⬝ᵥ (bfgsInvUpdate B d w *ᵥ u) = z ⬝ᵥ (B *ᵥ z) + (d ⬝ᵥ u) ^ 2 / (w ⬝ᵥ d) := by
  intro z; rw [bfgsInvUpdate_def]; set ρ : ℝ := 1 / (w ⬝ᵥ d)
  have hz : (1 - ρ • Matrix.vecMulVec w d) *ᵥ u = z := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    simp only [ρ, z, one_div, inv_mul_eq_div]
  have htr : (1 - ρ • Matrix.vecMulVec d w)ᵀ = 1 - ρ • Matrix.vecMulVec w d := by
    simp [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hz, dotProduct_mulVec,
    ← mulVec_transpose, htr, hz, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    dotProduct_smul, smul_eq_mul, dotProduct_comm u d]
  simp only [ρ, one_div]; ring

/-- **Hereditary positive definiteness of the inverse BFGS update**. -/
theorem posDef_bfgsInvUpdate {B : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hB : B.PosDef) (hwd : 0 < w ⬝ᵥ d) : (bfgsInvUpdate B d w).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_bfgsInvUpdate hB.isHermitian d w)
    fun u hu ↦ ?_
  rw [star_trivial, dotProduct_bfgsInvUpdate_mulVec_self]
  set z : ι → ℝ := u - ((d ⬝ᵥ u) / (w ⬝ᵥ d)) • w
  have h1 := quad_nonneg hB.posSemidef z
  have h2 : 0 ≤ (d ⬝ᵥ u) ^ 2 / (w ⬝ᵥ d) := div_nonneg (sq_nonneg _) hwd.le
  by_cases hdu : d ⬝ᵥ u = 0
  · have hzu : z = u := by simp [z, hdu]
    linarith [hzu ▸ quad_pos hB hu]
  · linarith [div_pos (sq_pos_of_ne_zero hdu) hwd]

/-- Exact trace identity for `Optimization.bfgsInvUpdate` when `B` is symmetric. -/
theorem trace_bfgsInvUpdate {B : Matrix ι ι ℝ} (hB : B.IsSymm) (d w : ι → ℝ) :
    (bfgsInvUpdate B d w).trace =
      B.trace - 2 * (d ⬝ᵥ (B *ᵥ w)) / (w ⬝ᵥ d) +
        (1 / (w ⬝ᵥ d)) * (1 + (w ⬝ᵥ (B *ᵥ w)) / (w ⬝ᵥ d)) * (d ⬝ᵥ d) := by
  rw [bfgsInvUpdate_eq_add_rankTwo, show w ᵥ* B = B *ᵥ w by rw [← mulVec_transpose, hB.eq]]
  simp only [trace_add, trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul,
    dotProduct_comm (B *ᵥ w) d]; ring

end InvBFGS

end BFGS

/-! ### Sherman–Morrison–Woodbury Inverse Duality, Pearson Determinant, and Descent -/

section ShermanMorrisonAndDeterminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sherman–Morrison–Woodbury BFGS inverse duality**: `(bfgsUpdate H d w)⁻¹` equals
`bfgsInvUpdate H⁻¹ d w` for positive definite `H`, `d ≠ 0`, and `0 < w ⬝ᵥ d`, proved via two
rank-one applications of `Matrix.inv_add_vecMulVec` and `Matrix.isUnit_add_vecMulVec_iff` from
`TauCeti.LinearAlgebra.Matrix.SchurComplement`. -/
theorem inv_bfgsUpdate {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hH : H.PosDef) (hd : d ≠ 0) (hwd : 0 < w ⬝ᵥ d) :
    (bfgsUpdate H d w)⁻¹ = bfgsInvUpdate H⁻¹ d w := by
  set B : Matrix ι ι ℝ := H⁻¹; set y : ι → ℝ := H *ᵥ d
  set s : ℝ := d ⬝ᵥ y; set γ : ℝ := w ⬝ᵥ d; set ρ : ℝ := 1 / γ
  have hs : 0 < s := quad_pos hH hd
  have hH_det_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hH_unit : IsUnit H := (isUnit_iff_isUnit_det H).mpr hH_det_unit
  have hB_symm : B.IsSymm := hH.inv.isHermitian.isSymm
  have hBy : B *ᵥ y = d := by
    change B *ᵥ (H *ᵥ d) = d; rw [mulVec_mulVec, nonsing_inv_mul H hH_det_unit, one_mulVec]
  have hyB : y ᵥ* B = d := by rw [← mulVec_transpose, hB_symm.eq, hBy]
  have hwB : w ᵥ* B = B *ᵥ w := by rw [← mulVec_transpose, hB_symm.eq]
  -- Step 1: Invert `M₁ = H + vecMulVec (ρ • w) w` via `Matrix.inv_add_vecMulVec`.
  set M₁ : Matrix ι ι ℝ := H + Matrix.vecMulVec (ρ • w) w
  set δ₁ : ℝ := 1 + w ⬝ᵥ (B *ᵥ (ρ • w))
  have hδ₁_eq : δ₁ = 1 + ρ * (w ⬝ᵥ (B *ᵥ w)) := by
    simp only [δ₁, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hδ₁_pos : 0 < δ₁ := by
    rw [hδ₁_eq]; linarith [mul_nonneg (one_div_pos.mpr hwd).le (quad_nonneg hH.inv.posSemidef w)]
  have hδ₁_unit : IsUnit δ₁ := isUnit_iff_ne_zero.mpr hδ₁_pos.ne'
  have hM₁_unit : IsUnit M₁ := (Matrix.isUnit_add_vecMulVec_iff H hH_unit (ρ • w) w).mpr hδ₁_unit
  have hM₁_inv : M₁⁻¹ = B - (ρ / δ₁) • Matrix.vecMulVec (B *ᵥ w) (B *ᵥ w) := by
    have hsm := Matrix.inv_add_vecMulVec H hH_unit (ρ • w) w hδ₁_unit
    change M₁⁻¹ = B - Ring.inverse δ₁ • Matrix.vecMulVec (B *ᵥ (ρ • w)) (w ᵥ* B) at hsm
    rw [hsm, Ring.inverse_eq_inv', mulVec_smul, hwB, smul_vecMulVec, smul_smul, inv_mul_eq_div]
  have hM₁_inv_symm : M₁⁻¹.IsSymm := hM₁_inv ▸ IsSymm.ext fun i j ↦ by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hB_symm.apply,
      smul_eq_mul]; ring
  have hBw_dot_y : (B *ᵥ w) ⬝ᵥ y = γ := by
    rw [dotProduct_comm, dotProduct_mulVec, hyB, dotProduct_comm]
  have hM₁_inv_y : M₁⁻¹ *ᵥ y = d - (1 / δ₁) • (B *ᵥ w) := by
    rw [hM₁_inv, sub_mulVec, hBy, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
      hBw_dot_y, show ρ / δ₁ * γ = 1 / δ₁ by simp only [ρ]; field_simp [hwd.ne', hδ₁_pos.ne']]
  have hy_M₁_inv : y ᵥ* M₁⁻¹ = d - (1 / δ₁) • (B *ᵥ w) := by
    rw [← mulVec_transpose, hM₁_inv_symm.eq, hM₁_inv_y]
  -- Step 2: Invert `bfgsUpdate H d w = M₁ + vecMulVec (-(1 / s) • y) y`.
  have hsplit : bfgsUpdate H d w = M₁ + Matrix.vecMulVec (-(1 / s) • y) y := by
    ext i j; simp only [bfgsUpdate_apply, M₁, Matrix.add_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, ρ, s, γ, y]; ring
  set δ₂ : ℝ := 1 + y ⬝ᵥ (M₁⁻¹ *ᵥ (-(1 / s) • y))
  have hδ₂_eq : δ₂ = γ / (s * δ₁) := by
    dsimp only [δ₂]
    rw [mulVec_smul, hM₁_inv_y, dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, dotProduct_comm y d, dotProduct_comm y (B *ᵥ w), hBw_dot_y]
    field_simp [hs.ne', hδ₁_pos.ne']; ring
  have hδ₂_unit : IsUnit δ₂ :=
    isUnit_iff_ne_zero.mpr (by rw [hδ₂_eq]; exact (div_pos hwd (mul_pos hs hδ₁_pos)).ne')
  have hstep2 := Matrix.inv_add_vecMulVec M₁ hM₁_unit (-(1 / s) • y) y hδ₂_unit
  rw [hsplit, hstep2, show 1 + y ⬝ᵥ (M₁⁻¹ *ᵥ (-(1 / s) • y)) = δ₂ from rfl,
    Ring.inverse_eq_inv', hδ₂_eq, mulVec_smul, hM₁_inv_y, hy_M₁_inv, hM₁_inv,
    bfgsInvUpdate_eq_add_rankTwo, hwB]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [show 1 + 1 / (w ⬝ᵥ d) * (w ⬝ᵥ (B *ᵥ w)) = δ₁ from hδ₁_eq.symm]
  have hs' : d ⬝ᵥ y ≠ 0 := hs.ne'
  have hγ' : w ⬝ᵥ d ≠ 0 := hwd.ne'
  dsimp only [ρ, γ, s]; field_simp [hs', hγ', hδ₁_pos.ne']; ring

/-- Right-inverse duality identity `bfgsUpdate H d w * bfgsInvUpdate H⁻¹ d w = 1`. -/
theorem bfgsUpdate_mul_bfgsInvUpdate {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hH : H.PosDef) (hd : d ≠ 0) (hwd : 0 < w ⬝ᵥ d) :
    bfgsUpdate H d w * bfgsInvUpdate H⁻¹ d w = 1 := by
  rw [← inv_bfgsUpdate hH hd hwd]
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDef_bfgsUpdate hH hd hwd).det_pos.ne')

/-- Left-inverse duality identity `bfgsInvUpdate H⁻¹ d w * bfgsUpdate H d w = 1`. -/
theorem bfgsInvUpdate_mul_bfgsUpdate {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hH : H.PosDef) (hd : d ≠ 0) (hwd : 0 < w ⬝ᵥ d) :
    bfgsInvUpdate H⁻¹ d w * bfgsUpdate H d w = 1 := by
  rw [← inv_bfgsUpdate hH hd hwd]
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_bfgsUpdate hH hd hwd).det_pos.ne')

/-- **Pearson's determinant formula** for general invertible symmetric matrices `H`:
`det (bfgsUpdate H d w) = ((w ⬝ᵥ d) / (d ⬝ᵥ (H *ᵥ d))) * H.det`. -/
theorem det_bfgsUpdate_of_isSymm {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hH_sym : H.IsSymm) (hH_det : H.det ≠ 0)
    (hs : d ⬝ᵥ (H *ᵥ d) ≠ 0) (hwd : w ⬝ᵥ d ≠ 0) :
    (bfgsUpdate H d w).det = ((w ⬝ᵥ d) / (d ⬝ᵥ (H *ᵥ d))) * H.det := by
  set y : ι → ℝ := H *ᵥ d; set s : ℝ := d ⬝ᵥ y; set γ : ℝ := w ⬝ᵥ d
  have hU : IsUnit H.det := isUnit_iff_ne_zero.mpr hH_det
  let U : Matrix ι (Fin 2) ℝ := Matrix.of fun i ↦ ![-(1 / s) * y i, (1 / γ) * w i]
  let V : Matrix (Fin 2) ι ℝ := Matrix.of ![y, w]
  have hUV : U * V = -(1 / s) • Matrix.vecMulVec y y + (1 / γ) • Matrix.vecMulVec w w := by
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, U, V, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]; ring
  have hdecomp : bfgsUpdate H d w = H * (1 + (H⁻¹ * U) * V) := by
    rw [bfgsUpdate_def, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv H hU, Matrix.one_mul, hUV, sub_eq_add_neg, neg_smul, add_assoc]
  have hBy : H⁻¹ *ᵥ y = d := by
    change H⁻¹ *ᵥ (H *ᵥ d) = d; rw [mulVec_mulVec, nonsing_inv_mul H hU, one_mulVec]
  have hy_B_w : y ⬝ᵥ (H⁻¹ *ᵥ w) = γ := by
    have hHinv_sym : H⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hH_sym.eq]
    rw [dotProduct_mulVec, ← mulVec_transpose, hHinv_sym.eq, hBy, dotProduct_comm]
  have hcol0 : ∀ i, (H⁻¹ * U) i 0 = -(1 / s) * d i := fun i ↦ by
    rw [show (H⁻¹ * U) i 0 = (H⁻¹ *ᵥ (-(1 / s) • y)) i by simp [Matrix.mul_apply, mulVec,
      dotProduct, U], mulVec_smul, hBy, Pi.smul_apply, smul_eq_mul]
  have hcol1 : ∀ i, (H⁻¹ * U) i 1 = (1 / γ) * (H⁻¹ *ᵥ w) i := fun i ↦ by
    rw [show (H⁻¹ * U) i 1 = (H⁻¹ *ᵥ ((1 / γ) • w)) i by simp [Matrix.mul_apply, mulVec,
      dotProduct, U], mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hdot : ∀ (a b : ι → ℝ) (c : ℝ), ∑ i, a i * (c * b i) = c * (a ⬝ᵥ b) := fun a b c ↦ by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h00 : (V * (H⁻¹ * U)) 0 0 = -1 := by
    simp only [Matrix.mul_apply, V, Matrix.of_apply, Matrix.cons_val_zero, hcol0, hdot]
    rw [dotProduct_comm y d]; change -(1 / s) * s = -1; field_simp [hs]
  have h01 : (V * (H⁻¹ * U)) 0 1 = 1 := by
    simp only [Matrix.mul_apply, V, Matrix.of_apply, Matrix.cons_val_zero, hcol1, hdot, hy_B_w]
    field_simp [hwd]
  have h10 : (V * (H⁻¹ * U)) 1 0 = -(γ / s) := by
    simp only [Matrix.mul_apply, V, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      hcol0, hdot]; ring
  rw [hdecomp, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  have h1_01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h1_10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  simp only [Matrix.add_apply, Matrix.one_apply_eq, h1_01, h1_10, h00, h01, h10]; ring

/-- **Pearson's determinant formula** for positive definite `H`. -/
theorem det_bfgsUpdate {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hH : H.PosDef) (hd : d ≠ 0) (hwd : w ⬝ᵥ d ≠ 0) :
    (bfgsUpdate H d w).det = ((w ⬝ᵥ d) / (d ⬝ᵥ (H *ᵥ d))) * H.det :=
  det_bfgsUpdate_of_isSymm hH.isHermitian.isSymm hH.det_pos.ne' (quad_pos hH hd).ne' hwd

/-- **Quasi-Newton descent direction**: for positive definite `H` and `g ≠ 0`,
`g ⬝ᵥ (-(H⁻¹ *ᵥ g)) < 0`. -/
theorem dotProduct_neg_inv_mulVec_lt_zero {H : Matrix ι ι ℝ} {g : ι → ℝ}
    (hH : H.PosDef) (hg : g ≠ 0) : g ⬝ᵥ (-(H⁻¹ *ᵥ g)) < 0 := by
  rw [dotProduct_neg]; linarith [quad_pos hH.inv hg]

/-- Strict descent property of the BFGS search direction `-((bfgsUpdate H d w)⁻¹ *ᵥ g)`. -/
theorem bfgsUpdate_descent {H : Matrix ι ι ℝ} {d w g : ι → ℝ}
    (hH : H.PosDef) (hd : d ≠ 0) (hwd : 0 < w ⬝ᵥ d) (hg : g ≠ 0) :
    g ⬝ᵥ (-((bfgsUpdate H d w)⁻¹ *ᵥ g)) < 0 :=
  dotProduct_neg_inv_mulVec_lt_zero (posDef_bfgsUpdate hH hd hwd) hg

end ShermanMorrisonAndDeterminant

/-! ### Powell `η`-Damped BFGS -/

section PowellDamping

variable {ι : Type*} [Fintype ι]

/-- Powell's damping scalar `θ ∈ [0, 1]` for threshold `η : ℝ`, Hessian approximation `H`,
step `d`, and gradient difference `w`. -/
noncomputable def powellDampingTheta (η : ℝ) (H : Matrix ι ι ℝ) (d w : ι → ℝ) : ℝ :=
  if η * (d ⬝ᵥ (H *ᵥ d)) ≤ w ⬝ᵥ d then 1
  else ((1 - η) * (d ⬝ᵥ (H *ᵥ d))) / (d ⬝ᵥ (H *ᵥ d) - w ⬝ᵥ d)

/-- Definitional unfolding of `Optimization.powellDampingTheta`. -/
theorem powellDampingTheta_def (η : ℝ) (H : Matrix ι ι ℝ) (d w : ι → ℝ) :
    powellDampingTheta η H d w =
      if η * (d ⬝ᵥ (H *ᵥ d)) ≤ w ⬝ᵥ d then 1
      else ((1 - η) * (d ⬝ᵥ (H *ᵥ d))) / (d ⬝ᵥ (H *ᵥ d) - w ⬝ᵥ d) := rfl

/-- Powell's damped gradient-difference vector `r = θ • w + (1 - θ) • (H *ᵥ d)`. -/
noncomputable def powellDampedVec (η : ℝ) (H : Matrix ι ι ℝ) (d w : ι → ℝ) : ι → ℝ :=
  powellDampingTheta η H d w • w + (1 - powellDampingTheta η H d w) • (H *ᵥ d)

/-- Definitional unfolding of `Optimization.powellDampedVec`. -/
theorem powellDampedVec_def (η : ℝ) (H : Matrix ι ι ℝ) (d w : ι → ℝ) :
    powellDampedVec η H d w =
      powellDampingTheta η H d w • w + (1 - powellDampingTheta η H d w) • (H *ᵥ d) := rfl

@[simp, grind =]
theorem powellDampedVec_apply (η : ℝ) (H : Matrix ι ι ℝ) (d w : ι → ℝ) (i : ι) :
    powellDampedVec η H d w i =
      powellDampingTheta η H d w * w i + (1 - powellDampingTheta η H d w) * (H *ᵥ d) i := rfl

/-- Powell's `η`-**damped BFGS update** `bfgsUpdate H d (powellDampedVec η H d w)`. -/
noncomputable def dampedBfgsUpdate (η : ℝ) (H : Matrix ι ι ℝ) (d w : ι → ℝ) : Matrix ι ι ℝ :=
  bfgsUpdate H d (powellDampedVec η H d w)

/-- Definitional unfolding of `Optimization.dampedBfgsUpdate`. -/
theorem dampedBfgsUpdate_def (η : ℝ) (H : Matrix ι ι ℝ) (d w : ι → ℝ) :
    dampedBfgsUpdate η H d w = bfgsUpdate H d (powellDampedVec η H d w) := rfl

section Bounds

variable {η : ℝ} {H : Matrix ι ι ℝ}

/-- Undamped branch of `Optimization.powellDampingTheta`. -/
theorem powellDampingTheta_of_le {d w : ι → ℝ} (h : η * (d ⬝ᵥ (H *ᵥ d)) ≤ w ⬝ᵥ d) :
    powellDampingTheta η H d w = 1 := by simp only [powellDampingTheta_def, h, ↓reduceIte]

/-- Strictly damped branch of `Optimization.powellDampingTheta`. -/
theorem powellDampingTheta_of_lt {d w : ι → ℝ} (h : w ⬝ᵥ d < η * (d ⬝ᵥ (H *ᵥ d))) :
    powellDampingTheta η H d w = ((1 - η) * (d ⬝ᵥ (H *ᵥ d))) / (d ⬝ᵥ (H *ᵥ d) - w ⬝ᵥ d) := by
  simp only [powellDampingTheta_def, not_le.mpr h, ↓reduceIte]

/-- Nonnegativity of `Optimization.powellDampingTheta` for `H.PosSemidef` and `η ≤ 1`. -/
theorem powellDampingTheta_nonneg (hH : H.PosSemidef) (hη1 : η ≤ 1) (d w : ι → ℝ) :
    0 ≤ powellDampingTheta η H d w := by
  have hs := quad_nonneg hH d
  by_cases h : η * (d ⬝ᵥ (H *ᵥ d)) ≤ w ⬝ᵥ d
  · rw [powellDampingTheta_of_le h]; exact zero_le_one
  · push Not at h; rw [powellDampingTheta_of_lt h]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hη1) hs) (by nlinarith)

/-- Strict positivity of `Optimization.powellDampingTheta` for `H.PosDef`, `d ≠ 0`, `η < 1`. -/
theorem powellDampingTheta_pos (hH : H.PosDef) (hη1 : η < 1) {d : ι → ℝ} (hd : d ≠ 0)
    (w : ι → ℝ) : 0 < powellDampingTheta η H d w := by
  have hs := quad_pos hH hd
  by_cases h : η * (d ⬝ᵥ (H *ᵥ d)) ≤ w ⬝ᵥ d
  · rw [powellDampingTheta_of_le h]; exact zero_lt_one
  · push Not at h; rw [powellDampingTheta_of_lt h]
    exact div_pos (mul_pos (sub_pos.mpr hη1) hs) (by nlinarith)

/-- Strict upper bound `powellDampingTheta η H d w < 1` on the damped branch. -/
theorem powellDampingTheta_lt_one_of_lt (hH : H.PosSemidef) (hη1 : η ≤ 1) {d w : ι → ℝ}
    (h : w ⬝ᵥ d < η * (d ⬝ᵥ (H *ᵥ d))) : powellDampingTheta η H d w < 1 := by
  have hs := quad_nonneg hH d; rw [powellDampingTheta_of_lt h, div_lt_one (by nlinarith)]; linarith

/-- Upper bound `powellDampingTheta η H d w ≤ 1` for `H.PosSemidef` and `η ≤ 1`. -/
theorem powellDampingTheta_le_one (hH : H.PosSemidef) (hη1 : η ≤ 1) (d w : ι → ℝ) :
    powellDampingTheta η H d w ≤ 1 := by
  by_cases h : η * (d ⬝ᵥ (H *ᵥ d)) ≤ w ⬝ᵥ d
  · rw [powellDampingTheta_of_le h]
  · exact (powellDampingTheta_lt_one_of_lt hH hη1 (not_le.mp h)).le

/-- Exact characterization of the undamped regime `powellDampingTheta η H d w = 1`. -/
theorem powellDampingTheta_eq_one_iff (hH : H.PosSemidef) (hη1 : η ≤ 1) (d w : ι → ℝ) :
    powellDampingTheta η H d w = 1 ↔ η * (d ⬝ᵥ (H *ᵥ d)) ≤ w ⬝ᵥ d :=
  ⟨fun heq ↦ by
    by_contra hlt; exact (powellDampingTheta_lt_one_of_lt hH hη1 (not_le.mp hlt)).ne heq,
   powellDampingTheta_of_le⟩

/-- Interval membership `powellDampingTheta η H d w ∈ [0, 1]`. -/
theorem powellDampingTheta_mem_Icc (hH : H.PosSemidef) (hη1 : η ≤ 1) (d w : ι → ℝ) :
    powellDampingTheta η H d w ∈ Set.Icc 0 1 :=
  ⟨powellDampingTheta_nonneg hH hη1 d w, powellDampingTheta_le_one hH hη1 d w⟩

/-- Half-open interval membership `powellDampingTheta η H d w ∈ (0, 1]`. -/
theorem powellDampingTheta_mem_Ioc (hH : H.PosDef) (hη1 : η < 1) {d : ι → ℝ} (hd : d ≠ 0)
    (w : ι → ℝ) : powellDampingTheta η H d w ∈ Set.Ioc 0 1 :=
  ⟨powellDampingTheta_pos hH hη1 hd w, powellDampingTheta_le_one hH.posSemidef hη1.le d w⟩

/-- On the undamped branch, `powellDampedVec η H d w = w`. -/
theorem powellDampedVec_of_le {d w : ι → ℝ} (h : η * (d ⬝ᵥ (H *ᵥ d)) ≤ w ⬝ᵥ d) :
    powellDampedVec η H d w = w := by
  rw [powellDampedVec_def, powellDampingTheta_of_le h, one_smul, sub_self, zero_smul, add_zero]

/-- Exact curvature identity on the strictly damped branch. -/
theorem powellDampedVec_dotProduct_eq_of_lt (hH : H.PosSemidef) (hη1 : η ≤ 1) {d w : ι → ℝ}
    (h : w ⬝ᵥ d < η * (d ⬝ᵥ (H *ᵥ d))) :
    powellDampedVec η H d w ⬝ᵥ d = η * (d ⬝ᵥ (H *ᵥ d)) := by
  have hs := quad_nonneg hH d; have hden : d ⬝ᵥ (H *ᵥ d) - w ⬝ᵥ d ≠ 0 := by nlinarith
  rw [powellDampedVec_def, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, dotProduct_comm (H *ᵥ d) d, powellDampingTheta_of_lt h]
  field_simp [hden]; ring

/-- **Powell curvature lower bound**: `η * (d ⬝ᵥ (H *ᵥ d)) ≤ powellDampedVec η H d w ⬝ᵥ d`. -/
theorem powellDampedVec_dotProduct_ge (hH : H.PosSemidef) (hη1 : η ≤ 1) (d w : ι → ℝ) :
    η * (d ⬝ᵥ (H *ᵥ d)) ≤ powellDampedVec η H d w ⬝ᵥ d := by
  by_cases h : η * (d ⬝ᵥ (H *ᵥ d)) ≤ w ⬝ᵥ d
  · rw [powellDampedVec_of_le h]; exact h
  · rw [powellDampedVec_dotProduct_eq_of_lt hH hη1 (not_le.mp h)]

/-- Strict positivity of the damped curvature `powellDampedVec η H d w ⬝ᵥ d`. -/
theorem powellDampedVec_dotProduct_pos (hH : H.PosDef) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ι → ℝ} (hd : d ≠ 0) (w : ι → ℝ) : 0 < powellDampedVec η H d w ⬝ᵥ d :=
  lt_of_lt_of_le (mul_pos hη0 (quad_pos hH hd))
    (powellDampedVec_dotProduct_ge hH.posSemidef hη1 d w)

/-- On the undamped branch, `dampedBfgsUpdate` coincides with `bfgsUpdate H d w`. -/
theorem dampedBfgsUpdate_of_le {d w : ι → ℝ} (h : η * (d ⬝ᵥ (H *ᵥ d)) ≤ w ⬝ᵥ d) :
    dampedBfgsUpdate η H d w = bfgsUpdate H d w := by
  rw [dampedBfgsUpdate_def, powellDampedVec_of_le h]

/-- Symmetry preservation of `Optimization.dampedBfgsUpdate`. -/
theorem isSymm_dampedBfgsUpdate (η : ℝ) (hH : H.IsSymm) (d w : ι → ℝ) :
    (dampedBfgsUpdate η H d w).IsSymm := isSymm_bfgsUpdate hH d (powellDampedVec η H d w)

/-- Hermitian preservation of `Optimization.dampedBfgsUpdate` over `ℝ`. -/
theorem isHermitian_dampedBfgsUpdate (η : ℝ) (hH : H.IsHermitian) (d w : ι → ℝ) :
    (dampedBfgsUpdate η H d w).IsHermitian := isHermitian_bfgsUpdate hH d (powellDampedVec η H d w)

/-- Secant equation for Powell's damped BFGS update. -/
theorem dampedBfgsUpdate_mulVec (hH : H.PosDef) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ι → ℝ} (hd : d ≠ 0) (w : ι → ℝ) :
    dampedBfgsUpdate η H d w *ᵥ d = powellDampedVec η H d w :=
  bfgsUpdate_mulVec (quad_pos hH hd).ne' (powellDampedVec_dotProduct_pos hH hη0 hη1 hd w).ne'

/-- **Hereditary positive definiteness of Powell's `η`-damped BFGS update**. -/
theorem posDef_dampedBfgsUpdate (hH : H.PosDef) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ι → ℝ} (hd : d ≠ 0) (w : ι → ℝ) : (dampedBfgsUpdate η H d w).PosDef :=
  posDef_bfgsUpdate hH hd (powellDampedVec_dotProduct_pos hH hη0 hη1 hd w)

/-- Directional curvature lower bound along `d`. -/
theorem mul_dotProduct_le_dotProduct_dampedBfgsUpdate_mulVec (hH : H.PosDef) (hη0 : 0 < η)
    (hη1 : η ≤ 1) {d : ι → ℝ} (hd : d ≠ 0) (w : ι → ℝ) :
    η * (d ⬝ᵥ (H *ᵥ d)) ≤ d ⬝ᵥ (dampedBfgsUpdate η H d w *ᵥ d) := by
  rw [dampedBfgsUpdate_mulVec hH hη0 hη1 hd w, dotProduct_comm d (powellDampedVec η H d w)]
  exact powellDampedVec_dotProduct_ge hH.posSemidef hη1 d w

section DecidableEq

variable [DecidableEq ι]

/-- Inverse update formula for Powell's `η`-damped BFGS update. -/
theorem inv_dampedBfgsUpdate (hH : H.PosDef) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ι → ℝ} (hd : d ≠ 0) (w : ι → ℝ) :
    (dampedBfgsUpdate η H d w)⁻¹ = bfgsInvUpdate H⁻¹ d (powellDampedVec η H d w) :=
  inv_bfgsUpdate hH hd (powellDampedVec_dotProduct_pos hH hη0 hη1 hd w)

/-- Exact determinant formula for Powell's `η`-damped BFGS update. -/
theorem det_dampedBfgsUpdate (hH : H.PosDef) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ι → ℝ} (hd : d ≠ 0) (w : ι → ℝ) :
    (dampedBfgsUpdate η H d w).det =
      ((powellDampedVec η H d w ⬝ᵥ d) / (d ⬝ᵥ (H *ᵥ d))) * H.det :=
  det_bfgsUpdate hH hd (powellDampedVec_dotProduct_pos hH hη0 hη1 hd w).ne'

/-- Exact determinant equality on the strictly damped branch. -/
theorem det_dampedBfgsUpdate_eq_of_lt (hH : H.PosDef) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d w : ι → ℝ} (hd : d ≠ 0) (h : w ⬝ᵥ d < η * (d ⬝ᵥ (H *ᵥ d))) :
    (dampedBfgsUpdate η H d w).det = η * H.det := by
  rw [det_dampedBfgsUpdate hH hη0 hη1 hd w,
    powellDampedVec_dotProduct_eq_of_lt hH.posSemidef hη1 h,
    mul_div_cancel_right₀ _ (quad_pos hH hd).ne']

/-- **Powell determinant lower bound**: `η * H.det ≤ (dampedBfgsUpdate η H d w).det`. -/
theorem det_dampedBfgsUpdate_ge (hH : H.PosDef) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ι → ℝ} (hd : d ≠ 0) (w : ι → ℝ) : η * H.det ≤ (dampedBfgsUpdate η H d w).det := by
  rw [det_dampedBfgsUpdate hH hη0 hη1 hd w]
  refine mul_le_mul_of_nonneg_right ?_ hH.det_pos.le
  rw [le_div_iff₀ (quad_pos hH hd)]
  exact powellDampedVec_dotProduct_ge hH.posSemidef hη1 d w

/-- Strict descent property of Powell's `η`-damped BFGS search direction. -/
theorem dampedBfgsUpdate_descent (hH : H.PosDef) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d g : ι → ℝ} (hd : d ≠ 0) (w : ι → ℝ) (hg : g ≠ 0) :
    g ⬝ᵥ (-((dampedBfgsUpdate η H d w)⁻¹ *ᵥ g)) < 0 :=
  dotProduct_neg_inv_mulVec_lt_zero (posDef_dampedBfgsUpdate hH hη0 hη1 hd w) hg

end DecidableEq

end Bounds

end PowellDamping

/-! ### Spectral Bounds and Dimension `n ≥ 2` Eigenvalue-Decay Counterexample -/

section SpectralBounds

private lemma minEigenvalue_eq_apply_of_unique {ι : Type*} [Fintype ι] [Unique ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) : hA.minEigenvalue = A default default := by
  refine le_antisymm ?_ ?_
  · simpa [dotProduct, mulVec, Fintype.sum_unique] using
      hA.minEigenvalue_mul_dotProduct_le (fun _ ↦ 1)
  · refine hA.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    simp only [dotProduct, mulVec, Fintype.sum_unique]; ring_nf; exact le_rfl

private lemma minEigenvalue_one_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (Matrix.PosDef.one (n := ι) (R := ℝ)).isHermitian.isSymm.minEigenvalue = 1 := by
  have hsym := (Matrix.PosDef.one (n := ι) (R := ℝ)).isHermitian.isSymm
  refine le_antisymm ?_ (hsym.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by simp [one_mulVec])
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h := hsym.minEigenvalue_mul_dotProduct_le (Pi.single i₀ (1 : ℝ))
  rw [one_mulVec, single_dotProduct, Pi.single_eq_same, mul_one, mul_one] at h; exact h

/-- **Exact 1D eigenvalue lower bound**: for `[Unique ι]`,
`η * λ_min(H) ≤ λ_min(dampedBfgsUpdate η H d w)` unconditionally. -/
theorem minEigenvalue_dampedBfgsUpdate_ge_of_unique {ι : Type*} [Fintype ι] [Unique ι]
    {η : ℝ} {H : Matrix ι ι ℝ} {d : ι → ℝ}
    (hH : H.PosDef) (hη0 : 0 < η) (hη1 : η ≤ 1) (hd : d ≠ 0) (w : ι → ℝ) :
    η * hH.isHermitian.isSymm.minEigenvalue ≤
      (posDef_dampedBfgsUpdate hH hη0 hη1 hd w).isHermitian.isSymm.minEigenvalue := by
  rw [minEigenvalue_eq_apply_of_unique, minEigenvalue_eq_apply_of_unique]
  have hd0 : d default ≠ 0 := fun h0 ↦ hd (funext fun i ↦ by simp [Subsingleton.elim i default, h0])
  have hcurv := mul_dotProduct_le_dotProduct_dampedBfgsUpdate_mulVec hH hη0 hη1 hd w
  simp only [dotProduct, mulVec, Fintype.sum_unique] at hcurv
  have hmul : η * H default default * (d default) ^ 2 ≤
      dampedBfgsUpdate η H d w default default * (d default) ^ 2 := by linarith
  exact le_of_mul_le_mul_right hmul (sq_pos_of_ne_zero hd0)

/-- **General `n ≥ 2` eigenvalue-decay counterexample (Erratum 5)**: for every `0 < η ≤ 1` and
every `[Nontrivial ι]`, there exist `d ≠ 0` and `w` on the **undamped** branch
(`powellDampingTheta η 1 d w = 1`, `η * (d ⬝ᵥ (1 *ᵥ d)) ≤ w ⬝ᵥ d`) such that
`λ_min(dampedBfgsUpdate η 1 d w) < η * λ_min(1)`. -/
theorem exists_undamped_dampedBfgsUpdate_minEigenvalue_lt
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ d w : ι → ℝ,
      d ≠ 0 ∧
      η * (d ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ d)) ≤ w ⬝ᵥ d ∧
      powellDampingTheta η (1 : Matrix ι ι ℝ) d w = 1 ∧
      (isSymm_dampedBfgsUpdate η (Matrix.isSymm_one (n := ι) (α := ℝ)) d w).minEigenvalue <
        η * (Matrix.PosDef.one (n := ι) (R := ℝ)).isHermitian.isSymm.minEigenvalue := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  set M : ℝ := 1 / η + 1; set d : ι → ℝ := Pi.single i (1 : ℝ)
  set w : ι → ℝ := Pi.single i (1 : ℝ) + M • Pi.single j (1 : ℝ)
  have hd_ne : d ≠ 0 := fun h0 ↦ by have hi := congr_fun h0 i; simp [d] at hi
  have hdd : d ⬝ᵥ d = 1 := by simp [d]
  have heij : (Pi.single i (1 : ℝ) : ι → ℝ) ⬝ᵥ Pi.single j (1 : ℝ) = 0 := by
    rw [single_dotProduct, Pi.single_eq_of_ne hij, mul_zero]
  have heji : (Pi.single j (1 : ℝ) : ι → ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 0 := by
    rw [dotProduct_comm, heij]
  have hejj : (Pi.single j (1 : ℝ) : ι → ℝ) ⬝ᵥ Pi.single j (1 : ℝ) = 1 := by simp
  have hwd : w ⬝ᵥ d = 1 := by simp [w, d, Pi.single_eq_of_ne hij]
  have hcurv : η * (d ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ d)) ≤ w ⬝ᵥ d := by
    rw [one_mulVec, hdd, hwd, mul_one]; exact hη1
  refine ⟨d, w, hd_ne, hcurv, powellDampingTheta_of_le hcurv, ?_⟩
  rw [minEigenvalue_one_eq_one, mul_one]
  set v : ι → ℝ := M • Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
  have hvv : v ⬝ᵥ v = M ^ 2 + 1 := by
    simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      heij, heji, hejj, single_dotProduct, Pi.single_eq_same]; ring
  have hvd : v ⬝ᵥ d = M := by simp [v, d, Pi.single_eq_of_ne hij]
  have hwv : w ⬝ᵥ v = 0 := by
    simp only [w, v, add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      heij, heji, hejj, single_dotProduct, Pi.single_eq_same]; ring
  have hquad : v ⬝ᵥ (dampedBfgsUpdate η (1 : Matrix ι ι ℝ) d w *ᵥ v) = 1 := by
    rw [dampedBfgsUpdate_of_le hcurv, dotProduct_bfgsUpdate_mulVec_self, one_mulVec, one_mulVec,
      hvv, hvd, hdd, hwv, hwd]; ring
  have hsym := isSymm_dampedBfgsUpdate η (Matrix.isSymm_one (n := ι) (α := ℝ)) d w
  have hray := hsym.minEigenvalue_mul_dotProduct_le v
  rw [hquad, hvv] at hray
  have hηM : 1 < η * (M ^ 2 + 1) := by
    have hcalc : η * ((1 / η + 1) ^ 2 + 1) = 1 / η + 2 + 2 * η := by field_simp [hη0.ne']; ring
    have hinv : 0 < 1 / η := one_div_pos.mpr hη0
    change 1 < η * ((1 / η + 1) ^ 2 + 1); rw [hcalc]; linarith
  nlinarith

end SpectralBounds

/-! ### Concrete `Fin 2` Witnesses -/

section ConcreteWitnesses

private lemma finTwo_e0_ne_zero : (![1, 0] : Fin 2 → ℝ) ≠ 0 :=
  fun h0 ↦ by have h := congr_fun h0 0; simp at h

private lemma finTwo_e0_dot_e0 : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Concrete `Fin 2` undamped eigenvalue-decay witness at `η = 1 / 5`: taking `H = I₂`,
`d = ![1, 0]`, `w = ![1, 5]`, and `v = ![5, -1]` gives `θ = 1`, Rayleigh quotient `1 / 26 < 1 / 5`,
`λ_min(H⁺) ≤ 1 / 26 < (1 / 5) * λ_min(I₂)`, `26 ≤ λ_max(H⁺)`, `det(H⁺) = 1`, and `tr(H⁺) = 27`. -/
theorem exists_finTwo_dampedBfgs_eigenvalue_decay_witness :
    let d : Fin 2 → ℝ := ![1, 0]; let w : Fin 2 → ℝ := ![1, 5]; let v : Fin 2 → ℝ := ![5, -1]
    let Hplus : Matrix (Fin 2) (Fin 2) ℝ := dampedBfgsUpdate (1 / 5) 1 d w
    let hsym := isSymm_dampedBfgsUpdate (1 / 5) (Matrix.isSymm_one (n := Fin 2) (α := ℝ)) d w
    d ≠ 0 ∧ powellDampingTheta (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) d w = 1 ∧
      (v ⬝ᵥ (Hplus *ᵥ v)) / (v ⬝ᵥ v) = 1 / 26 ∧ hsym.minEigenvalue ≤ 1 / 26 ∧
      hsym.minEigenvalue <
        (1 / 5 : ℝ) * (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.isSymm.minEigenvalue ∧
      26 ≤ hsym.maxEigenvalue ∧ Hplus.det = 1 ∧ Hplus.trace = 27 := by
  intro d w v Hplus hsym
  have hd_ne : d ≠ 0 := finTwo_e0_ne_zero; have hdd : d ⬝ᵥ d = 1 := finTwo_e0_dot_e0
  have hwd : w ⬝ᵥ d = 1 := by simp [w, d, dotProduct, Fin.sum_univ_two]
  have hww : w ⬝ᵥ w = 26 := by norm_num [w, dotProduct, Fin.sum_univ_two]
  have hvv : v ⬝ᵥ v = 26 := by norm_num [v, dotProduct, Fin.sum_univ_two]
  have hvd : v ⬝ᵥ d = 5 := by norm_num [v, d, dotProduct, Fin.sum_univ_two]
  have hwv : w ⬝ᵥ v = 0 := by norm_num [w, v, dotProduct, Fin.sum_univ_two]
  have hcurv : (1 / 5 : ℝ) * (d ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ d)) ≤ w ⬝ᵥ d := by
    rw [one_mulVec, hdd, hwd]; norm_num
  have hHplus : Hplus = bfgsUpdate 1 d w := dampedBfgsUpdate_of_le hcurv
  have hquad : v ⬝ᵥ (Hplus *ᵥ v) = 1 := by
    rw [hHplus, dotProduct_bfgsUpdate_mulVec_self, one_mulVec, one_mulVec,
      hvv, hvd, hdd, hwv, hwd]; norm_num
  have hray := hsym.minEigenvalue_mul_dotProduct_le v
  change hsym.minEigenvalue * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Hplus *ᵥ v) at hray; rw [hvv, hquad] at hray
  have hmax_ge : 26 ≤ hsym.maxEigenvalue := by
    let e₁ : Fin 2 → ℝ := ![0, 1]
    have he1 : e₁ ⬝ᵥ e₁ = 1 := by simp [e₁, dotProduct, Fin.sum_univ_two]
    have hq1 : e₁ ⬝ᵥ (Hplus *ᵥ e₁) = 26 := by
      have hed : e₁ ⬝ᵥ d = 0 := by simp [e₁, d, dotProduct, Fin.sum_univ_two]
      have hwe : w ⬝ᵥ e₁ = 5 := by norm_num [w, e₁, dotProduct, Fin.sum_univ_two]
      rw [hHplus, dotProduct_bfgsUpdate_mulVec_self, one_mulVec, one_mulVec,
        he1, hed, hdd, hwe, hwd]; norm_num
    have hhi := hsym.dotProduct_mulVec_le_maxEigenvalue_mul e₁
    change e₁ ⬝ᵥ (Hplus *ᵥ e₁) ≤ hsym.maxEigenvalue * (e₁ ⬝ᵥ e₁) at hhi
    rw [hq1, he1, mul_one] at hhi; exact hhi
  have hdet : Hplus.det = 1 := by
    rw [hHplus, det_bfgsUpdate (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) hd_ne (by linarith),
      one_mulVec, hdd, hwd, Matrix.det_one]; norm_num
  have htr : Hplus.trace = 27 := by
    rw [hHplus, trace_bfgsUpdate, one_mulVec, hdd, hwd, hww]
    simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]; norm_num
  refine ⟨hd_ne, powellDampingTheta_of_le hcurv, by rw [hquad, hvv], by linarith,
    by rw [minEigenvalue_one_eq_one]; linarith, hmax_ge, hdet, htr⟩

/-- Concrete `Fin 2` strictly damped witness at `η = 1 / 5` with negative curvature:
`H = I₂`, `d = ![1, 0]`, `w = ![-1, 0]` gives `θ = 2 / 5 < 1`, `r = ![1 / 5, 0]`,
`det(H⁺) = 1 / 5`, positive definiteness of `dampedBfgsUpdate (1 / 5) 1 d w`, and failure of
positive definiteness for undamped `bfgsUpdate 1 d w`. -/
theorem exists_finTwo_strictly_damped_witness :
    let d : Fin 2 → ℝ := ![1, 0]; let w : Fin 2 → ℝ := ![-1, 0]
    w ⬝ᵥ d < (1 / 5 : ℝ) * (d ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ d)) ∧
      powellDampingTheta (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) d w = 2 / 5 ∧
      powellDampingTheta (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) d w < 1 ∧
      powellDampedVec (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) d w = ![1 / 5, 0] ∧
      powellDampedVec (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) d w ⬝ᵥ d = 1 / 5 ∧
      (dampedBfgsUpdate (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) d w).PosDef ∧
      (dampedBfgsUpdate (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) d w).det = 1 / 5 ∧
      ¬ (bfgsUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) d w).PosDef := by
  intro d w
  have hd_ne : d ≠ 0 := finTwo_e0_ne_zero; have hdd : d ⬝ᵥ d = 1 := finTwo_e0_dot_e0
  have hwd : w ⬝ᵥ d = -1 := by norm_num [w, d, dotProduct, Fin.sum_univ_two]
  have hlt : w ⬝ᵥ d < (1 / 5 : ℝ) * (d ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ d)) := by
    rw [one_mulVec, hdd, hwd]; norm_num
  have hθ : powellDampingTheta (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) d w = 2 / 5 := by
    rw [powellDampingTheta_of_lt hlt, one_mulVec, hdd, hwd]; norm_num
  have hvec : powellDampedVec (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) d w = ![1 / 5, 0] := by
    ext i; rw [powellDampedVec_apply, hθ, one_mulVec]; fin_cases i <;> norm_num [d, w]
  have hrd : powellDampedVec (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) d w ⬝ᵥ d = 1 / 5 := by
    rw [hvec]; norm_num [d, dotProduct, Fin.sum_univ_two]
  have hnotpd : ¬ (bfgsUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) d w).PosDef := by
    intro hbad; have hpos := quad_pos hbad hd_ne
    rw [bfgsUpdate_mulVec (by rw [one_mulVec, hdd]; norm_num) (by linarith),
      dotProduct_comm, hwd] at hpos; linarith
  exact ⟨hlt, hθ, by linarith, hvec, hrd,
    posDef_dampedBfgsUpdate (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) (by norm_num) (by norm_num)
      hd_ne w,
    by rw [det_dampedBfgsUpdate_eq_of_lt (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) (by norm_num)
      (by norm_num) hd_ne hlt, Matrix.det_one, mul_one], hnotpd⟩

/-- Sharpness witness for `η < 1` in `Optimization.powellDampingTheta_pos`. -/
theorem powellDampingTheta_one_eq_zero_witness :
    powellDampingTheta 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![-1, 0] = 0 := by
  have hwd : (![-1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = -1 := by norm_num [dotProduct, Fin.sum_univ_two]
  have hlt : (![-1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] <
      (1 : ℝ) * ((![1, 0] : Fin 2 → ℝ) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0])) := by
    rw [one_mulVec, finTwo_e0_dot_e0, hwd]; norm_num
  rw [powellDampingTheta_of_lt hlt]; norm_num

end ConcreteWitnesses

end Optimization
