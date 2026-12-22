module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.RobustOutputSet
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Matrix Neumann Series and Resolvents

This module develops entrywise Neumann-series and resolvent identities for real square matrices
`matrixResolvent b M = (1 - b • M)⁻¹`, connecting entrywise summability of `(b • M) ^ j` to
matrix invertibility, action on vectors (`mulVec`), Schur stability (`Matrix.IsSchurStable`),
and Kronecker squares `M ⊗ₖ M`.

## Main declarations

* `Matrix.matrixResolvent`: explicit resolvent `(1 - b • M)⁻¹`.
* `Matrix.geom_sum_mul_one_sub_smul`, `Matrix.one_sub_smul_mul_geom_sum`: finite geometric
  matrix sum identities.
* `Matrix.hasSum_matrix_eq_inv`, `Matrix.hasSum_matrix_inv_of_summable`,
  `Matrix.isUnit_one_sub_smul_of_summable`, `Matrix.det_one_sub_smul_ne_zero_of_summable`:
  invertibility and identification of entrywise Neumann sums with `(1 - b • M)⁻¹`.
* `Matrix.hasSum_pow_mulVec_inv_of_summable`, `Matrix.hasSum_pow_succ_mulVec_inv_of_summable`,
  `Matrix.tsum_pow_mulVec_inv_of_summable`, `Matrix.tsum_pow_succ_mulVec_inv_of_summable`:
  action of Neumann resolvents and shifted resolvents on vectors.
* `Matrix.IsSchurStable.summable_smul_pow`, `Matrix.IsSchurStable.hasSum_inv_smul`,
  `Matrix.IsSchurStable.isUnit_one_sub_smul`, `Matrix.IsSchurStable.kronecker_summable_smul_pow`:
  entrywise Neumann-series convergence and resolvent invertibility for Schur-stable matrices and
  their Kronecker squares scaled by `b` with `|b| ≤ 1`.

## References

* Idil Gözel, *Learning Suffers More Than the Policy Class Under Partial Observability: A
  Closed-Form Analysis*, arXiv:2608.07228 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix Kronecker

section AlgebraIdentities

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- Finite matrix geometric-series identity on the right:
`(∑ j ∈ Finset.range N, (b • M) ^ j) * (1 - b • M) = 1 - (b • M) ^ N`. -/
theorem geom_sum_mul_one_sub_smul (M : Matrix m m R) (b : R) (N : ℕ) :
    (∑ j ∈ Finset.range N, (b • M) ^ j) * (1 - b • M) = 1 - (b • M) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

/-- Finite matrix geometric-series identity on the left:
`(1 - b • M) * (∑ j ∈ Finset.range N, (b • M) ^ j) = 1 - (b • M) ^ N`. -/
theorem one_sub_smul_mul_geom_sum (M : Matrix m m R) (b : R) (N : ℕ) :
    (1 - b • M) * (∑ j ∈ Finset.range N, (b • M) ^ j) = 1 - (b • M) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

end AlgebraIdentities

section RealResolvent

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Explicit matrix resolvent `(1 - b • M)⁻¹` associated with a square matrix `M` and scalar
factor `b`. -/
@[expose] noncomputable def matrixResolvent (b : ℝ) (M : Matrix m m ℝ) : Matrix m m ℝ :=
  (1 - b • M)⁻¹

/-- Definitional expansion of `Matrix.matrixResolvent`. -/
theorem matrixResolvent_def (b : ℝ) (M : Matrix m m ℝ) :
    matrixResolvent b M = (1 - b • M)⁻¹ := by rfl

@[simp]
theorem matrixResolvent_zero (M : Matrix m m ℝ) :
    matrixResolvent 0 M = 1 := by
  rw [matrixResolvent_def, zero_smul, sub_zero, inv_one]

/-- If `R` is the entrywise sum of `∑_{j ≥ 0} (b • M) ^ j`, then `R` is a left inverse of
`1 - b • M`. -/
theorem matrix_resolvent_mul_one_sub {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k)) :
    R * (1 - b • M) = 1 := by
  ext i l
  have hmul : HasSum (fun j : ℕ ↦ ((b • M) ^ (j + 1)) i l) ((R * (b • M)) i l) := by
    have hsum :
        HasSum (fun j : ℕ ↦ ∑ k : m, ((b • M) ^ j) i k * (b • M) k l)
          (∑ k : m, R i k * (b • M) k l) :=
      hasSum_sum fun k _ ↦ (hR i k).mul_right ((b • M) k l)
    simpa only [pow_succ, Matrix.mul_apply] using hsum
  have hshift :
      HasSum (fun j : ℕ ↦ ((b • M) ^ (j + 1)) i l) (R i l - ((b • M) ^ 0) i l) := by
    have h1 := (hasSum_nat_add_iff' (f := fun j : ℕ ↦ ((b • M) ^ j) i l) 1).mpr (hR i l)
    simpa [Finset.sum_range_one] using h1
  have heq : R i l - (1 : Matrix m m ℝ) i l = (R * (b • M)) i l := by
    simpa [pow_zero] using hshift.unique hmul
  calc
    (R * (1 - b • M)) i l = R i l - (R * (b • M)) i l := by
      simp [mul_sub, Matrix.sub_apply]
    _ = (1 : Matrix m m ℝ) i l := by linarith

/-- If `R` is the entrywise sum of `∑_{j ≥ 0} (b • M) ^ j`, then `R` is a right inverse of
`1 - b • M`. -/
theorem one_sub_mul_matrix_resolvent {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k)) :
    (1 - b • M) * R = 1 := by
  ext i l
  have hmul : HasSum (fun j : ℕ ↦ ((b • M) ^ (j + 1)) i l) (((b • M) * R) i l) := by
    have hsum :
        HasSum (fun j : ℕ ↦ ∑ k : m, (b • M) i k * ((b • M) ^ j) k l)
          (∑ k : m, (b • M) i k * R k l) :=
      hasSum_sum fun k _ ↦ (hR k l).mul_left ((b • M) i k)
    simpa only [pow_succ', Matrix.mul_apply] using hsum
  have hshift :
      HasSum (fun j : ℕ ↦ ((b • M) ^ (j + 1)) i l) (R i l - ((b • M) ^ 0) i l) := by
    have h1 := (hasSum_nat_add_iff' (f := fun j : ℕ ↦ ((b • M) ^ j) i l) 1).mpr (hR i l)
    simpa [Finset.sum_range_one] using h1
  have heq : R i l - (1 : Matrix m m ℝ) i l = ((b • M) * R) i l := by
    simpa [pow_zero] using hshift.unique hmul
  calc
    ((1 - b • M) * R) i l = R i l - ((b • M) * R) i l := by
      simp [sub_mul, Matrix.sub_apply]
    _ = (1 : Matrix m m ℝ) i l := by linarith

/-- If `R` is the entrywise sum of `∑_{j ≥ 0} (b • M) ^ j`, then `1 - b • M` is a unit. -/
theorem isUnit_one_sub_of_hasSum {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k)) :
    IsUnit (1 - b • M) :=
  ⟨⟨1 - b • M, R, one_sub_mul_matrix_resolvent hR, matrix_resolvent_mul_one_sub hR⟩, rfl⟩

/-- If `R` is the entrywise sum of `∑_{j ≥ 0} (b • M) ^ j`, then `det (1 - b • M) ≠ 0`. -/
theorem det_one_sub_ne_zero_of_hasSum {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k)) :
    (1 - b • M).det ≠ 0 :=
  isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det (1 - b • M)).mp (isUnit_one_sub_of_hasSum hR))

/-- If `R` is the entrywise sum of `∑_{j ≥ 0} (b • M) ^ j`, then `R = (1 - b • M)⁻¹`. -/
theorem hasSum_matrix_eq_inv {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k)) :
    R = (1 - b • M)⁻¹ :=
  (Matrix.inv_eq_right_inv (one_sub_mul_matrix_resolvent hR)).symm

/-- Whenever `∑_{j ≥ 0} (b • M) ^ j` is entrywise summable, each entry sums to the corresponding
entry of `(1 - b • M)⁻¹`. -/
theorem hasSum_matrix_inv_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k)) :
    ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) ((1 - b • M)⁻¹ i k) := by
  let R : Matrix m m ℝ := Matrix.of fun i k ↦ ∑' j : ℕ, ((b • M) ^ j) i k
  have hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k) :=
    fun i k ↦ (hsum i k).hasSum
  have hReq : R = (1 - b • M)⁻¹ := hasSum_matrix_eq_inv hR
  rw [← hReq]
  exact hR

/-- Entrywise summability of `∑_{j ≥ 0} (b • M) ^ j` implies `IsUnit (1 - b • M)`. -/
theorem isUnit_one_sub_smul_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k)) :
    IsUnit (1 - b • M) :=
  isUnit_one_sub_of_hasSum (hasSum_matrix_inv_of_summable hsum)

/-- Entrywise summability of `∑_{j ≥ 0} (b • M) ^ j` implies `(1 - b • M).det ≠ 0`. -/
theorem det_one_sub_smul_ne_zero_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k)) :
    (1 - b • M).det ≠ 0 :=
  det_one_sub_ne_zero_of_hasSum (hasSum_matrix_inv_of_summable hsum)

/-- Series convergence of `∑_{j ≥ 0} b ^ j * (M ^ j *ᵥ v) i` to `(R *ᵥ v) i`. -/
theorem hasSum_pow_mulVec_of_hasSum {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k))
    (v : m → ℝ) (i : m) :
    HasSum (fun j : ℕ ↦ b ^ j * (M ^ j).mulVec v i) (R.mulVec v i) := by
  have hsum :
      HasSum (fun j : ℕ ↦ ∑ k : m, ((b • M) ^ j) i k * v k) (∑ k : m, R i k * v k) :=
    hasSum_sum fun k _ ↦ (hR i k).mul_right (v k)
  refine hsum.congr_fun fun j ↦ ?_
  simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Series convergence of `∑_{j ≥ 0} b ^ j * (M ^ (j + 1) *ᵥ v) i` to `((R * M) *ᵥ v) i`. -/
theorem hasSum_pow_succ_mulVec_of_hasSum {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k))
    (v : m → ℝ) (i : m) :
    HasSum (fun j : ℕ ↦ b ^ j * (M ^ (j + 1)).mulVec v i) ((R * M).mulVec v i) := by
  rw [← Matrix.mulVec_mulVec]
  simpa only [pow_succ, Matrix.mulVec_mulVec] using
    hasSum_pow_mulVec_of_hasSum hR (M.mulVec v) i

/-- Series convergence of `∑_{j ≥ 0} b ^ j * (M ^ j *ᵥ v) i` to `((1 - b • M)⁻¹ *ᵥ v) i`. -/
theorem hasSum_pow_mulVec_inv_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k))
    (v : m → ℝ) (i : m) :
    HasSum (fun j : ℕ ↦ b ^ j * (M ^ j).mulVec v i) (((1 - b • M)⁻¹).mulVec v i) :=
  hasSum_pow_mulVec_of_hasSum (hasSum_matrix_inv_of_summable hsum) v i

/-- Series convergence of `∑_{j ≥ 0} b ^ j * (M ^ (j + 1) *ᵥ v) i` to
`(((1 - b • M)⁻¹ * M) *ᵥ v) i`. -/
theorem hasSum_pow_succ_mulVec_inv_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k))
    (v : m → ℝ) (i : m) :
    HasSum (fun j : ℕ ↦ b ^ j * (M ^ (j + 1)).mulVec v i)
      (((1 - b • M)⁻¹ * M).mulVec v i) :=
  hasSum_pow_succ_mulVec_of_hasSum (hasSum_matrix_inv_of_summable hsum) v i

/-- Closed-form `tsum` evaluation `∑_{j ≥ 0} b ^ j * (M ^ j *ᵥ v) i = ((1 - b • M)⁻¹ *ᵥ v) i`. -/
theorem tsum_pow_mulVec_inv_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k))
    (v : m → ℝ) (i : m) :
    (∑' j : ℕ, b ^ j * (M ^ j).mulVec v i) = ((1 - b • M)⁻¹).mulVec v i :=
  (hasSum_pow_mulVec_inv_of_summable hsum v i).tsum_eq

/-- Closed-form `tsum` evaluation
`∑_{j ≥ 0} b ^ j * (M ^ (j + 1) *ᵥ v) i = (((1 - b • M)⁻¹ * M) *ᵥ v) i`. -/
theorem tsum_pow_succ_mulVec_inv_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k))
    (v : m → ℝ) (i : m) :
    (∑' j : ℕ, b ^ j * (M ^ (j + 1)).mulVec v i) = ((1 - b • M)⁻¹ * M).mulVec v i :=
  (hasSum_pow_succ_mulVec_inv_of_summable hsum v i).tsum_eq

end RealResolvent

section SchurStableNeumann

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise geometric decay for powers of a Schur-stable matrix `M`: there exist `K ≥ 0` and
`γ ∈ (0, 1)` with `|(M ^ j) i k| ≤ K * γ ^ j` for every `j, i, k`. -/
theorem IsSchurStable.exists_entry_pow_bound {M : Matrix n n ℝ} (hM : M.IsSchurStable) :
    ∃ K ≥ 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ (j : ℕ) (i k : n), |(M ^ j) i k| ≤ K * γ ^ j := by
  obtain ⟨K, hK, γ, hγ, hbound⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hM
  refine ⟨K, hK.le, γ, hγ, fun j i k ↦ ?_⟩
  let e : n → ℝ := Pi.single k 1
  have he_norm : ‖WithLp.toLp 2 e‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 e‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsingle : ∀ x : n, (WithLp.toLp 2 e) x ^ 2 = if x = k then (1 : ℝ) else 0 := fun x ↦ by
        simp only [e, Pi.single_apply]
        split_ifs <;> norm_num
      simp [hsingle]
    have hnn : 0 ≤ ‖WithLp.toLp 2 e‖ := norm_nonneg _
    nlinarith
  have hentry : |(M ^ j) i k| = |(WithLp.toLp 2 ((M ^ j) *ᵥ e)) i| := by
    simp [e, Matrix.mulVec_single]
  have hcomp : |(WithLp.toLp 2 ((M ^ j) *ᵥ e)) i| ≤ ‖WithLp.toLp 2 ((M ^ j) *ᵥ e)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ((M ^ j) *ᵥ e)) i
  calc
    |(M ^ j) i k| ≤ ‖WithLp.toLp 2 ((M ^ j) *ᵥ e)‖ := hentry.symm ▸ hcomp
    _ ≤ K * γ ^ j * ‖WithLp.toLp 2 e‖ := hbound j e
    _ = K * γ ^ j := by rw [he_norm, mul_one]

/-- Every Schur-stable matrix `M` scaled by `b` with `|b| ≤ 1` has entrywise summable powers
`∑_{j ≥ 0} ((b • M) ^ j) i k`. -/
theorem IsSchurStable.summable_smul_pow {M : Matrix n n ℝ} (hM : M.IsSchurStable) {b : ℝ}
    (hb : |b| ≤ 1) (i k : n) :
    Summable (fun j : ℕ ↦ ((b • M) ^ j) i k) := by
  obtain ⟨K, _, γ, hγ, hbound⟩ := hM.exists_entry_pow_bound
  have hgeom : Summable (fun j : ℕ ↦ K * γ ^ j) :=
    (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left K
  refine Summable.of_norm_bounded hgeom fun j ↦ ?_
  rw [Real.norm_eq_abs, smul_pow, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_pow]
  have hbpow : |b| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg b) hb
  calc
    |b| ^ j * |(M ^ j) i k| ≤ 1 * (K * γ ^ j) :=
      mul_le_mul hbpow (hbound j i k) (abs_nonneg _) zero_le_one
    _ = K * γ ^ j := one_mul _

/-- For Schur-stable `M` and `|b| ≤ 1`, `1 - b • M` is a unit in the matrix ring. -/
theorem IsSchurStable.isUnit_one_sub_smul {M : Matrix n n ℝ} (hM : M.IsSchurStable) {b : ℝ}
    (hb : |b| ≤ 1) : IsUnit (1 - b • M) :=
  isUnit_one_sub_smul_of_summable (hM.summable_smul_pow hb)

/-- For Schur-stable `M` and `|b| ≤ 1`, `∑_{j ≥ 0} ((b • M) ^ j) i k` sums to `(1 - b • M)⁻¹ i k`.
-/
theorem IsSchurStable.hasSum_inv_smul {M : Matrix n n ℝ} (hM : M.IsSchurStable) {b : ℝ}
    (hb : |b| ≤ 1) (i k : n) :
    HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) ((1 - b • M)⁻¹ i k) :=
  hasSum_matrix_inv_of_summable (hM.summable_smul_pow hb) i k

/-- For Schur-stable `M` and `|b| ≤ 1`, the scaled Kronecker square `b • (M ⊗ₖ M)` has entrywise
summable powers. -/
theorem IsSchurStable.kronecker_summable_smul_pow {M : Matrix n n ℝ} (hM : M.IsSchurStable)
    {b : ℝ} (hb : |b| ≤ 1) (p q : n × n) :
    Summable (fun j : ℕ ↦ ((b • (M ⊗ₖ M)) ^ j) p q) :=
  (hM.kronecker hM).summable_smul_pow hb p q

end SchurStableNeumann

section Witnesses

private noncomputable def triangularSchurWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 1 / 4;
     0,     1 / 4]

private lemma triangularSchurWitness_pow (j : ℕ) :
    triangularSchurWitness ^ j =
      !![(1 / 2 : ℝ) ^ j, (1 / 2 : ℝ) ^ j - (1 / 4 : ℝ) ^ j;
         0,               (1 / 4 : ℝ) ^ j] := by
  induction j with
  | zero =>
    ext i k
    fin_cases i <;> fin_cases k <;> simp
  | succ j ih =>
    rw [pow_succ, ih]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [triangularSchurWitness, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    ring

private lemma triangularSchurWitness_isSchurStable : triangularSchurWitness.IsSchurStable := by
  rw [isSchurStable_iff_exists_mulVec_norm_bound]
  refine ⟨4, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k x ↦ ?_⟩
  rw [triangularSchurWitness_pow]
  have h12 : (1 / 4 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h00 : |(1 / 2 : ℝ) ^ k * x 0 + ((1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * x 1| ≤
      (1 / 2 : ℝ) ^ k * (|x 0| + |x 1|) := by
    have hdiff : |(1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k| ≤ (1 / 2 : ℝ) ^ k :=
      abs_le.mpr ⟨by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k],
        by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]⟩
    calc
      |(1 / 2 : ℝ) ^ k * x 0 + ((1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * x 1|
        ≤ |(1 / 2 : ℝ) ^ k * x 0| + |((1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * x 1| := abs_add_le _ _
      _ = (1 / 2 : ℝ) ^ k * |x 0| + |(1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k| * |x 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) ^ k * |x 0| + (1 / 2 : ℝ) ^ k * |x 1| := by gcongr
      _ = (1 / 2 : ℝ) ^ k * (|x 0| + |x 1|) := by ring
  have h11 : |(1 / 4 : ℝ) ^ k * x 1| ≤ (1 / 2 : ℝ) ^ k * (|x 0| + |x 1|) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hstep1 : (1 / 4 : ℝ) ^ k * |x 1| ≤ (1 / 2 : ℝ) ^ k * |x 1| :=
      mul_le_mul_of_nonneg_right h12 (abs_nonneg _)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k, abs_nonneg (x 0)]
  have hx0 : |x 0| ≤ ‖WithLp.toLp 2 x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) 0
  have hx1 : |x 1| ≤ ‖WithLp.toLp 2 x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) 1
  have hsq : ‖WithLp.toLp 2 ((!![(1 / 2 : ℝ) ^ k, (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k;
      0, (1 / 4 : ℝ) ^ k]) *ᵥ x)‖ ^ 2 ≤ (4 * (1 / 2 : ℝ) ^ k * ‖WithLp.toLp 2 x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0sq : ((1 / 2 : ℝ) ^ k * x 0 + ((1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * x 1) ^ 2 ≤
        ((1 / 2 : ℝ) ^ k * (2 * ‖WithLp.toLp 2 x‖)) ^ 2 := by
      rw [← sq_abs ((1 / 2 : ℝ) ^ k * x 0 + ((1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * x 1)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      exact h00.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h1sq : ((1 / 4 : ℝ) ^ k * x 1) ^ 2 ≤ ((1 / 2 : ℝ) ^ k * (2 * ‖WithLp.toLp 2 x‖)) ^ 2 := by
      rw [← sq_abs ((1 / 4 : ℝ) ^ k * x 1)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      exact h11.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    linarith [show 2 * ((1 / 2 : ℝ) ^ k * (2 * ‖WithLp.toLp 2 x‖)) ^ 2 ≤
        (4 * (1 / 2 : ℝ) ^ k * ‖WithLp.toLp 2 x‖) ^ 2 by
      have hnn : 0 ≤ ((1 / 2 : ℝ) ^ k * ‖WithLp.toLp 2 x‖) ^ 2 := sq_nonneg _
      linarith]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

/-- Non-vacuity witness on a coupled `2 × 2` Schur-stable matrix with nonzero off-diagonal
coupling: `(1 - (1 / 2) • M)` and its Kronecker square resolvent are invertible via convergent
Neumann series, and `matrixResolvent (1 / 2) M * (1 - (1 / 2) • M) = 1`. -/
theorem neumannResolvent_schurWitness :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M 0 1 ≠ 0 ∧ M.IsSchurStable ∧
      IsUnit (1 - (1 / 2 : ℝ) • M) ∧
      (∀ p q : Fin 2 × Fin 2,
        Summable (fun j : ℕ ↦ (((1 / 2 : ℝ) • (M ⊗ₖ M)) ^ j) p q)) ∧
      matrixResolvent (1 / 2) M * (1 - (1 / 2 : ℝ) • M) = 1 := by
  have hS := triangularSchurWitness_isSchurStable
  have hb : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hsum := hS.summable_smul_pow hb
  refine ⟨triangularSchurWitness, by norm_num [triangularSchurWitness], hS,
    hS.isUnit_one_sub_smul hb, hS.kronecker_summable_smul_pow hb, ?_⟩
  rw [matrixResolvent_def]
  exact matrix_resolvent_mul_one_sub (hasSum_matrix_inv_of_summable hsum)

/-- Sharpness witness: on the identity matrix `1 : Matrix (Fin 2) (Fin 2) ℝ` at `b = 1` (not
Schur-stable), the diagonal entry `((1 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ j) 0 0 = 1` is not
summable and `1 - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)` is not a unit. -/
theorem not_summable_identity_neumannSeries :
    ¬ Summable (fun j : ℕ ↦ (((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ j) 0 0) ∧
      ¬ IsUnit (1 - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨?_, ?_⟩
  · simp [summable_const_iff]
  · simp [isUnit_zero_iff]

end Witnesses

end Matrix

end
