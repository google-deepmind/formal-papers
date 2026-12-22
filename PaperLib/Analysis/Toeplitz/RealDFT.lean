module

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumWalkSVD.Schmidt
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Toeplitz.PosSemidef
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Frobenius Norm Calculus, Real Orthogonal DFT, and Frequency-Grid Circulants

This module develops squared Frobenius norm inequalities, Schur's row-sum bound for
`Matrix.l2OpNorm`, the real orthogonal Discrete Fourier Transform `Matrix.realDFT`, and
frequency-grid symmetric circulant matrices `Matrix.circulantOfGrid`:

- **Frobenius norm calculus (`PaperLib.Matrix.frobeniusNormSq`) and Schur's test**:
  real-entry expansion `Matrix.frobeniusNormSq_real_eq`, Schur's row-sum bound
  `Matrix.l2OpNorm_le_of_symm_rowSum`, Frobenius-operator product inequalities
  `Matrix.frobeniusNormSq_mul_le_l2OpNorm_sq_mul` and
  `Matrix.frobeniusNormSq_mul_le_mul_l2OpNorm_sq`, trace-Frobenius Cauchy–Schwarz bound
  `Matrix.abs_trace_le_sqrt_card_mul_sqrt_frobeniusNormSq`, and the sorted-eigenvalue Frobenius
  perturbation inequality `Matrix.sum_sq_eigenvalues₀_sub_le_frobeniusNormSq`.
- **Real orthogonal Discrete Fourier Transform (`Matrix.realDFT`) and grid circulants
  (`Matrix.freqGridDiag`, `Matrix.circulantOfGrid`)**: orthogonality
  `Matrix.realDFT_mul_transpose_self` and `Matrix.realDFT_transpose_mul_self`, algebraic closure
  (`Matrix.circulantOfGrid_add`, `Matrix.circulantOfGrid_mul`, `Matrix.circulantOfGrid_inv`),
  spectral norm bound `Matrix.l2OpNorm_circulantOfGrid_le`, positive definiteness
  `Matrix.posDef_circulantOfGrid`, trace/determinant formulas `Matrix.trace_circulantOfGrid_eq` and
  `Matrix.det_circulantOfGrid_eq`, and exact entrywise cosine sum expansion
  `Matrix.circulantOfGrid_apply`.

## Main declarations

- `Matrix.frobeniusNormSq_real_eq`, `Matrix.l2OpNorm_sub_le`, `Matrix.l2OpNorm_le_of_symm_rowSum`,
  `Matrix.frobeniusNormSq_mul_le_l2OpNorm_sq_mul`, `Matrix.frobeniusNormSq_mul_le_mul_l2OpNorm_sq`,
  `Matrix.frobeniusNormSq_le_card_mul_l2OpNorm_sq`,
  `Matrix.abs_trace_le_sqrt_card_mul_sqrt_frobeniusNormSq`,
  `Matrix.sum_sq_eigenvalues₀_sub_le_frobeniusNormSq`.
- `Matrix.realDFT`, `Matrix.realDFT_mul_transpose_self`, `Matrix.realDFT_transpose_mul_self`,
  `Matrix.freqGridNode`, `Matrix.freqGridDiag`, `Matrix.circulantOfGrid`,
  `Matrix.circulantOfGrid_add`, `Matrix.circulantOfGrid_mul`, `Matrix.circulantOfGrid_inv`,
  `Matrix.l2OpNorm_circulantOfGrid_le`, `Matrix.posDef_circulantOfGrid`,
  `Matrix.trace_circulantOfGrid`, `Matrix.det_circulantOfGrid`, `Matrix.trace_circulantOfGrid_eq`,
  `Matrix.det_circulantOfGrid_eq`, `Matrix.circulantOfGrid_apply`.

## References

* Yifu Tang, Claudia Kirch, Jeong Eun Lee, Renate Meyer, *Posterior consistency for the spectral
  density of non-Gaussian stationary time series*, arXiv:2103.01357 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Matrix

open Filter MeasureTheory PaperLib.Matrix
open scoped Topology RealInnerProductSpace

/-! ### 1. Operator Norm Bounds and Squared Frobenius Norm Calculus -/

section Norms

/-- Real-entry expansion `∑ i, ∑ j, (A i j) ^ 2` of `PaperLib.Matrix.frobeniusNormSq A`. -/
theorem frobeniusNormSq_real_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  simp [Real.norm_eq_abs, sq_abs]

section L2OpNormProps

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_toEuclideanCLM_eq_l2OpNorm (A : Matrix n n ℝ) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖ =
      l2OpNorm A := by
  rw [l2OpNorm_def]; rfl

theorem l2OpNorm_sub_le (A B : Matrix n n ℝ) :
    l2OpNorm (A - B) ≤ l2OpNorm A + l2OpNorm B := by
  rw [sub_eq_add_neg, ← l2OpNorm_neg B]
  exact l2OpNorm_add_le A (-B)

theorem norm_toEuclideanCLM_le (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ≤ l2OpNorm A * ‖x‖ := by
  rw [← norm_toEuclideanCLM_eq_l2OpNorm A]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n).le_opNorm x

theorem l2OpNorm_le_of_bound {A : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ≤ C * ‖x‖) :
    l2OpNorm A ≤ C := by
  rw [← norm_toEuclideanCLM_eq_l2OpNorm A]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

/-- **Schur's test** for real symmetric matrices: if `Aᵀ = A` and every row sum `∑ j, |A i j|`
is at most `M ≥ 0`, then `l2OpNorm A ≤ M`. -/
theorem l2OpNorm_le_of_symm_rowSum {A : Matrix n n ℝ} (hA : Aᵀ = A) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : n, ∑ j : n, |A i j| ≤ M) : l2OpNorm A ≤ M := by
  refine l2OpNorm_le_of_bound hM0 fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : n, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp i‖ ^ 2 ≤
        M * ∑ j : n, |A i j| * (x.ofLp j) ^ 2 := fun i ↦ by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_apply, Real.norm_eq_abs, sq_abs]
      have habs : (∑ j : n, A i j * x.ofLp j) ^ 2 ≤ (∑ j : n, |A i j| * |x.ofLp j|) ^ 2 := by
        have h1 : |∑ j : n, A i j * x.ofLp j| ≤ ∑ j : n, |A i j| * |x.ofLp j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        rw [← sq_abs (∑ j : n, A i j * x.ofLp j)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hcs : (∑ j : n, |A i j| * |x.ofLp j|) ^ 2 ≤
          (∑ j : n, |A i j|) * ∑ j : n, |A i j| * (x.ofLp j) ^ 2 := by
        have hrew : ∑ j : n, |A i j| * |x.ofLp j| =
            ∑ j : n, Real.sqrt |A i j| * (Real.sqrt |A i j| * |x.ofLp j|) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
        rw [hrew]
        refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j ↦ Real.sqrt |A i j|) (fun j ↦ Real.sqrt |A i j| * |x.ofLp j|)).trans_eq ?_
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      refine habs.trans (hcs.trans ?_)
      exact mul_le_mul_of_nonneg_right (hM i)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    calc ∑ i : n, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp i‖ ^ 2
        ≤ ∑ i : n, M * ∑ j : n, |A i j| * (x.ofLp j) ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = M * ∑ i : n, ∑ j : n, |A i j| * (x.ofLp j) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = M * ∑ j : n, (∑ i : n, |A i j|) * (x.ofLp j) ^ 2 := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ M * ∑ j : n, M * (x.ofLp j) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hM0
          have hcol : ∑ i : n, |A i j| ≤ M := by
            have heq : ∑ i : n, |A i j| = ∑ i : n, |A j i| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hij : A i j = A j i := by
                have := congr_fun (congr_fun hA j) i
                simpa [transpose_apply] using this
              rw [hij]
            rw [heq]
            exact hM j
          exact mul_le_mul_of_nonneg_right hcol (sq_nonneg _)
      _ = (M * ‖x‖) ^ 2 := by
          rw [← Finset.mul_sum]
          rw [show (M * ‖x‖) ^ 2 = M * (M * ∑ i : n, (x.ofLp i) ^ 2) by
            rw [mul_pow, EuclideanSpace.norm_sq_eq]
            simp only [Real.norm_eq_abs, sq_abs]
            ring]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hM0 (norm_nonneg _))).2

/-- **Schur's test** on nonempty index types: `0 ≤ M` is automatic from row sums. -/
theorem l2OpNorm_le_of_symm_rowSum_of_nonempty [Nonempty n] {A : Matrix n n ℝ} (hA : Aᵀ = A)
    {M : ℝ} (hM : ∀ i : n, ∑ j : n, |A i j| ≤ M) : l2OpNorm A ≤ M := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i₀ j)).trans (hM i₀)
  exact l2OpNorm_le_of_symm_rowSum hA hM0 hM

end L2OpNormProps

section FrobeniusNormSqProps

theorem frobeniusNormSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNormSq (0 : Matrix m n ℝ) = 0 := by
  simp

theorem frobeniusNormSq_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq (-A) = frobeniusNormSq A := by
  simp

theorem frobeniusNormSq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobeniusNormSq Aᵀ = frobeniusNormSq A := by
  rw [frobeniusNormSq_real_eq, frobeniusNormSq_real_eq, Finset.sum_comm]
  rfl

theorem frobeniusNormSq_one {n : Type*} [Fintype n] [DecidableEq n] :
    frobeniusNormSq (1 : Matrix n n ℝ) = (Fintype.card n : ℝ) := by
  rw [frobeniusNormSq_real_eq]
  have hrow : ∀ i : n, ∑ j : n, ((1 : Matrix n n ℝ) i j) ^ 2 = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Matrix.one_apply_ne hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem frobeniusNormSq_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusNormSq (A + B) ≤ 2 * frobeniusNormSq A + 2 * frobeniusNormSq B := by
  rw [frobeniusNormSq_real_eq, frobeniusNormSq_real_eq, frobeniusNormSq_real_eq,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.add_apply]
  nlinarith [sq_nonneg (A i j - B i j)]

theorem frobeniusNormSq_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusNormSq (A - B) ≤ 2 * frobeniusNormSq A + 2 * frobeniusNormSq B := by
  rw [sub_eq_add_neg, ← frobeniusNormSq_neg B]
  exact frobeniusNormSq_add_le A (-B)

theorem frobeniusNormSq_mul_le_l2OpNorm_sq_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    frobeniusNormSq (A * B) ≤ l2OpNorm A ^ 2 * frobeniusNormSq B := by
  rw [frobeniusNormSq_real_eq, frobeniusNormSq_real_eq,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ ((A * B) i j) ^ 2),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ (B i j) ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let b : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ B i j)
  have hb_norm : ‖b‖ ^ 2 = ∑ i : n, (B i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [b, Real.norm_eq_abs, sq_abs]
  have hcol : ∑ i : n, ((A * B) i j) ^ 2 = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happ : (Matrix.toEuclideanCLM (𝕜 := ℝ) A b).ofLp i = (A * B) i j := by
      simp only [b, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_apply, Matrix.mul_apply]
      rfl
    rw [happ, Real.norm_eq_abs, sq_abs]
  rw [hcol, ← hb_norm]
  have hle := norm_toEuclideanCLM_le A b
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A b‖ ^ 2 ≤ (l2OpNorm A * ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact hsq.trans_eq (by ring)

theorem frobeniusNormSq_mul_le_mul_l2OpNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    frobeniusNormSq (A * B) ≤ frobeniusNormSq A * l2OpNorm B ^ 2 := by
  calc frobeniusNormSq (A * B)
      = frobeniusNormSq ((A * B)ᵀ) := (frobeniusNormSq_transpose _).symm
    _ = frobeniusNormSq (Bᵀ * Aᵀ) := by rw [transpose_mul]
    _ ≤ l2OpNorm Bᵀ ^ 2 * frobeniusNormSq Aᵀ := frobeniusNormSq_mul_le_l2OpNorm_sq_mul Bᵀ Aᵀ
    _ = frobeniusNormSq A * l2OpNorm B ^ 2 := by
        rw [l2OpNorm_transpose, frobeniusNormSq_transpose, mul_comm]

theorem frobeniusNormSq_le_card_mul_l2OpNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    frobeniusNormSq A ≤ (Fintype.card n : ℝ) * l2OpNorm A ^ 2 := by
  calc frobeniusNormSq A
      = frobeniusNormSq (A * 1) := by rw [Matrix.mul_one]
    _ ≤ l2OpNorm A ^ 2 * frobeniusNormSq (1 : Matrix n n ℝ) :=
        frobeniusNormSq_mul_le_l2OpNorm_sq_mul A 1
    _ = (Fintype.card n : ℝ) * l2OpNorm A ^ 2 := by rw [frobeniusNormSq_one, mul_comm]

theorem abs_trace_le_sqrt_card_mul_sqrt_frobeniusNormSq {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) :
    |A.trace| ≤ Real.sqrt (Fintype.card n : ℝ) * Real.sqrt (frobeniusNormSq A) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have habs0 : |A.trace| ≤ ∑ i : n, |A i i| := by
    simpa [Matrix.trace, Matrix.diag_apply] using
      (Finset.abs_sum_le_sum_abs (fun i : n ↦ A i i) Finset.univ)
  have habs : |A.trace| ^ 2 ≤ (∑ i : n, |A i i|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs0 2
  have hcs : (∑ i : n, |A i i|) ^ 2 ≤ (Fintype.card n : ℝ) * ∑ i : n, (A i i) ^ 2 := by
    simpa [sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : n ↦ |A i i|))
  have hdiag : ∑ i : n, (A i i) ^ 2 ≤ frobeniusNormSq A := by
    rw [frobeniusNormSq_real_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Finset.single_le_sum (f := fun j : n ↦ (A i j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact habs.trans (hcs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)))

end FrobeniusNormSqProps

section FrobeniusBridge

open scoped Matrix.Norms.Frobenius

private lemma frobeniusNormSq_eq_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobeniusNormSq A = ‖A‖ ^ 2 := by
  have hsum : (∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) = frobeniusNormSq A := by
    simp
  calc frobeniusNormSq A
      = (frobeniusNormSq A ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast]
        simp only [Nat.cast_ofNat]
        rw [← Real.rpow_mul (frobeniusNormSq_nonneg A)]
        norm_num
    _ = ‖A‖ ^ 2 := by
        rw [frobenius_norm_def]
        congr 2
        exact hsum.symm

theorem frobeniusNormSq_eq_sum_sq_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    frobeniusNormSq M = ∑ k : Fin (Fintype.card n), hM.eigenvalues₀ k ^ 2 := by
  rw [frobeniusNormSq_eq_frobenius_norm_sq, frobenius_norm_sq_eq_sum_sq_eigenvalues₀ hM]

theorem IsHermitian.sum_sq_eigenvalues₀_sub_le_frobeniusNormSq
    {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ k : Fin (Fintype.card n), (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2 ≤
      frobeniusNormSq (A - B) := by
  rw [frobeniusNormSq_eq_frobenius_norm_sq]
  exact hA.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hB

/-- **Hoffman–Wielandt sorted-eigenvalue Frobenius perturbation inequality** on `Fin n`:
`∑ k : Fin n, (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2 ≤ frobeniusNormSq (A - B)`. -/
theorem sum_sq_eigenvalues₀_sub_le_frobeniusNormSq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ k : Fin n,
        (hA.eigenvalues₀ (k.cast (Fintype.card_fin n).symm) -
          hB.eigenvalues₀ (k.cast (Fintype.card_fin n).symm)) ^ 2 ≤
      frobeniusNormSq (A - B) := by
  have h := hA.sum_sq_eigenvalues₀_sub_le_frobeniusNormSq hB
  have hcomp :
      ∑ k : Fin n,
          (hA.eigenvalues₀ (k.cast (Fintype.card_fin n).symm) -
            hB.eigenvalues₀ (k.cast (Fintype.card_fin n).symm)) ^ 2 =
        ∑ m : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ m - hB.eigenvalues₀ m) ^ 2 :=
    Equiv.sum_comp (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
      (fun m ↦ (hA.eigenvalues₀ m - hB.eigenvalues₀ m) ^ 2)
  exact hcomp.trans_le h

end FrobeniusBridge

end Norms

/-! ### 2. Real Orthogonal DFT and Grid Circulant Matrices -/

section RealDFT

/-- Real orthogonal Discrete Fourier Transform matrix `Matrix.realDFT n` of order `n`
(Brockwell & Davis (4.5.4)). -/
def realDFT (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i t : Fin n ↦
    if i.val = 0 then 1 / Real.sqrt (n : ℝ)
    else if Even n ∧ i.val = n - 1 then (-1 : ℝ) ^ t.val / Real.sqrt (n : ℝ)
    else if i.val % 2 = 1 then
      Real.sqrt (2 / (n : ℝ)) *
        Real.cos (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (n : ℝ))
    else
      Real.sqrt (2 / (n : ℝ)) *
        Real.sin (2 * Real.pi * ((i.val / 2 : ℕ) : ℝ) * (t.val : ℝ) / (n : ℝ))

theorem realDFT_def (n : ℕ) :
    realDFT n = Matrix.of fun i t : Fin n ↦
      if i.val = 0 then 1 / Real.sqrt (n : ℝ)
      else if Even n ∧ i.val = n - 1 then (-1 : ℝ) ^ t.val / Real.sqrt (n : ℝ)
      else if i.val % 2 = 1 then
        Real.sqrt (2 / (n : ℝ)) *
          Real.cos (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (n : ℝ))
      else
        Real.sqrt (2 / (n : ℝ)) *
          Real.sin (2 * Real.pi * ((i.val / 2 : ℕ) : ℝ) * (t.val : ℝ) / (n : ℝ)) := rfl

@[simp] theorem realDFT_apply_zero {n : ℕ} (hn : 0 < n) (t : Fin n) :
    realDFT n ⟨0, hn⟩ t = 1 / Real.sqrt (n : ℝ) := by
  simp [realDFT_def]

theorem realDFT_apply_cos {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (n - 1) / 2) (t : Fin n) :
    realDFT n ⟨2 * j - 1, by omega⟩ t =
      Real.sqrt (2 / (n : ℝ)) *
        Real.cos (2 * Real.pi * (j : ℝ) * (t.val : ℝ) / (n : ℝ)) := by
  rw [realDFT_def, of_apply]
  dsimp only
  split_ifs with h1 h2 h3
  · omega
  · obtain ⟨⟨m, rfl⟩, heq⟩ := h2; omega
  · rw [show (2 * j - 1 + 1) / 2 = j by omega]
  · omega

theorem realDFT_apply_sin {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (n - 1) / 2) (t : Fin n) :
    realDFT n ⟨2 * j, by omega⟩ t =
      Real.sqrt (2 / (n : ℝ)) *
        Real.sin (2 * Real.pi * (j : ℝ) * (t.val : ℝ) / (n : ℝ)) := by
  rw [realDFT_def, of_apply]
  dsimp only
  split_ifs with h1 h2 h3
  · omega
  · obtain ⟨⟨m, rfl⟩, heq⟩ := h2; omega
  · omega
  · rw [show (2 * j) / 2 = j by omega]

theorem realDFT_apply_nyquist {n : ℕ} (hn : 0 < n) (heven : Even n) (t : Fin n) :
    realDFT n ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ t =
      (-1 : ℝ) ^ t.val / Real.sqrt (n : ℝ) := by
  rw [realDFT_def, of_apply]
  dsimp only
  obtain ⟨m, rfl⟩ := heven
  split_ifs with h1 h2 h3
  · omega
  · rfl
  · exact absurd ⟨⟨m, rfl⟩, rfl⟩ h2
  · exact absurd ⟨⟨m, rfl⟩, rfl⟩ h2

private lemma sum_exp_grid {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ t ∈ Finset.range n,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (n : ℂ)) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ))
  have hpow : ∀ t : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (n : ℂ)) = ω ^ t := fun t ↦ by
    dsimp only [ω]
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have homega_iff : ω = 1 ↔ (n : ℤ) ∣ m := by
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : (m : ℂ) * (2 * Real.pi * Complex.I) =
          ((k : ℂ) * (n : ℂ)) * (2 * Real.pi * Complex.I) := by
        calc (m : ℂ) * (2 * Real.pi * Complex.I)
            = (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) * (n : ℂ) := by
              field_simp [hnC]
          _ = (k * (2 * Real.pi * Complex.I)) * (n : ℂ) := by rw [hk]
          _ = ((k : ℂ) * (n : ℂ)) * (2 * Real.pi * Complex.I) := by ring
      have h2 : (m : ℂ) = ((k * n : ℤ) : ℂ) := by
        push_cast
        exact mul_right_cancel₀ h2piI h1
      exact (Int.cast_injective h2).trans (mul_comm k n)
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      push_cast
      field_simp [hnC]
  split_ifs with hdiv
  · rw [homega_iff.mpr hdiv]
    simp
  · have hne : ω ≠ 1 := fun h ↦ hdiv (homega_iff.mp h)
    rw [geom_sum_eq hne n]
    have hwn : ω ^ n = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_natCast_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hnC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hwn, sub_self, zero_div]

theorem sum_cos_grid {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ t : Fin n, Real.cos (2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (n : ℝ)) =
      if (n : ℤ) ∣ m then (n : ℝ) else 0 := by
  have hre := congrArg Complex.re (sum_exp_grid hn m)
  rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range] at hre
  have hterm : ∀ t : Fin n,
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t.val : ℂ) / (n : ℂ))).re =
        Real.cos (2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (n : ℝ)) := fun t ↦ by
    have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (t.val : ℂ) / (n : ℂ) =
        (((2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  simp_rw [hterm] at hre
  rw [hre]
  split_ifs <;> simp

private lemma sum_sin_grid {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ t : Fin n, Real.sin (2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (n : ℝ)) = 0 := by
  have him := congrArg Complex.im (sum_exp_grid hn m)
  rw [Complex.im_sum, ← Fin.sum_univ_eq_sum_range] at him
  have hterm : ∀ t : Fin n,
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t.val : ℂ) / (n : ℂ))).im =
        Real.sin (2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (n : ℝ)) := fun t ↦ by
    have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (t.val : ℂ) / (n : ℂ) =
        (((2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, Complex.cos_ofReal_im, Complex.sin_ofReal_re, zero_add]
  simp_rw [hterm] at him
  rw [him]
  split_ifs <;> simp

private lemma sum_cos_mul_cos_grid {n : ℕ} (hn : 0 < n) (j₁ j₂ : ℕ) :
    ∑ t : Fin n,
        Real.cos (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) *
          Real.cos (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) =
      (1 / 2 : ℝ) * ((if (n : ℤ) ∣ ((j₁ : ℤ) - j₂) then (n : ℝ) else 0) +
        (if (n : ℤ) ∣ ((j₁ : ℤ) + j₂) then (n : ℝ) else 0)) := by
  have hprod : ∀ t : Fin n,
      Real.cos (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) *
        Real.cos (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) =
      (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (((j₁ : ℤ) - j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ)) +
        Real.cos (2 * Real.pi * (((j₁ : ℤ) + j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ))) := fun t ↦ by
    have h1 : 2 * Real.pi * (((j₁ : ℤ) - j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ) =
        2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ) -
          2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ) := by
      push_cast; ring
    have h2 : 2 * Real.pi * (((j₁ : ℤ) + j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ) =
        2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ) +
          2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ) := by
      push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod, ← Finset.mul_sum, Finset.sum_add_distrib, sum_cos_grid hn]

private lemma sum_sin_mul_sin_grid {n : ℕ} (hn : 0 < n) (j₁ j₂ : ℕ) :
    ∑ t : Fin n,
        Real.sin (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) *
          Real.sin (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) =
      (1 / 2 : ℝ) * ((if (n : ℤ) ∣ ((j₁ : ℤ) - j₂) then (n : ℝ) else 0) -
        (if (n : ℤ) ∣ ((j₁ : ℤ) + j₂) then (n : ℝ) else 0)) := by
  have hprod : ∀ t : Fin n,
      Real.sin (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) *
        Real.sin (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) =
      (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (((j₁ : ℤ) - j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ)) -
        Real.cos (2 * Real.pi * (((j₁ : ℤ) + j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ))) := fun t ↦ by
    have h1 : 2 * Real.pi * (((j₁ : ℤ) - j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ) =
        2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ) -
          2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ) := by
      push_cast; ring
    have h2 : 2 * Real.pi * (((j₁ : ℤ) + j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ) =
        2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ) +
          2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ) := by
      push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_cos_grid hn]

private lemma sum_cos_mul_sin_grid {n : ℕ} (hn : 0 < n) (j₁ j₂ : ℕ) :
    ∑ t : Fin n,
        Real.cos (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) *
          Real.sin (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) = 0 := by
  have hprod : ∀ t : Fin n,
      Real.cos (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) *
        Real.sin (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) =
      (1 / 2 : ℝ) * (Real.sin (2 * Real.pi * (((j₁ : ℤ) + j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ)) -
        Real.sin (2 * Real.pi * (((j₁ : ℤ) - j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ))) := fun t ↦ by
    have h1 : 2 * Real.pi * (((j₁ : ℤ) + j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ) =
        2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ) +
          2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ) := by
      push_cast; ring
    have h2 : 2 * Real.pi * (((j₁ : ℤ) - j₂ : ℤ) : ℝ) * (t.val : ℝ) / (n : ℝ) =
        2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ) -
          2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ) := by
      push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [hprod, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_sin_grid hn, sub_zero, mul_zero]

private def dftRowKey (n : ℕ) (i : Fin n) : Bool × ℕ :=
  if i.val = 0 then (false, 0)
  else if Even n ∧ i.val = n - 1 then (false, n / 2)
  else if i.val % 2 = 1 then (false, (i.val + 1) / 2)
  else (true, i.val / 2)

private def dftRowKeyInv (n : ℕ) (k : Bool × ℕ) : ℕ :=
  if k.1 then 2 * k.2
  else if k.2 = 0 then 0
  else if Even n ∧ k.2 = n / 2 then n - 1
  else 2 * k.2 - 1

private lemma dftRowKeyInv_dftRowKey (n : ℕ) (i : Fin n) :
    dftRowKeyInv n (dftRowKey n i) = i.val := by
  have hilt := i.isLt
  by_cases h0 : i.val = 0
  · simp [dftRowKey, dftRowKeyInv, h0]
  · by_cases hnyq : Even n ∧ i.val = n - 1
    · obtain ⟨⟨m, rfl⟩, heq⟩ := hnyq
      have hm1 : 1 ≤ m := by omega
      have hdiv : (m + m) / 2 = m := by omega
      have hev : Even (m + m) := ⟨m, rfl⟩
      have hne0 : m + m - 1 ≠ 0 := by omega
      simp [dftRowKey, dftRowKeyInv, heq, hev, hdiv, hne0]
      omega
    · by_cases hodd : i.val % 2 = 1
      · simp only [dftRowKey, dftRowKeyInv, h0, hnyq, hodd, ↓reduceIte, Bool.false_eq_true]
        have hne0 : (i.val + 1) / 2 ≠ 0 := by omega
        have hnenyq : ¬(Even n ∧ (i.val + 1) / 2 = n / 2) := by
          rintro ⟨⟨m, rfl⟩, heq⟩
          exact hnyq ⟨⟨m, rfl⟩, by omega⟩
        simp [hne0, hnenyq]
        omega
      · simp only [dftRowKey, dftRowKeyInv, h0, hnyq, hodd, ↓reduceIte]
        omega

private lemma dftRowKey_injective (n : ℕ) : Function.Injective (dftRowKey n) :=
  fun i₁ i₂ h ↦ Fin.ext <| by
    rw [← dftRowKeyInv_dftRowKey n i₁, ← dftRowKeyInv_dftRowKey n i₂, h]

private lemma realDFT_apply_of_dftRowKey_false {n : ℕ} (hn : 0 < n) {i : Fin n}
    (hb : (dftRowKey n i).1 = false) (t : Fin n) :
    (dftRowKey n i).2 ≤ n / 2 ∧
      realDFT n i t =
        (if (dftRowKey n i).2 = 0 ∨ (Even n ∧ (dftRowKey n i).2 = n / 2) then
          1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))) *
          Real.cos (2 * Real.pi * ((dftRowKey n i).2 : ℝ) * (t.val : ℝ) / (n : ℝ)) := by
  have hilt := i.isLt
  by_cases h0 : i.val = 0
  · simp only [dftRowKey, h0, ↓reduceIte, true_or]
    have hi : i = ⟨0, hn⟩ := Fin.ext h0
    rw [hi, realDFT_apply_zero hn t]
    simp
  · by_cases hnyq : Even n ∧ i.val = n - 1
    · obtain ⟨⟨m, rfl⟩, heq⟩ := hnyq
      have hm1 : 1 ≤ m := by omega
      have hdiv : (m + m) / 2 = m := by omega
      have hev : Even (m + m) := ⟨m, rfl⟩
      have hne0 : m + m - 1 ≠ 0 := by omega
      simp only [dftRowKey, heq, hev, and_self, ↓reduceIte, hdiv, hne0, or_true]
      refine ⟨by omega, ?_⟩
      have hi : i = ⟨m + m - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext heq
      rw [hi, realDFT_apply_nyquist hn ⟨m, rfl⟩ t]
      have hcos : Real.cos (2 * Real.pi * (m : ℝ) * (t.val : ℝ) / ((m + m : ℕ) : ℝ)) =
          (-1 : ℝ) ^ t.val := by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : 2 * Real.pi * (m : ℝ) * (t.val : ℝ) / ((m + m : ℕ) : ℝ) =
            (t.val : ℝ) * Real.pi := by
          push_cast; field_simp [hm0]; ring
        rw [harg, Real.cos_nat_mul_pi]
      rw [hcos, div_eq_mul_inv, one_div, mul_comm]
    · by_cases hodd : i.val % 2 = 1
      · simp only [dftRowKey, h0, hnyq, hodd, ↓reduceIte]
        let j := (i.val + 1) / 2
        have hj1 : 1 ≤ j := by omega
        have hj2 : j ≤ (n - 1) / 2 := by
          by_cases hev : Even n
          · obtain ⟨m, rfl⟩ := hev
            have hik : i.val ≠ m + m - 1 := fun h ↦ hnyq ⟨⟨m, rfl⟩, h⟩
            omega
          · rw [Nat.not_even_iff_odd] at hev
            obtain ⟨m, rfl⟩ := hev; omega
        have hnot : ¬(j = 0 ∨ (Even n ∧ j = n / 2)) := by
          rintro (h | ⟨⟨m, rfl⟩, h⟩) <;> omega
        simp only [j, hnot, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        have hij : i = ⟨2 * j - 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have happ := realDFT_apply_cos hj1 hj2 t
        rw [hij]
        dsimp only
        rw [show (2 * j - 1 + 1) / 2 = j by omega]
        exact happ
      · simp only [dftRowKey, h0, hnyq, hodd, ↓reduceIte] at hb
        exact absurd hb (by decide)

private lemma realDFT_apply_of_dftRowKey_true {n : ℕ} (hn : 0 < n) {i : Fin n}
    (hb : (dftRowKey n i).1 = true) (t : Fin n) :
    1 ≤ (dftRowKey n i).2 ∧ 2 * (dftRowKey n i).2 < n ∧
      realDFT n i t = Real.sqrt (2 / (n : ℝ)) *
        Real.sin (2 * Real.pi * ((dftRowKey n i).2 : ℝ) * (t.val : ℝ) / (n : ℝ)) := by
  have hilt := i.isLt
  by_cases h0 : i.val = 0
  · simp only [dftRowKey, h0, ↓reduceIte] at hb
    exact absurd hb (by decide)
  · by_cases hnyq : Even n ∧ i.val = n - 1
    · have hne0 : n - 1 ≠ 0 := fun h ↦ h0 (hnyq.2.trans h)
      simp only [dftRowKey, hnyq.2, hnyq.1, and_self, hne0, ↓reduceIte] at hb
      exact absurd hb (by decide)
    · by_cases hodd : i.val % 2 = 1
      · simp only [dftRowKey, h0, hnyq, hodd, ↓reduceIte] at hb
        exact absurd hb (by decide)
      · simp only [dftRowKey, h0, hnyq, hodd, ↓reduceIte]
        let j := i.val / 2
        have hj1 : 1 ≤ j := by omega
        have hj2 : j ≤ (n - 1) / 2 := by
          by_cases hev : Even n
          · obtain ⟨m, rfl⟩ := hev; omega
          · rw [Nat.not_even_iff_odd] at hev
            obtain ⟨m, rfl⟩ := hev; omega
        refine ⟨hj1, by omega, ?_⟩
        have hij : i = ⟨2 * j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have happ := realDFT_apply_sin hj1 hj2 t
        rw [hij]
        dsimp only
        rw [show (2 * j) / 2 = j by omega]
        exact happ

private lemma int_dvd_sub_iff_eq_of_le {n j₁ j₂ : ℕ} (hn : 0 < n)
    (hj₁ : j₁ ≤ n / 2) (hj₂ : j₂ ≤ n / 2) :
    ((n : ℤ) ∣ ((j₁ : ℤ) - j₂)) ↔ j₁ = j₂ := by
  constructor
  · rintro ⟨k, hk⟩
    have hlt : -(n : ℤ) < (j₁ : ℤ) - j₂ ∧ (j₁ : ℤ) - j₂ < (n : ℤ) := by omega
    rw [hk] at hlt
    have hk0 : k = 0 := by nlinarith
    subst hk0
    omega
  · rintro rfl
    simp

private lemma int_dvd_add_iff_of_le {n j₁ j₂ : ℕ} (hn : 0 < n)
    (hj₁ : j₁ ≤ n / 2) (hj₂ : j₂ ≤ n / 2) :
    ((n : ℤ) ∣ ((j₁ : ℤ) + j₂)) ↔
      (j₁ = 0 ∧ j₂ = 0) ∨ (Even n ∧ j₁ = n / 2 ∧ j₂ = n / 2) := by
  constructor
  · rintro ⟨k, hk⟩
    have hle : 0 ≤ (j₁ : ℤ) + j₂ ∧ (j₁ : ℤ) + j₂ ≤ (n : ℤ) := by omega
    rw [hk] at hle
    have hk01 : k = 0 ∨ k = 1 := by
      have hk0 : 0 ≤ k := by nlinarith
      have hk1 : k ≤ 1 := by nlinarith
      omega
    rcases hk01 with rfl | rfl
    · left; omega
    · right
      exact ⟨⟨n / 2, by omega⟩, by omega, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨⟨m, rfl⟩, rfl, rfl⟩)
    · simp
    · exact ⟨1, by omega⟩

private lemma realDFT_inner_cos_sin {n : ℕ} (hn : 0 < n) {i₁ i₂ : Fin n}
    (hb₁ : (dftRowKey n i₁).1 = false) (hb₂ : (dftRowKey n i₂).1 = true) :
    ∑ t : Fin n, realDFT n i₁ t * realDFT n i₂ t = 0 := by
  set j₁ := (dftRowKey n i₁).2
  set j₂ := (dftRowKey n i₂).2
  set w₁ := if j₁ = 0 ∨ (Even n ∧ j₁ = n / 2) then 1 / Real.sqrt (n : ℝ)
    else Real.sqrt (2 / (n : ℝ))
  have hf₁ : ∀ t : Fin n, realDFT n i₁ t =
      w₁ * Real.cos (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) :=
    fun t ↦ (realDFT_apply_of_dftRowKey_false hn hb₁ t).2
  have hf₂ : ∀ t : Fin n, realDFT n i₂ t =
      Real.sqrt (2 / (n : ℝ)) * Real.sin (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) :=
    fun t ↦ (realDFT_apply_of_dftRowKey_true hn hb₂ t).2.2
  simp_rw [hf₁, hf₂]
  have hpull :
      ∑ t : Fin n,
        (w₁ * Real.cos (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ))) *
          (Real.sqrt (2 / (n : ℝ)) *
            Real.sin (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ))) =
        (w₁ * Real.sqrt (2 / (n : ℝ))) * ∑ t : Fin n,
          Real.cos (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) *
            Real.sin (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hpull, sum_cos_mul_sin_grid hn, mul_zero]

/-- Orthogonality of `Matrix.realDFT n`: `realDFT n * (realDFT n)ᵀ = 1`. -/
theorem realDFT_mul_transpose_self (n : ℕ) : realDFT n * (realDFT n)ᵀ = 1 := by
  ext i₁ i₂
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact i₁.elim0
  rw [Matrix.mul_apply]
  simp_rw [transpose_apply]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  cases hb₁ : (dftRowKey n i₁).1 <;> cases hb₂ : (dftRowKey n i₂).1
  · set j₁ := (dftRowKey n i₁).2
    set j₂ := (dftRowKey n i₂).2
    have hj₁ : j₁ ≤ n / 2 := (realDFT_apply_of_dftRowKey_false hn hb₁ ⟨0, hn⟩).1
    have hj₂ : j₂ ≤ n / 2 := (realDFT_apply_of_dftRowKey_false hn hb₂ ⟨0, hn⟩).1
    have hf₁ : ∀ t : Fin n, realDFT n i₁ t =
        (if j₁ = 0 ∨ (Even n ∧ j₁ = n / 2) then 1 / Real.sqrt (n : ℝ)
          else Real.sqrt (2 / (n : ℝ))) *
          Real.cos (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) :=
      fun t ↦ (realDFT_apply_of_dftRowKey_false hn hb₁ t).2
    have hf₂ : ∀ t : Fin n, realDFT n i₂ t =
        (if j₂ = 0 ∨ (Even n ∧ j₂ = n / 2) then 1 / Real.sqrt (n : ℝ)
          else Real.sqrt (2 / (n : ℝ))) *
          Real.cos (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) :=
      fun t ↦ (realDFT_apply_of_dftRowKey_false hn hb₂ t).2
    simp_rw [hf₁, hf₂]
    have hpull :
        ∑ t : Fin n,
          ((if j₁ = 0 ∨ (Even n ∧ j₁ = n / 2) then 1 / Real.sqrt (n : ℝ)
            else Real.sqrt (2 / (n : ℝ))) *
            Real.cos (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ))) *
          ((if j₂ = 0 ∨ (Even n ∧ j₂ = n / 2) then 1 / Real.sqrt (n : ℝ)
            else Real.sqrt (2 / (n : ℝ))) *
            Real.cos (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ))) =
          ((if j₁ = 0 ∨ (Even n ∧ j₁ = n / 2) then 1 / Real.sqrt (n : ℝ)
            else Real.sqrt (2 / (n : ℝ))) *
           (if j₂ = 0 ∨ (Even n ∧ j₂ = n / 2) then 1 / Real.sqrt (n : ℝ)
            else Real.sqrt (2 / (n : ℝ)))) * ∑ t : Fin n,
            Real.cos (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) *
              Real.cos (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hpull, sum_cos_mul_cos_grid hn]
    simp_rw [int_dvd_sub_iff_eq_of_le hn hj₁ hj₂, int_dvd_add_iff_of_le hn hj₁ hj₂]
    by_cases hj : j₁ = j₂
    · have hi_eq : i₁ = i₂ := dftRowKey_injective n (Prod.ext (hb₁.trans hb₂.symm) hj)
      subst hi_eq
      rw [Matrix.one_apply_eq]
      have hj_eq : j₂ = j₁ := hj.symm
      rw [hj_eq]
      have hadd_eq :
          ((j₁ = 0 ∧ j₁ = 0) ∨ (Even n ∧ j₁ = n / 2 ∧ j₁ = n / 2)) ↔
            (j₁ = 0 ∨ (Even n ∧ j₁ = n / 2)) := by
        tauto
      simp only [↓reduceIte, hadd_eq]
      by_cases hsp : j₁ = 0 ∨ (Even n ∧ j₁ = n / 2)
      · simp only [hsp, ↓reduceIte]
        have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [hn_pos.ne']
        rw [hsq]
        ring
      · simp only [hsp, ↓reduceIte, add_zero]
        have hsq : Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        calc (Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ))) * ((1 / 2 : ℝ) * (n : ℝ))
            = (2 / (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ)) := by rw [hsq]
          _ = 1 := by field_simp [hn_pos.ne']
    · have hi_ne : i₁ ≠ i₂ := fun h ↦ hj (congrArg (fun x ↦ (dftRowKey n x).2) h)
      rw [Matrix.one_apply_ne hi_ne]
      have hadd_ne : ¬((j₁ = 0 ∧ j₂ = 0) ∨ (Even n ∧ j₁ = n / 2 ∧ j₂ = n / 2)) := by
        rintro (⟨h01, h02⟩ | ⟨_, hhalf1, hhalf2⟩) <;> exact hj (by omega)
      simp [hj, hadd_ne]
  · have hi_ne : i₁ ≠ i₂ := fun h ↦ by
      have := congrArg (fun x ↦ (dftRowKey n x).1) h
      rw [hb₁, hb₂] at this
      exact absurd this (by decide)
    rw [Matrix.one_apply_ne hi_ne, realDFT_inner_cos_sin hn hb₁ hb₂]
  · have hi_ne : i₁ ≠ i₂ := fun h ↦ by
      have := congrArg (fun x ↦ (dftRowKey n x).1) h
      rw [hb₁, hb₂] at this
      exact absurd this (by decide)
    rw [Matrix.one_apply_ne hi_ne]
    simp_rw [mul_comm (realDFT n i₁ _)]
    exact realDFT_inner_cos_sin hn hb₂ hb₁
  · set j₁ := (dftRowKey n i₁).2
    set j₂ := (dftRowKey n i₂).2
    obtain ⟨hj₁1, hj₁2, _⟩ := realDFT_apply_of_dftRowKey_true hn hb₁ ⟨0, hn⟩
    obtain ⟨hj₂1, hj₂2, _⟩ := realDFT_apply_of_dftRowKey_true hn hb₂ ⟨0, hn⟩
    change 1 ≤ j₁ at hj₁1
    change 2 * j₁ < n at hj₁2
    change 1 ≤ j₂ at hj₂1
    change 2 * j₂ < n at hj₂2
    have hf₁ : ∀ t : Fin n, realDFT n i₁ t =
        Real.sqrt (2 / (n : ℝ)) * Real.sin (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) :=
      fun t ↦ (realDFT_apply_of_dftRowKey_true hn hb₁ t).2.2
    have hf₂ : ∀ t : Fin n, realDFT n i₂ t =
        Real.sqrt (2 / (n : ℝ)) * Real.sin (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) :=
      fun t ↦ (realDFT_apply_of_dftRowKey_true hn hb₂ t).2.2
    simp_rw [hf₁, hf₂]
    have hpull :
        ∑ t : Fin n,
          (Real.sqrt (2 / (n : ℝ)) *
            Real.sin (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ))) *
            (Real.sqrt (2 / (n : ℝ)) *
              Real.sin (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ))) =
          (Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ))) * ∑ t : Fin n,
            Real.sin (2 * Real.pi * (j₁ : ℝ) * (t.val : ℝ) / (n : ℝ)) *
              Real.sin (2 * Real.pi * (j₂ : ℝ) * (t.val : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hsq : Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    rw [hpull, hsq, sum_sin_mul_sin_grid hn]
    have hj₁_le : j₁ ≤ n / 2 := by omega
    have hj₂_le : j₂ ≤ n / 2 := by omega
    simp_rw [int_dvd_sub_iff_eq_of_le hn hj₁_le hj₂_le,
      int_dvd_add_iff_of_le hn hj₁_le hj₂_le]
    have hadd0 : ¬((j₁ = 0 ∧ j₂ = 0) ∨ (Even n ∧ j₁ = n / 2 ∧ j₂ = n / 2)) := by
      rintro (⟨h0, _⟩ | ⟨⟨m, rfl⟩, hhalf, _⟩) <;> omega
    simp only [hadd0, ↓reduceIte, sub_zero]
    by_cases hj : j₁ = j₂
    · have hi_eq : i₁ = i₂ := dftRowKey_injective n (Prod.ext (hb₁.trans hb₂.symm) hj)
      subst hi_eq
      rw [Matrix.one_apply_eq]
      have hj_eq : j₂ = j₁ := hj.symm
      rw [hj_eq]
      simp only [↓reduceIte]
      field_simp [hn_pos.ne']
    · have hi_ne : i₁ ≠ i₂ := fun h ↦ hj (congrArg (fun x ↦ (dftRowKey n x).2) h)
      rw [Matrix.one_apply_ne hi_ne]
      simp [hj]

/-- Orthogonality of `Matrix.realDFT n`: `(realDFT n)ᵀ * realDFT n = 1`. -/
theorem realDFT_transpose_mul_self (n : ℕ) : (realDFT n)ᵀ * realDFT n = 1 :=
  mul_eq_one_comm.mp (realDFT_mul_transpose_self n)

/-- Normalized frequency grid node in `[0, 1]` corresponding to row `i : Fin n` of
`Matrix.realDFT n`. -/
def freqGridNode (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 then 0
  else if Even n ∧ i.val = n - 1 then 1
  else if i.val % 2 = 1 then 2 * (((i.val + 1) / 2 : ℕ) : ℝ) / (n : ℝ)
  else 2 * ((i.val / 2 : ℕ) : ℝ) / (n : ℝ)

theorem freqGridNode_mem_Icc (n : ℕ) (i : Fin n) :
    freqGridNode n i ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [freqGridNode]
  have hilt := i.isLt
  split_ifs with h0 hnyq hodd
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨by positivity, ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [div_le_one hn_pos]
    have hnat : 2 * ((i.val + 1) / 2) ≤ n := by
      by_cases hev : Even n
      · obtain ⟨m, rfl⟩ := hev
        have hne : i.val ≠ m + m - 1 := fun h ↦ hnyq ⟨⟨m, rfl⟩, h⟩
        omega
      · rw [Nat.not_even_iff_odd] at hev
        obtain ⟨m, rfl⟩ := hev
        omega
    exact_mod_cast hnat
  · refine ⟨by positivity, ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [div_le_one hn_pos]
    have hnat : 2 * (i.val / 2) ≤ n := by omega
    exact_mod_cast hnat

/-- Diagonal matrix placing `ξ` at the normalized frequency grid nodes of `Matrix.realDFT n`. -/
def freqGridDiag (n : ℕ) (ξ : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i : Fin n ↦ ξ (freqGridNode n i))

theorem freqGridDiag_def (n : ℕ) (ξ : ℝ → ℝ) :
    freqGridDiag n ξ = diagonal (fun i : Fin n ↦ ξ (freqGridNode n i)) := rfl

@[simp] theorem freqGridDiag_apply_zero {n : ℕ} (hn : 0 < n) (ξ : ℝ → ℝ) :
    freqGridDiag n ξ ⟨0, hn⟩ ⟨0, hn⟩ = ξ 0 := by
  simp [freqGridDiag_def, freqGridNode]

theorem freqGridDiag_apply_cos {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (n - 1) / 2) (ξ : ℝ → ℝ) :
    freqGridDiag n ξ ⟨2 * j - 1, by omega⟩ ⟨2 * j - 1, by omega⟩ =
      ξ (2 * (j : ℝ) / (n : ℝ)) := by
  rw [freqGridDiag_def, diagonal_apply_eq]
  congr 1
  dsimp only [freqGridNode]
  split_ifs with h1 h2 h3
  · omega
  · obtain ⟨⟨m, rfl⟩, heq⟩ := h2; omega
  · rw [show (2 * j - 1 + 1) / 2 = j by omega]
  · omega

theorem freqGridDiag_apply_sin {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (n - 1) / 2) (ξ : ℝ → ℝ) :
    freqGridDiag n ξ ⟨2 * j, by omega⟩ ⟨2 * j, by omega⟩ =
      ξ (2 * (j : ℝ) / (n : ℝ)) := by
  rw [freqGridDiag_def, diagonal_apply_eq]
  congr 1
  dsimp only [freqGridNode]
  split_ifs with h1 h2 h3
  · omega
  · obtain ⟨⟨m, rfl⟩, heq⟩ := h2; omega
  · omega
  · rw [show (2 * j) / 2 = j by omega]

theorem freqGridDiag_apply_nyquist {n : ℕ} (hn : 0 < n) (heven : Even n) (ξ : ℝ → ℝ) :
    freqGridDiag n ξ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      ξ 1 := by
  rw [freqGridDiag_def, diagonal_apply_eq]
  congr 1
  dsimp only [freqGridNode]
  obtain ⟨m, rfl⟩ := heven
  split_ifs with h1 h2 h3
  · omega
  · rfl
  · exact absurd ⟨⟨m, rfl⟩, rfl⟩ h2
  · exact absurd ⟨⟨m, rfl⟩, rfl⟩ h2

@[simp] theorem freqGridDiag_add (n : ℕ) (ξ₁ ξ₂ : ℝ → ℝ) :
    freqGridDiag n (ξ₁ + ξ₂) = freqGridDiag n ξ₁ + freqGridDiag n ξ₂ := by
  ext i j
  simp [freqGridDiag_def, diagonal_apply]
  split_ifs <;> simp

@[simp] theorem freqGridDiag_mul (n : ℕ) (ξ₁ ξ₂ : ℝ → ℝ) :
    freqGridDiag n (ξ₁ * ξ₂) = freqGridDiag n ξ₁ * freqGridDiag n ξ₂ := by
  rw [freqGridDiag_def, freqGridDiag_def, freqGridDiag_def, diagonal_mul_diagonal]
  rfl

@[simp] theorem freqGridDiag_one (n : ℕ) :
    freqGridDiag n (fun _ ↦ 1) = 1 := by
  rw [freqGridDiag_def, diagonal_one]

@[simp] theorem freqGridDiag_smul (n : ℕ) (c : ℝ) (ξ : ℝ → ℝ) :
    freqGridDiag n (fun x ↦ c * ξ x) = c • freqGridDiag n ξ := by
  ext i j
  simp [freqGridDiag_def, diagonal_apply]

/-- Symmetric circulant matrix of order `n` generated by evaluating `ξ : ℝ → ℝ` on the DFT
frequency grid. -/
def circulantOfGrid (n : ℕ) (ξ : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (realDFT n)ᵀ * freqGridDiag n ξ * realDFT n

theorem circulantOfGrid_def (n : ℕ) (ξ : ℝ → ℝ) :
    circulantOfGrid n ξ = (realDFT n)ᵀ * freqGridDiag n ξ * realDFT n := rfl

@[simp] theorem circulantOfGrid_transpose (n : ℕ) (ξ : ℝ → ℝ) :
    (circulantOfGrid n ξ)ᵀ = circulantOfGrid n ξ := by
  rw [circulantOfGrid_def, transpose_mul, transpose_mul, transpose_transpose, freqGridDiag_def,
    diagonal_transpose, Matrix.mul_assoc]

theorem isHermitian_circulantOfGrid (n : ℕ) (ξ : ℝ → ℝ) :
    (circulantOfGrid n ξ).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, circulantOfGrid_transpose]

@[simp] theorem circulantOfGrid_add (n : ℕ) (ξ₁ ξ₂ : ℝ → ℝ) :
    circulantOfGrid n (ξ₁ + ξ₂) = circulantOfGrid n ξ₁ + circulantOfGrid n ξ₂ := by
  rw [circulantOfGrid_def, freqGridDiag_add, Matrix.mul_add, Matrix.add_mul]
  rfl

@[simp] theorem circulantOfGrid_sub (n : ℕ) (ξ₁ ξ₂ : ℝ → ℝ) :
    circulantOfGrid n (ξ₁ - ξ₂) = circulantOfGrid n ξ₁ - circulantOfGrid n ξ₂ := by
  ext i j
  simp only [circulantOfGrid_def, freqGridDiag_def, Matrix.sub_apply, Matrix.mul_apply,
    transpose_apply, diagonal_apply]
  simp [Finset.sum_sub_distrib, mul_sub, sub_mul]

@[simp] theorem circulantOfGrid_smul (n : ℕ) (c : ℝ) (ξ : ℝ → ℝ) :
    circulantOfGrid n (fun x ↦ c * ξ x) = c • circulantOfGrid n ξ := by
  rw [circulantOfGrid_def, freqGridDiag_smul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

@[simp] theorem circulantOfGrid_one (n : ℕ) :
    circulantOfGrid n (fun _ ↦ 1) = 1 := by
  rw [circulantOfGrid_def, freqGridDiag_one, Matrix.mul_one, realDFT_transpose_mul_self]

@[simp] theorem circulantOfGrid_mul (n : ℕ) (ξ₁ ξ₂ : ℝ → ℝ) :
    circulantOfGrid n (ξ₁ * ξ₂) = circulantOfGrid n ξ₁ * circulantOfGrid n ξ₂ := by
  rw [circulantOfGrid_def, freqGridDiag_mul]
  calc (realDFT n)ᵀ * (freqGridDiag n ξ₁ * freqGridDiag n ξ₂) * realDFT n
      = (realDFT n)ᵀ * (freqGridDiag n ξ₁ * 1 * freqGridDiag n ξ₂) * realDFT n := by
        rw [Matrix.mul_one]
    _ = (realDFT n)ᵀ * (freqGridDiag n ξ₁ * (realDFT n * (realDFT n)ᵀ) *
          freqGridDiag n ξ₂) * realDFT n := by
        rw [realDFT_mul_transpose_self]
    _ = ((realDFT n)ᵀ * freqGridDiag n ξ₁ * realDFT n) *
          ((realDFT n)ᵀ * freqGridDiag n ξ₂ * realDFT n) := by
        simp only [Matrix.mul_assoc]
    _ = circulantOfGrid n ξ₁ * circulantOfGrid n ξ₂ := rfl

theorem circulantOfGrid_inv (n : ℕ) (ξ : ℝ → ℝ)
    (hξ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ξ x ≠ 0) :
    (circulantOfGrid n ξ)⁻¹ = circulantOfGrid n (fun x ↦ (ξ x)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← circulantOfGrid_mul]
  have hdiag : freqGridDiag n (ξ * fun x ↦ (ξ x)⁻¹) = freqGridDiag n (fun _ ↦ 1) := by
    rw [freqGridDiag_def, freqGridDiag_def]
    congr 1
    funext i
    simp only [Pi.mul_apply]
    exact mul_inv_cancel₀ (hξ _ (freqGridNode_mem_Icc n i))
  rw [circulantOfGrid_def, hdiag, freqGridDiag_one, Matrix.mul_one, realDFT_transpose_mul_self]

private lemma norm_toEuclideanCLM_eq_of_transpose_mul_self {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U x‖ = ‖x‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    conv_lhs =>
      arg 1
      rw [← Matrix.vecMul_transpose U x.ofLp]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) U x), norm_nonneg x]

theorem l2OpNorm_circulantOfGrid_le (n : ℕ) (ξ : ℝ → ℝ) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |ξ x| ≤ M) :
    l2OpNorm (circulantOfGrid n ξ) ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg (ξ 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hQ : l2OpNorm (realDFT n) ≤ 1 := by
    refine l2OpNorm_le_of_bound zero_le_one fun x ↦ ?_
    rw [norm_toEuclideanCLM_eq_of_transpose_mul_self (realDFT_transpose_mul_self n), one_mul]
  have hQt : l2OpNorm (realDFT n)ᵀ ≤ 1 := by
    refine l2OpNorm_le_of_bound zero_le_one fun x ↦ ?_
    have hUtU : ((realDFT n)ᵀ)ᵀ * (realDFT n)ᵀ = 1 := by
      rw [transpose_transpose, realDFT_mul_transpose_self]
    rw [norm_toEuclideanCLM_eq_of_transpose_mul_self hUtU, one_mul]
  have hD : l2OpNorm (freqGridDiag n ξ) ≤ M := by
    refine l2OpNorm_le_of_bound hM0 fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (freqGridDiag n ξ) x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin n,
          ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (freqGridDiag n ξ) x).ofLp i‖ ^ 2 ≤
            M ^ 2 * ‖x.ofLp i‖ ^ 2 := fun i ↦ by
        rw [Matrix.ofLp_toEuclideanCLM, freqGridDiag_def, Matrix.mulVec_diagonal,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
        have hxi : |ξ (freqGridNode n i)| ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hM _ (freqGridNode_mem_Icc n i)) 2
        exact mul_le_mul_of_nonneg_right hxi (sq_nonneg _)
      calc ∑ i : Fin n, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (freqGridDiag n ξ) x).ofLp i‖ ^ 2
          ≤ ∑ i : Fin n, M ^ 2 * ‖x.ofLp i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (M * ‖x‖) ^ 2 := by
            rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
            ring
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hM0 (norm_nonneg _))).2
  rw [circulantOfGrid_def]
  calc l2OpNorm ((realDFT n)ᵀ * freqGridDiag n ξ * realDFT n)
      ≤ l2OpNorm ((realDFT n)ᵀ * freqGridDiag n ξ) * l2OpNorm (realDFT n) :=
        l2OpNorm_mul_le _ _
    _ ≤ (l2OpNorm (realDFT n)ᵀ * l2OpNorm (freqGridDiag n ξ)) * l2OpNorm (realDFT n) :=
        mul_le_mul_of_nonneg_right (l2OpNorm_mul_le _ _) (l2OpNorm_nonneg _)
    _ ≤ (1 * M) * 1 := by
        refine mul_le_mul ?_ hQ (l2OpNorm_nonneg _) (mul_nonneg zero_le_one hM0)
        exact mul_le_mul hQt hD (l2OpNorm_nonneg _) zero_le_one
    _ = M := by ring

theorem posDef_circulantOfGrid (n : ℕ) (ξ : ℝ → ℝ)
    (hξ : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < ξ x) :
    (circulantOfGrid n ξ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_circulantOfGrid n ξ) fun x hx ↦ ?_
  simp only [star_trivial]
  let y : Fin n → ℝ := realDFT n *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hx0 : x = 0 := by
      calc x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = ((realDFT n)ᵀ * realDFT n) *ᵥ x := by rw [realDFT_transpose_mul_self]
        _ = (realDFT n)ᵀ *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    exact hx hx0
  have hquad : dotProduct x (circulantOfGrid n ξ *ᵥ x) =
      ∑ i : Fin n, ξ (freqGridNode n i) * y i ^ 2 := by
    rw [circulantOfGrid_def, Matrix.mul_assoc]
    calc dotProduct x (((realDFT n)ᵀ * (freqGridDiag n ξ * realDFT n)) *ᵥ x)
        = dotProduct x ((realDFT n)ᵀ *ᵥ (freqGridDiag n ξ *ᵥ y)) := by
          simp only [y, Matrix.mulVec_mulVec]
      _ = dotProduct y (freqGridDiag n ξ *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = ∑ i : Fin n, ξ (freqGridNode n i) * y i ^ 2 := by
          simp only [dotProduct, freqGridDiag_def, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hξ _ (freqGridNode_mem_Icc n i)).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀,
      mul_pos (hξ _ (freqGridNode_mem_Icc n i₀)) (sq_pos_of_ne_zero hi₀)⟩

theorem det_circulantOfGrid_ne_zero (n : ℕ) (ξ : ℝ → ℝ)
    (hξ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ξ x ≠ 0) :
    (circulantOfGrid n ξ).det ≠ 0 := by
  have hmul : circulantOfGrid n ξ * circulantOfGrid n (fun x ↦ (ξ x)⁻¹) = 1 := by
    rw [← circulantOfGrid_mul]
    have hdiag : freqGridDiag n (ξ * fun x ↦ (ξ x)⁻¹) = freqGridDiag n (fun _ ↦ 1) := by
      rw [freqGridDiag_def, freqGridDiag_def]
      congr 1
      funext i
      simp only [Pi.mul_apply]
      exact mul_inv_cancel₀ (hξ _ (freqGridNode_mem_Icc n i))
    rw [circulantOfGrid_def, hdiag, freqGridDiag_one, Matrix.mul_one, realDFT_transpose_mul_self]
  exact Matrix.det_ne_zero_of_right_inverse hmul

theorem trace_circulantOfGrid (n : ℕ) (ξ : ℝ → ℝ) :
    (circulantOfGrid n ξ).trace = ∑ i : Fin n, ξ (freqGridNode n i) := by
  rw [circulantOfGrid_def, Matrix.trace_mul_cycle, realDFT_mul_transpose_self, Matrix.one_mul,
    freqGridDiag_def, Matrix.trace_diagonal]

theorem det_circulantOfGrid (n : ℕ) (ξ : ℝ → ℝ) :
    (circulantOfGrid n ξ).det = ∏ i : Fin n, ξ (freqGridNode n i) := by
  rw [circulantOfGrid_def, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    realDFT_transpose_mul_self, Matrix.det_one, one_mul, freqGridDiag_def, Matrix.det_diagonal]

private lemma freqGridNode_zero {n : ℕ} (hn : 0 < n) :
    freqGridNode n ⟨0, hn⟩ = 0 := by
  simp [freqGridNode]

private lemma freqGridNode_cos {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (n - 1) / 2) :
    freqGridNode n ⟨2 * j - 1, by omega⟩ = 2 * (j : ℝ) / (n : ℝ) := by
  dsimp only [freqGridNode]
  split_ifs with h1 h2 h3
  · omega
  · obtain ⟨⟨m, rfl⟩, heq⟩ := h2; omega
  · rw [show (2 * j - 1 + 1) / 2 = j by omega]
  · omega

private lemma freqGridNode_sin {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (n - 1) / 2) :
    freqGridNode n ⟨2 * j, by omega⟩ = 2 * (j : ℝ) / (n : ℝ) := by
  dsimp only [freqGridNode]
  split_ifs with h1 h2 h3
  · omega
  · obtain ⟨⟨m, rfl⟩, heq⟩ := h2; omega
  · omega
  · rw [show (2 * j) / 2 = j by omega]

private lemma freqGridNode_nyquist {n : ℕ} (hn : 0 < n) (heven : Even n) :
    freqGridNode n ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 1 := by
  dsimp only [freqGridNode]
  obtain ⟨m, rfl⟩ := heven
  split_ifs with h1 h2 h3
  · omega
  · rfl
  · exact absurd ⟨⟨m, rfl⟩, rfl⟩ h2
  · exact absurd ⟨⟨m, rfl⟩, rfl⟩ h2

@[to_additive]
private lemma prod_range_two_mul_add_one {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∏ t ∈ Finset.range (1 + 2 * k), f t =
      f 0 * ∏ j ∈ Finset.Icc 1 k, (f (2 * j - 1) * f (2 * j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show 1 + 2 * (k + 1) = (1 + 2 * k + 1) + 1 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have h1 : 2 * (k + 1) - 1 = 1 + 2 * k := by omega
      have h2 : 2 * (k + 1) = 1 + 2 * k + 1 := by omega
      rw [h1, h2]
      ac_rfl

@[to_additive]
private lemma prod_fin_dft_partition {M : Type*} [CommMonoid M] {n : ℕ} (hn : 0 < n)
    (g : Fin n → M) :
    ∏ i : Fin n, g i =
      g ⟨0, hn⟩ *
        (∏ j ∈ (Finset.Icc 1 ((n - 1) / 2)).attach,
          (g ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩ *
            g ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩)) *
        if Even n then g ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ else 1 := by
  let f : ℕ → M := fun t ↦ if ht : t < n then g ⟨t, ht⟩ else 1
  have hf_lt : ∀ {t : ℕ} (ht : t < n), f t = g ⟨t, ht⟩ :=
    fun {_} ht ↦ dite_eq_left ht
  have hg_eq : ∏ i : Fin n, g i = ∏ i : Fin n, f i.val :=
    Finset.prod_congr rfl fun i _ ↦ (hf_lt i.isLt).symm
  have hf0 : f 0 = g ⟨0, hn⟩ := hf_lt hn
  have hfj :
      (∏ j ∈ Finset.Icc 1 ((n - 1) / 2), (f (2 * j - 1) * f (2 * j))) =
        ∏ j ∈ (Finset.Icc 1 ((n - 1) / 2)).attach,
          (g ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩ *
            g ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩) := by
    rw [← Finset.prod_attach (Finset.Icc 1 ((n - 1) / 2))
      (fun j ↦ f (2 * j - 1) * f (2 * j))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj := Finset.mem_Icc.mp j.property
    rw [hf_lt (by omega : 2 * j.val - 1 < n), hf_lt (by omega : 2 * j.val < n)]
  rw [hg_eq, Fin.prod_univ_eq_prod_range f n]
  by_cases hev : Even n
  · obtain ⟨m, rfl⟩ := hev
    have hm1 : 1 ≤ m := by omega
    let k := m - 1
    have hk : k = (m + m - 1) / 2 := by omega
    have hsplit : m + m = (1 + 2 * k) + 1 := by omega
    have hlast : 1 + 2 * k = m + m - 1 := by omega
    rw [ite_eq_left ⟨m, rfl⟩]
    conv_lhs => rw [hsplit, Finset.prod_range_succ, prod_range_two_mul_add_one, hlast, hk]
    rw [hf0, hfj, hf_lt (Nat.sub_lt hn Nat.one_pos)]
  · rw [ite_eq_right hev, mul_one]
    rw [Nat.not_even_iff_odd] at hev
    obtain ⟨k, rfl⟩ := hev
    have hk : k = (2 * k + 1 - 1) / 2 := by omega
    conv_lhs =>
      rw [show 2 * k + 1 = 1 + 2 * k by omega, prod_range_two_mul_add_one]
      arg 2
      rw [hk]
    rw [hf0, hfj]

theorem trace_circulantOfGrid_eq {n : ℕ} (hn : 0 < n) (ξ : ℝ → ℝ) :
    (circulantOfGrid n ξ).trace =
      ξ 0 + 2 * ∑ j ∈ Finset.Icc 1 ((n - 1) / 2), ξ (2 * (j : ℝ) / (n : ℝ)) +
        (if Even n then ξ 1 else 0) := by
  rw [trace_circulantOfGrid, sum_fin_dft_partition hn, freqGridNode_zero hn]
  have hsum_j :
      (∑ j ∈ (Finset.Icc 1 ((n - 1) / 2)).attach,
        (ξ (freqGridNode n ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩) +
          ξ (freqGridNode n ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩))) =
        2 * ∑ j ∈ Finset.Icc 1 ((n - 1) / 2), ξ (2 * (j : ℝ) / (n : ℝ)) := by
    have hcongr :
        (∑ j ∈ (Finset.Icc 1 ((n - 1) / 2)).attach,
          (ξ (freqGridNode n ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩) +
            ξ (freqGridNode n ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩))) =
          ∑ j ∈ (Finset.Icc 1 ((n - 1) / 2)).attach, (2 * ξ (2 * (j.val : ℝ) / (n : ℝ))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := Finset.mem_Icc.mp j.property
      rw [freqGridNode_cos hj.1 hj.2, freqGridNode_sin hj.1 hj.2]
      ring
    rw [hcongr, ← Finset.mul_sum, Finset.sum_attach (Finset.Icc 1 ((n - 1) / 2))
      (fun j : ℕ ↦ ξ (2 * (j : ℝ) / (n : ℝ)))]
  rw [hsum_j]
  split_ifs with hev
  · rw [freqGridNode_nyquist hn hev]
  · rfl

theorem det_circulantOfGrid_eq {n : ℕ} (hn : 0 < n) (ξ : ℝ → ℝ) :
    (circulantOfGrid n ξ).det =
      ξ 0 * (∏ j ∈ Finset.Icc 1 ((n - 1) / 2), ξ (2 * (j : ℝ) / (n : ℝ)) ^ 2) *
        (if Even n then ξ 1 else 1) := by
  rw [det_circulantOfGrid, prod_fin_dft_partition hn, freqGridNode_zero hn]
  have hprod_j :
      (∏ j ∈ (Finset.Icc 1 ((n - 1) / 2)).attach,
        (ξ (freqGridNode n ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩) *
          ξ (freqGridNode n ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩))) =
        ∏ j ∈ Finset.Icc 1 ((n - 1) / 2), ξ (2 * (j : ℝ) / (n : ℝ)) ^ 2 := by
    have hcongr :
        (∏ j ∈ (Finset.Icc 1 ((n - 1) / 2)).attach,
          (ξ (freqGridNode n ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩) *
            ξ (freqGridNode n ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩))) =
          ∏ j ∈ (Finset.Icc 1 ((n - 1) / 2)).attach, ξ (2 * (j.val : ℝ) / (n : ℝ)) ^ 2 := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj := Finset.mem_Icc.mp j.property
      rw [freqGridNode_cos hj.1 hj.2, freqGridNode_sin hj.1 hj.2, sq]
    rw [hcongr, Finset.prod_attach (Finset.Icc 1 ((n - 1) / 2))
      (fun j : ℕ ↦ ξ (2 * (j : ℝ) / (n : ℝ)) ^ 2)]
  rw [hprod_j]
  split_ifs with hev
  · rw [freqGridNode_nyquist hn hev]
  · rfl

/-- Exact entrywise cosine sum formula for `Matrix.circulantOfGrid n ξ` (`0 < n`). -/
theorem circulantOfGrid_apply {n : ℕ} (hn : 0 < n) (ξ : ℝ → ℝ) (r s : Fin n) :
    circulantOfGrid n ξ r s =
      (1 / (n : ℝ)) * (ξ 0 +
        2 * ∑ j ∈ Finset.Icc 1 ((n - 1) / 2),
          ξ (2 * (j : ℝ) / (n : ℝ)) *
            Real.cos (2 * Real.pi * (j : ℝ) * ((r : ℤ) - s : ℝ) / (n : ℝ)) +
        if Even n then ξ 1 * Real.cos (Real.pi * ((r : ℤ) - s : ℝ)) else 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hentry : circulantOfGrid n ξ r s =
      ∑ i : Fin n, ξ (freqGridNode n i) * realDFT n i r * realDFT n i s := by
    simp only [circulantOfGrid_def, freqGridDiag_def, Matrix.mul_apply, transpose_apply,
      diagonal_apply]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hentry, sum_fin_dft_partition hn]
  have h0 : ξ (freqGridNode n ⟨0, hn⟩) * realDFT n ⟨0, hn⟩ r * realDFT n ⟨0, hn⟩ s =
      (1 / (n : ℝ)) * ξ 0 := by
    rw [freqGridNode_zero hn, realDFT_apply_zero hn r, realDFT_apply_zero hn s]
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hn_pos.ne']
    rw [hsq]
  have hsum_j :
      (∑ j ∈ (Finset.Icc 1 ((n - 1) / 2)).attach,
        (ξ (freqGridNode n ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩) *
          realDFT n ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩ r *
          realDFT n ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩ s +
        ξ (freqGridNode n ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩) *
          realDFT n ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩ r *
          realDFT n ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩ s)) =
        (1 / (n : ℝ)) * (2 * ∑ j ∈ Finset.Icc 1 ((n - 1) / 2),
          ξ (2 * (j : ℝ) / (n : ℝ)) *
            Real.cos (2 * Real.pi * (j : ℝ) * ((r : ℤ) - s : ℝ) / (n : ℝ))) := by
    have hcongr :
        (∑ j ∈ (Finset.Icc 1 ((n - 1) / 2)).attach,
          (ξ (freqGridNode n ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩) *
            realDFT n ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩ r *
            realDFT n ⟨2 * j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩ s +
          ξ (freqGridNode n ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩) *
            realDFT n ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩ r *
            realDFT n ⟨2 * j.val, by have hj := Finset.mem_Icc.mp j.property; omega⟩ s)) =
          ∑ j ∈ (Finset.Icc 1 ((n - 1) / 2)).attach,
            (2 / (n : ℝ)) * (ξ (2 * (j.val : ℝ) / (n : ℝ)) *
              Real.cos (2 * Real.pi * (j.val : ℝ) * ((r : ℤ) - s : ℝ) / (n : ℝ))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := Finset.mem_Icc.mp j.property
      rw [freqGridNode_cos hj.1 hj.2, freqGridNode_sin hj.1 hj.2,
        realDFT_apply_cos hj.1 hj.2 r, realDFT_apply_cos hj.1 hj.2 s,
        realDFT_apply_sin hj.1 hj.2 r, realDFT_apply_sin hj.1 hj.2 s]
      have hsq : Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have harg : 2 * Real.pi * (j.val : ℝ) * ((r : ℤ) - s : ℝ) / (n : ℝ) =
          2 * Real.pi * (j.val : ℝ) * (r.val : ℝ) / (n : ℝ) -
            2 * Real.pi * (j.val : ℝ) * (s.val : ℝ) / (n : ℝ) := by
        push_cast; ring
      rw [harg, Real.cos_sub]
      calc ξ (2 * (j.val : ℝ) / (n : ℝ)) *
            (Real.sqrt (2 / (n : ℝ)) * Real.cos (2 * Real.pi * (j.val : ℝ) * (r.val : ℝ) /
                (n : ℝ))) *
            (Real.sqrt (2 / (n : ℝ)) * Real.cos (2 * Real.pi * (j.val : ℝ) * (s.val : ℝ) /
                (n : ℝ))) +
            ξ (2 * (j.val : ℝ) / (n : ℝ)) *
            (Real.sqrt (2 / (n : ℝ)) * Real.sin (2 * Real.pi * (j.val : ℝ) * (r.val : ℝ) /
                (n : ℝ))) *
            (Real.sqrt (2 / (n : ℝ)) * Real.sin (2 * Real.pi * (j.val : ℝ) * (s.val : ℝ) / (n : ℝ)))
          = (Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ))) *
              (ξ (2 * (j.val : ℝ) / (n : ℝ)) *
                (Real.cos (2 * Real.pi * (j.val : ℝ) * (r.val : ℝ) / (n : ℝ)) *
                  Real.cos (2 * Real.pi * (j.val : ℝ) * (s.val : ℝ) / (n : ℝ)) +
                Real.sin (2 * Real.pi * (j.val : ℝ) * (r.val : ℝ) / (n : ℝ)) *
                  Real.sin (2 * Real.pi * (j.val : ℝ) * (s.val : ℝ) / (n : ℝ)))) := by ring
        _ = (2 / (n : ℝ)) * (ξ (2 * (j.val : ℝ) / (n : ℝ)) * _) := by rw [hsq]
    rw [hcongr, ← Finset.mul_sum, Finset.sum_attach (Finset.Icc 1 ((n - 1) / 2))
      (fun j : ℕ ↦ ξ (2 * (j : ℝ) / (n : ℝ)) *
        Real.cos (2 * Real.pi * (j : ℝ) * ((r : ℤ) - s : ℝ) / (n : ℝ)))]
    ring
  rw [h0, hsum_j]
  split_ifs with hev
  · rw [freqGridNode_nyquist hn hev, realDFT_apply_nyquist hn hev r, realDFT_apply_nyquist hn hev s]
    have hcos_pi : (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ s.val =
        Real.cos (Real.pi * ((r : ℤ) - s : ℝ)) := by
      have h1 : (-1 : ℝ) ^ r.val = Real.cos ((r.val : ℝ) * Real.pi) :=
          (Real.cos_nat_mul_pi r.val).symm
      have h2 : (-1 : ℝ) ^ s.val = Real.cos ((s.val : ℝ) * Real.pi) :=
          (Real.cos_nat_mul_pi s.val).symm
      have harg : Real.pi * ((r : ℤ) - s : ℝ) = (r.val : ℝ) * Real.pi - (s.val : ℝ) * Real.pi := by
        push_cast; ring
      rw [h1, h2, harg, Real.cos_sub, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, add_zero]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc (1 / (n : ℝ)) * ξ 0 +
          (1 / (n : ℝ)) * (2 * ∑ j ∈ Finset.Icc 1 ((n - 1) / 2),
            ξ (2 * (j : ℝ) / (n : ℝ)) *
              Real.cos (2 * Real.pi * (j : ℝ) * ((r : ℤ) - s : ℝ) / (n : ℝ))) +
          ξ 1 * ((-1 : ℝ) ^ r.val / Real.sqrt (n : ℝ)) * ((-1 : ℝ) ^ s.val / Real.sqrt (n : ℝ))
        = (1 / (n : ℝ)) * ξ 0 +
          (1 / (n : ℝ)) * (2 * ∑ j ∈ Finset.Icc 1 ((n - 1) / 2),
            ξ (2 * (j : ℝ) / (n : ℝ)) *
              Real.cos (2 * Real.pi * (j : ℝ) * ((r : ℤ) - s : ℝ) / (n : ℝ))) +
          (1 / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) *
            (ξ 1 * ((-1 : ℝ) ^ r.val * (-1 : ℝ) ^ s.val)) := by ring
      _ = _ := by rw [hsq, hcos_pi]; ring
  · ring

end RealDFT

end Matrix
