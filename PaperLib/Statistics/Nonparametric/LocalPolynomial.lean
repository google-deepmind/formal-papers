module

public import PaperLib.Analysis.Holder.IntervalHolder
public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Normalized 1D Local Polynomial Estimation with Rectangular Kernel
Univariate local polynomial estimation (LPE) of order $k \in \mathbb{N}$ on $[0, 1]$ with the
rectangular/boxcar kernel $K_{\mathrm{rect}}(u) = \frac{1}{2}\mathbf{1}_{[-1, 1]}(u)$
(`ProbabilityTheory.rectKernel`) and interval $\beta$-Hölder spaces `Real.IsBetaHolderOn` /
`Real.holderOrder`:

1. Taylor-scaled polynomial basis `ProbabilityTheory.lpeBasisVec` and equispaced design grid
   `ProbabilityTheory.lpeGridPoint`, with unit-interval bounds and $L^2$ / Lipschitz estimates on
   $[-1, 1]$.
2. General weighted finite-grid Gram matrix `ProbabilityTheory.lpeGramMatrix` and weights
   `ProbabilityTheory.lpeWeight` (symmetry, inverse symmetry, and algebraic polynomial
   reproduction whenever the Gram determinant is a unit and $h \ne 0$), specialized to the
   normalized equispaced rectangular Gram matrix `ProbabilityTheory.equispacedRectGramMatrix`,
   weights `ProbabilityTheory.equispacedRectWeight`, and estimator
   `ProbabilityTheory.localPolynomialEstimator` with Borel measurability.
3. Explicit positive constants depending only on $k$ (`ProbabilityTheory.lpeMinEffectiveSample`,
   `ProbabilityTheory.lpeEigenLower`, `ProbabilityTheory.lpeWeightBound`) and Tsybakov
   Proposition 1.12 / Lemma 1.3 (`ProbabilityTheory.equispacedRectGramMatrix_posDef`,
   eigenvalue lower bound, inverse $L^2$ bound, polynomial reproduction, support, pointwise,
   $\ell^1$, and $\ell^2$ bounds).
4. Uniform Taylor–Hölder bias bound for $f \in \Sigma(\beta, L)$ on $[0, 1]$
   (`ProbabilityTheory.abs_sum_mul_equispacedRectWeight_sub_le_of_isBetaHolderOn`).
5. Piecewise-constant kernel discretization helper (`ProbabilityTheory.equispacedRectScore`,
   `ProbabilityTheory.exists_finset_piecewise_const_rectKernel`,
   `ProbabilityTheory.exists_finset_equispacedRectScore_approx`) for supremum-norm
   discretization.
6. Non-vacuity witnesses ($k = 0$, $n = 2$, $h = 1/2$, $x = 1/2$, and $k = 1$ Hölder bias
   witness) and singularity counterexample ($n = 1$, $k = 1$, $h = 1/3$, $x = 0$).

## Main declarations

- `ProbabilityTheory.lpeBasisVec`, `ProbabilityTheory.lpeGridPoint`: Taylor basis vector and
  equispaced design points on $[0, 1]$.
- `ProbabilityTheory.lpeGramMatrix`, `ProbabilityTheory.lpeWeight`,
  `ProbabilityTheory.equispacedRectGramMatrix`, `ProbabilityTheory.equispacedRectWeight`,
  `ProbabilityTheory.localPolynomialEstimator`: general and normalized equispaced rectangular
  LPE Gram matrices, weights, and linear smoother.
- `ProbabilityTheory.lpeMinEffectiveSample`, `ProbabilityTheory.lpeEigenLower`,
  `ProbabilityTheory.lpeWeightBound`: explicit positive $k$-dependent constants.
- `ProbabilityTheory.equispacedRectGramMatrix_posDef`,
  `ProbabilityTheory.lpeEigenLower_mul_sum_sq_le_dotProduct_mulVec`,
  `ProbabilityTheory.sum_inv_mulVec_sq_le`,
  `ProbabilityTheory.sum_equispacedRectWeight_eq_one`,
  `ProbabilityTheory.sum_sub_pow_mul_equispacedRectWeight_eq_zero`,
  `ProbabilityTheory.equispacedRectWeight_eq_zero_of_one_lt_abs`,
  `ProbabilityTheory.abs_equispacedRectWeight_le`,
  `ProbabilityTheory.sum_abs_equispacedRectWeight_le`,
  `ProbabilityTheory.sum_equispacedRectWeight_sq_le`: Tsybakov Proposition 1.12 / Lemma 1.3.
- `ProbabilityTheory.abs_sum_mul_equispacedRectWeight_sub_le_of_isBetaHolderOn`,
  `ProbabilityTheory.abs_localPolynomialEstimator_sub_le_of_isBetaHolderOn`: uniform
  Taylor–Hölder bias bound.
- `ProbabilityTheory.equispacedRectScore`,
  `ProbabilityTheory.abs_sum_mul_equispacedRectWeight_le_norm_sum_equispacedRectScore`,
  `ProbabilityTheory.exists_finset_piecewise_const_rectKernel`,
  `ProbabilityTheory.exists_finset_equispacedRectScore_approx`: piecewise discretization helper.

## References

* Reihaneh Malekian, Hao Xing, Arian Maleki, *Is speckle noise more challenging to mitigate than
  additive noise?*, arXiv:2409.16585 (2025) (CC BY 4.0). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Taylor Polynomial Basis and Equispaced Design Grid -/

section BasisAndGrid

/-- Taylor-scaled polynomial basis vector $U(u) = (1, u, u^2 / 2!, \dots, u^k / k!)^T$. -/
def lpeBasisVec (k : ℕ) (u : ℝ) : Fin (k + 1) → ℝ :=
  fun r : Fin (k + 1) ↦ u ^ (r : ℕ) / ((r : ℕ).factorial : ℝ)

/-- Definitional unfolding of `lpeBasisVec`. -/
lemma lpeBasisVec_def (k : ℕ) (u : ℝ) :
    lpeBasisVec k u = fun r : Fin (k + 1) ↦ u ^ (r : ℕ) / ((r : ℕ).factorial : ℝ) := rfl

/-- Pointwise coordinate evaluation of `lpeBasisVec`. -/
@[simp, grind =] lemma lpeBasisVec_apply (k : ℕ) (u : ℝ) (r : Fin (k + 1)) :
    lpeBasisVec k u r = u ^ (r : ℕ) / ((r : ℕ).factorial : ℝ) := rfl

/-- At $u = 0$, `lpeBasisVec k 0` equals the first standard basis vector $e_0$. -/
lemma lpeBasisVec_zero_eq (k : ℕ) : lpeBasisVec k 0 = Pi.single 0 1 := by
  ext r; by_cases hr : r = 0
  · subst hr; simp
  · simp [hr, Fin.val_ne_zero_iff.mpr hr]

/-- Dot product of `lpeBasisVec k 0` on the left extracts the zeroth coordinate. -/
@[simp] lemma lpeBasisVec_zero_dotProduct (k : ℕ) (v : Fin (k + 1) → ℝ) :
    lpeBasisVec k 0 ⬝ᵥ v = v 0 := by rw [lpeBasisVec_zero_eq, single_dotProduct, one_mul]

/-- Dot product with `lpeBasisVec k 0` on the right extracts the zeroth coordinate. -/
@[simp] lemma dotProduct_lpeBasisVec_zero (k : ℕ) (v : Fin (k + 1) → ℝ) :
    v ⬝ᵥ lpeBasisVec k 0 = v 0 := by rw [dotProduct_comm, lpeBasisVec_zero_dotProduct]

/-- Continuity of `lpeBasisVec k`. -/
lemma continuous_lpeBasisVec (k : ℕ) : Continuous (lpeBasisVec k) :=
  continuous_pi fun r ↦ (continuous_pow (r : ℕ)).div_const _

/-- Borel measurability of `lpeBasisVec k`. -/
lemma measurable_lpeBasisVec (k : ℕ) : Measurable (lpeBasisVec k) :=
  (continuous_lpeBasisVec k).measurable

private lemma factorial_ge_two_pow_pred {r : ℕ} (hr : 1 ≤ r) : 2 ^ (r - 1) ≤ r.factorial := by
  induction r with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hr with h1 | hgt
    · have hm : m = 0 := by omega
      subst hm; norm_num
    · have hm1 : 1 ≤ m := by omega
      rw [Nat.add_sub_cancel, Nat.factorial_succ,
        show 2 ^ m = 2 * 2 ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm1]]
      exact Nat.mul_le_mul (by omega) (ih hm1)

private lemma sum_range_half_pow_le (k : ℕ) : ∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ m ≤ 2 := by
  suffices h : ∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ k by
    rw [h]; linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ k by positivity]
  induction k with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Upper bound $\sum_{r=0}^k (r!)^{-2} \le 3$. -/
lemma sum_inv_factorial_sq_le (k : ℕ) :
    ∑ r : Fin (k + 1), (1 / ((r : ℕ).factorial : ℝ)) ^ 2 ≤ 3 := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_pow, Fin.val_succ]
  have hterm : ∀ j : Fin k, (1 / (((j : ℕ) + 1).factorial : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ (j : ℕ) :=
    fun j ↦ by
      have hpow : (2 : ℝ) ^ (j : ℕ) ≤ (((j : ℕ) + 1).factorial : ℝ) := by
        exact_mod_cast factorial_ge_two_pow_pred (Nat.succ_pos j)
      have hinv := one_div_le_one_div_of_le (by positivity) hpow
      rw [← one_div_pow] at hinv
      have hle1 : 1 / (((j : ℕ) + 1).factorial : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.factorial_pos ((j : ℕ) + 1))
      nlinarith [show 0 ≤ 1 / (((j : ℕ) + 1).factorial : ℝ) by positivity]
  linarith [(Finset.sum_le_sum fun j _ ↦ hterm j).trans <|
    (Fin.sum_univ_eq_sum_range (fun m ↦ (1 / 2 : ℝ) ^ m) k).symm ▸ sum_range_half_pow_le k]

/-- Componentwise bound $|U(u)_r| \le 1 / r!$ on $[-1, 1]$. -/
lemma abs_lpeBasisVec_le {k : ℕ} {u : ℝ} (hu : |u| ≤ 1) (r : Fin (k + 1)) :
    |lpeBasisVec k u r| ≤ 1 / ((r : ℕ).factorial : ℝ) := by
  rw [lpeBasisVec_apply, abs_div, abs_pow, Nat.abs_cast]
  gcongr; exact pow_le_one₀ (abs_nonneg u) hu

/-- Squared Euclidean norm bound $\|U(u)\|_2^2 \le 3$ on $[-1, 1]$. -/
lemma sum_lpeBasisVec_sq_le {k : ℕ} {u : ℝ} (hu : |u| ≤ 1) :
    ∑ r : Fin (k + 1), lpeBasisVec k u r ^ 2 ≤ 3 :=
  (Finset.sum_congr rfl fun r _ ↦ (sq_abs (lpeBasisVec k u r)).symm).trans_le <|
    (Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (abs_nonneg _)
      (abs_lpeBasisVec_le hu r) 2).trans (sum_inv_factorial_sq_le k)

private lemma abs_pow_sub_pow_le {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (m : ℕ) :
    |u ^ m - v ^ m| ≤ (m : ℝ) * |u - v| := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc |u ^ (m + 1) - v ^ (m + 1)| = |(u - v) * u ^ m + v * (u ^ m - v ^ m)| := by ring_nf
      _ ≤ |u - v| * |u| ^ m + |v| * |u ^ m - v ^ m| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_pow])
      _ ≤ |u - v| * 1 + 1 * ((m : ℝ) * |u - v|) := by
          gcongr; exact pow_le_one₀ (abs_nonneg u) hu
      _ = ((m + 1 : ℕ) : ℝ) * |u - v| := by push_cast; ring

/-- Componentwise Lipschitz bound for `lpeBasisVec k` on $[-1, 1]$. -/
lemma abs_lpeBasisVec_sub_le {k : ℕ} {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (r : Fin (k + 1)) :
    |lpeBasisVec k u r - lpeBasisVec k v r| ≤
      if (r : ℕ) = 0 then 0 else |u - v| / (((r : ℕ) - 1).factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos (r : ℕ) with hr0 | hrpos
  · simp [hr0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    simp only [hrpos.ne', ↓reduceIte, show (r : ℕ) - 1 = m by omega]
    rw [lpeBasisVec_apply, lpeBasisVec_apply, ← sub_div, abs_div, Nat.abs_cast, hm,
      Nat.factorial_succ, Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right (abs_pow_sub_pow_le hu hv (m + 1)) (by positivity)).trans_eq
      (by ring)

/-- Squared Euclidean Lipschitz bound $\|U(u) - U(v)\|_2^2 \le 3 (u - v)^2$ on $[-1, 1]$. -/
lemma sum_lpeBasisVec_sub_sq_le {k : ℕ} {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    ∑ r : Fin (k + 1), (lpeBasisVec k u r - lpeBasisVec k v r) ^ 2 ≤ 3 * (u - v) ^ 2 := by
  rw [Fin.sum_univ_succ, show (lpeBasisVec k u 0 - lpeBasisVec k v 0) ^ 2 = 0 by simp, zero_add]
  have hterm : ∀ j : Fin k, (lpeBasisVec k u j.succ - lpeBasisVec k v j.succ) ^ 2 ≤
      (u - v) ^ 2 * (1 / ((j : ℕ).factorial : ℝ)) ^ 2 := fun j ↦ by
    have h := abs_lpeBasisVec_sub_le hu hv j.succ
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at h
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq
      (by rw [div_eq_mul_inv, mul_pow, sq_abs, one_div])
  have hsum : ∑ j : Fin k, (1 / ((j : ℕ).factorial : ℝ)) ^ 2 ≤ 3 :=
    (by rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg _) :
      ∑ j : Fin k, (1 / ((j : ℕ).factorial : ℝ)) ^ 2 ≤
        ∑ r : Fin (k + 1), (1 / ((r : ℕ).factorial : ℝ)) ^ 2).trans (sum_inv_factorial_sq_le k)
  exact ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (Finset.mul_sum ..).symm).trans
    ((mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (mul_comm _ _))

/-- Equispaced design point $x_i = ((i : \mathbb{N}) + 1) / n \in (0, 1]$ for `i : Fin n`. -/
def lpeGridPoint (n : ℕ) (i : Fin n) : ℝ := ((i : ℕ) + 1 : ℝ) / n

/-- Definitional unfolding of `lpeGridPoint`. -/
lemma lpeGridPoint_def (n : ℕ) (i : Fin n) : lpeGridPoint n i = ((i : ℕ) + 1 : ℝ) / n := rfl

/-- Pointwise evaluation of `lpeGridPoint`. -/
@[simp, grind =] lemma lpeGridPoint_apply (n : ℕ) (i : Fin n) :
    lpeGridPoint n i = ((i : ℕ) + 1 : ℝ) / n := rfl

/-- Every `lpeGridPoint n i` is strictly positive. -/
lemma lpeGridPoint_pos (n : ℕ) (i : Fin n) : 0 < lpeGridPoint n i := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt; rw [lpeGridPoint_apply]; positivity

/-- Every `lpeGridPoint n i` is nonnegative. -/
lemma lpeGridPoint_nonneg (n : ℕ) (i : Fin n) : 0 ≤ lpeGridPoint n i := (lpeGridPoint_pos n i).le

/-- Every `lpeGridPoint n i` is at most $1$. -/
lemma lpeGridPoint_le_one (n : ℕ) (i : Fin n) : lpeGridPoint n i ≤ 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [lpeGridPoint_apply, div_le_one hn]; exact_mod_cast Nat.succ_le_of_lt i.isLt

/-- Every `lpeGridPoint n i` lies in `[0, 1]`. -/
lemma lpeGridPoint_mem_Icc (n : ℕ) (i : Fin n) : lpeGridPoint n i ∈ Icc (0 : ℝ) 1 :=
  ⟨lpeGridPoint_nonneg n i, lpeGridPoint_le_one n i⟩

/-- `lpeGridPoint n` is strictly increasing on `Fin n`. -/
lemma lpeGridPoint_strictMono (n : ℕ) : StrictMono (lpeGridPoint n) := fun i j hij ↦ by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  simp only [lpeGridPoint_apply]; gcongr; exact Nat.cast_lt.mpr hij

end BasisAndGrid

/-! ### 2. Normalized Gram Matrix, LPE Weights, and Measurability -/

section GramAndWeights

/-- General weighted local polynomial Gram matrix
$\mathcal{B} = \sum_{i \in s} \mathrm{wt}(i)\, U\!\left(\frac{t_i - x}{h}\right)
U\!\left(\frac{t_i - x}{h}\right)^T$ of size $(k + 1) \times (k + 1)$. -/
def lpeGramMatrix {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ) (h x : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  ∑ i ∈ s, wt i •
    Matrix.vecMulVec (lpeBasisVec k ((t i - x) / h)) (lpeBasisVec k ((t i - x) / h))

/-- Definitional unfolding of `lpeGramMatrix`. -/
lemma lpeGramMatrix_def {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ) (h x : ℝ) :
    lpeGramMatrix k s wt t h x = ∑ i ∈ s, wt i •
      Matrix.vecMulVec (lpeBasisVec k ((t i - x) / h)) (lpeBasisVec k ((t i - x) / h)) := rfl

/-- Entrywise evaluation of `lpeGramMatrix`. -/
@[simp, grind =] lemma lpeGramMatrix_apply {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ)
    (h x : ℝ) (r c : Fin (k + 1)) :
    lpeGramMatrix k s wt t h x r c =
      ∑ i ∈ s, wt i * (lpeBasisVec k ((t i - x) / h) r * lpeBasisVec k ((t i - x) / h) c) := by
  simp [lpeGramMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `lpeGramMatrix` is symmetric ($B^T = B$). -/
lemma lpeGramMatrix_transpose {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ) (h x : ℝ) :
    (lpeGramMatrix k s wt t h x)ᵀ = lpeGramMatrix k s wt t h x := by
  ext r c; simp [Matrix.transpose_apply, mul_comm]

/-- `lpeGramMatrix` is Hermitian (symmetric over $\mathbb{R}$). -/
lemma lpeGramMatrix_isHermitian {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ) (h x : ℝ) :
    (lpeGramMatrix k s wt t h x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (lpeGramMatrix_transpose k s wt t h x)

/-- The inverse of `lpeGramMatrix` is symmetric ($(B^{-1})^T = B^{-1}$). -/
lemma lpeGramMatrix_inv_transpose {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ) (h x : ℝ) :
    (lpeGramMatrix k s wt t h x)⁻¹ᵀ = (lpeGramMatrix k s wt t h x)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, lpeGramMatrix_transpose]

/-- The inverse of `lpeGramMatrix` is Hermitian. -/
lemma lpeGramMatrix_inv_isHermitian {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ) (h x : ℝ) :
    (lpeGramMatrix k s wt t h x)⁻¹.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (lpeGramMatrix_inv_transpose k s wt t h x)

/-- Quadratic form evaluation of `lpeGramMatrix`. -/
lemma dotProduct_lpeGramMatrix_mulVec {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ) (h x : ℝ)
    (v : Fin (k + 1) → ℝ) : v ⬝ᵥ (lpeGramMatrix k s wt t h x *ᵥ v) =
      ∑ i ∈ s, wt i * (v ⬝ᵥ lpeBasisVec k ((t i - x) / h)) ^ 2 := by
  have h1 : ∀ i : ι, wt i * (v ⬝ᵥ lpeBasisVec k ((t i - x) / h)) ^ 2 =
      ∑ r : Fin (k + 1), ∑ c : Fin (k + 1), v r * (wt i *
        (lpeBasisVec k ((t i - x) / h) r * lpeBasisVec k ((t i - x) / h) c)) * v c := fun i ↦ by
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  calc v ⬝ᵥ (lpeGramMatrix k s wt t h x *ᵥ v)
      = ∑ r : Fin (k + 1), ∑ c : Fin (k + 1), ∑ i ∈ s, v r * (wt i *
          (lpeBasisVec k ((t i - x) / h) r * lpeBasisVec k ((t i - x) / h) c)) * v c := by
        simp only [dotProduct, Matrix.mulVec, lpeGramMatrix_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦
          Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ r : Fin (k + 1), ∑ i ∈ s, ∑ c : Fin (k + 1), v r * (wt i *
          (lpeBasisVec k ((t i - x) / h) r * lpeBasisVec k ((t i - x) / h) c)) * v c :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i ∈ s, ∑ r : Fin (k + 1), ∑ c : Fin (k + 1), v r * (wt i *
          (lpeBasisVec k ((t i - x) / h) r * lpeBasisVec k ((t i - x) / h) c)) * v c :=
        Finset.sum_comm
    _ = ∑ i ∈ s, wt i * (v ⬝ᵥ lpeBasisVec k ((t i - x) / h)) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (h1 i).symm

/-- When all weights on $s$ are nonnegative, `lpeGramMatrix` is positive semidefinite. -/
lemma lpeGramMatrix_posSemidef {ι : Type*} (k : ℕ) (s : Finset ι) {wt : ι → ℝ}
    (hwt : ∀ i ∈ s, 0 ≤ wt i) (t : ι → ℝ) (h x : ℝ) : (lpeGramMatrix k s wt t h x).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (lpeGramMatrix_isHermitian k s wt t h x) fun v ↦ by
    simpa only [star_trivial, dotProduct_lpeGramMatrix_mulVec] using
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hwt i hi) (sq_nonneg _)

/-- General weighted local polynomial estimation weight
$W_i(x) = \mathrm{wt}(i)\, U(0)^T \mathcal{B}^{-1} U\!\left(\frac{t_i - x}{h}\right)$. -/
def lpeWeight {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ) (h x : ℝ) (i : ι) : ℝ :=
  wt i * (lpeBasisVec k 0 ⬝ᵥ ((lpeGramMatrix k s wt t h x)⁻¹ *ᵥ lpeBasisVec k ((t i - x) / h)))

/-- Definitional unfolding of `lpeWeight`. -/
lemma lpeWeight_def {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ) (h x : ℝ) (i : ι) :
    lpeWeight k s wt t h x i = wt i * (lpeBasisVec k 0 ⬝ᵥ
      ((lpeGramMatrix k s wt t h x)⁻¹ *ᵥ lpeBasisVec k ((t i - x) / h))) := rfl

/-- Pointwise evaluation of `lpeWeight`. -/
@[simp, grind =] lemma lpeWeight_apply {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ)
    (h x : ℝ) (i : ι) : lpeWeight k s wt t h x i =
      wt i * (((lpeGramMatrix k s wt t h x)⁻¹ *ᵥ lpeBasisVec k ((t i - x) / h)) 0) := by
  rw [lpeWeight_def, lpeBasisVec_zero_dotProduct]

private lemma sum_lpeBasisVec_mul_lpeWeight {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ)
    {h x : ℝ} (hdet : IsUnit (lpeGramMatrix k s wt t h x).det) (r : Fin (k + 1)) :
    ∑ i ∈ s, lpeBasisVec k ((t i - x) / h) r * lpeWeight k s wt t h x i = lpeBasisVec k 0 r := by
  set B := lpeGramMatrix k s wt t h x; set a : Fin (k + 1) → ℝ := B⁻¹ *ᵥ lpeBasisVec k 0
  have hsym : B⁻¹ᵀ = B⁻¹ := lpeGramMatrix_inv_transpose k s wt t h x
  have hterm : ∀ i ∈ s, lpeBasisVec k ((t i - x) / h) r * lpeWeight k s wt t h x i =
      ∑ c : Fin (k + 1), a c * (wt i * (lpeBasisVec k ((t i - x) / h) r *
        lpeBasisVec k ((t i - x) / h) c)) := fun i _ ↦ by
    have hdot : lpeBasisVec k 0 ⬝ᵥ (B⁻¹ *ᵥ lpeBasisVec k ((t i - x) / h)) =
        lpeBasisVec k ((t i - x) / h) ⬝ᵥ a := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    rw [lpeWeight_def, hdot]; simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  calc ∑ i ∈ s, lpeBasisVec k ((t i - x) / h) r * lpeWeight k s wt t h x i
      = ∑ i ∈ s, ∑ c : Fin (k + 1), a c * (wt i * (lpeBasisVec k ((t i - x) / h) r *
          lpeBasisVec k ((t i - x) / h) c)) := Finset.sum_congr rfl hterm
    _ = ∑ c : Fin (k + 1), B r c * a c := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ by
          rw [← Finset.mul_sum, ← lpeGramMatrix_apply, mul_comm]
    _ = ((B * B⁻¹) *ᵥ lpeBasisVec k 0) r := by rw [← Matrix.mulVec_mulVec]; rfl
    _ = lpeBasisVec k 0 r := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- General algebraic reproduction of degree $0$: when `det B` is a unit, weights sum to $1$. -/
theorem sum_lpeWeight_eq_one {ι : Type*} {k : ℕ} {s : Finset ι} {wt t : ι → ℝ} {h x : ℝ}
    (hdet : IsUnit (lpeGramMatrix k s wt t h x).det) : ∑ i ∈ s, lpeWeight k s wt t h x i = 1 := by
  simpa using sum_lpeBasisVec_mul_lpeWeight k s wt t hdet 0

/-- General algebraic reproduction of higher polynomial moments: when `det B` is a unit and
$h \ne 0$, $\sum_{i \in s} (t_i - x)^r W_i(x) = 0$ for all $1 \le r \le k$. -/
theorem sum_sub_pow_mul_lpeWeight_eq_zero {ι : Type*} {k : ℕ} {s : Finset ι} {wt t : ι → ℝ}
    {h x : ℝ} (hdet : IsUnit (lpeGramMatrix k s wt t h x).det) (hh : h ≠ 0)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    ∑ i ∈ s, (t i - x) ^ r * lpeWeight k s wt t h x i = 0 := by
  let rFin : Fin (k + 1) := ⟨r, Nat.lt_succ_of_le hrk⟩
  have hsum := sum_lpeBasisVec_mul_lpeWeight k s wt t hdet rFin
  rw [show lpeBasisVec k 0 rFin = 0 by simp [rFin, zero_pow (Nat.ne_of_gt hr1)]] at hsum
  have hfactor : ∀ i ∈ s, (t i - x) ^ r * lpeWeight k s wt t h x i =
      (h ^ r * (r.factorial : ℝ)) *
        (lpeBasisVec k ((t i - x) / h) rFin * lpeWeight k s wt t h x i) := fun i _ ↦ by
    simp only [lpeBasisVec_apply, rFin, div_pow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r), pow_ne_zero r hh]
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, hsum, mul_zero]

/-- Normalized equispaced rectangular Gram matrix $\mathcal{B}_{nx}$. -/
def equispacedRectGramMatrix (k n : ℕ) (h x : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  lpeGramMatrix k Finset.univ
    (fun i ↦ ((n : ℝ) * h)⁻¹ * rectKernel ((lpeGridPoint n i - x) / h)) (lpeGridPoint n) h x

/-- Unfolding of `equispacedRectGramMatrix` in terms of `lpeGramMatrix`. -/
lemma equispacedRectGramMatrix_def (k n : ℕ) (h x : ℝ) :
    equispacedRectGramMatrix k n h x = lpeGramMatrix k Finset.univ
      (fun i ↦ ((n : ℝ) * h)⁻¹ * rectKernel ((lpeGridPoint n i - x) / h))
      (lpeGridPoint n) h x := rfl

/-- Entrywise evaluation of `equispacedRectGramMatrix`. -/
@[simp, grind =] lemma equispacedRectGramMatrix_apply (k n : ℕ) (h x : ℝ) (r c : Fin (k + 1)) :
    equispacedRectGramMatrix k n h x r c =
      ∑ i : Fin n, (((n : ℝ) * h)⁻¹ * rectKernel ((lpeGridPoint n i - x) / h)) *
        (lpeBasisVec k ((lpeGridPoint n i - x) / h) r *
          lpeBasisVec k ((lpeGridPoint n i - x) / h) c) := by
  rw [equispacedRectGramMatrix_def, lpeGramMatrix_apply]

/-- `equispacedRectGramMatrix` is Hermitian. -/
lemma equispacedRectGramMatrix_isHermitian (k n : ℕ) (h x : ℝ) :
    (equispacedRectGramMatrix k n h x).IsHermitian :=
  lpeGramMatrix_isHermitian k Finset.univ _ _ h x

/-- For $h \ge 0$, `equispacedRectGramMatrix` is positive semidefinite. -/
lemma equispacedRectGramMatrix_posSemidef (k n : ℕ) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    (equispacedRectGramMatrix k n h x).PosSemidef :=
  lpeGramMatrix_posSemidef k Finset.univ (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr
    (mul_nonneg (Nat.cast_nonneg n) hh)) (isDensityKernel_rectKernel.nonneg _)) _ h x

/-- Normalized equispaced rectangular local polynomial weight $W_{ni}^*(x)$. -/
def equispacedRectWeight (k n : ℕ) (h x : ℝ) (i : Fin n) : ℝ :=
  lpeWeight k Finset.univ
    (fun j ↦ ((n : ℝ) * h)⁻¹ * rectKernel ((lpeGridPoint n j - x) / h)) (lpeGridPoint n) h x i

/-- Unfolding of `equispacedRectWeight` in terms of `lpeWeight`. -/
lemma equispacedRectWeight_def (k n : ℕ) (h x : ℝ) (i : Fin n) :
    equispacedRectWeight k n h x i = lpeWeight k Finset.univ
      (fun j ↦ ((n : ℝ) * h)⁻¹ * rectKernel ((lpeGridPoint n j - x) / h))
      (lpeGridPoint n) h x i := rfl

/-- Pointwise evaluation of `equispacedRectWeight` in terms of `equispacedRectGramMatrix`. -/
@[simp, grind =] lemma equispacedRectWeight_apply (k n : ℕ) (h x : ℝ) (i : Fin n) :
    equispacedRectWeight k n h x i =
      (((n : ℝ) * h)⁻¹ * rectKernel ((lpeGridPoint n i - x) / h)) *
        (((equispacedRectGramMatrix k n h x)⁻¹ *ᵥ
          lpeBasisVec k ((lpeGridPoint n i - x) / h)) 0) := by
  rw [equispacedRectWeight_def, lpeWeight_apply, equispacedRectGramMatrix_def]

/-- Equispaced rectangular local polynomial estimator $\hat{f}_{k, n, h}(y; x)$. -/
def localPolynomialEstimator (k n : ℕ) (h : ℝ) (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, y i * equispacedRectWeight k n h x i

/-- Definitional unfolding of `localPolynomialEstimator`. -/
lemma localPolynomialEstimator_def (k n : ℕ) (h : ℝ) (y : Fin n → ℝ) :
    localPolynomialEstimator k n h y = fun x ↦ ∑ i : Fin n, y i * equispacedRectWeight k n h x i :=
  rfl

/-- Pointwise evaluation of `localPolynomialEstimator`. -/
@[simp, grind =] lemma localPolynomialEstimator_apply (k n : ℕ) (h : ℝ) (y : Fin n → ℝ) (x : ℝ) :
    localPolynomialEstimator k n h y x = ∑ i : Fin n, y i * equispacedRectWeight k n h x i := rfl

private lemma measurable_equispacedRectGramMatrix (k n : ℕ) (h : ℝ) :
    Measurable (equispacedRectGramMatrix k n h) := by
  refine Measurable.of_eval_matrix _ fun r c ↦ ?_; simp only [equispacedRectGramMatrix_apply]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hu : Measurable fun x : ℝ ↦ (lpeGridPoint n i - x) / h :=
    (measurable_const.sub measurable_id).div_const h
  have hb : ∀ s : Fin (k + 1), Measurable fun x : ℝ ↦
      lpeBasisVec k ((lpeGridPoint n i - x) / h) s :=
    fun s ↦ ((measurable_pi_apply s).comp (measurable_lpeBasisVec k)).comp hu
  exact (measurable_const.mul (measurable_rectKernel.comp hu)).mul ((hb r).mul (hb c))

/-- Spatial Borel measurability of `x ↦ equispacedRectWeight k n h x i`. -/
lemma measurable_equispacedRectWeight (k n : ℕ) (h : ℝ) (i : Fin n) :
    Measurable fun x ↦ equispacedRectWeight k n h x i := by
  simp only [equispacedRectWeight_apply]
  have hu : Measurable fun x : ℝ ↦ (lpeGridPoint n i - x) / h :=
    (measurable_const.sub measurable_id).div_const h
  have hinv := (measurable_equispacedRectGramMatrix k n h).inv
  have hvec : Measurable fun x : ℝ ↦
      ((equispacedRectGramMatrix k n h x)⁻¹ *ᵥ lpeBasisVec k ((lpeGridPoint n i - x) / h)) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun s _ ↦
      (hinv.eval_matrix).mul (((measurable_pi_apply s).comp (measurable_lpeBasisVec k)).comp hu)
  exact (measurable_const.mul (measurable_rectKernel.comp hu)).mul hvec

/-- Joint Borel measurability of `(y, x) ↦ localPolynomialEstimator k n h y x`. -/
lemma measurable_localPolynomialEstimator (k n : ℕ) (h : ℝ) :
    Measurable (Function.uncurry fun y x ↦ localPolynomialEstimator k n h y x) := by
  simp only [Function.uncurry_def, localPolynomialEstimator_apply]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_equispacedRectWeight k n h i).comp measurable_snd)

end GramAndWeights

/-! ### 3. Positive Constants and Tsybakov Proposition 1.12 / Lemma 1.3 -/

section TsybakovProps

/-- Minimum of the half-interval squared polynomial integrals over $[0, 1]$ and $[-1, 0]$ for
unit Euclidean vectors $\theta \in \mathbb{R}^{k + 1}$. -/
def lpeSphereObj (k : ℕ) (θ : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  min ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2)
    ((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..0, (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2)

/-- Infimum of `lpeSphereObj k` over the unit Euclidean sphere in $\mathbb{R}^{k + 1}$. -/
def lpeSphereInf (k : ℕ) : ℝ :=
  sInf (lpeSphereObj k '' Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

private lemma continuous_lpeBasisVec_mul_interval (k : ℕ) (a b : ℝ) :
    Continuous fun θ : EuclideanSpace ℝ (Fin (k + 1)) ↦
      ∫ u in a..b, (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2 := by
  have hcb : ∀ r : Fin (k + 1), Continuous fun u : ℝ ↦ lpeBasisVec k u r :=
    fun r ↦ (continuous_apply r).comp (continuous_lpeBasisVec k)
  have hint : ∀ r c : Fin (k + 1),
      IntervalIntegrable (fun u ↦ lpeBasisVec k u r * lpeBasisVec k u c) volume a b :=
    fun r c ↦ ((hcb r).mul (hcb c)).intervalIntegrable a b
  have heq : ∀ θ : EuclideanSpace ℝ (Fin (k + 1)),
      (∫ u in a..b, (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2) = ∑ r : Fin (k + 1),
        ∑ c : Fin (k + 1), (θ r * θ c) * ∫ u in a..b, lpeBasisVec k u r * lpeBasisVec k u c :=
    fun θ ↦ by
      let F : Fin (k + 1) → ℝ → ℝ := fun r u ↦
        ∑ c : Fin (k + 1), (θ r * θ c) * (lpeBasisVec k u r * lpeBasisVec k u c)
      have hfun : (fun u ↦ (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2) =
          fun u ↦ ∑ r : Fin (k + 1), F r u := by
        ext u; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      have hF : ∀ r, IntervalIntegrable (F r) volume a b := fun r ↦
        (continuous_finsetSum Finset.univ fun (c : Fin (k + 1)) _ ↦
          continuous_const.mul ((hcb r).mul (hcb c))).intervalIntegrable a b
      rw [hfun, intervalIntegral.integral_finsetSum (f := F) fun r _ ↦ hF r]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (f := fun c u ↦
        (θ r * θ c) * (lpeBasisVec k u r * lpeBasisVec k u c)) fun c _ ↦ (hint r c).const_mul _]
      exact Finset.sum_congr rfl fun c _ ↦ intervalIntegral.integral_const_mul _ _
  simp_rw [heq]
  exact continuous_finsetSum Finset.univ fun r _ ↦ continuous_finsetSum Finset.univ fun c _ ↦
    ((PiLp.continuous_apply 2 _ r).mul (PiLp.continuous_apply 2 _ c)).mul continuous_const

private lemma continuous_lpeSphereObj (k : ℕ) : Continuous (lpeSphereObj k) :=
  ((continuous_const (y := (1 / 2 : ℝ))).mul (continuous_lpeBasisVec_mul_interval k 0 1)).min
    ((continuous_const (y := (1 / 2 : ℝ))).mul (continuous_lpeBasisVec_mul_interval k (-1) 0))

private lemma integral_poly_sq_pos {k : ℕ} {θ : EuclideanSpace ℝ (Fin (k + 1))}
    (hθ : θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {a b : ℝ} (hab : a < b) :
    0 < ∫ u in a..b, (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2 := by
  have hne0 : θ ≠ 0 := fun h0 ↦ by
    have hn : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hθ; rw [h0, norm_zero] at hn; norm_num at hn
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin (k + 1), θ r₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne0 (PiLp.ext h)
  let p : Polynomial ℝ := ∑ r : Fin (k + 1),
    Polynomial.C (θ r / ((r : ℕ).factorial : ℝ)) * Polynomial.X ^ (r : ℕ)
  have hpeval : ∀ u : ℝ, p.eval u = ∑ r : Fin (k + 1), θ r * lpeBasisVec k u r := fun u ↦ by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, lpeBasisVec_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hp_ne : p ≠ 0 := fun hp0 ↦ by
    have hc : p.coeff (r₀ : ℕ) = 0 := by rw [hp0, Polynomial.coeff_zero]
    have hcoeff : p.coeff (r₀ : ℕ) = θ r₀ / ((r₀ : ℕ).factorial : ℝ) := by
      simp only [p, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single r₀]
      · rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with h
        · rfl
        · exact absurd rfl h
      · intro r _ hr; rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with h
        · exact absurd (Fin.ext h.symm) hr
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
    rw [hcoeff] at hc
    exact hr₀ ((div_eq_zero_iff.mp hc).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  obtain ⟨u₀, hu₀_mem, hu₀_not⟩ := (Ioo_infinite hab).exists_notMem_finset p.roots.toFinset
  have hu₀_ne : p.eval u₀ ≠ 0 := fun hev ↦
    hu₀_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hev))
  have hcont : Continuous fun u : ℝ ↦ (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2 :=
    (continuous_finsetSum Finset.univ fun (r : Fin (k + 1)) _ ↦
      continuous_const.mul ((continuous_apply r).comp (continuous_lpeBasisVec k))).pow 2
  have hopen : IsOpen (((fun u : ℝ ↦ (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2) ⁻¹'
      Ioi 0) ∩ Ioo a b) := (isOpen_Ioi.preimage hcont).inter isOpen_Ioo
  have hmeas_pos : 0 < volume (Function.support
      (fun u : ℝ ↦ (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2) ∩ Ioc a b) :=
    (hopen.measure_pos volume ⟨u₀,
      by rw [mem_inter_iff, mem_preimage, mem_Ioi, ← hpeval u₀]
         exact ⟨sq_pos_of_ne_zero hu₀_ne, hu₀_mem⟩⟩).trans_le
      (measure_mono fun u hu ↦ ⟨Function.mem_support.mpr hu.1.ne', Ioo_subset_Ioc_self hu.2⟩)
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ ↦ sq_nonneg _) (hcont.intervalIntegrable a b)).mpr ⟨hab, hmeas_pos⟩

private lemma lpeSphereInf_pos_and_le (k : ℕ) :
    0 < lpeSphereInf k ∧ ∀ θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      lpeSphereInf k ≤ lpeSphereObj k θ := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).Nonempty :=
    ⟨WithLp.toLp 2 (Pi.single 0 1), by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Pi.single_apply]⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).exists_isMinOn hne
      (continuous_lpeSphereObj k).continuousOn
  have hpos : 0 < lpeSphereObj k θ₀ := lt_min
    (mul_pos (by norm_num) (integral_poly_sq_pos hθ₀_mem zero_lt_one))
    (mul_pos (by norm_num) (integral_poly_sq_pos hθ₀_mem (by norm_num : (-1 : ℝ) < 0)))
  have hbdd : BddBelow (lpeSphereObj k '' Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨lpeSphereObj k θ₀, fun y ⟨θ, hθ, hy⟩ ↦ hy ▸ hθ₀_min hθ⟩
  have heq : lpeSphereInf k = lpeSphereObj k θ₀ := le_antisymm
    (csInf_le hbdd ⟨θ₀, hθ₀_mem, rfl⟩)
    (le_csInf (hne.image _) fun y ⟨θ, hθ, hy⟩ ↦ hy ▸ hθ₀_min hθ)
  exact ⟨heq ▸ hpos, fun θ hθ ↦ csInf_le hbdd ⟨θ, hθ, rfl⟩⟩

private lemma lpeSphereInf_pos (k : ℕ) : 0 < lpeSphereInf k := (lpeSphereInf_pos_and_le k).1

private lemma lpeSphereInf_le {k : ℕ} {θ : EuclideanSpace ℝ (Fin (k + 1))}
    (hθ : θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    lpeSphereInf k ≤ lpeSphereObj k θ := (lpeSphereInf_pos_and_le k).2 θ hθ

/-- Explicit positive Gram eigenvalue lower bound depending only on polynomial order $k$. -/
def lpeEigenLower (k : ℕ) : ℝ := lpeSphereInf k / 2

/-- Positivity of `lpeEigenLower k`. -/
lemma lpeEigenLower_pos (k : ℕ) : 0 < lpeEigenLower k := half_pos (lpeSphereInf_pos k)

/-- Explicit positive minimum effective sample size $n h$ threshold depending only on $k$. -/
def lpeMinEffectiveSample (k : ℕ) : ℝ := max 4 (12 / lpeSphereInf k)

/-- Positivity of `lpeMinEffectiveSample k`. -/
lemma lpeMinEffectiveSample_pos (k : ℕ) : 0 < lpeMinEffectiveSample k :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Explicit positive LPE weight bound constant depending only on $k$. -/
def lpeWeightBound (k : ℕ) : ℝ := 3 / lpeEigenLower k

/-- Positivity of `lpeWeightBound k`. -/
lemma lpeWeightBound_pos (k : ℕ) : 0 < lpeWeightBound k :=
  div_pos (by norm_num) (lpeEigenLower_pos k)

private lemma poly_sq_bound_and_lip {k : ℕ} {θ : EuclideanSpace ℝ (Fin (k + 1))}
    (hθ : θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (∀ u ∈ Icc (-1 : ℝ) 1, (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2 ≤ 3) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
        |(∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2 -
          (∑ r : Fin (k + 1), θ r * lpeBasisVec k v r) ^ 2| ≤ 6 * |u - v| := by
  have hnorm_sq : ∑ r : Fin (k + 1), θ r ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp hθ, one_pow]
  have hbd : ∀ u ∈ Icc (-1 : ℝ) 1, (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2 ≤ 3 :=
    fun u hu ↦ by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun r ↦ θ r) (fun r ↦ lpeBasisVec k u r)
      rw [hnorm_sq, one_mul] at hcs; exact hcs.trans (sum_lpeBasisVec_sq_le (abs_le.mpr hu))
  refine ⟨hbd, fun u hu v hv ↦ ?_⟩
  have hdiff_sq : ((∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) -
      (∑ r : Fin (k + 1), θ r * lpeBasisVec k v r)) ^ 2 ≤ 3 * (u - v) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [show ∀ r : Fin (k + 1), θ r * lpeBasisVec k u r - θ r * lpeBasisVec k v r =
      θ r * (lpeBasisVec k u r - lpeBasisVec k v r) from fun r ↦ by ring]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ θ r)
      (fun r ↦ lpeBasisVec k u r - lpeBasisVec k v r)
    rw [hnorm_sq, one_mul] at hcs
    exact hcs.trans (sum_lpeBasisVec_sub_sq_le (abs_le.mpr hu) (abs_le.mpr hv))
  set pu := ∑ r : Fin (k + 1), θ r * lpeBasisVec k u r
  set pv := ∑ r : Fin (k + 1), θ r * lpeBasisVec k v r
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs, show pu ^ 2 - pv ^ 2 = (pu + pv) * (pu - pv) by ring, mul_pow]
  have hsum_sq : (pu + pv) ^ 2 ≤ 12 := by nlinarith [hbd u hu, hbd v hv, sq_nonneg (pu - pv)]
  exact (mul_le_mul hsum_sq hdiff_sq (sq_nonneg _) (by norm_num)).trans_eq
    (by rw [mul_pow, sq_abs]; ring)

private lemma riemann_sum_lower_bound_on_subinterval {n : ℕ} (hn : 1 ≤ n) {h a b : ℝ}
    (hh : 0 < h) (hnh : 4 ≤ (n : ℝ) * h) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hba : b - a = h)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (hf_bd : ∀ t ∈ Icc a b, 0 ≤ f t ∧ f t ≤ 3 / 2)
    (hf_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f s - f t| ≤ (3 / h) * |s - t|) :
    (1 / h) * ∫ t in a..b, f t ≤ (1 / ((n : ℝ) * h)) *
        (∑ i : Fin n, if lpeGridPoint n i ∈ Icc a b then f (lpeGridPoint n i) else 0) +
        6 / ((n : ℝ) * h) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hab : a ≤ b := by linarith
  set k₀ : ℕ := Int.toNat (Int.ceil ((n : ℝ) * a))
  set k₁ : ℕ := Int.toNat (Int.floor ((n : ℝ) * b))
  have hk₀_cast : (k₀ : ℝ) = (Int.ceil ((n : ℝ) * a) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg hn_pos.le ha0))
  have hk₁_cast : (k₁ : ℝ) = (Int.floor ((n : ℝ) * b) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hn_pos.le (ha0.trans hab)))
  have hk₀_ge : a ≤ (k₀ : ℝ) / n :=
    (le_div_iff₀ hn_pos).mpr (by rw [hk₀_cast]; linarith [Int.le_ceil ((n : ℝ) * a)])
  have hk₀_lt : (k₀ : ℝ) / n < a + 1 / n := by
    rw [div_lt_iff₀ hn_pos, hk₀_cast, add_mul, one_div_mul_cancel hn_pos.ne']
    linarith [Int.ceil_lt_add_one ((n : ℝ) * a)]
  have hk₁_le : (k₁ : ℝ) / n ≤ b :=
    (div_le_iff₀ hn_pos).mpr (by rw [hk₁_cast]; linarith [Int.floor_le ((n : ℝ) * b)])
  have hk₁_gt : b - 1 / n < (k₁ : ℝ) / n := by
    rw [lt_div_iff₀ hn_pos, hk₁_cast, sub_mul, one_div_mul_cancel hn_pos.ne']
    linarith [Int.sub_one_lt_floor ((n : ℝ) * b)]
  have hk₀_le_k₁ : k₀ ≤ k₁ := by
    have h2n : 2 * (1 / (n : ℝ)) < h := by
      rw [← mul_div_assoc, mul_one, div_lt_iff₀ hn_pos]; linarith
    exact_mod_cast ((div_lt_div_iff_of_pos_right hn_pos).mp
      (by linarith : (k₀ : ℝ) / n < (k₁ : ℝ) / n)).le
  have hk₁_le_n : k₁ ≤ n := Nat.cast_le.mp <| (by rw [hk₁_cast]; exact Int.floor_le _ :
    (k₁ : ℝ) ≤ (n : ℝ) * b).trans (mul_le_of_le_one_right hn_pos.le hb1)
  have hk₀_le_k₁_div : (k₀ : ℝ) / n ≤ (k₁ : ℝ) / n := by gcongr
  have hi_sub : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable f volume x y :=
    fun x y hax hxy hyb ↦ ContinuousOn.intervalIntegrable_of_Icc hxy
      (hf_cont.mono (Icc_subset_Icc hax hyb))
  have houter : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b → q - p ≤ 1 / n →
      ∫ t in p..q, f t ≤ (3 / 2 : ℝ) * (1 / n) := fun p q hap hpq hqb hlen ↦
    (intervalIntegral.integral_mono_on hpq (hi_sub p q hap hpq hqb) intervalIntegrable_const
      fun t ht ↦ (hf_bd t ⟨hap.trans ht.1, ht.2.trans hqb⟩).2).trans <| by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (3 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_right hlen (by norm_num)
  have hsplit : ∫ t in a..b, f t = (∫ t in a..((k₀ : ℝ) / n), f t) +
      (∫ t in ((k₀ : ℝ) / n)..((k₁ : ℝ) / n), f t) + (∫ t in ((k₁ : ℝ) / n)..b, f t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_sub a ((k₀ : ℝ) / n) le_rfl hk₀_ge (hk₀_le_k₁_div.trans hk₁_le))
      (hi_sub ((k₀ : ℝ) / n) ((k₁ : ℝ) / n) hk₀_ge hk₀_le_k₁_div hk₁_le)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi_sub a ((k₁ : ℝ) / n) le_rfl (hk₀_ge.trans hk₀_le_k₁_div) hk₁_le)
      (hi_sub ((k₁ : ℝ) / n) b (hk₀_ge.trans hk₀_le_k₁_div) hk₁_le le_rfl)
    linarith
  have hj_bounds : ∀ {j : ℕ}, k₀ ≤ j → j < k₁ → a ≤ (j : ℝ) / n ∧
      (j : ℝ) / n ≤ ((j + 1 : ℕ) : ℝ) / n ∧ (((j + 1 : ℕ) : ℝ) / n) ≤ b := fun h1 h2 ↦
    ⟨hk₀_ge.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) hn_pos.le),
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hn_pos.le,
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h2) hn_pos.le).trans hk₁_le⟩
  have hcell_bd : ∀ j ∈ Finset.Ico k₀ k₁,
      ∫ t in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), f t ≤
        (1 / n) * f (((j + 1 : ℕ) : ℝ) / n) + 3 / ((n : ℝ) ^ 2 * h) := fun j hj ↦ by
    obtain ⟨hja, hj1, hjb⟩ := hj_bounds (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
    refine (intervalIntegral.integral_mono_on hj1 (hi_sub _ _ hja hj1 hjb)
      (intervalIntegrable_const (c := f (((j + 1 : ℕ) : ℝ) / n) + (3 / h) * (1 / n)))
      fun t ht ↦ ?_).trans_eq (by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast
        field_simp [hn_pos.ne', hh.ne']; ring)
    have hdist : |t - (((j + 1 : ℕ) : ℝ) / n)| ≤ 1 / n := by
      have hlen : (((j + 1 : ℕ) : ℝ) / n) - (j : ℝ) / n = 1 / n := by push_cast; ring
      exact abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1, hlen]⟩
    linarith [(abs_sub_le_iff.mp (hf_lip t ⟨hja.trans ht.1, ht.2.trans hjb⟩ _
      ⟨hja.trans hj1, hjb⟩)).1, mul_le_mul_of_nonneg_left hdist (by positivity : (0 : ℝ) ≤ 3 / h)]
  let g : Fin n → ℝ := fun i ↦ if lpeGridPoint n i ∈ Icc a b then f (lpeGridPoint n i) else 0
  let toFin : ℕ → Fin n := fun j ↦ ⟨min j (n - 1), by omega⟩
  have hsum_pts : ∑ j ∈ Finset.Ico k₀ k₁, f (((j + 1 : ℕ) : ℝ) / n) ≤ ∑ i : Fin n, g i := by
    have h1 : ∑ j ∈ Finset.Ico k₀ k₁, f (((j + 1 : ℕ) : ℝ) / n) =
        ∑ j ∈ Finset.Ico k₀ k₁, g (toFin j) := Finset.sum_congr rfl fun j hj ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj; have hj_lt : j < n := lt_of_lt_of_le h2 hk₁_le_n
      have hpt : lpeGridPoint n (toFin j) = ((j + 1 : ℕ) : ℝ) / n := by
        simp [lpeGridPoint_apply, toFin, min_eq_left (by omega : j ≤ n - 1)]
      have hmem : lpeGridPoint n (toFin j) ∈ Icc a b := by
        rw [hpt]; exact ⟨(hj_bounds h1 h2).1.trans (hj_bounds h1 h2).2.1, (hj_bounds h1 h2).2.2⟩
      have hg_eq : g (toFin j) = f (lpeGridPoint n (toFin j)) := by simp only [g]; split_ifs; rfl
      rw [hg_eq, hpt]
    have h2 : ∑ j ∈ Finset.Ico k₀ k₁, g (toFin j) =
        ∑ i ∈ (Finset.Ico k₀ k₁).image toFin, g i := (Finset.sum_image fun j₁ hj₁ j₂ hj₂ hEq ↦ by
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
      have hlt1 : j₁ < n := lt_of_lt_of_le hj₁.2 hk₁_le_n
      have hlt2 : j₂ < n := lt_of_lt_of_le hj₂.2 hk₁_le_n
      have hv := congrArg Fin.val hEq
      simp only [toFin, min_eq_left (by omega : j₁ ≤ n - 1),
        min_eq_left (by omega : j₂ ≤ n - 1)] at hv; exact hv).symm
    refine (h1.trans h2).trans_le (Finset.sum_le_univ_sum_of_nonneg fun i ↦ ?_)
    change 0 ≤ if lpeGridPoint n i ∈ Icc a b then f (lpeGridPoint n i) else 0
    split_ifs with hi
    · exact (hf_bd _ hi).1
    · exact le_rfl
  have hcard_le : ((Finset.Ico k₀ k₁).card : ℝ) ≤ (n : ℝ) * h := by
    rw [Nat.card_Ico, Nat.cast_sub hk₀_le_k₁]
    exact ((div_le_iff₀ hn_pos).mp (by rw [sub_div]; linarith :
      ((k₁ : ℝ) - (k₀ : ℝ)) / n ≤ h)).trans_eq (mul_comm _ _)
  have hmid_bd : ∫ t in ((k₀ : ℝ) / n)..((k₁ : ℝ) / n), f t ≤
      (1 / n) * (∑ i : Fin n, g i) + 3 * (1 / n) := by
    rw [(intervalIntegral.sum_integral_adjacent_intervals_Ico hk₀_le_k₁ fun j hj ↦
      let ⟨hja, hj1, hjb⟩ := hj_bounds (Set.mem_Ico.mp hj).1 (Set.mem_Ico.mp hj).2
      hi_sub _ _ hja hj1 hjb).symm]
    refine (Finset.sum_le_sum hcell_bd).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    calc (1 / n) * ∑ j ∈ Finset.Ico k₀ k₁, f (((j + 1 : ℕ) : ℝ) / n) +
          ((Finset.Ico k₀ k₁).card : ℝ) * (3 / ((n : ℝ) ^ 2 * h))
        ≤ (1 / n) * (∑ i : Fin n, g i) + ((n : ℝ) * h) * (3 / ((n : ℝ) ^ 2 * h)) := by gcongr
      _ = (1 / n) * (∑ i : Fin n, g i) + 3 * (1 / n) := by field_simp [hn_pos.ne', hh.ne']
  have hleft_bd := houter a ((k₀ : ℝ) / n) le_rfl hk₀_ge (hk₀_le_k₁_div.trans hk₁_le) (by linarith)
  have hright_bd := houter ((k₁ : ℝ) / n) b (hk₀_ge.trans hk₀_le_k₁_div) hk₁_le le_rfl (by linarith)
  exact (mul_le_mul_of_nonneg_left (by linarith : ∫ t in a..b, f t ≤
    (1 / n) * (∑ i : Fin n, g i) + 6 * (1 / n)) (by positivity : 0 ≤ 1 / h)).trans_eq (by ring)

private lemma lpeSphereInf_le_dotProduct_unit {k n : ℕ} (hn : 1 ≤ n) {h x : ℝ} (hh₀ : 0 < h)
    (hh₁ : h ≤ 1 / 2) (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h) (hx : x ∈ Icc (0 : ℝ) 1)
    {θ : EuclideanSpace ℝ (Fin (k + 1))}
    (hθ : θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    lpeEigenLower k ≤ (WithLp.ofLp θ) ⬝ᵥ (equispacedRectGramMatrix k n h x *ᵥ WithLp.ofLp θ) := by
  have hnh4 : 4 ≤ (n : ℝ) * h := (le_max_left _ _).trans hnh
  have h6le : 6 / ((n : ℝ) * h) ≤ lpeSphereInf k / 2 := by
    have hsp := lpeSphereInf_pos k; have hnh_pos : 0 < (n : ℝ) * h := by linarith
    rw [div_le_div_iff₀ hnh_pos zero_lt_two]
    linarith [(div_le_iff₀ hsp).mp ((le_max_right _ _ : 12 / lpeSphereInf k ≤ _).trans hnh)]
  obtain ⟨hbd_poly, hlip_poly⟩ := poly_sq_bound_and_lip hθ
  let g : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * (∑ r : Fin (k + 1), θ r * lpeBasisVec k ((t - x) / h) r) ^ 2
  have hg_cont : Continuous g := continuous_const.mul ((continuous_finsetSum Finset.univ fun r _ ↦
    continuous_const.mul (((continuous_apply r).comp (continuous_lpeBasisVec k)).comp
      ((continuous_id.sub continuous_const).div_const h))).pow 2)
  have riemann_branch : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → b - a = h →
      (∀ t ∈ Icc a b, (t - x) / h ∈ Icc (-1 : ℝ) 1) → (1 / h) * ∫ t in a..b, g t ≤
        (WithLp.ofLp θ) ⬝ᵥ (equispacedRectGramMatrix k n h x *ᵥ WithLp.ofLp θ) +
          6 / ((n : ℝ) * h) := fun a b ha0 hb1 hba hsub ↦ by
    have hsum_le : (1 / ((n : ℝ) * h)) *
          (∑ i : Fin n, if lpeGridPoint n i ∈ Icc a b then g (lpeGridPoint n i) else 0) ≤
        (WithLp.ofLp θ) ⬝ᵥ (equispacedRectGramMatrix k n h x *ᵥ WithLp.ofLp θ) := by
      rw [equispacedRectGramMatrix_def, dotProduct_lpeGramMatrix_mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · have hrect : rectKernel ((lpeGridPoint n i - x) / h) = 1 / 2 := by
          rw [rectKernel_apply, Set.indicator_of_mem (hsub _ hi)]
        simp only [g, hrect, one_div, dotProduct]; ring_nf; exact le_rfl
      · rw [mul_zero]; exact mul_nonneg (mul_nonneg (by positivity)
          (isDensityKernel_rectKernel.nonneg _)) (sq_nonneg _)
    have hbd_g : ∀ t ∈ Icc a b, 0 ≤ g t ∧ g t ≤ 3 / 2 := fun t ht ↦
      ⟨mul_nonneg (by norm_num) (sq_nonneg _),
        (mul_le_mul_of_nonneg_left (hbd_poly _ (hsub t ht)) (by norm_num)).trans_eq (by norm_num)⟩
    have hlip_g : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |g s - g t| ≤ (3 / h) * |s - t| :=
      fun s hs t ht ↦ by
        dsimp [g]; rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hlip := hlip_poly _ (hsub s hs) _ (hsub t ht)
        rw [show (s - x) / h - (t - x) / h = (s - t) / h by ring, abs_div, abs_of_pos hh₀] at hlip
        exact (mul_le_mul_of_nonneg_left hlip (by norm_num)).trans_eq (by ring)
    linarith [riemann_sum_lower_bound_on_subinterval hn hh₀ hnh4 ha0 hb1 hba hg_cont.continuousOn
      hbd_g hlip_g]
  have hcov : ∀ c d : ℝ, (1 / 2 : ℝ) * ∫ u in c..d,
      (∑ r : Fin (k + 1), θ r * lpeBasisVec k u r) ^ 2 =
        (1 / h) * ∫ t in (h * c + x)..(h * d + x), g t := fun c d ↦ by
    have hcov_eq := intervalIntegral.integral_comp_mul_add
      (fun t ↦ (∑ r : Fin (k + 1), θ r * lpeBasisVec k ((t - x) / h) r) ^ 2) hh₀.ne' x
      (a := c) (b := d)
    have harg : ∀ u : ℝ, (h * u + x - x) / h = u := fun u ↦ by field_simp [hh₀.ne']; ring
    simp_rw [harg, smul_eq_mul] at hcov_eq
    rw [hcov_eq, one_div, show (∫ t in (h * c + x)..(h * d + x), g t) = (1 / 2 : ℝ) *
      ∫ t in (h * c + x)..(h * d + x), (∑ r : Fin (k + 1), θ r *
        lpeBasisVec k ((t - x) / h) r) ^ 2 from intervalIntegral.integral_const_mul _ _]
    ring
  have hsub_iff : ∀ a b : ℝ, x - h ≤ a → b ≤ x + h →
      ∀ t ∈ Icc a b, (t - x) / h ∈ Icc (-1 : ℝ) 1 := fun a b ha hb t ht ↦ by
    rw [mem_Icc, le_div_iff₀ hh₀, div_le_iff₀ hh₀]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hobj_le : lpeSphereObj k θ ≤ (WithLp.ofLp θ) ⬝ᵥ
      (equispacedRectGramMatrix k n h x *ᵥ WithLp.ofLp θ) + 6 / ((n : ℝ) * h) := by
    rcases le_total x (1 / 2) with hx_left | hx_right
    · have h1 : (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, (∑ r, θ r * lpeBasisVec k u r) ^ 2 =
          (1 / h) * ∫ t in x..(x + h), g t := by simpa [add_comm h x] using hcov 0 1
      exact (min_le_left _ _).trans (h1 ▸ riemann_branch x (x + h) hx.1 (by linarith) (by ring)
        (hsub_iff x (x + h) (by linarith) le_rfl))
    · have h1 : (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..0, (∑ r, θ r * lpeBasisVec k u r) ^ 2 =
          (1 / h) * ∫ t in (x - h)..x, g t := by simpa [neg_add_eq_sub] using hcov (-1) 0
      exact (min_le_right _ _).trans (h1 ▸ riemann_branch (x - h) x (by linarith) hx.2 (by ring)
        (hsub_iff (x - h) x le_rfl (by linarith)))
  have hinf := lpeSphereInf_le hθ; change lpeSphereInf k / 2 ≤ _; linarith

/-- Uniform quadratic lower bound for `equispacedRectGramMatrix` (Tsybakov Proposition 1.12 /
Lemma 1.3): under $n \ge 1$, $0 < h \le 1/2$, $n h \ge \mathrm{lpeMinEffectiveSample}(k)$, and
$x \in [0, 1]$, we have $\lambda_0(k) \sum_{r=0}^k v_r^2 \le v^T \mathcal{B}_{nx} v$. -/
theorem lpeEigenLower_mul_sum_sq_le_dotProduct_mulVec {k n : ℕ} (hn : 1 ≤ n) {h x : ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 2) (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h)
    (hx : x ∈ Icc (0 : ℝ) 1) (v : Fin (k + 1) → ℝ) :
    lpeEigenLower k * ∑ r : Fin (k + 1), v r ^ 2 ≤
      v ⬝ᵥ (equispacedRectGramMatrix k n h x *ᵥ v) := by
  by_cases hv : ∑ r : Fin (k + 1), v r ^ 2 = 0
  · rw [hv, mul_zero]; simpa only [star_trivial] using
      (equispacedRectGramMatrix_posSemidef k n hh₀.le x).dotProduct_mulVec_nonneg v
  · have hv_pos : 0 < ∑ r : Fin (k + 1), v r ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hv)
    set N : ℝ := √(∑ r : Fin (k + 1), v r ^ 2)
    have hN_pos : 0 < N := Real.sqrt_pos.mpr hv_pos
    have hN_sq : N ^ 2 = ∑ r : Fin (k + 1), v r ^ 2 := Real.sq_sqrt hv_pos.le
    let θ : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (fun r ↦ v r / N)
    have hθ : θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp only [θ, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div, hN_sq,
        div_self hv_pos.ne', Real.sqrt_one]
    have hunit := lpeSphereInf_le_dotProduct_unit hn hh₀ hh₁ hnh hx hθ
    have hquad : (WithLp.ofLp θ) ⬝ᵥ (equispacedRectGramMatrix k n h x *ᵥ WithLp.ofLp θ) =
        (N ^ 2)⁻¹ * (v ⬝ᵥ (equispacedRectGramMatrix k n h x *ᵥ v)) := by
      have hv_eq : v = N • WithLp.ofLp θ := by ext r; simp [θ, mul_div_cancel₀ _ hN_pos.ne']
      conv_rhs => rw [hv_eq]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      field_simp [hN_pos.ne']
    rw [hquad] at hunit
    exact ((mul_le_mul_of_nonneg_right hunit (sq_nonneg N)).trans_eq'
      (by rw [hN_sq])).trans_eq (by field_simp [hN_pos.ne'])

/-- Positive definiteness of `equispacedRectGramMatrix k n h x` under Proposition 1.12. -/
theorem equispacedRectGramMatrix_posDef {k n : ℕ} (hn : 1 ≤ n) {h x : ℝ} (hh₀ : 0 < h)
    (hh₁ : h ≤ 1 / 2) (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h) (hx : x ∈ Icc (0 : ℝ) 1) :
    (equispacedRectGramMatrix k n h x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (equispacedRectGramMatrix_isHermitian k n h x)
    fun v hv ↦ ?_
  simp only [star_trivial]
  have hsum_pos : 0 < ∑ r : Fin (k + 1), v r ^ 2 := by
    by_contra hle; push Not at hle
    have hzero := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hzero
    exact hv (funext fun r ↦ sq_eq_zero_iff.mp (hzero r (Finset.mem_univ r)))
  exact (mul_pos (lpeEigenLower_pos k) hsum_pos).trans_le
    (lpeEigenLower_mul_sum_sq_le_dotProduct_mulVec hn hh₀ hh₁ hnh hx v)

/-- Uniform $L^2$ operator bound on the inverse Gram matrix:
$\|\mathcal{B}_{nx}^{-1} v\|_2^2 \le \lambda_0(k)^{-2} \|v\|_2^2$. -/
theorem sum_inv_mulVec_sq_le {k n : ℕ} (hn : 1 ≤ n) {h x : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 2)
    (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h) (hx : x ∈ Icc (0 : ℝ) 1)
    (v : Fin (k + 1) → ℝ) :
    ∑ r : Fin (k + 1), ((equispacedRectGramMatrix k n h x)⁻¹ *ᵥ v) r ^ 2 ≤
      (lpeEigenLower k)⁻¹ ^ 2 * ∑ r : Fin (k + 1), v r ^ 2 := by
  set B := equispacedRectGramMatrix k n h x; set w : Fin (k + 1) → ℝ := B⁻¹ *ᵥ v
  by_cases hw : ∑ r : Fin (k + 1), w r ^ 2 = 0
  · rw [hw]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hw_pos : 0 < ∑ r : Fin (k + 1), w r ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hw)
    have hB_det : IsUnit B.det :=
      (Matrix.isUnit_iff_isUnit_det B).mp (equispacedRectGramMatrix_posDef hn hh₀ hh₁ hnh hx).isUnit
    have hlo : lpeEigenLower k * ∑ r : Fin (k + 1), w r ^ 2 ≤ w ⬝ᵥ v := by
      have hBw : B *ᵥ w = v := by
        simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB_det, Matrix.one_mulVec]
      rw [← hBw]; exact lpeEigenLower_mul_sum_sq_le_dotProduct_mulVec hn hh₀ hh₁ hnh hx w
    have hlam_pos : 0 < lpeEigenLower k := lpeEigenLower_pos k
    have hsq : (lpeEigenLower k * ∑ r : Fin (k + 1), w r ^ 2) ^ 2 ≤
        (∑ r : Fin (k + 1), w r ^ 2) * ∑ r : Fin (k + 1), v r ^ 2 :=
      (pow_le_pow_left₀ (mul_nonneg hlam_pos.le hw_pos.le) hlo 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v)
    rw [mul_pow, sq] at hsq; rw [inv_pow]
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hlam_pos)).mpr (by nlinarith)

/-- Weight normalization (Proposition 1.12(i), degree $0$): $\sum_{i=1}^n W_{ni}^*(x) = 1$. -/
theorem sum_equispacedRectWeight_eq_one {k n : ℕ} (hn : 1 ≤ n) {h x : ℝ} (hh₀ : 0 < h)
    (hh₁ : h ≤ 1 / 2) (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∑ i : Fin n, equispacedRectWeight k n h x i = 1 :=
  sum_lpeWeight_eq_one ((Matrix.isUnit_iff_isUnit_det _).mp
    (equispacedRectGramMatrix_posDef hn hh₀ hh₁ hnh hx).isUnit)

/-- Higher polynomial moment annihilation (Proposition 1.12(i)):
$\sum_{i=1}^n (x_i - x)^r W_{ni}^*(x) = 0$ for all $1 \le r \le k$. -/
theorem sum_sub_pow_mul_equispacedRectWeight_eq_zero {k n : ℕ} (hn : 1 ≤ n) {h x : ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 2) (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h)
    (hx : x ∈ Icc (0 : ℝ) 1) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    ∑ i : Fin n, (lpeGridPoint n i - x) ^ r * equispacedRectWeight k n h x i = 0 :=
  sum_sub_pow_mul_lpeWeight_eq_zero ((Matrix.isUnit_iff_isUnit_det _).mp
    (equispacedRectGramMatrix_posDef hn hh₀ hh₁ hnh hx).isUnit) hh₀.ne' hr1 hrk

/-- Compact support of LPE weights: $W_{ni}^*(x) = 0$ whenever $|(x_i - x)/h| > 1$. -/
lemma equispacedRectWeight_eq_zero_of_one_lt_abs {k n : ℕ} {h x : ℝ} {i : Fin n}
    (hi : 1 < |(lpeGridPoint n i - x) / h|) : equispacedRectWeight k n h x i = 0 := by
  have hnot : (lpeGridPoint n i - x) / h ∉ Icc (-1 : ℝ) 1 := fun hmem ↦ hi.not_ge (abs_le.mpr hmem)
  rw [equispacedRectWeight_apply, rectKernel_apply, Set.indicator_of_notMem hnot,
    mul_zero, zero_mul]

private lemma abs_equispacedRectWeight_le_inv_eigen {k n : ℕ} (hn : 1 ≤ n) {h x : ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 2) (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h)
    (hx : x ∈ Icc (0 : ℝ) 1) {i : Fin n} (hi : |(lpeGridPoint n i - x) / h| ≤ 1) :
    |equispacedRectWeight k n h x i| ≤ (1 / lpeEigenLower k) / ((n : ℝ) * h) := by
  have hrect : rectKernel ((lpeGridPoint n i - x) / h) = 1 / 2 := by
    rw [rectKernel_apply, Set.indicator_of_mem (abs_le.mp hi)]
  have hnh_pos : 0 < (n : ℝ) * h := by positivity
  have hvec_sq : (((equispacedRectGramMatrix k n h x)⁻¹ *ᵥ
      lpeBasisVec k ((lpeGridPoint n i - x) / h)) 0) ^ 2 ≤ (lpeEigenLower k)⁻¹ ^ 2 * 3 :=
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)).trans <|
      (sum_inv_mulVec_sq_le hn hh₀ hh₁ hnh hx _).trans
        (mul_le_mul_of_nonneg_left (sum_lpeBasisVec_sq_le hi) (sq_nonneg _))
  have hvec_abs : |((equispacedRectGramMatrix k n h x)⁻¹ *ᵥ
      lpeBasisVec k ((lpeGridPoint n i - x) / h)) 0| ≤ 2 / lpeEigenLower k :=
    (sq_le_sq₀ (abs_nonneg _) (div_nonneg zero_le_two (lpeEigenLower_pos k).le)).mp <| by
      rw [sq_abs]; exact hvec_sq.trans ((mul_le_mul_of_nonneg_left
        (by norm_num : (3 : ℝ) ≤ 2 ^ 2) (sq_nonneg _)).trans_eq (by ring))
  rw [equispacedRectWeight_apply, hrect, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hnh_pos), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_mul_of_nonneg_left hvec_abs (by positivity)).trans_eq (by ring)

/-- Pointwise upper bound on LPE weights (Proposition 1.12(ii)):
$|W_{ni}^*(x)| \le \frac{\mathrm{lpeWeightBound}(k)}{n h}$. -/
theorem abs_equispacedRectWeight_le {k n : ℕ} (hn : 1 ≤ n) {h x : ℝ} (hh₀ : 0 < h)
    (hh₁ : h ≤ 1 / 2) (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h) (hx : x ∈ Icc (0 : ℝ) 1)
    (i : Fin n) : |equispacedRectWeight k n h x i| ≤ lpeWeightBound k / ((n : ℝ) * h) := by
  by_cases hi : 1 < |(lpeGridPoint n i - x) / h|
  · rw [equispacedRectWeight_eq_zero_of_one_lt_abs hi, abs_zero]
    exact div_nonneg (lpeWeightBound_pos k).le (by positivity)
  · refine (abs_equispacedRectWeight_le_inv_eigen hn hh₀ hh₁ hnh hx (not_lt.mp hi)).trans ?_
    unfold lpeWeightBound; have hlam := lpeEigenLower_pos k
    have hnh_pos : 0 < (n : ℝ) * h := by positivity
    gcongr; norm_num

private lemma card_filter_abs_sub_div_le {n : ℕ} {h x : ℝ} (hh : 0 < h) (hnh : 1 ≤ (n : ℝ) * h) :
    ((Finset.univ.filter fun i : Fin n ↦ |(lpeGridPoint n i - x) / h| ≤ 1).card : ℝ) ≤
      3 * (n : ℝ) * h := by
  have hn_pos : (0 : ℝ) < n := by
    by_contra hn0; linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn0) hh.le]
  set S := Finset.univ.filter fun i : Fin n ↦ |(lpeGridPoint n i - x) / h| ≤ 1
  let a : ℤ := Int.ceil ((n : ℝ) * x - (n : ℝ) * h - 1)
  let b : ℤ := Int.floor ((n : ℝ) * x + (n : ℝ) * h - 1)
  have hmem : ∀ i ∈ S, (i : ℤ) ∈ Finset.Icc a b := fun i hi ↦ by
    have hle := (Finset.mem_filter.mp hi).2
    rw [abs_div, abs_of_pos hh, div_le_one hh, lpeGridPoint_apply, abs_le] at hle
    have h1 := mul_le_mul_of_nonneg_right (by linarith [hle.1] : -h + x ≤ ((i : ℕ) + 1 : ℝ) / n)
      hn_pos.le
    have h2 := mul_le_mul_of_nonneg_right (by linarith [hle.2] : ((i : ℕ) + 1 : ℝ) / n ≤ h + x)
      hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne'] at h1 h2
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by exact_mod_cast (by linarith :
      (n : ℝ) * x - (n : ℝ) * h - 1 ≤ (i : ℕ))), Int.le_floor.mpr (by exact_mod_cast (by linarith :
      ((i : ℕ) : ℝ) ≤ (n : ℝ) * x + (n : ℝ) * h - 1))⟩
  have hcast_le : (S.card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := Nat.cast_le.mpr <|
    Finset.card_le_card_of_injOn (fun i : Fin n ↦ (i : ℤ)) (fun i hi ↦ by exact_mod_cast hmem i hi)
      fun i _ j _ hEq ↦ Fin.ext (Nat.cast_injective (Int.ofNat.inj hEq))
  rw [Int.card_Icc] at hcast_le
  have hmax : (((b + 1 - a).toNat : ℤ) : ℝ) ≤ max ((b : ℝ) + 1 - (a : ℝ)) 0 := by
    rcases le_total 0 (b + 1 - a) with h0 | h0
    · rw [Int.toNat_of_nonneg h0]; push_cast; exact le_max_left _ _
    · rw [Int.toNat_of_nonpos h0]; push_cast; exact le_max_right _ _
  have hreal_bound : (b : ℝ) + 1 - (a : ℝ) ≤ 3 * (n : ℝ) * h := by
    linarith [Int.floor_le ((n : ℝ) * x + (n : ℝ) * h - 1),
      Int.le_ceil ((n : ℝ) * x - (n : ℝ) * h - 1)]
  have hcast_eq : (((b + 1 - a).toNat : ℕ) : ℝ) = (((b + 1 - a).toNat : ℤ) : ℝ) := rfl
  linarith [max_le hreal_bound (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) * h)]

/-- $\ell^1$ sum bound on LPE weights (Proposition 1.12(iii)):
$\sum_{i=1}^n |W_{ni}^*(x)| \le \mathrm{lpeWeightBound}(k)$. -/
theorem sum_abs_equispacedRectWeight_le {k n : ℕ} (hn : 1 ≤ n) {h x : ℝ} (hh₀ : 0 < h)
    (hh₁ : h ≤ 1 / 2) (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∑ i : Fin n, |equispacedRectWeight k n h x i| ≤ lpeWeightBound k := by
  set S := Finset.univ.filter fun i : Fin n ↦ |(lpeGridPoint n i - x) / h| ≤ 1
  have hnh1 : 1 ≤ (n : ℝ) * h := by
    linarith [(le_max_left _ _ : 4 ≤ lpeMinEffectiveSample k).trans hnh]
  have hnh_pos : 0 < (n : ℝ) * h := by linarith
  have hsplit : ∑ i : Fin n, |equispacedRectWeight k n h x i| =
      ∑ i ∈ S, |equispacedRectWeight k n h x i| := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    rw [equispacedRectWeight_eq_zero_of_one_lt_abs (by
      by_contra hle; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hle⟩)), abs_zero]
  rw [hsplit]
  refine (Finset.sum_le_sum fun i hi ↦ abs_equispacedRectWeight_le_inv_eigen hn hh₀ hh₁ hnh hx
    (Finset.mem_filter.mp hi).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (card_filter_abs_sub_div_le hh₀ hnh1)
    (div_nonneg (one_div_nonneg.mpr (lpeEigenLower_pos k).le) hnh_pos.le)).trans_eq
    (by unfold lpeWeightBound; field_simp [hnh_pos.ne'])

/-- $\ell^2$ sum bound on LPE weights:
$\sum_{i=1}^n W_{ni}^*(x)^2 \le \frac{\mathrm{lpeWeightBound}(k)^2}{n h}$. -/
theorem sum_equispacedRectWeight_sq_le {k n : ℕ} (hn : 1 ≤ n) {h x : ℝ} (hh₀ : 0 < h)
    (hh₁ : h ≤ 1 / 2) (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∑ i : Fin n, equispacedRectWeight k n h x i ^ 2 ≤ lpeWeightBound k ^ 2 / ((n : ℝ) * h) := by
  have hpt := abs_equispacedRectWeight_le hn hh₀ hh₁ hnh hx
  have hl1 := sum_abs_equispacedRectWeight_le hn hh₀ hh₁ hnh hx
  have hbd_nn : 0 ≤ lpeWeightBound k / ((n : ℝ) * h) :=
    div_nonneg (lpeWeightBound_pos k).le (by positivity)
  have hrew : ∑ i : Fin n, equispacedRectWeight k n h x i ^ 2 =
      ∑ i : Fin n, |equispacedRectWeight k n h x i| * |equispacedRectWeight k n h x i| :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs]
  rw [hrew]
  refine ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hpt i) (abs_nonneg _)).trans_eq
    (Finset.mul_sum _ _ _).symm).trans ?_
  exact (mul_le_mul_of_nonneg_left hl1 hbd_nn).trans_eq (by ring)

end TsybakovProps

/-! ### 4. Uniform Taylor–Hölder Bias Bound -/

section HolderBias

private def lpeTaylorRemainder (f : ℝ → ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  f y - ∑ r ∈ Finset.range (k + 1),
    (iteratedDerivWithin r f (Icc (0 : ℝ) 1) x / (r.factorial : ℝ)) * (y - x) ^ r

private lemma abs_lpeTaylorRemainder_le {β L : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : Real.IsBetaHolderOn β L 0 1 f) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : |lpeTaylorRemainder f (Real.holderOrder β) x y| ≤
      (L / ((Real.holderOrder β).factorial : ℝ)) * |y - x| ^ β := by
  set k : ℕ := Real.holderOrder β; have hL : 0 ≤ L := hf.nonneg_const zero_lt_one
  rcases eq_or_ne x y with rfl | hxy
  · simp only [lpeTaylorRemainder, sub_self, zero_pow_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte, Nat.factorial_zero,
      Nat.cast_one, div_one, iteratedDerivWithin_zero, abs_zero, Real.zero_rpow hβ.ne']; positivity
  · rcases eq_or_ne k 0 with hk0 | hk_ne
    · have hk0' : Real.holderOrder β = 0 := hk0; have hf_hold := hf.holder_iteratedDerivWithin hy hx
      change |lpeTaylorRemainder f (Real.holderOrder β) x y| ≤
        (L / ((Real.holderOrder β).factorial : ℝ)) * |y - x| ^ β
      rw [hk0'] at hf_hold ⊢; simpa [lpeTaylorRemainder, iteratedDerivWithin_zero] using hf_hold
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      have hcd : ContDiffOn ℝ (m + 1 : ℕ) f (Icc (0 : ℝ) 1) := by
        have h := hf.contDiffOn
        rwa [show (Real.holderOrder β : WithTop ℕ∞) = ((m + 1 : ℕ) : WithTop ℕ∞) from
          by exact_mod_cast hm] at h
      have hsub : uIcc x y ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx hy
      have hU_xy := uniqueDiffOn_uIcc hxy; have hU_01 := uniqueDiffOn_Icc zero_lt_one
      have hdiff_xy : DifferentiableOn ℝ (iteratedDerivWithin m f (uIcc x y)) (uIoo x y) :=
        ((hcd.mono hsub).differentiableOn_iteratedDerivWithin
          (by exact_mod_cast Nat.lt_succ_self m) hU_xy).mono Ioo_subset_Icc_self
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange hxy
        ((hcd.mono hsub).of_le (by exact_mod_cast Nat.le_succ m)) hdiff_xy
      have hderiv_eq : ∀ r : ℕ, r ≤ m + 1 → ∀ z ∈ uIcc x y,
          iteratedDerivWithin r f (uIcc x y) z = iteratedDerivWithin r f (Icc (0 : ℝ) 1) z :=
        fun r hr z hz ↦ congrArg (fun φ ↦ φ fun _ ↦ 1)
          (iteratedFDerivWithin_subset hsub hU_xy hU_01 (hcd.of_le (by exact_mod_cast hr)) hz)
      have htaylor_eq : taylorWithinEval f m (uIcc x y) x y = ∑ r ∈ Finset.range (m + 1),
          (iteratedDerivWithin r f (Icc (0 : ℝ) 1) x / (r.factorial : ℝ)) * (y - x) ^ r := by
        rw [taylor_within_apply]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hderiv_eq r (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) x
          left_mem_uIcc, smul_eq_mul]; ring
      have hrem_eq : lpeTaylorRemainder f k x y = ((iteratedDerivWithin k f (Icc (0 : ℝ) 1) ξ -
          iteratedDerivWithin k f (Icc (0 : ℝ) 1) x) / (k.factorial : ℝ)) * (y - x) ^ k := by
        rw [lpeTaylorRemainder, hm, Finset.sum_range_succ, ← htaylor_eq]
        rw [hderiv_eq (m + 1) le_rfl ξ (Ioo_subset_Icc_self hξ_mem)] at hξ_eq
        rw [show f y - (taylorWithinEval f m (uIcc x y) x y + iteratedDerivWithin (m + 1) f
            (Icc (0 : ℝ) 1) x / ((m + 1).factorial : ℝ) * (y - x) ^ (m + 1)) = (f y -
              taylorWithinEval f m (uIcc x y) x y) - iteratedDerivWithin (m + 1) f (Icc (0 : ℝ) 1)
                x / ((m + 1).factorial : ℝ) * (y - x) ^ (m + 1) by ring, hξ_eq]
        simp only [Nat.succ_eq_add_one]; ring
      have hhold := hf.holder_iteratedDerivWithin (hsub (Ioo_subset_Icc_self hξ_mem)) hx
      have hdist_ξ : |ξ - x| ≤ |y - x| := by
        rcases le_total x y with hle | hle
        · rw [uIoo_of_le hle] at hξ_mem
          rw [abs_of_pos (sub_pos.mpr hξ_mem.1), abs_of_pos (sub_pos.mpr (hle.lt_of_ne hxy))]
          linarith [hξ_mem.2]
        · rw [uIoo_of_ge hle] at hξ_mem
          rw [abs_sub_comm ξ x, abs_sub_comm y x, abs_of_pos (sub_pos.mpr hξ_mem.2),
            abs_of_pos (sub_pos.mpr (hle.lt_of_ne hxy.symm))]
          linarith [hξ_mem.1]
      have hrpow_le := Real.rpow_le_rpow (abs_nonneg _) hdist_ξ (Real.sub_holderOrder_pos hβ).le
      have hrpow_mul : |y - x| ^ (β - (k : ℝ)) * |y - x| ^ k = |y - x| ^ β := by
        rw [← Real.rpow_natCast |y - x| k, ← Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr hxy.symm)),
          sub_add_cancel]
      rw [hrem_eq, abs_mul, abs_div, Nat.abs_cast, abs_pow]
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hhold.trans
        (mul_le_mul_of_nonneg_left hrpow_le hL)) (by positivity)) (by positivity)).trans_eq
        (by rw [← hrpow_mul]; ring)

/-- **Uniform Taylor–Hölder bias bound**: for $\beta > 0$,
$f \in \Sigma(\beta, L)$ on $[0, 1]$, $k = \lceil \beta \rceil - 1$, $n \ge 1$, $0 < h \le 1/2$,
$n h \ge \mathrm{lpeMinEffectiveSample}(k)$, and $x \in [0, 1]$,
$\left|\sum_{i=1}^n f(x_i) W_{ni}^*(x) - f(x)\right| \le
\frac{\mathrm{lpeWeightBound}(k) \cdot L}{k!}\, h^\beta$. -/
theorem abs_sum_mul_equispacedRectWeight_sub_le_of_isBetaHolderOn {β L : ℝ} (hβ : 0 < β)
    {f : ℝ → ℝ} (hf : Real.IsBetaHolderOn β L 0 1 f) {n : ℕ} (hn : 1 ≤ n) {h x : ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 2)
    (hnh : lpeMinEffectiveSample (Real.holderOrder β) ≤ (n : ℝ) * h) (hx : x ∈ Icc (0 : ℝ) 1) :
    |∑ i : Fin n, f (lpeGridPoint n i) * equispacedRectWeight (Real.holderOrder β) n h x i -
        f x| ≤
      (lpeWeightBound (Real.holderOrder β) * L / ((Real.holderOrder β).factorial : ℝ)) *
        h ^ β := by
  set k : ℕ := Real.holderOrder β; have hL : 0 ≤ L := hf.nonneg_const zero_lt_one
  have hone := sum_equispacedRectWeight_eq_one hn hh₀ hh₁ hnh hx
  have hsum_poly : ∑ i : Fin n, (∑ r ∈ Finset.range (k + 1), (iteratedDerivWithin r f
      (Icc (0 : ℝ) 1) x / (r.factorial : ℝ)) * (lpeGridPoint n i - x) ^ r) *
        equispacedRectWeight k n h x i = f x := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.sum_range_succ']
    have hhigher : ∑ r ∈ Finset.range k, ∑ i : Fin n, (iteratedDerivWithin (r + 1) f
        (Icc (0 : ℝ) 1) x / ((r + 1).factorial : ℝ)) * (lpeGridPoint n i - x) ^ (r + 1) *
          equispacedRectWeight k n h x i = 0 := Finset.sum_eq_zero fun r hr ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [sum_sub_pow_mul_equispacedRectWeight_eq_zero hn hh₀ hh₁ hnh hx (Nat.succ_pos r)
        (Finset.mem_range.mp hr), mul_zero]
    rw [hhigher, zero_add]; simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
      mul_one, iteratedDerivWithin_zero, ← Finset.mul_sum, hone]
  have h_id : ∑ i : Fin n, f (lpeGridPoint n i) * equispacedRectWeight k n h x i - f x =
      ∑ i : Fin n, lpeTaylorRemainder f k x (lpeGridPoint n i) *
        equispacedRectWeight k n h x i := by
    rw [← hsum_poly, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [lpeTaylorRemainder, sub_mul]
  have hterm_bd : ∀ i : Fin n, |lpeTaylorRemainder f k x (lpeGridPoint n i) *
      equispacedRectWeight k n h x i| ≤
        (L / (k.factorial : ℝ) * h ^ β) * |equispacedRectWeight k n h x i| := fun i ↦ by
    by_cases hi : 1 < |(lpeGridPoint n i - x) / h|
    · rw [equispacedRectWeight_eq_zero_of_one_lt_abs hi, mul_zero, abs_zero, mul_zero]
    · have hdist : |lpeGridPoint n i - x| ≤ h := by
        have h' := not_lt.mp hi; rwa [abs_div, abs_of_pos hh₀, div_le_one hh₀] at h'
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_lpeTaylorRemainder_le hβ hf hx
        (lpeGridPoint_mem_Icc n i)) (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist hβ.le)
            (by positivity)) (abs_nonneg _))
  rw [h_id]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm_bd i)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_abs_equispacedRectWeight_le hn hh₀ hh₁ hnh hx)
    (by positivity)).trans_eq (by ring)

/-- Uniform Taylor–Hölder bias bound formulated directly for `localPolynomialEstimator`. -/
theorem abs_localPolynomialEstimator_sub_le_of_isBetaHolderOn {β L : ℝ} (hβ : 0 < β)
    {f : ℝ → ℝ} (hf : Real.IsBetaHolderOn β L 0 1 f) {n : ℕ} (hn : 1 ≤ n) {h x : ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 2)
    (hnh : lpeMinEffectiveSample (Real.holderOrder β) ≤ (n : ℝ) * h) (hx : x ∈ Icc (0 : ℝ) 1) :
    |localPolynomialEstimator (Real.holderOrder β) n h (fun i ↦ f (lpeGridPoint n i)) x - f x| ≤
      (lpeWeightBound (Real.holderOrder β) * L / ((Real.holderOrder β).factorial : ℝ)) *
        h ^ β := by
  rw [localPolynomialEstimator_apply]
  exact abs_sum_mul_equispacedRectWeight_sub_le_of_isBetaHolderOn hβ hf hn hh₀ hh₁ hnh hx

end HolderBias

/-! ### 5. Piecewise Discretization Helper for Supremum Bounds -/

section Discretization

/-- Boxcar score vector
$S_i(x) = K_{\mathrm{rect}}\!\left(\frac{x_i - x}{h}\right) U\!\left(\frac{x_i - x}{h}\right)$
in `EuclideanSpace ℝ (Fin (k + 1))`. -/
def equispacedRectScore (k n : ℕ) (h x : ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2
    (rectKernel ((lpeGridPoint n i - x) / h) • lpeBasisVec k ((lpeGridPoint n i - x) / h))

/-- Definitional unfolding of `equispacedRectScore`. -/
lemma equispacedRectScore_def (k n : ℕ) (h x : ℝ) (i : Fin n) :
    equispacedRectScore k n h x i = WithLp.toLp 2
      (rectKernel ((lpeGridPoint n i - x) / h) • lpeBasisVec k ((lpeGridPoint n i - x) / h)) := rfl

/-- Coordinate evaluation of `equispacedRectScore`. -/
@[simp, grind =] lemma equispacedRectScore_apply (k n : ℕ) (h x : ℝ) (i : Fin n)
    (r : Fin (k + 1)) : equispacedRectScore k n h x i r =
      rectKernel ((lpeGridPoint n i - x) / h) * lpeBasisVec k ((lpeGridPoint n i - x) / h) r := rfl

/-- Cauchy–Schwarz + Gram inverse bound reducing weighted sums to the Euclidean norm of the
score sum:
$\left|\sum_{i=1}^n \zeta_i W_{ni}^*(x)\right| \le
\frac{\lambda_0(k)^{-1}}{n h} \left\|\sum_{i=1}^n \zeta_i S_i(x)\right\|_2$. -/
theorem abs_sum_mul_equispacedRectWeight_le_norm_sum_equispacedRectScore {k n : ℕ} (hn : 1 ≤ n)
    {h x : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 2) (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h)
    (hx : x ∈ Icc (0 : ℝ) 1) (ζ : Fin n → ℝ) :
    |∑ i : Fin n, ζ i * equispacedRectWeight k n h x i| ≤
      ((lpeEigenLower k)⁻¹ / ((n : ℝ) * h)) *
        ‖∑ i : Fin n, ζ i • equispacedRectScore k n h x i‖ := by
  let Ssum : EuclideanSpace ℝ (Fin (k + 1)) := ∑ i : Fin n, ζ i • equispacedRectScore k n h x i
  let v : Fin (k + 1) → ℝ := WithLp.ofLp Ssum
  have hv_eq : v = ∑ i : Fin n, ζ i •
      (rectKernel ((lpeGridPoint n i - x) / h) • lpeBasisVec k ((lpeGridPoint n i - x) / h)) := by
    ext r; simp [v, Ssum, Finset.sum_apply]
  have hsum_id : ∑ i : Fin n, ζ i * equispacedRectWeight k n h x i =
      ((n : ℝ) * h)⁻¹ * (((equispacedRectGramMatrix k n h x)⁻¹ *ᵥ v) 0) := by
    have hmul : ∑ i : Fin n, ζ i * equispacedRectWeight k n h x i =
        ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, ((equispacedRectGramMatrix k n h x)⁻¹ *ᵥ
          (ζ i • (rectKernel ((lpeGridPoint n i - x) / h) •
            lpeBasisVec k ((lpeGridPoint n i - x) / h)))) 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [equispacedRectWeight_apply, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    rw [hmul, hv_eq, Matrix.mulVec_sum]; simp only [Finset.sum_apply]
  have hinv_abs : |((equispacedRectGramMatrix k n h x)⁻¹ *ᵥ v) 0| ≤
      (lpeEigenLower k)⁻¹ * ‖Ssum‖ := by
    refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr (lpeEigenLower_pos k).le)
      (norm_nonneg _))).mp ?_
    rw [sq_abs, mul_pow]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)).trans <|
      (sum_inv_mulVec_sq_le hn hh₀ hh₁ hnh hx v).trans_eq
        (congrArg ((lpeEigenLower k)⁻¹ ^ 2 * ·) (EuclideanSpace.real_norm_sq_eq Ssum).symm)
  have hnh_pos : 0 < (n : ℝ) * h := by positivity
  rw [hsum_id, abs_mul, abs_of_pos (inv_pos.mpr hnh_pos)]
  exact (mul_le_mul_of_nonneg_left hinv_abs (by positivity)).trans_eq (by ring)

/-- When `rectKernel` agrees at `x` and `x'`, the Euclidean score difference satisfies
$\|S_i(x) - S_i(x')\|_2 \le |x - x'| / h$. -/
lemma norm_equispacedRectScore_sub_le {k n : ℕ} {h x x' : ℝ} (hh : 0 < h) (i : Fin n)
    (hker : rectKernel ((lpeGridPoint n i - x) / h) = rectKernel ((lpeGridPoint n i - x') / h)) :
    ‖equispacedRectScore k n h x i - equispacedRectScore k n h x' i‖ ≤ |x - x'| / h := by
  by_cases hmem : (lpeGridPoint n i - x) / h ∈ Icc (-1 : ℝ) 1
  · have hmem' : (lpeGridPoint n i - x') / h ∈ Icc (-1 : ℝ) 1 := by
      by_contra hnot
      rw [rectKernel_apply, Set.indicator_of_mem hmem, rectKernel_apply,
        Set.indicator_of_notMem hnot] at hker; norm_num at hker
    have hk : rectKernel ((lpeGridPoint n i - x) / h) = 1 / 2 := by
      rw [rectKernel_apply, Set.indicator_of_mem hmem]
    have hk' : rectKernel ((lpeGridPoint n i - x') / h) = 1 / 2 := hker ▸ hk
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    have hrew : ∀ r : Fin (k + 1),
        ((equispacedRectScore k n h x i - equispacedRectScore k n h x' i) r) ^ 2 =
          (1 / 4 : ℝ) * (lpeBasisVec k ((lpeGridPoint n i - x) / h) r -
            lpeBasisVec k ((lpeGridPoint n i - x') / h) r) ^ 2 := fun r ↦ by
      simp only [PiLp.sub_apply, equispacedRectScore_apply, hk, hk']; ring
    simp_rw [hrew, ← Finset.mul_sum]
    have hlip := @sum_lpeBasisVec_sub_sq_le k ((lpeGridPoint n i - x) / h)
      ((lpeGridPoint n i - x') / h) (abs_le.mpr hmem) (abs_le.mpr hmem')
    have hdiff : ((lpeGridPoint n i - x) / h - (lpeGridPoint n i - x') / h) ^ 2 =
        (|x - x'| / h) ^ 2 := by rw [div_pow, sq_abs]; ring
    exact (mul_le_mul_of_nonneg_left hlip (by norm_num)).trans
      (by rw [← mul_assoc, hdiff]; nlinarith [sq_nonneg (|x - x'| / h)])
  · have hmem' : (lpeGridPoint n i - x') / h ∉ Icc (-1 : ℝ) 1 := fun hin ↦ by
      rw [rectKernel_apply, Set.indicator_of_notMem hmem, rectKernel_apply,
        Set.indicator_of_mem hin] at hker; norm_num at hker
    have hz : ∀ y, (lpeGridPoint n i - y) / h ∉ Icc (-1 : ℝ) 1 →
        equispacedRectScore k n h y i = 0 := fun y hy ↦ PiLp.ext fun r ↦ by
      rw [PiLp.zero_apply, equispacedRectScore_apply, rectKernel_apply,
        Set.indicator_of_notMem hy, zero_mul]
    rw [hz x hmem, hz x' hmem', sub_zero, norm_zero]; positivity

private lemma mem_zip_tail_of_adjacent {a b : ℝ} :
    ∀ l : List ℝ, l.Pairwise (· < ·) → a ∈ l → b ∈ l → a < b →
      (∀ c ∈ l, ¬ (a < c ∧ c < b)) → (a, b) ∈ l.zip l.tail
  | [], _, ha, _, _, _ => by simp at ha
  | [_], _, ha, hb, hab, _ => by simp only [List.mem_singleton] at ha hb; linarith
  | x :: y :: rest, hsort, ha, hb, hab, hno => by
    have hxy : x < y := (List.pairwise_cons.mp hsort).1 y (List.mem_cons_self ..)
    have hsort_tail : (y :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    rcases List.mem_cons.mp ha with rfl | ha_tail
    · rcases List.mem_cons.mp hb with rfl | hb_tail
      · exact absurd hab (lt_irrefl _)
      · rcases List.mem_cons.mp hb_tail with rfl | hb_rest
        · simp [List.zip_cons_cons]
        · exact absurd ⟨hxy, (List.pairwise_cons.mp hsort_tail).1 b hb_rest⟩
            (hno y (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · have hxb : x < b := ((List.pairwise_cons.mp hsort).1 a ha_tail).trans hab
      rcases List.mem_cons.mp hb with rfl | hb_tail
      · exact absurd hxb (lt_irrefl _)
      · exact List.mem_cons_of_mem (x, y) (mem_zip_tail_of_adjacent (y :: rest) hsort_tail ha_tail
          hb_tail hab fun c hc ↦ hno c (List.mem_cons_of_mem x hc))

/-- **Piecewise discretization of the boxcar kernel on $[0, 1]$**: given $M \ge 1$ and $h > 0$,
there exists a nonempty finite subset $T \subseteq [0, 1]$ with $|T| \le 4 n + 2 M + 10$ such
that every $x \in [0, 1]$ admits $x' \in T$ with $|x - x'| \le 1 / M$ and
`rectKernel ((lpeGridPoint n i - x)/h) = rectKernel ((lpeGridPoint n i - x')/h)` for all $i$. -/
theorem exists_finset_piecewise_const_rectKernel {n M : ℕ} (hM : 1 ≤ M) {h : ℝ} (hh : 0 < h) :
    ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 ∧ T.Nonempty ∧ T.card ≤ 4 * n + 2 * M + 10 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ x' ∈ T, |x - x'| ≤ 1 / (M : ℝ) ∧
        ∀ i : Fin n, rectKernel ((lpeGridPoint n i - x) / h) =
          rectKernel ((lpeGridPoint n i - x') / h) := by
  classical
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let grid : Finset ℝ := (Finset.range (M + 1)).image fun j : ℕ ↦ (j : ℝ) / M
  let P : Finset ℝ := (grid ∪ (Finset.univ.image fun i : Fin n ↦ lpeGridPoint n i - h) ∪
    (Finset.univ.image fun i : Fin n ↦ lpeGridPoint n i + h)).filter (· ∈ Icc (0 : ℝ) 1)
  have h0_mem : (0 : ℝ) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos M),
      by simp⟩)), ⟨le_rfl, zero_le_one⟩⟩
  have h1_mem : (1 : ℝ) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨M, Finset.mem_range.mpr (Nat.lt_succ_self M),
      div_self hM_pos.ne'⟩)), ⟨zero_le_one, le_rfl⟩⟩
  let xs : List ℝ := P.sort
  let mids : Finset ℝ := ((xs.zip xs.tail).map fun p ↦ (p.1 + p.2) / 2).toFinset
  refine ⟨P ∪ mids, ?_, ⟨0, Finset.mem_union_left _ h0_mem⟩, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyP | hyM
    · exact (Finset.mem_filter.mp hyP).2
    · rw [List.mem_toFinset, List.mem_map] at hyM
      obtain ⟨⟨a, b⟩, hab_zip, rfl⟩ := hyM
      have ha := (Finset.mem_filter.mp ((P.mem_sort _).mp (List.of_mem_zip hab_zip).1)).2
      have hb := (Finset.mem_filter.mp
        ((P.mem_sort _).mp (List.mem_of_mem_tail (List.of_mem_zip hab_zip).2))).2
      exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  · have hg : grid.card ≤ M + 1 := Finset.card_image_le.trans_eq (Finset.card_range (M + 1))
    have hl : ((Finset.univ.image fun i : Fin n ↦ lpeGridPoint n i - h).card) ≤ n :=
      Finset.card_image_le.trans_eq (Finset.card_fin n)
    have hr : ((Finset.univ.image fun i : Fin n ↦ lpeGridPoint n i + h).card) ≤ n :=
      Finset.card_image_le.trans_eq (Finset.card_fin n)
    have hP_card : P.card ≤ 2 * n + M + 1 := (Finset.card_filter_le _ _).trans <|
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans
        (by omega)
    have hmids_card : mids.card ≤ P.card := (List.toFinset_card_le _).trans <| by
      rw [List.length_map, List.length_zip, P.length_sort]; exact min_le_left _ _
    exact (Finset.card_union_le _ _).trans (by omega)
  · intro x hx
    by_cases hxP : x ∈ P
    · exact ⟨x, Finset.mem_union_left _ hxP, by rw [sub_self, abs_zero]; positivity, fun _ ↦ rfl⟩
    · have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h ↦ hxP (h ▸ h0_mem)
      have hx1 : x < 1 := lt_of_le_of_ne hx.2 fun h ↦ hxP (h.symm ▸ h1_mem)
      let Plt := P.filter (· < x); let Pgt := P.filter (x < ·)
      have hPlt_ne : Plt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0_mem, hx0⟩⟩
      have hPgt_ne : Pgt.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1_mem, hx1⟩⟩
      let pL := Plt.max' hPlt_ne; let pR := Pgt.min' hPgt_ne
      have hpL_mem := (Finset.mem_filter.mp (Plt.max'_mem hPlt_ne)).1
      have hpL_lt := (Finset.mem_filter.mp (Plt.max'_mem hPlt_ne)).2
      have hpR_mem := (Finset.mem_filter.mp (Pgt.min'_mem hPgt_ne)).1
      have hpR_gt := (Finset.mem_filter.mp (Pgt.min'_mem hPgt_ne)).2
      have hno : ∀ c ∈ P, ¬ (pL < c ∧ c < pR) := fun c hc hbet ↦ by
        rcases lt_trichotomy c x with hcx | rfl | hxc
        · linarith [Plt.le_max' c (Finset.mem_filter.mpr ⟨hc, hcx⟩), hbet.1]
        · exact hxP hc
        · linarith [Pgt.min'_le c (Finset.mem_filter.mpr ⟨hc, hxc⟩), hbet.2]
      have hzip : (pL, pR) ∈ xs.zip xs.tail := mem_zip_tail_of_adjacent xs P.sortedLT_sort.pairwise
        ((P.mem_sort _).mpr hpL_mem) ((P.mem_sort _).mpr hpR_mem) (hpL_lt.trans hpR_gt)
        fun c hc ↦ hno c ((P.mem_sort _).mp hc)
      let x' : ℝ := (pL + pR) / 2
      have hpL_icc := (Finset.mem_filter.mp hpL_mem).2
      have hpR_icc := (Finset.mem_filter.mp hpR_mem).2
      have hlen_le : pR - pL ≤ 1 / (M : ℝ) := by
        let j₀ : ℕ := Nat.floor ((M : ℝ) * pL)
        have hj₀_le : (j₀ : ℝ) ≤ (M : ℝ) * pL := Nat.floor_le (mul_nonneg hM_pos.le hpL_icc.1)
        have hpL_lt_j : pL < ((j₀ + 1 : ℕ) : ℝ) / M := by
          rw [lt_div_iff₀ hM_pos, mul_comm]; exact_mod_cast Nat.lt_floor_add_one ((M : ℝ) * pL)
        have hj₀_lt_M : j₀ < M := Nat.cast_lt.mp
          (hj₀_le.trans_lt (by nlinarith [hpL_lt.trans hx1] : (M : ℝ) * pL < M))
        have hq_mem : (((j₀ + 1 : ℕ) : ℝ) / M) ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨j₀ + 1, Finset.mem_range.mpr (by omega), rfl⟩)),
            ⟨by positivity, (div_le_one hM_pos).mpr
              (by exact_mod_cast (by omega : j₀ + 1 ≤ M))⟩⟩
        have hpR_le_q : pR ≤ ((j₀ + 1 : ℕ) : ℝ) / M := by
          by_contra hgt; exact hno _ hq_mem ⟨hpL_lt_j, not_le.mp hgt⟩
        have hj_le_pL : (j₀ : ℝ) / M ≤ pL := (div_le_iff₀ hM_pos).mpr (by linarith)
        calc pR - pL ≤ ((j₀ + 1 : ℕ) : ℝ) / M - (j₀ : ℝ) / M := by linarith
          _ = 1 / (M : ℝ) := by push_cast; ring
      have hx'_bet : pL < x' ∧ x' < pR := by
        dsimp [x']; exact ⟨by linarith [hpL_lt.trans hpR_gt], by linarith [hpL_lt.trans hpR_gt]⟩
      refine ⟨x', Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨(pL, pR), hzip, rfl⟩)),
        (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans hlen_le, fun i ↦ ?_⟩
      have hside : ∀ b : ℝ, (b ∈ Icc (0 : ℝ) 1 → b ∈ P) →
          (b ≤ x ↔ b ≤ x') ∧ (x ≤ b ↔ x' ≤ b) := fun b hbP ↦ by
        have hnot_bet : ¬ (pL < b ∧ b < pR) := fun hbet ↦
          hno b (hbP ⟨hpL_icc.1.trans hbet.1.le, hbet.2.le.trans hpR_icc.2⟩) hbet
        rcases le_or_gt b pL with hbl | hbl
        · exact ⟨⟨fun _ ↦ hbl.trans hx'_bet.1.le, fun _ ↦ hbl.trans hpL_lt.le⟩,
            ⟨fun h ↦ absurd (h.trans hbl) hpL_lt.not_ge,
             fun h ↦ absurd (h.trans hbl) hx'_bet.1.not_ge⟩⟩
        · have hbr : pR ≤ b := by by_contra hlt; exact hnot_bet ⟨hbl, not_le.mp hlt⟩
          exact ⟨⟨fun h ↦ absurd (hbr.trans h) hpR_gt.not_ge,
              fun h ↦ absurd (hbr.trans h) hx'_bet.2.not_ge⟩,
            ⟨fun _ ↦ hx'_bet.2.le.trans hbr, fun _ ↦ hpR_gt.le.trans hbr⟩⟩
      have hL := hside (lpeGridPoint n i - h) fun hz ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)), hz⟩
      have hR := hside (lpeGridPoint n i + h) fun hz ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), hz⟩
      have hiff : (lpeGridPoint n i - x) / h ∈ Icc (-1 : ℝ) 1 ↔
          (lpeGridPoint n i - x') / h ∈ Icc (-1 : ℝ) 1 := by
        simp only [mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [hR.2.mp (by linarith)],
            by linarith [hL.1.mp (by linarith)]⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith [hR.2.mpr (by linarith)],
            by linarith [hL.1.mpr (by linarith)]⟩⟩
      by_cases hm : (lpeGridPoint n i - x) / h ∈ Icc (-1 : ℝ) 1
      · rw [rectKernel_apply, Set.indicator_of_mem hm, rectKernel_apply,
          Set.indicator_of_mem (hiff.mp hm)]
      · rw [rectKernel_apply, Set.indicator_of_notMem hm, rectKernel_apply,
          Set.indicator_of_notMem (mt hiff.mpr hm)]

/-- Combined discretization and Euclidean score approximation: for every $x \in [0, 1]$ there is
$x' \in T$ with $|x - x'| \le 1 / M$ and $\|S_i(x) - S_i(x')\|_2 \le 1 / (M h)$ for all $i$. -/
theorem exists_finset_equispacedRectScore_approx (k : ℕ) {n M : ℕ} (hM : 1 ≤ M) {h : ℝ}
    (hh : 0 < h) :
    ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 ∧ T.Nonempty ∧ T.card ≤ 4 * n + 2 * M + 10 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ x' ∈ T, |x - x'| ≤ 1 / (M : ℝ) ∧
        ∀ i : Fin n, ‖equispacedRectScore k n h x i - equispacedRectScore k n h x' i‖ ≤
          1 / ((M : ℝ) * h) := by
  obtain ⟨T, hT_sub, hT_ne, hT_card, hT_approx⟩ := exists_finset_piecewise_const_rectKernel hM hh
  refine ⟨T, hT_sub, hT_ne, hT_card, fun x hx ↦ ?_⟩
  obtain ⟨x', hx', hdist, hker⟩ := hT_approx x hx
  exact ⟨x', hx', hdist, fun i ↦ ((norm_equispacedRectScore_sub_le hh i (hker i)).trans
    (div_le_div_of_nonneg_right hdist hh.le)).trans_eq (by ring)⟩

end Discretization

/-! ### 6. Non-Vacuity Witnesses and Singularity Counterexample -/

section Witnesses

/-- Concrete positive witness ($k = 0$, $n = 2$, $h = 1/2$, $x = 1/2$): the Gram matrix is the
$1 \times 1$ identity matrix (hence positive definite), both weights equal $1/2$, and their sum
is $1$. -/
theorem equispacedRectGramMatrix_zero_two_posDef :
    (equispacedRectGramMatrix 0 2 (1 / 2) (1 / 2)).PosDef ∧
      (∀ i : Fin 2, equispacedRectWeight 0 2 (1 / 2) (1 / 2) i = 1 / 2) ∧
      ∑ i : Fin 2, equispacedRectWeight 0 2 (1 / 2) (1 / 2) i = 1 := by
  have hker : ∀ i : Fin 2, rectKernel ((lpeGridPoint 2 i - 1 / 2) / (1 / 2)) = 1 / 2 := fun i ↦ by
    fin_cases i
    · rw [rectKernel_apply, Set.indicator_of_mem]; simp [lpeGridPoint_apply]
    · rw [rectKernel_apply, Set.indicator_of_mem]; simp [lpeGridPoint_apply]; norm_num
  have hB : equispacedRectGramMatrix 0 2 (1 / 2) (1 / 2) = 1 := by
    ext r c; fin_cases r; fin_cases c
    simp only [equispacedRectGramMatrix_apply, Fin.sum_univ_two, hker, lpeBasisVec_apply,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Nat.cast_ofNat,
      Matrix.one_apply_eq]; norm_num
  have hB_pd : (equispacedRectGramMatrix 0 2 (1 / 2) (1 / 2)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (equispacedRectGramMatrix_isHermitian _ _ _ _)
      fun v hv ↦ ?_
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun r ↦ by fin_cases r; exact h0)
    rw [hB, Matrix.one_mulVec, star_trivial, dotProduct, Fin.sum_univ_one]
    exact mul_self_pos.mpr hv0
  have hw : ∀ i : Fin 2, equispacedRectWeight 0 2 (1 / 2) (1 / 2) i = 1 / 2 := fun i ↦ by
    rw [equispacedRectWeight_apply, hB, inv_one, Matrix.one_mulVec, hker i]
    simp only [lpeBasisVec_apply, Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, Nat.cast_ofNat]; norm_num
  refine ⟨hB_pd, hw, ?_⟩; rw [Fin.sum_univ_two, hw 0, hw 1]; norm_num

/-- Joint non-vacuity witness at higher order ($k = 1$, $\beta = 3/2$, $L = 2$, $f(t) = t^2$,
$h = 1/2$, $x = 1/2$, $n = \lceil 2\,\mathrm{lpeMinEffectiveSample}(1) \rceil + 1$). -/
theorem exists_equispacedRectWeight_posDef_and_bias_witness :
    ∃ n : ℕ, 1 ≤ n ∧
      (equispacedRectGramMatrix 1 n (1 / 2) (1 / 2)).PosDef ∧
      (∑ i : Fin n, equispacedRectWeight 1 n (1 / 2) (1 / 2) i = 1) ∧
      (∑ i : Fin n, (lpeGridPoint n i - 1 / 2) * equispacedRectWeight 1 n (1 / 2) (1 / 2) i = 0) ∧
      |∑ i : Fin n, (lpeGridPoint n i) ^ 2 * equispacedRectWeight 1 n (1 / 2) (1 / 2) i -
          (1 / 2 : ℝ) ^ 2| ≤
        (lpeWeightBound 1 * 2 / ((1 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
  let n : ℕ := Nat.ceil (2 * lpeMinEffectiveSample 1) + 1
  have hn : 1 ≤ n := Nat.le_add_left 1 _
  have hnh : lpeMinEffectiveSample 1 ≤ (n : ℝ) * (1 / 2) := by
    have hn_ge : 2 * lpeMinEffectiveSample 1 ≤ (n : ℝ) := by
      dsimp [n]; push_cast; linarith [Nat.le_ceil (2 * lpeMinEffectiveSample 1)]
    linarith
  have hx : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hk : Real.holderOrder (3 / 2 : ℝ) = 1 :=
    (Real.holderOrder_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hbias := abs_sum_mul_equispacedRectWeight_sub_le_of_isBetaHolderOn
    (by norm_num : (0 : ℝ) < 3 / 2) Real.isBetaHolderOn_sq_three_halves hn (by norm_num) le_rfl
    (hk.symm ▸ hnh) hx
  rw [hk] at hbias
  refine ⟨n, hn, equispacedRectGramMatrix_posDef hn (by norm_num) le_rfl hnh hx,
    sum_equispacedRectWeight_eq_one hn (by norm_num) le_rfl hnh hx, ?_, hbias⟩
  simpa using sum_sub_pow_mul_equispacedRectWeight_eq_zero hn (by norm_num) le_rfl hnh hx
    (r := 1) le_rfl le_rfl

/-- Singularity sharpness counterexample ($n = 1$, $k = 1$, $h = 1/3$, $x = 0$): when $n h = 1/3$
violates the minimum effective sample size threshold, no grid point lies in $[x - h, x + h]$, so
the Gram matrix vanishes, is not positive definite, and the weights sum to $0 \ne 1$. -/
theorem equispacedRectGramMatrix_singularity_counterexample :
    equispacedRectGramMatrix 1 1 (1 / 3) 0 = 0 ∧
      ¬ (equispacedRectGramMatrix 1 1 (1 / 3) 0).PosDef ∧
      (∀ i : Fin 1, equispacedRectWeight 1 1 (1 / 3) 0 i = 0) ∧
      ∑ i : Fin 1, equispacedRectWeight 1 1 (1 / 3) 0 i ≠ 1 := by
  have hB : equispacedRectGramMatrix 1 1 (1 / 3) 0 = 0 := by
    ext r c; simp [equispacedRectGramMatrix_apply]
  have hnot_pd : ¬ (equispacedRectGramMatrix 1 1 (1 / 3) 0).PosDef := fun hpd ↦ by
    have hdiag := hpd.diag_pos (i := 0)
    rw [hB, Matrix.zero_apply] at hdiag; exact lt_irrefl 0 hdiag
  have hw : ∀ i : Fin 1, equispacedRectWeight 1 1 (1 / 3) 0 i = 0 := fun i ↦ by
    fin_cases i; simp [equispacedRectWeight_apply]
  refine ⟨hB, hnot_pd, hw, ?_⟩; rw [Fin.sum_univ_one, hw 0]; norm_num

end Witnesses

end ProbabilityTheory

end
