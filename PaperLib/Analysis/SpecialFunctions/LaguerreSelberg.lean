module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Monic Associated Laguerre Polynomials and the Laguerre--Selberg Integral

This module develops the monic associated Laguerre polynomials $P_k^{(\alpha)}(x)$
(`Real.monicAssocLaguerre` and `Real.monicAssocLaguerrePoly`), their Vandermonde determinant
invariance, their orthogonality and squared $L^2((0, \infty), x^\alpha e^{-x}\,\mathrm{d}x)$ norm
formulas for $\alpha > -1$, and the multivariate Laguerre--Selberg (Mehta--Laguerre) integral over
$(0, \infty)^m$ together with its exponentially scaled counterpart.

## Main declarations

* `Real.monicAssocLaguerre`, `Real.monicAssocLaguerre_def`, `Real.monicAssocLaguerre_zero`,
  `Real.monicAssocLaguerre_one`, `Real.monicAssocLaguerre_eq_sum_gamma`:
  monic associated Laguerre polynomial function $P_k^{(\alpha)}(x)$, low-degree evaluations, and
  Gamma-quotient representation for $\alpha > -1$.
* `Real.monicAssocLaguerrePoly`, `Real.monicAssocLaguerrePoly_def`,
  `Real.monicAssocLaguerrePoly_zero`, `Real.eval_monicAssocLaguerrePoly`,
  `Real.coeff_monicAssocLaguerrePoly`, `Real.natDegree_monicAssocLaguerrePoly`,
  `Real.monic_monicAssocLaguerrePoly`: polynomial representation, degree, and monicity.
* `Real.det_monicAssocLaguerre_matrix`, `Real.det_monicAssocLaguerre_matrix_sq`:
  unitriangular column/row transition from the Vandermonde matrix to $(P_i^{(\alpha)}(x_j))_{i, j}$.
* `Real.integral_monicAssocLaguerre_mul_eq_zero`, `Real.integral_monicAssocLaguerre_mul_self`:
  orthogonality and $k!\,\Gamma(\alpha + k + 1)$ squared-norm evaluation on $(0, \infty)$.
* `Real.integrableOn_laguerreSelberg`, `Real.integral_laguerreSelberg`,
  `Real.integral_laguerreSelberg_scaled`: integrability and closed-form Gamma-factorial evaluation
  of the unscaled and scaled Laguerre--Selberg integrals on $(0, \infty)^m$.

## Source correspondence

* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications, vol. 71, Cambridge University Press, 1999, Chapter 6, p. 406.

## Formalization notes

None.

## References

* Armine Bagyan, Donald Richards, *Hoffmann-J{\o}rgensen Inequalities for Random Walks on the
  Cone of Positive Definite Matrices*, arXiv:2206.10138 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Matrix Topology

namespace Real

/-! ### Monic associated Laguerre polynomials and Vandermonde determinant identity -/

/-- The monic associated Laguerre polynomial $P_k^{(\alpha)}(x)$ of degree $k$ with parameter
$\alpha \in \mathbb{R}$, defined via rising-factorial coefficients
$\sum_{r=0}^k (-1)^{k-r} \binom{k}{r} (\prod_{j=r}^{k-1} (\alpha + j + 1)) x^r$ so that it is
a genuine monic polynomial for every $\alpha \in \mathbb{R}$ and equals the Gamma-quotient sum for
$\alpha > -1$. -/
def monicAssocLaguerre (α : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) *
      (∏ j ∈ Finset.Ico r k, (α + (j : ℝ) + 1)) * x ^ r

/-- Unfolding lemma for `Real.monicAssocLaguerre`. -/
theorem monicAssocLaguerre_def (α : ℝ) (k : ℕ) (x : ℝ) :
    monicAssocLaguerre α k x =
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) *
          (∏ j ∈ Finset.Ico r k, (α + (j : ℝ) + 1)) * x ^ r := by rfl

@[simp]
theorem monicAssocLaguerre_zero (α x : ℝ) : monicAssocLaguerre α 0 x = 1 := by
  simp [monicAssocLaguerre_def]

/-- The degree-$1$ monic associated Laguerre polynomial is
$P_1^{(\alpha)}(x) = x - (\alpha + 1)$. -/
theorem monicAssocLaguerre_one (α x : ℝ) : monicAssocLaguerre α 1 x = x - (α + 1) := by
  simp only [monicAssocLaguerre_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.sub_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    Nat.sub_self, Nat.choose_self, Finset.Ico_self, Finset.prod_empty]
  have hIco : Finset.Ico 0 1 = {0} := rfl
  rw [hIco, Finset.prod_singleton, Nat.cast_zero]
  ring

private lemma prod_Ico_mul_gamma_eq {α : ℝ} (hα : -1 < α) {r k : ℕ} (hrk : r ≤ k) :
    (∏ j ∈ Finset.Ico r k, (α + (j : ℝ) + 1)) * Real.Gamma (α + (r : ℝ) + 1) =
      Real.Gamma (α + (k : ℝ) + 1) := by
  induction k, hrk using Nat.le_induction with
  | base => simp
  | succ m hrm ih =>
    have hm_pos : 0 < α + (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Finset.prod_Ico_succ_top hrm, mul_right_comm, ih, Nat.cast_add, Nat.cast_one,
      show α + ((m : ℝ) + 1) + 1 = (α + (m : ℝ) + 1) + 1 by ring,
      Real.Gamma_add_one hm_pos.ne', mul_comm]

private lemma gamma_add_nat_eq_prod_range {a : ℝ} (ha : 0 < a) (s : ℕ) :
    Real.Gamma (a + (s : ℝ)) = (∏ j ∈ Finset.range s, (a + (j : ℝ))) * Real.Gamma a := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs_pos : 0 < a + (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hs_pos.ne', ih,
      Finset.prod_range_succ]
    ring

/-- Gamma-quotient representation of `Real.monicAssocLaguerre` for $\alpha > -1$:
$P_k^{(\alpha)}(x) = \sum_{r=0}^k (-1)^{k-r} \binom{k}{r}
  \frac{\Gamma(\alpha+k+1)}{\Gamma(\alpha+r+1)} x^r$. -/
theorem monicAssocLaguerre_eq_sum_gamma {α : ℝ} (hα : -1 < α) (k : ℕ) (x : ℝ) :
    monicAssocLaguerre α k x =
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) *
          (Real.Gamma (α + (k : ℝ) + 1) / Real.Gamma (α + (r : ℝ) + 1)) * x ^ r := by
  rw [monicAssocLaguerre_def]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpos : 0 < Real.Gamma (α + (r : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])
  rw [← prod_Ico_mul_gamma_eq hα hrk, mul_div_cancel_right₀ _ hpos.ne']

/-- Polynomial representation of the monic associated Laguerre polynomial
$P_k^{(\alpha)} \in \mathbb{R}[X]$. -/
def monicAssocLaguerrePoly (α : ℝ) (k : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (k + 1),
    Polynomial.C ((-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) *
      ∏ j ∈ Finset.Ico r k, (α + (j : ℝ) + 1)) * Polynomial.X ^ r

/-- Unfolding lemma for `Real.monicAssocLaguerrePoly`. -/
theorem monicAssocLaguerrePoly_def (α : ℝ) (k : ℕ) :
    monicAssocLaguerrePoly α k =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C ((-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) *
          ∏ j ∈ Finset.Ico r k, (α + (j : ℝ) + 1)) * Polynomial.X ^ r := by rfl

@[simp]
theorem monicAssocLaguerrePoly_zero (α : ℝ) : monicAssocLaguerrePoly α 0 = 1 := by
  simp [monicAssocLaguerrePoly_def]

@[simp]
theorem eval_monicAssocLaguerrePoly (α : ℝ) (k : ℕ) (x : ℝ) :
    (monicAssocLaguerrePoly α k).eval x = monicAssocLaguerre α k x := by
  simp only [monicAssocLaguerrePoly_def, monicAssocLaguerre_def, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Coefficient formula for `Real.monicAssocLaguerrePoly`. -/
theorem coeff_monicAssocLaguerrePoly (α : ℝ) (k r : ℕ) :
    (monicAssocLaguerrePoly α k).coeff r =
      if r ≤ k then
        (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) * ∏ j ∈ Finset.Ico r k, (α + (j : ℝ) + 1)
      else 0 := by
  simp only [monicAssocLaguerrePoly_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  by_cases hr : r ≤ k
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hr).elim, Finset.sum_eq_single r]
    · simp
    · intro i _ hir; simp [hir.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ (hr h).elim]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hir : i ≠ r := by have := Finset.mem_range.mp hi; omega
    simp [hir.symm]

@[simp]
theorem natDegree_monicAssocLaguerrePoly (α : ℝ) (k : ℕ) :
    (monicAssocLaguerrePoly α k).natDegree = k := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_monicAssocLaguerrePoly, ite_eq_right_iff.mpr (not_le.mpr hn).elim]
  · simp [coeff_monicAssocLaguerrePoly]

/-- Every `Real.monicAssocLaguerrePoly α k` is monic. -/
theorem monic_monicAssocLaguerrePoly (α : ℝ) (k : ℕ) :
    (monicAssocLaguerrePoly α k).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_monicAssocLaguerrePoly,
    coeff_monicAssocLaguerrePoly]
  simp

/-- Unitriangular transition invariance: the matrix $(P_i^{(\alpha)}(x_j))_{0 \le i, j < m}$ has
the same determinant $\prod_{i < j} (x_j - x_i)$ as the Vandermonde matrix. -/
theorem det_monicAssocLaguerre_matrix (α : ℝ) {m : ℕ} (x : Fin m → ℝ) :
    (Matrix.of fun i j : Fin m ↦ monicAssocLaguerre α i.val (x j)).det =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  let L : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i r : Fin m ↦ (monicAssocLaguerrePoly α i.val).coeff r.val
  have hfac :
      (Matrix.of fun i j : Fin m ↦ monicAssocLaguerre α i.val (x j)) =
        L * (Matrix.vandermonde x)ᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      L, monicAssocLaguerre_def]
    rw [Fin.sum_univ_eq_sum_range (f := fun r : ℕ ↦
      (monicAssocLaguerrePoly α i.val).coeff r * x j ^ r)]
    have hsub : Finset.range (i.val + 1) ⊆ Finset.range m := Finset.range_mono i.isLt
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hle : r ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [coeff_monicAssocLaguerrePoly, ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
    · intro r _ hnot
      have hgt : ¬ r ≤ i.val := by rw [Finset.mem_range] at hnot; omega
      rw [coeff_monicAssocLaguerrePoly, ite_eq_right_iff.mpr fun h ↦ (hgt h).elim, zero_mul]
  have hL_tri : L.IsLowerTriangular := by
    intro i r hir
    simp only [L, Matrix.of_apply, coeff_monicAssocLaguerrePoly]
    have hlt : i.val < r.val := hir
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    simp [L, coeff_monicAssocLaguerrePoly]
  rw [hfac, Matrix.det_mul, hL_det, one_mul, Matrix.det_transpose, Matrix.det_vandermonde]

/-- Squared Vandermonde determinant identity for `Real.monicAssocLaguerre`:
$\det(P_i^{(\alpha)}(x_j))^2 = \prod_{i < j} |x_i - x_j|^2$. -/
theorem det_monicAssocLaguerre_matrix_sq (α : ℝ) {m : ℕ} (x : Fin m → ℝ) :
    (Matrix.of fun i j : Fin m ↦ monicAssocLaguerre α i.val (x j)).det ^ 2 =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2 := by
  rw [det_monicAssocLaguerre_matrix, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sq_abs]
  ring

/-! ### Finite differences and orthogonality on $(0, \infty)$ -/

private def altBinomSum (k : ℕ) (Q : Polynomial ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) * Q.eval (r : ℝ)

private def polyFwdDiff (Q : Polynomial ℝ) : Polynomial ℝ :=
  Q.comp (Polynomial.X + 1) - Q

private lemma eval_polyFwdDiff (Q : Polynomial ℝ) (x : ℝ) :
    (polyFwdDiff Q).eval x = Q.eval (x + 1) - Q.eval x := by
  simp [polyFwdDiff, Polynomial.eval_comp]

private lemma altBinomSum_add (k : ℕ) (P Q : Polynomial ℝ) :
    altBinomSum k (P + Q) = altBinomSum k P + altBinomSum k Q := by
  simp only [altBinomSum, Polynomial.eval_add, mul_add, Finset.sum_add_distrib]

private lemma altBinomSum_C_mul (k : ℕ) (c : ℝ) (Q : Polynomial ℝ) :
    altBinomSum k (Polynomial.C c * Q) = c * altBinomSum k Q := by
  simp only [altBinomSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma altBinomSum_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → Polynomial ℝ) :
    altBinomSum k (∑ i ∈ s, f i) = ∑ i ∈ s, altBinomSum k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [altBinomSum]
  | insert a s ha ih => rw [Finset.sum_insert ha, altBinomSum_add, ih, Finset.sum_insert ha]

private lemma altBinomSum_succ (k : ℕ) (Q : Polynomial ℝ) :
    altBinomSum (k + 1) Q = altBinomSum k (polyFwdDiff Q) := by
  simp only [altBinomSum, eval_polyFwdDiff, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' _ (k + 1)]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
    Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_eq_add_one]
  have hsplit :
      ∑ r ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - r) * ((Nat.choose k r : ℝ) + (Nat.choose k (r + 1) : ℝ)) *
            Q.eval ((r : ℝ) + 1) =
        (∑ r ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) * Q.eval ((r : ℝ) + 1)) +
        ∑ r ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - r) * (Nat.choose k (r + 1) : ℝ) * Q.eval ((r : ℝ) + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsplit]
  have hshift :
      ∑ r ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) * Q.eval (r : ℝ) =
        (-1 : ℝ) ^ k * Q.eval 0 +
          ∑ r ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (k - (r + 1)) * (Nat.choose k (r + 1) : ℝ) * Q.eval ((r : ℝ) + 1) := by
    rw [Finset.sum_range_succ' _ k]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
      Nat.cast_add]
    rw [Finset.sum_range_succ _ k, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul,
      add_zero, add_comm]
  have hsign :
      ∑ r ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - r) * (Nat.choose k (r + 1) : ℝ) * Q.eval ((r : ℝ) + 1) =
        - ∑ r ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (k - (r + 1)) * (Nat.choose k (r + 1) : ℝ) * Q.eval ((r : ℝ) + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) with hlt | rfl
    · have hsub : k - r = k - (r + 1) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · simp [Nat.choose_succ_self]
  rw [hshift, hsign, pow_succ]
  ring

private lemma polyFwdDiff_X_pow (m : ℕ) :
    polyFwdDiff (Polynomial.X ^ m) =
      ∑ j ∈ Finset.range m, Polynomial.C (Nat.choose m j : ℝ) * Polynomial.X ^ j := by
  simp only [polyFwdDiff, Polynomial.X_pow_comp]
  rw [add_pow, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  have hcongr :
      ∑ x ∈ Finset.range m, Polynomial.X ^ x * (Nat.choose m x : Polynomial ℝ) =
        ∑ j ∈ Finset.range m, Polynomial.C (Nat.choose m j : ℝ) * Polynomial.X ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.C_eq_natCast, mul_comm]
  rw [hcongr, add_sub_cancel_right]

private lemma altBinomSum_X_pow_eq_zero {k s : ℕ} (hsk : s < k) :
    altBinomSum k (Polynomial.X ^ s) = 0 := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [altBinomSum_succ, polyFwdDiff_X_pow, altBinomSum_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [altBinomSum_C_mul, ih (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.lt_succ_iff.mp hsk)),
      mul_zero]

private lemma altBinomSum_X_pow_self (k : ℕ) :
    altBinomSum k (Polynomial.X ^ k) = (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp [altBinomSum]
  | succ k ih =>
    rw [altBinomSum_succ, polyFwdDiff_X_pow, altBinomSum_sum, Finset.sum_range_succ]
    have hlow :
        ∑ j ∈ Finset.range k,
            altBinomSum k (Polynomial.C (Nat.choose (k + 1) j : ℝ) * Polynomial.X ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [altBinomSum_C_mul, altBinomSum_X_pow_eq_zero (Finset.mem_range.mp hj), mul_zero]
    rw [hlow, zero_add, altBinomSum_C_mul, ih, Nat.choose_succ_self_right, Nat.factorial_succ]
    push_cast
    ring

private lemma altBinomSum_eq_zero_of_natDegree_lt {k : ℕ} {Q : Polynomial ℝ}
    (hQ : Q.natDegree < k) :
    altBinomSum k Q = 0 := by
  rw [Polynomial.as_sum_range_C_mul_X_pow' Q hQ, altBinomSum_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [altBinomSum_C_mul, altBinomSum_X_pow_eq_zero (Finset.mem_range.mp hs), mul_zero]

private lemma altBinomSum_of_monic_of_natDegree_eq {k : ℕ} {Q : Polynomial ℝ}
    (hmon : Q.Monic) (hdeg : Q.natDegree = k) :
    altBinomSum k Q = (Nat.factorial k : ℝ) := by
  have hrepr := Polynomial.as_sum_range_C_mul_X_pow Q
  rw [hdeg, Finset.sum_range_succ] at hrepr
  have hlead : Q.coeff k = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  rw [hrepr, altBinomSum_add, altBinomSum_sum]
  have hlow :
      ∑ i ∈ Finset.range k, altBinomSum k (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [altBinomSum_C_mul, altBinomSum_X_pow_eq_zero (Finset.mem_range.mp hi), mul_zero]
  rw [hlow, zero_add, hlead, Polynomial.C_1, one_mul, altBinomSum_X_pow_self]

private lemma integrableOn_pow_mul_rpow_exp_neg_mul {α c : ℝ} (hα : -1 < α) (hc : 0 < c) (s : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * (x ^ α * Real.exp (-c * x))) (Set.Ioi 0) volume := by
  have hs : -1 < α + (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hbase : IntegrableOn (fun x : ℝ ↦ x ^ (α + (s : ℝ)) * Real.exp (-c * x ^ (1 : ℝ)))
      (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hc
  refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  have hx_pos : 0 < x := hx
  rw [Real.rpow_one, Real.rpow_add hx_pos, Real.rpow_natCast]
  ring

private lemma integrableOn_poly_mul_rpow_exp_neg_mul {α c : ℝ} (hα : -1 < α) (hc : 0 < c)
    (P : Polynomial ℝ) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * (x ^ α * Real.exp (-c * x))) (Set.Ioi 0) volume := by
  have hfun :
      (fun x : ℝ ↦ P.eval x * (x ^ α * Real.exp (-c * x))) =
        fun x : ℝ ↦ ∑ s ∈ Finset.range (P.natDegree + 1),
          P.coeff s * (x ^ s * (x ^ α * Real.exp (-c * x))) := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hfun]
  exact integrable_finsetSum _ fun s _ ↦
    (integrableOn_pow_mul_rpow_exp_neg_mul hα hc s).const_mul _

private lemma integral_pow_mul_rpow_exp_neg {α : ℝ} (hα : -1 < α) (s : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ s * (x ^ α * Real.exp (-x)) =
      Real.Gamma (α + (s : ℝ) + 1) := by
  have hpos : 0 < α + (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  rw [Real.Gamma_eq_integral hpos]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  rw [add_sub_cancel_right, Real.rpow_add hx_pos, Real.rpow_natCast]
  ring

private lemma integral_pow_mul_monicAssocLaguerre_eq_altBinomSum {α : ℝ} (hα : -1 < α)
    (s k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ s * monicAssocLaguerre α k x * (x ^ α * Real.exp (-x)) =
      Real.Gamma (α + (k : ℝ) + 1) *
        altBinomSum k (∏ j ∈ Finset.range s, (Polynomial.X + Polynomial.C (α + 1 + (j : ℝ)))) := by
  have hexp :
      (fun x : ℝ ↦ x ^ s * monicAssocLaguerre α k x * (x ^ α * Real.exp (-x))) =
        fun x : ℝ ↦ ∑ r ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) *
            ∏ j ∈ Finset.Ico r k, (α + (j : ℝ) + 1)) *
              (x ^ (r + s) * (x ^ α * Real.exp (-x))) := by
    ext x
    rw [monicAssocLaguerre_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_add]
    ring
  rw [hexp, integral_finsetSum _ fun r _ ↦ by
    have h1 := integrableOn_pow_mul_rpow_exp_neg_mul hα zero_lt_one (r + s)
    simp only [neg_one_mul] at h1
    exact h1.const_mul _]
  rw [altBinomSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [integral_const_mul, integral_pow_mul_rpow_exp_neg hα (r + s)]
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hr_pos : 0 < α + (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hgam_rs :
      Real.Gamma (α + ((r + s : ℕ) : ℝ) + 1) =
        (∏ j ∈ Finset.range s, (α + (r : ℝ) + 1 + (j : ℝ))) * Real.Gamma (α + (r : ℝ) + 1) := by
    rw [Nat.cast_add, show α + ((r : ℝ) + (s : ℝ)) + 1 = (α + (r : ℝ) + 1) + (s : ℝ) by ring]
    exact gamma_add_nat_eq_prod_range hr_pos s
  have heval :
      (∏ j ∈ Finset.range s, (Polynomial.X + Polynomial.C (α + 1 + (j : ℝ)))).eval (r : ℝ) =
        ∏ j ∈ Finset.range s, (α + (r : ℝ) + 1 + (j : ℝ)) := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [hgam_rs, heval, ← prod_Ico_mul_gamma_eq hα hrk]
  ring

private lemma monic_risingPoly (α : ℝ) (s : ℕ) :
    (∏ j ∈ Finset.range s, (Polynomial.X + Polynomial.C (α + 1 + (j : ℝ)))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _

private lemma natDegree_risingPoly (α : ℝ) (s : ℕ) :
    (∏ j ∈ Finset.range s, (Polynomial.X + Polynomial.C (α + 1 + (j : ℝ)))).natDegree = s := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]

private lemma integral_pow_mul_monicAssocLaguerre_of_lt {α : ℝ} (hα : -1 < α) {s k : ℕ}
    (hsk : s < k) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ s * monicAssocLaguerre α k x * (x ^ α * Real.exp (-x)) = 0 := by
  rw [integral_pow_mul_monicAssocLaguerre_eq_altBinomSum hα s k,
    altBinomSum_eq_zero_of_natDegree_lt (by rw [natDegree_risingPoly]; exact hsk), mul_zero]

private lemma integral_pow_mul_monicAssocLaguerre_self {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * monicAssocLaguerre α k x * (x ^ α * Real.exp (-x)) =
      (Nat.factorial k : ℝ) * Real.Gamma (α + (k : ℝ) + 1) := by
  rw [integral_pow_mul_monicAssocLaguerre_eq_altBinomSum hα k k,
    altBinomSum_of_monic_of_natDegree_eq (monic_risingPoly α k) (natDegree_risingPoly α k),
    mul_comm]

/-- Orthogonality of monic associated Laguerre polynomials on $(0, \infty)$ with respect to the
weight $x^\alpha e^{-x}$ for $\alpha > -1$. -/
theorem integral_monicAssocLaguerre_mul_eq_zero {α : ℝ} (hα : -1 < α) {j k : ℕ} (hjk : j ≠ k) :
    ∫ x in Set.Ioi (0 : ℝ),
      monicAssocLaguerre α j x * monicAssocLaguerre α k x * (x ^ α * Real.exp (-x)) = 0 := by
  suffices hlt : ∀ {a b : ℕ}, a < b →
      ∫ x in Set.Ioi (0 : ℝ),
        monicAssocLaguerre α a x * monicAssocLaguerre α b x * (x ^ α * Real.exp (-x)) = 0 by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hlt h
    · have hcomm :
          (fun x : ℝ ↦
            monicAssocLaguerre α j x * monicAssocLaguerre α k x * (x ^ α * Real.exp (-x))) =
          fun x : ℝ ↦
            monicAssocLaguerre α k x * monicAssocLaguerre α j x * (x ^ α * Real.exp (-x)) := by
        ext x; ring
      rw [hcomm]
      exact hlt h
  intro a b hab
  have hexp :
      (fun x : ℝ ↦
        monicAssocLaguerre α a x * monicAssocLaguerre α b x * (x ^ α * Real.exp (-x))) =
      fun x : ℝ ↦ ∑ s ∈ Finset.range (a + 1),
        ((-1 : ℝ) ^ (a - s) * (Nat.choose a s : ℝ) *
          ∏ i ∈ Finset.Ico s a, (α + (i : ℝ) + 1)) *
            (x ^ s * monicAssocLaguerre α b x * (x ^ α * Real.exp (-x))) := by
    ext x
    rw [monicAssocLaguerre_def α a x, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun s _ ↦ by
    have hp := integrableOn_poly_mul_rpow_exp_neg_mul hα zero_lt_one
      (Polynomial.X ^ s * monicAssocLaguerrePoly α b)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      eval_monicAssocLaguerrePoly, neg_one_mul] at hp
    exact hp.const_mul _]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hsb : s < b := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hab
  rw [integral_const_mul, integral_pow_mul_monicAssocLaguerre_of_lt hα hsb, mul_zero]

/-- Squared $L^2((0, \infty), x^\alpha e^{-x}\,\mathrm{d}x)$ norm of `Real.monicAssocLaguerre` for
$\alpha > -1$:
$\int_0^\infty P_k^{(\alpha)}(x)^2 x^\alpha e^{-x}\,\mathrm{d}x = k!\,\Gamma(\alpha + k + 1)$. -/
theorem integral_monicAssocLaguerre_mul_self {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      (monicAssocLaguerre α k x) ^ 2 * (x ^ α * Real.exp (-x)) =
      (Nat.factorial k : ℝ) * Real.Gamma (α + (k : ℝ) + 1) := by
  have hexp :
      (fun x : ℝ ↦ (monicAssocLaguerre α k x) ^ 2 * (x ^ α * Real.exp (-x))) =
      fun x : ℝ ↦ ∑ s ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ (k - s) * (Nat.choose k s : ℝ) *
          ∏ i ∈ Finset.Ico s k, (α + (i : ℝ) + 1)) *
            (x ^ s * monicAssocLaguerre α k x * (x ^ α * Real.exp (-x))) := by
    ext x
    rw [sq, monicAssocLaguerre_def α k x, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun s _ ↦ by
    have hp := integrableOn_poly_mul_rpow_exp_neg_mul hα zero_lt_one
      (Polynomial.X ^ s * monicAssocLaguerrePoly α k)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      eval_monicAssocLaguerrePoly, neg_one_mul] at hp
    exact hp.const_mul _]
  rw [Finset.sum_range_succ]
  have hlow :
      ∑ s ∈ Finset.range k,
        ∫ x in Set.Ioi (0 : ℝ),
          ((-1 : ℝ) ^ (k - s) * (Nat.choose k s : ℝ) *
            ∏ i ∈ Finset.Ico s k, (α + (i : ℝ) + 1)) *
              (x ^ s * monicAssocLaguerre α k x * (x ^ α * Real.exp (-x))) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [integral_const_mul,
      integral_pow_mul_monicAssocLaguerre_of_lt hα (Finset.mem_range.mp hs), mul_zero]
  rw [hlow, zero_add, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, Finset.Ico_self,
    Finset.prod_empty, one_mul, one_mul]
  simp_rw [one_mul]
  exact integral_pow_mul_monicAssocLaguerre_self hα k

/-! ### Multivariate Laguerre--Selberg integral and scaling -/

private lemma det_scaled_monicAssocLaguerre_matrix_sq (α : ℝ) {c : ℝ} (hc : 0 < c) {m : ℕ}
    (x : Fin m → ℝ) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) =
      (Matrix.of fun i j : Fin m ↦
        (c ^ i.val)⁻¹ * monicAssocLaguerre α i.val (c * x j)).det ^ 2 := by
  have hvand :
      (Matrix.vandermonde fun j : Fin m ↦ c * x j)ᵀ =
        Matrix.diagonal (fun i : Fin m ↦ c ^ i.val) * (Matrix.vandermonde x)ᵀ := by
    ext i j
    simp [Matrix.vandermonde_apply, mul_pow]
  have hscaled :
      (Matrix.of fun i j : Fin m ↦ monicAssocLaguerre α i.val (c * x j)).det =
        (∏ i : Fin m, c ^ i.val) * (Matrix.vandermonde x).det := by
    rw [det_monicAssocLaguerre_matrix, ← Matrix.det_vandermonde, ← Matrix.det_transpose, hvand,
      Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  have hrow :
      (Matrix.of fun i j : Fin m ↦ (c ^ i.val)⁻¹ * monicAssocLaguerre α i.val (c * x j)) =
        Matrix.diagonal (fun i : Fin m ↦ (c ^ i.val)⁻¹) *
          Matrix.of fun i j : Fin m ↦ monicAssocLaguerre α i.val (c * x j) := by
    ext i j
    simp
  have hdet :
      (Matrix.of fun i j : Fin m ↦ (c ^ i.val)⁻¹ * monicAssocLaguerre α i.val (c * x j)).det =
        (Matrix.vandermonde x).det := by
    rw [hrow, Matrix.det_mul, Matrix.det_diagonal, hscaled, ← mul_assoc, ← Finset.prod_mul_distrib]
    have hone : (∏ i : Fin m, (c ^ i.val)⁻¹ * c ^ i.val) = 1 :=
      Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (pow_ne_zero _ hc.ne')
    rw [hone, one_mul]
  rw [hdet, Matrix.det_vandermonde, ← det_monicAssocLaguerre_matrix α x,
    det_monicAssocLaguerre_matrix_sq]

private lemma laguerreSelberg_integrand_eq_sum (α : ℝ) {c : ℝ} (hc : 0 < c) {m : ℕ}
    (x : Fin m → ℝ) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
        (∏ j : Fin m, (x j) ^ α * Real.exp (-c * x j)) =
      ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
          ∏ j : Fin m,
            (((c ^ (σ j).val)⁻¹ * monicAssocLaguerre α (σ j).val (c * x j)) *
              ((c ^ (τ j).val)⁻¹ * monicAssocLaguerre α (τ j).val (c * x j)) *
              ((x j) ^ α * Real.exp (-c * x j))) := by
  rw [det_scaled_monicAssocLaguerre_matrix_sq α hc x, sq, Matrix.det_apply,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  have hcomm : ∀ A B C D E : ℝ, ((A * B) * (C * D)) * E = (A * C) * ((B * D) * E) :=
    fun _ _ _ _ _ ↦ by ring
  rw [hcomm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

private lemma integrableOn_scaled_monicAssocLaguerre_pair {α c : ℝ} (hα : -1 < α) (hc : 0 < c)
    (r s : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦
        ((c ^ r)⁻¹ * monicAssocLaguerre α r (c * t)) *
          ((c ^ s)⁻¹ * monicAssocLaguerre α s (c * t)) *
          (t ^ α * Real.exp (-c * t)))
      (Set.Ioi 0) volume := by
  let Q : Polynomial ℝ :=
    Polynomial.C ((c ^ r)⁻¹ * (c ^ s)⁻¹) *
      ((monicAssocLaguerrePoly α r * monicAssocLaguerrePoly α s).comp
        (Polynomial.C c * Polynomial.X))
  have hQ := integrableOn_poly_mul_rpow_exp_neg_mul hα hc Q
  refine hQ.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    eval_monicAssocLaguerrePoly]
  ring

private lemma integral_scaled_monicAssocLaguerre_pair {α c : ℝ} (hα : -1 < α) (hc : 0 < c)
    (r s : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ),
        ((c ^ r)⁻¹ * monicAssocLaguerre α r (c * t)) *
          ((c ^ s)⁻¹ * monicAssocLaguerre α s (c * t)) *
          (t ^ α * Real.exp (-c * t)) =
      if r = s then
        c ^ (-(2 * (r : ℝ) + α + 1)) * ((Nat.factorial r : ℝ) * Real.Gamma (α + (r : ℝ) + 1))
      else 0 := by
  have hcongr :
      ∫ t in Set.Ioi (0 : ℝ),
          ((c ^ r)⁻¹ * monicAssocLaguerre α r (c * t)) *
            ((c ^ s)⁻¹ * monicAssocLaguerre α s (c * t)) *
            (t ^ α * Real.exp (-c * t)) =
        ((c ^ r)⁻¹ * (c ^ s)⁻¹ * c ^ (-α)) *
          ∫ t in Set.Ioi (0 : ℝ),
            monicAssocLaguerre α r (c * t) * monicAssocLaguerre α s (c * t) *
              ((c * t) ^ α * Real.exp (-(c * t))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have hct : t = c⁻¹ * (c * t) := by field_simp [hc.ne']
    have hrpow : t ^ α = c ^ (-α) * (c * t) ^ α := by
      conv_lhs => rw [hct]
      rw [Real.mul_rpow (inv_nonneg.mpr hc.le) (mul_pos hc ht_pos).le, Real.inv_rpow hc.le,
        Real.rpow_neg hc.le]
    rw [hrpow, show -c * t = -(c * t) by ring]
    ring
  rw [hcongr]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ monicAssocLaguerre α r u * monicAssocLaguerre α s u * (u ^ α * Real.exp (-u)))
    0 hc
  simp only [mul_zero, smul_eq_mul] at hcomp
  rw [hcomp]
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hsq_int :
        ∫ u in Set.Ioi (0 : ℝ),
            monicAssocLaguerre α r u * monicAssocLaguerre α r u * (u ^ α * Real.exp (-u)) =
          (Nat.factorial r : ℝ) * Real.Gamma (α + (r : ℝ) + 1) := by
      simp_rw [← sq]
      exact integral_monicAssocLaguerre_mul_self hα r
    rw [hsq_int]
    have hpow : (c ^ r)⁻¹ * (c ^ r)⁻¹ * c ^ (-α) * c⁻¹ = c ^ (-(2 * (r : ℝ) + α + 1)) := by
      have hcr : (c ^ r)⁻¹ = c ^ (-(r : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hc.le]
      have hcinv : c⁻¹ = c ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      rw [hcr, hcinv, ← Real.rpow_add hc, ← Real.rpow_add hc, ← Real.rpow_add hc]
      congr 1
      ring
    rw [← mul_assoc, hpow]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hrs h).elim,
      integral_monicAssocLaguerre_mul_eq_zero hα hrs, mul_zero, mul_zero]

private lemma sum_exponent_laguerreSelberg (m : ℕ) (α : ℝ) :
    ∑ k ∈ Finset.range m, -(2 * (k : ℝ) + α + 1) = -(m : ℝ) * (α + (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma factorial_prod_laguerreSelberg (m : ℕ) (α : ℝ) :
    (Nat.factorial m : ℝ) *
        (∏ k ∈ Finset.range m, (Nat.factorial k : ℝ) * Real.Gamma (α + (k : ℝ) + 1)) =
      ∏ j ∈ Finset.range m, (Nat.factorial (j + 1) : ℝ) * Real.Gamma (α + (j + 1 : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ _ m, Finset.prod_range_succ _ m]
    have hcast : α + (m : ℝ) + 1 = α + (m + 1 : ℝ) := by ring
    calc (Nat.factorial (m + 1) : ℝ) *
            ((∏ k ∈ Finset.range m, (Nat.factorial k : ℝ) * Real.Gamma (α + (k : ℝ) + 1)) *
              ((Nat.factorial m : ℝ) * Real.Gamma (α + (m : ℝ) + 1)))
        = ((Nat.factorial m : ℝ) *
            ∏ k ∈ Finset.range m, (Nat.factorial k : ℝ) * Real.Gamma (α + (k : ℝ) + 1)) *
            ((Nat.factorial (m + 1) : ℝ) * Real.Gamma (α + (m + 1 : ℝ))) := by
          rw [hcast]
          ring
      _ = _ := by rw [ih]

/-- Integrability of the scaled Laguerre--Selberg integrand on $(0, \infty)^m$ for $\alpha > -1$
and $c > 0$. -/
theorem integrableOn_laguerreSelberg (m : ℕ) {α c : ℝ} (hα : -1 < α) (hc : 0 < c) :
    IntegrableOn
      (fun x : Fin m → ℝ ↦
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
          ∏ j : Fin m, (x j) ^ α * Real.exp (-c * x j))
      (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) volume := by
  have hpi :
      (volume : Measure (Fin m → ℝ)).restrict (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) =
        Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin m ↦ (volume : Measure ℝ)) fun _ ↦ Set.Ioi 0
  have hsum :
      (fun x : Fin m → ℝ ↦
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
          ∏ j : Fin m, (x j) ^ α * Real.exp (-c * x j)) =
      fun x : Fin m → ℝ ↦
        ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ j : Fin m,
              (((c ^ (σ j).val)⁻¹ * monicAssocLaguerre α (σ j).val (c * x j)) *
                ((c ^ (τ j).val)⁻¹ * monicAssocLaguerre α (τ j).val (c * x j)) *
                ((x j) ^ α * Real.exp (-c * x j))) := by
    ext x
    exact laguerreSelberg_integrand_eq_sum α hc x
  rw [hsum]
  refine integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ ?_
  rw [hpi]
  exact (Integrable.fintype_prod fun j ↦
    integrableOn_scaled_monicAssocLaguerre_pair hα hc (σ j).val (τ j).val).const_mul _

/-- **Scaled Laguerre--Selberg integral**: for $m \in \mathbb{N}$, $\alpha > -1$, and $c > 0$,
$\int_{(0,\infty)^m} \prod_{i < j} |x_i - x_j|^2 \prod_j x_j^\alpha e^{-c x_j}\,\mathrm{d}x
= c^{-m(\alpha + m)} \prod_{j=0}^{m-1} (j + 1)!\,\Gamma(\alpha + j + 1)$. -/
theorem integral_laguerreSelberg_scaled (m : ℕ) {α c : ℝ} (hα : -1 < α) (hc : 0 < c) :
    ∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
        (∏ j : Fin m, (x j) ^ α * Real.exp (-c * x j)) =
      c ^ (-(m : ℝ) * (α + (m : ℝ))) *
        ∏ j ∈ Finset.range m, (Nat.factorial (j + 1) : ℝ) * Real.Gamma (α + (j + 1 : ℝ)) := by
  have hpi :
      (volume : Measure (Fin m → ℝ)).restrict (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) =
        Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin m ↦ (volume : Measure ℝ)) fun _ ↦ Set.Ioi 0
  have hint (σ τ : Equiv.Perm (Fin m)) :
      Integrable
        (fun x : Fin m → ℝ ↦
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ j : Fin m,
              (((c ^ (σ j).val)⁻¹ * monicAssocLaguerre α (σ j).val (c * x j)) *
                ((c ^ (τ j).val)⁻¹ * monicAssocLaguerre α (τ j).val (c * x j)) *
                ((x j) ^ α * Real.exp (-c * x j))))
        ((volume : Measure (Fin m → ℝ)).restrict
          (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ))) := by
    rw [hpi]
    exact (Integrable.fintype_prod fun j ↦
      integrableOn_scaled_monicAssocLaguerre_pair hα hc (σ j).val (τ j).val).const_mul _
  have hcongr :
      ∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
            (∏ j : Fin m, (x j) ^ α * Real.exp (-c * x j)) =
        ∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
          ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              ∏ j : Fin m,
                (((c ^ (σ j).val)⁻¹ * monicAssocLaguerre α (σ j).val (c * x j)) *
                  ((c ^ (τ j).val)⁻¹ * monicAssocLaguerre α (τ j).val (c * x j)) *
                  ((x j) ^ α * Real.exp (-c * x j))) :=
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun x _ ↦
      laguerreSelberg_integrand_eq_sum α hc x
  rw [hcongr, integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint σ τ]
  have hterm (σ : Equiv.Perm (Fin m)) :
      ∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
          (∑ τ : Equiv.Perm (Fin m),
            ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              ∏ j : Fin m,
                (((c ^ (σ j).val)⁻¹ * monicAssocLaguerre α (σ j).val (c * x j)) *
                  ((c ^ (τ j).val)⁻¹ * monicAssocLaguerre α (τ j).val (c * x j)) *
                  ((x j) ^ α * Real.exp (-c * x j)))) =
        ∏ k : Fin m,
          (c ^ (-(2 * (k.val : ℝ) + α + 1)) *
            ((Nat.factorial k.val : ℝ) * Real.Gamma (α + (k.val : ℝ) + 1))) := by
    rw [integral_finsetSum _ fun τ _ ↦ hint σ τ, Finset.sum_eq_single σ]
    · rw [integral_const_mul, hpi, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (j : Fin m) (t : ℝ) ↦
          ((c ^ (σ j).val)⁻¹ * monicAssocLaguerre α (σ j).val (c * t)) *
            ((c ^ (σ j).val)⁻¹ * monicAssocLaguerre α (σ j).val (c * t)) *
            (t ^ α * Real.exp (-c * t)))]
      have hsgn : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsgn, one_mul]
      have heval :
          (∏ j : Fin m,
            ∫ t in Set.Ioi (0 : ℝ),
              ((c ^ (σ j).val)⁻¹ * monicAssocLaguerre α (σ j).val (c * t)) *
                ((c ^ (σ j).val)⁻¹ * monicAssocLaguerre α (σ j).val (c * t)) *
                (t ^ α * Real.exp (-c * t))) =
          ∏ j : Fin m,
            (c ^ (-(2 * ((σ j).val : ℝ) + α + 1)) *
              ((Nat.factorial (σ j).val : ℝ) * Real.Gamma (α + ((σ j).val : ℝ) + 1))) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [integral_scaled_monicAssocLaguerre_pair hα hc, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      rw [heval]
      exact Equiv.prod_comp σ fun k : Fin m ↦
        c ^ (-(2 * (k.val : ℝ) + α + 1)) *
          ((Nat.factorial k.val : ℝ) * Real.Gamma (α + (k.val : ℝ) + 1))
    · intro τ _ hτσ
      rw [integral_const_mul, hpi, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (j : Fin m) (t : ℝ) ↦
          ((c ^ (σ j).val)⁻¹ * monicAssocLaguerre α (σ j).val (c * t)) *
            ((c ^ (τ j).val)⁻¹ * monicAssocLaguerre α (τ j).val (c * t)) *
            (t ^ α * Real.exp (-c * t)))]
      have hex : ∃ j : Fin m, σ j ≠ τ j := by
        by_contra hall
        push Not at hall
        exact hτσ (Equiv.ext fun j ↦ (hall j).symm)
      obtain ⟨j₀, hj₀⟩ := hex
      have hzero :
          (∏ j : Fin m,
            ∫ t in Set.Ioi (0 : ℝ),
              ((c ^ (σ j).val)⁻¹ * monicAssocLaguerre α (σ j).val (c * t)) *
                ((c ^ (τ j).val)⁻¹ * monicAssocLaguerre α (τ j).val (c * t)) *
                (t ^ α * Real.exp (-c * t))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hval : (σ j₀).val ≠ (τ j₀).val := Fin.val_ne_of_ne hj₀
        rw [integral_scaled_monicAssocLaguerre_pair hα hc,
          ite_eq_right_iff.mpr fun h ↦ (hval h).elim]
      rw [hzero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ σ) hnot
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Finset.prod_mul_distrib,
    Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ c ^ (-(2 * (k : ℝ) + α + 1))),
    Fin.prod_univ_eq_prod_range
      (fun k : ℕ ↦ (Nat.factorial k : ℝ) * Real.Gamma (α + (k : ℝ) + 1)),
    ← Real.rpow_sum_of_pos hc, sum_exponent_laguerreSelberg, ← factorial_prod_laguerreSelberg]
  ring

/-- **Laguerre--Selberg integral** (Mehta--Laguerre case of Selberg's integral): for
$m \in \mathbb{N}$ and $\alpha > -1$,
$\int_{(0,\infty)^m} \prod_{i < j} |x_i - x_j|^2 \prod_j x_j^\alpha e^{-x_j}\,\mathrm{d}x
= \prod_{j=0}^{m-1} (j + 1)!\,\Gamma(\alpha + j + 1)$. -/
theorem integral_laguerreSelberg (m : ℕ) {α : ℝ} (hα : -1 < α) :
    ∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
        (∏ j : Fin m, (x j) ^ α * Real.exp (-(x j))) =
      ∏ j ∈ Finset.range m, (Nat.factorial (j + 1) : ℝ) * Real.Gamma (α + (j + 1 : ℝ)) := by
  have h1 := integral_laguerreSelberg_scaled m hα zero_lt_one
  simp only [neg_one_mul, Real.one_rpow, one_mul] at h1
  exact h1

end Real
