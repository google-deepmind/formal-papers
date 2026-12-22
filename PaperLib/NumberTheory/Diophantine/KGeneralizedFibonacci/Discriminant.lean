module

public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Characteristic Polynomial and Discriminant of $k$-Generalized Fibonacci Sequences

This module develops the algebraic and $2$-adic arithmetic of the characteristic polynomial
$g_k(X) = X^k - \sum_{i=0}^{k-1} X^i \in \mathbb{Z}[X]$ of the $k$-generalized Fibonacci
recurrence.

Using the companion identity $(X - 1) g_k(X) = X^{k+1} - 2 X^k + 1$ and polynomial resultants, we
prove the exact discriminant identity
$(k - 1)^2 \mathrm{discr}(g_k) = (-1)^{k(k+1)/2 - 1} (2^{k+1} k^k - (k+1)^{k+1})$, establish
positivity and exact divisibility by $(k - 1)^2$ for all $k \ge 2$, deduce the absolute
discriminant $\Delta_k = (2^{k+1} k^k - (k+1)^{k+1}) / (k - 1)^2 > 0$ (together with separability
over $\mathbb{Q}$ and squarefreeness over $\mathbb{Z}$), and compute the exact $2$-adic valuation
$v_2(\Delta_k) = 0$ when $k$ is even and $v_2(\Delta_k) = k - 1$ when $k$ is odd.

## Main declarations

- `PaperLib.Polynomial.kGenFibCharPoly`, `PaperLib.Polynomial.kGenFibCharPoly_def`,
  `PaperLib.Polynomial.kGenFibCharPoly_zero`, `PaperLib.Polynomial.kGenFibCharPoly_one`,
  `PaperLib.Polynomial.kGenFibCharPoly_two`, `PaperLib.Polynomial.kGenFibCharPoly_three`,
  `PaperLib.Polynomial.kGenFibCharPoly_succ`, `PaperLib.Polynomial.coeff_kGenFibCharPoly`,
  `PaperLib.Polynomial.kGenFibCharPoly_map`, `PaperLib.Polynomial.monic_kGenFibCharPoly`,
  `PaperLib.Polynomial.natDegree_kGenFibCharPoly`, `PaperLib.Polynomial.kGenFibCharPoly_ne_zero`,
  `PaperLib.Polynomial.eval_one_kGenFibCharPoly`,
  `PaperLib.Polynomial.X_sub_one_mul_kGenFibCharPoly`:
  characteristic polynomial $g_k(X)$, coefficients, base change, monicity, degree, value at $1$,
  and companion identity $(X - 1) g_k(X) = X^{k+1} - 2 X^k + 1$.
- `PaperLib.Int.kGenFibDiscrRawNum`, `PaperLib.Int.kGenFibDiscrRawNum_def`,
  `PaperLib.Int.kGenFibDiscrRawNum_zero`, `PaperLib.Int.kGenFibDiscrRawNum_one`,
  `PaperLib.Int.kGenFibDiscrRawNum_two`, `PaperLib.Int.kGenFibDiscrRawNum_three`,
  `PaperLib.Int.kGenFibDiscrRawNum_pos`, `PaperLib.Polynomial.sq_mul_discr_kGenFibCharPoly`,
  `PaperLib.Int.sub_one_sq_dvd_kGenFibDiscrRawNum`, `PaperLib.Int.kGenFibDiscrNum`,
  `PaperLib.Int.kGenFibDiscrNum_def`, `PaperLib.Int.mul_kGenFibDiscrNum_eq`,
  `PaperLib.Int.kGenFibDiscrNum_pos`, `PaperLib.Int.kGenFibDiscrNum_two`,
  `PaperLib.Int.kGenFibDiscrNum_three`, `PaperLib.Polynomial.discr_kGenFibCharPoly`,
  `PaperLib.Polynomial.abs_discr_kGenFibCharPoly`,
  `PaperLib.Polynomial.discr_kGenFibCharPoly_two`,
  `PaperLib.Polynomial.discr_kGenFibCharPoly_three`,
  `PaperLib.Polynomial.discr_kGenFibCharPoly_map`,
  `PaperLib.Polynomial.discr_kGenFibCharPoly_ne_zero`,
  `PaperLib.Polynomial.squarefree_kGenFibCharPoly`,
  `PaperLib.Polynomial.separable_map_kGenFibCharPoly`: exact discriminant numerator $\Delta_k$,
  signed discriminant formula for $g_k$, squarefreeness, and $\mathbb{Q}$-separability for
  $k \ge 2$.
- `PaperLib.Nat.kGenFibDiscrNum`, `PaperLib.Nat.kGenFibDiscrNum_def`,
  `PaperLib.Nat.cast_kGenFibDiscrNum`, `PaperLib.Nat.kGenFibDiscrNum_pos`,
  `PaperLib.Nat.kGenFibDiscrNum_eq_div`, `PaperLib.Nat.mul_kGenFibDiscrNum_eq`,
  `PaperLib.Nat.kGenFibDiscrNum_two`, `PaperLib.Nat.kGenFibDiscrNum_three`:
  natural-number absolute discriminant $\Delta_k$ and exact small-index values $\Delta_2 = 5$,
  $\Delta_3 = 44$.
- `PaperLib.Int.padicValInt_two_kGenFibDiscrNum`,
  `PaperLib.Nat.multiplicity_two_kGenFibDiscrNum`,
  `PaperLib.Polynomial.padicValInt_two_discr_kGenFibCharPoly`: exact $2$-adic valuation of
  $\Delta_k$ and $\mathrm{discr}(g_k)$ for all $k \ge 2$.

## References

* Herbert Batte, Florian Luca, *The Discriminant of the Characteristic Polynomial of the $k$th
  Fibonacci sequence is not a member of the $k$th Lucas sequence*, arXiv:2504.02514 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Characteristic polynomial of $k$-generalized Fibonacci sequences -/

/-- The characteristic polynomial $g_k(X) = X^k - \sum_{i=0}^{k-1} X^i \in \mathbb{Z}[X]$ of
the $k$-generalized Fibonacci sequence. -/
@[expose]
noncomputable def kGenFibCharPoly (k : ℕ) : ℤ[X] :=
  X ^ k - ∑ i ∈ Finset.range k, X ^ i

/-- Unfolding lemma for `PaperLib.Polynomial.kGenFibCharPoly`. -/
theorem kGenFibCharPoly_def (k : ℕ) :
    kGenFibCharPoly k = X ^ k - ∑ i ∈ Finset.range k, X ^ i := rfl

/-- At `k = 0`, the characteristic polynomial is `1`. -/
@[simp, grind =]
theorem kGenFibCharPoly_zero : kGenFibCharPoly 0 = 1 := by
  simp [kGenFibCharPoly]

/-- At `k = 1`, the characteristic polynomial is `X - 1`. -/
@[simp, grind =]
theorem kGenFibCharPoly_one : kGenFibCharPoly 1 = X - 1 := by
  simp [kGenFibCharPoly]

/-- At `k = 2`, the characteristic polynomial is `X ^ 2 - X - 1`. -/
theorem kGenFibCharPoly_two : kGenFibCharPoly 2 = X ^ 2 - X - 1 := by
  simp only [kGenFibCharPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one]
  ring

/-- At `k = 3`, the characteristic polynomial is `X ^ 3 - X ^ 2 - X - 1`. -/
theorem kGenFibCharPoly_three : kGenFibCharPoly 3 = X ^ 3 - X ^ 2 - X - 1 := by
  simp only [kGenFibCharPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one]
  ring

/-- Recurrence `g_{k+1}(X) = X * g_k(X) - 1` for the characteristic polynomials. -/
theorem kGenFibCharPoly_succ (k : ℕ) :
    kGenFibCharPoly (k + 1) = X * kGenFibCharPoly k - 1 := by
  simp only [kGenFibCharPoly, pow_succ', mul_sub, Finset.mul_sum, Finset.sum_range_succ']
  simp only [pow_zero, ← pow_succ']
  ring

/-- Explicit coefficient formula for `PaperLib.Polynomial.kGenFibCharPoly k`. -/
theorem coeff_kGenFibCharPoly (k j : ℕ) :
    (kGenFibCharPoly k).coeff j = if j = k then 1 else if j < k then -1 else 0 := by
  rw [kGenFibCharPoly, coeff_sub, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_X_pow]
  split_ifs with hjk hlt
  · subst hjk
    have hsum : (∑ i ∈ Finset.range j, if j = i then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h.symm (Finset.mem_range.mp hi).ne
    simp [hsum]
  · have hsum : (∑ i ∈ Finset.range k, if j = i then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij
      · intro hj; exact False.elim (hj (Finset.mem_range.mpr hlt))
    simp [hsum]
  · have hsum : (∑ i ∈ Finset.range k, if j = i then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h.symm (lt_of_lt_of_le (Finset.mem_range.mp hi) (le_of_not_gt hlt)).ne
    simp [hsum]

/-- Mapping coefficients along a ring homomorphism preserves
`PaperLib.Polynomial.kGenFibCharPoly`. -/
@[simp]
theorem kGenFibCharPoly_map {R : Type*} [Ring R] (f : ℤ →+* R) (k : ℕ) :
    (kGenFibCharPoly k).map f = X ^ k - ∑ i ∈ Finset.range k, X ^ i := by
  simp [kGenFibCharPoly, _root_.Polynomial.map_sub, _root_.Polynomial.map_sum,
    _root_.Polynomial.map_pow, _root_.Polynomial.map_X]

private theorem natDegree_sum_X_pow_lt (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (X ^ i : ℤ[X])).natDegree < (X ^ (k + 1) : ℤ[X]).natDegree := by
  rw [natDegree_X_pow]
  refine (natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_).trans_lt (Nat.lt_succ_self k)
  exact (natDegree_X_pow_le i).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Every characteristic polynomial `PaperLib.Polynomial.kGenFibCharPoly k` is monic over `ℤ`. -/
@[simp]
theorem monic_kGenFibCharPoly (k : ℕ) : (kGenFibCharPoly k).Monic := by
  cases k with
  | zero => simp
  | succ k =>
    rw [kGenFibCharPoly]
    exact (monic_X_pow (k + 1)).sub_of_left (degree_lt_degree (natDegree_sum_X_pow_lt k))

/-- The characteristic polynomial `PaperLib.Polynomial.kGenFibCharPoly k` has
`natDegree = k`. -/
@[simp]
theorem natDegree_kGenFibCharPoly (k : ℕ) : (kGenFibCharPoly k).natDegree = k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [kGenFibCharPoly, natDegree_sub_eq_left_of_natDegree_lt (natDegree_sum_X_pow_lt k),
      natDegree_X_pow]

/-- Every characteristic polynomial `PaperLib.Polynomial.kGenFibCharPoly k` is nonzero over `ℤ`. -/
@[simp]
theorem kGenFibCharPoly_ne_zero (k : ℕ) : kGenFibCharPoly k ≠ 0 :=
  (monic_kGenFibCharPoly k).ne_zero

/-- Evaluating `PaperLib.Polynomial.kGenFibCharPoly k` at `1` yields `1 - k`. -/
@[simp]
theorem eval_one_kGenFibCharPoly (k : ℕ) : (kGenFibCharPoly k).eval 1 = 1 - (k : ℤ) := by
  simp [kGenFibCharPoly]

/-- Companion identity `(X - 1) * g_k(X) = X ^ (k + 1) - 2 * X ^ k + 1` for all `k : ℕ`. -/
theorem X_sub_one_mul_kGenFibCharPoly (k : ℕ) :
    (X - 1) * kGenFibCharPoly k = X ^ (k + 1) - 2 * X ^ k + 1 := by
  rw [kGenFibCharPoly, mul_sub, mul_comm (X - 1 : ℤ[X]) (∑ i ∈ Finset.range k, X ^ i),
    geom_sum_mul X k, pow_succ']
  ring

end PaperLib.Polynomial

/-! ### Discriminant numerator and exact discriminant formula -/

namespace PaperLib.Int

/-- Unscaled numerator $2^{k+1} k^k - (k + 1)^{k+1}$ entering the discriminant of
`PaperLib.Polynomial.kGenFibCharPoly k`. -/
@[expose]
def kGenFibDiscrRawNum (k : ℕ) : ℤ :=
  2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)

/-- Unfolding lemma for `PaperLib.Int.kGenFibDiscrRawNum`. -/
theorem kGenFibDiscrRawNum_def (k : ℕ) :
    kGenFibDiscrRawNum k = 2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1) := rfl

/-- Value `PaperLib.Int.kGenFibDiscrRawNum 0 = 1`. -/
@[simp]
theorem kGenFibDiscrRawNum_zero : kGenFibDiscrRawNum 0 = 1 := by
  norm_num [kGenFibDiscrRawNum]

/-- Value `PaperLib.Int.kGenFibDiscrRawNum 1 = 0`. -/
@[simp]
theorem kGenFibDiscrRawNum_one : kGenFibDiscrRawNum 1 = 0 := by
  norm_num [kGenFibDiscrRawNum]

/-- Value `PaperLib.Int.kGenFibDiscrRawNum 2 = 5`. -/
@[simp]
theorem kGenFibDiscrRawNum_two : kGenFibDiscrRawNum 2 = 5 := by
  norm_num [kGenFibDiscrRawNum]

/-- Value `PaperLib.Int.kGenFibDiscrRawNum 3 = 176`. -/
@[simp]
theorem kGenFibDiscrRawNum_three : kGenFibDiscrRawNum 3 = 176 := by
  norm_num [kGenFibDiscrRawNum]

private lemma two_pow_pred_le_factorial : ∀ j : ℕ, 2 ≤ j → 2 ^ (j - 1) ≤ Nat.factorial j
  | 0, hj => by omega
  | 1, hj => by omega
  | 2, _ => by decide
  | j + 3, _ => by
    have ih := two_pow_pred_le_factorial (j + 2) (by omega)
    calc
      2 ^ (j + 3 - 1) = 2 * 2 ^ (j + 2 - 1) := by rw [← pow_succ']; rfl
      _ ≤ (j + 3) * Nat.factorial (j + 2) := Nat.mul_le_mul (by omega) ih
      _ = Nat.factorial (j + 3) := (Nat.factorial_succ (j + 2)).symm

private lemma sum_half_pow_succ (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 2 : ℚ) ^ (j + 1) = 1 - (1 / 2 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma add_one_pow_lt_three_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℚ) + 1) ^ k < 3 * (k : ℚ) ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hn0 : (0 : ℚ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hpow : (((n + 1 : ℕ) : ℚ) + 1) ^ (n + 1) =
      ((1 / ((n + 1 : ℕ) : ℚ) + 1) ^ (n + 1)) * ((n + 1 : ℕ) : ℚ) ^ (n + 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  have hlt3 : (1 / ((n + 1 : ℕ) : ℚ) + 1) ^ (n + 1) < 3 := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : (1 / ((n + 1 : ℕ) : ℚ)) ^ 0 * ((n + 1).choose 0 : ℚ) = 1 := by simp
    have h1 : (1 / ((n + 1 : ℕ) : ℚ)) ^ (0 + 1) * ((n + 1).choose (0 + 1) : ℚ) = 1 := by
      simp only [zero_add, pow_one, Nat.choose_one_right, one_div]
      exact inv_mul_cancel₀ hn0.ne'
    have htail : ∑ j ∈ Finset.range n,
        (1 / ((n + 1 : ℕ) : ℚ)) ^ (j + 1 + 1) * ((n + 1).choose (j + 1 + 1) : ℚ) ≤
        ∑ j ∈ Finset.range n, (1 / 2 : ℚ) ^ (j + 1) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdesc : (n + 1).choose (j + 2) * Nat.factorial (j + 2) ≤ (n + 1) ^ (j + 2) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow (n + 1) (j + 2)
      have hdescQ : ((n + 1).choose (j + 2) : ℚ) * (Nat.factorial (j + 2) : ℚ) ≤
          ((n + 1 : ℕ) : ℚ) ^ (j + 2) := by exact_mod_cast hdesc
      have h2pow : (2 ^ (j + 1) : ℚ) ≤ (Nat.factorial (j + 2) : ℚ) := by
        exact_mod_cast two_pow_pred_le_factorial (j + 2) (by omega)
      have hfac_pos : (0 : ℚ) < (Nat.factorial (j + 2) : ℚ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hden_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) ^ (j + 2) := pow_pos hn0 _
      calc
        (1 / ((n + 1 : ℕ) : ℚ)) ^ (j + 1 + 1) * ((n + 1).choose (j + 1 + 1) : ℚ)
            = ((n + 1).choose (j + 2) : ℚ) / ((n + 1 : ℕ) : ℚ) ^ (j + 2) := by
              rw [one_div, inv_pow, inv_mul_eq_div]
        _ ≤ 1 / (Nat.factorial (j + 2) : ℚ) := by
            rw [div_le_div_iff₀ hden_pos hfac_pos, one_mul]
            exact hdescQ
        _ ≤ 1 / (2 ^ (j + 1) : ℚ) := by gcongr
        _ = (1 / 2 : ℚ) ^ (j + 1) := by rw [one_div, one_div, inv_pow]
    have hsum_lt : ∑ j ∈ Finset.range n, (1 / 2 : ℚ) ^ (j + 1) < 1 := by
      rw [sum_half_pow_succ]
      have : (0 : ℚ) < (1 / 2 : ℚ) ^ n := by positivity
      linarith
    rw [h0, h1]
    linarith
  calc
    (((n + 1 : ℕ) : ℚ) + 1) ^ (n + 1)
      = ((1 / ((n + 1 : ℕ) : ℚ) + 1) ^ (n + 1)) * ((n + 1 : ℕ) : ℚ) ^ (n + 1) := hpow
    _ < 3 * ((n + 1 : ℕ) : ℚ) ^ (n + 1) :=
      mul_lt_mul_of_pos_right hlt3 (pow_pos hn0 _)

private lemma three_mul_succ_lt_two_pow_succ {k : ℕ} (hk : 3 ≤ k) :
    3 * (k + 1) < 2 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h16 : 16 ≤ 2 ^ (k + 1) :=
      (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc
      3 * (k + 1 + 1) = 3 * (k + 1) + 3 := by omega
      _ < 2 ^ (k + 1) + 2 ^ (k + 1) := by omega
      _ = 2 ^ (k + 1 + 1) := by rw [pow_succ']; omega

/-- Positivity of the discriminant numerator $2^{k+1} k^k - (k+1)^{k+1}$ for all $k \ge 2$. -/
theorem kGenFibDiscrRawNum_pos {k : ℕ} (hk : 2 ≤ k) : 0 < kGenFibDiscrRawNum k := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · norm_num
  have h1 : ((k : ℚ) + 1) ^ k < 3 * (k : ℚ) ^ k :=
    add_one_pow_lt_three_mul_pow (by omega)
  have h2 : (3 * ((k : ℚ) + 1)) < 2 ^ (k + 1) := by
    exact_mod_cast three_mul_succ_lt_two_pow_succ hk3
  have hltQ : ((k : ℚ) + 1) ^ (k + 1) < 2 ^ (k + 1) * (k : ℚ) ^ k := by
    have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
    have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    calc
      ((k : ℚ) + 1) ^ (k + 1) = ((k : ℚ) + 1) * ((k : ℚ) + 1) ^ k := by rw [pow_succ']
      _ < ((k : ℚ) + 1) * (3 * (k : ℚ) ^ k) := mul_lt_mul_of_pos_left h1 hk1_pos
      _ = (3 * ((k : ℚ) + 1)) * (k : ℚ) ^ k := by ring
      _ < 2 ^ (k + 1) * (k : ℚ) ^ k := mul_lt_mul_of_pos_right h2 (pow_pos hk_pos _)
  have hltZ : ((k : ℤ) + 1) ^ (k + 1) < 2 ^ (k + 1) * (k : ℤ) ^ k := by
    exact_mod_cast hltQ
  rw [kGenFibDiscrRawNum]
  linarith

end PaperLib.Int

namespace PaperLib.Polynomial

open _root_.Polynomial

private lemma sign_tri_succ_mul (k : ℕ) (hk : 1 ≤ k) :
    ((-1 : ℚ) ^ ((k + 1) * k / 2)) = -((-1 : ℚ) ^ (k * (k + 1) / 2 - 1)) := by
  have hpos : 1 ≤ k * (k + 1) / 2 := by
    have h2 : 1 * 2 ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using h2)
  rw [mul_comm (k + 1) k]
  conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
  ring

/-- Exact scaled discriminant formula for `PaperLib.Polynomial.kGenFibCharPoly k`:
`((k : ℤ) - 1) ^ 2 * (kGenFibCharPoly k).discr =
  (-1) ^ (k * (k + 1) / 2 - 1) * PaperLib.Int.kGenFibDiscrRawNum k` for `1 ≤ k`. -/
theorem sq_mul_discr_kGenFibCharPoly {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℤ) - 1) ^ 2 * (kGenFibCharPoly k).discr =
      (-1) ^ (k * (k + 1) / 2 - 1) * PaperLib.Int.kGenFibDiscrRawNum k := by
  set g : ℤ[X] := kGenFibCharPoly k
  set P : ℤ[X] := X ^ (k + 1) - 2 * X ^ k + 1
  have hPg : (X - 1) * g = P := X_sub_one_mul_kGenFibCharPoly k
  have hX1_mon : (X - 1 : ℤ[X]).Monic := by
    rw [← map_one C]; exact monic_X_sub_C 1
  have hg_mon : g.Monic := monic_kGenFibCharPoly k
  have hP_mon : P.Monic := hPg ▸ hX1_mon.mul hg_mon
  have hX1_deg : (X - 1 : ℤ[X]).natDegree = 1 := by
    rw [← map_one C, natDegree_X_sub_C]
  have hP_deg : P.natDegree = k + 1 := by
    rw [← hPg, hX1_mon.natDegree_mul hg_mon, hX1_deg, natDegree_kGenFibCharPoly, add_comm]
  have hP_discr_mul : P.discr = ((k : ℤ) - 1) ^ 2 * g.discr := by
    have hmul := hX1_mon.discr_mul hg_mon
    rw [hPg] at hmul
    have hX1_discr : (X - 1 : ℤ[X]).discr = 1 := by
      refine discr_of_degree_eq_one ?_
      rw [← map_one C]
      exact degree_X_sub_C 1
    have hres : (X - 1 : ℤ[X]).resultant g = 1 - (k : ℤ) := by
      change (X - 1 : ℤ[X]).resultant g (X - 1 : ℤ[X]).natDegree g.natDegree = 1 - (k : ℤ)
      rw [hX1_deg, ← map_one (C (R := ℤ)), resultant_X_sub_C_left g g.natDegree 1 le_rfl,
        eval_one_kGenFibCharPoly]
    rw [hmul, hX1_discr, hres]
    ring
  let φ : ℤ →+* ℚ := _root_.Int.castRingHom ℚ
  set Pℚ : ℚ[X] := P.map φ
  have hPℚ_mon : Pℚ.Monic := hP_mon.map φ
  have hPℚ_deg : Pℚ.natDegree = k + 1 := (hP_mon.natDegree_map φ).trans hP_deg
  have hPℚ_discr : Pℚ.discr = (P.discr : ℚ) := hP_mon.discr_map φ
  have hPℚ_eq : Pℚ = X ^ (k + 1) - C (2 : ℚ) * X ^ k + 1 := by
    simp [Pℚ, P, _root_.Polynomial.map_add, _root_.Polynomial.map_sub,
      _root_.Polynomial.map_mul, _root_.Polynomial.map_pow, _root_.Polynomial.map_ofNat]
    rfl
  have hk1_ne : (k : ℚ) + 1 ≠ 0 := by positivity
  let r : ℚ := 2 * (k : ℚ) / ((k : ℚ) + 1)
  let Q : ℚ[X] := C ((k : ℚ) + 1) * (X - C r)
  have hderiv : Pℚ.derivative = X ^ (k - 1) * Q := by
    rw [hPℚ_eq, derivative_add, derivative_sub, derivative_one, add_zero, derivative_X_pow,
      derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
    have hpow : (X ^ k : ℚ[X]) = X ^ (k - 1) * X := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hCr : C ((k : ℚ) + 1) * C r = C (2 * (k : ℚ)) := by
      rw [← C_mul, show ((k : ℚ) + 1) * r = 2 * (k : ℚ) by simp [r]; field_simp]
    have hQ : Q = (C (k : ℚ) + 1) * X - 2 * C (k : ℚ) := by
      dsimp only [Q]
      rw [mul_sub, hCr, C_add, C_1, C_mul, C_ofNat]
    rw [Nat.cast_add, Nat.cast_one, C_add, C_1, hpow, hQ, C_ofNat]
    ring
  have hQ_deg : Q.natDegree = 1 := by
    rw [show Q = C ((k : ℚ) + 1) * (X - C r) from rfl, natDegree_C_mul hk1_ne, natDegree_X_sub_C]
  have hsum_deg : (X ^ (k - 1) : ℚ[X]).natDegree + Q.natDegree = k := by
    rw [natDegree_X_pow, hQ_deg, Nat.sub_add_cancel hk]
  have hPℚ_coeff0 : Pℚ.coeff 0 = 1 := by
    rw [hPℚ_eq, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_pow, coeff_one]
    have hk0 : k ≠ 0 := by omega
    simp [hk0.symm]
  have hres_mul : Pℚ.resultant (X ^ (k - 1) * Q) (k + 1) k =
      Pℚ.resultant (X ^ (k - 1)) (k + 1) (X ^ (k - 1) : ℚ[X]).natDegree *
        Pℚ.resultant Q (k + 1) Q.natDegree := by
    have hm := resultant_mul_right Pℚ (X ^ (k - 1)) Q (k + 1) hPℚ_deg.le
    rwa [hsum_deg] at hm
  have hres_deriv := hPℚ_mon.resultant_deriv
  rw [hPℚ_deg, Nat.add_sub_cancel, hderiv, hres_mul] at hres_deriv
  have hres1 : Pℚ.resultant (X ^ (k - 1)) (k + 1) (X ^ (k - 1) : ℚ[X]).natDegree =
      (-1 : ℚ) ^ ((k + 1) * (k - 1)) := by
    rw [natDegree_X_pow, resultant_X_pow_right _ _ _ hPℚ_deg.le, hPℚ_coeff0, one_pow, mul_one]
  have hres2 : Pℚ.resultant Q (k + 1) Q.natDegree =
      (-1 : ℚ) ^ (k + 1) * -(PaperLib.Int.kGenFibDiscrRawNum k : ℚ) := by
    rw [hQ_deg]
    simp only [Q]
    rw [resultant_C_mul_right, resultant_X_sub_C_right _ _ _ hPℚ_deg.le]
    have heval : ((k : ℚ) + 1) ^ (k + 1) * Pℚ.eval r =
        -(PaperLib.Int.kGenFibDiscrRawNum k : ℚ) := by
      rw [hPℚ_eq, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_pow, eval_X, eval_one]
      simp only [r, div_pow, PaperLib.Int.kGenFibDiscrRawNum, _root_.Int.cast_sub,
        _root_.Int.cast_mul, _root_.Int.cast_pow, _root_.Int.cast_ofNat, _root_.Int.cast_natCast,
        _root_.Int.cast_add, _root_.Int.cast_one]
      field_simp
      ring
    calc
      ((k : ℚ) + 1) ^ (k + 1) * ((-1 : ℚ) ^ (k + 1) * Pℚ.eval r)
          = (-1 : ℚ) ^ (k + 1) * (((k : ℚ) + 1) ^ (k + 1) * Pℚ.eval r) := by ring
      _ = (-1 : ℚ) ^ (k + 1) * -(PaperLib.Int.kGenFibDiscrRawNum k : ℚ) := by rw [heval]
  rw [hres1, hres2] at hres_deriv
  have hsign1 : (-1 : ℚ) ^ ((k + 1) * (k - 1)) * (-1 : ℚ) ^ (k + 1) = 1 := by
    rw [← pow_add, ← mul_add_one, Nat.sub_add_cancel hk, mul_comm (k + 1) k]
    exact (Nat.even_mul_succ_self k).neg_one_pow
  rw [← mul_assoc, hsign1, one_mul, sign_tri_succ_mul k hk] at hres_deriv
  have hPℚ_eq_discr : Pℚ.discr = (-1 : ℚ) ^ (k * (k + 1) / 2 - 1) *
      (PaperLib.Int.kGenFibDiscrRawNum k : ℚ) := by
    have hsq : ((-1 : ℚ) ^ (k * (k + 1) / 2 - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      Pℚ.discr = ((-1 : ℚ) ^ (k * (k + 1) / 2 - 1)) ^ 2 * Pℚ.discr := by rw [hsq, one_mul]
      _ = -((-1 : ℚ) ^ (k * (k + 1) / 2 - 1)) *
            (-((-1 : ℚ) ^ (k * (k + 1) / 2 - 1)) * Pℚ.discr) := by ring
      _ = -((-1 : ℚ) ^ (k * (k + 1) / 2 - 1)) *
            -(PaperLib.Int.kGenFibDiscrRawNum k : ℚ) := by
              rw [← hres_deriv]
      _ = (-1 : ℚ) ^ (k * (k + 1) / 2 - 1) *
            (PaperLib.Int.kGenFibDiscrRawNum k : ℚ) := by ring
  have hP_eq : P.discr = (-1) ^ (k * (k + 1) / 2 - 1) * PaperLib.Int.kGenFibDiscrRawNum k := by
    apply _root_.Int.cast_injective (α := ℚ)
    rw [← hPℚ_discr, hPℚ_eq_discr]
    push_cast
    rfl
  rw [← hP_discr_mul, hP_eq]

end PaperLib.Polynomial

namespace PaperLib.Int

/-- Exact divisibility `((k : ℤ) - 1) ^ 2 ∣ PaperLib.Int.kGenFibDiscrRawNum k` for all
`2 ≤ k`. -/
theorem sub_one_sq_dvd_kGenFibDiscrRawNum {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℤ) - 1) ^ 2 ∣ kGenFibDiscrRawNum k := by
  refine ⟨(-1) ^ (k * (k + 1) / 2 - 1) * (PaperLib.Polynomial.kGenFibCharPoly k).discr, ?_⟩
  have h := PaperLib.Polynomial.sq_mul_discr_kGenFibCharPoly (by omega : 1 ≤ k)
  have hsq : ((-1 : ℤ) ^ (k * (k + 1) / 2 - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc
    kGenFibDiscrRawNum k = ((-1 : ℤ) ^ (k * (k + 1) / 2 - 1)) ^ 2 * kGenFibDiscrRawNum k := by
      rw [hsq, one_mul]
    _ = (-1) ^ (k * (k + 1) / 2 - 1) *
          ((-1) ^ (k * (k + 1) / 2 - 1) * kGenFibDiscrRawNum k) := by ring
    _ = (-1) ^ (k * (k + 1) / 2 - 1) *
          (((k : ℤ) - 1) ^ 2 * (PaperLib.Polynomial.kGenFibCharPoly k).discr) := by rw [← h]
    _ = ((k : ℤ) - 1) ^ 2 *
          ((-1) ^ (k * (k + 1) / 2 - 1) * (PaperLib.Polynomial.kGenFibCharPoly k).discr) := by
        ring

/-- The absolute discriminant $\Delta_k = (2^{k+1} k^k - (k+1)^{k+1}) / (k - 1)^2 \in \mathbb{Z}$
of `PaperLib.Polynomial.kGenFibCharPoly k` (exact for `k ≥ 2`). -/
@[expose]
def kGenFibDiscrNum (k : ℕ) : ℤ :=
  kGenFibDiscrRawNum k / ((k : ℤ) - 1) ^ 2

/-- Unfolding lemma for `PaperLib.Int.kGenFibDiscrNum`. -/
theorem kGenFibDiscrNum_def (k : ℕ) :
    kGenFibDiscrNum k = kGenFibDiscrRawNum k / ((k : ℤ) - 1) ^ 2 := rfl

/-- Clearing the denominator `(k - 1) ^ 2` in `PaperLib.Int.kGenFibDiscrNum k` for `2 ≤ k`. -/
theorem mul_kGenFibDiscrNum_eq {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℤ) - 1) ^ 2 * kGenFibDiscrNum k = kGenFibDiscrRawNum k :=
  _root_.Int.mul_ediv_cancel' (sub_one_sq_dvd_kGenFibDiscrRawNum hk)

/-- Positivity `0 < PaperLib.Int.kGenFibDiscrNum k` for all `2 ≤ k`. -/
theorem kGenFibDiscrNum_pos {k : ℕ} (hk : 2 ≤ k) : 0 < kGenFibDiscrNum k := by
  have hmul : 0 < ((k : ℤ) - 1) ^ 2 * kGenFibDiscrNum k := by
    rw [mul_kGenFibDiscrNum_eq hk]
    exact kGenFibDiscrRawNum_pos hk
  have hsq : 0 < ((k : ℤ) - 1) ^ 2 := sq_pos_of_pos (by omega)
  exact pos_of_mul_pos_right hmul hsq.le

/-- Exact value `PaperLib.Int.kGenFibDiscrNum 2 = 5`. -/
@[simp]
theorem kGenFibDiscrNum_two : kGenFibDiscrNum 2 = 5 := by
  norm_num [kGenFibDiscrNum, kGenFibDiscrRawNum]

/-- Exact value `PaperLib.Int.kGenFibDiscrNum 3 = 44`. -/
@[simp]
theorem kGenFibDiscrNum_three : kGenFibDiscrNum 3 = 44 := by
  norm_num [kGenFibDiscrNum, kGenFibDiscrRawNum]

end PaperLib.Int

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Exact signed discriminant formula
`(kGenFibCharPoly k).discr = (-1) ^ (k * (k + 1) / 2 - 1) * PaperLib.Int.kGenFibDiscrNum k`
for all `2 ≤ k`. -/
theorem discr_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    (kGenFibCharPoly k).discr =
      (-1) ^ (k * (k + 1) / 2 - 1) * PaperLib.Int.kGenFibDiscrNum k := by
  have hsq_ne : ((k : ℤ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  apply mul_left_cancel₀ hsq_ne
  rw [sq_mul_discr_kGenFibCharPoly (by omega), ← PaperLib.Int.mul_kGenFibDiscrNum_eq hk]
  ring

/-- Absolute discriminant `|(kGenFibCharPoly k).discr| = PaperLib.Int.kGenFibDiscrNum k` for all
`2 ≤ k`. -/
theorem abs_discr_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    |(kGenFibCharPoly k).discr| = PaperLib.Int.kGenFibDiscrNum k := by
  rw [discr_kGenFibCharPoly hk, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (PaperLib.Int.kGenFibDiscrNum_pos hk)]

/-- Exact discriminant `(kGenFibCharPoly 2).discr = 5`. -/
@[simp]
theorem discr_kGenFibCharPoly_two : (kGenFibCharPoly 2).discr = 5 := by
  rw [discr_kGenFibCharPoly le_rfl, PaperLib.Int.kGenFibDiscrNum_two]
  norm_num

/-- Exact discriminant `(kGenFibCharPoly 3).discr = -44`. -/
@[simp]
theorem discr_kGenFibCharPoly_three : (kGenFibCharPoly 3).discr = -44 := by
  rw [discr_kGenFibCharPoly (by decide), PaperLib.Int.kGenFibDiscrNum_three]
  norm_num

/-- Discriminant of `PaperLib.Polynomial.kGenFibCharPoly k` after base change along
`f : ℤ →+* R`. -/
theorem discr_kGenFibCharPoly_map {R : Type*} [CommRing R] (f : ℤ →+* R) {k : ℕ} (hk : 2 ≤ k) :
    ((kGenFibCharPoly k).map f).discr =
      (-1) ^ (k * (k + 1) / 2 - 1) * (PaperLib.Int.kGenFibDiscrNum k : R) := by
  rw [(monic_kGenFibCharPoly k).discr_map f, discr_kGenFibCharPoly hk, map_mul, map_pow, map_neg,
    map_one, eq_intCast f (PaperLib.Int.kGenFibDiscrNum k)]

/-- Nonvanishing `(kGenFibCharPoly k).discr ≠ 0` for all `2 ≤ k`. -/
theorem discr_kGenFibCharPoly_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    (kGenFibCharPoly k).discr ≠ 0 := by
  rw [discr_kGenFibCharPoly hk]
  exact mul_ne_zero (pow_ne_zero _ (by omega)) (PaperLib.Int.kGenFibDiscrNum_pos hk).ne'

/-- `PaperLib.Polynomial.kGenFibCharPoly k` is squarefree over `ℤ` for all `2 ≤ k`. -/
theorem squarefree_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    Squarefree (kGenFibCharPoly k) :=
  (monic_kGenFibCharPoly k).squarefree_of_discr_ne_zero (discr_kGenFibCharPoly_ne_zero hk)

/-- `PaperLib.Polynomial.kGenFibCharPoly k` is separable over `ℚ` for all `2 ≤ k`. -/
theorem separable_map_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    ((kGenFibCharPoly k).map (_root_.Int.castRingHom ℚ)).Separable :=
  ((monic_kGenFibCharPoly k).discr_ne_zero_iff_separable_map ℚ).mp
    (discr_kGenFibCharPoly_ne_zero hk)

end PaperLib.Polynomial

namespace PaperLib.Nat

/-- Natural-number absolute discriminant $\Delta_k = |(g_k).\mathrm{discr}| \in \mathbb{N}$ of
`PaperLib.Polynomial.kGenFibCharPoly k`. -/
@[expose]
def kGenFibDiscrNum (k : ℕ) : ℕ :=
  (PaperLib.Int.kGenFibDiscrNum k).natAbs

/-- Unfolding lemma for `PaperLib.Nat.kGenFibDiscrNum`. -/
theorem kGenFibDiscrNum_def (k : ℕ) :
    kGenFibDiscrNum k = (PaperLib.Int.kGenFibDiscrNum k).natAbs := rfl

/-- Integer cast `(PaperLib.Nat.kGenFibDiscrNum k : ℤ) = PaperLib.Int.kGenFibDiscrNum k` for
`2 ≤ k`. -/
@[simp]
theorem cast_kGenFibDiscrNum {k : ℕ} (hk : 2 ≤ k) :
    (kGenFibDiscrNum k : ℤ) = PaperLib.Int.kGenFibDiscrNum k := by
  rw [kGenFibDiscrNum, _root_.Int.natAbs_of_nonneg (PaperLib.Int.kGenFibDiscrNum_pos hk).le]

/-- Positivity `0 < PaperLib.Nat.kGenFibDiscrNum k` for all `2 ≤ k`. -/
theorem kGenFibDiscrNum_pos {k : ℕ} (hk : 2 ≤ k) : 0 < kGenFibDiscrNum k := by
  rw [kGenFibDiscrNum, _root_.Int.natAbs_pos]
  exact (PaperLib.Int.kGenFibDiscrNum_pos hk).ne'

/-- Natural-number denominator clearing `(k - 1) ^ 2 * kGenFibDiscrNum k` for `2 ≤ k`. -/
theorem mul_kGenFibDiscrNum_eq {k : ℕ} (hk : 2 ≤ k) :
    (k - 1) ^ 2 * kGenFibDiscrNum k = 2 ^ (k + 1) * k ^ k - (k + 1) ^ (k + 1) := by
  apply _root_.Nat.cast_injective (R := ℤ)
  have hraw : (k + 1) ^ (k + 1) ≤ 2 ^ (k + 1) * k ^ k := by
    have hpos : (0 : ℤ) < PaperLib.Int.kGenFibDiscrRawNum k :=
      PaperLib.Int.kGenFibDiscrRawNum_pos hk
    rw [PaperLib.Int.kGenFibDiscrRawNum] at hpos
    exact_mod_cast (by linarith : ((k + 1) ^ (k + 1) : ℤ) ≤ 2 ^ (k + 1) * (k : ℤ) ^ k)
  have hk1 : 1 ≤ k := by omega
  rw [_root_.Nat.cast_mul, _root_.Nat.cast_pow, _root_.Nat.cast_sub hk1, _root_.Nat.cast_one,
    cast_kGenFibDiscrNum hk, PaperLib.Int.mul_kGenFibDiscrNum_eq hk, _root_.Nat.cast_sub hraw,
    PaperLib.Int.kGenFibDiscrRawNum_def]
  push_cast
  rfl

/-- Explicit natural-number division formula
`PaperLib.Nat.kGenFibDiscrNum k = (2 ^ (k + 1) * k ^ k - (k + 1) ^ (k + 1)) / (k - 1) ^ 2`
for `2 ≤ k`. -/
theorem kGenFibDiscrNum_eq_div {k : ℕ} (hk : 2 ≤ k) :
    kGenFibDiscrNum k = (2 ^ (k + 1) * k ^ k - (k + 1) ^ (k + 1)) / (k - 1) ^ 2 := by
  have hpos : 0 < (k - 1) ^ 2 := _root_.Nat.pow_pos (by omega)
  exact _root_.Nat.eq_div_of_mul_eq_right hpos.ne' (mul_kGenFibDiscrNum_eq hk)

/-- Exact value `PaperLib.Nat.kGenFibDiscrNum 2 = 5`. -/
@[simp]
theorem kGenFibDiscrNum_two : kGenFibDiscrNum 2 = 5 := by
  simp [kGenFibDiscrNum]

/-- Exact value `PaperLib.Nat.kGenFibDiscrNum 3 = 44`. -/
@[simp]
theorem kGenFibDiscrNum_three : kGenFibDiscrNum 3 = 44 := by
  simp [kGenFibDiscrNum]

end PaperLib.Nat

/-! ### $2$-adic valuation of $\Delta_k$ -/

namespace PaperLib.Int

private lemma padicValInt_pow (p : ℕ) [Fact p.Prime] (a : ℤ) (n : ℕ) :
    padicValInt p (a ^ n) = n * padicValInt p a := by
  simp only [padicValInt, _root_.Int.natAbs_pow, _root_.Nat.multiplicity_pow]

private lemma padicValInt_two_pow (n : ℕ) : padicValInt 2 ((2 : ℤ) ^ n) = n := by
  have : Fact (_root_.Nat.Prime 2) := ⟨_root_.Nat.prime_two⟩
  rw [show (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) by push_cast; rfl, padicValInt.of_nat,
    _root_.Nat.multiplicity_prime_pow]

private lemma padicValInt_two_of_odd {a : ℤ} (ha : Odd a) : padicValInt 2 a = 0 := by
  rw [padicValInt.eq_zero_iff]
  right; right
  rintro ⟨t, ht⟩
  obtain ⟨s, hs⟩ := ha
  omega

private lemma padicValInt_eq_of_dvd_of_not_dvd {p n : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : a ≠ 0) (hd : (p : ℤ) ^ n ∣ a) (hnd : ¬ (p : ℤ) ^ (n + 1) ∣ a) :
    padicValInt p a = n := by
  have hle : n ≤ padicValInt p a := by
    simpa [ha] using (padicValInt_dvd_iff n a).mp hd
  have hlt : ¬ n + 1 ≤ padicValInt p a := by
    intro hle1
    exact hnd ((padicValInt_dvd_iff (n + 1) a).mpr (Or.inr hle1))
  omega

private lemma pow_self_modEq {k v : ℕ} {u : ℤ} (hv : 2 ≤ v) (hk : 1 ≤ k)
    (hku : (k : ℤ) = 1 + (2 : ℤ) ^ v * u) :
    (k : ℤ) ^ k ≡ 1 + (2 : ℤ) ^ v * u [ZMOD (2 : ℤ) ^ (2 * v - 1)] := by
  obtain ⟨m, hm⟩ := _root_.Nat.exists_eq_add_of_le' hk
  have hk_eq : k + 1 = m + 2 := by omega
  rw [show (k : ℤ) ^ k = ((2 : ℤ) ^ v * u + 1) ^ k by rw [hku, add_comm], add_pow]
  simp only [one_pow, mul_one]
  rw [hk_eq, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : ((2 : ℤ) ^ v * u) ^ 0 * (k.choose 0 : ℤ) = 1 := by simp
  have h1 : ((2 : ℤ) ^ v * u) ^ (0 + 1) * (k.choose (0 + 1) : ℤ) ≡ (2 : ℤ) ^ v * u
      [ZMOD (2 : ℤ) ^ (2 * v - 1)] := by
    rw [zero_add, pow_one, _root_.Nat.choose_one_right, hku, mul_add, mul_one]
    rw [_root_.Int.modEq_iff_dvd]
    have heq : (2 : ℤ) ^ v * u - ((2 : ℤ) ^ v * u + (2 : ℤ) ^ v * u * ((2 : ℤ) ^ v * u)) =
        -(2 : ℤ) ^ (2 * v) * u ^ 2 := by
      rw [two_mul, pow_add]; ring
    rw [heq]
    exact (dvd_neg.mpr (pow_dvd_pow (2 : ℤ) (by omega))).mul_right _
  have htail : ∑ j ∈ Finset.range m,
      ((2 : ℤ) ^ v * u) ^ (j + 1 + 1) * (k.choose (j + 1 + 1) : ℤ) ≡
      0 [ZMOD (2 : ℤ) ^ (2 * v - 1)] := by
    rw [_root_.Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun j _ ↦ ?_
    rw [mul_pow, ← pow_mul]
    have hexp : 2 * v - 1 ≤ v * (j + 1 + 1) := by
      have h2v : 2 * v ≤ v * (j + 1 + 1) := by nlinarith
      omega
    exact ((pow_dvd_pow (2 : ℤ) hexp).mul_right _).mul_right _
  rw [h0]
  calc
    ∑ j ∈ Finset.range m, ((2 : ℤ) ^ v * u) ^ (j + 1 + 1) * (k.choose (j + 1 + 1) : ℤ) +
        ((2 : ℤ) ^ v * u) ^ (0 + 1) * (k.choose (0 + 1) : ℤ) + 1
        ≡ 0 + (2 : ℤ) ^ v * u + 1 [ZMOD (2 : ℤ) ^ (2 * v - 1)] := (htail.add h1).add_right 1
    _ = 1 + (2 : ℤ) ^ v * u := by ring

private lemma pow_half_succ_modEq {k h v : ℕ} {u : ℤ} (hv : 2 ≤ v) (hk : 1 ≤ k)
    (hodd_k : Odd k) (hodd_u : Odd u)
    (hku : (k : ℤ) = 1 + (2 : ℤ) ^ v * u)
    (hhu : (h : ℤ) = 1 + (2 : ℤ) ^ (v - 1) * u)
    (h2h : k + 1 = 2 * h) :
    (h : ℤ) ^ (k + 1) ≡ 1 + (2 : ℤ) ^ v * u + (2 : ℤ) ^ (2 * v - 2)
      [ZMOD (2 : ℤ) ^ (2 * v - 1)] := by
  obtain ⟨m, hm⟩ := _root_.Nat.exists_eq_add_of_le' hk
  have hk2_eq : k + 1 + 1 = m + 3 := by omega
  rw [show (h : ℤ) ^ (k + 1) = ((2 : ℤ) ^ (v - 1) * u + 1) ^ (k + 1) by rw [hhu, add_comm],
    add_pow]
  simp only [one_pow, mul_one]
  rw [hk2_eq, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : ((2 : ℤ) ^ (v - 1) * u) ^ 0 * ((k + 1).choose 0 : ℤ) = 1 := by simp
  have h1 : ((2 : ℤ) ^ (v - 1) * u) ^ (0 + 1) * ((k + 1).choose (0 + 1) : ℤ) ≡
      (2 : ℤ) ^ v * u [ZMOD (2 : ℤ) ^ (2 * v - 1)] := by
    rw [zero_add, pow_one, _root_.Nat.choose_one_right, _root_.Nat.cast_add, _root_.Nat.cast_one,
      hku]
    have h2v : 2 * (2 : ℤ) ^ (v - 1) = (2 : ℤ) ^ v := by
      rw [← pow_succ', _root_.Nat.sub_add_cancel (by omega)]
    have h2vv : (2 : ℤ) ^ (v - 1) * (2 : ℤ) ^ v = (2 : ℤ) ^ (2 * v - 1) := by
      rw [← pow_add, show v - 1 + v = 2 * v - 1 by omega]
    have hexp : ((2 : ℤ) ^ (v - 1) * u) * (1 + (2 : ℤ) ^ v * u + 1) =
        (2 : ℤ) ^ v * u + (2 : ℤ) ^ (2 * v - 1) * u ^ 2 := by
      calc
        ((2 : ℤ) ^ (v - 1) * u) * (1 + (2 : ℤ) ^ v * u + 1)
            = (2 * (2 : ℤ) ^ (v - 1)) * u + ((2 : ℤ) ^ (v - 1) * (2 : ℤ) ^ v) * u ^ 2 := by ring
        _ = (2 : ℤ) ^ v * u + (2 : ℤ) ^ (2 * v - 1) * u ^ 2 := by rw [h2v, h2vv]
    rw [hexp, _root_.Int.modEq_iff_dvd]
    exact ⟨-(u ^ 2), by ring⟩
  have h2 : ((2 : ℤ) ^ (v - 1) * u) ^ (0 + 1 + 1) * ((k + 1).choose (0 + 1 + 1) : ℤ) ≡
      (2 : ℤ) ^ (2 * v - 2) [ZMOD (2 : ℤ) ^ (2 * v - 1)] := by
    have hch : (k + 1).choose 2 = h * k := by
      rw [_root_.Nat.choose_two_right, _root_.Nat.add_sub_cancel, h2h, mul_assoc,
        _root_.Nat.mul_div_right _ two_pos]
    have hodd_h : Odd (h : ℤ) := by
      rw [hhu]
      have hd2 : (2 : ℤ) ∣ (2 : ℤ) ^ (v - 1) := by
        simpa using pow_dvd_pow (2 : ℤ) (show 1 ≤ v - 1 by omega)
      obtain ⟨t, ht⟩ := hd2
      exact ⟨t * u, by rw [ht]; ring⟩
    have hodd_kz : Odd (k : ℤ) := by
      obtain ⟨t, rfl⟩ := hodd_k
      exact ⟨t, by push_cast; ring⟩
    have hodd_prod : Odd (((k + 1).choose 2 : ℤ) * u ^ 2) := by
      rw [hch, _root_.Nat.cast_mul]
      exact (hodd_h.mul hodd_kz).mul (hodd_u.pow)
    obtain ⟨c, hc⟩ := hodd_prod
    rw [show 0 + 1 + 1 = 2 by rfl, mul_pow, ← pow_mul, show (v - 1) * 2 = 2 * v - 2 by omega]
    rw [_root_.Int.modEq_iff_dvd]
    have h2pow : (2 : ℤ) ^ (2 * v - 1) = 2 * (2 : ℤ) ^ (2 * v - 2) := by
      rw [← pow_succ', show 2 * v - 2 + 1 = 2 * v - 1 by omega]
    refine ⟨-c, ?_⟩
    calc
      (2 : ℤ) ^ (2 * v - 2) - (2 : ℤ) ^ (2 * v - 2) * u ^ 2 * ((k + 1).choose 2 : ℤ)
          = (2 : ℤ) ^ (2 * v - 2) * (1 - ((k + 1).choose 2 : ℤ) * u ^ 2) := by ring
      _ = (2 : ℤ) ^ (2 * v - 2) * (-(2 * c)) := by rw [hc]; ring
      _ = (2 * (2 : ℤ) ^ (2 * v - 2)) * (-c) := by ring
      _ = (2 : ℤ) ^ (2 * v - 1) * (-c) := by rw [h2pow]
  have htail : ∑ j ∈ Finset.range m,
      ((2 : ℤ) ^ (v - 1) * u) ^ (j + 1 + 1 + 1) * ((k + 1).choose (j + 1 + 1 + 1) : ℤ) ≡
      0 [ZMOD (2 : ℤ) ^ (2 * v - 1)] := by
    rw [_root_.Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun j _ ↦ ?_
    rw [mul_pow, ← pow_mul]
    have hexp : 2 * v - 1 ≤ (v - 1) * (j + 1 + 1 + 1) := by
      have h3 : (v - 1) * 3 ≤ (v - 1) * (j + 1 + 1 + 1) :=
        _root_.Nat.mul_le_mul_left (v - 1) (by omega)
      omega
    exact ((pow_dvd_pow (2 : ℤ) hexp).mul_right _).mul_right _
  rw [h0]
  calc
    ∑ j ∈ Finset.range m,
        ((2 : ℤ) ^ (v - 1) * u) ^ (j + 1 + 1 + 1) * ((k + 1).choose (j + 1 + 1 + 1) : ℤ) +
        ((2 : ℤ) ^ (v - 1) * u) ^ (0 + 1 + 1) * ((k + 1).choose (0 + 1 + 1) : ℤ) +
        ((2 : ℤ) ^ (v - 1) * u) ^ (0 + 1) * ((k + 1).choose (0 + 1) : ℤ) + 1
        ≡ 0 + (2 : ℤ) ^ (2 * v - 2) + (2 : ℤ) ^ v * u + 1 [ZMOD (2 : ℤ) ^ (2 * v - 1)] :=
          ((htail.add h2).add h1).add_right 1
    _ = 1 + (2 : ℤ) ^ v * u + (2 : ℤ) ^ (2 * v - 2) := by ring

/-- Exact $2$-adic valuation of $\Delta_k = \mathrm{PaperLib.Int.kGenFibDiscrNum}\ k$ for all
$k \ge 2$: $v_2(\Delta_k) = 0$ if $k$ is even and $v_2(\Delta_k) = k - 1$ if $k$ is odd. -/
theorem padicValInt_two_kGenFibDiscrNum {k : ℕ} (hk : 2 ≤ k) :
    padicValInt 2 (kGenFibDiscrNum k) = if Even k then 0 else k - 1 := by
  have : Fact (_root_.Nat.Prime 2) := ⟨_root_.Nat.prime_two⟩
  by_cases hev : Even k
  · rw [ite_eq_left hev]
    have hodd_add : Odd ((k : ℤ) + 1) := by
      obtain ⟨m, rfl⟩ := hev
      exact ⟨m, by push_cast; ring⟩
    have hodd_raw : Odd (kGenFibDiscrRawNum k) := by
      rw [kGenFibDiscrRawNum]
      have hev_pow : Even ((2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k) :=
        even_iff_two_dvd.mpr ((pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ k + 1)).mul_right _)
      exact hev_pow.sub_odd (hodd_add.pow)
    have hndvd_raw : ¬ (2 : ℤ) ∣ kGenFibDiscrRawNum k := by
      obtain ⟨t, ht⟩ := hodd_raw
      omega
    have hndvd : ¬ (2 : ℤ) ∣ kGenFibDiscrNum k := by
      intro hd
      apply hndvd_raw
      rw [← mul_kGenFibDiscrNum_eq hk]
      exact hd.mul_left _
    exact padicValInt.eq_zero_of_not_dvd hndvd
  · rw [ite_eq_right hev]
    have hodd_k : Odd k := _root_.Nat.not_even_iff_odd.mp hev
    obtain ⟨h, h2h⟩ : ∃ h : ℕ, k + 1 = 2 * h := by
      obtain ⟨t, rfl⟩ := hodd_k
      exact ⟨t + 1, by omega⟩
    have hfac : kGenFibDiscrRawNum k = (2 : ℤ) ^ (k + 1) * ((k : ℤ) ^ k - (h : ℤ) ^ (k + 1)) := by
      rw [kGenFibDiscrRawNum, show (k : ℤ) + 1 = 2 * (h : ℤ) by exact_mod_cast h2h, mul_pow]
      ring
    have hdiff_ne : (k : ℤ) ^ k - (h : ℤ) ^ (k + 1) ≠ 0 := by
      intro h0
      have hraw0 : kGenFibDiscrRawNum k = 0 := by rw [hfac, h0, mul_zero]
      exact (kGenFibDiscrRawNum_pos hk).ne' hraw0
    have hsub_ne : (k : ℤ) - 1 ≠ 0 := by omega
    have hdel_ne : kGenFibDiscrNum k ≠ 0 := (kGenFibDiscrNum_pos hk).ne'
    have hval_eq : 2 * padicValInt 2 ((k : ℤ) - 1) + padicValInt 2 (kGenFibDiscrNum k) =
        (k + 1) + padicValInt 2 ((k : ℤ) ^ k - (h : ℤ) ^ (k + 1)) := by
      have hmul_eq : ((k : ℤ) - 1) ^ 2 * kGenFibDiscrNum k =
          (2 : ℤ) ^ (k + 1) * ((k : ℤ) ^ k - (h : ℤ) ^ (k + 1)) := by
        rw [mul_kGenFibDiscrNum_eq hk, hfac]
      have hlhs := padicValInt.mul (p := 2) (pow_ne_zero 2 hsub_ne) hdel_ne
      have hrhs := padicValInt.mul (p := 2) (pow_ne_zero (k + 1) (by decide : (2 : ℤ) ≠ 0))
        hdiff_ne
      rw [hmul_eq, padicValInt_pow 2 ((k : ℤ) - 1) 2] at hlhs
      rw [padicValInt_two_pow (k + 1)] at hrhs
      omega
    set v : ℕ := padicValInt 2 ((k : ℤ) - 1)
    have hv_ge : 1 ≤ v := by
      have hd2 : (2 : ℤ) ∣ (k : ℤ) - 1 := by
        obtain ⟨t, rfl⟩ := hodd_k
        exact ⟨t, by push_cast; ring⟩
      simpa [v, hsub_ne] using
        (padicValInt_dvd_iff (p := 2) 1 ((k : ℤ) - 1)).mp (by simpa using hd2)
    obtain ⟨u, hu⟩ := padicValInt_dvd (p := 2) ((k : ℤ) - 1)
    change (k : ℤ) - 1 = (2 : ℤ) ^ v * u at hu
    have hku : (k : ℤ) = 1 + (2 : ℤ) ^ v * u := by linarith
    have hndvd_u : ¬ (2 : ℤ) ∣ u := by
      intro hd
      obtain ⟨w, rfl⟩ := hd
      have hd1 : (2 : ℤ) ^ (v + 1) ∣ (k : ℤ) - 1 := ⟨w, by rw [hu, pow_succ']; ring⟩
      have hle : v + 1 ≤ v := by
        simpa [v, hsub_ne] using (padicValInt_dvd_iff (p := 2) (v + 1) _).mp hd1
      omega
    have hodd_u : Odd u := _root_.Int.not_even_iff_odd.mp (fun h ↦ hndvd_u (even_iff_two_dvd.mp h))
    have hhu : (h : ℤ) = 1 + (2 : ℤ) ^ (v - 1) * u := by
      have : 2 * (h : ℤ) = (k : ℤ) + 1 := by exact_mod_cast h2h.symm
      have h2v : (2 : ℤ) ^ v = 2 * (2 : ℤ) ^ (v - 1) := by
        rw [← pow_succ', _root_.Nat.sub_add_cancel hv_ge]
      have hku2 := hku
      rw [h2v, mul_assoc] at hku2
      linarith
    rcases eq_or_lt_of_le hv_ge with hv1 | hv2
    · rw [← hv1] at hhu
      have hev_h : Even (h : ℤ) := by
        rw [hhu, pow_zero, one_mul]
        obtain ⟨t, rfl⟩ := hodd_u
        exact ⟨t + 1, by ring⟩
      have hodd_kz : Odd (k : ℤ) := by
        obtain ⟨t, rfl⟩ := hodd_k
        exact ⟨t, by push_cast; ring⟩
      have hev_hp : Even ((h : ℤ) ^ (k + 1)) := hev_h.pow_of_ne_zero (_root_.Nat.succ_ne_zero k)
      have hodd_diff : Odd ((k : ℤ) ^ k - (h : ℤ) ^ (k + 1)) :=
        (hodd_kz.pow).sub_even hev_hp
      have hv_diff : padicValInt 2 ((k : ℤ) ^ k - (h : ℤ) ^ (k + 1)) = 0 :=
        padicValInt_two_of_odd hodd_diff
      rw [← hv1, hv_diff] at hval_eq
      omega
    · have hk_mod := pow_self_modEq hv2 (by omega : 1 ≤ k) hku
      have hh_mod := pow_half_succ_modEq hv2 (by omega : 1 ≤ k) hodd_k hodd_u hku hhu h2h
      have hsub_mod : (k : ℤ) ^ k - (h : ℤ) ^ (k + 1) ≡ -(2 : ℤ) ^ (2 * v - 2)
          [ZMOD (2 : ℤ) ^ (2 * v - 1)] := by
        have hsub := hk_mod.sub hh_mod
        simpa [show (1 + (2 : ℤ) ^ v * u) - (1 + (2 : ℤ) ^ v * u + (2 : ℤ) ^ (2 * v - 2)) =
            -(2 : ℤ) ^ (2 * v - 2) by ring] using hsub
      rw [_root_.Int.modEq_iff_dvd] at hsub_mod
      have hdvd_diff : (2 : ℤ) ^ (2 * v - 2) ∣ (k : ℤ) ^ k - (h : ℤ) ^ (k + 1) := by
        have hstep : (2 : ℤ) ^ (2 * v - 2) ∣ (2 : ℤ) ^ (2 * v - 1) :=
          pow_dvd_pow (2 : ℤ) (by omega)
        have hd1 := dvd_trans hstep hsub_mod
        have hd2 : (2 : ℤ) ^ (2 * v - 2) ∣ -(2 : ℤ) ^ (2 * v - 2) := dvd_neg.mpr dvd_rfl
        have hsum := dvd_sub hd2 hd1
        simpa [sub_sub_cancel] using hsum
      have hndvd_diff : ¬ (2 : ℤ) ^ (2 * v - 1) ∣ (k : ℤ) ^ k - (h : ℤ) ^ (k + 1) := by
        intro hd
        have hbad : (2 : ℤ) ^ (2 * v - 1) ∣ -(2 : ℤ) ^ (2 * v - 2) := by
          simpa using dvd_add hsub_mod hd
        rw [dvd_neg] at hbad
        have hle : (2 : ℤ) ^ (2 * v - 1) ≤ (2 : ℤ) ^ (2 * v - 2) :=
          _root_.Int.le_of_dvd (by positivity) hbad
        have hlt : (2 : ℤ) ^ (2 * v - 2) < (2 : ℤ) ^ (2 * v - 1) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        omega
      have hv_diff : padicValInt 2 ((k : ℤ) ^ k - (h : ℤ) ^ (k + 1)) = 2 * v - 2 := by
        refine padicValInt_eq_of_dvd_of_not_dvd hdiff_ne hdvd_diff ?_
        rwa [show 2 * v - 2 + 1 = 2 * v - 1 by omega]
      rw [hv_diff] at hval_eq
      omega

end PaperLib.Int

namespace PaperLib.Nat

/-- Natural-number multiplicity of `2` in `PaperLib.Nat.kGenFibDiscrNum k` for all `2 ≤ k`:
`multiplicity 2 (kGenFibDiscrNum k) = if Even k then 0 else k - 1`. -/
theorem multiplicity_two_kGenFibDiscrNum {k : ℕ} (hk : 2 ≤ k) :
    multiplicity 2 (kGenFibDiscrNum k) = if Even k then 0 else k - 1 :=
  PaperLib.Int.padicValInt_two_kGenFibDiscrNum hk

end PaperLib.Nat

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Exact $2$-adic valuation of `(kGenFibCharPoly k).discr` for all `2 ≤ k`:
`padicValInt 2 (kGenFibCharPoly k).discr = if Even k then 0 else k - 1`. -/
theorem padicValInt_two_discr_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    padicValInt 2 (kGenFibCharPoly k).discr = if Even k then 0 else k - 1 := by
  rw [discr_kGenFibCharPoly hk]
  rcases neg_one_pow_eq_or ℤ (k * (k + 1) / 2 - 1) with h | h <;> rw [h]
  · simp [PaperLib.Int.padicValInt_two_kGenFibDiscrNum hk]
  · simp only [neg_one_mul]
    rw [show padicValInt 2 (-PaperLib.Int.kGenFibDiscrNum k) =
        padicValInt 2 (PaperLib.Int.kGenFibDiscrNum k) by simp [padicValInt],
      PaperLib.Int.padicValInt_two_kGenFibDiscrNum hk]

end PaperLib.Polynomial
