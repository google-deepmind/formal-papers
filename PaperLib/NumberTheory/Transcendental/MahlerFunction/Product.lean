module

public import PaperLib.NumberTheory.Transcendental.MahlerFunction.Basic
public import PaperLib.RingTheory.PowerSeries.UltrametricProduct
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# Formal Mahler Infinite Products and Unit-Disc Analytic Evaluation

For a base `q ≥ 2` and a polynomial `P(X) ∈ R[X]`, this module constructs the formal Mahler
infinite product
$$\prod_{j=0}^{\infty} \bigl(1 + (P - P(0))(X^{q^j})\bigr) \in R[\![X]\!],$$
establishes its formal Mahler functional equation `F(X) = P(X) F(X^q)`, Mahler degree `1`,
Mahler eigenvalue `P(1)` (over `ℤ`), finite-product truncation stabilization on `[0, q^k)`, and
base-`q` digit-product coefficient formula when `P(0) = 1` and `deg P < q`.

Over `ℝ[X]` and `ℂ[X]`, we define the real and complex analytic evaluations
`PowerSeries.evalMahlerProd` and `PowerSeries.evalMahlerProdComplex` and prove absolute convergence
of both `∑_{j ≥ 0} ‖P(z^{q^j}) - 1‖` and `∑_{n ≥ 0} ‖c_n‖ ‖z‖^n`, infinite-product convergence
and identification `∑ c_n z^n = ∏_{j ≥ 0} P(z^{q^j})` on `(-1, 1)` and `{z ∈ ℂ : ‖z‖ < 1}`, the
analytic functional equations, and continuity on the open unit disc.

## Main declarations

* `PowerSeries.mahlerProd`, `PowerSeries.mahlerProd_def`,
  `PowerSeries.hasCofiniteOrderTendsto_mahlerProdFactor`, `PowerSeries.constantCoeff_mahlerProd`,
  `PowerSeries.isUnit_mahlerProd`, `PowerSeries.mahlerProd_ne_zero`, `PowerSeries.map_mahlerProd`,
  `PowerSeries.coeff_mahlerProd_map`: formal Mahler infinite product in `R⟦X⟧` and its basic
  algebraic API.
* `PowerSeries.mahlerProd_eq_mul_expand`, `PowerSeries.mahlerProd_eq_mul_mahlerShift`,
  `PowerSeries.isMahlerOfDeg_one_mahlerProd`, `PowerSeries.mahlerDegree_mahlerProd`,
  `PowerSeries.mahlerEigenvalue_mahlerProd`, `PowerSeries.coeff_mahlerProd_eq_coeff_prod`,
  `PowerSeries.sum_range_coeff_mahlerProd_eq_prod`,
  `PowerSeries.sum_range_coeff_mahlerProd_eq_prod_of_natDegree_lt`,
  `PowerSeries.coeff_mahlerProd_eq_mul_div_mod`,
  `PowerSeries.coeff_mahlerProd_eq_prod_div_mod`,
  `PowerSeries.coeff_mahlerProd_sum_pow`: formal functional equation `F(X) = P(X) F(X^q)`,
  degree-one `q`-Mahler degree and eigenvalue `P.eval 1`, `q^k`-truncation stabilization, and
  base-`q` digit-product formulas.
* `PowerSeries.evalMahlerProd`, `PowerSeries.evalMahlerProdComplex`,
  `PowerSeries.evalMahlerProdComplex_ofReal`, `PowerSeries.summable_abs_coeff_mahlerProd_mul_pow`,
  `PowerSeries.summable_coeff_mahlerProd_mul_pow`,
  `PowerSeries.summable_norm_coeff_mahlerProd_mul_pow_complex`,
  `PowerSeries.summable_coeff_mahlerProd_mul_pow_complex`,
  `PowerSeries.summable_abs_eval_mahlerProd_sub_one`,
  `PowerSeries.summable_norm_eval_mahlerProdComplex_sub_one`,
  `PowerSeries.multipliable_eval_mahlerProd`, `PowerSeries.multipliable_eval_mahlerProdComplex`,
  `PowerSeries.tendsto_prod_eval_mahlerProd`, `PowerSeries.tendsto_prod_eval_mahlerProdComplex`,
  `PowerSeries.evalMahlerProd_eq_tprod`, `PowerSeries.evalMahlerProdComplex_eq_tprod`,
  `PowerSeries.evalMahlerProd_eq_eval_mul`, `PowerSeries.evalMahlerProdComplex_eq_eval_mul`,
  `PowerSeries.evalMahlerProd_eq_prod_mul`, `PowerSeries.evalMahlerProdComplex_eq_prod_mul`,
  `PowerSeries.continuousOn_evalMahlerProd`,
  `PowerSeries.continuousOn_evalMahlerProdComplex`: analytic convergence, infinite-product
  evaluation, and continuity for `P : ℝ[X]` on `(-1, 1)` and `P : ℂ[X]` on `‖z‖ < 1`.

## References

* Michael Coons, James Evans, *A sequential view of self--similar measures, or, What the ghosts
  of Mahler and Cantor can teach us about dimension*, arXiv:2011.10722 (2020) (source licensed
  under CC BY 4.0).
-/

public section

namespace PowerSeries

open Filter Finset
open scoped Polynomial Topology

/-! ### 1. Formal Mahler infinite products -/

section FormalProduct

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The formal Mahler infinite product
`∏_{j ≥ 0} (1 + (P - P(0))(X ^ (q ^ j)))` in `R⟦X⟧` associated to a base `q` and a polynomial
`P : R[X]`. When `P.eval 0 = 1` and `2 ≤ q`, the `j`-th factor equals `P(X ^ (q ^ j))`. -/
noncomputable def mahlerProd (q : ℕ) [NeZero q] (P : R[X]) : R⟦X⟧ :=
  infProdOneAdd (fun j : ℕ ↦
    ((P - Polynomial.C (P.eval 0) : R[X]) : R⟦X⟧).expand (q ^ j)
      (pow_ne_zero j (NeZero.ne q)))

/-- Unfolding formula for `PowerSeries.mahlerProd` in terms of `PowerSeries.infProdOneAdd`. -/
theorem mahlerProd_def (q : ℕ) [NeZero q] (P : R[X]) :
    mahlerProd q P =
      infProdOneAdd (fun j : ℕ ↦
        ((P - Polynomial.C (P.eval 0) : R[X]) : R⟦X⟧).expand (q ^ j)
          (pow_ne_zero j (NeZero.ne q))) := by
  rfl

private theorem constantCoeff_sub_C_eval_zero (P : R[X]) :
    constantCoeff ((P - Polynomial.C (P.eval 0) : R[X]) : R⟦X⟧) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_sub,
    Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero, sub_self]

private theorem q_pow_le_of_coeff_factor_ne_zero (q : ℕ) [NeZero q] (P : R[X]) {j m : ℕ}
    (hne : coeff m (((P - Polynomial.C (P.eval 0) : R[X]) : R⟦X⟧).expand (q ^ j)
      (pow_ne_zero j (NeZero.ne q))) ≠ 0) :
    q ^ j ≤ m := by
  rw [coeff_expand] at hne
  split_ifs at hne with hdvd
  · rcases eq_or_ne m 0 with rfl | hm0
    · rw [Nat.zero_div, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_sub_C_eval_zero] at hne
      exact absurd rfl hne
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  · exact absurd rfl hne

/-- When `2 ≤ q`, the factor family `j ↦ (P - P(0))(X ^ (q ^ j))` satisfies cofinite high-order
vanishing (`HasCofiniteOrderTendsto`), since every nonzero term of the `j`-th factor has degree at
least `q ^ j > j`. -/
theorem hasCofiniteOrderTendsto_mahlerProdFactor {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : R[X]) :
    HasCofiniteOrderTendsto (fun j : ℕ ↦
      ((P - Polynomial.C (P.eval 0) : R[X]) : R⟦X⟧).expand (q ^ j)
        (pow_ne_zero j (NeZero.ne q))) := by
  rw [hasCofiniteOrderTendsto_def]
  intro n
  refine (Finset.finite_toSet (Finset.range n)).subset fun j ⟨m, hm, hne⟩ ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_range]
  have hpow : q ^ j ≤ m := q_pow_le_of_coeff_factor_ne_zero q P hne
  have hj : j < q ^ j := lt_of_lt_of_le j.lt_two_pow_self (Nat.pow_le_pow_left hq j)
  exact lt_of_lt_of_le hj (hpow.trans hm)

/-- When `2 ≤ q`, the constant coefficient of `mahlerProd q P` is `1`. -/
@[simp, grind =]
theorem constantCoeff_mahlerProd {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : R[X]) :
    constantCoeff (mahlerProd q P) = 1 := by
  rw [mahlerProd_def]
  refine constantCoeff_infProdOneAdd_eq_one (hasCofiniteOrderTendsto_mahlerProdFactor hq P)
    fun j ↦ ?_
  rw [constantCoeff_expand, constantCoeff_sub_C_eval_zero]

/-- When `2 ≤ q`, `mahlerProd q P` is a unit in `R⟦X⟧`. -/
theorem isUnit_mahlerProd {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : R[X]) :
    IsUnit (mahlerProd q P) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_mahlerProd hq]
  exact isUnit_one

/-- Over a nontrivial commutative ring, `mahlerProd q P` is nonzero whenever `2 ≤ q`. -/
theorem mahlerProd_ne_zero [Nontrivial R] {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : R[X]) :
    mahlerProd q P ≠ 0 := by
  intro h
  have h1 : constantCoeff (mahlerProd q P) = 0 := by rw [h, map_zero]
  rw [constantCoeff_mahlerProd hq] at h1
  exact one_ne_zero h1

/-- Ring homomorphisms commute with `mahlerProd` whenever `2 ≤ q`. -/
theorem map_mahlerProd (f : R →+* S) {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : R[X]) :
    PowerSeries.map f (mahlerProd q P) = mahlerProd q (P.map f) := by
  rw [mahlerProd_def, mahlerProd_def,
    map_infProdOneAdd f (hasCofiniteOrderTendsto_mahlerProdFactor hq P)]
  refine infProdOneAdd_congr fun j ↦ ?_
  rw [map_expand]
  congr 1
  ext n
  simp [Polynomial.coeff_coe, ← Polynomial.coeff_zero_eq_eval_zero]

/-- Coefficients of `mahlerProd q (P.map f)` are the images of coefficients of `mahlerProd q P`. -/
theorem coeff_mahlerProd_map (f : R →+* S) {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : R[X]) (n : ℕ) :
    (mahlerProd q (P.map f)).coeff n = f ((mahlerProd q P).coeff n) := by
  rw [← map_mahlerProd f hq P, coeff_map]

end FormalProduct

/-! ### 2. Formal functional equation, truncation stabilization, and digit products -/

section FunctionalEquation

variable {R : Type*} [CommRing R]

private theorem coe_comp_X_pow_eq_expand (p : ℕ) (hp : p ≠ 0) (P : R[X]) :
    ((P.comp (Polynomial.X ^ p) : R[X]) : R⟦X⟧) = (P : R⟦X⟧).expand p hp := by
  ext n
  rw [Polynomial.coeff_coe, ← Polynomial.expand_eq_comp_X_pow,
    Polynomial.coeff_expand (Nat.pos_of_ne_zero hp), coeff_expand, Polynomial.coeff_coe]

private theorem one_add_factor_eq_expand {P : R[X]} (hP0 : P.eval 0 = 1) (p : ℕ) (hp : p ≠ 0) :
    1 + ((P - Polynomial.C (P.eval 0) : R[X]) : R⟦X⟧).expand p hp =
      (P : R⟦X⟧).expand p hp := by
  have hsub : ((P - Polynomial.C (P.eval 0) : R[X]) : R⟦X⟧) = (P : R⟦X⟧) - 1 := by
    rw [hP0, Polynomial.C_1, Polynomial.coe_sub, Polynomial.coe_one]
  rw [hsub, map_sub, map_one, add_sub_cancel]

private theorem coeff_mahlerProd_eq_coeff_prod_expand {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {P : R[X]} (hP0 : P.eval 0 = 1) {k n : ℕ} (hn : n < q ^ k) :
    coeff n (mahlerProd q P) =
      coeff n (∏ j ∈ Finset.range k, (P : R⟦X⟧).expand (q ^ j) (pow_ne_zero j (NeZero.ne q))) := by
  rw [mahlerProd_def, coeff_infProdOneAdd_eq_coeff_prod
    (hasCofiniteOrderTendsto_mahlerProdFactor hq P) (s := Finset.range k)]
  · congr 1
    exact Finset.prod_congr rfl fun j _ ↦
      one_add_factor_eq_expand hP0 (q ^ j) (pow_ne_zero j (NeZero.ne q))
  · intro j ⟨m, hm, hne⟩
    rw [Finset.mem_range]
    have hpow : q ^ j < q ^ k :=
      lt_of_le_of_lt ((q_pow_le_of_coeff_factor_ne_zero q P hne).trans hm) hn
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < q)).mp hpow

/-- **Partial product coefficient stabilization.** When `2 ≤ q` and `P.eval 0 = 1`, for every
`k : ℕ` and every degree `n < q ^ k`, the `n`-th coefficient of `mahlerProd q P` coincides with
the `n`-th coefficient of the finite polynomial product `∏_{j < k} P(X ^ (q ^ j))`. -/
theorem coeff_mahlerProd_eq_coeff_prod {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : R[X]}
    (hP0 : P.eval 0 = 1) (k : ℕ) {n : ℕ} (hn : n < q ^ k) :
    (mahlerProd q P).coeff n =
      (∏ j ∈ Finset.range k, P.comp (Polynomial.X ^ (q ^ j))).coeff n := by
  rw [coeff_mahlerProd_eq_coeff_prod_expand hq hP0 hn, ← Polynomial.coeff_coe]
  congr 1
  have hcoe : ((∏ j ∈ Finset.range k, P.comp (Polynomial.X ^ (q ^ j)) : R[X]) : R⟦X⟧) =
      ∏ j ∈ Finset.range k, ((P.comp (Polynomial.X ^ (q ^ j)) : R[X]) : R⟦X⟧) := by
    change Polynomial.coeToPowerSeries.ringHom _ = _
    rw [map_prod]
    rfl
  rw [hcoe]
  exact Finset.prod_congr rfl fun j _ ↦
    (coe_comp_X_pow_eq_expand (q ^ j) (pow_ne_zero j (NeZero.ne q)) P).symm

/-- **Formal Mahler functional equation.** When `2 ≤ q` and `P.eval 0 = 1`, the formal Mahler
product satisfies `F(X) = P(X) * F(X ^ q)` in `R⟦X⟧`. -/
theorem mahlerProd_eq_mul_expand {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : R[X]}
    (hP0 : P.eval 0 = 1) :
    mahlerProd q P = (P : R⟦X⟧) * (mahlerProd q P).expand q (NeZero.ne q) := by
  ext n
  have hn1 : n < q ^ (n + 1) := by
    calc n < n + 1 := Nat.lt_succ_self n
      _ < 2 ^ (n + 1) := (n + 1).lt_two_pow_self
      _ ≤ q ^ (n + 1) := Nat.pow_le_pow_left hq (n + 1)
  rw [coeff_mahlerProd_eq_coeff_prod_expand hq hP0 hn1, Finset.prod_range_succ']
  have hzero : (P : R⟦X⟧).expand (q ^ 0) (pow_ne_zero 0 (NeZero.ne q)) = (P : R⟦X⟧) := by
    simpa only [pow_zero] using expand_one_apply (P : R⟦X⟧)
  have hshift :
      ∏ j ∈ Finset.range n, (P : R⟦X⟧).expand (q ^ (j + 1)) (pow_ne_zero (j + 1) (NeZero.ne q)) =
        (∏ j ∈ Finset.range n,
          (P : R⟦X⟧).expand (q ^ j) (pow_ne_zero j (NeZero.ne q))).expand q (NeZero.ne q) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hmul := PowerSeries.expand_mul q (NeZero.ne q) (q ^ j) (pow_ne_zero j (NeZero.ne q))
      (P : R⟦X⟧)
    simpa only [pow_succ'] using hmul
  rw [mul_comm, hzero, hshift, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp2 : p.2 ≤ n := (Finset.mem_antidiagonal.mp hp).symm ▸ Nat.le_add_left p.2 p.1
  congr 1
  rw [coeff_expand, coeff_expand]
  split_ifs with hdvd
  · have hdiv_lt : p.2 / q < q ^ n := by
      rcases eq_or_ne (p.2 / q) 0 with h0 | hne
      · rw [h0]
        exact Nat.one_le_pow n q (by omega)
      · have hlt_n : p.2 / q < n := by
          have hpos : 0 < p.2 / q := Nat.pos_of_ne_zero hne
          calc p.2 / q < 2 * (p.2 / q) := by omega
            _ ≤ q * (p.2 / q) := Nat.mul_le_mul_right _ hq
            _ = p.2 := Nat.mul_div_cancel' hdvd
            _ ≤ n := hp2
        exact lt_of_lt_of_le (hlt_n.trans n.lt_two_pow_self) (Nat.pow_le_pow_left hq n)
    exact (coeff_mahlerProd_eq_coeff_prod_expand hq hP0 hdiv_lt).symm
  · rfl

/-- **Formal Mahler shift equation.** When `2 ≤ q` and `P.eval 0 = 1`, `mahlerProd q P` satisfies
`mahlerProd q P = (P : R⟦X⟧) * mahlerShift q 1 (mahlerProd q P)`. -/
theorem mahlerProd_eq_mul_mahlerShift {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : R[X]}
    (hP0 : P.eval 0 = 1) :
    mahlerProd q P = (P : R⟦X⟧) * mahlerShift q 1 (mahlerProd q P) := by
  rw [mahlerShift_one]
  exact mahlerProd_eq_mul_expand hq hP0

/-- Over any nontrivial commutative ring `R`, when `2 ≤ q` and `P.eval 0 = 1`, `mahlerProd q P`
is `q`-Mahler of degree `1`. -/
theorem isMahlerOfDeg_one_mahlerProd [Nontrivial R] {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : R[X]}
    (hP0 : P.eval 0 = 1) :
    IsMahlerOfDeg q 1 (mahlerProd q P) := by
  have hP_ne : P ≠ 0 := fun h0 ↦ one_ne_zero (hP0.symm.trans (by simp [h0]))
  exact isMahlerOfDeg_one_of_eq_mul_mahlerShift q hP_ne (mahlerProd_eq_mul_mahlerShift hq hP0)

/-- Over any nontrivial commutative ring `R`, when `2 ≤ q` and `P.eval 0 = 1`, `mahlerProd q P`
has minimal Mahler degree `1`. -/
theorem mahlerDegree_mahlerProd [Nontrivial R] {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : R[X]}
    (hP0 : P.eval 0 = 1) :
    mahlerDegree q (mahlerProd q P) = 1 :=
  mahlerDegree_eq_one_of_isMahlerOfDeg_one (isMahlerOfDeg_one_mahlerProd hq hP0)

/-- For `2 ≤ q` and `P : ℤ[X]` with `P.eval 0 = 1`, the canonical degree-one Mahler eigenvalue of
`mahlerProd q P` equals `(P.eval 1 : ℚ)`. -/
theorem mahlerEigenvalue_mahlerProd {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℤ[X]}
    (hP0 : P.eval 0 = 1) :
    mahlerEigenvalue q (mahlerProd q P) = ((P.eval 1 : ℤ) : ℚ) := by
  have hP_ne : P ≠ 0 := fun h0 ↦ one_ne_zero (hP0.symm.trans (by simp [h0]))
  exact mahlerEigenvalue_of_eq_mul_mahlerShift q hP_ne (mahlerProd_ne_zero hq P)
    (mahlerProd_eq_mul_mahlerShift hq hP0)

private theorem sum_range_geom_mul_pred {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    (∑ j ∈ Finset.range k, (q - 1) * q ^ j) + 1 = q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ']
    calc q ^ k + (q - 1) * q ^ k = (1 + (q - 1)) * q ^ k := by ring
      _ = q * q ^ k := by rw [Nat.add_sub_of_le hq]

private theorem natDegree_prod_comp_lt_pow {q : ℕ} (hq : 2 ≤ q) {P : R[X]}
    (hdeg : ∀ d ∈ P.support, d < q) (k : ℕ) :
    (∏ j ∈ Finset.range k, P.comp (Polynomial.X ^ (q ^ j))).natDegree < q ^ k := by
  have hP_le : P.natDegree ≤ q - 1 := by
    by_cases hP : P = 0
    · simp [hP]
    · have hmem : P.natDegree ∈ P.support := Polynomial.natDegree_mem_support_of_ne_zero hP
      have hlt : P.natDegree < q := hdeg P.natDegree hmem
      omega
  have hprod_le :
      (∏ j ∈ Finset.range k, P.comp (Polynomial.X ^ (q ^ j))).natDegree ≤
        ∑ j ∈ Finset.range k, (q - 1) * q ^ j := by
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.natDegree_expand]
    exact Nat.mul_le_mul_right (q ^ j) hP_le
  have hsum : (∑ j ∈ Finset.range k, (q - 1) * q ^ j) + 1 = q ^ k :=
    sum_range_geom_mul_pred (by omega) k
  omega

/-- **Exact polynomial truncation of `mahlerProd`.** When `2 ≤ q`, `P.eval 0 = 1`, and every
monomial in the support of `P` has degree strictly less than `q`, truncating `mahlerProd q P`
below degree `q ^ k` produces the finite product `∏_{j < k} P(X ^ (q ^ j))` in `R[X]`. -/
theorem sum_range_coeff_mahlerProd_eq_prod {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : R[X]}
    (hP0 : P.eval 0 = 1) (hdeg : ∀ d ∈ P.support, d < q) (k : ℕ) :
    ∑ n ∈ Finset.range (q ^ k), Polynomial.C ((mahlerProd q P).coeff n) * Polynomial.X ^ n =
      ∏ j ∈ Finset.range k, P.comp (Polynomial.X ^ (q ^ j)) := by
  ext m
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hm
  · exact coeff_mahlerProd_eq_coeff_prod hq hP0 k hm
  · symm
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    exact lt_of_lt_of_le (natDegree_prod_comp_lt_pow hq hdeg k) (not_lt.mp hm)

/-- Variant of `sum_range_coeff_mahlerProd_eq_prod` stated under `P.natDegree < q`. -/
theorem sum_range_coeff_mahlerProd_eq_prod_of_natDegree_lt {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {P : R[X]} (hP0 : P.eval 0 = 1) (hdeg : P.natDegree < q) (k : ℕ) :
    ∑ n ∈ Finset.range (q ^ k), Polynomial.C ((mahlerProd q P).coeff n) * Polynomial.X ^ n =
      ∏ j ∈ Finset.range k, P.comp (Polynomial.X ^ (q ^ j)) :=
  sum_range_coeff_mahlerProd_eq_prod hq hP0
    (fun _ hd ↦ (Polynomial.le_natDegree_of_mem_supp _ hd).trans_lt hdeg) k

/-- **Single-step base-`q` coefficient recurrence for `mahlerProd`.** When `2 ≤ q`, `P.eval 0 = 1`,
and every monomial in `P` has degree strictly less than `q`, the `n`-th coefficient of
`mahlerProd q P` factors as `P.coeff (n % q) * (mahlerProd q P).coeff (n / q)`. -/
theorem coeff_mahlerProd_eq_mul_div_mod {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : R[X]}
    (hP0 : P.eval 0 = 1) (hdeg : ∀ d ∈ P.support, d < q) (n : ℕ) :
    (mahlerProd q P).coeff n = P.coeff (n % q) * (mahlerProd q P).coeff (n / q) := by
  conv_lhs => rw [mahlerProd_eq_mul_expand hq hP0]
  rw [coeff_mul]
  have hq_pos : 0 < q := by omega
  have hmem : (n % q, q * (n / q)) ∈ Finset.antidiagonal n := by
    rw [Finset.mem_antidiagonal, add_comm]
    exact Nat.div_add_mod n q
  rw [Finset.sum_eq_single (n % q, q * (n / q))]
  · rw [Polynomial.coeff_coe, coeff_expand_mul]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : i ∈ P.support
    · have hi_lt : i < q := hdeg i hi
      by_cases hj : q ∣ j
      · obtain ⟨m, rfl⟩ := hj
        have hmod : i = n % q := by
          have h1 := congrArg (· % q) hij
          rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi_lt] at h1
        have hdiv : m = n / q := by
          have h1 := congrArg (· / q) hij
          rwa [Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt hi_lt, zero_add] at h1
        exact absurd (Prod.ext hmod (by rw [hdiv])) hne
      · rw [coeff_expand_of_not_dvd q (NeZero.ne q) _ hj, mul_zero]
    · rw [Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hi, zero_mul]
  · intro hnot
    exact absurd hmem hnot

/-- **Base-`q` digit-product formula via Euclidean division.** When `2 ≤ q`, `P.eval 0 = 1`,
every monomial in `P` has degree `< q`, and `n < q ^ k`, the `n`-th coefficient of `mahlerProd q P`
equals `∏ j ∈ range k, P.coeff ((n / q ^ j) % q)`. -/
theorem coeff_mahlerProd_eq_prod_div_mod {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : R[X]}
    (hP0 : P.eval 0 = 1) (hdeg : ∀ d ∈ P.support, d < q) {k n : ℕ} (hn : n < q ^ k) :
    (mahlerProd q P).coeff n = ∏ j ∈ Finset.range k, P.coeff ((n / q ^ j) % q) := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp [coeff_zero_eq_constantCoeff, constantCoeff_mahlerProd hq]
  | succ k ih =>
    have hq_pos : 0 < q := by omega
    rw [pow_succ'] at hn
    have hdiv_lt : n / q < q ^ k := Nat.div_lt_of_lt_mul hn
    rw [coeff_mahlerProd_eq_mul_div_mod hq hP0 hdeg n, ih hdiv_lt, Finset.prod_range_succ']
    have h0 : (n / q ^ 0) % q = n % q := by simp
    have hshift :
        ∏ j ∈ Finset.range k, P.coeff ((n / q ^ (j + 1)) % q) =
          ∏ j ∈ Finset.range k, P.coeff (((n / q) / q ^ j) % q) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [h0, hshift, mul_comm]

/-- A `k`-term base-`q` digit expansion `∑ j : Fin k, d j * q ^ j` with `d j < q` is strictly less
than `q ^ k`. -/
theorem sum_pow_lt_pow {q : ℕ} {k : ℕ} {d : Fin k → ℕ} (hd : ∀ j : Fin k, d j < q) :
    ∑ j : Fin k, d j * q ^ (j : ℕ) < q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, pow_succ']
    have htail :
        (∑ j : Fin k, d j.succ * q ^ ((j.succ : Fin (k + 1)) : ℕ)) =
          q * ∑ j : Fin k, d j.succ * q ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [pow_succ', mul_left_comm]
    have hlt := ih (fun j ↦ hd j.succ)
    have h0 := hd 0
    have hm1 : (∑ j : Fin k, d j.succ * q ^ (j : ℕ)) + 1 ≤ q ^ k := hlt
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [htail]
    nlinarith

/-- **Base-`q` digit-product formula.** When `2 ≤ q`, `P.eval 0 = 1`, and every monomial in `P` has
degree `< q`, for any `k`-tuple of base-`q` digits `d : Fin k → ℕ` with `d j < q`, the
coefficient of `mahlerProd q P` at `n = ∑ j : Fin k, d j * q ^ j` equals
`∏ j : Fin k, P.coeff (d j)`. -/
theorem coeff_mahlerProd_sum_pow {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : R[X]}
    (hP0 : P.eval 0 = 1) (hdeg : ∀ d ∈ P.support, d < q) {k : ℕ} (d : Fin k → ℕ)
    (hd : ∀ j : Fin k, d j < q) :
    (mahlerProd q P).coeff (∑ j : Fin k, d j * q ^ (j : ℕ)) = ∏ j : Fin k, P.coeff (d j) := by
  induction k with
  | zero =>
    simp [coeff_zero_eq_constantCoeff, constantCoeff_mahlerProd hq]
  | succ k ih =>
    have hq_pos : 0 < q := by omega
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    set N : ℕ := ∑ j : Fin k, d j.succ * q ^ (j : ℕ)
    have hsum :
        d 0 * q ^ ((0 : Fin (k + 1)) : ℕ) +
            ∑ j : Fin k, d j.succ * q ^ ((j.succ : Fin (k + 1)) : ℕ) =
          d 0 + q * N := by
      simp only [Fin.val_zero, pow_zero, mul_one, N, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [pow_succ', mul_left_comm]
    rw [hsum, coeff_mahlerProd_eq_mul_div_mod hq hP0 hdeg,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0),
      Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt (hd 0), zero_add,
      ih (fun j ↦ d j.succ) (fun j ↦ hd j.succ)]

end FunctionalEquation

/-! ### 3. Analytic evaluation on `(-1, 1)` and the open complex unit disc -/

section AnalyticEvaluation

/-- Real power-series evaluation of `mahlerProd q P` at `z : ℝ`, defined as
`∑' n, (mahlerProd q P).coeff n * z ^ n` for `P : ℝ[X]`. -/
noncomputable def evalMahlerProd (q : ℕ) [NeZero q] (P : ℝ[X]) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (mahlerProd q P).coeff n * z ^ n

/-- Unfolding formula for `PowerSeries.evalMahlerProd`. -/
theorem evalMahlerProd_def (q : ℕ) [NeZero q] (P : ℝ[X]) (z : ℝ) :
    evalMahlerProd q P z = ∑' n : ℕ, (mahlerProd q P).coeff n * z ^ n := by
  rfl

/-- Complex power-series evaluation of `mahlerProd q P` at `z : ℂ`, defined as
`∑' n, (mahlerProd q P).coeff n * z ^ n` for `P : ℂ[X]`. -/
noncomputable def evalMahlerProdComplex (q : ℕ) [NeZero q] (P : ℂ[X]) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (mahlerProd q P).coeff n * z ^ n

/-- Unfolding formula for `PowerSeries.evalMahlerProdComplex`. -/
theorem evalMahlerProdComplex_def (q : ℕ) [NeZero q] (P : ℂ[X]) (z : ℂ) :
    evalMahlerProdComplex q P z = ∑' n : ℕ, (mahlerProd q P).coeff n * z ^ n := by
  rfl

/-- At `z = 0`, `evalMahlerProd q P 0 = 1` whenever `2 ≤ q`. -/
@[simp, grind =]
theorem evalMahlerProd_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : ℝ[X]) :
    evalMahlerProd q P 0 = 1 := by
  rw [evalMahlerProd_def, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp [coeff_zero_eq_constantCoeff, constantCoeff_mahlerProd hq]

/-- At `z = 0`, `evalMahlerProdComplex q P 0 = 1` whenever `2 ≤ q`. -/
@[simp, grind =]
theorem evalMahlerProdComplex_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : ℂ[X]) :
    evalMahlerProdComplex q P 0 = 1 := by
  rw [evalMahlerProdComplex_def, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp [coeff_zero_eq_constantCoeff, constantCoeff_mahlerProd hq]

/-- Complex and real evaluations of `mahlerProd` agree on real polynomials and real inputs. -/
@[simp, grind =]
theorem evalMahlerProdComplex_ofReal {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : ℝ[X]) (x : ℝ) :
    evalMahlerProdComplex q (P.map Complex.ofRealHom) (x : ℂ) = (evalMahlerProd q P x : ℂ) := by
  rw [evalMahlerProdComplex_def, evalMahlerProd_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_mahlerProd_map Complex.ofRealHom hq P n]
  simp [Complex.ofRealHom_eq_coe]

private noncomputable def absMajorantRealPoly {𝕜 : Type*} [NormedField 𝕜] (P : 𝕜[X]) : ℝ[X] :=
  1 + ∑ d ∈ P.support.erase 0, Polynomial.monomial d ‖P.coeff d‖

private noncomputable def tailWeightSum {𝕜 : Type*} [NormedField 𝕜] (P : 𝕜[X]) : ℝ :=
  ∑ d ∈ P.support.erase 0, ‖P.coeff d‖

private theorem tailWeightSum_nonneg {𝕜 : Type*} [NormedField 𝕜] (P : 𝕜[X]) :
    0 ≤ tailWeightSum P :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private theorem eval_zero_absMajorantRealPoly {𝕜 : Type*} [NormedField 𝕜] (P : 𝕜[X]) :
    (absMajorantRealPoly P).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  simp only [absMajorantRealPoly, Polynomial.coeff_add, (AddMonoidAlgebra.coeff_one_zero (M := ℕ)),
    Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  have hsum : (∑ d ∈ P.support.erase 0, if 0 = d then ‖P.coeff d‖ else 0) = 0 :=
    Finset.sum_eq_zero fun d hd ↦ by
      have hne : d ≠ 0 := Finset.ne_of_mem_erase hd
      simp [hne.symm]
  rw [hsum, add_zero]

private theorem coeff_absMajorantRealPoly_nonneg {𝕜 : Type*} [NormedField 𝕜]
    (P : 𝕜[X]) (d : ℕ) :
    0 ≤ (absMajorantRealPoly P).coeff d := by
  simp only [absMajorantRealPoly, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finsupp.single_apply]
  refine add_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ ?_)
  · rcases eq_or_ne d 0 with rfl | hd <;> simp [Polynomial.coeff_one, *]
  · split_ifs <;> positivity

private theorem norm_coeff_le_absMajorantRealPoly {𝕜 : Type*} [NormedField 𝕜]
    {P : 𝕜[X]} (hP0 : P.eval 0 = 1) (d : ℕ) :
    ‖P.coeff d‖ ≤ (absMajorantRealPoly P).coeff d := by
  rcases eq_or_ne d 0 with rfl | hd
  · have h0 : P.coeff 0 = 1 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    have hm0 : (absMajorantRealPoly P).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_absMajorantRealPoly]
    simp [h0, hm0]
  · simp only [absMajorantRealPoly, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq]
    have h1 : (if d = 0 then (1 : ℝ) else 0) = 0 := by simp [hd]
    rw [h1, zero_add]
    by_cases hmem : d ∈ P.support.erase 0
    · rw [ite_eq_left hmem]
    · have hcd : P.coeff d = 0 := by
        by_contra hne
        exact hmem (Finset.mem_erase.mpr ⟨hd, Polynomial.mem_support_iff.mpr hne⟩)
      rw [ite_eq_right hmem, hcd, norm_zero]

private theorem norm_coeff_prod_comp_le {𝕜 : Type*} [NormedField 𝕜] {P : 𝕜[X]} {M : ℝ[X]}
    (hM : ∀ d, ‖P.coeff d‖ ≤ M.coeff d) (q k n : ℕ) [NeZero q] :
    ‖(∏ j ∈ Finset.range k, P.comp (Polynomial.X ^ (q ^ j))).coeff n‖ ≤
      (∏ j ∈ Finset.range k, M.comp (Polynomial.X ^ (q ^ j))).coeff n := by
  induction k generalizing n with
  | zero =>
    rcases eq_or_ne n 0 with rfl | hn <;> simp [Polynomial.coeff_one, *]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul]
    have hcomp (r : ℕ) :
        ‖(P.comp (Polynomial.X ^ (q ^ k))).coeff r‖ ≤
          (M.comp (Polynomial.X ^ (q ^ k))).coeff r := by
      have hpos : 0 < q ^ k := pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) k
      rw [← Polynomial.expand_eq_comp_X_pow, ← Polynomial.expand_eq_comp_X_pow,
        Polynomial.coeff_expand hpos, Polynomial.coeff_expand hpos]
      split_ifs
      · exact hM (r / q ^ k)
      · simp
    exact mul_le_mul (ih p.1) (hcomp p.2) (norm_nonneg _) ((norm_nonneg _).trans (ih p.1))

private theorem coeff_prod_comp_mono {M : ℝ[X]} (hM0 : M.eval 0 = 1) (hM : ∀ d, 0 ≤ M.coeff d)
    (q : ℕ) [NeZero q] {k K : ℕ} (hkK : k ≤ K) (n : ℕ) :
    (∏ j ∈ Finset.range k, M.comp (Polynomial.X ^ (q ^ j))).coeff n ≤
      (∏ j ∈ Finset.range K, M.comp (Polynomial.X ^ (q ^ j))).coeff n := by
  have hnonneg (m r : ℕ) :
      0 ≤ (∏ j ∈ Finset.range m, M.comp (Polynomial.X ^ (q ^ j))).coeff r := by
    have heq := norm_coeff_prod_comp_le (P := M) (M := M)
      (fun d ↦ by rw [Real.norm_of_nonneg (hM d)]) q m r
    exact (norm_nonneg _).trans heq
  induction hkK with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [Finset.prod_range_succ, Polynomial.coeff_mul]
    have h0 : (M.comp (Polynomial.X ^ (q ^ m))).coeff 0 = 1 := by
      have hpos : 0 < q ^ m := pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) m
      rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand hpos]
      simp [Polynomial.coeff_zero_eq_eval_zero, hM0]
    have hterm :
        (∏ j ∈ Finset.range m, M.comp (Polynomial.X ^ (q ^ j))).coeff n =
          (∏ j ∈ Finset.range m, M.comp (Polynomial.X ^ (q ^ j))).coeff (n, 0).1 *
            (M.comp (Polynomial.X ^ (q ^ m))).coeff (n, 0).2 := by
      simp [h0]
    rw [hterm]
    refine Finset.single_le_sum (f := fun p : ℕ × ℕ ↦
      (∏ j ∈ Finset.range m, M.comp (Polynomial.X ^ (q ^ j))).coeff p.1 *
        (M.comp (Polynomial.X ^ (q ^ m))).coeff p.2)
      (fun p _ ↦ mul_nonneg (hnonneg m p.1) ?_) ?_
    · have hpos : 0 < q ^ m := pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) m
      rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand hpos]
      split_ifs
      · exact hM _
      · exact le_rfl
    · simp

private theorem coeff_prod_absMajorantRealPoly_le {𝕜 : Type*} [NormedField 𝕜]
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : 𝕜[X]) (k n : ℕ) :
    (∏ j ∈ Finset.range k, (absMajorantRealPoly P).comp (Polynomial.X ^ (q ^ j))).coeff n ≤
      (mahlerProd q (absMajorantRealPoly P)).coeff n := by
  have hnK : n < q ^ max k (n + 1) := by
    calc n < n + 1 := Nat.lt_succ_self n
      _ < 2 ^ (n + 1) := (n + 1).lt_two_pow_self
      _ ≤ 2 ^ max k (n + 1) := Nat.pow_le_pow_right (by omega) (le_max_right k (n + 1))
      _ ≤ q ^ max k (n + 1) := Nat.pow_le_pow_left hq _
  rw [coeff_mahlerProd_eq_coeff_prod hq (eval_zero_absMajorantRealPoly P) (max k (n + 1)) hnK]
  exact coeff_prod_comp_mono (eval_zero_absMajorantRealPoly P)
    (coeff_absMajorantRealPoly_nonneg P) q (le_max_left k (n + 1)) n

private theorem norm_coeff_mahlerProd_le {𝕜 : Type*} [NormedField 𝕜]
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : 𝕜[X]) (n : ℕ) :
    ‖(mahlerProd q P).coeff n‖ ≤ (mahlerProd q (absMajorantRealPoly P)).coeff n := by
  have hP₁0 : (1 + (P - Polynomial.C (P.eval 0))).eval 0 = 1 := by simp
  have hprod_eq : mahlerProd q P = mahlerProd q (1 + (P - Polynomial.C (P.eval 0))) := by
    rw [mahlerProd_def, mahlerProd_def]
    refine infProdOneAdd_congr fun j ↦ ?_
    congr 2
    rw [hP₁0, Polynomial.C_1]
    ring
  have hcoeff_P₁ {d : ℕ} (hd : d ≠ 0) :
      (1 + (P - Polynomial.C (P.eval 0))).coeff d = P.coeff d := by
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_of_ne_zero hd]
    simp [hd]
  have hmaj_eq :
      absMajorantRealPoly P = absMajorantRealPoly (1 + (P - Polynomial.C (P.eval 0))) := by
    simp only [absMajorantRealPoly]
    congr 1
    have hsupp : P.support.erase 0 = (1 + (P - Polynomial.C (P.eval 0))).support.erase 0 := by
      ext d
      simp only [Finset.mem_erase, Polynomial.mem_support_iff, ne_eq]
      exact and_congr_right fun hd ↦ by rw [hcoeff_P₁ hd]
    rw [hsupp]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hcoeff_P₁ (Finset.ne_of_mem_erase hd)]
  have hn1 : n < q ^ (n + 1) :=
    (Nat.lt_succ_self n).trans_le
      ((n + 1).lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq (n + 1)))
  rw [hprod_eq, hmaj_eq, coeff_mahlerProd_eq_coeff_prod hq hP₁0 (n + 1) hn1]
  exact (norm_coeff_prod_comp_le (norm_coeff_le_absMajorantRealPoly hP₁0) q (n + 1) n).trans
    (coeff_prod_absMajorantRealPoly_le hq _ (n + 1) n)

private theorem norm_eval_sub_one_le {𝕜 : Type*} [NormedField 𝕜] {P : 𝕜[X]} (hP0 : P.eval 0 = 1)
    {w : 𝕜} (hw : ‖w‖ ≤ 1) :
    ‖P.eval w - 1‖ ≤ tailWeightSum P * ‖w‖ := by
  have hQ0 : (P - 1).coeff 0 = 0 := by
    simp [Polynomial.coeff_zero_eq_eval_zero, hP0]
  have heval : P.eval w - 1 = (P - 1).eval w := by
    rw [Polynomial.eval_sub, Polynomial.eval_one]
  rw [heval, Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hsupp : (P - 1).support = P.support.erase 0 := by
    ext d
    simp only [Finset.mem_erase, Polynomial.mem_support_iff, ne_eq]
    rcases eq_or_ne d 0 with rfl | hd
    · rw [hQ0]; simp
    · simp [Polynomial.coeff_one, hd]
  rw [hsupp, tailWeightSum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  have hd0 : d ≠ 0 := Finset.ne_of_mem_erase hd
  have hQd : (P - 1).coeff d = P.coeff d := by simp [Polynomial.coeff_one, hd0]
  rw [hQd, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_of_le_one (norm_nonneg w) hw hd0)) (norm_nonneg (P.coeff d))

private theorem geom_sum_range_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have hg : (∑ j ∈ Finset.range N, r ^ j) * (1 - r) = 1 - r ^ N := geom_sum_mul_neg r N
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  linarith

private theorem prod_eval_nonneg_le_exp {M : ℝ[X]} (hM0 : M.eval 0 = 1) (hM : ∀ d, 0 ≤ M.coeff d)
    {q : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∏ j ∈ Finset.range N, M.eval (r ^ (q ^ j)) ≤ Real.exp (tailWeightSum M / (1 - r)) := by
  have hfac_nn (j : ℕ) : 0 ≤ M.eval (r ^ (q ^ j)) := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (hM d) (pow_nonneg (pow_nonneg hr0 _) d)
  have hfac_le (j : ℕ) : M.eval (r ^ (q ^ j)) ≤ Real.exp (tailWeightSum M * r ^ j) := by
    have hw0 : 0 ≤ r ^ (q ^ j) := pow_nonneg hr0 _
    have hdiff := norm_eval_sub_one_le (𝕜 := ℝ) hM0 (w := r ^ (q ^ j))
      (by rw [Real.norm_of_nonneg hw0]; exact pow_le_one₀ hr0 hr1.le)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hw0] at hdiff
    have hw_le : r ^ (q ^ j) ≤ r ^ j :=
      pow_le_pow_of_le_one hr0 hr1.le
        (le_of_lt (lt_of_lt_of_le j.lt_two_pow_self (Nat.pow_le_pow_left hq j)))
    have h1 : M.eval (r ^ (q ^ j)) - 1 ≤ tailWeightSum M * r ^ j :=
      ((le_abs_self _).trans hdiff).trans
        (mul_le_mul_of_nonneg_left hw_le (tailWeightSum_nonneg M))
    have hexp := Real.add_one_le_exp (tailWeightSum M * r ^ j)
    linarith
  have hprod :
      ∏ j ∈ Finset.range N, M.eval (r ^ (q ^ j)) ≤
        ∏ j ∈ Finset.range N, Real.exp (tailWeightSum M * r ^ j) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (hfac_le m) (hfac_nn m)
        (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le)
  refine hprod.trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
  calc tailWeightSum M * ∑ j ∈ Finset.range N, r ^ j
      ≤ tailWeightSum M * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geom_sum_range_le_inv_one_sub hr0 hr1 N) (tailWeightSum_nonneg M)
    _ = tailWeightSum M / (1 - r) := mul_one_div _ _

private theorem summable_coeff_absMajorantRealPoly_mul_pow {𝕜 : Type*} [NormedField 𝕜]
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : 𝕜[X]) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (mahlerProd q (absMajorantRealPoly P)).coeff n * r ^ n) := by
  have hM0 : (absMajorantRealPoly P).eval 0 = 1 := eval_zero_absMajorantRealPoly P
  have hM_nn : ∀ d, 0 ≤ (absMajorantRealPoly P).coeff d := coeff_absMajorantRealPoly_nonneg P
  have hcoeff_nn (n : ℕ) : 0 ≤ (mahlerProd q (absMajorantRealPoly P)).coeff n :=
    (norm_nonneg ((mahlerProd q P).coeff n)).trans (norm_coeff_mahlerProd_le hq P n)
  refine summable_of_sum_range_le
    (c := Real.exp (tailWeightSum (absMajorantRealPoly P) / (1 - r)))
    (fun n ↦ mul_nonneg (hcoeff_nn n) (pow_nonneg hr0 n)) fun N ↦ ?_
  have hBN_nn (n : ℕ) :
      0 ≤ (∏ j ∈ Finset.range N,
        (absMajorantRealPoly P).comp (Polynomial.X ^ (q ^ j))).coeff n := by
    have h0 : (0 : ℝ) ≤ (1 : ℝ[X]).coeff n := by
      rcases eq_or_ne n 0 with rfl | hn <;> simp [Polynomial.coeff_one, *]
    exact h0.trans (coeff_prod_comp_mono hM0 hM_nn q (Nat.zero_le N) n)
  have hsum_eq :
      ∑ n ∈ Finset.range N, (mahlerProd q (absMajorantRealPoly P)).coeff n * r ^ n =
        ∑ n ∈ Finset.range N,
          (∏ j ∈ Finset.range N,
            (absMajorantRealPoly P).comp (Polynomial.X ^ (q ^ j))).coeff n * r ^ n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n < q ^ N :=
      (Finset.mem_range.mp hn).trans
        (lt_of_lt_of_le N.lt_two_pow_self (Nat.pow_le_pow_left hq N))
    rw [coeff_mahlerProd_eq_coeff_prod hq hM0 N hnN]
  rw [hsum_eq]
  have hle_eval :
      ∑ n ∈ Finset.range N,
          (∏ j ∈ Finset.range N,
            (absMajorantRealPoly P).comp (Polynomial.X ^ (q ^ j))).coeff n * r ^ n ≤
        (∏ j ∈ Finset.range N,
          (absMajorantRealPoly P).comp (Polynomial.X ^ (q ^ j))).eval r := by
    have hdeg_lt :
        (∏ j ∈ Finset.range N,
            (absMajorantRealPoly P).comp (Polynomial.X ^ (q ^ j))).natDegree <
          max N ((∏ j ∈ Finset.range N,
            (absMajorantRealPoly P).comp (Polynomial.X ^ (q ^ j))).natDegree + 1) :=
      Nat.lt_of_succ_le (le_max_right N _)
    rw [Polynomial.eval_eq_sum_range' hdeg_lt]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_max_left N _))
      fun n _ _ ↦ mul_nonneg (hBN_nn n) (pow_nonneg hr0 n)
  refine hle_eval.trans ?_
  have hprod_eval :
      (∏ j ∈ Finset.range N, (absMajorantRealPoly P).comp (Polynomial.X ^ (q ^ j))).eval r =
        ∏ j ∈ Finset.range N, (absMajorantRealPoly P).eval (r ^ (q ^ j)) := by
    simp [Polynomial.eval_prod]
  rw [hprod_eval]
  exact prod_eval_nonneg_le_exp hM0 hM_nn hq hr0 hr1 N

private theorem summable_norm_coeff_mahlerProd_mul_pow_generic {𝕜 : Type*} [NormedField 𝕜]
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : 𝕜[X]) {z : 𝕜} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(mahlerProd q P).coeff n‖ * ‖z‖ ^ n) := by
  have hmaj := summable_coeff_absMajorantRealPoly_mul_pow hq P (norm_nonneg z) hz
  refine hmaj.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) _))
    fun n ↦ ?_
  exact mul_le_mul_of_nonneg_right (norm_coeff_mahlerProd_le hq P n)
    (pow_nonneg (norm_nonneg z) n)

private theorem summable_norm_eval_sub_one_generic {𝕜 : Type*} [NormedField 𝕜] {q : ℕ}
    (hq : 2 ≤ q) {P : 𝕜[X]} (hP0 : P.eval 0 = 1) {z : 𝕜} (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ ↦ ‖P.eval (z ^ (q ^ j)) - 1‖) := by
  have hgeom := (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (tailWeightSum P)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  have hw1 : ‖z ^ (q ^ j)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz.le
  refine (norm_eval_sub_one_le hP0 hw1).trans ?_
  rw [norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg z) hz.le
      (le_of_lt (lt_of_lt_of_le j.lt_two_pow_self (Nat.pow_le_pow_left hq j))))
    (tailWeightSum_nonneg P)

/-- When `2 ≤ q` and `|z| < 1`, the absolute series `∑' n, |(mahlerProd q P).coeff n| * |z| ^ n`
is summable for every `P : ℝ[X]`. -/
theorem summable_abs_coeff_mahlerProd_mul_pow {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : ℝ[X])
    {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ |(mahlerProd q P).coeff n| * |z| ^ n) := by
  simpa only [Real.norm_eq_abs] using
    summable_norm_coeff_mahlerProd_mul_pow_generic hq P (by rwa [Real.norm_eq_abs])

/-- When `2 ≤ q` and `|z| < 1`, the power series defining `evalMahlerProd q P z` is summable for
every `P : ℝ[X]`. -/
theorem summable_coeff_mahlerProd_mul_pow {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : ℝ[X])
    {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ (mahlerProd q P).coeff n * z ^ n) := by
  refine .of_norm ?_
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow] using
    summable_abs_coeff_mahlerProd_mul_pow hq P hz

/-- When `2 ≤ q` and `‖z‖ < 1`, the absolute power series
`∑' n, ‖(mahlerProd q P).coeff n‖ * ‖z‖ ^ n` is summable for every `P : ℂ[X]`. -/
theorem summable_norm_coeff_mahlerProd_mul_pow_complex {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(mahlerProd q P).coeff n‖ * ‖z‖ ^ n) :=
  summable_norm_coeff_mahlerProd_mul_pow_generic hq P hz

/-- When `2 ≤ q` and `‖z‖ < 1`, the complex power series defining `evalMahlerProdComplex q P z` is
summable for every `P : ℂ[X]`. -/
theorem summable_coeff_mahlerProd_mul_pow_complex {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : ℂ[X])
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ (mahlerProd q P).coeff n * z ^ n) := by
  refine .of_norm ?_
  simpa only [norm_mul, norm_pow] using summable_norm_coeff_mahlerProd_mul_pow_complex hq P hz

/-- When `2 ≤ q`, `P.eval 0 = 1`, and `|z| < 1`, `∑' j, |P.eval (z ^ (q ^ j)) - 1|` converges for
every `P : ℝ[X]`. -/
theorem summable_abs_eval_mahlerProd_sub_one {q : ℕ} (hq : 2 ≤ q) {P : ℝ[X]} (hP0 : P.eval 0 = 1)
    {z : ℝ} (hz : |z| < 1) :
    Summable (fun j : ℕ ↦ |P.eval (z ^ (q ^ j)) - 1|) := by
  simpa only [Real.norm_eq_abs] using
    summable_norm_eval_sub_one_generic (𝕜 := ℝ) hq hP0 (by rwa [Real.norm_eq_abs])

/-- When `2 ≤ q`, `P.eval 0 = 1`, and `‖z‖ < 1`, `∑' j, ‖P.eval (z ^ (q ^ j)) - 1‖` converges for
every `P : ℂ[X]`. -/
theorem summable_norm_eval_mahlerProdComplex_sub_one {q : ℕ} (hq : 2 ≤ q) {P : ℂ[X]}
    (hP0 : P.eval 0 = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ ↦ ‖P.eval (z ^ (q ^ j)) - 1‖) :=
  summable_norm_eval_sub_one_generic (𝕜 := ℂ) hq hP0 hz

/-- When `2 ≤ q`, `P.eval 0 = 1`, and `|z| < 1`, the real Mahler product factors
`j ↦ P.eval (z ^ (q ^ j))` are unconditionally multipliable for `P : ℝ[X]`. -/
theorem multipliable_eval_mahlerProd {q : ℕ} (hq : 2 ≤ q) {P : ℝ[X]} (hP0 : P.eval 0 = 1)
    {z : ℝ} (hz : |z| < 1) :
    Multipliable (fun j : ℕ ↦ P.eval (z ^ (q ^ j))) := by
  have h := multipliable_one_add_of_summable
    (summable_norm_eval_sub_one_generic (𝕜 := ℝ) hq hP0 (by rwa [Real.norm_eq_abs]))
  simpa only [add_sub_cancel] using h

/-- When `2 ≤ q`, `P.eval 0 = 1`, and `‖z‖ < 1`, the complex Mahler product factors
`j ↦ P.eval (z ^ (q ^ j))` are unconditionally multipliable for `P : ℂ[X]`. -/
theorem multipliable_eval_mahlerProdComplex {q : ℕ} (hq : 2 ≤ q) {P : ℂ[X]} (hP0 : P.eval 0 = 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Multipliable (fun j : ℕ ↦ P.eval (z ^ (q ^ j))) := by
  have h := multipliable_one_add_of_summable
    (summable_norm_eval_sub_one_generic (𝕜 := ℂ) hq hP0 hz)
  simpa only [add_sub_cancel] using h

private theorem norm_prod_sub_tsum_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : 𝕜[X]} (hP0 : P.eval 0 = 1)
    {z : 𝕜} (hz : ‖z‖ < 1) (k : ℕ) :
    ‖(∏ j ∈ Finset.range k, P.eval (z ^ (q ^ j))) -
        ∑' n : ℕ, (mahlerProd q P).coeff n * z ^ n‖ ≤
      2 * ∑' m : ℕ,
        (mahlerProd q (absMajorantRealPoly P)).coeff (m + q ^ k) * ‖z‖ ^ (m + q ^ k) := by
  have hg_sum := summable_coeff_absMajorantRealPoly_mul_pow hq P (norm_nonneg z) hz
  have hF_sum : Summable (fun n : ℕ ↦ (mahlerProd q P).coeff n * z ^ n) := by
    refine .of_norm <| hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (norm_coeff_mahlerProd_le hq P n) (pow_nonneg (norm_nonneg z) n)
  let Ak : 𝕜[X] := ∏ j ∈ Finset.range k, P.comp (Polynomial.X ^ (q ^ j))
  have hAk_eval :
      ∏ j ∈ Finset.range k, P.eval (z ^ (q ^ j)) = ∑' n : ℕ, Ak.coeff n * z ^ n := by
    have hpoly : Ak.eval z = ∏ j ∈ Finset.range k, P.eval (z ^ (q ^ j)) := by
      simp [Ak, Polynomial.eval_prod]
    have hdeg_lt : Ak.natDegree < Ak.natDegree + 1 := Nat.lt_succ_self Ak.natDegree
    rw [← hpoly, tsum_eq_sum (s := Finset.range (Ak.natDegree + 1)),
      Polynomial.eval_eq_sum_range' hdeg_lt]
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]
  have hAk_sum : Summable (fun n : ℕ ↦ Ak.coeff n * z ^ n) :=
    summable_of_ne_finset_zero (s := Finset.range (Ak.natDegree + 1)) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]
  rw [hAk_eval, ← hAk_sum.tsum_sub hF_sum]
  have hdk_le (n : ℕ) :
      ‖Ak.coeff n * z ^ n - (mahlerProd q P).coeff n * z ^ n‖ ≤
        2 * ((mahlerProd q (absMajorantRealPoly P)).coeff n * ‖z‖ ^ n) := by
    rw [← sub_mul, norm_mul, norm_pow]
    have h1 : ‖Ak.coeff n - (mahlerProd q P).coeff n‖ ≤
        ‖Ak.coeff n‖ + ‖(mahlerProd q P).coeff n‖ :=
      norm_sub_le _ _
    have ha : ‖Ak.coeff n‖ ≤ (mahlerProd q (absMajorantRealPoly P)).coeff n :=
      (norm_coeff_prod_comp_le (norm_coeff_le_absMajorantRealPoly hP0) q k n).trans
        (coeff_prod_absMajorantRealPoly_le hq P k n)
    have hb : ‖(mahlerProd q P).coeff n‖ ≤ (mahlerProd q (absMajorantRealPoly P)).coeff n :=
      norm_coeff_mahlerProd_le hq P n
    have hsum2 : ‖Ak.coeff n‖ + ‖(mahlerProd q P).coeff n‖ ≤
        2 * (mahlerProd q (absMajorantRealPoly P)).coeff n := by
      have h2 := add_le_add ha hb
      rwa [← two_mul] at h2
    calc ‖Ak.coeff n - (mahlerProd q P).coeff n‖ * ‖z‖ ^ n
        ≤ (2 * (mahlerProd q (absMajorantRealPoly P)).coeff n) * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right (h1.trans hsum2) (pow_nonneg (norm_nonneg z) n)
      _ = 2 * ((mahlerProd q (absMajorantRealPoly P)).coeff n * ‖z‖ ^ n) := mul_assoc _ _ _
  have hdk_sum :
      Summable (fun n ↦ ‖Ak.coeff n * z ^ n - (mahlerProd q P).coeff n * z ^ n‖) :=
    (hg_sum.mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdk_le
  refine (norm_tsum_le_tsum_norm hdk_sum).trans ?_
  have hvan :
      ∑ n ∈ Finset.range (q ^ k), ‖Ak.coeff n * z ^ n - (mahlerProd q P).coeff n * z ^ n‖ = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      simp only [coeff_mahlerProd_eq_coeff_prod hq hP0 k (Finset.mem_range.mp hn), Ak,
        sub_self, norm_zero]
  rw [← hdk_sum.sum_add_tsum_nat_add (q ^ k), hvan, zero_add, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun m ↦ hdk_le (m + q ^ k))
    (hdk_sum.comp_injective (add_left_injective (q ^ k)))
    ((hg_sum.comp_injective (add_left_injective (q ^ k))).mul_left 2)

private theorem tendsto_prod_eval_generic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : 𝕜[X]} (hP0 : P.eval 0 = 1) {z : 𝕜} (hz : ‖z‖ < 1) :
    Tendsto (fun k : ℕ ↦ ∏ j ∈ Finset.range k, P.eval (z ^ (q ^ j))) atTop
      (𝓝 (∑' n : ℕ, (mahlerProd q P).coeff n * z ^ n)) := by
  have hg_sum := summable_coeff_absMajorantRealPoly_mul_pow hq P (norm_nonneg z) hz
  have htail0 :
      Tendsto (fun N : ℕ ↦
        ∑' m : ℕ, (mahlerProd q (absMajorantRealPoly P)).coeff (m + N) * ‖z‖ ^ (m + N))
        atTop (𝓝 0) := by
    have heq (N : ℕ) :
        (∑' m : ℕ, (mahlerProd q (absMajorantRealPoly P)).coeff (m + N) * ‖z‖ ^ (m + N)) =
          (∑' n : ℕ, (mahlerProd q (absMajorantRealPoly P)).coeff n * ‖z‖ ^ n) -
            ∑ n ∈ Finset.range N, (mahlerProd q (absMajorantRealPoly P)).coeff n * ‖z‖ ^ n :=
      eq_sub_of_add_eq' (hg_sum.sum_add_tsum_nat_add N)
    simp_rw [heq]
    have hsub :=
      (tendsto_const_nhds (x := ∑' n : ℕ,
        (mahlerProd q (absMajorantRealPoly P)).coeff n * ‖z‖ ^ n)).sub
        hg_sum.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  have htail_q :=
    (htail0.comp (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < q))).const_mul 2
  rw [mul_zero] at htail_q
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (norm_prod_sub_tsum_le hq hP0 hz) htail_q

/-- Partial products `∏ j ∈ range N, P.eval (z ^ (q ^ j))` converge to `evalMahlerProd q P z` for
`P : ℝ[X]` with `P.eval 0 = 1` and `|z| < 1`. -/
theorem tendsto_prod_eval_mahlerProd {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℝ[X]}
    (hP0 : P.eval 0 = 1) {z : ℝ} (hz : |z| < 1) :
    Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, P.eval (z ^ (q ^ j))) atTop
      (𝓝 (evalMahlerProd q P z)) := by
  rw [evalMahlerProd_def]
  exact tendsto_prod_eval_generic hq hP0 (by rwa [Real.norm_eq_abs])

/-- Partial products `∏ j ∈ range N, P.eval (z ^ (q ^ j))` converge to
`evalMahlerProdComplex q P z` for `P : ℂ[X]` with `P.eval 0 = 1` and `‖z‖ < 1`. -/
theorem tendsto_prod_eval_mahlerProdComplex {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℂ[X]}
    (hP0 : P.eval 0 = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, P.eval (z ^ (q ^ j))) atTop
      (𝓝 (evalMahlerProdComplex q P z)) := by
  rw [evalMahlerProdComplex_def]
  exact tendsto_prod_eval_generic hq hP0 hz

/-- **Analytic infinite-product representation on `(-1, 1)` for `P : ℝ[X]`.** When `2 ≤ q`,
`P.eval 0 = 1`, and `|z| < 1`, `evalMahlerProd q P z = ∏' j, P.eval (z ^ (q ^ j))`. -/
theorem evalMahlerProd_eq_tprod {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℝ[X]}
    (hP0 : P.eval 0 = 1) {z : ℝ} (hz : |z| < 1) :
    evalMahlerProd q P z = ∏' j : ℕ, P.eval (z ^ (q ^ j)) :=
  tendsto_nhds_unique (tendsto_prod_eval_mahlerProd hq hP0 hz)
    (multipliable_eval_mahlerProd hq hP0 hz).hasProd.tendsto_prod_nat

/-- **Analytic infinite-product representation on the open complex unit disc for `P : ℂ[X]`.**
When `2 ≤ q`, `P.eval 0 = 1`, and `‖z‖ < 1`,
`evalMahlerProdComplex q P z = ∏' j, P.eval (z ^ (q ^ j))`. -/
theorem evalMahlerProdComplex_eq_tprod {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℂ[X]}
    (hP0 : P.eval 0 = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    evalMahlerProdComplex q P z = ∏' j : ℕ, P.eval (z ^ (q ^ j)) :=
  tendsto_nhds_unique (tendsto_prod_eval_mahlerProdComplex hq hP0 hz)
    (multipliable_eval_mahlerProdComplex hq hP0 hz).hasProd.tendsto_prod_nat

private theorem tprod_nat_eq_zero_mul_shift {𝕜 : Type*} [NormedField 𝕜] {u : ℕ → 𝕜}
    (hu : Multipliable u) (hu1 : Multipliable (fun j : ℕ ↦ u (j + 1))) :
    ∏' j : ℕ, u j = u 0 * ∏' j : ℕ, u (j + 1) := by
  have h1 := (hu.hasProd_iff_tendsto_nat.mp hu.hasProd).comp (tendsto_add_atTop_nat 1)
  have h2 := (hu1.hasProd_iff_tendsto_nat.mp hu1.hasProd).const_mul (u 0)
  have heq :
      (fun k : ℕ ↦ ∏ j ∈ Finset.range (k + 1), u j) =
        fun k : ℕ ↦ u 0 * ∏ j ∈ Finset.range k, u (j + 1) := by
    ext k; rw [Finset.prod_range_succ', mul_comm]
  rw [Function.comp_def, heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Analytic Mahler functional equation on `(-1, 1)`.** When `2 ≤ q`, `P : ℝ[X]` satisfies
`P.eval 0 = 1`, and `|z| < 1`, `evalMahlerProd q P z = P.eval z * evalMahlerProd q P (z ^ q)`. -/
theorem evalMahlerProd_eq_eval_mul {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℝ[X]}
    (hP0 : P.eval 0 = 1) {z : ℝ} (hz : |z| < 1) :
    evalMahlerProd q P z = P.eval z * evalMahlerProd q P (z ^ q) := by
  have hzq : |z ^ q| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg z) hz (NeZero.ne q)
  have hshift :
      (fun j : ℕ ↦ P.eval ((z ^ q) ^ (q ^ j))) = fun j : ℕ ↦ P.eval (z ^ (q ^ (j + 1))) := by
    ext j; rw [← pow_mul, ← pow_succ']
  rw [evalMahlerProd_eq_tprod hq hP0 hz, evalMahlerProd_eq_tprod hq hP0 hzq, hshift]
  have hm0 := multipliable_eval_mahlerProd hq hP0 hz
  have hm1 : Multipliable (fun j : ℕ ↦ P.eval (z ^ (q ^ (j + 1)))) := by
    rw [← hshift]; exact multipliable_eval_mahlerProd hq hP0 hzq
  simpa only [pow_zero, pow_one] using tprod_nat_eq_zero_mul_shift hm0 hm1

/-- **Analytic Mahler functional equation on the open complex unit disc.** When `2 ≤ q`,
`P : ℂ[X]` satisfies `P.eval 0 = 1`, and `‖z‖ < 1`,
`evalMahlerProdComplex q P z = P.eval z * evalMahlerProdComplex q P (z ^ q)`. -/
theorem evalMahlerProdComplex_eq_eval_mul {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℂ[X]}
    (hP0 : P.eval 0 = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    evalMahlerProdComplex q P z = P.eval z * evalMahlerProdComplex q P (z ^ q) := by
  have hzq : ‖z ^ q‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (NeZero.ne q)
  have hshift :
      (fun j : ℕ ↦ P.eval ((z ^ q) ^ (q ^ j))) = fun j : ℕ ↦ P.eval (z ^ (q ^ (j + 1))) := by
    ext j; rw [← pow_mul, ← pow_succ']
  rw [evalMahlerProdComplex_eq_tprod hq hP0 hz, evalMahlerProdComplex_eq_tprod hq hP0 hzq, hshift]
  have hm0 := multipliable_eval_mahlerProdComplex hq hP0 hz
  have hm1 : Multipliable (fun j : ℕ ↦ P.eval (z ^ (q ^ (j + 1)))) := by
    rw [← hshift]; exact multipliable_eval_mahlerProdComplex hq hP0 hzq
  simpa only [pow_zero, pow_one] using tprod_nat_eq_zero_mul_shift hm0 hm1

/-- **Iterated analytic Mahler functional equation on `(-1, 1)`.** When `2 ≤ q`, `P : ℝ[X]`
satisfies `P.eval 0 = 1`, and `|z| < 1`, for every `k : ℕ`,
`evalMahlerProd q P z = (∏ j ∈ range k, P.eval (z ^ (q ^ j))) *
evalMahlerProd q P (z ^ (q ^ k))`. -/
theorem evalMahlerProd_eq_prod_mul {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℝ[X]}
    (hP0 : P.eval 0 = 1) {z : ℝ} (hz : |z| < 1) (k : ℕ) :
    evalMahlerProd q P z =
      (∏ j ∈ Finset.range k, P.eval (z ^ (q ^ j))) * evalMahlerProd q P (z ^ (q ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hzk : |z ^ (q ^ k)| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg z) hz (pow_ne_zero k (NeZero.ne q))
    rw [ih, evalMahlerProd_eq_eval_mul hq hP0 hzk, ← mul_assoc, ← Finset.prod_range_succ,
      ← pow_mul, ← pow_succ]

/-- **Iterated analytic Mahler functional equation on the open complex unit disc.** When `2 ≤ q`,
`P : ℂ[X]` satisfies `P.eval 0 = 1`, and `‖z‖ < 1`, for every `k : ℕ`,
`evalMahlerProdComplex q P z = (∏ j ∈ range k, P.eval (z ^ (q ^ j))) *
evalMahlerProdComplex q P (z ^ (q ^ k))`. -/
theorem evalMahlerProdComplex_eq_prod_mul {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℂ[X]}
    (hP0 : P.eval 0 = 1) {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    evalMahlerProdComplex q P z =
      (∏ j ∈ Finset.range k, P.eval (z ^ (q ^ j))) *
        evalMahlerProdComplex q P (z ^ (q ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hzk : ‖z ^ (q ^ k)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (pow_ne_zero k (NeZero.ne q))
    rw [ih, evalMahlerProdComplex_eq_eval_mul hq hP0 hzk, ← mul_assoc, ← Finset.prod_range_succ,
      ← pow_mul, ← pow_succ]

/-- `evalMahlerProd q P` is continuous on the open interval `(-1, 1)` for every `P : ℝ[X]` whenever
`2 ≤ q`. -/
theorem continuousOn_evalMahlerProd {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : ℝ[X]) :
    ContinuousOn (evalMahlerProd q P) (Set.Ioo (-1 : ℝ) 1) := by
  refine isOpen_Ioo.continuousOn_iff.mpr fun x hx ↦ ?_
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have hR0 : 0 ≤ (|x| + 1) / 2 := by positivity
  have hR1 : (|x| + 1) / 2 < 1 := by linarith
  have hxR : |x| < (|x| + 1) / 2 := by linarith
  have hcont : ContinuousOn (evalMahlerProd q P) (Set.Icc (-((|x| + 1) / 2)) ((|x| + 1) / 2)) := by
    rw [funext (evalMahlerProd_def q P)]
    refine continuousOn_tsum (fun n ↦ by fun_prop)
      (summable_coeff_absMajorantRealPoly_mul_pow hq P hR0 hR1) fun n y hy ↦ ?_
    have hyR : |y| ≤ (|x| + 1) / 2 := abs_le.mpr hy
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul (norm_coeff_mahlerProd_le hq P n)
      (pow_le_pow_left₀ (abs_nonneg y) hyR n) (pow_nonneg (abs_nonneg y) n)
      ((norm_nonneg _).trans (norm_coeff_mahlerProd_le hq P n))
  have hnhds : Set.Icc (-((|x| + 1) / 2)) ((|x| + 1) / 2) ∈ 𝓝 x :=
    Icc_mem_nhds (by linarith [neg_abs_le x]) (lt_of_le_of_lt (le_abs_self x) hxR)
  exact hcont.continuousAt hnhds

/-- `evalMahlerProdComplex q P` is continuous on the open complex unit disc for every `P : ℂ[X]`
whenever `2 ≤ q`. -/
theorem continuousOn_evalMahlerProdComplex {q : ℕ} [NeZero q] (hq : 2 ≤ q) (P : ℂ[X]) :
    ContinuousOn (evalMahlerProdComplex q P) (Metric.ball (0 : ℂ) 1) := by
  refine Metric.isOpen_ball.continuousOn_iff.mpr fun z hz ↦ ?_
  have hz_norm : ‖z‖ < 1 := by simpa using hz
  have hR0 : 0 ≤ (‖z‖ + 1) / 2 := by positivity
  have hR1 : (‖z‖ + 1) / 2 < 1 := by linarith
  have hzR : ‖z‖ < (‖z‖ + 1) / 2 := by linarith
  have hcont :
      ContinuousOn (evalMahlerProdComplex q P) (Metric.closedBall (0 : ℂ) ((‖z‖ + 1) / 2)) := by
    rw [funext (evalMahlerProdComplex_def q P)]
    refine continuousOn_tsum (fun n ↦ by fun_prop)
      (summable_coeff_absMajorantRealPoly_mul_pow hq P hR0 hR1) fun n w hw ↦ ?_
    have hwR : ‖w‖ ≤ (‖z‖ + 1) / 2 := by simpa using hw
    rw [norm_mul, norm_pow]
    exact mul_le_mul (norm_coeff_mahlerProd_le hq P n)
      (pow_le_pow_left₀ (norm_nonneg w) hwR n) (pow_nonneg (norm_nonneg w) n)
      ((norm_nonneg _).trans (norm_coeff_mahlerProd_le hq P n))
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simpa using hzR))

end AnalyticEvaluation

end PowerSeries
