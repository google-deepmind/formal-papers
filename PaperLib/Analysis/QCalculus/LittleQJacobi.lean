module

public import PaperLib.Analysis.QCalculus.HypergeomPoly

import Mathlib.Topology.Algebra.Polynomial

/-!
# Little $q$-Jacobi, Little $q$-Laguerre, and $q$-Bessel Polynomials

Reusable algebraic and analytic development of the **little $q$-Jacobi polynomials**
$p_n(x; a, b; q) = {}_2\phi_1(q^{-n}, a b q^{n+1}; a q; q, q x)$, the **little $q$-Laguerre
polynomials** $p_n(x; a; q) = p_n(x; a, 0; q)$, the **$q$-Bessel polynomials**
$y_n(x; b; q) = {}_2\phi_1(q^{-n}, b q^n; 0; q, q x)$, and the normalized little $q$-Jacobi
polynomials $(q^{-k+1}; q)_n p_n(x; q^{-k}, b; q)$ in `K[X]` over an arbitrary field `K`, with
real-parameter specializations, discrete orthogonality, contiguous relations, and $q$-Bessel
limits over `ℝ`:

1. **Definitions, coefficients, degrees, and leading signs**: `littleQJacobiPoly`,
   `littleQLaguerrePoly`, `qBesselPoly`, and `normalizedLittleQJacobiPoly`, with coefficient
   formulas, `n = 0, 1` evaluations, nonvanishing, exact degree and leading-coefficient formulas,
   and alternating sign `0 < (-1) ^ n * lc(p_n)` for $0 < q < 1$, $0 < a q < 1$, $b q < 1$.
2. **$q$-derivative and second-order $q$-difference equations**: `polyQDeriv_littleQJacobiPoly`,
   `littleQJacobiPoly_qDiffEq`, and `qBesselPoly_qDiffEq`.
3. **Discrete orthogonality on $\{q^k : k \in \mathbb{N}\}$ over `ℝ`**: `littleQJacobiWeight`,
   `littleQJacobiContWeight`, interpolation `littleQJacobiContWeight_pow`, positivity, moment
   summability, and orthogonality `tsum_littleQJacobiWeight_mul_eval_eq_zero` /
   `tsum_littleQJacobiWeight_mul_eval_poly_eq_zero`.
4. **Contiguous relations, three-term recurrence, and degree-2 Christoffel relation**:
   `littleQJacobiPoly_contiguous1` through `littleQJacobiPoly_contiguous4`,
   `littleQJacobiPoly_contiguous3_shift`, `littleQJacobiPoly_three_term`, and
   `littleQJacobiPoly_christoffel_two`.
5. **Limit to $q$-Bessel polynomials**: `tendsto_coeff_littleQJacobiPoly_qBessel` and
   `tendsto_eval_littleQJacobiPoly_qBessel` as $a \to 0^+$.
6. **Non-vacuity and sharpness witnesses**: concrete evaluations at $n = 1, q = 1/2, a = 1, b = -1$.

## Main declarations

* `QCalculus.littleQJacobiPoly`, `QCalculus.littleQLaguerrePoly`, `QCalculus.qBesselPoly`,
  `QCalculus.normalizedLittleQJacobiPoly`, `QCalculus.coeff_littleQJacobiPoly`,
  `QCalculus.coeff_littleQLaguerrePoly`, `QCalculus.coeff_qBesselPoly`,
  `QCalculus.coeff_normalizedLittleQJacobiPoly`, `QCalculus.natDegree_littleQJacobiPoly`,
  `QCalculus.natDegree_littleQJacobiPoly_real`, `QCalculus.leadingCoeff_littleQJacobiPoly`,
  `QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos`, `QCalculus.natDegree_qBesselPoly`,
  `QCalculus.natDegree_qBesselPoly_real`, `QCalculus.leadingCoeff_qBesselPoly`.
* `QCalculus.polyQDeriv_littleQJacobiPoly`, `QCalculus.littleQJacobiPoly_qDiffEq`,
  `QCalculus.qBesselPoly_qDiffEq`.
* `QCalculus.littleQJacobiWeight`, `QCalculus.littleQJacobiContWeight`,
  `QCalculus.littleQJacobiContWeight_pow`, `QCalculus.littleQJacobiWeight_pos`,
  `QCalculus.summable_littleQJacobiWeight_mul_pow`,
  `QCalculus.summable_littleQJacobiWeight_mul_eval`,
  `QCalculus.tsum_littleQJacobiWeight_mul_eval_eq_zero`,
  `QCalculus.tsum_littleQJacobiWeight_mul_eval_poly_eq_zero`.
* `QCalculus.littleQJacobiPoly_contiguous1`, `QCalculus.littleQJacobiPoly_contiguous2`,
  `QCalculus.littleQJacobiPoly_contiguous3`, `QCalculus.littleQJacobiPoly_contiguous3_shift`,
  `QCalculus.littleQJacobiPoly_contiguous4`, `QCalculus.littleQJacobiPoly_three_term`,
  `QCalculus.littleQJacobiPoly_christoffel_two`.
* `QCalculus.tendsto_coeff_littleQJacobiPoly_qBessel`,
  `QCalculus.tendsto_eval_littleQJacobiPoly_qBessel`.
* `QCalculus.littleQJacobiPoly_qDiffEq_witness_pos`,
  `QCalculus.littleQJacobiPoly_orthog_witness_pos`,
  `QCalculus.littleQJacobiPoly_orthog_diag_witness_neg`,
  `QCalculus.qBesselPoly_qDiffEq_witness_pos`,
  `QCalculus.qBesselPoly_qDiffEq_wrong_sign_witness_neg`.

## References

* Andrei Martinez-Finkelshtein, Rafael Morales, Daniel Perales, *Zeros of orthogonal little
  q-Jacobi polynomials: interlacing and monotonicity*, arXiv:2506.05492 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial Topology

namespace QCalculus

/-! ### Private algebraic and real-order helpers -/

section Helpers

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : R[X]) (c : R) (i : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff i = p.coeff i * c ^ i := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp₁, hp₂, add_mul]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply,
      Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; rfl
    · rw [zero_mul]

private lemma qPochhammer_ne_zero_of_le {K : Type*} [Field K] {a q : K} {m n : ℕ} (hmn : m ≤ n)
    (hn : TauCeti.qPochhammer a q n ≠ 0) : TauCeti.qPochhammer a q m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff] at hn ⊢
  exact fun k hk ↦ hn k (lt_of_lt_of_le hk hmn)

private lemma qPochhammer_factor_ne_zero {K : Type*} [Field K] {a q : K} {k n : ℕ} (hkn : k < n)
    (hn : TauCeti.qPochhammer a q n ≠ 0) : 1 - a * q ^ k ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm ((TauCeti.qPochhammer_ne_zero_iff.mp hn) k hkn))

private lemma qPochhammer_self_succ {R : Type*} [CommRing R] (q : R) (j : ℕ) :
    TauCeti.qPochhammer q q (j + 1) = TauCeti.qPochhammer q q j * (1 - q ^ (j + 1)) := by
  rw [TauCeti.qPochhammer_succ, ← pow_succ']

private lemma qPochhammer_inv_pow_succ_left {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n j : ℕ) :
    TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (j + 1) =
      (1 - (q ^ (n + 1))⁻¹) * TauCeti.qPochhammer ((q ^ n)⁻¹) q j := by
  rw [TauCeti.qPochhammer_succ']
  congr 2; rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq, mul_one]

private lemma qPochhammer_eq_div_succ {K : Type*} [Field K] {a q : K} {m : ℕ}
    (h : 1 - a * q ^ m ≠ 0) :
    TauCeti.qPochhammer a q m = TauCeti.qPochhammer a q (m + 1) / (1 - a * q ^ m) := by
  rw [TauCeti.qPochhammer_succ, mul_div_cancel_right₀ _ h]

private lemma qPochhammer_self_eq_div_succ {K : Type*} [Field K] {q : K} {m : ℕ}
    (h : 1 - q ^ (m + 1) ≠ 0) :
    TauCeti.qPochhammer q q m = TauCeti.qPochhammer q q (m + 1) / (1 - q ^ (m + 1)) := by
  rw [qPochhammer_self_succ, mul_div_cancel_right₀ _ h]

private lemma qPochhammer_inv_pow_ne_zero {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {n k : ℕ}
    (hkn : k ≤ n) (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    TauCeti.qPochhammer ((q ^ n)⁻¹) q k ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j hj h
  have hqn' : q ^ j = q ^ n := by
    simpa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hq)] using congrArg (fun t ↦ q ^ n * t) h
  have hqnj : q ^ (n - j) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero j hq)
    rw [← pow_add, Nat.add_sub_of_le (by omega), mul_one, hqn']
  have hfac := (TauCeti.qPochhammer_ne_zero_iff.mp hqn) (n - j - 1) (by omega)
  rw [← pow_succ', show n - j - 1 + 1 = n - j by omega] at hfac
  exact hfac hqnj

private lemma mul_pow_lt_one_of_lt_one {x q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : x < 1)
    (m : ℕ) : x * q ^ m < 1 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · exact (mul_nonpos_of_nonpos_of_nonneg hx0 (pow_nonneg hq₀.le m)).trans_lt zero_lt_one
  · exact (mul_le_of_le_one_right hx0.le (pow_le_one₀ hq₀.le hq₁.le)).trans_lt hx

private lemma ab_pow_lt_one {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (haq₀ : 0 < a * q)
    (haq₁ : a * q < 1) (hbq : b * q < 1) (m : ℕ) : a * b * q ^ (m + 2) < 1 := by
  rw [show a * b * q ^ (m + 2) = (a * q) * ((b * q) * q ^ m) by rw [pow_add, sq]; ring]
  have h2 := mul_pow_lt_one_of_lt_one hq₀ hq₁ hbq m
  rcases le_or_gt ((b * q) * q ^ m) 0 with hle | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos haq₀.le hle).trans_lt zero_lt_one
  · exact (mul_lt_mul_of_pos_left h2 haq₀).trans (by linarith)

private lemma neg_one_pow_mul_qPochhammer_inv_pow_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * TauCeti.qPochhammer ((q ^ n)⁻¹) q n := by
  rw [show (-1 : ℝ) ^ n * TauCeti.qPochhammer ((q ^ n)⁻¹) q n =
      ∏ k ∈ Finset.range n, (-1) * (1 - (q ^ n)⁻¹ * q ^ k) by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, TauCeti.qPochhammer_def]]
  refine Finset.prod_pos fun k hk ↦ ?_
  have h1 : 1 < (q ^ n)⁻¹ * q ^ k := by
    rw [lt_inv_mul_iff₀ (pow_pos hq₀ n), mul_one]
    exact pow_lt_pow_right_of_lt_one₀ hq₀ hq₁ (Finset.mem_range.mp hk)
  linarith

end Helpers

/-! ### Definitions, coefficients, degrees, and leading signs -/

section DefinitionsField

variable {K : Type*} [Field K]

/-- The little $q$-Jacobi polynomial
$p_n(x; a, b; q) = {}_2\phi_1(q^{-n}, a b q^{n + 1}; a q; q, q x) \in K[X]$ over a field `K`. -/
noncomputable def littleQJacobiPoly (n : ℕ) (a b q : K) : K[X] :=
  (phi21Poly n (a * b * q ^ (n + 1)) (a * q) q).comp (Polynomial.C q * Polynomial.X)

theorem littleQJacobiPoly_def (n : ℕ) (a b q : K) :
    littleQJacobiPoly n a b q =
      (phi21Poly n (a * b * q ^ (n + 1)) (a * q) q).comp (Polynomial.C q * Polynomial.X) := rfl

/-- The little $q$-Laguerre polynomial
$p_n(x; a; q) = p_n(x; a, 0; q) \in K[X]$ over a field `K`. -/
noncomputable def littleQLaguerrePoly (n : ℕ) (a q : K) : K[X] := littleQJacobiPoly n a 0 q

theorem littleQLaguerrePoly_def (n : ℕ) (a q : K) :
    littleQLaguerrePoly n a q = littleQJacobiPoly n a 0 q := rfl

/-- The $q$-Bessel polynomial
$y_n(x; b; q) = {}_2\phi_1(q^{-n}, b q^n; 0; q, q x) \in K[X]$ over a field `K`. -/
noncomputable def qBesselPoly (n : ℕ) (b q : K) : K[X] :=
  (phi21Poly n (b * q ^ n) 0 q).comp (Polynomial.C q * Polynomial.X)

theorem qBesselPoly_def (n : ℕ) (b q : K) :
    qBesselPoly n b q =
      (phi21Poly n (b * q ^ n) 0 q).comp (Polynomial.C q * Polynomial.X) := rfl

/-- The normalized little $q$-Jacobi polynomial $(q^{-k + 1}; q)_n p_n(x; q^{-k}, b; q) \in K[X]$,
regularized across the poles at $a = q^{-k}$ for $1 \le k \le n$. -/
noncomputable def normalizedLittleQJacobiPoly (n k : ℕ) (b q : K) : K[X] :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.monomial j
      ((TauCeti.qPochhammer ((q ^ n)⁻¹) q j / TauCeti.qPochhammer q q j) *
        TauCeti.qPochhammer (b * q ^ ((n : ℤ) - k + 1)) q j *
        TauCeti.qPochhammer (q ^ ((j : ℤ) - k + 1)) q (n - j) * q ^ j)

theorem normalizedLittleQJacobiPoly_def (n k : ℕ) (b q : K) :
    normalizedLittleQJacobiPoly n k b q =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.monomial j
          ((TauCeti.qPochhammer ((q ^ n)⁻¹) q j / TauCeti.qPochhammer q q j) *
            TauCeti.qPochhammer (b * q ^ ((n : ℤ) - k + 1)) q j *
            TauCeti.qPochhammer (q ^ ((j : ℤ) - k + 1)) q (n - j) * q ^ j) := rfl

@[simp, grind =]
theorem coeff_littleQJacobiPoly (n : ℕ) (a b q : K) (k : ℕ) :
    (littleQJacobiPoly n a b q).coeff k =
      if k ≤ n then
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (a * b * q ^ (n + 1)) q k /
            (TauCeti.qPochhammer (a * q) q k * TauCeti.qPochhammer q q k)) * q ^ k
      else 0 := by
  rw [littleQJacobiPoly_def, coeff_comp_C_mul_X, coeff_phi21Poly]; split_ifs <;> simp

@[simp, grind =]
theorem coeff_littleQLaguerrePoly (n : ℕ) (a q : K) (k : ℕ) :
    (littleQLaguerrePoly n a q).coeff k =
      if k ≤ n then
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q k /
            (TauCeti.qPochhammer (a * q) q k * TauCeti.qPochhammer q q k)) * q ^ k
      else 0 := by
  rw [littleQLaguerrePoly_def, coeff_littleQJacobiPoly]; split_ifs <;> simp

@[simp, grind =]
theorem coeff_qBesselPoly (n : ℕ) (b q : K) (k : ℕ) :
    (qBesselPoly n b q).coeff k =
      if k ≤ n then
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (b * q ^ n) q k /
            TauCeti.qPochhammer q q k) * q ^ k
      else 0 := by
  rw [qBesselPoly_def, coeff_comp_C_mul_X, coeff_phi21Poly]; split_ifs <;> simp

@[simp, grind =]
theorem coeff_normalizedLittleQJacobiPoly (n k : ℕ) (b q : K) (j : ℕ) :
    (normalizedLittleQJacobiPoly n k b q).coeff j =
      if j ≤ n then
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q j / TauCeti.qPochhammer q q j) *
          TauCeti.qPochhammer (b * q ^ ((n : ℤ) - k + 1)) q j *
          TauCeti.qPochhammer (q ^ ((j : ℤ) - k + 1)) q (n - j) * q ^ j
      else 0 := by
  rw [normalizedLittleQJacobiPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- For $q \ne 0$ and $j < k \le n$, the $j$-th coefficient of
`QCalculus.normalizedLittleQJacobiPoly n k b q` vanishes. -/
theorem coeff_normalizedLittleQJacobiPoly_eq_zero_of_lt {q : K} (hq : q ≠ 0) {n k j : ℕ}
    (hkn : k ≤ n) (hjk : j < k) (b : K) :
    (normalizedLittleQJacobiPoly n k b q).coeff j = 0 := by
  rw [coeff_normalizedLittleQJacobiPoly, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  have hzero : TauCeti.qPochhammer (q ^ ((j : ℤ) - k + 1)) q (n - j) = 0 := by
    refine TauCeti.qPochhammer_eq_zero_iff.mpr ⟨k - 1 - j, by omega, ?_⟩
    rw [← zpow_natCast q (k - 1 - j), ← zpow_add₀ hq,
      show (j : ℤ) - k + 1 + ((k - 1 - j : ℕ) : ℤ) = 0 by omega, zpow_zero]
  rw [hzero, mul_zero, zero_mul]

/-- Off the poles where $(q^{1 - k}; q)_n \ne 0$ (and $q \ne 0$),
`QCalculus.normalizedLittleQJacobiPoly n k b q` equals
$(q^{1 - k}; q)_n \, p_n(x; q^{-k}, b; q)$. -/
theorem normalizedLittleQJacobiPoly_eq_mul_littleQJacobiPoly {q : K} (hq : q ≠ 0) {n k : ℕ}
    (hk : TauCeti.qPochhammer (q ^ (1 - (k : ℤ))) q n ≠ 0) (b : K) :
    normalizedLittleQJacobiPoly n k b q =
      Polynomial.C (TauCeti.qPochhammer (q ^ (1 - (k : ℤ))) q n) *
        littleQJacobiPoly n ((q ^ k)⁻¹) b q := by
  ext j
  rw [coeff_normalizedLittleQJacobiPoly, Polynomial.coeff_C_mul, coeff_littleQJacobiPoly]
  split_ifs with hjn
  · have hadd : TauCeti.qPochhammer (q ^ (1 - (k : ℤ))) q n =
        TauCeti.qPochhammer (q ^ (1 - (k : ℤ))) q j *
          TauCeti.qPochhammer (q ^ ((j : ℤ) - k + 1)) q (n - j) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjn]
      rw [TauCeti.qPochhammer_add, ← zpow_natCast q j, ← zpow_add₀ hq,
        show 1 - (k : ℤ) + (j : ℤ) = (j : ℤ) - k + 1 by omega]
    have haq : (q ^ k)⁻¹ * q = q ^ (1 - (k : ℤ)) := by
      rw [zpow_sub₀ hq, zpow_one, zpow_natCast, div_eq_mul_inv, mul_comm]
    have hab : (q ^ k)⁻¹ * b * q ^ (n + 1) = b * q ^ ((n : ℤ) - k + 1) := by
      rw [zpow_add₀ hq, zpow_sub₀ hq, zpow_natCast, zpow_natCast, zpow_one, pow_succ]
      field_simp [hq, pow_ne_zero k hq]
    have hkj := qPochhammer_ne_zero_of_le hjn hk
    rw [hadd, haq, hab]
    by_cases hqq : TauCeti.qPochhammer q q j = 0
    · simp [hqq]
    · field_simp [hkj, hqq]
  · simp

private lemma coeff_littleQJacobiPoly_of_ne_zero {q : K} (hq : q ≠ 0) (n : ℕ) (a b : K) (k : ℕ) :
    (littleQJacobiPoly n a b q).coeff k =
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (a * b * q ^ (n + 1)) q k /
          (TauCeti.qPochhammer (a * q) q k * TauCeti.qPochhammer q q k)) * q ^ k := by
  rw [coeff_littleQJacobiPoly]
  split_ifs with hkn
  · rfl
  · rw [qPochhammer_inv_pow_eq_zero_of_lt hq (not_le.mp hkn), zero_mul, zero_div, zero_mul]

private lemma coeff_qBesselPoly_of_ne_zero {q : K} (hq : q ≠ 0) (n : ℕ) (b : K) (k : ℕ) :
    (qBesselPoly n b q).coeff k =
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (b * q ^ n) q k /
          TauCeti.qPochhammer q q k) * q ^ k := by
  rw [coeff_qBesselPoly]
  split_ifs with hkn
  · rfl
  · rw [qPochhammer_inv_pow_eq_zero_of_lt hq (not_le.mp hkn), zero_mul, zero_div, zero_mul]

@[simp] theorem littleQJacobiPoly_zero (a b q : K) : littleQJacobiPoly 0 a b q = 1 := by
  ext k; cases k <;> simp [Polynomial.coeff_one]

@[simp] theorem eval_littleQJacobiPoly_zero (n : ℕ) (a b q : K) :
    (littleQJacobiPoly n a b q).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]; simp

@[simp] theorem littleQLaguerrePoly_zero (a q : K) : littleQLaguerrePoly 0 a q = 1 :=
  littleQJacobiPoly_zero a 0 q

@[simp] theorem eval_littleQLaguerrePoly_zero (n : ℕ) (a q : K) :
    (littleQLaguerrePoly n a q).eval 0 = 1 := eval_littleQJacobiPoly_zero n a 0 q

@[simp] theorem qBesselPoly_zero (b q : K) : qBesselPoly 0 b q = 1 := by
  ext k; cases k <;> simp [Polynomial.coeff_one]

@[simp] theorem eval_qBesselPoly_zero (n : ℕ) (b q : K) : (qBesselPoly n b q).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]; simp

/-- Explicit degree-one little $q$-Jacobi polynomial for $q \ne 0$ and $q \ne 1$. -/
theorem littleQJacobiPoly_one {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (a b : K) :
    littleQJacobiPoly 1 a b q =
      1 - Polynomial.C ((1 - a * b * q ^ 2) / (1 - a * q)) * Polynomial.X := by
  ext k
  rcases k with _ | _ | k
  · simp
  · simp only [coeff_littleQJacobiPoly, le_refl, ↓reduceIte, pow_one, Polynomial.coeff_sub,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X, mul_one]
    rw [TauCeti.qPochhammer_one, TauCeti.qPochhammer_one, TauCeti.qPochhammer_one,
      TauCeti.qPochhammer_one, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    by_cases haq : 1 - a * q = 0
    · simp [haq]
    · field_simp [hq0, h1q, haq]; ring
  · simp [Polynomial.coeff_one]

/-- Explicit degree-one $q$-Bessel polynomial for $q \ne 0$ and $q \ne 1$. -/
theorem qBesselPoly_one {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (b : K) :
    qBesselPoly 1 b q = 1 - Polynomial.C (1 - b * q) * Polynomial.X := by
  ext k
  rcases k with _ | _ | k
  · simp
  · simp only [coeff_qBesselPoly, le_refl, ↓reduceIte, pow_one, Polynomial.coeff_sub,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X, mul_one]
    rw [TauCeti.qPochhammer_one, TauCeti.qPochhammer_one, TauCeti.qPochhammer_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    field_simp [hq0, h1q]; ring
  · simp [Polynomial.coeff_one]

/-- Every little $q$-Jacobi polynomial is nonzero (its constant term is `1`). -/
theorem littleQJacobiPoly_ne_zero (n : ℕ) (a b q : K) : littleQJacobiPoly n a b q ≠ 0 := by
  intro h; have := congrArg (Polynomial.eval 0) h; simp at this

/-- Every $q$-Bessel polynomial is nonzero (its constant term is `1`). -/
theorem qBesselPoly_ne_zero (n : ℕ) (b q : K) : qBesselPoly n b q ≠ 0 := by
  intro h; have := congrArg (Polynomial.eval 0) h; simp at this

/-- Degree upper bound `(littleQJacobiPoly n a b q).natDegree ≤ n`. -/
theorem natDegree_littleQJacobiPoly_le (n : ℕ) (a b q : K) :
    (littleQJacobiPoly n a b q).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk; simp [Nat.not_le_of_gt hk]

/-- Exact degree `(littleQJacobiPoly n a b q).natDegree = n` over a field `K` when $q \ne 0$,
$(q; q)_n \ne 0$, $(a q; q)_n \ne 0$, and $(a b q^{n + 1}; q)_n \ne 0$. -/
theorem natDegree_littleQJacobiPoly {q a b : K} (hq : q ≠ 0) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q n ≠ 0) (haq : TauCeti.qPochhammer (a * q) q n ≠ 0)
    (hab : TauCeti.qPochhammer (a * b * q ^ (n + 1)) q n ≠ 0) :
    (littleQJacobiPoly n a b q).natDegree = n := by
  apply le_antisymm (natDegree_littleQJacobiPoly_le n a b q)
  refine Polynomial.le_natDegree_of_ne_zero ?_
  simp only [coeff_littleQJacobiPoly, le_refl, ↓reduceIte]
  exact mul_ne_zero
    (div_ne_zero (mul_ne_zero (qPochhammer_inv_pow_ne_zero hq le_rfl hqn) hab)
      (mul_ne_zero haq hqn)) (pow_ne_zero n hq)

/-- Leading-coefficient formula for `QCalculus.littleQJacobiPoly` over a field `K`. -/
theorem leadingCoeff_littleQJacobiPoly {q a b : K} (hq : q ≠ 0) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q n ≠ 0) (haq : TauCeti.qPochhammer (a * q) q n ≠ 0)
    (hab : TauCeti.qPochhammer (a * b * q ^ (n + 1)) q n ≠ 0) :
    (littleQJacobiPoly n a b q).leadingCoeff =
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q n * TauCeti.qPochhammer (a * b * q ^ (n + 1)) q n /
          (TauCeti.qPochhammer (a * q) q n * TauCeti.qPochhammer q q n)) * q ^ n := by
  rw [Polynomial.leadingCoeff, natDegree_littleQJacobiPoly hq hqn haq hab]
  simp only [coeff_littleQJacobiPoly, le_refl, ↓reduceIte]

/-- Degree upper bound `(qBesselPoly n b q).natDegree ≤ n`. -/
theorem natDegree_qBesselPoly_le (n : ℕ) (b q : K) : (qBesselPoly n b q).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk; simp [Nat.not_le_of_gt hk]

/-- Exact degree `(qBesselPoly n b q).natDegree = n` over a field `K` when $q \ne 0$,
$(q; q)_n \ne 0$, and $(b q^n; q)_n \ne 0$. -/
theorem natDegree_qBesselPoly {q b : K} (hq : q ≠ 0) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q n ≠ 0) (hb : TauCeti.qPochhammer (b * q ^ n) q n ≠ 0) :
    (qBesselPoly n b q).natDegree = n := by
  apply le_antisymm (natDegree_qBesselPoly_le n b q)
  refine Polynomial.le_natDegree_of_ne_zero ?_
  simp only [coeff_qBesselPoly, le_refl, ↓reduceIte]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (qPochhammer_inv_pow_ne_zero hq le_rfl hqn) hb) hqn)
    (pow_ne_zero n hq)

/-- Leading-coefficient formula for `QCalculus.qBesselPoly` over a field `K`. -/
theorem leadingCoeff_qBesselPoly {q b : K} (hq : q ≠ 0) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q n ≠ 0) (hb : TauCeti.qPochhammer (b * q ^ n) q n ≠ 0) :
    (qBesselPoly n b q).leadingCoeff =
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q n * TauCeti.qPochhammer (b * q ^ n) q n /
          TauCeti.qPochhammer q q n) * q ^ n := by
  rw [Polynomial.leadingCoeff, natDegree_qBesselPoly hq hqn hb]
  simp only [coeff_qBesselPoly, le_refl, ↓reduceIte]

end DefinitionsField

section DefinitionsReal

private lemma qPochhammer_ab_pos {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (haq₀ : 0 < a * q)
    (haq₁ : a * q < 1) (hbq : b * q < 1) (n : ℕ) :
    0 < TauCeti.qPochhammer (a * b * q ^ (n + 1)) q n := by
  cases n with
  | zero => simp
  | succ m =>
    exact TauCeti.qPochhammer_pos (ab_pow_lt_one hq₀ hq₁ haq₀ haq₁ hbq m) hq₀.le hq₁.le (m + 1)

/-- Real-parameter degree formula: for $0 < q < 1$, $0 < a q < 1$, and $b q < 1$,
`(littleQJacobiPoly n a b q).natDegree = n`. -/
theorem natDegree_littleQJacobiPoly_real {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (haq₀ : 0 < a * q) (haq₁ : a * q < 1) (hbq : b * q < 1) (n : ℕ) :
    (littleQJacobiPoly n a b q).natDegree = n :=
  natDegree_littleQJacobiPoly hq₀.ne'
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
    (TauCeti.qPochhammer_pos haq₁ hq₀.le hq₁.le n).ne'
    (qPochhammer_ab_pos hq₀ hq₁ haq₀ haq₁ hbq n).ne'

/-- Alternating leading-coefficient sign of little $q$-Jacobi polynomials over `ℝ`: for
$0 < q < 1$, $0 < a q < 1$, and $b q < 1$,
`0 < (-1 : ℝ) ^ n * (littleQJacobiPoly n a b q).leadingCoeff`. -/
theorem mul_leadingCoeff_littleQJacobiPoly_pos {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (haq₀ : 0 < a * q) (haq₁ : a * q < 1) (hbq : b * q < 1) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * (littleQJacobiPoly n a b q).leadingCoeff := by
  have hqn := TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n
  have haq := TauCeti.qPochhammer_pos haq₁ hq₀.le hq₁.le n
  have hab := qPochhammer_ab_pos hq₀ hq₁ haq₀ haq₁ hbq n
  rw [leadingCoeff_littleQJacobiPoly hq₀.ne' hqn.ne' haq.ne' hab.ne',
    show (-1 : ℝ) ^ n * ((TauCeti.qPochhammer ((q ^ n)⁻¹) q n *
          TauCeti.qPochhammer (a * b * q ^ (n + 1)) q n /
        (TauCeti.qPochhammer (a * q) q n * TauCeti.qPochhammer q q n)) * q ^ n) =
      (((-1 : ℝ) ^ n * TauCeti.qPochhammer ((q ^ n)⁻¹) q n) *
          TauCeti.qPochhammer (a * b * q ^ (n + 1)) q n /
        (TauCeti.qPochhammer (a * q) q n * TauCeti.qPochhammer q q n)) * q ^ n by ring]
  exact mul_pos
    (div_pos (mul_pos (neg_one_pow_mul_qPochhammer_inv_pow_pos hq₀ hq₁ n) hab) (mul_pos haq hqn))
    (pow_pos hq₀ n)

/-- Real-parameter degree formula: for $0 < q < 1$ and $b < 0$,
`(qBesselPoly n b q).natDegree = n`. -/
theorem natDegree_qBesselPoly_real {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hb : b < 0) (n : ℕ) :
    (qBesselPoly n b q).natDegree = n :=
  natDegree_qBesselPoly hq₀.ne'
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
    (TauCeti.qPochhammer_pos (mul_pow_lt_one_of_lt_one hq₀ hq₁ (hb.trans zero_lt_one) n)
      hq₀.le hq₁.le n).ne'

/-- Alternating leading-coefficient sign of $q$-Bessel polynomials over `ℝ`: for $0 < q < 1$ and
$b < 0$, `0 < (-1 : ℝ) ^ n * (qBesselPoly n b q).leadingCoeff`. -/
theorem mul_leadingCoeff_qBesselPoly_pos {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hb : b < 0)
    (n : ℕ) : 0 < (-1 : ℝ) ^ n * (qBesselPoly n b q).leadingCoeff := by
  have hqn := TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n
  have hbn := TauCeti.qPochhammer_pos
    (mul_pow_lt_one_of_lt_one hq₀ hq₁ (hb.trans zero_lt_one) n) hq₀.le hq₁.le n
  rw [leadingCoeff_qBesselPoly hq₀.ne' hqn.ne' hbn.ne',
    show (-1 : ℝ) ^ n * ((TauCeti.qPochhammer ((q ^ n)⁻¹) q n *
          TauCeti.qPochhammer (b * q ^ n) q n / TauCeti.qPochhammer q q n) * q ^ n) =
      (((-1 : ℝ) ^ n * TauCeti.qPochhammer ((q ^ n)⁻¹) q n) *
          TauCeti.qPochhammer (b * q ^ n) q n / TauCeti.qPochhammer q q n) * q ^ n by ring]
  exact mul_pos
    (div_pos (mul_pos (neg_one_pow_mul_qPochhammer_inv_pow_pos hq₀ hq₁ n) hbn) hqn)
    (pow_pos hq₀ n)

end DefinitionsReal

/-! ### Polynomial $q$-derivative and second-order $q$-difference equations -/

section QDiffEq

variable {K : Type*} [Field K]

/-- Parameter-shifting polynomial $q$-derivative identity for `QCalculus.littleQJacobiPoly` over a
field `K`: for $q \ne 0$, $q \ne 1$, $1 - a q \ne 0$, and $(q; q)_{n + 1} \ne 0$,
`QAnalogue.polyQDeriv q (littleQJacobiPoly (n + 1) a b q)` shifts $n + 1 \mapsto n$ and
$(a, b) \mapsto (q a, q b)$. -/
theorem polyQDeriv_littleQJacobiPoly {q a : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {n : ℕ}
    (haq : 1 - a * q ≠ 0) (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) (b : K) :
    QAnalogue.polyQDeriv q (littleQJacobiPoly (n + 1) a b q) =
      Polynomial.C (q * ((1 - (q ^ (n + 1))⁻¹) * (1 - a * b * q ^ (n + 2))) /
          ((1 - q) * (1 - a * q))) *
        littleQJacobiPoly n (q * a) (q * b) q := by
  rw [littleQJacobiPoly_def, polyQDeriv_comp_C_mul_X, polyQDeriv_phi21Poly hq0 hq1 hqn _ haq,
    Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc, ← map_mul, littleQJacobiPoly_def]
  congr 1
  · congr 1; ring
  · congr 2 <;> ring

private lemma littleQJacobiPoly_qDiffEq_poly {q a : K} (hq : q ≠ 0) {n : ℕ}
    (haq : TauCeti.qPochhammer (a * q) q n ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0) (b : K) :
    Polynomial.C a * (1 - Polynomial.C (b * q) * Polynomial.X) *
        ((littleQJacobiPoly n a b q).comp (Polynomial.C q * Polynomial.X) -
          littleQJacobiPoly n a b q) +
      (1 - Polynomial.X) *
        ((littleQJacobiPoly n a b q).comp (Polynomial.C q⁻¹ * Polynomial.X) -
          littleQJacobiPoly n a b q) =
      Polynomial.C (-(q ^ n)⁻¹ * (1 - q ^ n) * (1 - a * b * q ^ (n + 1))) * Polynomial.X *
        littleQJacobiPoly n a b q := by
  ext k
  set p := littleQJacobiPoly n a b q
  simp only [Polynomial.coeff_add, mul_sub, sub_mul, one_mul, mul_one, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, mul_assoc]
  cases k with
  | zero => simp
  | succ j =>
    simp only [Polynomial.coeff_X_mul, coeff_comp_C_mul_X]
    by_cases hjn : j ≤ n
    · have hrel : p.coeff (j + 1) * (a * (q ^ (j + 1) - 1) + (q⁻¹) ^ (j + 1) - 1) =
          p.coeff j * (q⁻¹) ^ j * (1 - (q ^ n)⁻¹ * q ^ j) *
            (1 - a * b * q ^ (n + 1) * q ^ j) := by
        rw [coeff_littleQJacobiPoly_of_ne_zero hq, coeff_littleQJacobiPoly_of_ne_zero hq]
        by_cases hjlt : j < n
        · have h1aq : 1 - a * q * q ^ j ≠ 0 := qPochhammer_factor_ne_zero hjlt haq
          have h1q : 1 - q ^ (j + 1) ≠ 0 := by
            have := qPochhammer_factor_ne_zero hjlt hqn; rwa [← pow_succ'] at this
          have haq_j := qPochhammer_ne_zero_of_le (by omega : j ≤ n) haq
          have hqq_j := qPochhammer_ne_zero_of_le (by omega : j ≤ n) hqn
          rw [TauCeti.qPochhammer_succ ((q ^ n)⁻¹), TauCeti.qPochhammer_succ (a * b * q ^ (n + 1)),
            TauCeti.qPochhammer_succ (a * q), qPochhammer_self_succ, inv_pow, inv_pow]
          have h1 : a * (q ^ (j + 1) - 1) + (q ^ (j + 1))⁻¹ - 1 =
              (q ^ (j + 1))⁻¹ * (1 - a * q * q ^ j) * (1 - q ^ (j + 1)) := by
            rw [pow_succ q j]; field_simp [hq, pow_ne_zero j hq]; ring
          rw [h1]
          field_simp [haq_j, hqq_j, h1aq, h1q, hq, pow_ne_zero j hq, pow_ne_zero (j + 1) hq]
          have h1aq' : 1 - q ^ j * a * q ≠ 0 := by rwa [show q ^ j * a * q = a * q * q ^ j by ring]
          exact mul_div_cancel_right₀ _ h1aq'
        · have hjeq : j = n := by omega
          subst hjeq
          rw [qPochhammer_inv_pow_eq_zero_of_lt hq (Nat.lt_succ_self j),
            inv_mul_cancel₀ (pow_ne_zero j hq)]
          simp
      have hmid : (q⁻¹) ^ j * (1 - (q ^ n)⁻¹ * q ^ j) * (1 - a * b * q ^ (n + 1) * q ^ j) -
          (a * b * q * (q ^ j - 1) + (q⁻¹) ^ j - 1) =
          -(q ^ n)⁻¹ * (1 - q ^ n) * (1 - a * b * q ^ (n + 1)) := by
        rw [inv_pow, pow_succ q n]; field_simp [pow_ne_zero j hq, pow_ne_zero n hq]; ring
      linear_combination hrel + p.coeff j * hmid
    · simp only [p, coeff_littleQJacobiPoly, show ¬ j + 1 ≤ n by omega, hjn, ↓reduceIte]; ring

/-- Second-order $q$-difference equation for `QCalculus.littleQJacobiPoly` over a field `K`:
for $q \ne 0$, $(a q; q)_n \ne 0$, $(q; q)_n \ne 0$, and every $x \in K$,
$a (1 - b q x) (p_n(q x) - p_n(x)) + (1 - x) (p_n(q^{-1} x) - p_n(x))
= -q^{-n} (1 - q^n) (1 - a b q^{n + 1}) x \, p_n(x)$. -/
theorem littleQJacobiPoly_qDiffEq {q a : K} (hq : q ≠ 0) {n : ℕ}
    (haq : TauCeti.qPochhammer (a * q) q n ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0) (b x : K) :
    a * (1 - b * q * x) *
        ((littleQJacobiPoly n a b q).eval (q * x) - (littleQJacobiPoly n a b q).eval x) +
      (1 - x) *
        ((littleQJacobiPoly n a b q).eval (q⁻¹ * x) - (littleQJacobiPoly n a b q).eval x) =
      -(q ^ n)⁻¹ * (1 - q ^ n) * (1 - a * b * q ^ (n + 1)) * x *
        (littleQJacobiPoly n a b q).eval x := by
  have h := congrArg (Polynomial.eval x) (littleQJacobiPoly_qDiffEq_poly hq haq hqn b)
  simpa [Polynomial.eval_comp] using h

private lemma qBesselPoly_qDiffEq_poly {q : K} (hq : q ≠ 0) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q n ≠ 0) (b : K) :
    (1 - Polynomial.C ((q ^ n)⁻¹ + b * q ^ n) * Polynomial.X) * qBesselPoly n b q =
      Polynomial.C (-b) * Polynomial.X * (qBesselPoly n b q).comp (Polynomial.C q * Polynomial.X) +
      (1 - Polynomial.X) * (qBesselPoly n b q).comp (Polynomial.C q⁻¹ * Polynomial.X) := by
  ext k
  set p := qBesselPoly n b q
  simp only [sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    mul_assoc]
  cases k with
  | zero => simp
  | succ j =>
    simp only [Polynomial.coeff_X_mul, coeff_comp_C_mul_X]
    by_cases hjn : j ≤ n
    · have hrel : p.coeff (j + 1) * (1 - (q⁻¹) ^ (j + 1)) =
          -p.coeff j * (q⁻¹) ^ j * (1 - (q ^ n)⁻¹ * q ^ j) * (1 - b * q ^ n * q ^ j) := by
        rw [coeff_qBesselPoly_of_ne_zero hq, coeff_qBesselPoly_of_ne_zero hq]
        by_cases hjlt : j < n
        · have h1q : 1 - q ^ (j + 1) ≠ 0 := by
            have := qPochhammer_factor_ne_zero hjlt hqn; rwa [← pow_succ'] at this
          have hqq := qPochhammer_ne_zero_of_le (by omega : j ≤ n) hqn
          rw [TauCeti.qPochhammer_succ ((q ^ n)⁻¹), TauCeti.qPochhammer_succ (b * q ^ n),
            qPochhammer_self_succ, inv_pow, inv_pow]
          have h1 : 1 - (q ^ (j + 1))⁻¹ = -(q ^ (j + 1))⁻¹ * (1 - q ^ (j + 1)) := by
            field_simp [pow_ne_zero (j + 1) hq]; ring
          rw [h1]
          field_simp [hqq, h1q, hq, pow_ne_zero j hq, pow_ne_zero (j + 1) hq]
        · have hjeq : j = n := by omega
          subst hjeq
          rw [qPochhammer_inv_pow_eq_zero_of_lt hq (Nat.lt_succ_self j),
            inv_mul_cancel₀ (pow_ne_zero j hq)]
          simp
      have hmid : -(q⁻¹) ^ j * (1 - (q ^ n)⁻¹ * q ^ j) * (1 - b * q ^ n * q ^ j) =
          ((q ^ n)⁻¹ + b * q ^ n) - b * q ^ j - (q⁻¹) ^ j := by
        rw [inv_pow]; field_simp [pow_ne_zero j hq, pow_ne_zero n hq]; ring
      linear_combination hrel + p.coeff j * hmid
    · simp only [p, coeff_qBesselPoly, show ¬ j + 1 ≤ n by omega, hjn, ↓reduceIte]; ring

/-- Second-order $q$-difference equation for `QCalculus.qBesselPoly` over a field `K`:
for $q \ne 0$, $(q; q)_n \ne 0$, and every $x \in K$,
$(1 - (q^{-n} + b q^n) x) y_n(x) = -b x \, y_n(q x) + (1 - x) y_n(q^{-1} x)$. -/
theorem qBesselPoly_qDiffEq {q : K} (hq : q ≠ 0) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q n ≠ 0) (b x : K) :
    (1 - ((q ^ n)⁻¹ + b * q ^ n) * x) * (qBesselPoly n b q).eval x =
      -b * x * (qBesselPoly n b q).eval (q * x) +
      (1 - x) * (qBesselPoly n b q).eval (q⁻¹ * x) := by
  have h := congrArg (Polynomial.eval x) (qBesselPoly_qDiffEq_poly hq hqn b)
  simpa [Polynomial.eval_comp] using h

end QDiffEq

/-! ### Discrete orthogonality of little $q$-Jacobi polynomials on $\{q^k : k \in \mathbb{N}\}$ -/

section Orthogonality

/-- Discrete orthogonality weight $w_k(a, b; q) = \frac{(b q; q)_k}{(q; q)_k} (a q)^k$ of the
little $q$-Jacobi polynomials at the lattice point $x = q^k$. -/
noncomputable def littleQJacobiWeight (a b q : ℝ) (k : ℕ) : ℝ :=
  (TauCeti.qPochhammer (b * q) q k / TauCeti.qPochhammer q q k) * (a * q) ^ k

theorem littleQJacobiWeight_def (a b q : ℝ) (k : ℕ) :
    littleQJacobiWeight a b q k =
      (TauCeti.qPochhammer (b * q) q k / TauCeti.qPochhammer q q k) * (a * q) ^ k := rfl

/-- Continuous weight function
$W(x; a, b; q) = \frac{(b q; q)_\infty (x q; q)_\infty}{(b x q; q)_\infty (q; q)_\infty}
x a^{\log x / \log q}$ interpolating `QCalculus.littleQJacobiWeight` at $x = q^k$. -/
noncomputable def littleQJacobiContWeight (a b q x : ℝ) : ℝ :=
  (TauCeti.qPochhammerInf (b * q) q * TauCeti.qPochhammerInf (x * q) q /
      (TauCeti.qPochhammerInf (b * x * q) q * TauCeti.qPochhammerInf q q)) *
    x * a ^ (Real.log x / Real.log q)

theorem littleQJacobiContWeight_def (a b q x : ℝ) :
    littleQJacobiContWeight a b q x =
      (TauCeti.qPochhammerInf (b * q) q * TauCeti.qPochhammerInf (x * q) q /
          (TauCeti.qPochhammerInf (b * x * q) q * TauCeti.qPochhammerInf q q)) *
        x * a ^ (Real.log x / Real.log q) := rfl

/-- Interpolation identity: for $0 < q < 1$, $0 < a$, $b q < 1$, and $k \in \mathbb{N}$,
`littleQJacobiContWeight a b q (q ^ k) = littleQJacobiWeight a b q k`. -/
theorem littleQJacobiContWeight_pow {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (ha : 0 < a)
    (hb : b * q < 1) (k : ℕ) :
    littleQJacobiContWeight a b q (q ^ k) = littleQJacobiWeight a b q k := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq₀.le]; exact hq₁
  have hpow : a ^ (Real.log (q ^ k) / Real.log q) = a ^ k := by
    rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_neg hq₀ hq₁).ne, Real.rpow_def_of_pos ha,
      mul_comm, Real.exp_natCast_mul, Real.exp_log ha]
  have hbq_inf : TauCeti.qPochhammerInf (b * q * q ^ k) q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hnorm fun m hm ↦ ?_
    have hlt : b * q * q ^ k * q ^ m < 1 := by
      rw [mul_assoc, ← pow_add]; exact mul_pow_lt_one_of_lt_one hq₀ hq₁ hb (k + m)
    exact hlt.ne hm
  have hq_inf : TauCeti.qPochhammerInf (q * q ^ k) q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm ?_
    rw [Real.norm_of_nonneg (mul_nonneg hq₀.le (pow_nonneg hq₀.le k))]
    exact mul_pow_lt_one_of_lt_one hq₀ hq₁ hq₁ k
  have hqq := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le k).ne'
  rw [littleQJacobiContWeight_def, littleQJacobiWeight_def, hpow,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hnorm (b * q) k,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hnorm q k,
    show q ^ k * q = q * q ^ k by ring,
    show b * q ^ k * q = b * q * q ^ k by ring, mul_pow]
  field_simp [hbq_inf, hq_inf, hqq]

/-- Strict positivity of `QCalculus.littleQJacobiWeight` for $0 < q < 1$, $0 < a q$, and
$b q < 1$. -/
theorem littleQJacobiWeight_pos {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (haq₀ : 0 < a * q)
    (hb : b * q < 1) (k : ℕ) : 0 < littleQJacobiWeight a b q k :=
  mul_pos
    (div_pos (TauCeti.qPochhammer_pos hb hq₀.le hq₁.le k)
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le k))
    (pow_pos haq₀ k)

private lemma tendsto_qPochhammer_div_self {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Filter.Tendsto (fun k : ℕ ↦ TauCeti.qPochhammer (b * q) q k / TauCeti.qPochhammer q q k)
      Filter.atTop (𝓝 (TauCeti.qPochhammerInf (b * q) q / TauCeti.qPochhammerInf q q)) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq₀.le]; exact hq₁
  exact (TauCeti.tendsto_qPochhammer hnorm (b * q)).div (TauCeti.tendsto_qPochhammer hnorm q)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm hnorm)

/-- Absolute moment summability of `QCalculus.littleQJacobiWeight` for $0 < q < 1$,
$0 < a q < 1$, and $b q < 1$. -/
theorem summable_littleQJacobiWeight_mul_pow {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (haq₀ : 0 < a * q) (haq₁ : a * q < 1) (hb : b * q < 1) (m : ℕ) :
    Summable (fun k : ℕ ↦ littleQJacobiWeight a b q k * |(q ^ k : ℝ)| ^ m) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp
    (Metric.isBounded_range_of_tendsto _ (tendsto_qPochhammer_div_self (b := b) hq₀ hq₁))
  let M : ℝ := |TauCeti.qPochhammer (b * q) q 0 / TauCeti.qPochhammer q q 0| + C
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (littleQJacobiWeight_pos hq₀ hq₁ haq₀ hb k).le (by positivity))
    (fun k ↦ ?_) ((summable_geometric_of_lt_one haq₀.le haq₁).mul_left M)
  have hratio : TauCeti.qPochhammer (b * q) q k / TauCeti.qPochhammer q q k ≤ M := by
    have hd := hC k 0; rw [Real.dist_eq] at hd
    have := abs_sub_abs_le_abs_sub
      (TauCeti.qPochhammer (b * q) q k / TauCeti.qPochhammer q q k)
      (TauCeti.qPochhammer (b * q) q 0 / TauCeti.qPochhammer q q 0)
    have hle := le_abs_self (TauCeti.qPochhammer (b * q) q k / TauCeti.qPochhammer q q k)
    linarith
  have hpow : |(q ^ k : ℝ)| ^ m ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hq₀.le k)]
    exact pow_le_one₀ (pow_nonneg hq₀.le k) (pow_le_one₀ hq₀.le hq₁.le)
  calc
    littleQJacobiWeight a b q k * |(q ^ k : ℝ)| ^ m
        ≤ littleQJacobiWeight a b q k * 1 :=
          mul_le_mul_of_nonneg_left hpow (littleQJacobiWeight_pos hq₀ hq₁ haq₀ hb k).le
    _ = (TauCeti.qPochhammer (b * q) q k / TauCeti.qPochhammer q q k) * (a * q) ^ k := by
          rw [mul_one, littleQJacobiWeight_def]
    _ ≤ M * (a * q) ^ k := mul_le_mul_of_nonneg_right hratio (pow_nonneg haq₀.le k)

/-- Summability of `littleQJacobiWeight a b q k * P.eval (q ^ k)` for any polynomial `P : ℝ[X]`
when $0 < q < 1$, $0 < a q < 1$, and $b q < 1$. -/
theorem summable_littleQJacobiWeight_mul_eval {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (haq₀ : 0 < a * q) (haq₁ : a * q < 1) (hb : b * q < 1) (P : ℝ[X]) :
    Summable (fun k : ℕ ↦ littleQJacobiWeight a b q k * P.eval (q ^ k)) := by
  have heq : (fun k : ℕ ↦ littleQJacobiWeight a b q k * P.eval (q ^ k)) =
      fun k ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * (littleQJacobiWeight a b q k * |(q ^ k : ℝ)| ^ i) := by
    ext k
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (pow_nonneg hq₀.le k)]; ring
  rw [heq]
  exact summable_sum fun i _ ↦
    (summable_littleQJacobiWeight_mul_pow hq₀ hq₁ haq₀ haq₁ hb i).mul_left (P.coeff i)

/-- Discrete orthogonality of little $q$-Jacobi polynomials over `ℝ`: for $0 < q < 1$,
$0 < a q < 1$, $b q < 1$, and $m \ne n$,
$\sum_{k = 0}^\infty w_k(a, b; q) p_m(q^k; a, b; q) p_n(q^k; a, b; q) = 0$. -/
theorem tsum_littleQJacobiWeight_mul_eval_eq_zero {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (haq₀ : 0 < a * q) (haq₁ : a * q < 1) (hb : b * q < 1) {m n : ℕ} (hmn : m ≠ n) :
    ∑' k : ℕ, littleQJacobiWeight a b q k *
        (littleQJacobiPoly m a b q).eval (q ^ k) *
        (littleQJacobiPoly n a b q).eval (q ^ k) = 0 := by
  set w : ℕ → ℝ := littleQJacobiWeight a b q
  set pm := littleQJacobiPoly m a b q
  set pn := littleQJacobiPoly n a b q
  set lam : ℕ → ℝ := fun r ↦ -(q ^ r)⁻¹ * (1 - q ^ r) * (1 - a * b * q ^ (r + 1))
  set B : ℕ → ℝ := fun k ↦ w k * (a * (1 - b * q ^ (k + 1)) / q ^ k)
  set D : ℕ → ℝ := fun k ↦
    B k * (pm.eval (q ^ (k + 1)) * pn.eval (q ^ k) - pm.eval (q ^ k) * pn.eval (q ^ (k + 1)))
  have hstep : ∀ k : ℕ, w (k + 1) * ((1 - q ^ (k + 1)) / q ^ (k + 1)) = B k := by
    intro k
    have hqq := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le k).ne'
    have h1q : 1 - q ^ (k + 1) ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero k)).ne'
    simp only [B, w, littleQJacobiWeight_def, TauCeti.qPochhammer_succ (b * q),
      qPochhammer_self_succ]
    field_simp [hqq, h1q, hq₀.ne', pow_ne_zero k hq₀.ne', pow_ne_zero (k + 1) hq₀.ne']
    rw [pow_succ (q * a) k, pow_succ q k]; ring
  have hdeq : ∀ r k : ℕ,
      B k * ((littleQJacobiPoly r a b q).eval (q ^ (k + 1)) -
          (littleQJacobiPoly r a b q).eval (q ^ k)) +
        w k * ((1 - q ^ k) / q ^ k) *
          ((littleQJacobiPoly r a b q).eval (q⁻¹ * q ^ k) -
            (littleQJacobiPoly r a b q).eval (q ^ k)) =
      lam r * w k * (littleQJacobiPoly r a b q).eval (q ^ k) := by
    intro r k
    have hqeq := littleQJacobiPoly_qDiffEq hq₀.ne'
      (TauCeti.qPochhammer_pos haq₁ hq₀.le hq₁.le r).ne'
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le r).ne' b (q ^ k)
    rw [show q * q ^ k = q ^ (k + 1) by rw [pow_succ'],
      show b * q * q ^ k = b * q ^ (k + 1) by rw [mul_assoc, pow_succ']] at hqeq
    have hmul := congrArg (fun t ↦ (w k / q ^ k) * t) hqeq
    simp only [B, lam]
    field_simp [pow_ne_zero k hq₀.ne'] at hmul ⊢; linarith
  have hdiff0 : (lam m - lam n) * w 0 * pm.eval (q ^ 0) * pn.eval (q ^ 0) = D 0 := by
    have hm0 := hdeq m 0
    have hn0 := hdeq n 0
    simp only [pow_zero, sub_self, zero_div, mul_zero, zero_mul, add_zero] at hm0 hn0
    change (lam m - lam n) * w 0 * pm.eval 1 * pn.eval 1 =
      B 0 * (pm.eval (q ^ (0 + 1)) * pn.eval 1 - pm.eval 1 * pn.eval (q ^ (0 + 1)))
    linear_combination -hm0 * pn.eval 1 + hn0 * pm.eval 1
  have hdiffS : ∀ k : ℕ,
      (lam m - lam n) * w (k + 1) * pm.eval (q ^ (k + 1)) * pn.eval (q ^ (k + 1)) =
        D (k + 1) - D k := by
    intro k
    have hm1 := hdeq m (k + 1)
    have hn1 := hdeq n (k + 1)
    rw [show q⁻¹ * q ^ (k + 1) = q ^ k by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq₀.ne', one_mul], hstep k] at hm1 hn1
    change (lam m - lam n) * w (k + 1) * pm.eval (q ^ (k + 1)) * pn.eval (q ^ (k + 1)) =
      B (k + 1) * (pm.eval (q ^ (k + 1 + 1)) * pn.eval (q ^ (k + 1)) -
        pm.eval (q ^ (k + 1)) * pn.eval (q ^ (k + 1 + 1))) -
      B k * (pm.eval (q ^ (k + 1)) * pn.eval (q ^ k) - pm.eval (q ^ k) * pn.eval (q ^ (k + 1)))
    linear_combination -hm1 * pn.eval (q ^ (k + 1)) + hn1 * pm.eval (q ^ (k + 1))
  have hsum : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + 1), (lam m - lam n) * (w k * pm.eval (q ^ k) * pn.eval (q ^ k)) =
        D N := by
    intro N
    induction N with
    | zero => simpa [mul_assoc] using hdiff0
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show (lam m - lam n) * (w (N + 1) * pm.eval (q ^ (N + 1)) *
          pn.eval (q ^ (N + 1))) =
        (lam m - lam n) * w (N + 1) * pm.eval (q ^ (N + 1)) * pn.eval (q ^ (N + 1)) by ring,
        hdiffS N]; ring
  have hD_eq : ∀ N : ℕ,
      D N = w N * a * (1 - b * q ^ (N + 1)) * (1 - q) *
        (pm.eval (q ^ N) * (QAnalogue.polyQDeriv q pn).eval (q ^ N) -
          pn.eval (q ^ N) * (QAnalogue.polyQDeriv q pm).eval (q ^ N)) := fun N ↦ by
    have hdm := congrArg (Polynomial.eval (q ^ N)) (QAnalogue.one_sub_mul_X_mul_polyQDeriv q pm)
    have hdn := congrArg (Polynomial.eval (q ^ N)) (QAnalogue.one_sub_mul_X_mul_polyQDeriv q pn)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
      QAnalogue.eval_polyQScale, ← pow_succ'] at hdm hdn
    simp only [D, B]; field_simp [pow_ne_zero N hq₀.ne']
    linear_combination -w N * a * (1 - b * q ^ (N + 1)) *
      (pm.eval (q ^ N) * hdn - pn.eval (q ^ N) * hdm)
  have hq_tend : Filter.Tendsto (fun N : ℕ ↦ q ^ N) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁
  have hw_tend : Filter.Tendsto w Filter.atTop (𝓝 0) := by
    have h := (tendsto_qPochhammer_div_self (b := b) hq₀ hq₁).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one haq₀.le haq₁)
    rw [mul_zero] at h; exact h.congr fun k ↦ (littleQJacobiWeight_def a b q k).symm
  have hD_tend : Filter.Tendsto D Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ 1 - b * q ^ (N + 1)) Filter.atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        ((hq_tend.comp (Filter.tendsto_add_atTop_nat 1)).const_mul b)
    have hpoly : ∀ P : ℝ[X],
        Filter.Tendsto (fun N : ℕ ↦ P.eval (q ^ N)) Filter.atTop (𝓝 (P.eval 0)) := fun P ↦
      (P.continuous.tendsto 0).comp hq_tend
    have hfac := (((hw_tend.mul_const a).mul h1).mul_const (1 - q)).mul
      (((hpoly pm).mul (hpoly (QAnalogue.polyQDeriv q pn))).sub
        ((hpoly pn).mul (hpoly (QAnalogue.polyQDeriv q pm))))
    rw [zero_mul, zero_mul, zero_mul, zero_mul] at hfac
    exact hfac.congr fun N ↦ (hD_eq N).symm
  have hsumm : Summable (fun k : ℕ ↦ w k * pm.eval (q ^ k) * pn.eval (q ^ k)) := by
    simpa [w, Polynomial.eval_mul, mul_assoc] using
      summable_littleQJacobiWeight_mul_eval hq₀ hq₁ haq₀ haq₁ hb (pm * pn)
  have hsum_tend : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        (lam m - lam n) * (w k * pm.eval (q ^ k) * pn.eval (q ^ k)))
      Filter.atTop (𝓝 ((lam m - lam n) * ∑' k : ℕ, w k * pm.eval (q ^ k) * pn.eval (q ^ k))) := by
    have h := (hsumm.mul_left (lam m - lam n)).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)
    rw [tsum_mul_left] at h; exact h
  have hmul_zero : (lam m - lam n) * ∑' k : ℕ, w k * pm.eval (q ^ k) * pn.eval (q ^ k) = 0 :=
    tendsto_nhds_unique hsum_tend (hD_tend.congr fun N ↦ (hsum N).symm)
  have hlam_ne : lam m - lam n ≠ 0 := by
    have hfact : lam m - lam n =
        (q ^ m - q ^ n) * (q ^ (m + n))⁻¹ * (1 - a * b * q ^ (m + n + 1)) := by
      simp only [lam, pow_add, pow_succ]
      field_simp [pow_ne_zero m hq₀.ne', pow_ne_zero n hq₀.ne']; ring
    rw [hfact]
    have hqmn : q ^ m ≠ q ^ n := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · exact (pow_lt_pow_right_of_lt_one₀ hq₀ hq₁ hlt).ne'
      · exact (pow_lt_pow_right_of_lt_one₀ hq₀ hq₁ hgt).ne
    have hab1 : a * b * q ^ (m + n + 1) < 1 := by
      rw [show m + n + 1 = (m + n - 1) + 2 by omega]
      exact ab_pow_lt_one hq₀ hq₁ haq₀ haq₁ hb (m + n - 1)
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hqmn) (inv_ne_zero (pow_ne_zero _ hq₀.ne')))
      (sub_ne_zero.mpr hab1.ne')
  exact (mul_eq_zero.mp hmul_zero).resolve_left hlam_ne

/-- Discrete orthogonality of `QCalculus.littleQJacobiPoly n a b q` against every lower-degree
polynomial `Q : ℝ[X]` with `Q.degree < n` for $0 < q < 1$, $0 < a q < 1$, and $b q < 1$. -/
theorem tsum_littleQJacobiWeight_mul_eval_poly_eq_zero {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (haq₀ : 0 < a * q) (haq₁ : a * q < 1) (hb : b * q < 1) {n : ℕ} {Q : ℝ[X]}
    (hQ : Q.degree < n) :
    ∑' k : ℕ, littleQJacobiWeight a b q k *
      ((littleQJacobiPoly n a b q * Q).eval (q ^ k)) = 0 := by
  suffices h : ∀ m : ℕ, m ≤ n → ∀ P : ℝ[X], P.degree < m →
      ∑' k : ℕ, littleQJacobiWeight a b q k *
        ((littleQJacobiPoly n a b q * P).eval (q ^ k)) = 0 from h n le_rfl Q hQ
  intro m
  induction m with
  | zero =>
    intro _ P hP
    have hP0 : P = 0 := by
      ext j; rw [Polynomial.coeff_zero]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (hP.trans_le (WithBot.coe_le_coe.mpr (Nat.zero_le j)))
    simp [hP0]
  | succ m ih =>
    intro hmn P hP
    set pm := littleQJacobiPoly m a b q
    have hdeg_m : pm.natDegree = m := natDegree_littleQJacobiPoly_real hq₀ hq₁ haq₀ haq₁ hb m
    have hlc : pm.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (littleQJacobiPoly_ne_zero m a b q)
    set c : ℝ := P.coeff m / pm.leadingCoeff
    set R : ℝ[X] := P - Polynomial.C c * pm
    have hRdeg : R.degree < m := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hj with rfl | hmj
      · rw [show pm.coeff m = pm.leadingCoeff by rw [Polynomial.leadingCoeff, hdeg_m],
          div_mul_cancel₀ _ hlc, sub_self]
      · have hPj : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_degree_lt
          (hP.trans_le (WithBot.coe_le_coe.mpr (Nat.succ_le_of_lt hmj)))
        have hpmj : pm.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hPj, hpmj, mul_zero, sub_zero]
    have hsplit : (fun k : ℕ ↦
        littleQJacobiWeight a b q k * ((littleQJacobiPoly n a b q * P).eval (q ^ k))) =
      fun k ↦
        littleQJacobiWeight a b q k * ((littleQJacobiPoly n a b q * R).eval (q ^ k)) +
        c * (littleQJacobiWeight a b q k *
          (littleQJacobiPoly n a b q).eval (q ^ k) * pm.eval (q ^ k)) := by
      ext k; rw [show P = R + Polynomial.C c * pm by simp [R]]
      simp [Polynomial.eval_mul, Polynomial.eval_add]; ring
    rw [hsplit, Summable.tsum_add
      (summable_littleQJacobiWeight_mul_eval hq₀ hq₁ haq₀ haq₁ hb _)
      (by simpa [Polynomial.eval_mul, mul_assoc] using
        (summable_littleQJacobiWeight_mul_eval hq₀ hq₁ haq₀ haq₁ hb
          (littleQJacobiPoly n a b q * pm)).mul_left c),
      ih (by omega) R hRdeg, zero_add, tsum_mul_left,
      tsum_littleQJacobiWeight_mul_eval_eq_zero hq₀ hq₁ haq₀ haq₁ hb (by omega : n ≠ m),
      mul_zero]

end Orthogonality

/-! ### Contiguous relations, three-term recurrence, and degree-2 Christoffel relation -/

section ContiguousField

variable {K : Type*} [Field K]

private lemma qPochhammer_shift_one {q a : K} {j : ℕ} (h1 : 1 - a * q ≠ 0) :
    TauCeti.qPochhammer (q * a * q) q (j + 1) =
      TauCeti.qPochhammer (a * q) q (j + 2) / (1 - a * q) := by
  have hstep : TauCeti.qPochhammer (a * q) q (j + 2) =
      (1 - a * q) * TauCeti.qPochhammer (q * a * q) q (j + 1) := by
    rw [TauCeti.qPochhammer_succ', show a * q * q = q * a * q by ring]
  rw [hstep, mul_div_cancel_left₀ _ h1]

/-- First contiguous relation for `QCalculus.littleQJacobiPoly` over a field `K`:
for $q \ne 0$, $(a q; q)_{n + 2} \ne 0$, and $(q; q)_{n + 1} \ne 0$, expresses
$-p_{n + 1}(x; a, q^2 b; q)$ in terms of $X \, p_n(x; q^2 a, q^2 b; q)$ and
$p_{n + 1}(x; q a, q b; q)$. -/
theorem littleQJacobiPoly_contiguous1 {q a : K} (hq : q ≠ 0) {n : ℕ}
    (haq : TauCeti.qPochhammer (a * q) q (n + 2) ≠ 0)
    (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) (b : K) :
    -littleQJacobiPoly (n + 1) a (q ^ 2 * b) q =
      Polynomial.C (a * (1 - q ^ (n + 1)) * (1 - a * b * q ^ (n + 4)) /
          (q ^ ((n : ℤ) - 1) * (1 - a * q) * (1 - a * q ^ 2))) *
        Polynomial.X * littleQJacobiPoly n (q ^ 2 * a) (q ^ 2 * b) q -
      littleQJacobiPoly (n + 1) (q * a) (q * b) q := by
  ext k
  simp only [Polynomial.coeff_neg, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
  cases k with
  | zero => simp
  | succ j =>
    rw [Polynomial.coeff_X_mul]
    by_cases hjn : j ≤ n
    · rw [coeff_littleQJacobiPoly_of_ne_zero hq, coeff_littleQJacobiPoly_of_ne_zero hq,
        coeff_littleQJacobiPoly_of_ne_zero hq]
      have haq_j := qPochhammer_ne_zero_of_le (by omega : j + 2 ≤ n + 2) haq
      have h1aq : 1 - a * q ≠ 0 := by
        simpa using qPochhammer_factor_ne_zero (by omega : 0 < n + 2) haq
      have h1aq2 : 1 - a * q ^ 2 ≠ 0 := by
        have := qPochhammer_factor_ne_zero (by omega : 1 < n + 2) haq
        rwa [pow_one, mul_assoc, ← sq] at this
      have h1aqj : 1 - a * q * q ^ (j + 1) ≠ 0 := qPochhammer_factor_ne_zero (by omega) haq
      have hqq_j := qPochhammer_ne_zero_of_le (by omega : j + 1 ≤ n + 1) hqn
      have h1q : 1 - q ^ (j + 1) ≠ 0 := by
        have := qPochhammer_factor_ne_zero (by omega : j < n + 1) hqn; rwa [← pow_succ'] at this
      have hb2 : TauCeti.qPochhammer (q ^ 2 * a * q) q j =
          TauCeti.qPochhammer (a * q) q (j + 2) / ((1 - a * q) * (1 - a * q ^ 2)) := by
        have hstep : TauCeti.qPochhammer (a * q) q (j + 2) =
            (1 - a * q) * (1 - a * q ^ 2) * TauCeti.qPochhammer (q ^ 2 * a * q) q j := by
          rw [TauCeti.qPochhammer_succ', TauCeti.qPochhammer_succ',
            show a * q * q = a * q ^ 2 by ring, show a * q ^ 2 * q = q ^ 2 * a * q by ring,
            ← mul_assoc]
        rw [hstep, mul_div_cancel_left₀ _ (mul_ne_zero h1aq h1aq2)]
      rw [show a * (q ^ 2 * b) * q ^ (n + 2) = a * b * q ^ (n + 4) by ring,
        show q ^ 2 * a * (q ^ 2 * b) * q ^ (n + 1) = a * b * q ^ (n + 4) * q by ring,
        show q * a * (q * b) * q ^ (n + 2) = a * b * q ^ (n + 4) by ring,
        qPochhammer_eq_div_succ h1aqj, hb2, qPochhammer_shift_one h1aq,
        qPochhammer_self_eq_div_succ h1q, qPochhammer_inv_pow_succ_left hq,
        TauCeti.qPochhammer_succ' (a * b * q ^ (n + 4)) q j,
        zpow_sub₀ hq, zpow_natCast, zpow_one]
      field_simp [hq, pow_ne_zero n hq, haq_j, hqq_j, h1aq, h1aq2, h1aqj, h1q]
      rw [pow_succ q n, pow_succ q j]; ring
    · simp only [coeff_littleQJacobiPoly, show ¬ j + 1 ≤ n + 1 by omega, show ¬ j ≤ n by omega,
        ↓reduceIte]; ring

/-- Second contiguous relation for `QCalculus.littleQJacobiPoly` over a field `K`:
for $q \ne 0$, $(a q; q)_{n + 2} \ne 0$, and $(q; q)_{n + 1} \ne 0$, relates
$p_{n + 1}(x; a, b; q)$, $p_{n + 1}(x; q a, b / q; q)$, and
$(b q X - 1) p_n(x; q a, q b; q)$. -/
theorem littleQJacobiPoly_contiguous2 {q a : K} (hq : q ≠ 0) {n : ℕ}
    (haq : TauCeti.qPochhammer (a * q) q (n + 2) ≠ 0)
    (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) (b : K) :
    Polynomial.C ((1 - a * q) * (1 + b * q ^ (n + 1) * (a * q ^ (n + 2) - a * q - 1))) *
        littleQJacobiPoly (n + 1) a b q =
      Polynomial.C ((1 - b * q ^ (n + 1)) * (1 - a * q ^ (n + 2))) *
        littleQJacobiPoly (n + 1) (q * a) (b / q) q +
      Polynomial.C (a * q * (1 - q ^ (n + 1)) * (1 - a * b * q ^ (n + 2))) *
        (Polynomial.C (b * q) * Polynomial.X - 1) * littleQJacobiPoly n (q * a) (q * b) q := by
  ext k
  simp only [Polynomial.coeff_add, sub_mul, one_mul, mul_sub, Polynomial.coeff_sub, mul_assoc,
    Polynomial.coeff_C_mul]
  cases k with
  | zero => simp; ring
  | succ j =>
    rw [Polynomial.coeff_X_mul]
    by_cases hjn : j ≤ n
    · rw [coeff_littleQJacobiPoly_of_ne_zero hq, coeff_littleQJacobiPoly_of_ne_zero hq,
        coeff_littleQJacobiPoly_of_ne_zero hq, coeff_littleQJacobiPoly_of_ne_zero hq]
      have haq_j := qPochhammer_ne_zero_of_le (by omega : j + 2 ≤ n + 2) haq
      have h1aq : 1 - a * q ≠ 0 := by
        simpa using qPochhammer_factor_ne_zero (by omega : 0 < n + 2) haq
      have h1aqj : 1 - a * q * q ^ (j + 1) ≠ 0 := qPochhammer_factor_ne_zero (by omega) haq
      have hqq_j := qPochhammer_ne_zero_of_le (by omega : j + 1 ≤ n + 1) hqn
      have h1q : 1 - q ^ (j + 1) ≠ 0 := by
        have := qPochhammer_factor_ne_zero (by omega : j < n + 1) hqn; rwa [← pow_succ'] at this
      have hb3 : TauCeti.qPochhammer (q * a * q) q j =
          TauCeti.qPochhammer (a * q) q (j + 2) / ((1 - a * q) * (1 - a * q * q ^ (j + 1))) := by
        rw [qPochhammer_eq_div_succ (by rwa [show q * a * q * q ^ j = a * q * q ^ (j + 1) by
          rw [pow_succ']; ring]),
          show q * a * q * q ^ j = a * q * q ^ (j + 1) by rw [pow_succ']; ring,
          qPochhammer_shift_one h1aq, div_div]
      rw [show q * a * (b / q) * q ^ (n + 2) = a * b * q ^ (n + 2) by field_simp [hq],
        show q * a * (q * b) * q ^ (n + 1) = a * b * q ^ (n + 2) * q by ring,
        qPochhammer_eq_div_succ h1aqj, qPochhammer_shift_one h1aq, hb3,
        qPochhammer_self_eq_div_succ h1q, qPochhammer_inv_pow_succ_left hq,
        TauCeti.qPochhammer_succ ((q ^ n)⁻¹) q j,
        TauCeti.qPochhammer_succ' (a * b * q ^ (n + 2)) q j,
        TauCeti.qPochhammer_succ (a * b * q ^ (n + 2) * q) q j]
      field_simp [hq, pow_ne_zero n hq, haq_j, hqq_j, h1aq, h1aqj, h1q]
      rw [pow_succ q (n + 1), pow_succ q n, pow_succ q j]; ring
    · simp only [coeff_littleQJacobiPoly, show ¬ j + 1 ≤ n + 1 by omega,
        show ¬ j + 1 ≤ n by omega, show ¬ j ≤ n by omega, ↓reduceIte]; ring

/-- Third contiguous relation for `QCalculus.littleQJacobiPoly` over a field `K`:
for $q \ne 0$, relates $p_{n + 1}(x; a, b; q)$, $p_{n + 1}(q x; a, b / q; q)$, and
$p_n(x; a, b; q)$. -/
theorem littleQJacobiPoly_contiguous3 {q : K} (hq : q ≠ 0) (n : ℕ) (a b : K) :
    Polynomial.C (q ^ (n + 1) * (1 - a * b * q ^ (n + 1))) * littleQJacobiPoly (n + 1) a b q =
      Polynomial.C (1 - a * b * q ^ (2 * (n + 1))) *
        (littleQJacobiPoly (n + 1) a (b / q) q).comp (Polynomial.C q * Polynomial.X) -
      Polynomial.C (1 - q ^ (n + 1)) * littleQJacobiPoly n a b q := by
  ext k
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_comp_C_mul_X]
  cases k with
  | zero => simp [show 2 * (n + 1) = (n + 1) + (n + 1) by omega, pow_add]; ring
  | succ j =>
    rw [coeff_littleQJacobiPoly_of_ne_zero hq, coeff_littleQJacobiPoly_of_ne_zero hq,
      coeff_littleQJacobiPoly_of_ne_zero hq,
      show a * (b / q) * q ^ (n + 2) = a * b * q ^ (n + 1) by rw [pow_succ]; field_simp [hq],
      qPochhammer_inv_pow_succ_left hq, TauCeti.qPochhammer_succ ((q ^ n)⁻¹) q j,
      TauCeti.qPochhammer_succ' (a * b * q ^ (n + 1)) q j,
      show a * b * q ^ (n + 1) * q = a * b * q ^ (n + 2) by rw [pow_succ]; ring,
      TauCeti.qPochhammer_succ (a * b * q ^ (n + 2)) q j]
    set D : K := TauCeti.qPochhammer (a * q) q (j + 1) * TauCeti.qPochhammer q q (j + 1)
    by_cases hD : D = 0
    · simp [hD]
    · field_simp [hD, hq, pow_ne_zero n hq]
      rw [show 2 * (n + 1) = n + n + 2 by omega, pow_add q (n + n) 2, pow_add q n n,
        pow_succ q (n + 1), pow_succ q n, pow_succ q j]; ring

/-- Shifted form of `QCalculus.littleQJacobiPoly_contiguous3` obtained by replacing
$b \mapsto q b$: for $q \ne 0$, expresses $(1 - a b q^{2 n + 3}) p_{n + 1}(q x; a, b; q)$ in terms
of $p_n(x; a, q b; q)$ and $p_{n + 1}(x; a, q b; q)$. -/
theorem littleQJacobiPoly_contiguous3_shift {q : K} (hq : q ≠ 0) (n : ℕ) (a b : K) :
    Polynomial.C (1 - a * b * q ^ (2 * n + 3)) *
        (littleQJacobiPoly (n + 1) a b q).comp (Polynomial.C q * Polynomial.X) =
      Polynomial.C (1 - q ^ (n + 1)) * littleQJacobiPoly n a (q * b) q +
      Polynomial.C (q ^ (n + 1) * (1 - a * b * q ^ (n + 2))) *
        littleQJacobiPoly (n + 1) a (q * b) q := by
  have h := littleQJacobiPoly_contiguous3 hq n a (q * b)
  rw [mul_div_cancel_left₀ b hq,
    show a * (q * b) * q ^ (n + 1) = a * b * q ^ (n + 2) by rw [pow_succ]; ring,
    show a * (q * b) * q ^ (2 * (n + 1)) = a * b * q ^ (2 * n + 3) by
      rw [show 2 * n + 3 = 2 * (n + 1) + 1 by omega, pow_succ]; ring] at h
  exact eq_add_of_sub_eq' h.symm

/-- Fourth contiguous relation for `QCalculus.littleQJacobiPoly` over a field `K`:
for $q \ne 0$, $(a q; q)_{n + 1} \ne 0$, and $(q; q)_{n + 1} \ne 0$, expresses
$b q^{n + 1} (1 - a q^{n + 1}) p_{n + 1}(x; a, b; q)$ in terms of
$(1 - q b X) p_n(x; a, q b; q)$ and $p_n(x; a, b; q)$. -/
theorem littleQJacobiPoly_contiguous4 {q a : K} (hq : q ≠ 0) {n : ℕ}
    (haq : TauCeti.qPochhammer (a * q) q (n + 1) ≠ 0)
    (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) (b : K) :
    Polynomial.C (b * q ^ (n + 1) * (1 - a * q ^ (n + 1))) * littleQJacobiPoly (n + 1) a b q =
      Polynomial.C (1 - a * b * q ^ (2 * n + 2)) * (1 - Polynomial.C (q * b) * Polynomial.X) *
        littleQJacobiPoly n a (q * b) q -
      Polynomial.C (1 - b * q ^ (n + 1)) * littleQJacobiPoly n a b q := by
  ext k
  simp only [Polynomial.coeff_sub, mul_sub, sub_mul, one_mul, mul_one, mul_assoc,
    Polynomial.coeff_C_mul]
  cases k with
  | zero => simp [show 2 * n + 2 = (n + 1) + (n + 1) by omega, pow_add]; ring
  | succ j =>
    rw [Polynomial.coeff_X_mul]
    by_cases hjn : j ≤ n
    · rw [coeff_littleQJacobiPoly_of_ne_zero hq, coeff_littleQJacobiPoly_of_ne_zero hq,
        coeff_littleQJacobiPoly_of_ne_zero hq, coeff_littleQJacobiPoly_of_ne_zero hq]
      have haq_j := qPochhammer_ne_zero_of_le (by omega : j + 1 ≤ n + 1) haq
      have hqq_j := qPochhammer_ne_zero_of_le (by omega : j + 1 ≤ n + 1) hqn
      have h1aq : 1 - a * q * q ^ j ≠ 0 := qPochhammer_factor_ne_zero (by omega) haq
      have h1q : 1 - q ^ (j + 1) ≠ 0 := by
        have := qPochhammer_factor_ne_zero (by omega : j < n + 1) hqn; rwa [← pow_succ'] at this
      rw [show a * (q * b) * q ^ (n + 1) = a * b * q ^ (n + 2) by rw [pow_succ]; ring,
        qPochhammer_inv_pow_succ_left hq, TauCeti.qPochhammer_succ ((q ^ n)⁻¹) q j,
        TauCeti.qPochhammer_succ (a * b * q ^ (n + 2)) q j,
        TauCeti.qPochhammer_succ' (a * b * q ^ (n + 1)) q j,
        show a * b * q ^ (n + 1) * q = a * b * q ^ (n + 2) by rw [pow_succ]; ring,
        qPochhammer_eq_div_succ h1aq, qPochhammer_self_eq_div_succ h1q]
      field_simp [hq, pow_ne_zero n hq, haq_j, hqq_j, h1aq, h1q]
      rw [show 2 * n + 2 = n + n + 2 by omega, pow_add q (n + n) 2, pow_add q n n,
        pow_succ q (n + 1), pow_succ q n, pow_succ q j]; ring
    · simp only [coeff_littleQJacobiPoly, show ¬ j + 1 ≤ n + 1 by omega,
        show ¬ j + 1 ≤ n by omega, show ¬ j ≤ n by omega, ↓reduceIte]; ring

/-- Three-term recurrence relation for `QCalculus.littleQJacobiPoly` over a field `K`:
for $q \ne 0$, $(a q; q)_{n + 2} \ne 0$, $(q; q)_{n + 2} \ne 0$, and
$1 - a b q^{2 n + 2}, 1 - a b q^{2 n + 3}, 1 - a b q^{2 n + 4} \ne 0$,
$-X \, p_{n + 1} = A \, p_{n + 2} - (A + B) p_{n + 1} + B \, p_n$. -/
theorem littleQJacobiPoly_three_term {q a b : K} (hq : q ≠ 0) {n : ℕ}
    (haq : TauCeti.qPochhammer (a * q) q (n + 2) ≠ 0)
    (hqn : TauCeti.qPochhammer q q (n + 2) ≠ 0)
    (hd2 : 1 - a * b * q ^ (2 * n + 2) ≠ 0)
    (hd3 : 1 - a * b * q ^ (2 * n + 3) ≠ 0)
    (hd4 : 1 - a * b * q ^ (2 * n + 4) ≠ 0) :
    -Polynomial.X * littleQJacobiPoly (n + 1) a b q =
      Polynomial.C (q ^ (n + 1) * (1 - a * q ^ (n + 2)) * (1 - a * b * q ^ (n + 2)) /
          ((1 - a * b * q ^ (2 * n + 3)) * (1 - a * b * q ^ (2 * n + 4)))) *
        littleQJacobiPoly (n + 2) a b q -
      Polynomial.C (q ^ (n + 1) * (1 - a * q ^ (n + 2)) * (1 - a * b * q ^ (n + 2)) /
            ((1 - a * b * q ^ (2 * n + 3)) * (1 - a * b * q ^ (2 * n + 4))) +
          a * q ^ (n + 1) * (1 - q ^ (n + 1)) * (1 - b * q ^ (n + 1)) /
            ((1 - a * b * q ^ (2 * n + 2)) * (1 - a * b * q ^ (2 * n + 3)))) *
        littleQJacobiPoly (n + 1) a b q +
      Polynomial.C (a * q ^ (n + 1) * (1 - q ^ (n + 1)) * (1 - b * q ^ (n + 1)) /
          ((1 - a * b * q ^ (2 * n + 2)) * (1 - a * b * q ^ (2 * n + 3)))) *
        littleQJacobiPoly n a b q := by
  ext k
  simp only [neg_mul, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul]
  cases k with
  | zero => simp
  | succ j =>
    rw [Polynomial.coeff_X_mul]
    by_cases hjn : j ≤ n + 1
    · rw [coeff_littleQJacobiPoly_of_ne_zero hq, coeff_littleQJacobiPoly_of_ne_zero hq,
        coeff_littleQJacobiPoly_of_ne_zero hq, coeff_littleQJacobiPoly_of_ne_zero hq]
      have haq_j := qPochhammer_ne_zero_of_le (by omega : j + 1 ≤ n + 2) haq
      have hqq_j := qPochhammer_ne_zero_of_le (by omega : j + 1 ≤ n + 2) hqn
      have h1aq : 1 - a * q * q ^ j ≠ 0 := qPochhammer_factor_ne_zero (by omega) haq
      have h1q : 1 - q ^ (j + 1) ≠ 0 := by
        have := qPochhammer_factor_ne_zero (by omega : j < n + 2) hqn; rwa [← pow_succ'] at this
      have hA_poch : (1 - a * b * q ^ (n + 2)) *
          TauCeti.qPochhammer (a * b * q ^ (n + 3)) q (j + 1) =
          TauCeti.qPochhammer (a * b * q ^ (n + 2)) q j *
            (1 - a * b * q ^ (n + 2) * q ^ j) * (1 - a * b * q ^ (n + 2) * q ^ (j + 1)) := by
        rw [show a * b * q ^ (n + 3) = a * b * q ^ (n + 2) * q by rw [pow_succ]; ring,
          ← TauCeti.qPochhammer_succ', TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
      have hB_poch : (1 - q ^ (n + 1)) * TauCeti.qPochhammer ((q ^ n)⁻¹) q (j + 1) =
          -q ^ (n + 1) * TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q j *
            (1 - (q ^ (n + 1))⁻¹ * q ^ j) * (1 - (q ^ (n + 1))⁻¹ * q ^ (j + 1)) := by
        rw [show 1 - q ^ (n + 1) = -q ^ (n + 1) * (1 - (q ^ (n + 1))⁻¹) by
          field_simp [pow_ne_zero (n + 1) hq]; ring, mul_assoc,
          ← qPochhammer_inv_pow_succ_left hq, TauCeti.qPochhammer_succ,
          TauCeti.qPochhammer_succ]; ring
      rw [qPochhammer_eq_div_succ h1aq, qPochhammer_self_eq_div_succ h1q,
        qPochhammer_inv_pow_succ_left hq (n + 1) j,
        TauCeti.qPochhammer_succ ((q ^ (n + 1))⁻¹) q j,
        TauCeti.qPochhammer_succ (a * b * q ^ (n + 2)) q j,
        TauCeti.qPochhammer_succ' (a * b * q ^ (n + 1)) q j,
        show a * b * q ^ (n + 1) * q = a * b * q ^ (n + 2) by rw [pow_succ]; ring]
      set D := TauCeti.qPochhammer (a * q) q (j + 1) * TauCeti.qPochhammer q q (j + 1)
      have hD : D ≠ 0 := mul_ne_zero haq_j hqq_j
      have hA_rw : ∀ u v w : K, u * (1 - a * b * q ^ (n + 2)) / v * (w *
          TauCeti.qPochhammer (a * b * q ^ (n + 3)) q (j + 1) / D * q ^ (j + 1)) =
        u / v * (w * ((1 - a * b * q ^ (n + 2)) *
          TauCeti.qPochhammer (a * b * q ^ (n + 3)) q (j + 1)) / D * q ^ (j + 1)) :=
        fun _ _ _ ↦ by ring
      have hB_rw : ∀ u v w : K, u * (1 - q ^ (n + 1)) * w / v *
          (TauCeti.qPochhammer ((q ^ n)⁻¹) q (j + 1) *
            ((1 - a * b * q ^ (n + 1)) * TauCeti.qPochhammer (a * b * q ^ (n + 2)) q j) / D *
            q ^ (j + 1)) =
        u * w / v * (((1 - q ^ (n + 1)) * TauCeti.qPochhammer ((q ^ n)⁻¹) q (j + 1)) *
          ((1 - a * b * q ^ (n + 1)) * TauCeti.qPochhammer (a * b * q ^ (n + 2)) q j) / D *
          q ^ (j + 1)) := fun _ _ _ ↦ by ring
      rw [hA_rw, hA_poch, hB_rw, hB_poch]
      field_simp [hq, pow_ne_zero n hq, hD, h1aq, h1q, hd2, hd3, hd4]
      rw [show 2 * n + 2 = n + n + 2 by omega, show 2 * n + 3 = n + n + 3 by omega,
        show 2 * n + 4 = n + n + 4 by omega, pow_add q (n + n) 2, pow_add q (n + n) 3,
        pow_add q (n + n) 4, pow_add q n n, pow_succ q (n + 1), pow_succ q n, pow_succ q j]; ring
    · simp only [coeff_littleQJacobiPoly, show ¬ j + 1 ≤ n + 2 by omega,
        show ¬ j + 1 ≤ n + 1 by omega, show ¬ j + 1 ≤ n by omega, show ¬ j ≤ n + 1 by omega,
        ↓reduceIte]; ring

end ContiguousField

section ChristoffelReal

private lemma christoffel_num_pos {A₀ B₀ y : ℝ} (hA₀ : 0 < A₀) (hA₁ : A₀ < 1) (hB₀ : 0 < B₀)
    (hB₁ : B₀ < 1) (hy : y < 1) :
    0 < (1 - A₀ * y) * (1 - B₀ * y) - A₀ * B₀ * y ^ 2 * (1 - A₀) * (1 - B₀) := by
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [show (1 - A₀ * y) * (1 - B₀ * y) - A₀ * B₀ * y ^ 2 * (1 - A₀) * (1 - B₀) =
        1 + (A₀ + B₀) * (-y) + A₀ * B₀ * y ^ 2 * (A₀ * (1 - B₀) + B₀) by ring]
    have h1 : 0 ≤ (A₀ + B₀) * (-y) := by nlinarith
    have h2 : 0 ≤ A₀ * B₀ * y ^ 2 * (A₀ * (1 - B₀) + B₀) := by positivity
    linarith
  · have h1 : 1 - A₀ < 1 - A₀ * y := by nlinarith
    have h2 : 1 - B₀ < 1 - B₀ * y := by nlinarith
    have h3 : A₀ * B₀ * y ^ 2 < 1 := by
      have hAB : A₀ * B₀ < 1 := by nlinarith
      have hy2 : y ^ 2 < 1 := by nlinarith
      nlinarith [mul_pos hA₀ hB₀]
    have h4 : 0 < (1 - A₀) * (1 - B₀) := by nlinarith
    nlinarith

/-- Degree-2 Christoffel contiguous relation at roots of `QCalculus.littleQJacobiPoly`:
for $0 < q < 1$, $0 < a q < 1$, $b q < 1$, $n \in \mathbb{N}$, and any root $r \in \mathbb{R}$ of
`littleQJacobiPoly (n + 1) a b q`, there exists $\gamma > 0$ such that
$(1 - b q r)(1 - b q^2 r) p_n(r; a, q^2 b; q) = \gamma \, p_n(r; a, b; q)$. -/
theorem littleQJacobiPoly_christoffel_two {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (haq₀ : 0 < a * q) (haq₁ : a * q < 1) (hbq : b * q < 1) (n : ℕ) {r : ℝ}
    (hr : (littleQJacobiPoly (n + 1) a b q).eval r = 0) :
    ∃ γ > 0,
      (1 - b * q * r) * (1 - b * q ^ 2 * r) *
        (littleQJacobiPoly n a (q ^ 2 * b) q).eval r =
      γ * (littleQJacobiPoly n a b q).eval r := by
  have haq_n1 := (TauCeti.qPochhammer_pos haq₁ hq₀.le hq₁.le (n + 1)).ne'
  have haq_n2 := (TauCeti.qPochhammer_pos haq₁ hq₀.le hq₁.le (n + 2)).ne'
  have hqn_n1 := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le (n + 1)).ne'
  have hqn_n2 := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le (n + 2)).ne'
  have hd1 : 0 < 1 - a * b * q ^ (2 * n + 2) :=
    sub_pos.mpr (ab_pow_lt_one hq₀ hq₁ haq₀ haq₁ hbq (2 * n))
  have hd2 : 0 < 1 - a * b * q ^ (2 * n + 3) :=
    sub_pos.mpr (ab_pow_lt_one hq₀ hq₁ haq₀ haq₁ hbq (2 * n + 1))
  have hd3 : 0 < 1 - a * b * q ^ (2 * n + 4) :=
    sub_pos.mpr (ab_pow_lt_one hq₀ hq₁ haq₀ haq₁ hbq (2 * n + 2))
  have hd4 : 0 < 1 - a * b * q ^ (n + 2) :=
    sub_pos.mpr (ab_pow_lt_one hq₀ hq₁ haq₀ haq₁ hbq n)
  have h1bq : 0 < 1 - b * q ^ (n + 1) := by
    rw [pow_succ', ← mul_assoc, mul_comm b q, mul_comm q b]
    exact sub_pos.mpr (mul_pow_lt_one_of_lt_one hq₀ hq₁ hbq n)
  have hnum_pos : 0 < (1 - b * q ^ (n + 2)) * (1 - a * b * q ^ (n + 2)) -
      a * b ^ 2 * q ^ (2 * n + 4) * (1 - q ^ (n + 1)) * (1 - a * q ^ (n + 1)) := by
    have hB₀ : 0 < a * q ^ (n + 1) := by
      rw [pow_succ', ← mul_assoc]; exact mul_pos haq₀ (pow_pos hq₀ n)
    have hB₁ : a * q ^ (n + 1) < 1 := by
      rw [pow_succ', ← mul_assoc]; exact mul_pow_lt_one_of_lt_one hq₀ hq₁ haq₁ n
    have h := christoffel_num_pos (pow_pos hq₀ (n + 1))
      (pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero n)) hB₀ hB₁ hbq
    have hrew : (1 - q ^ (n + 1) * (b * q)) * (1 - a * q ^ (n + 1) * (b * q)) -
          q ^ (n + 1) * (a * q ^ (n + 1)) * (b * q) ^ 2 *
            (1 - q ^ (n + 1)) * (1 - a * q ^ (n + 1)) =
        (1 - b * q ^ (n + 2)) * (1 - a * b * q ^ (n + 2)) -
          a * b ^ 2 * q ^ (2 * n + 4) * (1 - q ^ (n + 1)) * (1 - a * q ^ (n + 1)) := by
      rw [show 2 * n + 4 = (n + 1) + (n + 1) + 2 by omega, pow_add q ((n + 1) + (n + 1)) 2,
        pow_add q (n + 1) (n + 1), pow_succ q (n + 1)]; ring
    rwa [hrew] at h
  refine ⟨(1 - b * q ^ (n + 1)) *
      ((1 - b * q ^ (n + 2)) * (1 - a * b * q ^ (n + 2)) -
        a * b ^ 2 * q ^ (2 * n + 4) * (1 - q ^ (n + 1)) * (1 - a * q ^ (n + 1))) /
      ((1 - a * b * q ^ (2 * n + 2)) * (1 - a * b * q ^ (2 * n + 3)) *
        (1 - a * b * q ^ (n + 2))),
    div_pos (mul_pos h1bq hnum_pos) (mul_pos (mul_pos hd1 hd2) hd4), ?_⟩
  set p0 := (littleQJacobiPoly n a b q).eval r
  set p2 := (littleQJacobiPoly (n + 2) a b q).eval r
  set q0 := (littleQJacobiPoly n a (q * b) q).eval r
  set q1 := (littleQJacobiPoly (n + 1) a (q * b) q).eval r
  set r0 := (littleQJacobiPoly n a (q ^ 2 * b) q).eval r
  have h1 := congrArg (Polynomial.eval r) (littleQJacobiPoly_contiguous4 hq₀.ne' haq_n1 hqn_n1 b)
  have h2 := congrArg (Polynomial.eval r)
    (littleQJacobiPoly_contiguous4 hq₀.ne' haq_n1 hqn_n1 (q * b))
  have h3 := congrArg (Polynomial.eval r)
    (littleQJacobiPoly_contiguous4 hq₀.ne' haq_n2 hqn_n2 b)
  have h4 := congrArg (Polynomial.eval r)
    (littleQJacobiPoly_three_term hq₀.ne' haq_n2 hqn_n2 hd1.ne' hd2.ne' hd3.ne')
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hr, mul_zero,
    sub_zero] at h1 h2 h3 h4
  rw [show q * (q * b) = q ^ 2 * b by ring] at h2
  change 0 = (1 - a * b * q ^ (2 * n + 2)) * (1 - q * b * r) * q0 - (1 - b * q ^ (n + 1)) * p0 at h1
  change q * b * q ^ (n + 1) * (1 - a * q ^ (n + 1)) * q1 =
      (1 - a * (q * b) * q ^ (2 * n + 2)) * (1 - q ^ 2 * b * r) * r0 -
        (1 - q * b * q ^ (n + 1)) * q0 at h2
  change b * q ^ (n + 2) * (1 - a * q ^ (n + 2)) * p2 =
      (1 - a * b * q ^ (2 * (n + 1) + 2)) * (1 - q * b * r) * q1 at h3
  have h4m : q ^ (n + 1) * ((1 - a * q ^ (n + 2)) * (1 - a * b * q ^ (n + 2)) *
        (1 - a * b * q ^ (2 * n + 2)) * p2 +
      a * (1 - q ^ (n + 1)) * (1 - b * q ^ (n + 1)) * (1 - a * b * q ^ (2 * n + 4)) * p0) = 0 := by
    change 0 = q ^ (n + 1) * (1 - a * q ^ (n + 2)) * (1 - a * b * q ^ (n + 2)) /
        ((1 - a * b * q ^ (2 * n + 3)) * (1 - a * b * q ^ (2 * n + 4))) * p2 +
      a * q ^ (n + 1) * (1 - q ^ (n + 1)) * (1 - b * q ^ (n + 1)) /
        ((1 - a * b * q ^ (2 * n + 2)) * (1 - a * b * q ^ (2 * n + 3))) * p0 at h4
    field_simp [hd1.ne', hd2.ne', hd3.ne'] at h4; linear_combination -h4
  have h4z := (mul_eq_zero.mp h4m).resolve_left (pow_ne_zero (n + 1) hq₀.ne')
  have h3z : (1 - a * b * q ^ (2 * n + 4)) *
      ((1 - a * b * q ^ (2 * n + 2)) * (1 - a * b * q ^ (n + 2)) * ((1 - b * q * r) * q1) +
        a * b * q ^ (n + 2) * (1 - q ^ (n + 1)) * (1 - b * q ^ (n + 1)) * p0) = 0 := by
    rw [show 2 * (n + 1) + 2 = 2 * n + 4 by omega] at h3
    linear_combination b * q ^ (n + 2) * h4z -
      (1 - a * b * q ^ (2 * n + 2)) * (1 - a * b * q ^ (n + 2)) * h3
  have hq1z := (mul_eq_zero.mp h3z).resolve_left hd3.ne'
  have h2z : ((1 - b * q * r) * (1 - b * q ^ 2 * r) * r0) *
      ((1 - a * b * q ^ (2 * n + 2)) * (1 - a * b * q ^ (2 * n + 3)) *
        (1 - a * b * q ^ (n + 2))) =
      (1 - b * q ^ (n + 1)) * ((1 - b * q ^ (n + 2)) * (1 - a * b * q ^ (n + 2)) -
        a * b ^ 2 * q ^ (2 * n + 4) * (1 - q ^ (n + 1)) * (1 - a * q ^ (n + 1))) * p0 := by
    have hq24 : q ^ (2 * n + 4) = q ^ (n + 2) * q ^ (n + 2) := by
      rw [← pow_add, show (n + 2) + (n + 2) = 2 * n + 4 by omega]
    rw [show a * (q * b) * q ^ (2 * n + 2) = a * b * q ^ (2 * n + 3) by rw [pow_succ]; ring,
      show q * b * q ^ (n + 1) = b * q ^ (n + 2) by rw [pow_succ]; ring] at h2
    rw [hq24]
    linear_combination
      -(1 - a * b * q ^ (2 * n + 2)) * (1 - a * b * q ^ (n + 2)) * (1 - b * q * r) * h2 -
      (1 - b * q ^ (n + 2)) * (1 - a * b * q ^ (n + 2)) * h1 +
      b * q ^ (n + 2) * (1 - a * q ^ (n + 1)) * hq1z
  rw [div_mul_eq_mul_div]
  exact eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero hd1.ne' hd2.ne') hd4.ne') h2z

end ChristoffelReal

/-! ### Limit from little $q$-Jacobi polynomials to $q$-Bessel polynomials -/

section QBesselLimit

/-- Coefficientwise limit from little $q$-Jacobi polynomials to $q$-Bessel polynomials:
for $0 < q < 1$, $b \in \mathbb{R}$, and $n, j \in \mathbb{N}$,
$(p_n(\cdot; a, b / (q a); q))_j \to (y_n(\cdot; b; q))_j$ as $a \to 0^+$. -/
theorem tendsto_coeff_littleQJacobiPoly_qBessel {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (b : ℝ)
    (n j : ℕ) :
    Filter.Tendsto (fun a : ℝ ↦ (littleQJacobiPoly n a (b / (q * a)) q).coeff j)
      (𝓝[>] (0 : ℝ)) (𝓝 ((qBesselPoly n b q).coeff j)) := by
  by_cases hjn : j ≤ n
  · have hpoch : Filter.Tendsto (fun a : ℝ ↦ TauCeti.qPochhammer (a * q) q j)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hcont : Continuous (fun a : ℝ ↦ TauCeti.qPochhammer (a * q) q j) := by
        simp only [TauCeti.qPochhammer_def]
        exact continuous_finsetProd _ fun i _ ↦
          continuous_const.sub ((continuous_id.mul continuous_const).mul continuous_const)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hqq := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le j).ne'
    have hlim : Filter.Tendsto
        (fun a : ℝ ↦
          (TauCeti.qPochhammer ((q ^ n)⁻¹) q j * TauCeti.qPochhammer (b * q ^ n) q j /
              (TauCeti.qPochhammer (a * q) q j * TauCeti.qPochhammer q q j)) * q ^ j)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((TauCeti.qPochhammer ((q ^ n)⁻¹) q j * TauCeti.qPochhammer (b * q ^ n) q j /
              TauCeti.qPochhammer q q j) * q ^ j)) := by
      simpa using (tendsto_const_nhds.div (hpoch.mul_const (TauCeti.qPochhammer q q j))
        (by simpa using hqq)).mul_const (q ^ j)
    simp only [coeff_qBesselPoly, hjn, ↓reduceIte]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    simp only [coeff_littleQJacobiPoly, hjn, ↓reduceIte]
    rw [show a * (b / (q * a)) * q ^ (n + 1) = b * q ^ n by
      rw [pow_succ]; field_simp [hq₀.ne', ne_of_gt ha]]
  · simp only [coeff_littleQJacobiPoly, coeff_qBesselPoly, hjn, ↓reduceIte]
    exact tendsto_const_nhds

/-- Pointwise limit from little $q$-Jacobi polynomials to $q$-Bessel polynomials:
for $0 < q < 1$, $b \in \mathbb{R}$, $n \in \mathbb{N}$, and $x \in \mathbb{R}$,
$p_n(x; a, b / (q a); q) \to y_n(x; b; q)$ as $a \to 0^+$. -/
theorem tendsto_eval_littleQJacobiPoly_qBessel {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (b : ℝ)
    (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun a : ℝ ↦ (littleQJacobiPoly n a (b / (q * a)) q).eval x)
      (𝓝[>] (0 : ℝ)) (𝓝 ((qBesselPoly n b q).eval x)) := by
  have heval_jac : ∀ a : ℝ, (littleQJacobiPoly n a (b / (q * a)) q).eval x =
      ∑ j ∈ Finset.range (n + 1), (littleQJacobiPoly n a (b / (q * a)) q).coeff j * x ^ j :=
    fun a ↦ Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (natDegree_littleQJacobiPoly_le n a (b / (q * a)) q)) x
  have heval_bes : (qBesselPoly n b q).eval x =
      ∑ j ∈ Finset.range (n + 1), (qBesselPoly n b q).coeff j * x ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_qBesselPoly_le n b q)) x
  simp_rw [heval_jac, heval_bes]
  exact tendsto_finsetSum _ fun j _ ↦
    (tendsto_coeff_littleQJacobiPoly_qBessel hq₀ hq₁ b n j).mul_const (x ^ j)

end QBesselLimit

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `QCalculus.littleQJacobiPoly_qDiffEq` at
$n = 1$, $q = 1 / 2$, $a = 1$, $b = -1$, $x = 1$ over `ℝ`. -/
theorem littleQJacobiPoly_qDiffEq_witness_pos :
    (1 : ℝ) * (1 - (-1) * (1 / 2) * 1) *
        ((littleQJacobiPoly 1 (1 : ℝ) (-1) (1 / 2)).eval ((1 / 2) * 1) -
          (littleQJacobiPoly 1 (1 : ℝ) (-1) (1 / 2)).eval 1) +
      (1 - 1) *
        ((littleQJacobiPoly 1 (1 : ℝ) (-1) (1 / 2)).eval ((1 / 2)⁻¹ * 1) -
          (littleQJacobiPoly 1 (1 : ℝ) (-1) (1 / 2)).eval 1) =
      -((1 / 2 : ℝ) ^ 1)⁻¹ * (1 - (1 / 2) ^ 1) * (1 - 1 * (-1) * (1 / 2) ^ (1 + 1)) * 1 *
        (littleQJacobiPoly 1 (1 : ℝ) (-1) (1 / 2)).eval 1 :=
  littleQJacobiPoly_qDiffEq (by norm_num) (by simp; norm_num) (by simp; norm_num) (-1) 1

/-- Positive non-vacuity witness for discrete orthogonality at $m = 0$, $n = 1$, $q = 1 / 2$,
$a = 1$, $b = -1$. -/
theorem littleQJacobiPoly_orthog_witness_pos :
    ∑' k : ℕ, littleQJacobiWeight 1 (-1) (1 / 2) k *
        (littleQJacobiPoly 0 1 (-1) (1 / 2)).eval ((1 / 2 : ℝ) ^ k) *
        (littleQJacobiPoly 1 1 (-1) (1 / 2)).eval ((1 / 2 : ℝ) ^ k) = 0 :=
  tsum_littleQJacobiWeight_mul_eval_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℕ) ≠ 1)

/-- Negative non-vacuity witness confirming the diagonal inner product at $m = n = 0$,
$q = 1 / 2$, $a = 1$, $b = -1$ is nonzero. -/
theorem littleQJacobiPoly_orthog_diag_witness_neg :
    ∑' k : ℕ, littleQJacobiWeight 1 (-1) (1 / 2) k *
        (littleQJacobiPoly 0 1 (-1) (1 / 2)).eval ((1 / 2 : ℝ) ^ k) *
        (littleQJacobiPoly 0 1 (-1) (1 / 2)).eval ((1 / 2 : ℝ) ^ k) ≠ 0 := by
  set f : ℕ → ℝ := fun k ↦ littleQJacobiWeight 1 (-1) (1 / 2) k *
    (littleQJacobiPoly 0 1 (-1) (1 / 2)).eval ((1 / 2 : ℝ) ^ k) *
    (littleQJacobiPoly 0 1 (-1) (1 / 2)).eval ((1 / 2 : ℝ) ^ k)
  have hsumm : Summable f := by
    simpa [f] using summable_littleQJacobiWeight_mul_eval (a := 1) (b := -1) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
  have hle : f 0 ≤ ∑' k : ℕ, f k :=
    Summable.le_tsum hsumm 0 fun k _ ↦ by
      simp only [f, littleQJacobiPoly_zero, Polynomial.eval_one, mul_one]
      exact (littleQJacobiWeight_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) k).le
  have hf0 : 0 < f 0 := by simp [f, littleQJacobiWeight_def]
  exact (hf0.trans_le hle).ne'

/-- Positive non-vacuity witness for `QCalculus.qBesselPoly_qDiffEq` at $n = 1$, $q = 1 / 2$,
$b = -1$, $x = 1$ over `ℚ`. -/
theorem qBesselPoly_qDiffEq_witness_pos :
    (1 - (((1 / 2 : ℚ) ^ 1)⁻¹ + (-1) * (1 / 2) ^ 1) * 1) *
        (qBesselPoly 1 (-1 : ℚ) (1 / 2)).eval 1 =
      -(-1 : ℚ) * 1 * (qBesselPoly 1 (-1 : ℚ) (1 / 2)).eval ((1 / 2) * 1) +
      (1 - 1) * (qBesselPoly 1 (-1 : ℚ) (1 / 2)).eval ((1 / 2)⁻¹ * 1) :=
  qBesselPoly_qDiffEq (by norm_num) (by simp; norm_num) (-1) 1

/-- Negative sharpness witness confirming the $-b$ sign in `QCalculus.qBesselPoly_qDiffEq` at
$n = 1$, $q = 1 / 2$, $b = -1$, $x = 1$ over `ℚ`. -/
theorem qBesselPoly_qDiffEq_wrong_sign_witness_neg :
    (1 - (((1 / 2 : ℚ) ^ 1)⁻¹ + (-1) * (1 / 2) ^ 1) * 1) *
        (qBesselPoly 1 (-1 : ℚ) (1 / 2)).eval 1 ≠
      (-1 : ℚ) * 1 * (qBesselPoly 1 (-1 : ℚ) (1 / 2)).eval ((1 / 2) * 1) +
      (1 - 1) * (qBesselPoly 1 (-1 : ℚ) (1 / 2)).eval ((1 / 2)⁻¹ * 1) := by
  rw [qBesselPoly_one (by norm_num) (by norm_num)]; norm_num

end Witnesses

end QCalculus
