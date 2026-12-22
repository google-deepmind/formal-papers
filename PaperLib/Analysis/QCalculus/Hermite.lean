module

public import PaperLib.Analysis.QCalculus.Basic

/-!
# Discrete $q$-Hermite I and II Polynomials

Reusable Layer 3 theory of the discrete $q$-Hermite I polynomials $h_n(x; q)$ and the discrete
$q$-Hermite II polynomials $\widetilde{h}_n(x; q)$ in `QCalculus`: hypergeometric formulas,
analytic regularity, $D_q$/$D_{q^{-1}}$ lowering, three-term recurrences, raising relations,
Type I/II second-order $q$-difference equations (`IsQDiffSolutionI`, `IsQDiffSolutionII`), weights
and integrating factors (`IsQIntegratingFactorI`, `IsQIntegratingFactorII`), weighted Rodrigues
raising identities, and a sign counterexample.

## Main declarations

* Discrete $q$-Hermite I: `discreteQHermiteI`, `discreteQHermiteI_eq_phi21`,
  `qDeriv_discreteQHermiteI`, `discreteQHermiteI_succ_succ`, `discreteQHermiteI_raising`,
  `isQDiffSolutionI_discreteQHermiteI`, `discreteQHermiteIWeight`,
  `isQIntegratingFactorI_discreteQHermiteIWeight`, `qDeriv_discreteQHermiteIWeight_div_mul`.
* Discrete $q$-Hermite II: `discreteQHermiteII`, `discreteQHermiteII_eq_phi21`,
  `qDerivInv_discreteQHermiteII`, `discreteQHermiteII_succ_succ`, `discreteQHermiteII_raising`,
  `isQDiffSolutionII_discreteQHermiteII`, `discreteQHermiteIIWeight`,
  `isQIntegratingFactorII_discreteQHermiteIIWeight`, `qDeriv_discreteQHermiteIIWeight_mul`,
  `exists_counterexample_discreteQHermiteIIWeight_pos_sign`.

## References

* G. E. Heragy, Z. S. I. Mansour, K. M. Oraby, *Indefinite $q$-integrals from a method using
  $q$-Ricatti equations*, arXiv:2203.01739 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

/-! ### Private combinatorial and analytic helpers -/

section Helpers

private theorem choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private theorem qInt_inv_succ {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (d : ℕ) :
    QAnalogue.qInt q⁻¹ (d + 1) = (q⁻¹) ^ d * QAnalogue.qInt q (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [QAnalogue.qInt_succ', ih, QAnalogue.qInt_succ q (d + 1), pow_succ' q⁻¹ d, mul_add]
    have hmul : q⁻¹ * q⁻¹ ^ d * q ^ (d + 1) = 1 := by
      rw [← pow_succ', inv_pow, inv_mul_cancel₀ (pow_ne_zero (d + 1) hq)]
    linear_combination -hmul

private theorem qBinom_mul_one_sub_pow {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    QAnalogue.qBinom q n (k + 1) * (1 - q ^ (k + 1)) =
      QAnalogue.qBinom q n k * (1 - q ^ (n - k)) := by
  rw [← QAnalogue.one_sub_mul_qInt, ← QAnalogue.one_sub_mul_qInt]
  cases n with
  | zero => simp
  | succ n =>
    linear_combination (1 - q) *
      (QAnalogue.qBinom_succ_mul_qInt q n k - QAnalogue.qBinom_mul_qInt_sub q n k)

private theorem qPochhammer_inv_pow_mul_neg_pow {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) :
    q ^ n.choose 2 * TauCeti.qPochhammer ((q ^ n)⁻¹) q k * (-q) ^ k =
      q ^ (n - k).choose 2 * QAnalogue.qBinom q n k * TauCeti.qPochhammer q q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcho : (n - k).choose 2 = (n - (k + 1)).choose 2 + (n - (k + 1)) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, choose_two_succ]
    rw [TauCeti.qPochhammer_succ, pow_succ (-q) k,
      show q ^ n.choose 2 * (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * (1 - (q ^ n)⁻¹ * q ^ k)) *
          ((-q) ^ k * -q) = (q ^ n.choose 2 * TauCeti.qPochhammer ((q ^ n)⁻¹) q k * (-q) ^ k) *
          ((1 - (q ^ n)⁻¹ * q ^ k) * -q) by ring,
      ih (Nat.le_of_succ_le hkn), hcho, pow_add, TauCeti.qPochhammer_succ, ← pow_succ' q k]
    have hfact : q ^ (n - (k + 1)) * ((1 - (q ^ n)⁻¹ * q ^ k) * -q) = 1 - q ^ (n - k) := by
      have h1 : (q ^ n)⁻¹ * q ^ k * q * q ^ (n - (k + 1)) = 1 := by
        rw [mul_assoc (q ^ n)⁻¹, ← pow_succ, mul_assoc (q ^ n)⁻¹, ← pow_add,
          show k + 1 + (n - (k + 1)) = n by omega, inv_mul_cancel₀ (pow_ne_zero n hq)]
      have h2 : q ^ (n - (k + 1)) * q = q ^ (n - k) := by
        rw [← pow_succ, show n - (k + 1) + 1 = n - k by omega]
      linear_combination h1 - h2
    linear_combination
      (q ^ (n - (k + 1)).choose 2 * QAnalogue.qBinom q n k * TauCeti.qPochhammer q q k) * hfact -
      (q ^ (n - (k + 1)).choose 2 * TauCeti.qPochhammer q q k) * qBinom_mul_one_sub_pow q n k

private theorem qPochhammer_self_two_mul {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    TauCeti.qPochhammer q q (2 * k) =
      TauCeti.qPochhammer q (q ^ 2) k * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, ih, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      ← pow_mul, pow_succ q (2 * k)]; ring

private theorem qPochhammer_inv_pow_pair {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n k : ℕ) :
    TauCeti.qPochhammer (q ^ (-(n : ℤ))) (q ^ 2) k *
        TauCeti.qPochhammer (q ^ (1 - (n : ℤ))) (q ^ 2) k =
      TauCeti.qPochhammer ((q ^ n)⁻¹) q (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, ← ih, ← pow_mul, zpow_neg, zpow_natCast,
      show q ^ (1 - (n : ℤ)) = q * (q ^ n)⁻¹ by
        rw [sub_eq_add_neg, zpow_add₀ hq, zpow_one, zpow_neg, zpow_natCast], pow_succ]; ring

private theorem prod_range_sub_pow_sub_mul {R : Type*} [CommRing R] (q x : R) (k : ℕ) :
    (∏ j ∈ Finset.range (k + 1), (x - q ^ j)) -
        (∏ j ∈ Finset.range (k + 1), (q * x - q ^ j)) =
      (1 - q) * x * QAnalogue.qInt q (k + 1) * ∏ j ∈ Finset.range k, (x - q ^ j) := by
  have hqx : ∏ j ∈ Finset.range (k + 1), (q * x - q ^ j) =
      (q * x - 1) * q ^ k * ∏ j ∈ Finset.range k, (x - q ^ j) := by
    rw [Finset.prod_range_succ', pow_zero,
      show ∏ j ∈ Finset.range k, (q * x - q ^ (j + 1)) =
        q ^ k * ∏ j ∈ Finset.range k, (x - q ^ j) by
        rw [show q ^ k = ∏ _j ∈ Finset.range k, q by simp, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ']; ring]; ring
  rw [Finset.prod_range_succ, hqx]
  have h1 : (x - q ^ k) - (q * x - 1) * q ^ k = (1 - q ^ (k + 1)) * x := by rw [pow_succ']; ring
  linear_combination (∏ j ∈ Finset.range k, (x - q ^ j)) *
    (h1 - x * QAnalogue.one_sub_mul_qInt q (k + 1))

private theorem choose_two_eq_add_mul {n k : ℕ} (h2k : 2 * k ≤ n) :
    n.choose 2 = (n - 2 * k).choose 2 + k * (2 * (n - k) - 1) := by
  have h1 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have h2 : 2 * (n - 2 * k).choose 2 = (n - 2 * k) * (n - 2 * k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 2 * k)).two_dvd
  cases k with
  | zero => simp
  | succ k =>
    rcases eq_or_lt_of_le h2k with rfl | hlt
    · rw [Nat.sub_self, Nat.choose_zero_succ, zero_add,
        show 2 * (k + 1) - (k + 1) = k + 1 by omega]
      zify [show 1 ≤ 2 * (k + 1) by omega] at h1 ⊢; nlinarith
    · zify [show 1 ≤ n by omega, show 1 ≤ 2 * (n - (k + 1)) by omega, show k + 1 ≤ n by omega,
        show 1 ≤ n - 2 * (k + 1) by omega, h2k] at h1 h2 ⊢; nlinarith

private theorem deriv_zero_of_qDeriv_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} (hq : q ≠ 1) {f g : 𝕜 → 𝕜} (hf : DifferentiableAt 𝕜 f 0) (hg : ContinuousAt g 0)
    (hfg : ∀ x ≠ 0, qDeriv q f x = g x) : deriv f 0 = g 0 := by
  have hslope : Filter.Tendsto (fun x : 𝕜 ↦ (f x - f 0) / x) (nhdsWithin 0 {0}ᶜ)
      (nhds (deriv f 0)) := by
    simpa [slope_def_field, div_eq_inv_mul, sub_zero] using
      hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt
  have hlim_q : Filter.Tendsto (qDeriv q f) (nhdsWithin 0 {0}ᶜ) (nhds (deriv f 0)) := by
    by_cases hq0 : q = 0
    · subst hq0; refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using by rw [qDeriv_of_ne_zero hx]; simp
    · have hcont : ContinuousAt (fun x : 𝕜 ↦ q * x) 0 := by fun_prop
      have hmap : Filter.Tendsto (fun x : 𝕜 ↦ q * x) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx using mul_ne_zero hq0 hx
      have hcomb := tendsto_const_nhds (x := (1 - q)⁻¹) |>.mul
        (hslope.sub (tendsto_const_nhds (x := q) |>.mul (hslope.comp hmap)))
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
      rw [show (1 - q)⁻¹ * (deriv f 0 - q * deriv f 0) = deriv f 0 by field_simp] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      dsimp only [Function.comp_apply]; rw [qDeriv_of_ne_zero hx]; field_simp; ring
  exact tendsto_nhds_unique
    (hlim_q.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using hfg x hx))
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

end Helpers

/-! ### Discrete $q$-Hermite I polynomials -/

section DiscreteQHermiteICommRing

variable {R : Type*} [CommRing R]

/-- Discrete $q$-Hermite I polynomial $h_n(x; q)$ over any commutative ring `R`. -/
def discreteQHermiteI (n : ℕ) (q x : R) : R :=
  ∑ k ∈ Finset.range (n + 1),
    q ^ ((n - k).choose 2) * QAnalogue.qBinom q n k * ∏ j ∈ Finset.range k, (x - q ^ j)

/-- Explicit finite-sum expansion of `QCalculus.discreteQHermiteI`. -/
theorem discreteQHermiteI_def (n : ℕ) (q x : R) :
    discreteQHermiteI n q x = ∑ k ∈ Finset.range (n + 1),
      q ^ ((n - k).choose 2) * QAnalogue.qBinom q n k * ∏ j ∈ Finset.range k, (x - q ^ j) := rfl

private theorem discreteQHermiteI_eq_sum_range_of_le {n m : ℕ} (hm : n + 1 ≤ m) (q x : R) :
    discreteQHermiteI n q x = ∑ k ∈ Finset.range m,
      q ^ (n - k).choose 2 * QAnalogue.qBinom q n k * ∏ j ∈ Finset.range k, (x - q ^ j) := by
  rw [discreteQHermiteI_def]
  refine Finset.sum_subset (Finset.range_mono hm) fun k _ hk ↦ ?_
  rw [QAnalogue.qBinom_eq_zero_of_lt q (by have := Finset.mem_range.not.mp hk; omega)]; simp

/-- Base case $h_0(x; q) = 1$. -/
@[simp, grind =] theorem discreteQHermiteI_zero (q x : R) : discreteQHermiteI 0 q x = 1 := by
  simp [discreteQHermiteI_def]

/-- Linear polynomial $h_1(x; q) = x$. -/
@[simp, grind =] theorem discreteQHermiteI_one (q x : R) : discreteQHermiteI 1 q x = x := by
  simp [discreteQHermiteI_def, Finset.sum_range_succ]

/-- Quadratic polynomial $h_2(x; q) = x^2 - (1 - q)$. -/
theorem discreteQHermiteI_two (q x : R) : discreteQHermiteI 2 q x = x ^ 2 - (1 - q) := by
  rw [discreteQHermiteI_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.choose_two_right, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv,
    Nat.sub_self, Nat.choose_self, pow_zero, pow_one, QAnalogue.qBinom_zero_right,
    QAnalogue.qBinom_one_right, QAnalogue.qBinom_self, QAnalogue.qInt_succ, QAnalogue.qInt_zero,
    Finset.prod_range_zero, Finset.prod_range_succ]; ring

/-- Characteristic-free $q$-difference lowering identity for $h_{n+1}(x; q)$. -/
theorem discreteQHermiteI_sub_mul (n : ℕ) (q x : R) :
    discreteQHermiteI (n + 1) q x - discreteQHermiteI (n + 1) q (q * x) =
      (1 - q) * x * QAnalogue.qInt q (n + 1) * discreteQHermiteI n q x := by
  rw [discreteQHermiteI_def, discreteQHermiteI_def, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ', discreteQHermiteI_def, Finset.mul_sum]
  simp only [Finset.prod_range_zero, sub_self, add_zero, Nat.succ_sub_succ_eq_sub, ← mul_sub]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_range_sub_pow_sub_mul q x k]
  linear_combination
    (q ^ (n - k).choose 2 * ((1 - q) * x) * ∏ j ∈ Finset.range k, (x - q ^ j)) *
      QAnalogue.qBinom_succ_mul_qInt q n k

/-- Three-term recurrence $h_{n+2}(x; q) = x h_{n+1}(x; q) - q^n (1 - q^{n+1}) h_n(x; q)$. -/
theorem discreteQHermiteI_succ_succ (n : ℕ) (q x : R) :
    discreteQHermiteI (n + 2) q x =
      x * discreteQHermiteI (n + 1) q x - q ^ n * (1 - q ^ (n + 1)) * discreteQHermiteI n q x := by
  let P : ℕ → R := fun k ↦ ∏ j ∈ Finset.range k, (x - q ^ j)
  have hxh : x * discreteQHermiteI (n + 1) q x =
      (∑ k ∈ Finset.range (n + 2),
        q ^ (n + 1 - k).choose 2 * QAnalogue.qBinom q (n + 1) k * P (k + 1)) +
      ∑ m ∈ Finset.range (n + 3),
        q ^ ((n + 1 - m).choose 2 + m) * QAnalogue.qBinom q (n + 1) m * P m := by
    rw [Finset.sum_range_succ (n := n + 2),
      QAnalogue.qBinom_eq_zero_of_lt q (by omega : n + 1 < n + 2), mul_zero, zero_mul, add_zero,
      ← Finset.sum_add_distrib, discreteQHermiteI_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : x * P k = P (k + 1) + q ^ k * P k := by dsimp [P]; rw [Finset.prod_range_succ]; ring
    rw [pow_add]; linear_combination
      (q ^ (n + 1 - k).choose 2 * QAnalogue.qBinom q (n + 1) k) * hmul
  rw [discreteQHermiteI_def (n + 2), hxh,
    discreteQHermiteI_eq_sum_range_of_le (by omega : n + 1 ≤ n + 3), Finset.mul_sum,
    Finset.sum_range_succ' (n := n + 2), Finset.sum_range_succ' (n := n + 2),
    Finset.sum_range_succ' (n := n + 2)]
  simp only [Nat.sub_zero, add_zero, QAnalogue.qBinom_zero_right, mul_one,
    Finset.prod_range_zero, Nat.succ_sub_succ_eq_sub, P]
  have h0 : q ^ (n + 2).choose 2 =
      q ^ (n + 1).choose 2 - q ^ n * (1 - q ^ (n + 1)) * q ^ n.choose 2 := by
    rw [choose_two_succ (n + 1), choose_two_succ n, pow_add, pow_add]; ring
  rw [show ∀ a b c d e : R, (a + (b + c)) - (d + e) = (a + b - d) + (c - e) by intros; abel, ← h0]
  congr 1; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← mul_assoc (q ^ n * (1 - q ^ (n + 1))), ← mul_assoc (q ^ n * (1 - q ^ (n + 1))),
    ← add_mul, ← sub_mul]; congr 1
  rcases eq_or_lt_of_le hk_le with rfl | hlt
  · simp
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt2
    · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega : k < k + 1)]
      simp [QAnalogue.qBinom_succ_succ, add_comm]
    · set r := n - (k + 1)
      have hpas3 := QAnalogue.qBinom_succ_succ' q n k
      rw [show n - k = r + 1 by omega] at hpas3
      have hpow_n : q ^ n * q ^ r.choose 2 = q ^ (r + 1).choose 2 * q ^ (k + 1) := by
        rw [← pow_add, show n + r.choose 2 = (r + 1).choose 2 + (k + 1) by
          have := choose_two_succ r; omega, pow_add]
      rw [show (n + 1 - k).choose 2 = (r + 1).choose 2 + (r + 1) by
          rw [show n + 1 - k = (r + 1) + 1 by omega, choose_two_succ],
        show (n - k).choose 2 = (r + 1).choose 2 by congr 1; omega,
        QAnalogue.qBinom_succ_succ q (n + 1) k, pow_add, pow_add,
        show q ^ (n + 1) = q ^ (r + 1) * q ^ (k + 1) by
          rw [← pow_add, show r + 1 + (k + 1) = n + 1 by omega]]
      linear_combination
        (q ^ (r + 1).choose 2 * q ^ (r + 1) * q ^ (k + 1)) * QAnalogue.qBinom_succ_succ q n k -
        (q ^ (r + 1).choose 2 * q ^ (k + 1)) * hpas3 +
        ((1 - q ^ (r + 1) * q ^ (k + 1)) * QAnalogue.qBinom q n (k + 1)) * hpow_n

end DiscreteQHermiteICommRing

section DiscreteQHermiteIField

variable {K : Type*} [Field K]

/-- Backward-shift formula
$h_{n+1}(x / q; q) = h_{n+1}(x; q) + (1 - q)(x / q)[n + 1]_q h_n(x / q; q)$ ($q \ne 0$). -/
theorem discreteQHermiteI_div_eq_add {q : K} (hq : q ≠ 0) (n : ℕ) (x : K) :
    discreteQHermiteI (n + 1) q (x / q) =
      discreteQHermiteI (n + 1) q x +
        (1 - q) * (x / q) * QAnalogue.qInt q (n + 1) * discreteQHermiteI n q (x / q) := by
  have h := discreteQHermiteI_sub_mul n q (x / q); rw [mul_div_cancel₀ x hq] at h
  linear_combination h

private theorem discreteQHermiteI_shift_rec {q : K} (hq : q ≠ 0) (n : ℕ) (x : K) :
    discreteQHermiteI (n + 2) q x =
      q ^ (n + 1) * x * discreteQHermiteI (n + 1) q (x / q) -
        q ^ n * (1 - q ^ (n + 1)) * discreteQHermiteI n q (x / q) := by
  have hdiv := discreteQHermiteI_div_eq_add hq (n + 1) x
  rw [mul_right_comm (1 - q) (x / q), QAnalogue.one_sub_mul_qInt] at hdiv
  have hsub : x / q - (1 - q ^ (n + 2)) * (x / q) = q ^ (n + 1) * x := by
    rw [pow_succ]; field_simp; ring
  linear_combination discreteQHermiteI_succ_succ n q (x / q) - hdiv +
    discreteQHermiteI (n + 1) q (x / q) * hsub

/-- Raising relation $h_n(x; q) = (1 - x^2) h_n(x / q; q) + q^{-n} x h_{n+1}(x; q)$ ($q \ne 0$). -/
theorem discreteQHermiteI_raising {q : K} (hq : q ≠ 0) (n : ℕ) (x : K) :
    discreteQHermiteI n q x =
      (1 - x ^ 2) * discreteQHermiteI n q (x / q) +
        (q ^ n)⁻¹ * x * discreteQHermiteI (n + 1) q x := by
  cases n with
  | zero => simp; ring
  | succ n =>
    have h2 := discreteQHermiteI_div_eq_add hq n x
    rw [mul_right_comm (1 - q) (x / q), QAnalogue.one_sub_mul_qInt] at h2
    have hq2 : (q ^ (n + 1))⁻¹ * q ^ n * x = x / q := by rw [pow_succ]; field_simp
    linear_combination
      -(q ^ (n + 1))⁻¹ * x * discreteQHermiteI_shift_rec hq n x - h2 -
      (x ^ 2 * discreteQHermiteI (n + 1) q (x / q)) * inv_mul_cancel₀ (pow_ne_zero (n + 1) hq) +
      ((1 - q ^ (n + 1)) * discreteQHermiteI n q (x / q)) * hq2

end DiscreteQHermiteIField

section DiscreteQHermiteINormed

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Basic hypergeometric representation
$h_n(x; q) = q^{\binom{n}{2}} {}_2\phi_1(q^{-n}, x^{-1}; 0 \mid q; -q x)$. -/
theorem discreteQHermiteI_eq_phi21 {q x : 𝕜} (hq : q ≠ 0) (hx : x ≠ 0) (n : ℕ)
    (hqq : ∀ k ≤ n, TauCeti.qPochhammer q q k ≠ 0) :
    discreteQHermiteI n q x = q ^ n.choose 2 * phi21 ((q ^ n)⁻¹) x⁻¹ 0 q (-(q * x)) := by
  rw [phi21_inv_pow_eq_sum_range hq n x⁻¹ 0 (-(q * x)), Finset.mul_sum, discreteQHermiteI_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hprod : TauCeti.qPochhammer x⁻¹ q k * x ^ k = ∏ j ∈ Finset.range k, (x - q ^ j) := by
    rw [TauCeti.qPochhammer_def, show x ^ k = ∏ _j ∈ Finset.range k, x by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp
  rw [TauCeti.qPochhammer_zero_left, mul_one, ← neg_mul, mul_pow, ← hprod, div_mul_eq_mul_div,
    ← mul_div_assoc, eq_div_iff (hqq k hkn)]
  linear_combination -(TauCeti.qPochhammer x⁻¹ q k * x ^ k) * qPochhammer_inv_pow_mul_neg_pow hq hkn

/-- Basic hypergeometric formula for $h_n(x; q)$ when $\lVert q \rVert < 1$. -/
theorem discreteQHermiteI_eq_phi21_of_norm_lt_one {q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx : x ≠ 0) (n : ℕ) :
    discreteQHermiteI n q x = q ^ n.choose 2 * phi21 ((q ^ n)⁻¹) x⁻¹ 0 q (-(q * x)) :=
  discreteQHermiteI_eq_phi21 hq0 hx n fun k _ ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq k

/-- Continuity of $x \mapsto h_n(x; q)$ on any normed field `𝕜`. -/
theorem continuous_discreteQHermiteI (n : ℕ) (q : 𝕜) : Continuous (discreteQHermiteI n q) := by
  unfold discreteQHermiteI; fun_prop

/-- Weight / Type I integrating factor $w_I(x; q) = (q^2 x^2; q^2)_\infty$. -/
noncomputable def discreteQHermiteIWeight (q x : 𝕜) : 𝕜 :=
  TauCeti.qPochhammerInf (q ^ 2 * x ^ 2) (q ^ 2)

/-- Explicit definition of `QCalculus.discreteQHermiteIWeight`. -/
theorem discreteQHermiteIWeight_def (q x : 𝕜) :
    discreteQHermiteIWeight q x = TauCeti.qPochhammerInf (q ^ 2 * x ^ 2) (q ^ 2) := rfl

@[simp, grind =] theorem discreteQHermiteIWeight_zero_right (q : 𝕜) :
    discreteQHermiteIWeight q 0 = 1 := by simp [discreteQHermiteIWeight_def]

@[simp, grind =] theorem discreteQHermiteIWeight_zero_left (x : 𝕜) :
    discreteQHermiteIWeight 0 x = 1 := by simp [discreteQHermiteIWeight_def]

/-- Scaling by $q^{-1}$: $w_I(x / q; q) = (x^2; q^2)_\infty$ for $q \ne 0$. -/
theorem discreteQHermiteIWeight_div {q : 𝕜} (hq : q ≠ 0) (x : 𝕜) :
    discreteQHermiteIWeight q (x / q) = TauCeti.qPochhammerInf (x ^ 2) (q ^ 2) := by
  rw [discreteQHermiteIWeight_def, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hq)]

/-- Factorization $(q^2 x^2; q^2)_\infty = (q x; q)_\infty (-q x; q)_\infty$ for
$\lVert q \rVert < 1$ over a complete normed field `𝕜`. -/
theorem discreteQHermiteIWeight_eq_mul_qPochhammerInf [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (x : 𝕜) :
    discreteQHermiteIWeight q x =
      TauCeti.qPochhammerInf (q * x) q * TauCeti.qPochhammerInf (-(q * x)) q := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hfin : ∀ m : ℕ, TauCeti.qPochhammer (q ^ 2 * x ^ 2) (q ^ 2) m =
      TauCeti.qPochhammer (q * x) q m * TauCeti.qPochhammer (-(q * x)) q m := fun m ↦ by
    simp only [TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [pow_right_comm]; ring
  exact tendsto_nhds_unique ((TauCeti.tendsto_qPochhammer hq2 (q ^ 2 * x ^ 2)).congr hfin)
    ((TauCeti.tendsto_qPochhammer hq (q * x)).mul (TauCeti.tendsto_qPochhammer hq (-(q * x))))

end DiscreteQHermiteINormed

section DiscreteQHermiteIDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Differentiability of $x \mapsto h_n(x; q)$ on any nontrivially normed field `𝕜`. -/
theorem differentiable_discreteQHermiteI (n : ℕ) (q : 𝕜) :
    Differentiable 𝕜 (discreteQHermiteI n q) := by
  unfold discreteQHermiteI; fun_prop

/-- Forward lowering relation $D_q h_{n+1}(x; q) = [n + 1]_q h_n(x; q)$ for $q \ne 1$. -/
theorem qDeriv_discreteQHermiteI {q : 𝕜} (hq : q ≠ 1) (n : ℕ) (x : 𝕜) :
    qDeriv q (discreteQHermiteI (n + 1) q) x =
      QAnalogue.qInt q (n + 1) * discreteQHermiteI n q x := by
  have hne : ∀ t : 𝕜, t ≠ 0 → qDeriv q (discreteQHermiteI (n + 1) q) t =
      QAnalogue.qInt q (n + 1) * discreteQHermiteI n q t := fun t ht ↦ by
    rw [qDeriv_of_ne_zero ht, discreteQHermiteI_sub_mul]
    have h1q : (1 - q) * t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq.symm) ht; field_simp
  by_cases hx : x = 0
  · subst hx; rw [qDeriv_zero]
    exact deriv_zero_of_qDeriv_eq hq (differentiable_discreteQHermiteI (n + 1) q 0)
      (continuous_const.mul (continuous_discreteQHermiteI n q)).continuousAt hne
  · exact hne x hx

/-- Backward lowering $D_{q^{-1}} h_{n+1}(x; q) = [n + 1]_q h_n(x / q; q)$ ($q \ne 0, 1$). -/
theorem qDerivInv_discreteQHermiteI {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) (x : 𝕜) :
    qDerivInv q (discreteQHermiteI (n + 1) q) x =
      QAnalogue.qInt q (n + 1) * discreteQHermiteI n q (x / q) := by
  by_cases hx : x = 0
  · subst hx; rw [qDerivInv_zero, zero_div, ← qDeriv_zero q, qDeriv_discreteQHermiteI hq1]
  · rw [qDerivInv_eq_qDeriv_div q _ hx hq0, qDeriv_discreteQHermiteI hq1]

/-- Second-order Type I $q$-difference equation for $h_n(x; q)$ ($q \ne 0, 1$). -/
theorem discreteQHermiteI_qDiffEq {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) (x : 𝕜) :
    q⁻¹ * qDerivInv q (qDeriv q (discreteQHermiteI n q)) x +
        (-x / (1 - q)) * qDerivInv q (discreteQHermiteI n q) x +
        (q ^ (1 - (n : ℤ)) * QAnalogue.qInt q n / (1 - q)) * discreteQHermiteI n q x = 0 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  rcases n with _ | _ | n
  · have h0 : discreteQHermiteI 0 q = fun _ ↦ (1 : 𝕜) := funext (discreteQHermiteI_zero q)
    rw [show qDeriv q (discreteQHermiteI 0 q) = fun _ ↦ (0 : 𝕜) from
      funext fun t ↦ by rw [h0, qDeriv_const], h0, qDerivInv_const, qDerivInv_const]; simp
  · rw [show qDeriv q (discreteQHermiteI 1 q) = fun _ ↦ (1 : 𝕜) from funext fun t ↦ by
      rw [qDeriv_discreteQHermiteI hq1]; simp, qDerivInv_const,
      qDerivInv_discreteQHermiteI hq0 hq1]; simp; ring
  · rw [show qDeriv q (discreteQHermiteI (n + 2) q) =
        fun t ↦ QAnalogue.qInt q (n + 2) * discreteQHermiteI (n + 1) q t from
      funext (qDeriv_discreteQHermiteI hq1 (n + 1)), qDerivInv_discreteQHermiteI hq0 hq1 (n + 1) x,
      show q ^ (1 - ((n + 2 : ℕ) : ℤ)) = (q ^ (n + 1))⁻¹ by
        rw [Nat.cast_add, Nat.cast_ofNat, show (1 : ℤ) - ((n : ℤ) + 2) = -((n + 1 : ℕ) : ℤ) by
          omega, zpow_neg, zpow_natCast]]
    have hdi : qDerivInv q (fun t ↦ QAnalogue.qInt q (n + 2) * discreteQHermiteI (n + 1) q t) x =
        QAnalogue.qInt q (n + 2) * QAnalogue.qInt q (n + 1) * discreteQHermiteI n q (x / q) := by
      by_cases hx : x = 0
      · subst hx
        rw [qDerivInv_zero, zero_div, deriv_const_mul _ (differentiable_discreteQHermiteI _ q 0),
          ← qDeriv_zero q, qDeriv_discreteQHermiteI hq1]; ring
      · rw [qDerivInv_const_mul q _ _ hx, qDerivInv_discreteQHermiteI hq0 hq1 n x]; ring
    rw [hdi, discreteQHermiteI_shift_rec hq0 n x, qInt_eq_one_sub_pow_div hq1 (n + 1), pow_succ q n]
    field_simp; ring

/-- Type I $q$-difference equation witness `IsQDiffSolutionI` for $h_n(x; q)$. -/
theorem isQDiffSolutionI_discreteQHermiteI {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) :
    IsQDiffSolutionI q (fun x ↦ -x / (1 - q))
      (fun _ ↦ q ^ (1 - (n : ℤ)) * QAnalogue.qInt q n / (1 - q))
      (discreteQHermiteI n q) Set.univ :=
  fun x _ ↦ discreteQHermiteI_qDiffEq hq0 hq1 n x

/-- $D_{q^{-1}}$-derivative of `discreteQHermiteIWeight` ($\lVert q \rVert < 1$, $q, x \ne 0$). -/
theorem qDerivInv_discreteQHermiteIWeight [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (discreteQHermiteIWeight q) x =
      -(q * x / (1 - q)) * discreteQHermiteIWeight q x := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  rw [show discreteQHermiteIWeight q = fun t ↦ TauCeti.qPochhammerInf (q ^ 2 * t ^ 2) (q ^ 2)
      from rfl, qDerivInv_qPochhammerInf_sq hq hq0 (q ^ 2) hx]; field_simp

/-- Type I integrating factor witness for `discreteQHermiteIWeight`. -/
theorem isQIntegratingFactorI_discreteQHermiteIWeight [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    IsQIntegratingFactorI q (fun x ↦ -x / (1 - q)) (discreteQHermiteIWeight q)
      {x : 𝕜 | x ≠ 0} := fun x hx ↦ by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  rw [qDerivInv_discreteQHermiteIWeight hq hq0 hx]; field_simp

/-- Weighted Rodrigues raising identity:
$D_q\big(w_I(\cdot / q; q) h_n(\cdot / q; q)\big)(x) =
  -\frac{q^{-n}}{1 - q} w_I(x; q) h_{n+1}(x; q)$. -/
theorem qDeriv_discreteQHermiteIWeight_div_mul [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) {x : 𝕜} (hx : x ≠ 0) (n : ℕ) :
    qDeriv q (fun t ↦ discreteQHermiteIWeight q (t / q) * discreteQHermiteI n q (t / q)) x =
      -((q ^ n)⁻¹ / (1 - q)) * discreteQHermiteIWeight q x * discreteQHermiteI (n + 1) q x := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [qDeriv_of_ne_zero hx, mul_div_cancel_left₀ x hq0, discreteQHermiteIWeight_div hq0 x]
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq2 (x ^ 2)
  rw [mul_comm (x ^ 2) (q ^ 2)] at hshift
  rw [hshift, ← discreteQHermiteIWeight_def, discreteQHermiteI_raising hq0 n x]; field_simp; ring

end DiscreteQHermiteIDeriv

/-! ### Discrete $q$-Hermite II polynomials -/

section DiscreteQHermiteIIField

variable {K : Type*} [Field K]

/-- Discrete $q$-Hermite II polynomial $\widetilde{h}_n(x; q)$ over any field `K`. -/
def discreteQHermiteII (n : ℕ) (q x : K) : K :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    (-1 : K) ^ k * (q⁻¹) ^ (k * (2 * (n - k) - 1)) * QAnalogue.qBinom q n (2 * k) *
      TauCeti.qPochhammer q (q ^ 2) k * x ^ (n - 2 * k)

/-- Explicit finite-sum expansion of `QCalculus.discreteQHermiteII`. -/
theorem discreteQHermiteII_def (n : ℕ) (q x : K) :
    discreteQHermiteII n q x = ∑ k ∈ Finset.range (n / 2 + 1),
      (-1 : K) ^ k * (q⁻¹) ^ (k * (2 * (n - k) - 1)) * QAnalogue.qBinom q n (2 * k) *
        TauCeti.qPochhammer q (q ^ 2) k * x ^ (n - 2 * k) := rfl

private theorem discreteQHermiteII_eq_sum_range_of_le {n m : ℕ} (hm : n / 2 + 1 ≤ m) (q x : K) :
    discreteQHermiteII n q x = ∑ k ∈ Finset.range m,
      (-1 : K) ^ k * (q⁻¹) ^ (k * (2 * (n - k) - 1)) * QAnalogue.qBinom q n (2 * k) *
        TauCeti.qPochhammer q (q ^ 2) k * x ^ (n - 2 * k) := by
  rw [discreteQHermiteII_def]
  refine Finset.sum_subset (Finset.range_mono hm) fun k _ hk ↦ ?_
  rw [QAnalogue.qBinom_eq_zero_of_lt q (by have := Finset.mem_range.not.mp hk; omega)]; simp

/-- Base case $\widetilde{h}_0(x; q) = 1$. -/
@[simp, grind =] theorem discreteQHermiteII_zero (q x : K) : discreteQHermiteII 0 q x = 1 := by
  simp [discreteQHermiteII_def]

/-- Linear polynomial $\widetilde{h}_1(x; q) = x$. -/
@[simp, grind =] theorem discreteQHermiteII_one (q x : K) : discreteQHermiteII 1 q x = x := by
  simp [discreteQHermiteII_def]

/-- Quadratic polynomial $\widetilde{h}_2(x; q) = x^2 - q^{-1} (1 - q)$. -/
theorem discreteQHermiteII_two (q x : K) : discreteQHermiteII 2 q x = x ^ 2 - q⁻¹ * (1 - q) := by
  rw [discreteQHermiteII_def, show 2 / 2 + 1 = 2 by decide, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.zero_mul, Nat.sub_zero, pow_zero, one_mul, QAnalogue.qBinom_zero_right,
    TauCeti.qPochhammer_zero, pow_one, mul_one, Nat.reduceSub, Nat.reduceMul,
    QAnalogue.qBinom_self, TauCeti.qPochhammer_one]; ring

/-- Algebraic backward-difference lowering identity for $\widetilde{h}_{n+1}(x; q)$ ($q \ne 0$). -/
theorem discreteQHermiteII_sub_div {q : K} (hq : q ≠ 0) (n : ℕ) (x : K) :
    discreteQHermiteII (n + 1) q x - discreteQHermiteII (n + 1) q (x / q) =
      (1 - q⁻¹) * x * ((q ^ n)⁻¹ * QAnalogue.qInt q (n + 1)) * discreteQHermiteII n q x := by
  rw [discreteQHermiteII_def (n + 1), discreteQHermiteII_def (n + 1), ← Finset.sum_sub_distrib,
    discreteQHermiteII_eq_sum_range_of_le (by omega : n / 2 + 1 ≤ (n + 1) / 2 + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ (n + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases h2k : 2 * k ≤ n
  · set d := n - 2 * k
    have hd1 : n + 1 - 2 * k = d + 1 := by omega
    have hexp : k * (2 * (n + 1 - k) - 1) + d = n + k * (2 * (n - k) - 1) := by
      cases k with
      | zero => simp [d]
      | succ k =>
        rw [show 2 * (n + 1 - (k + 1)) - 1 = (2 * (n - (k + 1)) - 1) + 2 by omega]
        nlinarith [show d + 2 * (k + 1) = n by omega]
    have habs := QAnalogue.qBinom_mul_qInt_sub q n (2 * k); rw [hd1] at habs ⊢
    rw [← mul_sub, show x ^ (d + 1) - (x / q) ^ (d + 1) =
        (1 - q⁻¹) * QAnalogue.qInt q⁻¹ (d + 1) * x * x ^ d by
        rw [div_eq_mul_inv, mul_pow, ← mul_one_sub, ← QAnalogue.one_sub_mul_qInt, pow_succ]; ring,
      qInt_inv_succ hq d]
    have hqpow : (q⁻¹) ^ (k * (2 * (n + 1 - k) - 1)) * (q⁻¹) ^ d =
        (q ^ n)⁻¹ * (q⁻¹) ^ (k * (2 * (n - k) - 1)) := by rw [← pow_add, hexp, pow_add, inv_pow]
    linear_combination
      ((-1 : K) ^ k * TauCeti.qPochhammer q (q ^ 2) k * (1 - q⁻¹) * x * x ^ d *
        QAnalogue.qBinom q (n + 1) (2 * k) * QAnalogue.qInt q (d + 1)) * hqpow +
      ((-1 : K) ^ k * (q ^ n)⁻¹ * (q⁻¹) ^ (k * (2 * (n - k) - 1)) *
        TauCeti.qPochhammer q (q ^ 2) k * (1 - q⁻¹) * x * x ^ d) * habs
  · simp only [show n + 1 - 2 * k = 0 by omega, pow_zero, sub_self,
      QAnalogue.qBinom_eq_zero_of_lt q (by omega : n < 2 * k), mul_zero, zero_mul]

/-- Three-term recurrence
$\widetilde{h}_{n+2}(x; q) = x \widetilde{h}_{n+1}(x; q) -
q^{-(2 n + 1)} (1 - q^{n+1}) \widetilde{h}_n(x; q)$ ($q \ne 0$). -/
theorem discreteQHermiteII_succ_succ {q : K} (hq : q ≠ 0) (n : ℕ) (x : K) :
    discreteQHermiteII (n + 2) q x =
      x * discreteQHermiteII (n + 1) q x -
        (q ^ (2 * n + 1))⁻¹ * (1 - q ^ (n + 1)) * discreteQHermiteII n q x := by
  rw [discreteQHermiteII_def (n + 2), show (n + 2) / 2 + 1 = n / 2 + 2 by omega,
    discreteQHermiteII_eq_sum_range_of_le (by omega : (n + 1) / 2 + 1 ≤ n / 2 + 2) (n := n + 1),
    discreteQHermiteII_def n, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_range_succ' (n := n / 2 + 1), Finset.sum_range_succ' (n := n / 2 + 1)]
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul,
    QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero, mul_one]
  rw [← pow_succ' x (n + 1), add_sub_right_comm, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h2k : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  have hexp_lhs : (k + 1) * (2 * (n + 2 - (k + 1)) - 1) =
      (2 * n + 1) + k * (2 * (n - k) - 1) := by
    cases k with
    | zero => omega
    | succ k =>
      rw [show 2 * (n + 2 - (k + 2)) - 1 = (2 * (n - (k + 1)) - 1) + 2 by omega]
      nlinarith [show 2 * n + 1 = 2 * (k + 1) + (2 * (n - (k + 1)) - 1) + 2 by omega]
  have hbin_rel :
      q ^ (2 * k + 2) * QAnalogue.qBinom q (n + 1) (2 * k + 2) * (1 - q ^ (2 * k + 1)) +
        (1 - q ^ (n + 1)) * QAnalogue.qBinom q n (2 * k) =
      QAnalogue.qBinom q (n + 2) (2 * k + 2) * (1 - q ^ (2 * k + 1)) := by
    linear_combination
      -(1 - q ^ (2 * k + 1)) * QAnalogue.qBinom_succ_succ q (n + 1) (2 * k + 1) -
      (1 - q) * QAnalogue.qBinom_succ_mul_qInt q n (2 * k) +
      QAnalogue.qBinom q (n + 1) (2 * k + 1) * QAnalogue.one_sub_mul_qInt q (2 * k + 1) -
      QAnalogue.qBinom q n (2 * k) * QAnalogue.one_sub_mul_qInt q (n + 1)
  set C := (-1 : K) ^ k * (q⁻¹) ^ (2 * n + 1) * (q⁻¹) ^ (k * (2 * (n - k) - 1)) *
    TauCeti.qPochhammer q (q ^ 2) k * x ^ (n - 2 * k)
  rw [show TauCeti.qPochhammer q (q ^ 2) (k + 1) =
      TauCeti.qPochhammer q (q ^ 2) k * (1 - q ^ (2 * k + 1)) by
      rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_succ'],
    show n + 2 - 2 * (k + 1) = n - 2 * k by omega, hexp_lhs, pow_add, inv_pow, pow_one (-1 : K),
    show 2 * (k + 1) = 2 * k + 2 by omega]
  by_cases hle : 2 * k + 2 ≤ n + 1
  · have hqstep : (q⁻¹) ^ ((k + 1) * (2 * (n + 1 - (k + 1)) - 1)) =
        (q⁻¹) ^ (2 * n + 1) * (q⁻¹) ^ (k * (2 * (n - k) - 1)) * q ^ (2 * k + 2) := by
      have hexp2 : (k + 1) * (2 * (n + 1 - (k + 1)) - 1) + (2 * k + 2) =
          (2 * n + 1) + k * (2 * (n - k) - 1) := by
        nlinarith [hexp_lhs, show 2 * (n + 1 - (k + 1)) - 1 + 2 = 2 * (n + 2 - (k + 1)) - 1 by
          omega]
      rw [← pow_add, ← hexp2, pow_add, mul_assoc, inv_pow q (2 * k + 2),
        inv_mul_cancel₀ (pow_ne_zero (2 * k + 2) hq), mul_one]
    have hxpow : x * x ^ (n + 1 - (2 * k + 2)) = x ^ (n - 2 * k) := by
      rw [← pow_succ', show n + 1 - (2 * k + 2) + 1 = n - 2 * k by omega]
    rw [hqstep]
    linear_combination C * hbin_rel +
      ((-1 : K) ^ k * (q⁻¹) ^ (2 * n + 1) * (q⁻¹) ^ (k * (2 * (n - k) - 1)) * q ^ (2 * k + 2) *
        QAnalogue.qBinom q (n + 1) (2 * k + 2) *
        (TauCeti.qPochhammer q (q ^ 2) k * (1 - q ^ (2 * k + 1)))) * hxpow
  · have hzero : QAnalogue.qBinom q (n + 1) (2 * k + 2) = 0 :=
      QAnalogue.qBinom_eq_zero_of_lt q (by omega)
    rw [hzero] at hbin_rel ⊢; simp only [mul_zero, zero_mul, zero_add, zero_sub] at hbin_rel ⊢
    linear_combination C * hbin_rel

/-- Forward-shift formula
$\widetilde{h}_{n+1}(q x; q) = \widetilde{h}_{n+1}(x; q) -
(1 - q) q^{-n} [n + 1]_q x \widetilde{h}_n(q x; q)$ ($q \ne 0$). -/
theorem discreteQHermiteII_mul_eq_sub {q : K} (hq : q ≠ 0) (n : ℕ) (x : K) :
    discreteQHermiteII (n + 1) q (q * x) =
      discreteQHermiteII (n + 1) q x -
        (1 - q) * (q ^ n)⁻¹ * QAnalogue.qInt q (n + 1) * x * discreteQHermiteII n q (q * x) := by
  have h := discreteQHermiteII_sub_div hq n (q * x)
  rw [mul_div_cancel_left₀ x hq,
    show (1 - q⁻¹) * (q * x) = -(1 - q) * x by field_simp; ring] at h
  linear_combination h

private theorem discreteQHermiteII_shift_rec {q : K} (hq : q ≠ 0) (n : ℕ) (x : K) :
    discreteQHermiteII (n + 2) q x =
      (q ^ (n + 1))⁻¹ * x * discreteQHermiteII (n + 1) q (q * x) -
        (q ^ (2 * n + 1))⁻¹ * (1 - q ^ (n + 1)) * discreteQHermiteII n q (q * x) := by
  have hmul := discreteQHermiteII_mul_eq_sub hq (n + 1) x
  rw [mul_right_comm (1 - q), QAnalogue.one_sub_mul_qInt] at hmul
  have hcoef : q * x + (1 - q ^ (n + 2)) * (q ^ (n + 1))⁻¹ * x = (q ^ (n + 1))⁻¹ * x := by
    rw [pow_succ]; field_simp; ring
  linear_combination discreteQHermiteII_succ_succ hq n (q * x) - hmul +
    discreteQHermiteII (n + 1) q (q * x) * hcoef

/-- Raising relation
$(1 + x^2) \widetilde{h}_n(q x; q) = \widetilde{h}_n(x; q) + q^n x \widetilde{h}_{n+1}(x; q)$. -/
theorem discreteQHermiteII_raising {q : K} (hq : q ≠ 0) (n : ℕ) (x : K) :
    (1 + x ^ 2) * discreteQHermiteII n q (q * x) =
      discreteQHermiteII n q x + q ^ n * x * discreteQHermiteII (n + 1) q x := by
  cases n with
  | zero => simp; ring
  | succ n =>
    have h2 := discreteQHermiteII_mul_eq_sub hq n x
    rw [mul_right_comm (1 - q), QAnalogue.one_sub_mul_qInt] at h2
    have h3 : q ^ (n + 1) * (q ^ (2 * n + 1))⁻¹ = (q ^ n)⁻¹ := by
      rw [show 2 * n + 1 = (n + 1) + n by omega, pow_add q (n + 1) n]; field_simp
    linear_combination
      -(q ^ (n + 1) * x) * discreteQHermiteII_shift_rec hq n x + h2 -
      (x ^ 2 * discreteQHermiteII (n + 1) q (q * x)) * mul_inv_cancel₀ (pow_ne_zero (n + 1) hq) +
      ((1 - q ^ (n + 1)) * x * discreteQHermiteII n q (q * x)) * h3

end DiscreteQHermiteIIField

section DiscreteQHermiteIINormed

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Basic hypergeometric representation
$\widetilde{h}_n(x; q) = x^n {}_2\phi_1(q^{-n}, q^{-n+1}; 0 \mid q^2; -q^2 / x^2)$. -/
theorem discreteQHermiteII_eq_phi21 {q x : 𝕜} (hq : q ≠ 0) (hx : x ≠ 0) (n : ℕ)
    (hqq2 : ∀ k ≤ n / 2, TauCeti.qPochhammer (q ^ 2) (q ^ 2) k ≠ 0) :
    discreteQHermiteII n q x =
      x ^ n * phi21 (q ^ (-(n : ℤ))) (q ^ (1 - (n : ℤ))) 0 (q ^ 2) (-(q ^ 2) / x ^ 2) := by
  rw [phi21_eq_tsum, tsum_eq_sum (s := Finset.range (n / 2 + 1)), Finset.mul_sum,
    discreteQHermiteII_def]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2k : 2 * k ≤ n := by omega
    have hcoeff := qPochhammer_inv_pow_mul_neg_pow hq h2k
    rw [choose_two_eq_add_mul h2k, pow_add, qPochhammer_self_two_mul q k] at hcoeff
    have hxpow : x ^ n * (-(q ^ 2) / x ^ 2) ^ k =
        (-1 : 𝕜) ^ k * (-q) ^ (2 * k) * x ^ (n - 2 * k) := by
      rw [div_pow, ← pow_mul, show (-(q ^ 2)) ^ k = (-1 : 𝕜) ^ k * (-q) ^ (2 * k) by
          rw [← neg_one_mul, mul_pow, pow_mul, neg_sq],
        show x ^ n = x ^ (2 * k) * x ^ (n - 2 * k) by rw [← pow_add, Nat.add_sub_cancel' h2k]]
      field_simp
    rw [qPochhammer_inv_pow_pair hq n k, TauCeti.qPochhammer_zero_left, mul_one,
      div_mul_eq_mul_div, ← mul_div_assoc, eq_div_iff (hqq2 k hk_le), mul_left_comm (x ^ n),
      hxpow, inv_pow]
    apply mul_left_cancel₀ (pow_ne_zero (k * (2 * (n - k) - 1)) hq)
    apply mul_left_cancel₀ (pow_ne_zero ((n - 2 * k).choose 2) hq)
    linear_combination
      ((-1 : 𝕜) ^ k * q ^ (n - 2 * k).choose 2 * QAnalogue.qBinom q n (2 * k) *
        TauCeti.qPochhammer q (q ^ 2) k * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
        x ^ (n - 2 * k)) * mul_inv_cancel₀ (pow_ne_zero (k * (2 * (n - k) - 1)) hq) -
      ((-1 : 𝕜) ^ k * x ^ (n - 2 * k)) * hcoeff
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [qPochhammer_inv_pow_pair hq n k,
      qPochhammer_inv_pow_eq_zero_of_lt hq (by omega : n < 2 * k), zero_div, zero_mul]

/-- Basic hypergeometric formula for $\widetilde{h}_n(x; q)$ when $\lVert q \rVert < 1$. -/
theorem discreteQHermiteII_eq_phi21_of_norm_lt_one {q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx : x ≠ 0) (n : ℕ) :
    discreteQHermiteII n q x =
      x ^ n * phi21 (q ^ (-(n : ℤ))) (q ^ (1 - (n : ℤ))) 0 (q ^ 2) (-(q ^ 2) / x ^ 2) :=
  discreteQHermiteII_eq_phi21 hq0 hx n fun k _ ↦
    qPochhammer_self_ne_zero_of_norm_lt_one
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) k

/-- Continuity of $x \mapsto \widetilde{h}_n(x; q)$ on any normed field `𝕜`. -/
theorem continuous_discreteQHermiteII (n : ℕ) (q : 𝕜) : Continuous (discreteQHermiteII n q) := by
  unfold discreteQHermiteII; fun_prop

/-- Weight / Type II integrating factor $w_{II}(x; q) = (-x^2; q^2)_\infty^{-1}$. -/
noncomputable def discreteQHermiteIIWeight (q x : 𝕜) : 𝕜 :=
  (TauCeti.qPochhammerInf (-(x ^ 2)) (q ^ 2))⁻¹

/-- Explicit definition of `QCalculus.discreteQHermiteIIWeight`. -/
theorem discreteQHermiteIIWeight_def (q x : 𝕜) :
    discreteQHermiteIIWeight q x = (TauCeti.qPochhammerInf (-(x ^ 2)) (q ^ 2))⁻¹ := rfl

@[simp, grind =] theorem discreteQHermiteIIWeight_zero_right (q : 𝕜) :
    discreteQHermiteIIWeight q 0 = 1 := by simp [discreteQHermiteIIWeight_def]

@[simp, grind =] theorem discreteQHermiteIIWeight_zero_left (x : 𝕜) :
    discreteQHermiteIIWeight 0 x = (1 + x ^ 2)⁻¹ := by
  simp [discreteQHermiteIIWeight_def, sub_neg_eq_add]

/-- Forward-shift law $w_{II}(q x; q) = (1 + x^2) w_{II}(x; q)$. -/
theorem discreteQHermiteIIWeight_mul [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {x : 𝕜}
    (hw : TauCeti.qPochhammerInf (-(x ^ 2)) (q ^ 2) ≠ 0) :
    discreteQHermiteIIWeight q (q * x) = (1 + x ^ 2) * discreteQHermiteIIWeight q x := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-(x ^ 2))
  rw [sub_neg_eq_add, show -(x ^ 2) * q ^ 2 = -((q * x) ^ 2) by ring] at hshift
  have hw_qx : TauCeti.qPochhammerInf (-((q * x) ^ 2)) (q ^ 2) ≠ 0 :=
    fun h ↦ hw (by rw [hshift, h, mul_zero])
  have h1x2 : 1 + x ^ 2 ≠ 0 := fun h ↦ hw (by rw [hshift, h, zero_mul])
  rw [discreteQHermiteIIWeight_def, discreteQHermiteIIWeight_def, hshift]; field_simp

end DiscreteQHermiteIINormed

section DiscreteQHermiteIIDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Differentiability of $x \mapsto \widetilde{h}_n(x; q)$ on `𝕜`. -/
theorem differentiable_discreteQHermiteII (n : ℕ) (q : 𝕜) :
    Differentiable 𝕜 (discreteQHermiteII n q) := by
  unfold discreteQHermiteII; fun_prop

/-- Backward lowering for $\widetilde{h}_{n+1}(x; q)$. -/
theorem qDerivInv_discreteQHermiteII {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) (x : 𝕜) :
    qDerivInv q (discreteQHermiteII (n + 1) q) x =
      (q ^ n)⁻¹ * QAnalogue.qInt q (n + 1) * discreteQHermiteII n q x := by
  have hne : ∀ t : 𝕜, t ≠ 0 → qDerivInv q (discreteQHermiteII (n + 1) q) t =
      (q ^ n)⁻¹ * QAnalogue.qInt q (n + 1) * discreteQHermiteII n q t := fun t ht ↦ by
    rw [qDerivInv_of_ne_zero ht, inv_mul_eq_div, discreteQHermiteII_sub_div hq0 n t]
    have h1qi : (1 - q⁻¹) * t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (inv_ne_one.mpr hq1).symm) ht
    field_simp
  by_cases hx : x = 0
  · subst hx; rw [qDerivInv_zero]
    exact deriv_zero_of_qDeriv_eq (inv_ne_one.mpr hq1)
      (differentiable_discreteQHermiteII (n + 1) q 0)
      (continuous_const.mul (continuous_discreteQHermiteII n q)).continuousAt hne
  · exact hne x hx

/-- Forward lowering $D_q \widetilde{h}_{n+1}(x; q) = q^{-n} [n + 1]_q \widetilde{h}_n(q x; q)$. -/
theorem qDeriv_discreteQHermiteII {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) (x : 𝕜) :
    qDeriv q (discreteQHermiteII (n + 1) q) x =
      (q ^ n)⁻¹ * QAnalogue.qInt q (n + 1) * discreteQHermiteII n q (q * x) := by
  by_cases hx : x = 0
  · subst hx; rw [qDeriv_zero, mul_zero, ← qDerivInv_zero q, qDerivInv_discreteQHermiteII hq0 hq1]
  · rw [qDeriv_eq_qDerivInv_mul q _ hx hq0, qDerivInv_discreteQHermiteII hq0 hq1]

/-- Second-order Type II $q$-difference equation for $\widetilde{h}_n(x; q)$ ($q \ne 0, 1$). -/
theorem discreteQHermiteII_qDiffEq {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) (x : 𝕜) :
    q⁻¹ * qDerivInv q (qDeriv q (discreteQHermiteII n q)) x +
        (-x / (1 - q)) * qDeriv q (discreteQHermiteII n q) x +
        (QAnalogue.qInt q n / (1 - q)) * discreteQHermiteII n q x = 0 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  rcases n with _ | _ | n
  · have h0 : discreteQHermiteII 0 q = fun _ ↦ (1 : 𝕜) := funext (discreteQHermiteII_zero q)
    rw [show qDeriv q (discreteQHermiteII 0 q) = fun _ ↦ (0 : 𝕜) from
      funext fun t ↦ by rw [h0, qDeriv_const], qDerivInv_const]; simp
  · rw [show qDeriv q (discreteQHermiteII 1 q) = fun _ ↦ (1 : 𝕜) from funext fun t ↦ by
      rw [qDeriv_discreteQHermiteII hq0 hq1]; simp, qDerivInv_const]; simp; ring
  · rw [show qDeriv q (discreteQHermiteII (n + 2) q) =
        fun t ↦ (q ^ (n + 1))⁻¹ * QAnalogue.qInt q (n + 2) *
          discreteQHermiteII (n + 1) q (q * t) from
      funext (qDeriv_discreteQHermiteII hq0 hq1 (n + 1))]
    have hd2 : q⁻¹ * qDerivInv q
        (fun t ↦ (q ^ (n + 1))⁻¹ * QAnalogue.qInt q (n + 2) *
          discreteQHermiteII (n + 1) q (q * t)) x =
        (q ^ (2 * n + 1))⁻¹ * QAnalogue.qInt q (n + 2) * QAnalogue.qInt q (n + 1) *
          discreteQHermiteII n q (q * x) := by
      by_cases hx : x = 0
      · subst hx
        have hdiff : DifferentiableAt 𝕜 (fun t ↦ discreteQHermiteII (n + 1) q (q * t)) 0 :=
          (differentiable_discreteQHermiteII (n + 1) q (q * 0)).comp 0
            (differentiableAt_id.const_mul q)
        rw [qDerivInv_zero, mul_zero, deriv_const_mul _ hdiff, deriv_comp_mul_left q, mul_zero,
          smul_eq_mul, ← qDerivInv_zero q, qDerivInv_discreteQHermiteII hq0 hq1 n 0,
          show 2 * n + 1 = (n + 1) + n by omega, pow_add q (n + 1) n]; field_simp
      · rw [qDerivInv_const_mul q _ _ hx, qDerivInv_comp_mul_left q q _ hx,
          qDerivInv_discreteQHermiteII hq0 hq1 n (q * x),
          show 2 * n + 1 = (n + 1) + n by omega, pow_add q (n + 1) n]; field_simp
    rw [hd2, discreteQHermiteII_shift_rec hq0 n x, qInt_eq_one_sub_pow_div hq1 (n + 1)]
    field_simp; ring

/-- Type II $q$-difference equation witness `IsQDiffSolutionII` for $\widetilde{h}_n(x; q)$. -/
theorem isQDiffSolutionII_discreteQHermiteII {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) :
    IsQDiffSolutionII q (fun x ↦ -x / (1 - q)) (fun _ ↦ QAnalogue.qInt q n / (1 - q))
      (discreteQHermiteII n q) Set.univ :=
  fun x _ ↦ discreteQHermiteII_qDiffEq hq0 hq1 n x

/-- Weighted Rodrigues raising identity (with the sharp negative sign):
$D_q\big(w_{II}(\cdot; q) \widetilde{h}_n(\cdot; q)\big)(x) =
  -\frac{q^n}{1 - q} w_{II}(x; q) \widetilde{h}_{n+1}(x; q)$. -/
theorem qDeriv_discreteQHermiteIIWeight_mul [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) {x : 𝕜} (hx : x ≠ 0) (hw : TauCeti.qPochhammerInf (-(x ^ 2)) (q ^ 2) ≠ 0)
    (n : ℕ) :
    qDeriv q (fun t ↦ discreteQHermiteIIWeight q t * discreteQHermiteII n q t) x =
      -(q ^ n / (1 - q)) * discreteQHermiteIIWeight q x * discreteQHermiteII (n + 1) q x := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  rw [qDeriv_of_ne_zero hx, discreteQHermiteIIWeight_mul hq hw, mul_comm (1 + x ^ 2),
    mul_assoc (discreteQHermiteIIWeight q x), ← mul_sub, discreteQHermiteII_raising hq0 n x]
  field_simp; ring

/-- $D_q$-derivative of `discreteQHermiteIIWeight` for $\lVert q \rVert < 1$, $q \ne 0$,
$x \ne 0$, and $(-x^2; q^2)_\infty \ne 0$. -/
theorem qDeriv_discreteQHermiteIIWeight [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {x : 𝕜} (hx : x ≠ 0) (hw : TauCeti.qPochhammerInf (-(x ^ 2)) (q ^ 2) ≠ 0) :
    qDeriv q (discreteQHermiteIIWeight q) x = (-x / (1 - q)) * discreteQHermiteIIWeight q x := by
  have h := qDeriv_discreteQHermiteIIWeight_mul hq hq0 hx hw 0
  rw [show (fun t ↦ discreteQHermiteIIWeight q t * discreteQHermiteII 0 q t) =
      discreteQHermiteIIWeight q from funext fun t ↦ by simp, pow_zero,
    discreteQHermiteII_one] at h; rw [h]; ring

/-- Type II integrating factor witness for `discreteQHermiteIIWeight`. -/
theorem isQIntegratingFactorII_discreteQHermiteIIWeight [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    IsQIntegratingFactorII q (fun x ↦ -x / (1 - q)) (discreteQHermiteIIWeight q)
      {x : 𝕜 | x ≠ 0 ∧ TauCeti.qPochhammerInf (-(x ^ 2)) (q ^ 2) ≠ 0} :=
  fun _ ⟨hx, hw⟩ ↦ qDeriv_discreteQHermiteIIWeight hq hq0 hx hw

end DiscreteQHermiteIIDeriv

/-- Counterexample refuting the positive sign in
$D_q\big(w_{II}(t; q) \widetilde{h}_n(t; q)\big)(x) =
  \frac{q^n}{1 - q} w_{II}(x; q) \widetilde{h}_{n+1}(x; q)$ at $q = 1 / 2$, $x = 1$, $n = 0$. -/
theorem exists_counterexample_discreteQHermiteIIWeight_pos_sign :
    ∃ (q x : ℝ) (n : ℕ), 0 < q ∧ q < 1 ∧ x ≠ 0 ∧
      TauCeti.qPochhammerInf (-(x ^ 2)) (q ^ 2) ≠ 0 ∧
      qDeriv q (fun t ↦ discreteQHermiteIIWeight q t * discreteQHermiteII n q t) x ≠
        (q ^ n / (1 - q)) * discreteQHermiteIIWeight q x * discreteQHermiteII (n + 1) q x := by
  have hw : TauCeti.qPochhammerInf (-(1 ^ 2 : ℝ)) ((1 / 2 : ℝ) ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero (by norm_num) fun k hk ↦ ?_
    have hnonpos : (-(1 ^ 2 : ℝ)) * ((1 / 2 : ℝ) ^ 2) ^ k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (by norm_num) k)
    linarith
  refine ⟨1 / 2, 1, 0, by norm_num, by norm_num, one_ne_zero, hw, ?_⟩
  rw [qDeriv_discreteQHermiteIIWeight_mul (by norm_num) (by norm_num) one_ne_zero hw 0, pow_zero,
    discreteQHermiteII_one, discreteQHermiteIIWeight_def]
  intro heq; exact inv_ne_zero hw (by linarith)

end QCalculus
