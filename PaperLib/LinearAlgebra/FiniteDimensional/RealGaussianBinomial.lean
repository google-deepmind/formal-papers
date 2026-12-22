module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

/-!
# Real-Variable Gaussian Binomial Coefficients

This module defines the real-variable Gaussian $q$-binomial coefficient
`Real.realQBinom q m k` ($\binom{m}{k}_q$ for $q, m \in \mathbb{R}$ and $k \in \mathbb{N}$) by the
falling $q$-product quotient
$$\binom{m}{k}_q = \prod_{i=0}^{k-1} \frac{q^{m-i} - 1}{q^{k-i} - 1}$$
and develops its algebraic, order-theoretic, and topological API:
- Boundary evaluations at $k = 0$ and $k = 1$, quotient-of-products representation, and agreement
  with `qBinom q n k` for natural-number upper arguments when $q > 1$.
- Multiplicative absorption, telescopic upper-argument shift, and primary and dual real-variable
  $q$-Pascal recurrences for $q > 1$.
- Boundary vanishing at $m = k - 1$, diagonal evaluation at $m = k$, nonnegativity on
  $[k - 1, \infty)$, strict positivity on $(k - 1, \infty)$, strict monotonicity and injectivity on
  $[k - 1, \infty)$ for $k \ge 1$ and $q > 1$, continuity in $m$ for $q > 0$, and intermediate-value
  surjectivity onto $[0, \infty)$.
- Concrete evaluation and non-integer preimage witnesses at $q = 2$.

## Main declarations

- `Real.realQBinom`, `Real.realQBinom_def`, `Real.realQBinom_zero_right`,
  `Real.realQBinom_one_right`: definition and boundary evaluations of the real-variable Gaussian
  $q$-binomial coefficient.
- `Real.realQBinom_eq_prod_div_prod`, `Real.realQBinom_natCast`, `Real.realQBinom_natCast_both`:
  product-quotient representation and compatibility bridges to `qBinom` at natural-number arguments.
- `Real.mul_realQBinom_succ`, `Real.mul_realQBinom_of_pos`, `Real.mul_realQBinom_sub_one`,
  `Real.realQBinom_succ`, `Real.realQBinom_eq_pow_mul_sub_one_add`, `Real.realQBinom_succ_dual`,
  `Real.realQBinom_eq_rpow_mul_sub_one_add`: multiplicative absorption, telescopic shift, and
  primary and dual real $q$-Pascal identities.
- `Real.realQBinom_self_sub_one`, `Real.realQBinom_self`, `Real.realQBinom_nonneg_of_sub_one_le`,
  `Real.realQBinom_pos_of_sub_one_lt`, `Real.strictMonoOn_realQBinom`,
  `Real.monotoneOn_realQBinom`, `Real.realQBinom_injOn`, `Real.realQBinom_le_iff_le`,
  `Real.realQBinom_lt_iff_lt`, `Real.realQBinom_eq_qBinom_iff`, `Real.realQBinom_eq_natCast_iff`,
  `Real.continuous_realQBinom`, `Real.exists_realQBinom_eq`: boundary values, sign, strict and weak
  monotonicity, order-reflection equivalences, continuity, and surjectivity onto $[0, \infty)$ on
  $[k - 1, \infty)$.
- `Real.realQBinom_two_three_two`, `Real.exists_realQBinom_two_eq_five`: concrete witnesses at
  $q = 2$.

## References

* Yunjing Shan, Junling Zhou, *On cover-free families of finite vector spaces*, arXiv:2407.20614
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

section RealQBinomBasic

/-- The real-variable Gaussian $q$-binomial coefficient $\binom{m}{k}_q$ for $q, m \in \mathbb{R}$
and $k \in \mathbb{N}$, defined by $\prod_{i=0}^{k-1} \frac{q^{m-i} - 1}{q^{k-i} - 1}$. -/
noncomputable def realQBinom (q m : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (q ^ (m - i) - 1) / (q ^ (k - i) - 1)

/-- Definitional unfolding of `realQBinom` as a finite product of quotients. -/
theorem realQBinom_def (q m : ℝ) (k : ℕ) :
    realQBinom q m k = ∏ i ∈ Finset.range k, (q ^ (m - i) - 1) / (q ^ (k - i) - 1) := rfl

/-- At lower index $k = 0$, $\binom{m}{0}_q = 1$ for all $q, m \in \mathbb{R}$. -/
@[simp, grind =]
theorem realQBinom_zero_right (q m : ℝ) : realQBinom q m 0 = 1 := by
  simp [realQBinom_def]

/-- At lower index $k = 1$, $\binom{m}{1}_q = (q^m - 1) / (q - 1)$ for all
$q, m \in \mathbb{R}$. -/
theorem realQBinom_one_right (q m : ℝ) : realQBinom q m 1 = (q ^ m - 1) / (q - 1) := by
  simp [realQBinom_def]

/-- Quotient-of-products representation of `realQBinom`: for all $q, m \in \mathbb{R}$ and
$k \in \mathbb{N}$,
$\binom{m}{k}_q = \bigl(\prod_{j=0}^{k-1} (q^{m-j} - 1)\bigr) /
\bigl(\prod_{j=0}^{k-1} (q^{j+1} - 1)\bigr)$. -/
theorem realQBinom_eq_prod_div_prod (q m : ℝ) (k : ℕ) :
    realQBinom q m k =
      (∏ j ∈ Finset.range k, (q ^ (m - j) - 1)) /
        (∏ j ∈ Finset.range k, (q ^ (j + 1) - 1)) := by
  rw [realQBinom_def, Finset.prod_div_distrib]
  congr 1
  rw [← Finset.prod_range_reflect (fun j ↦ q ^ (k - j) - 1) k]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  congr 2
  omega

/-- For $q > 1$ and all $n, k \in \mathbb{N}$, evaluating `realQBinom` at $m = n$ recovers the
algebraic Gaussian $q$-binomial coefficient `qBinom q n k`. -/
@[simp]
theorem realQBinom_natCast {q : ℝ} (hq : 1 < q) (n k : ℕ) :
    realQBinom q (n : ℝ) k = qBinom q n k := by
  rcases le_or_gt k n with hkn | hnk
  · rw [realQBinom_eq_prod_div_prod, qBinom_eq_prod_div_prod hq hkn]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := (Finset.mem_range.mp hj).le.trans hkn
    rw [← Nat.cast_sub hjle, Real.rpow_natCast]
  · rw [realQBinom_eq_prod_div_prod, qBinom_eq_zero_of_lt q hnk]
    have hnum : ∏ j ∈ Finset.range k, (q ^ ((n : ℝ) - j) - 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by simp)
    rw [hnum, zero_div]

/-- For natural numbers $q, n, k \in \mathbb{N}$ with $q \ge 2$, evaluating `realQBinom` at
$(q, n, k)$ coincides with the real cast of `qBinom q n k`. -/
theorem realQBinom_natCast_both {q n k : ℕ} (hq : 2 ≤ q) :
    realQBinom (q : ℝ) (n : ℝ) k = ((qBinom q n k : ℕ) : ℝ) := by
  have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rw [realQBinom_natCast hq', qBinom_natCast]

end RealQBinomBasic

section RealQBinomRecurrence

/-- Multiplicative step / absorption identity for `realQBinom`: for real $q > 1$,
$m \in \mathbb{R}$, and $k \in \mathbb{N}$,
$(q^{k+1} - 1) \binom{m}{k+1}_q = (q^{m-k} - 1) \binom{m}{k}_q$. -/
theorem mul_realQBinom_succ {q : ℝ} (hq : 1 < q) (m : ℝ) (k : ℕ) :
    (q ^ (k + 1) - 1) * realQBinom q m (k + 1) = (q ^ (m - k) - 1) * realQBinom q m k := by
  have hden_ne : q ^ (k + 1) - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero k))).ne'
  rw [realQBinom_eq_prod_div_prod, realQBinom_eq_prod_div_prod, Finset.prod_range_succ,
    Finset.prod_range_succ]
  calc (q ^ (k + 1) - 1) *
        (((∏ j ∈ Finset.range k, (q ^ (m - j) - 1)) * (q ^ (m - k) - 1)) /
          ((∏ j ∈ Finset.range k, (q ^ (j + 1) - 1)) * (q ^ (k + 1) - 1)))
      = ((∏ j ∈ Finset.range k, (q ^ (m - j) - 1)) * (q ^ (m - k) - 1)) /
          (∏ j ∈ Finset.range k, (q ^ (j + 1) - 1)) := by
        rw [← mul_div_assoc, mul_comm (q ^ (k + 1) - 1), mul_div_mul_right _ _ hden_ne]
    _ = (q ^ (m - k) - 1) *
          ((∏ j ∈ Finset.range k, (q ^ (m - j) - 1)) /
            (∏ j ∈ Finset.range k, (q ^ (j + 1) - 1))) := by
        rw [mul_comm _ (q ^ (m - k) - 1), mul_div_assoc]

/-- Multiplicative absorption identity for positive lower index: for real $q > 1$,
$m \in \mathbb{R}$, and $k \ge 1$,
$(q^k - 1) \binom{m}{k}_q = (q^{m - k + 1} - 1) \binom{m}{k - 1}_q$. -/
theorem mul_realQBinom_of_pos {q : ℝ} (hq : 1 < q) (m : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (q ^ k - 1) * realQBinom q m k = (q ^ (m - k + 1) - 1) * realQBinom q m (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, mul_realQBinom_succ hq m j]
  congr 3
  push_cast
  ring

/-- Telescopic upper-argument shift identity for `realQBinom`: for all $q, m \in \mathbb{R}$ and
$k \in \mathbb{N}$, $(q^m - 1) \binom{m - 1}{k}_q = (q^{m - k} - 1) \binom{m}{k}_q$. -/
theorem mul_realQBinom_sub_one (q m : ℝ) (k : ℕ) :
    (q ^ m - 1) * realQBinom q (m - 1) k = (q ^ (m - k) - 1) * realQBinom q m k := by
  rw [realQBinom_eq_prod_div_prod, realQBinom_eq_prod_div_prod, ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  have h1 := Finset.prod_range_succ (fun j : ℕ ↦ q ^ (m - j) - 1) k
  have h2 := Finset.prod_range_succ' (fun j : ℕ ↦ q ^ (m - j) - 1) k
  have hshift :
      ∏ j ∈ Finset.range k, (q ^ (m - ↑(j + 1)) - 1) =
        ∏ j ∈ Finset.range k, (q ^ (m - 1 - j) - 1) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2
    push_cast
    ring
  rw [Nat.cast_zero, sub_zero, hshift] at h2
  linarith

/-- Primary real-variable $q$-Pascal identity: for real $q > 1$, $m \in \mathbb{R}$, and
$k \in \mathbb{N}$,
$\binom{m}{k+1}_q = q^{k+1} \binom{m - 1}{k + 1}_q + \binom{m - 1}{k}_q$. -/
theorem realQBinom_succ {q : ℝ} (hq : 1 < q) (m : ℝ) (k : ℕ) :
    realQBinom q m (k + 1) =
      q ^ (k + 1) * realQBinom q (m - 1) (k + 1) + realQBinom q (m - 1) k := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hden_ne : q ^ (k + 1) - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero k))).ne'
  apply mul_left_cancel₀ hden_ne
  have hpow : q ^ (k + 1) * q ^ (m - 1 - k) = q ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hqpos]
    congr 1
    push_cast
    ring
  calc (q ^ (k + 1) - 1) * realQBinom q m (k + 1)
      = (q ^ (m - k) - 1) * realQBinom q m k := mul_realQBinom_succ hq m k
    _ = (q ^ m - 1) * realQBinom q (m - 1) k := (mul_realQBinom_sub_one q m k).symm
    _ = (q ^ (k + 1) * (q ^ (m - 1 - k) - 1) + (q ^ (k + 1) - 1)) * realQBinom q (m - 1) k := by
        rw [← hpow]
        ring
    _ = (q ^ (k + 1) - 1) *
          (q ^ (k + 1) * realQBinom q (m - 1) (k + 1) + realQBinom q (m - 1) k) := by
        rw [mul_add, mul_left_comm (q ^ (k + 1) - 1), mul_realQBinom_succ hq (m - 1) k]
        ring

/-- Primary real-variable $q$-Pascal identity for positive lower index: for real $q > 1$,
$m \in \mathbb{R}$, and $k \ge 1$,
$\binom{m}{k}_q = q^k \binom{m - 1}{k}_q + \binom{m - 1}{k - 1}_q$. -/
theorem realQBinom_eq_pow_mul_sub_one_add {q : ℝ} (hq : 1 < q) (m : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    realQBinom q m k = q ^ k * realQBinom q (m - 1) k + realQBinom q (m - 1) (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using realQBinom_succ hq m j

/-- Dual real-variable $q$-Pascal identity: for real $q > 1$, $m \in \mathbb{R}$, and
$k \in \mathbb{N}$,
$\binom{m}{k+1}_q = q^{m - (k + 1)} \binom{m - 1}{k}_q + \binom{m - 1}{k + 1}_q$. -/
theorem realQBinom_succ_dual {q : ℝ} (hq : 1 < q) (m : ℝ) (k : ℕ) :
    realQBinom q m (k + 1) =
      q ^ (m - (k + 1)) * realQBinom q (m - 1) k + realQBinom q (m - 1) (k + 1) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hden_ne : q ^ (k + 1) - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero k))).ne'
  apply mul_left_cancel₀ hden_ne
  have hpow : q ^ (m - (k + 1)) * q ^ (k + 1) = q ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hqpos]
    congr 1
    push_cast
    ring
  have hsub : m - ((k : ℝ) + 1) = m - 1 - k := by ring
  calc (q ^ (k + 1) - 1) * realQBinom q m (k + 1)
      = (q ^ (m - k) - 1) * realQBinom q m k := mul_realQBinom_succ hq m k
    _ = (q ^ m - 1) * realQBinom q (m - 1) k := (mul_realQBinom_sub_one q m k).symm
    _ = ((q ^ (k + 1) - 1) * q ^ (m - (k + 1)) + (q ^ (m - 1 - k) - 1)) *
          realQBinom q (m - 1) k := by
        rw [← hpow, hsub]
        ring
    _ = (q ^ (k + 1) - 1) *
          (q ^ (m - (k + 1)) * realQBinom q (m - 1) k + realQBinom q (m - 1) (k + 1)) := by
        rw [mul_add, ← mul_assoc, mul_realQBinom_succ hq (m - 1) k]
        ring

/-- Dual real-variable $q$-Pascal identity for positive lower index: for real $q > 1$,
$m \in \mathbb{R}$, and $k \ge 1$,
$\binom{m}{k}_q = q^{m - k} \binom{m - 1}{k - 1}_q + \binom{m - 1}{k}_q$. -/
theorem realQBinom_eq_rpow_mul_sub_one_add {q : ℝ} (hq : 1 < q) (m : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    realQBinom q m k = q ^ (m - k) * realQBinom q (m - 1) (k - 1) + realQBinom q (m - 1) k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.cast_add, Nat.cast_one] using realQBinom_succ_dual hq m j

end RealQBinomRecurrence

section RealQBinomOrderAndTopology

/-- For real $q > 1$ and $k \ge 1$, the real-variable Gaussian $q$-binomial coefficient vanishes at
$m = k - 1$: $\binom{k - 1}{k}_q = 0$. -/
theorem realQBinom_self_sub_one {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    realQBinom q ((k - 1 : ℕ) : ℝ) k = 0 := by
  rw [realQBinom_natCast hq, qBinom_eq_zero_of_lt q (by omega)]

/-- For real $q > 1$ and every $k \in \mathbb{N}$, $\binom{k}{k}_q = 1$. -/
theorem realQBinom_self {q : ℝ} (hq : 1 < q) (k : ℕ) :
    realQBinom q (k : ℝ) k = 1 := by
  rw [realQBinom_natCast hq, qBinom_self]

/-- For real $q > 1$ and $m \ge k - 1$, $\binom{m}{k}_q \ge 0$. -/
theorem realQBinom_nonneg_of_sub_one_le {q : ℝ} (hq : 1 < q) {m : ℝ} {k : ℕ}
    (hm : ((k - 1 : ℕ) : ℝ) ≤ m) : 0 ≤ realQBinom q m k := by
  rw [realQBinom_eq_prod_div_prod]
  refine div_nonneg (Finset.prod_nonneg fun j hj ↦ ?_) (Finset.prod_nonneg fun j _ ↦ ?_)
  · have hj' : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
    exact sub_nonneg.mpr (Real.one_le_rpow hq.le (by linarith))
  · exact sub_nonneg.mpr (one_le_pow₀ hq.le)

/-- For real $q > 1$, $k \ge 1$, and $m > k - 1$, $\binom{m}{k}_q > 0$. -/
theorem realQBinom_pos_of_sub_one_lt {q : ℝ} (hq : 1 < q) {m : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hm : ((k - 1 : ℕ) : ℝ) < m) : 0 < realQBinom q m k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel] at hm
  rw [realQBinom_eq_prod_div_prod]
  refine div_pos (Finset.prod_pos fun i hi ↦ ?_) (Finset.prod_pos fun i _ ↦ ?_)
  · have hi' : (i : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact sub_pos.mpr (Real.one_lt_rpow hq (by linarith))
  · exact sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero i))

/-- For real $q > 1$ and $k \ge 1$, $m \mapsto \binom{m}{k}_q$ is strictly increasing on
$[k - 1, \infty)$. -/
theorem strictMonoOn_realQBinom {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun m ↦ realQBinom q m k) (Set.Ici ((k - 1 : ℕ) : ℝ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction j with
  | zero =>
    intro a _ b _ hab
    dsimp only
    rw [Nat.zero_add, realQBinom_one_right, realQBinom_one_right]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt hq hab) 1)
      (sub_pos.mpr hq)
  | succ j ih =>
    intro a ha b hb hab
    dsimp only
    rw [Set.mem_Ici, Nat.add_sub_cancel] at ha hb
    have hden_pos : 0 < q ^ (j + 1 + 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero (j + 1)))
    rw [← mul_lt_mul_iff_right₀ hden_pos, mul_realQBinom_succ hq a (j + 1),
      mul_realQBinom_succ hq b (j + 1)]
    have ha_sub : ((j + 1 - 1 : ℕ) : ℝ) ≤ a := by
      have hle : ((j + 1 - 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      exact hle.trans ha
    have hb_sub : ((j + 1 - 1 : ℕ) : ℝ) < b := ha_sub.trans_lt hab
    have hlt_prev : realQBinom q a (j + 1) < realQBinom q b (j + 1) :=
      ih (Set.mem_Ici.mpr ha_sub) (Set.mem_Ici.mpr hb_sub.le) hab
    have hb_pos : 0 < realQBinom q b (j + 1) :=
      realQBinom_pos_of_sub_one_lt hq (Nat.le_add_left 1 j) hb_sub
    have ha_fac : 0 ≤ q ^ (a - ↑(j + 1)) - 1 :=
      sub_nonneg.mpr (Real.one_le_rpow hq.le (sub_nonneg.mpr ha))
    have hab_fac : q ^ (a - ↑(j + 1)) - 1 < q ^ (b - ↑(j + 1)) - 1 :=
      sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt hq (sub_lt_sub_right hab _)) 1
    calc (q ^ (a - ↑(j + 1)) - 1) * realQBinom q a (j + 1)
        ≤ (q ^ (a - ↑(j + 1)) - 1) * realQBinom q b (j + 1) :=
          mul_le_mul_of_nonneg_left hlt_prev.le ha_fac
      _ < (q ^ (b - ↑(j + 1)) - 1) * realQBinom q b (j + 1) :=
          mul_lt_mul_of_pos_right hab_fac hb_pos

/-- For real $q > 1$ and every $k \in \mathbb{N}$ (including $k = 0$), $m \mapsto \binom{m}{k}_q$
is monotone on $[k - 1, \infty)$. -/
theorem monotoneOn_realQBinom {q : ℝ} (hq : 1 < q) (k : ℕ) :
    MonotoneOn (fun m ↦ realQBinom q m k) (Set.Ici ((k - 1 : ℕ) : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro _ _ _ _ _
    simp
  · exact (strictMonoOn_realQBinom hq hk).monotoneOn

/-- For real $q > 1$ and $k \ge 1$, $m \mapsto \binom{m}{k}_q$ is injective on
$[k - 1, \infty)$. -/
theorem realQBinom_injOn {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    Set.InjOn (fun m ↦ realQBinom q m k) (Set.Ici ((k - 1 : ℕ) : ℝ)) :=
  (strictMonoOn_realQBinom hq hk).injOn

/-- Order-reflection equivalence for `realQBinom` under `≤` on $[k - 1, \infty)$ when $q > 1$ and
$k \ge 1$. -/
theorem realQBinom_le_iff_le {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) {m₁ m₂ : ℝ}
    (hm₁ : ((k - 1 : ℕ) : ℝ) ≤ m₁) (hm₂ : ((k - 1 : ℕ) : ℝ) ≤ m₂) :
    realQBinom q m₁ k ≤ realQBinom q m₂ k ↔ m₁ ≤ m₂ :=
  (strictMonoOn_realQBinom hq hk).le_iff_le (Set.mem_Ici.mpr hm₁) (Set.mem_Ici.mpr hm₂)

/-- Strict order-reflection equivalence for `realQBinom` under `<` on $[k - 1, \infty)$ when $q > 1$
and $k \ge 1$. -/
theorem realQBinom_lt_iff_lt {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) {m₁ m₂ : ℝ}
    (hm₁ : ((k - 1 : ℕ) : ℝ) ≤ m₁) (hm₂ : ((k - 1 : ℕ) : ℝ) ≤ m₂) :
    realQBinom q m₁ k < realQBinom q m₂ k ↔ m₁ < m₂ :=
  (strictMonoOn_realQBinom hq hk).lt_iff_lt (Set.mem_Ici.mpr hm₁) (Set.mem_Ici.mpr hm₂)

/-- On $[k - 1, \infty)$ with $q > 1$ and $1 \le k \le n$, $\binom{m}{k}_q = \binom{n}{k}_q$ holds
if and only if $m = n$. -/
theorem realQBinom_eq_qBinom_iff {q : ℝ} (hq : 1 < q) {k n : ℕ} {m : ℝ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (hm : ((k - 1 : ℕ) : ℝ) ≤ m) :
    realQBinom q m k = qBinom q n k ↔ m = (n : ℝ) := by
  rw [← realQBinom_natCast hq]
  have hn : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le k 1).trans hkn
  exact (realQBinom_injOn hq hk).eq_iff (Set.mem_Ici.mpr hm) (Set.mem_Ici.mpr hn)

/-- On $[k - 1, \infty)$ with natural numbers $q \ge 2$ and $1 \le k \le n$,
`realQBinom (q : ℝ) m k = ((qBinom q n k : ℕ) : ℝ)` holds if and only if $m = n$. -/
theorem realQBinom_eq_natCast_iff {q k n : ℕ} {m : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : ((k - 1 : ℕ) : ℝ) ≤ m) :
    realQBinom (q : ℝ) m k = ((qBinom q n k : ℕ) : ℝ) ↔ m = (n : ℝ) := by
  have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rw [qBinom_natCast]
  exact realQBinom_eq_qBinom_iff hq' hk hkn hm

/-- For every real $q > 0$ and $k \in \mathbb{N}$, the function $m \mapsto \binom{m}{k}_q$ is
continuous on $\mathbb{R}$. -/
theorem continuous_realQBinom {q : ℝ} (hq : 0 < q) (k : ℕ) :
    Continuous (fun m ↦ realQBinom q m k) := by
  simp_rw [realQBinom_eq_prod_div_prod, Real.rpow_def_of_pos hq]
  fun_prop

private lemma one_add_mul_sub_one_le_pow {q : ℝ} (hq : 1 ≤ q) (d : ℕ) :
    1 + (d : ℝ) * (q - 1) ≤ q ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq)]

/-- Intermediate-value surjectivity of `realQBinom` onto $[0, \infty)$: for real $q > 1$, $k \ge 1$,
and every real $y \ge 0$, there exists $m \ge k - 1$ such that $\binom{m}{k}_q = y$. -/
theorem exists_realQBinom_eq {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 ≤ y) :
    ∃ m ≥ ((k - 1 : ℕ) : ℝ), realQBinom q m k = y := by
  let d : ℕ := ⌈y / (q - 1)⌉₊
  have hd : y ≤ q ^ d := by
    have hqm1 : 0 < q - 1 := sub_pos.mpr hq
    have hceil : y ≤ (d : ℝ) * (q - 1) := (div_le_iff₀ hqm1).mp (Nat.le_ceil _)
    linarith [one_add_mul_sub_one_le_pow hq.le d]
  have haB : ((k - 1 : ℕ) : ℝ) ≤ ((k + d : ℕ) : ℝ) :=
    Nat.cast_le.mpr ((Nat.sub_le k 1).trans (Nat.le_add_right k d))
  have hB_ge : y ≤ realQBinom q ((k + d : ℕ) : ℝ) k := by
    rw [realQBinom_natCast hq]
    have h1 : q ^ d ≤ q ^ (k * (k + d - k)) := by
      rw [Nat.add_sub_cancel_left]
      exact pow_le_pow_right₀ hq.le (Nat.le_mul_of_pos_left d hk)
    exact hd.trans (h1.trans (pow_mul_sub_le_qBinom hq (Nat.le_add_right k d)))
  have hy_mem :
      y ∈ Set.Icc (realQBinom q ((k - 1 : ℕ) : ℝ) k) (realQBinom q ((k + d : ℕ) : ℝ) k) := by
    rw [Set.mem_Icc, realQBinom_self_sub_one hq hk]
    exact ⟨hy, hB_ge⟩
  obtain ⟨m, hmIcc, hmy⟩ :=
    intermediate_value_Icc haB (continuous_realQBinom (zero_lt_one.trans hq) k).continuousOn hy_mem
  exact ⟨m, hmIcc.1, hmy⟩

end RealQBinomOrderAndTopology

section RealQBinomWitnesses

/-- Concrete evaluation witness at $q = 2$: $\binom{3}{2}_2 = 7$. -/
theorem realQBinom_two_three_two : realQBinom 2 3 2 = 7 := by
  have h := realQBinom_natCast_both (q := 2) (n := 3) (k := 2) (by decide)
  have hsymm : qBinom (2 : ℕ) 3 2 = 7 :=
    (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one
  rw [hsymm] at h
  norm_num at h
  exact h

/-- Non-integer intermediate-value witness at $q = 2$ and $k = 2$: there exists a real parameter
$m \in (1, 3)$ satisfying $\binom{m}{2}_2 = 5$. -/
theorem exists_realQBinom_two_eq_five :
    ∃ m : ℝ, 1 < m ∧ m < 3 ∧ realQBinom 2 m 2 = 5 := by
  have hq : (1 : ℝ) < 2 := by norm_num
  have hk : 1 ≤ 2 := by decide
  obtain ⟨m, hm1, hm5⟩ := exists_realQBinom_eq hq hk (y := 5) (by norm_num)
  have hlt1 : 1 < m := by
    rw [← realQBinom_lt_iff_lt hq hk (by norm_num : ((2 - 1 : ℕ) : ℝ) ≤ 1) hm1]
    have h0 := realQBinom_self_sub_one hq hk
    have h0' : realQBinom 2 1 2 = 0 := by simpa using h0
    linarith
  have hlt3 : m < 3 := by
    rw [← realQBinom_lt_iff_lt hq hk hm1 (by norm_num : ((2 - 1 : ℕ) : ℝ) ≤ 3)]
    rw [hm5, realQBinom_two_three_two]
    norm_num
  exact ⟨m, hlt1, hlt3, hm5⟩

end RealQBinomWitnesses

end Real
