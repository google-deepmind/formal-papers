/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.LinearRecurrence.DominantRoot

import Mathlib.Topology.Algebra.Polynomial

/-!
# Cauchy–Ostrovsky Dominant Positive Root Theorem

This module formalizes the Cauchy–Ostrovsky theorem (Prasolov, *Polynomials*) for real
monic polynomials of the form
$$
p(X) = X^t - \sum_{i = 1}^{t} \alpha_i X^{t - i} \in \mathbb{R}[X]
$$
with $t \ge 1$, $\alpha_i \ge 0$ for $1 \le i \le t$, and $\alpha_i > 0$ for at least one
$1 \le i \le t$.

1. `Polynomial.cauchyOstrovskyPoly` defines $p(X) = X^t - \sum_{i = 1}^{t} \alpha_i X^{t - i}$ over
   any ring $R$, together with its coefficient, degree, monicity, evaluation, and ring-map API.
2. `Polynomial.existsUnique_pos_root_cauchyOstrovskyPoly` proves that $p$ has a unique strictly
   positive real root $\kappa > 0$ and that $\kappa$ is simple ($\mathrm{mult}_\kappa(p) = 1$),
   while `Polynomial.norm_le_of_isRoot_map_cauchyOstrovskyPoly` bounds every complex root $z$ of $p$
   by $\|z\| \le \kappa$ without any $\gcd$ condition, and
   `Polynomial.one_lt_of_isRoot_cauchyOstrovskyPoly` proves $\kappa > 1$ whenever
   $\sum_{i=1}^t \alpha_i > 1$.
3. `Polynomial.cauchy_ostrovsky` proves that when
   $\gcd\{i \in \{1, \dots, t\} \mid \alpha_i > 0\} = 1$, the positive root $\kappa$ is the unique
   simple dominant complex root of $p$ (`Polynomial.IsUniqueSimpleDominantRoot`).
4. Concrete witnesses exhibit the golden ratio for $X^2 - X - 1$, the integer dominant root $2$ for
   $X^2 - X - 2$, and sharpness of the $\gcd = 1$ condition on $X^2 - 1$ ($\gcd = 2$).

## Main declarations

* `Polynomial.cauchyOstrovskyPoly`, `Polynomial.cauchyOstrovskyPoly_def`,
  `Polynomial.cauchyOstrovskyPoly_zero`, `Polynomial.coeff_cauchyOstrovskyPoly`,
  `Polynomial.monic_cauchyOstrovskyPoly`, `Polynomial.natDegree_cauchyOstrovskyPoly`,
  `Polynomial.eval_cauchyOstrovskyPoly`, `Polynomial.map_cauchyOstrovskyPoly`
* `Polynomial.strictMonoOn_eval_cauchyOstrovskyPoly_div_pow`,
  `Polynomial.eq_of_isRoot_cauchyOstrovskyPoly`,
  `Polynomial.rootMultiplicity_eq_one_of_isRoot_cauchyOstrovskyPoly`,
  `Polynomial.existsUnique_pos_root_cauchyOstrovskyPoly`,
  `Polynomial.one_lt_of_isRoot_cauchyOstrovskyPoly`
* `Polynomial.norm_le_of_isRoot_map_cauchyOstrovskyPoly`,
  `Polynomial.norm_lt_of_isRoot_map_cauchyOstrovskyPoly`,
  `Polynomial.isUniqueSimpleDominantRoot_map_cauchyOstrovskyPoly`,
  `Polynomial.cauchy_ostrovsky`
* `Polynomial.cauchyOstrovsky_witness_fib`, `Polynomial.cauchyOstrovsky_witness_two`,
  `Polynomial.not_isUniqueSimpleDominantRoot_cauchyOstrovskyPoly_gcd_two`

## References

* Nathan Fox, *Connecting Slow Solutions to Nested Recurrences with Linear Recurrent Sequences*,
  arXiv:2203.09340 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

section BasicAPI

variable {R : Type*} [Ring R]

/-- The Cauchy–Ostrovsky characteristic polynomial
$X^t - \sum_{i = 1}^{t} \alpha_i X^{t - i} \in R[X]$. -/
noncomputable def cauchyOstrovskyPoly (t : ℕ) (α : ℕ → R) : R[X] :=
  X ^ t - ∑ i ∈ Finset.Icc 1 t, C (α i) * X ^ (t - i)

/-- Definitional unfolding of `Polynomial.cauchyOstrovskyPoly`. -/
theorem cauchyOstrovskyPoly_def (t : ℕ) (α : ℕ → R) :
    cauchyOstrovskyPoly t α = X ^ t - ∑ i ∈ Finset.Icc 1 t, C (α i) * X ^ (t - i) := by
  rfl

/-- At `t = 0`, `cauchyOstrovskyPoly 0 α` equals `1`. -/
@[simp, grind =]
theorem cauchyOstrovskyPoly_zero (α : ℕ → R) : cauchyOstrovskyPoly 0 α = 1 := by
  simp [cauchyOstrovskyPoly_def]

/-- Exact coefficient formula for `Polynomial.cauchyOstrovskyPoly`. -/
@[simp, grind =]
theorem coeff_cauchyOstrovskyPoly (t : ℕ) (α : ℕ → R) (k : ℕ) :
    (cauchyOstrovskyPoly t α).coeff k =
      if k = t then 1 else if k < t then -α (t - k) else 0 := by
  rw [cauchyOstrovskyPoly_def, coeff_sub, coeff_X_pow, finsetSum_coeff]
  have hsum : ∀ j ∈ Finset.Icc 1 t, (C (α j) * X ^ (t - j)).coeff k =
      if j = t - k ∧ k < t then α j else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [coeff_C_mul_X_pow]
    split_ifs with h1 h2 h3
    · rfl
    · omega
    · omega
    · rfl
  rw [Finset.sum_congr rfl hsum]
  by_cases hkt : k = t
  · subst hkt
    simp
  · simp only [hkt, ↓reduceIte, zero_sub]
    by_cases hlt : k < t
    · simp only [hlt, ↓reduceIte]
      have hmem : t - k ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le t k⟩
      rw [Finset.sum_eq_single (t - k)]
      · simp
      · intro b _ hne
        simp [hne]
      · intro hnot
        exact absurd hmem hnot
    · simp [hlt]

/-- The degree-`t` coefficient of `cauchyOstrovskyPoly t α` is `1`. -/
theorem coeff_cauchyOstrovskyPoly_self (t : ℕ) (α : ℕ → R) :
    (cauchyOstrovskyPoly t α).coeff t = 1 := by
  simp

/-- For `k < t`, the degree-`k` coefficient of `cauchyOstrovskyPoly t α` is `-α (t - k)`. -/
theorem coeff_cauchyOstrovskyPoly_of_lt {t k : ℕ} (α : ℕ → R) (hk : k < t) :
    (cauchyOstrovskyPoly t α).coeff k = -α (t - k) := by
  simp [hk.ne, hk]

/-- For `t < k`, the degree-`k` coefficient of `cauchyOstrovskyPoly t α` vanishes. -/
theorem coeff_cauchyOstrovskyPoly_of_gt {t k : ℕ} (α : ℕ → R) (hk : t < k) :
    (cauchyOstrovskyPoly t α).coeff k = 0 := by
  simp [hk.ne', hk.not_gt]

/-- For `1 ≤ i ≤ t`, the degree-`(t - i)` coefficient of `cauchyOstrovskyPoly t α` is `-α i`. -/
theorem coeff_cauchyOstrovskyPoly_sub {t i : ℕ} (α : ℕ → R) (hi1 : 1 ≤ i) (hit : i ≤ t) :
    (cauchyOstrovskyPoly t α).coeff (t - i) = -α i := by
  have hlt : t - i < t := by omega
  rw [coeff_cauchyOstrovskyPoly_of_lt α hlt, Nat.sub_sub_self hit]

private lemma degree_sum_Icc_lt (t : ℕ) (α : ℕ → R) :
    (∑ i ∈ Finset.Icc 1 t, C (α i) * X ^ (t - i)).degree < (t : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (by simp)]
  intro i hi
  rw [Finset.mem_Icc] at hi
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  simpa [Nat.cast_withBot] using (show t - i < t by omega)

/-- Every `cauchyOstrovskyPoly t α` is monic. -/
@[simp, grind .]
theorem monic_cauchyOstrovskyPoly (t : ℕ) (α : ℕ → R) :
    (cauchyOstrovskyPoly t α).Monic := by
  rw [cauchyOstrovskyPoly_def]
  exact monic_X_pow_sub (degree_sum_Icc_lt t α)

/-- Over a nontrivial ring, `cauchyOstrovskyPoly t α` has `natDegree = t`. -/
@[simp, grind =]
theorem natDegree_cauchyOstrovskyPoly [Nontrivial R] (t : ℕ) (α : ℕ → R) :
    (cauchyOstrovskyPoly t α).natDegree = t := by
  rw [cauchyOstrovskyPoly_def]
  have hdeg : (∑ i ∈ Finset.Icc 1 t, C (α i) * X ^ (t - i)).degree <
      (X ^ t : R[X]).degree := by
    rw [degree_X_pow]
    exact degree_sum_Icc_lt t α
  have hsub := degree_sub_eq_left_of_degree_lt hdeg
  rw [degree_X_pow] at hsub
  exact natDegree_eq_of_degree_eq_some hsub

/-- Over a nontrivial ring, `cauchyOstrovskyPoly t α` is nonzero. -/
theorem cauchyOstrovskyPoly_ne_zero [Nontrivial R] (t : ℕ) (α : ℕ → R) :
    cauchyOstrovskyPoly t α ≠ 0 :=
  (monic_cauchyOstrovskyPoly t α).ne_zero

/-- Explicit evaluation formula for `Polynomial.cauchyOstrovskyPoly`. -/
@[simp, grind =]
theorem eval_cauchyOstrovskyPoly (t : ℕ) (α : ℕ → R) (x : R) :
    (cauchyOstrovskyPoly t α).eval x = x ^ t - ∑ i ∈ Finset.Icc 1 t, α i * x ^ (t - i) := by
  rw [cauchyOstrovskyPoly_def, eval_sub, eval_X_pow, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_C_mul, eval_X_pow]

/-- Value of `cauchyOstrovskyPoly t α` at `1`. -/
theorem eval_cauchyOstrovskyPoly_one (t : ℕ) (α : ℕ → R) :
    (cauchyOstrovskyPoly t α).eval 1 = 1 - ∑ i ∈ Finset.Icc 1 t, α i := by
  simp

/-- Pushing `Polynomial.cauchyOstrovskyPoly` forward along a ring homomorphism `f : R →+* S`. -/
@[simp, grind =]
theorem map_cauchyOstrovskyPoly {S : Type*} [Ring S] (f : R →+* S) (t : ℕ) (α : ℕ → R) :
    (cauchyOstrovskyPoly t α).map f = cauchyOstrovskyPoly t (fun i ↦ f (α i)) := by
  simp [cauchyOstrovskyPoly_def, Polynomial.map_sub, Polynomial.map_sum]

end BasicAPI

section RealPositiveRoot

private lemma eval_cauchyOstrovskyPoly_div_pow (t : ℕ) (α : ℕ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    (cauchyOstrovskyPoly t α).eval x / x ^ t =
      1 - ∑ i ∈ Finset.Icc 1 t, α i * (x ^ i)⁻¹ := by
  rw [eval_cauchyOstrovskyPoly, sub_div, div_self (pow_ne_zero t hx), div_eq_mul_inv,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hpow : x ^ t = x ^ i * x ^ (t - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi.2]
  calc
    α i * x ^ (t - i) * (x ^ t)⁻¹
        = α i * x ^ (t - i) * ((x ^ i)⁻¹ * (x ^ (t - i))⁻¹) := by
          rw [hpow, mul_inv, mul_comm (x ^ i)⁻¹]
    _ = α i * (x ^ i)⁻¹ * (x ^ (t - i) * (x ^ (t - i))⁻¹) := by ring
    _ = α i * (x ^ i)⁻¹ := by rw [mul_inv_cancel₀ (pow_ne_zero (t - i) hx), mul_one]

/-- Under nonnegative coefficients with at least one positive term in `{1, ..., t}`, the
normalized function `x ↦ (cauchyOstrovskyPoly t α).eval x / x ^ t` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_eval_cauchyOstrovskyPoly_div_pow {t : ℕ} {α : ℕ → ℝ}
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hpos : ∃ i ∈ Finset.Icc 1 t, 0 < α i) :
    StrictMonoOn (fun x : ℝ ↦ (cauchyOstrovskyPoly t α).eval x / x ^ t) (Set.Ioi 0) := by
  rcases hpos with ⟨i₀, hi₀_mem, hi₀_pos⟩
  have hi₀_pos_nat : 0 < i₀ := (Finset.mem_Icc.mp hi₀_mem).1
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  dsimp only
  rw [eval_cauchyOstrovskyPoly_div_pow t α hx0.ne', eval_cauchyOstrovskyPoly_div_pow t α hy0.ne']
  have hsum : ∑ i ∈ Finset.Icc 1 t, α i * (y ^ i)⁻¹ <
      ∑ i ∈ Finset.Icc 1 t, α i * (x ^ i)⁻¹ := by
    refine Finset.sum_lt_sum ?_ ⟨i₀, hi₀_mem, ?_⟩
    · intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hpow : x ^ i < y ^ i := pow_lt_pow_left₀ hxy hx0.le (by omega)
      have hinv : (y ^ i)⁻¹ < (x ^ i)⁻¹ := inv_strictAnti₀ (pow_pos hx0 i) hpow
      exact mul_le_mul_of_nonneg_left hinv.le (hnonneg i hi)
    · have hpow : x ^ i₀ < y ^ i₀ := pow_lt_pow_left₀ hxy hx0.le hi₀_pos_nat.ne'
      have hinv : (y ^ i₀)⁻¹ < (x ^ i₀)⁻¹ := inv_strictAnti₀ (pow_pos hx0 i₀) hpow
      exact mul_lt_mul_of_pos_left hinv hi₀_pos
  linarith

private lemma exists_pos_eval_neg_cauchyOstrovskyPoly {t : ℕ} {α : ℕ → ℝ}
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hpos : ∃ i ∈ Finset.Icc 1 t, 0 < α i) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (cauchyOstrovskyPoly t α).eval a < 0 := by
  rcases hpos with ⟨i₀, hi₀_mem, hi₀_pos⟩
  have hi₀_ge : 1 ≤ i₀ := (Finset.mem_Icc.mp hi₀_mem).1
  let a : ℝ := min 1 (α i₀ / 2)
  have ha0 : 0 < a := lt_min one_pos (half_pos hi₀_pos)
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha_le : a ≤ α i₀ / 2 := min_le_right _ _
  refine ⟨a, ha0, ha1, ?_⟩
  have hdiv : (cauchyOstrovskyPoly t α).eval a / a ^ t < 0 := by
    rw [eval_cauchyOstrovskyPoly_div_pow t α ha0.ne']
    have hsingle : α i₀ * (a ^ i₀)⁻¹ ≤ ∑ i ∈ Finset.Icc 1 t, α i * (a ^ i)⁻¹ :=
      Finset.single_le_sum (f := fun i ↦ α i * (a ^ i)⁻¹)
        (fun i hi ↦ mul_nonneg (hnonneg i hi) (by positivity)) hi₀_mem
    have hpow : a ^ i₀ ≤ a := (pow_le_pow_of_le_one ha0.le ha1 hi₀_ge).trans_eq (pow_one a)
    have hinv : a⁻¹ ≤ (a ^ i₀)⁻¹ := inv_anti₀ (pow_pos ha0 i₀) hpow
    have hge2 : 2 ≤ α i₀ * (a ^ i₀)⁻¹ := by
      have h1 : 2 ≤ α i₀ * a⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ ha0]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hinv hi₀_pos.le)
    linarith
  have hat : 0 < a ^ t := pow_pos ha0 t
  nlinarith [div_mul_cancel₀ ((cauchyOstrovskyPoly t α).eval a) hat.ne']

private lemma exists_pos_eval_pos_cauchyOstrovskyPoly {t : ℕ} {α : ℕ → ℝ}
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) :
    ∃ b : ℝ, 1 ≤ b ∧ 0 < (cauchyOstrovskyPoly t α).eval b := by
  let S : ℝ := ∑ i ∈ Finset.Icc 1 t, α i
  have hS : 0 ≤ S := Finset.sum_nonneg hnonneg
  let b : ℝ := S + 1
  have hb1 : 1 ≤ b := by dsimp [b]; linarith
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb1
  refine ⟨b, hb1, ?_⟩
  have hdiv : 0 < (cauchyOstrovskyPoly t α).eval b / b ^ t := by
    rw [eval_cauchyOstrovskyPoly_div_pow t α hb0.ne']
    have hsum : ∑ i ∈ Finset.Icc 1 t, α i * (b ^ i)⁻¹ ≤ S * b⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hpow : b ≤ b ^ i := (pow_one b).symm.trans_le (pow_le_pow_right₀ hb1 hi1)
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hb0 hpow) (hnonneg i hi)
    have hSb : S * b⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hb0]
      dsimp [b]
      linarith
    linarith
  have hbt : 0 < b ^ t := pow_pos hb0 t
  nlinarith [div_mul_cancel₀ ((cauchyOstrovskyPoly t α).eval b) hbt.ne']

/-- Uniqueness of the positive real root of `cauchyOstrovskyPoly t α`. -/
theorem eq_of_isRoot_cauchyOstrovskyPoly {t : ℕ} {α : ℕ → ℝ}
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hpos : ∃ i ∈ Finset.Icc 1 t, 0 < α i)
    {κ₁ κ₂ : ℝ} (hκ₁0 : 0 < κ₁) (hκ₁ : (cauchyOstrovskyPoly t α).IsRoot κ₁)
    (hκ₂0 : 0 < κ₂) (hκ₂ : (cauchyOstrovskyPoly t α).IsRoot κ₂) :
    κ₁ = κ₂ := by
  have hmono := strictMonoOn_eval_cauchyOstrovskyPoly_div_pow hnonneg hpos
  refine hmono.injOn hκ₁0 hκ₂0 ?_
  rw [hκ₁.eq_zero, hκ₂.eq_zero, zero_div, zero_div]

/-- If `κ > 0` is the positive root of `cauchyOstrovskyPoly t α`, then for any `x > 0`,
`p(x) ≤ 0` if and only if `x ≤ κ`. -/
theorem eval_cauchyOstrovskyPoly_le_zero_iff {t : ℕ} {α : ℕ → ℝ}
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hpos : ∃ i ∈ Finset.Icc 1 t, 0 < α i)
    {κ x : ℝ} (hκ0 : 0 < κ) (hκ : (cauchyOstrovskyPoly t α).IsRoot κ) (hx0 : 0 < x) :
    (cauchyOstrovskyPoly t α).eval x ≤ 0 ↔ x ≤ κ := by
  have hmono := strictMonoOn_eval_cauchyOstrovskyPoly_div_pow hnonneg hpos
  constructor
  · intro hx_le
    by_contra hlt
    have hκx : κ < x := lt_of_not_ge hlt
    have hdiv_lt := hmono hκ0 hx0 hκx
    dsimp only at hdiv_lt
    rw [hκ.eq_zero, zero_div] at hdiv_lt
    have hdiv_le : (cauchyOstrovskyPoly t α).eval x / x ^ t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hx_le (pow_nonneg hx0.le t)
    linarith
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact hκ.eq_zero.le
    · have hdiv_lt := hmono hx0 hκ0 hlt
      dsimp only at hdiv_lt
      rw [hκ.eq_zero, zero_div] at hdiv_lt
      have hxt : 0 < x ^ t := pow_pos hx0 t
      nlinarith [div_mul_cancel₀ ((cauchyOstrovskyPoly t α).eval x) hxt.ne']

/-- Derivative evaluation identity for `cauchyOstrovskyPoly t α` when `1 ≤ t`. -/
theorem mul_eval_derivative_cauchyOstrovskyPoly {R : Type*} [CommRing R] {t : ℕ} (ht : 1 ≤ t)
    (α : ℕ → R) (x : R) :
    x * (cauchyOstrovskyPoly t α).derivative.eval x =
      (t : R) * (cauchyOstrovskyPoly t α).eval x +
        ∑ i ∈ Finset.Icc 1 t, (i : R) * α i * x ^ (t - i) := by
  rw [cauchyOstrovskyPoly_def, derivative_sub, derivative_X_pow, derivative_sum,
    eval_sub, eval_C_mul, eval_X_pow, eval_finsetSum, eval_sub, eval_X_pow, eval_finsetSum]
  have hterm_lhs : ∀ i ∈ Finset.Icc 1 t,
      x * (C (α i) * X ^ (t - i)).derivative.eval x =
        ((t - i : ℕ) : R) * α i * x ^ (t - i) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    rcases eq_or_lt_of_le hi.2 with rfl | hit
    · simp
    · have hpow : x * x ^ (t - i - 1) = x ^ (t - i) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.sub_pos_of_lt hit)]
      calc
        x * (α i * ((t - i : ℕ) : R) * x ^ (t - i - 1))
            = ((t - i : ℕ) : R) * α i * (x * x ^ (t - i - 1)) := by ring
        _ = ((t - i : ℕ) : R) * α i * x ^ (t - i) := by rw [hpow]
  have hterm_rhs : ∀ i ∈ Finset.Icc 1 t,
      (t : R) * (C (α i) * X ^ (t - i)).eval x - (i : R) * α i * x ^ (t - i) =
        ((t - i : ℕ) : R) * α i * x ^ (t - i) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [eval_mul, eval_C, eval_pow, eval_X, Nat.cast_sub hi.2]
    ring
  have hpow_t : x * ((t : R) * x ^ (t - 1)) = (t : R) * x ^ t := by
    have hx : x * x ^ (t - 1) = x ^ t := by
      rw [← pow_succ', Nat.sub_add_cancel ht]
    calc
      x * ((t : R) * x ^ (t - 1)) = (t : R) * (x * x ^ (t - 1)) := by ring
      _ = (t : R) * x ^ t := by rw [hx]
  rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl hterm_lhs, hpow_t, mul_sub, Finset.mul_sum]
  have hrearr :
      (t : R) * x ^ t - ∑ i ∈ Finset.Icc 1 t, (t : R) * (C (α i) * X ^ (t - i)).eval x +
          ∑ i ∈ Finset.Icc 1 t, (i : R) * α i * x ^ (t - i) =
        (t : R) * x ^ t - ∑ i ∈ Finset.Icc 1 t,
          ((t : R) * (C (α i) * X ^ (t - i)).eval x - (i : R) * α i * x ^ (t - i)) := by
    rw [Finset.sum_sub_distrib]
    abel
  rw [hrearr, Finset.sum_congr rfl hterm_rhs]

/-- At the positive root `κ > 0` of `cauchyOstrovskyPoly t α`, the derivative is strictly
positive. -/
theorem eval_derivative_pos_of_isRoot_cauchyOstrovskyPoly {t : ℕ} {α : ℕ → ℝ} (ht : 1 ≤ t)
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hpos : ∃ i ∈ Finset.Icc 1 t, 0 < α i)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : (cauchyOstrovskyPoly t α).IsRoot κ) :
    0 < (cauchyOstrovskyPoly t α).derivative.eval κ := by
  rcases hpos with ⟨i₀, hi₀_mem, hi₀_pos⟩
  have hi₀_pos_nat : 0 < i₀ := (Finset.mem_Icc.mp hi₀_mem).1
  have hid := mul_eval_derivative_cauchyOstrovskyPoly ht α κ
  rw [hκ.eq_zero, mul_zero, zero_add] at hid
  have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i * κ ^ (t - i) := by
    have hterm_pos : 0 < (i₀ : ℝ) * α i₀ * κ ^ (t - i₀) := by positivity
    have hle : (i₀ : ℝ) * α i₀ * κ ^ (t - i₀) ≤
        ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i * κ ^ (t - i) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (i : ℝ) * α i * κ ^ (t - i))
        (fun i hi ↦ by have hα := hnonneg i hi; positivity) hi₀_mem
    linarith
  have hmul_pos : 0 < κ * (cauchyOstrovskyPoly t α).derivative.eval κ := by linarith
  exact (mul_pos_iff_of_pos_left hκ0).mp hmul_pos

/-- The positive root `κ > 0` of `cauchyOstrovskyPoly t α` has multiplicity `1`. -/
theorem rootMultiplicity_eq_one_of_isRoot_cauchyOstrovskyPoly {t : ℕ} {α : ℕ → ℝ} (ht : 1 ≤ t)
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hpos : ∃ i ∈ Finset.Icc 1 t, 0 < α i)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : (cauchyOstrovskyPoly t α).IsRoot κ) :
    (cauchyOstrovskyPoly t α).rootMultiplicity κ = 1 := by
  have hp0 : cauchyOstrovskyPoly t α ≠ 0 := cauchyOstrovskyPoly_ne_zero t α
  have hge : 1 ≤ (cauchyOstrovskyPoly t α).rootMultiplicity κ :=
    (rootMultiplicity_pos hp0).mpr hκ
  have hderiv_pos := eval_derivative_pos_of_isRoot_cauchyOstrovskyPoly ht hnonneg hpos hκ0 hκ
  have hnot_gt : ¬ 1 < (cauchyOstrovskyPoly t α).rootMultiplicity κ := by
    rw [one_lt_rootMultiplicity_iff_isRoot hp0]
    rintro ⟨_, hderiv⟩
    exact hderiv_pos.ne' hderiv.eq_zero
  omega

/-- **Existence, uniqueness, and simplicity of the positive root** of `cauchyOstrovskyPoly t α`
for `1 ≤ t`, nonnegative coefficients `α i ≥ 0`, and at least one `α i > 0` on `1 ≤ i ≤ t`. -/
theorem existsUnique_pos_root_cauchyOstrovskyPoly {t : ℕ} {α : ℕ → ℝ} (ht : 1 ≤ t)
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hpos : ∃ i ∈ Finset.Icc 1 t, 0 < α i) :
    ∃! κ : ℝ, 0 < κ ∧ (cauchyOstrovskyPoly t α).IsRoot κ ∧
      (cauchyOstrovskyPoly t α).rootMultiplicity κ = 1 := by
  obtain ⟨a, ha0, ha1, ha_neg⟩ := exists_pos_eval_neg_cauchyOstrovskyPoly hnonneg hpos
  obtain ⟨b, hb1, hb_pos⟩ := exists_pos_eval_pos_cauchyOstrovskyPoly hnonneg
  have hab : a ≤ b := ha1.trans hb1
  have hmem : (0 : ℝ) ∈ Set.Icc ((cauchyOstrovskyPoly t α).eval a)
      ((cauchyOstrovskyPoly t α).eval b) := ⟨ha_neg.le, hb_pos.le⟩
  obtain ⟨κ, ⟨haκ, _⟩, hκ_eval⟩ := intermediate_value_Icc hab
    (cauchyOstrovskyPoly t α).continuous.continuousOn hmem
  have hκ0 : 0 < κ := lt_of_lt_of_le ha0 haκ
  have hκ_root : (cauchyOstrovskyPoly t α).IsRoot κ := hκ_eval
  have hκ_mult : (cauchyOstrovskyPoly t α).rootMultiplicity κ = 1 :=
    rootMultiplicity_eq_one_of_isRoot_cauchyOstrovskyPoly ht hnonneg hpos hκ0 hκ_root
  refine ⟨κ, ⟨hκ0, hκ_root, hκ_mult⟩, ?_⟩
  rintro r ⟨hr0, hr_root, _⟩
  exact eq_of_isRoot_cauchyOstrovskyPoly hnonneg hpos hr0 hr_root hκ0 hκ_root

/-- If `κ > 0` is a root of `cauchyOstrovskyPoly t α` with nonnegative coefficients and
`1 < ∑ i ∈ Finset.Icc 1 t, α i`, then `1 < κ`. -/
theorem one_lt_of_isRoot_cauchyOstrovskyPoly {t : ℕ} {α : ℕ → ℝ}
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : (cauchyOstrovskyPoly t α).IsRoot κ) (hsum : 1 < ∑ i ∈ Finset.Icc 1 t, α i) :
    1 < κ := by
  by_contra! hκ1
  have hκt_pos : 0 < κ ^ t := pow_pos hκ0 t
  have hterm : ∀ i ∈ Finset.Icc 1 t, α i * κ ^ t ≤ α i * κ ^ (t - i) := fun i hi ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hκ0.le hκ1 (Nat.sub_le t i)) (hnonneg i hi)
  have hsum_le : (∑ i ∈ Finset.Icc 1 t, α i) * κ ^ t ≤ ∑ i ∈ Finset.Icc 1 t, α i * κ ^ (t - i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have heval : κ ^ t = ∑ i ∈ Finset.Icc 1 t, α i * κ ^ (t - i) := by
    have h := hκ.eq_zero
    rw [eval_cauchyOstrovskyPoly, sub_eq_zero] at h
    exact h
  have hle : (∑ i ∈ Finset.Icc 1 t, α i) * κ ^ t ≤ 1 * κ ^ t := by linarith
  have hle1 : ∑ i ∈ Finset.Icc 1 t, α i ≤ 1 := le_of_mul_le_mul_right hle hκt_pos
  linarith

end RealPositiveRoot

section ComplexDominance

/-- Without any `gcd = 1` assumption, every complex root `z` of
`(cauchyOstrovskyPoly t α).map (algebraMap ℝ ℂ)` satisfies `‖z‖ ≤ κ`. -/
theorem norm_le_of_isRoot_map_cauchyOstrovskyPoly {t : ℕ} {α : ℕ → ℝ}
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hpos : ∃ i ∈ Finset.Icc 1 t, 0 < α i)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : (cauchyOstrovskyPoly t α).IsRoot κ)
    {z : ℂ} (hz : ((cauchyOstrovskyPoly t α).map (algebraMap ℝ ℂ)).IsRoot z) :
    ‖z‖ ≤ κ := by
  by_cases hz0 : z = 0
  · subst hz0
    simpa using hκ0.le
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_eq : z ^ t = ∑ i ∈ Finset.Icc 1 t, (α i : ℂ) * z ^ (t - i) := by
      have h := hz.eq_zero
      rw [map_cauchyOstrovskyPoly, eval_cauchyOstrovskyPoly, sub_eq_zero] at h
      exact h
    have hnorm_le : ‖z‖ ^ t ≤ ∑ i ∈ Finset.Icc 1 t, α i * ‖z‖ ^ (t - i) := by
      calc
        ‖z‖ ^ t = ‖z ^ t‖ := (norm_pow z t).symm
        _ = ‖∑ i ∈ Finset.Icc 1 t, (α i : ℂ) * z ^ (t - i)‖ := by rw [hz_eq]
        _ ≤ ∑ i ∈ Finset.Icc 1 t, ‖(α i : ℂ) * z ^ (t - i)‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.Icc 1 t, α i * ‖z‖ ^ (t - i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg i hi), norm_pow]
    have heval_le : (cauchyOstrovskyPoly t α).eval ‖z‖ ≤ 0 := by
      rw [eval_cauchyOstrovskyPoly]
      linarith
    exact (eval_cauchyOstrovskyPoly_le_zero_iff hnonneg hpos hκ0 hκ hnorm_pos).mp heval_le

private lemma pow_finset_gcd_eq_one {u : ℂ} {s : Finset ℕ} (hs : ∀ i ∈ s, u ^ i = 1) :
    u ^ (s.gcd id) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.gcd_insert]
    exact pow_gcd_eq_one.mpr ⟨hs a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)⟩

/-- Under the `gcd = 1` assumption on positive-coefficient indices, every complex root `z`
distinct from `κ` satisfies the strict inequality `‖z‖ < κ`. -/
theorem norm_lt_of_isRoot_map_cauchyOstrovskyPoly {t : ℕ} {α : ℕ → ℝ}
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hpos : ∃ i ∈ Finset.Icc 1 t, 0 < α i)
    (hgcd : ((Finset.Icc 1 t).filter (fun i ↦ 0 < α i)).gcd id = 1)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : (cauchyOstrovskyPoly t α).IsRoot κ)
    {z : ℂ} (hz : ((cauchyOstrovskyPoly t α).map (algebraMap ℝ ℂ)).IsRoot z)
    (hne : z ≠ (κ : ℂ)) :
    ‖z‖ < κ := by
  classical
  have hle : ‖z‖ ≤ κ := norm_le_of_isRoot_map_cauchyOstrovskyPoly hnonneg hpos hκ0 hκ hz
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (heq ▸ hκ0.ne')
  have hκℂ : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ0.ne'
  let u : ℂ := z / (κ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hκ0.le, heq, div_self hκ0.ne']
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm.symm ▸ one_ne_zero)
  have hu1 : u ≠ 1 := fun h1 ↦ hne (by rwa [div_eq_one_iff_eq hκℂ] at h1)
  let S : Finset ℕ := (Finset.Icc 1 t).filter (fun i ↦ 0 < α i)
  have hz_eq : z ^ t = ∑ i ∈ Finset.Icc 1 t, (α i : ℂ) * z ^ (t - i) := by
    have h := hz.eq_zero
    rw [map_cauchyOstrovskyPoly, eval_cauchyOstrovskyPoly, sub_eq_zero] at h
    exact h
  have hz_div : (1 : ℂ) = ∑ i ∈ Finset.Icc 1 t, (α i : ℂ) * (z ^ i)⁻¹ := by
    have hzt0 : z ^ t ≠ 0 := pow_ne_zero t hz0
    have h := congrArg (fun w : ℂ ↦ w / z ^ t) hz_eq
    rw [div_self hzt0, div_eq_mul_inv, Finset.sum_mul] at h
    refine h.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
    have hpow : z ^ t = z ^ i * z ^ (t - i) := by rw [← pow_add, Nat.add_sub_cancel' hit]
    calc
      (α i : ℂ) * z ^ (t - i) * (z ^ t)⁻¹
          = (α i : ℂ) * z ^ (t - i) * ((z ^ (t - i))⁻¹ * (z ^ i)⁻¹) := by
            rw [hpow, mul_inv, mul_comm (z ^ i)⁻¹]
      _ = (α i : ℂ) * (z ^ i)⁻¹ * (z ^ (t - i) * (z ^ (t - i))⁻¹) := by ring
      _ = (α i : ℂ) * (z ^ i)⁻¹ := by rw [mul_inv_cancel₀ (pow_ne_zero (t - i) hz0), mul_one]
  have hκ_div : (1 : ℝ) = ∑ i ∈ Finset.Icc 1 t, α i * (κ ^ i)⁻¹ := by
    have h := congrArg (fun w : ℝ ↦ w / κ ^ t) hκ.eq_zero
    rw [zero_div, eval_cauchyOstrovskyPoly_div_pow t α hκ0.ne'] at h
    linarith
  have hS_C : (1 : ℂ) = ∑ i ∈ S, ((α i * (κ ^ i)⁻¹ : ℝ) : ℂ) * (u ^ i)⁻¹ := by
    have hfilter : ∑ i ∈ Finset.Icc 1 t, (α i : ℂ) * (z ^ i)⁻¹ =
        ∑ i ∈ S, (α i : ℂ) * (z ^ i)⁻¹ := by
      refine (Finset.sum_filter_of_ne fun i hi hne0 ↦ ?_).symm
      have hα_nonneg := hnonneg i hi
      by_contra hnot
      have hα0 : α i = 0 := le_antisymm (not_lt.mp hnot) hα_nonneg
      exact hne0 (by simp [hα0])
    rw [hz_div, hfilter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz_eq_u : z = (κ : ℂ) * u := (mul_div_cancel₀ z hκℂ).symm
    rw [hz_eq_u, mul_pow, mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    push_cast
    ring
  have hS_R : (1 : ℝ) = ∑ i ∈ S, α i * (κ ^ i)⁻¹ := by
    have hfilter : ∑ i ∈ Finset.Icc 1 t, α i * (κ ^ i)⁻¹ = ∑ i ∈ S, α i * (κ ^ i)⁻¹ := by
      refine (Finset.sum_filter_of_ne fun i hi hne0 ↦ ?_).symm
      have hα_nonneg := hnonneg i hi
      by_contra hnot
      have hα0 : α i = 0 := le_antisymm (not_lt.mp hnot) hα_nonneg
      exact hne0 (by simp [hα0])
    exact hκ_div.trans hfilter
  have hre_sum : ∀ f : ℕ → ℂ, (∑ i ∈ S, f i).re = ∑ i ∈ S, (f i).re := fun f ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  have hre : (1 : ℝ) = ∑ i ∈ S, (α i * (κ ^ i)⁻¹) * ((u ^ i)⁻¹).re := by
    have h := congrArg Complex.re hS_C
    rw [Complex.one_re, hre_sum] at h
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hzero_sum : ∑ i ∈ S, (α i * (κ ^ i)⁻¹) * (1 - ((u ^ i)⁻¹).re) = 0 := by
    have hdiff : ∑ i ∈ S, (α i * (κ ^ i)⁻¹) * (1 - ((u ^ i)⁻¹).re) =
        (∑ i ∈ S, α i * (κ ^ i)⁻¹) - ∑ i ∈ S, (α i * (κ ^ i)⁻¹) * ((u ^ i)⁻¹).re := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff, ← hS_R, ← hre, sub_self]
  have hterm_nonneg : ∀ i ∈ S, 0 ≤ (α i * (κ ^ i)⁻¹) * (1 - ((u ^ i)⁻¹).re) := by
    intro i hi
    have hα_pos : 0 < α i := (Finset.mem_filter.mp hi).2
    have hnorm_inv : ‖(u ^ i)⁻¹‖ = 1 := by simp [hu_norm]
    have hre_le : ((u ^ i)⁻¹).re ≤ 1 := (Complex.re_le_norm _).trans_eq hnorm_inv
    exact mul_nonneg (mul_nonneg hα_pos.le (by positivity)) (sub_nonneg.mpr hre_le)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hzero_sum
  have hpow_one : ∀ i ∈ S, u ^ i = 1 := by
    intro i hi
    have hα_pos : 0 < α i := (Finset.mem_filter.mp hi).2
    have hwi_pos : 0 < α i * (κ ^ i)⁻¹ := mul_pos hα_pos (by positivity)
    have hmul0 := hall_zero i hi
    have hre1 : ((u ^ i)⁻¹).re = 1 := by
      rcases mul_eq_zero.mp hmul0 with hw0 | h1sub
      · exact absurd hw0 hwi_pos.ne'
      · linarith
    have hnorm_inv : ‖(u ^ i)⁻¹‖ = 1 := by simp [hu_norm]
    have him0 : ((u ^ i)⁻¹).im = 0 := by
      have hsq : ((u ^ i)⁻¹).re ^ 2 + ((u ^ i)⁻¹).im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm_inv, one_pow]
      rw [hre1, one_pow] at hsq
      nlinarith
    have hinv_eq : (u ^ i)⁻¹ = 1 := Complex.ext hre1 him0
    exact inv_eq_one.mp hinv_eq
  have hu_gcd : u ^ (S.gcd id) = 1 := pow_finset_gcd_eq_one hpow_one
  rw [hgcd, pow_one] at hu_gcd
  exact hu1 hu_gcd

/-- Under the hypotheses of Cauchy–Ostrovsky, the positive root `κ` is a unique simple dominant
complex root of `(cauchyOstrovskyPoly t α).map (algebraMap ℝ ℂ)`. -/
theorem isUniqueSimpleDominantRoot_map_cauchyOstrovskyPoly {t : ℕ} {α : ℕ → ℝ} (ht : 1 ≤ t)
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hpos : ∃ i ∈ Finset.Icc 1 t, 0 < α i)
    (hgcd : ((Finset.Icc 1 t).filter (fun i ↦ 0 < α i)).gcd id = 1)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : (cauchyOstrovskyPoly t α).IsRoot κ) :
    ((cauchyOstrovskyPoly t α).map (algebraMap ℝ ℂ)).IsUniqueSimpleDominantRoot (κ : ℂ) := by
  set P : ℂ[X] := (cauchyOstrovskyPoly t α).map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 := ((monic_cauchyOstrovskyPoly t α).map (algebraMap ℝ ℂ)).ne_zero
  have hP_root : P.IsRoot (κ : ℂ) := by
    rw [IsRoot.def, eval_map, ← aeval_def]
    simpa [aeval_def, eval₂_eq_eval_map] using congrArg (algebraMap ℝ ℂ) hκ.eq_zero
  have hP_deriv_ne : P.derivative.eval (κ : ℂ) ≠ 0 := by
    rw [show P.derivative = (cauchyOstrovskyPoly t α).derivative.map (algebraMap ℝ ℂ) from
        derivative_map _ _, eval_map]
    change (cauchyOstrovskyPoly t α).derivative.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ κ) ≠ 0
    rw [eval₂_at_apply]
    have hpos_deriv := eval_derivative_pos_of_isRoot_cauchyOstrovskyPoly ht hnonneg hpos hκ0 hκ
    exact Complex.ofReal_ne_zero.mpr hpos_deriv.ne'
  have hmult : P.rootMultiplicity (κ : ℂ) = 1 := by
    have hge : 1 ≤ P.rootMultiplicity (κ : ℂ) := (rootMultiplicity_pos hP0).mpr hP_root
    have hnot_gt : ¬ 1 < P.rootMultiplicity (κ : ℂ) := by
      rw [one_lt_rootMultiplicity_iff_isRoot hP0]
      rintro ⟨_, hderiv⟩
      exact hP_deriv_ne hderiv.eq_zero
    omega
  rw [isUniqueSimpleDominantRoot_iff]
  refine ⟨hP0, hmult, fun w hw hne ↦ ?_⟩
  have hw_root : P.IsRoot w := by
    rw [mem_rootSet_of_ne hP0, aeval_def, eval₂_eq_eval_map] at hw
    change (P.map (RingHom.id ℂ)).eval w = 0 at hw
    simpa [Polynomial.map_id, IsRoot.def] using hw
  have hlt := norm_lt_of_isRoot_map_cauchyOstrovskyPoly hnonneg hpos hgcd hκ0 hκ hw_root hne
  simpa [Complex.norm_real, Real.norm_of_nonneg hκ0.le] using hlt

/-- **Cauchy–Ostrovsky Theorem** (Prasolov, *Polynomials*):
Let `t ≥ 1`, let `α : ℕ → ℝ` satisfy `0 ≤ α i` for `i ∈ Finset.Icc 1 t` with `0 < α i` for at
least one `i ∈ Finset.Icc 1 t`, and suppose `gcd {i ∈ Finset.Icc 1 t | 0 < α i} = 1`. Then
`cauchyOstrovskyPoly t α` has a unique strictly positive real root `κ > 0`, that root is simple
(`rootMultiplicity κ = 1`), and `(κ : ℂ)` is the unique simple dominant complex root of
`(cauchyOstrovskyPoly t α).map (algebraMap ℝ ℂ)`. -/
theorem cauchy_ostrovsky {t : ℕ} {α : ℕ → ℝ} (ht : 1 ≤ t)
    (hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hpos : ∃ i ∈ Finset.Icc 1 t, 0 < α i)
    (hgcd : ((Finset.Icc 1 t).filter (fun i ↦ 0 < α i)).gcd id = 1) :
    ∃ κ : ℝ, 0 < κ ∧ (cauchyOstrovskyPoly t α).IsRoot κ ∧
      (∀ r : ℝ, 0 < r → (cauchyOstrovskyPoly t α).IsRoot r → r = κ) ∧
      (cauchyOstrovskyPoly t α).rootMultiplicity κ = 1 ∧
      ((cauchyOstrovskyPoly t α).map (algebraMap ℝ ℂ)).IsUniqueSimpleDominantRoot (κ : ℂ) := by
  obtain ⟨κ, ⟨hκ0, hκ_root, hκ_mult⟩, _⟩ :=
    existsUnique_pos_root_cauchyOstrovskyPoly ht hnonneg hpos
  refine ⟨κ, hκ0, hκ_root, ?_, hκ_mult, ?_⟩
  · intro r hr0 hr_root
    exact eq_of_isRoot_cauchyOstrovskyPoly hnonneg hpos hr0 hr_root hκ0 hκ_root
  · exact isUniqueSimpleDominantRoot_map_cauchyOstrovskyPoly ht hnonneg hpos hgcd hκ0 hκ_root

end ComplexDominance

section Witnesses

/-- Active Fibonacci witness for Cauchy–Ostrovsky: for `t = 2` and `α ≡ 1`,
`cauchyOstrovskyPoly 2 α = X ^ 2 - X - 1`, whose unique positive simple dominant root is
`Real.goldenRatio > 1`. -/
theorem cauchyOstrovsky_witness_fib :
    let α : ℕ → ℝ := fun _ ↦ 1
    cauchyOstrovskyPoly 2 α = X ^ 2 - X - 1 ∧
      0 < Real.goldenRatio ∧ 1 < Real.goldenRatio ∧
      (cauchyOstrovskyPoly 2 α).IsRoot Real.goldenRatio ∧
      (cauchyOstrovskyPoly 2 α).rootMultiplicity Real.goldenRatio = 1 ∧
      ((cauchyOstrovskyPoly 2 α).map (algebraMap ℝ ℂ)).IsUniqueSimpleDominantRoot
        (Real.goldenRatio : ℂ) := by
  intro α
  have hpoly : cauchyOstrovskyPoly 2 α = X ^ 2 - X - 1 := by
    rw [cauchyOstrovskyPoly_def, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp [α, sub_sub]
  have hnonneg : ∀ i ∈ Finset.Icc 1 2, 0 ≤ α i := fun _ _ ↦ zero_le_one
  have hpos : ∃ i ∈ Finset.Icc 1 2, 0 < α i := ⟨1, by decide, one_pos⟩
  have hgcd : ((Finset.Icc 1 2).filter (fun i ↦ 0 < α i)).gcd id = 1 := by
    have hfilt : (Finset.Icc 1 2).filter (fun i ↦ 0 < α i) = {1, 2} := by
      ext i
      simp [α, Finset.mem_Icc]
      omega
    rw [hfilt, Finset.gcd_insert, Finset.gcd_singleton]
    rfl
  have hgold_root : (cauchyOstrovskyPoly 2 α).IsRoot Real.goldenRatio := by
    rw [hpoly, IsRoot.def, eval_sub, eval_sub, eval_pow, eval_X, eval_one]
    linarith [Real.goldenRatio_sq]
  have hgold_pos : 0 < Real.goldenRatio := lt_trans zero_lt_one Real.one_lt_goldenRatio
  have hsum : 1 < ∑ i ∈ Finset.Icc 1 2, α i := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [α]
  refine ⟨hpoly, hgold_pos,
    one_lt_of_isRoot_cauchyOstrovskyPoly hnonneg hgold_pos hgold_root hsum,
    hgold_root,
    rootMultiplicity_eq_one_of_isRoot_cauchyOstrovskyPoly (by decide) hnonneg hpos
      hgold_pos hgold_root,
    isUniqueSimpleDominantRoot_map_cauchyOstrovskyPoly (by decide) hnonneg hpos hgcd
      hgold_pos hgold_root⟩

/-- Active rational-root witness for Cauchy–Ostrovsky: for `t = 2` and `α i = i`,
`cauchyOstrovskyPoly 2 α = X ^ 2 - X - 2`, whose unique positive simple dominant root is `2 > 1`. -/
theorem cauchyOstrovsky_witness_two :
    let α : ℕ → ℝ := fun i ↦ (i : ℝ)
    cauchyOstrovskyPoly 2 α = X ^ 2 - X - 2 ∧
      (cauchyOstrovskyPoly 2 α).IsRoot 2 ∧
      (cauchyOstrovskyPoly 2 α).rootMultiplicity 2 = 1 ∧
      ((cauchyOstrovskyPoly 2 α).map (algebraMap ℝ ℂ)).IsUniqueSimpleDominantRoot (2 : ℂ) := by
  intro α
  have hpoly : cauchyOstrovskyPoly 2 α = X ^ 2 - X - 2 := by
    rw [cauchyOstrovskyPoly_def, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp only [α, Nat.cast_one, map_one, one_mul, Nat.sub_self, pow_zero, mul_one,
      Nat.cast_ofNat, map_ofNat]
    ring
  have hnonneg : ∀ i ∈ Finset.Icc 1 2, 0 ≤ α i := fun i _ ↦ Nat.cast_nonneg i
  have hpos : ∃ i ∈ Finset.Icc 1 2, 0 < α i := ⟨1, by decide, by norm_num [α]⟩
  have hgcd : ((Finset.Icc 1 2).filter (fun i ↦ 0 < α i)).gcd id = 1 := by
    have hfilt : (Finset.Icc 1 2).filter (fun i ↦ 0 < α i) = {1, 2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, α,
        Nat.cast_pos]
      omega
    rw [hfilt, Finset.gcd_insert, Finset.gcd_singleton]
    rfl
  have hroot : (cauchyOstrovskyPoly 2 α).IsRoot 2 := by
    rw [hpoly, IsRoot.def]
    norm_num
  refine ⟨hpoly, hroot,
    rootMultiplicity_eq_one_of_isRoot_cauchyOstrovskyPoly (by decide) hnonneg hpos
      two_pos hroot,
    isUniqueSimpleDominantRoot_map_cauchyOstrovskyPoly (by decide) hnonneg hpos hgcd
      two_pos hroot⟩

/-- Sharpness witness for the `gcd = 1` hypothesis in `cauchy_ostrovsky`:
for `t = 2` and `α i = if i = 2 then 1 else 0`, `cauchyOstrovskyPoly 2 α = X ^ 2 - 1` satisfies
nonnegativity and positivity with `gcd = 2 ≠ 1`, admits `1` as its unique simple positive root,
and bounds all complex roots by `‖z‖ ≤ 1`, yet has no unique simple dominant complex root. -/
theorem not_isUniqueSimpleDominantRoot_cauchyOstrovskyPoly_gcd_two :
    let α : ℕ → ℝ := fun i ↦ if i = 2 then 1 else 0
    cauchyOstrovskyPoly 2 α = X ^ 2 - 1 ∧
      (∀ i ∈ Finset.Icc 1 2, 0 ≤ α i) ∧
      (∃ i ∈ Finset.Icc 1 2, 0 < α i) ∧
      ((Finset.Icc 1 2).filter (fun i ↦ 0 < α i)).gcd id = 2 ∧
      (cauchyOstrovskyPoly 2 α).IsRoot 1 ∧
      (cauchyOstrovskyPoly 2 α).rootMultiplicity 1 = 1 ∧
      (∀ z : ℂ, ((cauchyOstrovskyPoly 2 α).map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ ≤ 1) ∧
      ∀ z : ℂ, ¬ ((cauchyOstrovskyPoly 2 α).map (algebraMap ℝ ℂ)).IsUniqueSimpleDominantRoot z := by
  intro α
  have hpoly : cauchyOstrovskyPoly 2 α = X ^ 2 - 1 := by
    rw [cauchyOstrovskyPoly_def, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp [α]
  have hnonneg : ∀ i ∈ Finset.Icc 1 2, 0 ≤ α i := fun i _ ↦ by
    dsimp [α]; split_ifs <;> norm_num
  have hpos : ∃ i ∈ Finset.Icc 1 2, 0 < α i := ⟨2, by decide, by simp [α]⟩
  have hgcd : ((Finset.Icc 1 2).filter (fun i ↦ 0 < α i)).gcd id = 2 := by
    have hfilt : (Finset.Icc 1 2).filter (fun i ↦ 0 < α i) = {2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, α]
      constructor
      · rintro ⟨⟨hi1, hi2⟩, hlt⟩
        interval_cases i
        · norm_num at hlt
        · rfl
      · rintro rfl
        norm_num
    rw [hfilt, Finset.gcd_singleton]
    rfl
  have hroot : (cauchyOstrovskyPoly 2 α).IsRoot 1 := by
    rw [hpoly, IsRoot.def]
    norm_num
  have hmap : (cauchyOstrovskyPoly 2 α).map (algebraMap ℝ ℂ) = X ^ 2 - 1 := by
    rw [hpoly]
    simp
  refine ⟨hpoly, hnonneg, hpos, hgcd, hroot,
    rootMultiplicity_eq_one_of_isRoot_cauchyOstrovskyPoly (by decide) hnonneg hpos
      one_pos hroot,
    fun z hz ↦ norm_le_of_isRoot_map_cauchyOstrovskyPoly hnonneg hpos
      one_pos hroot hz,
    fun z ↦ ?_⟩
  rw [hmap]
  exact not_isUniqueSimpleDominantRoot_X_sq_sub_one z

end Witnesses

end Polynomial
