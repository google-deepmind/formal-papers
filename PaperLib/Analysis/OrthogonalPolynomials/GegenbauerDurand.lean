module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Durand's Inequality for Classical Gegenbauer Polynomials

Establishes midpoint evaluations of `Polynomial.gegenbauerPoly ℝ lam n` at `t = 0`, the
Gautschi–Wallis Gamma monotonicity lemma `Real.Gamma (x + 1 / 2) ^ 2 / (x * Real.Gamma x ^ 2)`
via Euler's limit `Real.GammaSeq_tendsto_Gamma`, Durand's (1975) weighted inequality in both polar
and Cartesian form for `1 ≤ lam`, and sharpness witnesses including even-degree equality at `0`,
specialization to `Polynomial.Chebyshev.U` at `lam = 1`, and a counterexample for `lam < 1`.

## Main declarations

* `Polynomial.gegenbauerPoly_eval_zero_two_mul`,
  `Polynomial.gegenbauerPoly_eval_zero_two_mul_add_one`: even- and odd-index midpoint evaluations
  at `t = 0`.
* `Polynomial.gamma_add_half_sq_div_mul_gamma_sq_mono`, `Polynomial.durand_odd_energy_le`:
  Gautschi–Wallis Gamma monotonicity and the odd-degree midpoint energy bound.
* `Polynomial.durand_gegenbauerPoly_cos_le`, `Polynomial.durand_gegenbauerPoly_le`: Durand's
  weighted inequality on `[0, π]` and `[-1, 1]` for `1 ≤ lam`.
* `Polynomial.durand_gegenbauerPoly_eq_zero_of_even`,
  `Polynomial.durand_gegenbauerPoly_one_eq_chebyshevU`,
  `Polynomial.not_durand_gegenbauerPoly_of_lt_one`: exact equality at `0` for even degrees,
  Chebyshev-II specialization at `lam = 1`, and necessity of `1 ≤ lam`.

## References

* Mehdi Hamzehnejad, Mohammad Mehdi Hosseini, Abbas Salemi, *An improved bound on Legendre
  approximation*, arXiv:2207.13477 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter
open scoped Nat Topology

namespace Polynomial

section Midpoint

/-- Midpoint evaluation at `t = 0` for even-degree real Gegenbauer polynomials when `0 < lam`:
`C_{2m}^λ(0) = (-1)^m Γ(m + λ) / (m! Γ(λ))`. -/
theorem gegenbauerPoly_eval_zero_two_mul {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    (gegenbauerPoly ℝ lam (2 * m)).eval 0 =
      (-1 : ℝ) ^ m * Real.Gamma ((m : ℝ) + lam) / ((m ! : ℝ) * Real.Gamma lam) := by
  induction m with
  | zero =>
    simp [(Real.Gamma_pos_of_pos hlam).ne']
  | succ m ih =>
    have hrec := eval_gegenbauerPoly_recurrence ℝ lam (2 * m) 0
    rw [mul_zero, zero_mul, show 2 * m + 2 = 2 * (m + 1) by omega] at hrec
    have hm1 : ((2 * m : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    have hval : (gegenbauerPoly ℝ lam (2 * (m + 1))).eval 0 =
        -(((2 * m : ℕ) : ℝ) + 2 * lam) / (((2 * m : ℕ) : ℝ) + 2) *
          (gegenbauerPoly ℝ lam (2 * m)).eval 0 := by
      field_simp [hm1]
      linear_combination -hrec
    have hΓpos : 0 < (m : ℝ) + lam := by positivity
    have hΓ : Real.Gamma (((m + 1 : ℕ) : ℝ) + lam) =
        ((m : ℝ) + lam) * Real.Gamma ((m : ℝ) + lam) := by
      rw [show ((m + 1 : ℕ) : ℝ) + lam = ((m : ℝ) + lam) + 1 by push_cast; ring,
        Real.Gamma_add_one hΓpos.ne']
    have hΓlam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
    have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1' : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [hval, ih, hΓ, pow_succ', Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp [hm1, hm1', hmfac, hΓlam]

/-- Midpoint evaluation at `t = 0` for odd-degree Gegenbauer polynomials:
`C_{2m + 1}^λ(0) = 0`. -/
theorem gegenbauerPoly_eval_zero_two_mul_add_one (lam : ℝ) (m : ℕ) :
    (gegenbauerPoly ℝ lam (2 * m + 1)).eval 0 = 0 := by
  have h := gegenbauerPoly_eval_neg ℝ lam (2 * m + 1) 0
  rw [neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul] at h
  linarith

end Midpoint

section GautschiWallis

private lemma gammaSeq_ratio_eq_prod {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    (Real.GammaSeq (x + 1 / 2) N) ^ 2 / (x * (Real.GammaSeq x N) ^ 2) =
      (∏ k ∈ range N, ((x + (k : ℝ)) * (x + (k : ℝ) + 1) / (x + (k : ℝ) + 1 / 2) ^ 2)) *
        ((x + (N : ℝ)) * (N : ℝ) / (x + (N : ℝ) + 1 / 2) ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hxN : x + (N : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hprod_x : ∏ j ∈ range (N + 1), (x + (j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hprod_h : ∏ j ∈ range (N + 1), (x + 1 / 2 + (j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hfac : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hpow : (N : ℝ) ^ (x + 1 / 2) = (N : ℝ) ^ x * Real.sqrt N := by
    rw [Real.rpow_add hNpos, Real.sqrt_eq_rpow]
  have hNrpow : (N : ℝ) ^ x ≠ 0 := (Real.rpow_pos_of_pos hNpos x).ne'
  rw [Real.GammaSeq, Real.GammaSeq, hpow]
  have hsq :
      (((N : ℝ) ^ x * Real.sqrt N * (N ! : ℝ) / ∏ j ∈ range (N + 1), (x + 1 / 2 + (j : ℝ))) ^ 2) /
        (x * ((N : ℝ) ^ x * (N ! : ℝ) / ∏ j ∈ range (N + 1), (x + (j : ℝ))) ^ 2) =
      ((N : ℝ) / x) *
        ((∏ j ∈ range (N + 1), (x + (j : ℝ))) /
          ∏ j ∈ range (N + 1), (x + 1 / 2 + (j : ℝ))) ^ 2 := by
    have hsqrt2 : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    field_simp [hprod_x, hprod_h, hfac, hNrpow, hx.ne']
    rw [hsqrt2]
  rw [hsq]
  have hcomb :
      (∏ j ∈ range (N + 1), (x + (j : ℝ))) ^ 2 / x =
        (x + (N : ℝ)) * ∏ k ∈ range N, ((x + (k : ℝ)) * (x + (k : ℝ) + 1)) := by
    have h1 : ∏ j ∈ range (N + 1), (x + (j : ℝ)) =
        (∏ k ∈ range N, (x + (k : ℝ))) * (x + (N : ℝ)) :=
      Finset.prod_range_succ _ N
    have h2 : ∏ j ∈ range (N + 1), (x + (j : ℝ)) =
        x * ∏ k ∈ range N, (x + (k : ℝ) + 1) := by
      rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [sq]
    conv_lhs => arg 1; arg 1; rw [h1]
    conv_lhs => arg 1; arg 2; rw [h2]
    have hmul :
        (∏ k ∈ range N, (x + (k : ℝ))) * (x + (N : ℝ)) *
          (x * ∏ k ∈ range N, (x + (k : ℝ) + 1)) =
        x * (x + (N : ℝ)) *
          ((∏ k ∈ range N, (x + (k : ℝ))) * (∏ k ∈ range N, (x + (k : ℝ) + 1))) := by ring
    rw [hmul, ← Finset.prod_mul_distrib]
    field_simp [hx.ne']
  have hden :
      (∏ j ∈ range (N + 1), (x + 1 / 2 + (j : ℝ))) ^ 2 =
        (x + (N : ℝ) + 1 / 2) ^ 2 * ∏ k ∈ range N, (x + (k : ℝ) + 1 / 2) ^ 2 := by
    rw [Finset.prod_range_succ, mul_pow, ← Finset.prod_pow]
    have hcong : ∏ k ∈ range N, (x + 1 / 2 + (k : ℝ)) ^ 2 =
        ∏ k ∈ range N, (x + (k : ℝ) + 1 / 2) ^ 2 :=
      Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hcong]
    ring
  rw [div_pow, hden]
  have hprod_ne : ∏ k ∈ range N, (x + (k : ℝ) + 1 / 2) ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by positivity
  calc
    (N : ℝ) / x * ((∏ j ∈ range (N + 1), (x + (j : ℝ))) ^ 2 /
        ((x + (N : ℝ) + 1 / 2) ^ 2 * ∏ k ∈ range N, (x + (k : ℝ) + 1 / 2) ^ 2))
      = ((∏ j ∈ range (N + 1), (x + (j : ℝ))) ^ 2 / x) /
          (∏ k ∈ range N, (x + (k : ℝ) + 1 / 2) ^ 2) *
          ((N : ℝ) / (x + (N : ℝ) + 1 / 2) ^ 2) := by
            field_simp [hx.ne', hxN, hprod_ne]
    _ = ((x + (N : ℝ)) * ∏ k ∈ range N, ((x + (k : ℝ)) * (x + (k : ℝ) + 1))) /
          (∏ k ∈ range N, (x + (k : ℝ) + 1 / 2) ^ 2) *
          ((N : ℝ) / (x + (N : ℝ) + 1 / 2) ^ 2) := by rw [hcomb]
    _ = ((∏ k ∈ range N, ((x + (k : ℝ)) * (x + (k : ℝ) + 1))) /
          ∏ k ∈ range N, (x + (k : ℝ) + 1 / 2) ^ 2) *
          ((x + (N : ℝ)) * (N : ℝ) / (x + (N : ℝ) + 1 / 2) ^ 2) := by ring
    _ = (∏ k ∈ range N, ((x + (k : ℝ)) * (x + (k : ℝ) + 1) / (x + (k : ℝ) + 1 / 2) ^ 2)) *
          ((x + (N : ℝ)) * (N : ℝ) / (x + (N : ℝ) + 1 / 2) ^ 2) := by
        rw [Finset.prod_div_distrib]

private lemma prod_factor_eq_one_sub {k : ℕ} {z : ℝ} (hz : z + (k : ℝ) + 1 / 2 ≠ 0) :
    (z + (k : ℝ)) * (z + (k : ℝ) + 1) / (z + (k : ℝ) + 1 / 2) ^ 2 =
      1 - 1 / (4 * (z + (k : ℝ) + 1 / 2) ^ 2) := by
  have hz4 : 4 * (z + (k : ℝ) + 1 / 2) ^ 2 ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, div_add_div _ _ (pow_ne_zero 2 hz) hz4, div_eq_one_iff_eq (by positivity)]
  ring

private lemma prod_factor_mono {k : ℕ} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (x + (k : ℝ)) * (x + (k : ℝ) + 1) / (x + (k : ℝ) + 1 / 2) ^ 2 ≤
      (y + (k : ℝ)) * (y + (k : ℝ) + 1) / (y + (k : ℝ) + 1 / 2) ^ 2 := by
  have hy : 0 < y := hx.trans_le hxy
  rw [prod_factor_eq_one_sub (by positivity), prod_factor_eq_one_sub (by positivity)]
  have hle : x + (k : ℝ) + 1 / 2 ≤ y + (k : ℝ) + 1 / 2 := by linarith
  have hpos : 0 < x + (k : ℝ) + 1 / 2 := by positivity
  gcongr

private lemma tendsto_tail_ratio (x : ℝ) :
    Tendsto (fun N : ℕ ↦ (x + (N : ℝ)) * (N : ℝ) / (x + (N : ℝ) + 1 / 2) ^ 2)
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ (x / (N : ℝ) + 1) / (x / (N : ℝ) + 1 + 1 / (2 * (N : ℝ))) ^ 2)
      atTop (𝓝 ((0 + 1) / (0 + 1 + 0) ^ 2)) := by
    have hxN : Tendsto (fun N : ℕ ↦ x / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2N : Tendsto (fun N : ℕ ↦ 1 / (2 * (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
    exact (hxN.add tendsto_const_nhds).div
      (((hxN.add tendsto_const_nhds).add h2N).pow 2) (by norm_num)
  rw [show (0 + 1 : ℝ) / (0 + 1 + 0) ^ 2 = 1 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (|x| + 1) + 1)] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hden : x + (N : ℝ) + 1 / 2 ≠ 0 := by
    have : |x| + 1 ≤ (N : ℝ) := by
      have hceil : |x| + 1 ≤ Nat.ceil (|x| + 1) := Nat.le_ceil _
      have hcast : (Nat.ceil (|x| + 1) : ℝ) ≤ (N : ℝ) :=
        by exact_mod_cast (by omega : Nat.ceil (|x| + 1) ≤ N)
      linarith
    linarith [neg_abs_le x]
  field_simp [hN0, hden]

/-- **Gautschi–Wallis Gamma monotonicity**: `x ↦ Γ(x + 1/2)^2 / (x * Γ(x)^2)` is monotone
nondecreasing on `(0, ∞)`. -/
theorem gamma_add_half_sq_div_mul_gamma_sq_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.Gamma (x + 1 / 2) ^ 2 / (x * Real.Gamma x ^ 2) ≤
      Real.Gamma (y + 1 / 2) ^ 2 / (y * Real.Gamma y ^ 2) := by
  have hy : 0 < y := hx.trans_le hxy
  have hlim (z : ℝ) (hz : 0 < z) :
      Tendsto (fun N : ℕ ↦ (Real.GammaSeq (z + 1 / 2) N) ^ 2 / (z * (Real.GammaSeq z N) ^ 2))
        atTop (𝓝 (Real.Gamma (z + 1 / 2) ^ 2 / (z * Real.Gamma z ^ 2))) := by
    refine ((Real.GammaSeq_tendsto_Gamma (z + 1 / 2)).pow 2).div
      (tendsto_const_nhds.mul ((Real.GammaSeq_tendsto_Gamma z).pow 2)) ?_
    exact mul_ne_zero hz.ne' (pow_ne_zero 2 (Real.Gamma_pos_of_pos hz).ne')
  have hfx := hlim x hx
  have hfy := hlim y hy
  have hle_prod : ∀ N : ℕ,
      (∏ k ∈ range N, ((x + (k : ℝ)) * (x + (k : ℝ) + 1) / (x + (k : ℝ) + 1 / 2) ^ 2)) ≤
        (∏ k ∈ range N, ((y + (k : ℝ)) * (y + (k : ℝ) + 1) / (y + (k : ℝ) + 1 / 2) ^ 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (prod_factor_mono hx hxy) (by positivity) (by positivity)
  have hle_fx : ∀ᶠ N in atTop,
      (Real.GammaSeq (x + 1 / 2) N) ^ 2 / (x * (Real.GammaSeq x N) ^ 2) ≤
        ((∏ k ∈ range N, ((y + (k : ℝ)) * (y + (k : ℝ) + 1) / (y + (k : ℝ) + 1 / 2) ^ 2)) *
          ((x + (N : ℝ)) * (N : ℝ) / (x + (N : ℝ) + 1 / 2) ^ 2)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [gammaSeq_ratio_eq_prod hx hN]
    exact mul_le_mul_of_nonneg_right (hle_prod N) (by positivity)
  have hfy_ratio :
      Tendsto (fun N : ℕ ↦
        (∏ k ∈ range N, ((y + (k : ℝ)) * (y + (k : ℝ) + 1) / (y + (k : ℝ) + 1 / 2) ^ 2)) *
          ((x + (N : ℝ)) * (N : ℝ) / (x + (N : ℝ) + 1 / 2) ^ 2))
        atTop (𝓝 (Real.Gamma (y + 1 / 2) ^ 2 / (y * Real.Gamma y ^ 2))) := by
    have hdiv : Tendsto (fun N : ℕ ↦
        ((Real.GammaSeq (y + 1 / 2) N) ^ 2 / (y * (Real.GammaSeq y N) ^ 2)) /
          ((y + (N : ℝ)) * (N : ℝ) / (y + (N : ℝ) + 1 / 2) ^ 2) *
          ((x + (N : ℝ)) * (N : ℝ) / (x + (N : ℝ) + 1 / 2) ^ 2))
        atTop (𝓝 ((Real.Gamma (y + 1 / 2) ^ 2 / (y * Real.Gamma y ^ 2)) / 1 * 1)) :=
      ((hfy.div (tendsto_tail_ratio y) one_ne_zero).mul (tendsto_tail_ratio x))
    rw [div_one, mul_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [gammaSeq_ratio_eq_prod hy hN]
    have hNy : (y + (N : ℝ)) * (N : ℝ) / (y + (N : ℝ) + 1 / 2) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      positivity
    rw [mul_div_cancel_right₀ _ hNy]
  exact le_of_tendsto_of_tendsto hfx hfy_ratio hle_fx

/-- Odd-degree midpoint energy bound used in Durand's inequality: for `1 ≤ lam` and `m : ℕ`,
`Γ(m + λ + 1) / (m! √((m + 1)(m + λ))) ≤ Γ(m + λ + 1/2) / Γ(m + 3/2)`. -/
theorem durand_odd_energy_le {lam : ℝ} (hlam : 1 ≤ lam) (m : ℕ) :
    Real.Gamma ((m : ℝ) + lam + 1) / ((m ! : ℝ) * Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + lam))) ≤
      Real.Gamma ((m : ℝ) + lam + 1 / 2) / Real.Gamma ((m : ℝ) + 3 / 2) := by
  set a : ℝ := (m : ℝ) + lam
  set b : ℝ := (m : ℝ) + 1
  have hb_pos : 0 < b := by positivity
  have hba : b ≤ a := by dsimp [a, b]; linarith
  have ha_pos : 0 < a := hb_pos.trans_le hba
  have hmono := gamma_add_half_sq_div_mul_gamma_sq_mono hb_pos hba
  have hΓb : Real.Gamma b = (m ! : ℝ) := by
    dsimp [b]
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial m
  have hΓa1 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha_pos.ne'
  have hsq :
      (Real.Gamma (a + 1) / ((m ! : ℝ) * Real.sqrt (b * a))) ^ 2 ≤
        (Real.Gamma (a + 1 / 2) / Real.Gamma (b + 1 / 2)) ^ 2 := by
    have hΓb_ne : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb_pos).ne'
    have hΓa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
    have hΓah_ne : Real.Gamma (a + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓbh_ne : Real.Gamma (b + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hba_pos : 0 ≤ b * a := mul_nonneg hb_pos.le ha_pos.le
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hba_pos, hΓa1, ← hΓb]
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hmono ⊢
    calc (a * Real.Gamma a) ^ 2 * Real.Gamma (b + 1 / 2) ^ 2
        = a * (Real.Gamma (b + 1 / 2) ^ 2 * (a * Real.Gamma a ^ 2)) := by ring
      _ ≤ a * (Real.Gamma (a + 1 / 2) ^ 2 * (b * Real.Gamma b ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono ha_pos.le
      _ = Real.Gamma (a + 1 / 2) ^ 2 * (Real.Gamma b ^ 2 * (b * a)) := by ring
  have hnonneg_lhs : 0 ≤ Real.Gamma (a + 1) / ((m ! : ℝ) * Real.sqrt (b * a)) := by
    have : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hnonneg_rhs : 0 ≤ Real.Gamma (a + 1 / 2) / Real.Gamma (b + 1 / 2) := by
    have h1 : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (b + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hle : Real.Gamma (a + 1) / ((m ! : ℝ) * Real.sqrt (b * a)) ≤
      Real.Gamma (a + 1 / 2) / Real.Gamma (b + 1 / 2) := by
    nlinarith [hsq, hnonneg_lhs, hnonneg_rhs]
  dsimp [a, b] at hle
  rwa [show ((m : ℝ) + 1) + 1 / 2 = (m : ℝ) + 3 / 2 by ring,
    show ((m : ℝ) + 1) * ((m : ℝ) + lam) = ((m : ℝ) + 1) * ((m : ℝ) + lam) by rfl,
    show ((m : ℝ) + lam) + 1 = (m : ℝ) + lam + 1 by ring,
    show ((m : ℝ) + lam) + 1 / 2 = (m : ℝ) + lam + 1 / 2 by ring] at hle

end GautschiWallis

section DurandInequality

private lemma hasDerivAt_gegenbauer_cos (lam : ℝ) (n : ℕ) (θ : ℝ) :
    HasDerivAt (fun t ↦ (gegenbauerPoly ℝ lam n).eval (Real.cos t))
      (-(Real.sin θ) * ((gegenbauerPoly ℝ lam n).derivative.eval (Real.cos θ))) θ := by
  have h1 := ((gegenbauerPoly ℝ lam n).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  simpa [Function.comp_def, mul_comm, neg_mul] using h1

private lemma hasDerivAt_gegenbauer_deriv_cos (lam : ℝ) (n : ℕ) (θ : ℝ) :
    HasDerivAt (fun t ↦ (gegenbauerPoly ℝ lam n).derivative.eval (Real.cos t))
      (-(Real.sin θ) * ((gegenbauerPoly ℝ lam n).derivative.derivative.eval (Real.cos θ))) θ := by
  have h1 :=
    ((gegenbauerPoly ℝ lam n).derivative.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  simpa [Function.comp_def, mul_comm, neg_mul] using h1

private lemma durand_ode_identity (lam : ℝ) (n : ℕ) {θ : ℝ} (hsin : 0 < Real.sin θ) :
    let P := gegenbauerPoly ℝ lam n
    let g := fun t : ℝ ↦ (Real.sin t) ^ (2 * lam - 1) * P.eval (Real.cos t)
    let g1 := fun t : ℝ ↦
      (Real.sin t) ^ (2 * lam - 2) *
        ((2 * lam - 1) * Real.cos t * P.eval (Real.cos t) -
          (Real.sin t) ^ 2 * P.derivative.eval (Real.cos t))
    let g2 := fun t : ℝ ↦
      2 * (lam - 1) * (Real.cos t / Real.sin t) * g1 t -
        ((n : ℝ) + 1) * ((n : ℝ) + 2 * lam - 1) * g t
    HasDerivAt g (g1 θ) θ ∧ HasDerivAt g1 (g2 θ) θ := by
  intro P g g1 g2
  have hsin_ne : Real.sin θ ≠ 0 := hsin.ne'
  have hrpow1 : HasDerivAt (fun t : ℝ ↦ (Real.sin t) ^ (2 * lam - 1))
      ((2 * lam - 1) * (Real.sin θ) ^ (2 * lam - 2) * Real.cos θ) θ := by
    have hpow := (Real.hasDerivAt_rpow_const (Or.inl hsin_ne) (p := 2 * lam - 1)).comp θ
      (Real.hasDerivAt_sin θ)
    simpa [Function.comp_def, (by ring : 2 * lam - 1 - 1 = 2 * lam - 2)] using hpow
  have hsplit1 : (Real.sin θ) ^ (2 * lam - 1) = (Real.sin θ) ^ (2 * lam - 2) * Real.sin θ := by
    conv_rhs => rhs; rw [← Real.rpow_one (Real.sin θ)]
    rw [← Real.rpow_add hsin]
    congr 1; ring
  have hg1_deriv : HasDerivAt g (g1 θ) θ := by
    have hprod := hrpow1.mul (hasDerivAt_gegenbauer_cos lam n θ)
    refine hprod.congr_deriv ?_
    dsimp only [g1]
    rw [hsplit1]
    ring
  have hrpow2 : HasDerivAt (fun t : ℝ ↦ (Real.sin t) ^ (2 * lam - 2))
      ((2 * lam - 2) * (Real.sin θ) ^ (2 * lam - 3) * Real.cos θ) θ := by
    have hpow := (Real.hasDerivAt_rpow_const (Or.inl hsin_ne) (p := 2 * lam - 2)).comp θ
      (Real.hasDerivAt_sin θ)
    simpa [Function.comp_def, (by ring : 2 * lam - 2 - 1 = 2 * lam - 3)] using hpow
  have hinner : HasDerivAt
      (fun t : ℝ ↦ (2 * lam - 1) * Real.cos t * P.eval (Real.cos t) -
        (Real.sin t) ^ 2 * P.derivative.eval (Real.cos t))
      ((2 * lam - 1) * ((-Real.sin θ) * P.eval (Real.cos θ) +
          Real.cos θ * (-(Real.sin θ) * P.derivative.eval (Real.cos θ))) -
        ((2 * Real.sin θ * Real.cos θ) * P.derivative.eval (Real.cos θ) +
          (Real.sin θ) ^ 2 * (-(Real.sin θ) * P.derivative.derivative.eval (Real.cos θ)))) θ := by
    have hA : HasDerivAt (fun t : ℝ ↦ (2 * lam - 1) * Real.cos t)
        ((2 * lam - 1) * (-Real.sin θ)) θ := (Real.hasDerivAt_cos θ).const_mul (2 * lam - 1)
    have hB : HasDerivAt (fun t : ℝ ↦ (Real.sin t) ^ 2)
        (2 * Real.sin θ * Real.cos θ) θ := by
      have h : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.sin t)
          (Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
      have h' : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2)
          (Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ) θ := by
        simpa [pow_two] using h
      exact h'.congr_deriv (by ring)
    have h1 := hA.mul (hasDerivAt_gegenbauer_cos lam n θ)
    have h2 := hB.mul (hasDerivAt_gegenbauer_deriv_cos lam n θ)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hg2_deriv : HasDerivAt g1 (g2 θ) θ := by
    have hprod := hrpow2.mul hinner
    refine hprod.congr_deriv ?_
    have hode := congrArg (eval (Real.cos θ)) (gegenbauerPoly_ode ℝ lam n)
    simp only [eval_sub, eval_add, eval_mul, eval_one, eval_pow, eval_X, eval_C, eval_zero] at hode
    have hcs : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hcs] at hode
    have hP2 : (Real.sin θ) ^ 2 * P.derivative.derivative.eval (Real.cos θ) =
        (2 * lam + 1) * Real.cos θ * P.derivative.eval (Real.cos θ) -
          ((n : ℝ) * ((n : ℝ) + 2 * lam)) * P.eval (Real.cos θ) := by
      linear_combination hode
    have hsplit2 : (Real.sin θ) ^ (2 * lam - 2) =
        (Real.sin θ) ^ (2 * lam - 3) * Real.sin θ := by
      conv_rhs => rhs; rw [← Real.rpow_one (Real.sin θ)]
      rw [← Real.rpow_add hsin]
      congr 1; ring
    have hsplit3 : (Real.sin θ) ^ (2 * lam - 1) =
        (Real.sin θ) ^ (2 * lam - 3) * (Real.sin θ) ^ 2 := by
      conv_rhs => rhs; rw [← Real.rpow_natCast (Real.sin θ) 2]
      rw [← Real.rpow_add hsin]
      congr 1; push_cast; ring
    dsimp only [g2, g1, g]
    rw [hsplit2, hsplit3]
    have hP2_mul : (Real.sin θ) ^ 3 * P.derivative.derivative.eval (Real.cos θ) =
        Real.sin θ * ((2 * lam + 1) * Real.cos θ * P.derivative.eval (Real.cos θ) -
          ((n : ℝ) * ((n : ℝ) + 2 * lam)) * P.eval (Real.cos θ)) := by
      rw [show (Real.sin θ) ^ 3 = Real.sin θ * (Real.sin θ) ^ 2 by ring, mul_assoc, hP2]
    have hdiv2 :
        2 * (lam - 1) * (Real.cos θ / Real.sin θ) *
            ((Real.sin θ ^ (2 * lam - 3) * Real.sin θ) *
              ((2 * lam - 1) * Real.cos θ * P.eval (Real.cos θ) -
                Real.sin θ ^ 2 * P.derivative.eval (Real.cos θ))) =
          Real.sin θ ^ (2 * lam - 3) * (2 * (lam - 1) * Real.cos θ *
            ((2 * lam - 1) * Real.cos θ * P.eval (Real.cos θ) -
              Real.sin θ ^ 2 * P.derivative.eval (Real.cos θ))) := by
      field_simp [hsin_ne]
    rw [hdiv2]
    have hpow4 : Real.sin θ ^ (2 * lam - 3) * Real.sin θ * (Real.sin θ ^ 2 * Real.sin θ *
        P.derivative.derivative.eval (Real.cos θ)) =
        Real.sin θ ^ (2 * lam - 3) * Real.sin θ * ((2 * lam + 1) * Real.cos θ *
          P.derivative.eval (Real.cos θ) - ((n : ℝ) * ((n : ℝ) + 2 * lam)) * P.eval (Real.cos θ)) *
          Real.sin θ := by
      have : Real.sin θ ^ 2 * Real.sin θ * P.derivative.derivative.eval (Real.cos θ) =
          Real.sin θ * ((2 * lam + 1) * Real.cos θ * P.derivative.eval (Real.cos θ) -
            ((n : ℝ) * ((n : ℝ) + 2 * lam)) * P.eval (Real.cos θ)) := by
        calc _ = Real.sin θ ^ 3 * P.derivative.derivative.eval (Real.cos θ) := by ring
          _ = _ := hP2_mul
      rw [this]; ring
    calc
      (2 * lam - 2) * Real.sin θ ^ (2 * lam - 3) * Real.cos θ *
          ((2 * lam - 1) * Real.cos θ * P.eval (Real.cos θ) -
            Real.sin θ ^ 2 * P.derivative.eval (Real.cos θ)) +
          Real.sin θ ^ (2 * lam - 3) * Real.sin θ *
            ((2 * lam - 1) * (-Real.sin θ * P.eval (Real.cos θ) +
                Real.cos θ * (-(Real.sin θ) * P.derivative.eval (Real.cos θ))) -
              (2 * Real.sin θ * Real.cos θ * P.derivative.eval (Real.cos θ) +
                Real.sin θ ^ 2 * (-(Real.sin θ) * P.derivative.derivative.eval (Real.cos θ))))
        = (2 * lam - 2) * Real.sin θ ^ (2 * lam - 3) * Real.cos θ *
            ((2 * lam - 1) * Real.cos θ * P.eval (Real.cos θ) -
              Real.sin θ ^ 2 * P.derivative.eval (Real.cos θ)) +
          Real.sin θ ^ (2 * lam - 3) * Real.sin θ *
            ((2 * lam - 1) * (-Real.sin θ * P.eval (Real.cos θ) +
                Real.cos θ * (-(Real.sin θ) * P.derivative.eval (Real.cos θ))) -
              2 * Real.sin θ * Real.cos θ * P.derivative.eval (Real.cos θ)) +
          Real.sin θ ^ (2 * lam - 3) * Real.sin θ * (Real.sin θ ^ 2 * Real.sin θ *
            P.derivative.derivative.eval (Real.cos θ)) := by ring
      _ = (2 * lam - 2) * Real.sin θ ^ (2 * lam - 3) * Real.cos θ *
            ((2 * lam - 1) * Real.cos θ * P.eval (Real.cos θ) -
              Real.sin θ ^ 2 * P.derivative.eval (Real.cos θ)) +
          Real.sin θ ^ (2 * lam - 3) * Real.sin θ *
            ((2 * lam - 1) * (-Real.sin θ * P.eval (Real.cos θ) +
                Real.cos θ * (-(Real.sin θ) * P.derivative.eval (Real.cos θ))) -
              2 * Real.sin θ * Real.cos θ * P.derivative.eval (Real.cos θ)) +
          Real.sin θ ^ (2 * lam - 3) * Real.sin θ *
            ((2 * lam + 1) * Real.cos θ * P.derivative.eval (Real.cos θ) -
              ((n : ℝ) * ((n : ℝ) + 2 * lam)) * P.eval (Real.cos θ)) * Real.sin θ := by
            rw [hpow4]
      _ = Real.sin θ ^ (2 * lam - 3) * (2 * (lam - 1) * Real.cos θ *
            ((2 * lam - 1) * Real.cos θ * P.eval (Real.cos θ) -
              Real.sin θ ^ 2 * P.derivative.eval (Real.cos θ))) -
          ((n : ℝ) + 1) * ((n : ℝ) + 2 * lam - 1) *
            ((Real.sin θ ^ (2 * lam - 3) * Real.sin θ ^ 2) * P.eval (Real.cos θ)) := by ring
  exact ⟨hg1_deriv, hg2_deriv⟩

private lemma durand_cos_le_Ioc {lam : ℝ} (hlam : 1 ≤ lam) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc 0 (Real.pi / 2)) :
    (Real.sin θ) ^ (2 * lam - 1) * |(gegenbauerPoly ℝ lam n).eval (Real.cos θ)| ≤
      Real.Gamma ((n : ℝ) / 2 + lam) / (Real.Gamma lam * Real.Gamma ((n : ℝ) / 2 + 1)) := by
  let P := gegenbauerPoly ℝ lam n
  let g : ℝ → ℝ := fun t ↦ (Real.sin t) ^ (2 * lam - 1) * P.eval (Real.cos t)
  let g1 : ℝ → ℝ := fun t ↦
    (Real.sin t) ^ (2 * lam - 2) *
      ((2 * lam - 1) * Real.cos t * P.eval (Real.cos t) -
        (Real.sin t) ^ 2 * P.derivative.eval (Real.cos t))
  let κ : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 2 * lam - 1)
  have hκ : 0 < κ := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [κ]
    nlinarith
  let E : ℝ → ℝ := fun t ↦ g t ^ 2 + g1 t ^ 2 / κ
  have hsin_pos : ∀ t ∈ Set.Ioc 0 (Real.pi / 2), 0 < Real.sin t := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt (by linarith [Real.pi_pos]))
  have hE_deriv : ∀ t ∈ Set.Ioc 0 (Real.pi / 2),
      HasDerivAt E (4 * (lam - 1) / κ * (Real.cos t / Real.sin t) * g1 t ^ 2) t := fun t ht ↦ by
    have hode := durand_ode_identity lam n (hsin_pos t ht)
    have h1 : HasDerivAt (fun s ↦ g s ^ 2) (2 * g t * g1 t) t := by
      have h : HasDerivAt (fun s ↦ g s * g s) (g1 t * g t + g t * g1 t) t := hode.1.mul hode.1
      have h' : HasDerivAt (fun s ↦ g s ^ 2) (g1 t * g t + g t * g1 t) t := by
        simpa [pow_two] using h
      exact h'.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ g1 s ^ 2 / κ)
        ((2 * g1 t * (2 * (lam - 1) * (Real.cos t / Real.sin t) * g1 t - κ * g t)) / κ) t := by
      have h : HasDerivAt (fun s ↦ g1 s * g1 s)
          ((2 * (lam - 1) * (Real.cos t / Real.sin t) * g1 t - κ * g t) * g1 t +
            g1 t * (2 * (lam - 1) * (Real.cos t / Real.sin t) * g1 t - κ * g t)) t :=
        hode.2.mul hode.2
      have h' : HasDerivAt (fun s ↦ g1 s ^ 2 / κ)
          (((2 * (lam - 1) * (Real.cos t / Real.sin t) * g1 t - κ * g t) * g1 t +
            g1 t * (2 * (lam - 1) * (Real.cos t / Real.sin t) * g1 t - κ * g t)) / κ) t := by
        simpa [pow_two] using h.div_const κ
      exact h'.congr_deriv (by ring)
    refine (h1.add h2).congr_deriv ?_
    field_simp [hκ.ne']
    ring
  have hE_mono : MonotoneOn E (Set.Ioc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ 4 * (lam - 1) / κ * (Real.cos t / Real.sin t) * g1 t ^ 2)
      (convex_Ioc 0 (Real.pi / 2)) ?_ ?_ ?_
    · intro t ht
      exact (hE_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      exact (hE_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have hsin_t : 0 < Real.sin t := hsin_pos t ⟨ht.1, ht.2.le⟩
      have hcos_t : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2.le⟩
      have hlam1 : 0 ≤ lam - 1 := sub_nonneg.mpr hlam
      positivity
  have hpi2 : Real.pi / 2 ∈ Set.Ioc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  have hg_sq_le : g θ ^ 2 ≤ E (Real.pi / 2) := by
    have hle1 : g θ ^ 2 ≤ E θ := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hκ.le)
    exact hle1.trans (hE_mono hθ hpi2 hθ.2)
  have hRHS_pos :
      0 < Real.Gamma ((n : ℝ) / 2 + lam) / (Real.Gamma lam * Real.Gamma ((n : ℝ) / 2 + 1)) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 0 < Real.Gamma ((n : ℝ) / 2 + lam) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hE_pi2 : E (Real.pi / 2) ≤
      (Real.Gamma ((n : ℝ) / 2 + lam) / (Real.Gamma lam * Real.Gamma ((n : ℝ) / 2 + 1))) ^ 2 := by
    have hsin_pi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    have hcos_pi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm_cast : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
      have hP0 : (gegenbauerPoly ℝ lam (m + m)).eval 0 =
          (-1 : ℝ) ^ m * Real.Gamma ((m : ℝ) + lam) / ((m ! : ℝ) * Real.Gamma lam) := by
        simpa [two_mul] using gegenbauerPoly_eval_zero_two_mul (by linarith : 0 < lam) m
      have hP'0 : (gegenbauerPoly ℝ lam (m + m)).derivative.eval 0 = 0 := by
        rcases m with _ | m'
        · simp
        · rw [show (m' + 1) + (m' + 1) = (2 * m' + 1) + 1 by omega, derivative_gegenbauerPoly,
            eval_mul, eval_C, gegenbauerPoly_eval_zero_two_mul_add_one, mul_zero]
      have hg_pi2 : g (Real.pi / 2) =
          (-1 : ℝ) ^ m * Real.Gamma ((m : ℝ) + lam) / ((m ! : ℝ) * Real.Gamma lam) := by
        dsimp [g, P]; rw [hsin_pi2, Real.one_rpow, one_mul, hcos_pi2, hP0]
      have hg1_pi2 : g1 (Real.pi / 2) = 0 := by
        dsimp [g1, P]; rw [hsin_pi2, Real.one_rpow, one_mul, hcos_pi2, hP'0]; ring
      have hΓm1 : Real.Gamma ((m : ℝ) + 1) = (m ! : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial m
      dsimp [E]
      rw [hg_pi2, hg1_pi2, zero_pow two_ne_zero, zero_div, add_zero, hm_cast, hΓm1,
        div_pow, mul_pow,
        show ((-1 : ℝ) ^ m) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow],
        one_mul, mul_comm (m ! : ℝ) (Real.Gamma lam), div_pow]
    · have hP0 : (gegenbauerPoly ℝ lam (2 * m + 1)).eval 0 = 0 :=
        gegenbauerPoly_eval_zero_two_mul_add_one lam m
      have hP'0 : (gegenbauerPoly ℝ lam (2 * m + 1)).derivative.eval 0 =
          2 * lam * ((-1 : ℝ) ^ m * Real.Gamma ((m : ℝ) + (lam + 1)) /
            ((m ! : ℝ) * Real.Gamma (lam + 1))) := by
        rw [derivative_gegenbauerPoly, eval_mul, eval_C,
          gegenbauerPoly_eval_zero_two_mul (by linarith : 0 < lam + 1) m]
      have hΓlam1 : Real.Gamma (lam + 1) = lam * Real.Gamma lam :=
        Real.Gamma_add_one (by linarith)
      have hP'0_simp : (gegenbauerPoly ℝ lam (2 * m + 1)).derivative.eval 0 =
          2 * ((-1 : ℝ) ^ m * Real.Gamma ((m : ℝ) + lam + 1) / ((m ! : ℝ) * Real.Gamma lam)) := by
        rw [hP'0, hΓlam1]
        have hlam0 : lam ≠ 0 := by linarith
        have hΓ0 : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
        have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        rw [add_assoc (m : ℝ) lam 1]
        field_simp [hlam0, hΓ0, hm0]
      have hg_pi2 : g (Real.pi / 2) = 0 := by
        dsimp [g, P]; rw [hsin_pi2, Real.one_rpow, one_mul, hcos_pi2, hP0]
      have hg1_pi2 : g1 (Real.pi / 2) = -(gegenbauerPoly ℝ lam (2 * m + 1)).derivative.eval 0 := by
        dsimp [g1, P]; rw [hsin_pi2, Real.one_rpow, one_mul, hcos_pi2]; ring
      have hκ_eq : κ = 4 * (((m : ℝ) + 1) * ((m : ℝ) + lam)) := by
        dsimp [κ]; push_cast; ring
      have hodd := durand_odd_energy_le hlam m
      have hΓlam_pos : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos (by linarith)
      have hdiv_le :
          Real.Gamma ((m : ℝ) + lam + 1) / ((m ! : ℝ) * Real.Gamma lam *
            Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + lam))) ≤
          Real.Gamma ((m : ℝ) + lam + 1 / 2) /
            (Real.Gamma lam * Real.Gamma ((m : ℝ) + 3 / 2)) := by
        have h := div_le_div_of_nonneg_right hodd hΓlam_pos.le
        simpa [mul_assoc, div_div, mul_comm (Real.Gamma lam),
          mul_left_comm (Real.Gamma lam)] using h
      have hsq_le :
          (2 * Real.Gamma ((m : ℝ) + lam + 1) / ((m ! : ℝ) * Real.Gamma lam)) ^ 2 / κ ≤
            (Real.Gamma ((m : ℝ) + lam + 1 / 2) /
              (Real.Gamma lam * Real.Gamma ((m : ℝ) + 3 / 2))) ^ 2 := by
        have hm_lam_nonneg : 0 ≤ ((m : ℝ) + 1) * ((m : ℝ) + lam) := by positivity
        rw [hκ_eq]
        have hLHS_eq :
            (2 * Real.Gamma ((m : ℝ) + lam + 1) / ((m ! : ℝ) * Real.Gamma lam)) ^ 2 /
              (4 * (((m : ℝ) + 1) * ((m : ℝ) + lam))) =
            (Real.Gamma ((m : ℝ) + lam + 1) / ((m ! : ℝ) * Real.Gamma lam *
              Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + lam)))) ^ 2 := by
          have hΓne : Real.Gamma lam ≠ 0 := hΓlam_pos.ne'
          have hmne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
          have hpos : ((m : ℝ) + 1) * ((m : ℝ) + lam) ≠ 0 := by positivity
          rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm_lam_nonneg]
          field_simp [hΓne, hmne, hpos]
          ring
        rw [hLHS_eq]
        have hnonneg : 0 ≤ Real.Gamma ((m : ℝ) + lam + 1) / ((m ! : ℝ) * Real.Gamma lam *
            Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + lam))) := by
          have : 0 < Real.Gamma ((m : ℝ) + lam + 1) := Real.Gamma_pos_of_pos (by positivity)
          positivity
        exact pow_le_pow_left₀ hnonneg hdiv_le 2
      have hhalf1 : ((2 * m + 1 : ℕ) : ℝ) / 2 + lam = (m : ℝ) + lam + 1 / 2 := by
        push_cast; ring
      have hhalf2 : ((2 * m + 1 : ℕ) : ℝ) / 2 + 1 = (m : ℝ) + 3 / 2 := by
        push_cast; ring
      dsimp [E]
      rw [hg_pi2, zero_pow two_ne_zero, zero_add, hg1_pi2, neg_sq, hP'0_simp,
        hhalf1, hhalf2]
      have hsq_neg :
          (2 * ((-1 : ℝ) ^ m * Real.Gamma ((m : ℝ) + lam + 1) / ((m ! : ℝ) * Real.Gamma lam))) ^ 2 =
            (2 * Real.Gamma ((m : ℝ) + lam + 1) / ((m ! : ℝ) * Real.Gamma lam)) ^ 2 := by
        have h1 :
            (2 * ((-1 : ℝ) ^ m * Real.Gamma ((m : ℝ) + lam + 1) /
              ((m ! : ℝ) * Real.Gamma lam))) ^ 2 =
            ((-1 : ℝ) ^ m) ^ 2 *
              (2 * Real.Gamma ((m : ℝ) + lam + 1) / ((m ! : ℝ) * Real.Gamma lam)) ^ 2 := by ring
        have hneg2 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        rw [h1, hneg2, one_mul]
      rw [hsq_neg]
      exact hsq_le
  have hsq_final :
      ((Real.sin θ) ^ (2 * lam - 1) * |P.eval (Real.cos θ)|) ^ 2 ≤
        (Real.Gamma ((n : ℝ) / 2 + lam) / (Real.Gamma lam * Real.Gamma ((n : ℝ) / 2 + 1))) ^ 2 := by
    have h1 : ((Real.sin θ) ^ (2 * lam - 1) * |P.eval (Real.cos θ)|) ^ 2 = g θ ^ 2 := by
      dsimp [g]; rw [mul_pow, sq_abs, ← mul_pow]
    rw [h1]
    exact hg_sq_le.trans hE_pi2
  have hnonneg_lhs : 0 ≤ (Real.sin θ) ^ (2 * lam - 1) * |P.eval (Real.cos θ)| :=
    mul_nonneg (Real.rpow_nonneg (hsin_pos θ hθ).le _) (abs_nonneg _)
  nlinarith [hsq_final, hnonneg_lhs, hRHS_pos]

/-- **Durand's inequality (polar form)**: for `1 ≤ lam`, `n : ℕ`, and `θ ∈ [0, π]`,
`(sin θ)^(2λ - 1) |C_n^λ(cos θ)| ≤ Γ(n/2 + λ) / (Γ(λ) Γ(n/2 + 1))`. -/
theorem durand_gegenbauerPoly_cos_le {lam : ℝ} (hlam : 1 ≤ lam) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    (Real.sin θ) ^ (2 * lam - 1) * |(gegenbauerPoly ℝ lam n).eval (Real.cos θ)| ≤
      Real.Gamma ((n : ℝ) / 2 + lam) / (Real.Gamma lam * Real.Gamma ((n : ℝ) / 2 + 1)) := by
  have hRHS_nonneg : 0 ≤ Real.Gamma ((n : ℝ) / 2 + lam) /
      (Real.Gamma lam * Real.Gamma ((n : ℝ) / 2 + 1)) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 0 < Real.Gamma ((n : ℝ) / 2 + lam) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hexp_ne : 2 * lam - 1 ≠ 0 := by linarith
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · rw [Real.sin_zero, Real.zero_rpow hexp_ne, zero_mul]
    exact hRHS_nonneg
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
    · rw [Real.sin_pi, Real.zero_rpow hexp_ne, zero_mul]
      exact hRHS_nonneg
    · rcases le_or_gt θ (Real.pi / 2) with hle | hgt
      · exact durand_cos_le_Ioc hlam n ⟨hθ_pos, hle⟩
      · have hsym : Real.pi - θ ∈ Set.Ioc 0 (Real.pi / 2) := ⟨sub_pos.mpr hθ_lt, by linarith⟩
        have hle' := durand_cos_le_Ioc hlam n hsym
        have hsin : Real.sin (Real.pi - θ) = Real.sin θ := Real.sin_pi_sub θ
        have hcos : Real.cos (Real.pi - θ) = -Real.cos θ := Real.cos_pi_sub θ
        rw [hsin, hcos, gegenbauerPoly_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul] at hle'
        exact hle'

/-- **Durand's inequality (Cartesian form on `[-1, 1]`)**: for `1 ≤ lam`, `n : ℕ`, and
`x ∈ [-1, 1]`, `(1 - x^2)^(λ - 1/2) |C_n^λ(x)| ≤ Γ(n/2 + λ) / (Γ(λ) Γ(n/2 + 1))`. -/
theorem durand_gegenbauerPoly_le {lam : ℝ} (hlam : 1 ≤ lam) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - x ^ 2) ^ (lam - 1 / 2) * |(gegenbauerPoly ℝ lam n).eval x| ≤
      Real.Gamma ((n : ℝ) / 2 + lam) / (Real.Gamma lam * Real.Gamma ((n : ℝ) / 2 + 1)) := by
  set θ : ℝ := Real.arccos x
  have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hsin_sq : 1 - x ^ 2 = (Real.sin θ) ^ 2 := by
    rw [← hcos]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hrpow : (1 - x ^ 2) ^ (lam - 1 / 2) = (Real.sin θ) ^ (2 * lam - 1) := by
    rw [hsin_sq, ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin_nonneg]
    congr 1; push_cast; ring
  rw [hrpow, ← hcos]
  exact durand_gegenbauerPoly_cos_le hlam n hθ

end DurandInequality

section Witnesses

/-- Equality holds in Durand's inequality at `x = 0` for every `1 ≤ lam` and every even degree
`n = 2 * m`. -/
theorem durand_gegenbauerPoly_eq_zero_of_even {lam : ℝ} (hlam : 1 ≤ lam) (m : ℕ) :
    (1 - (0 : ℝ) ^ 2) ^ (lam - 1 / 2) * |(gegenbauerPoly ℝ lam (2 * m)).eval 0| =
      Real.Gamma (((2 * m : ℕ) : ℝ) / 2 + lam) /
        (Real.Gamma lam * Real.Gamma (((2 * m : ℕ) : ℝ) / 2 + 1)) := by
  have hm_cast : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  have hΓm : Real.Gamma ((m : ℝ) + 1) = (m ! : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial m
  have h0 := gegenbauerPoly_eval_zero_two_mul (by linarith : 0 < lam) m
  have hpos1 : 0 < Real.Gamma ((m : ℝ) + lam) := Real.Gamma_pos_of_pos (by positivity)
  have hpos2 : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos (by linarith)
  have hden_pos : 0 < (m ! : ℝ) * Real.Gamma lam :=
    mul_pos (Nat.cast_pos.mpr m.factorial_pos) hpos2
  rw [sq, zero_mul, sub_zero, Real.one_rpow, one_mul, h0, abs_div, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_pos hpos1, abs_of_pos hden_pos, hm_cast, hΓm,
    mul_comm (m ! : ℝ) (Real.Gamma lam)]

/-- At `lam = 1`, Durand's inequality specializes to the weighted Chebyshev-II uniform bound
`√(1 - x^2) |U_n(x)| ≤ 1` for all `x ∈ [-1, 1]`. -/
theorem durand_gegenbauerPoly_one_eq_chebyshevU (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (1 - x ^ 2) * |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| ≤ 1 := by
  have h := durand_gegenbauerPoly_le (lam := 1) le_rfl n hx
  have hrhs : Real.Gamma ((n : ℝ) / 2 + 1) / (Real.Gamma 1 * Real.Gamma ((n : ℝ) / 2 + 1)) = 1 := by
    have hΓpos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [Real.Gamma_one, one_mul, div_self hΓpos.ne']
  have hpow : (1 - x ^ 2) ^ ((1 : ℝ) - 1 / 2) = Real.sqrt (1 - x ^ 2) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [← gegenbauerPoly_one_eq_chebyshevU ℝ n, ← hpow]
  exact h.trans_eq hrhs

/-- Sharpness witness for `1 ≤ lam`: at `lam = 1/2`, `n = 2`, and `x = 9/10 ∈ (-1, 1)`,
`(1 - x^2)^(λ - 1/2) |C_2^{1/2}(x)| = 143/200 > 1/2 = Γ(3/2) / (Γ(1/2) Γ(2))`. -/
theorem not_durand_gegenbauerPoly_of_lt_one :
    let lam : ℝ := 1 / 2
    let x : ℝ := 9 / 10
    x ∈ Set.Ioo (-1 : ℝ) 1 ∧
      Real.Gamma ((2 : ℝ) / 2 + lam) / (Real.Gamma lam * Real.Gamma ((2 : ℝ) / 2 + 1)) <
        (1 - x ^ 2) ^ (lam - 1 / 2) * |(gegenbauerPoly ℝ lam 2).eval x| := by
  intro lam x
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  have hC : (gegenbauerPoly ℝ (1 / 2) 2).eval (9 / 10 : ℝ) = 143 / 200 := by
    rw [gegenbauerPoly_half_two]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    norm_num
  have hΓ : Real.Gamma ((2 : ℝ) / 2 + 1 / 2) /
      (Real.Gamma (1 / 2) * Real.Gamma ((2 : ℝ) / 2 + 1)) = 1 / 2 := by
    rw [show (2 : ℝ) / 2 + 1 / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      show (2 : ℝ) / 2 + 1 = (2 : ℝ) by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_two]
    have hΓhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hΓhalf]
  dsimp [lam, x]
  rw [sub_self, Real.rpow_zero, one_mul, hC, hΓ]
  norm_num

end Witnesses

end Polynomial
