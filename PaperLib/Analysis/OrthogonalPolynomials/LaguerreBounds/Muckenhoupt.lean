/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.HilleHardy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.Bessel.I

/-!
# Muckenhoupt's Uniform Pointwise Bounds for Normalized Laguerre Functions

Proves Muckenhoupt's uniform pointwise estimate for the orthonormal Laguerre functions
`φ_m^{(β)}(t) = ℓ_m^{(β)}(t) t^{β / 2} exp (-t / 2)` (`0 ≤ β`, `m : ℕ`, `t > 0`), bridging the
small-argument series bound, the Sonine–Pólya Sturm–Liouville energy argument on `[x₀, ν / 2]`,
and the Hille–Hardy large-argument estimate on `[ν / 2, ∞)`:

* `Real.abs_laguerreFun_le_of_le_div_nu`: small-argument estimate on `0 < t ≤ R / ν`
  (`ν = 4 * m + 2 * β + 2`), giving
  `|φ_m^{(β)}(t)| ≤ (I_0(2√R) / Γ(β + 1)) * (t * ν) ^ (β / 2)`.
* `Real.exists_muckenhoupt_laguerreFun_bounds`: full Muckenhoupt uniform bounds for `0 ≤ β`,
  `∃ C > 0, ∀ m t, (0 < t → t ≤ 1 / ν → |φ_m^{(β)}(t)| ≤ C * (t * ν) ^ (β / 2)) ∧
  (0 < t → |φ_m^{(β)}(t)| ≤ C)`.
* `Real.abs_laguerreFun_le_of_le_inv_nu` and `Real.exists_abs_laguerreFun_le`: ergonomic wrappers.
* Sharpness and base-case results:
  - `Real.not_bddAbove_abs_laguerreFun_neg_half`: unboundedness near `t = 0⁺` for `β = -1 / 2`.
  - `Real.not_bddAbove_abs_eval_unitLaguerrePoly`: unboundedness without the weight `√w(t)`.
  - `Real.abs_laguerreFun_zero_zero`: base case `|φ_0^{(0)}(t)| ≤ 1` for `t ≥ 0`.

## Main declarations

* `Real.abs_laguerreFun_le_of_le_div_nu`
* `Real.exists_muckenhoupt_laguerreFun_bounds`
* `Real.abs_laguerreFun_le_of_le_inv_nu`, `Real.exists_abs_laguerreFun_le`
* `Real.not_bddAbove_abs_laguerreFun_neg_half`, `Real.not_bddAbove_abs_eval_unitLaguerrePoly`,
  `Real.abs_laguerreFun_zero_zero`

## References

* S. G. Solodky, Y. A. Volynets, *Numerical differentiation of functions on the half-line in a
  weighted uniform metric*, arXiv:2609.23833 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Finset Filter Set
open scoped Nat Real

namespace Real

/-! ### 1. Small-Argument Series Bound via `I_0` and Wendel's Upper Inequality -/

private lemma gamma_div_gamma_mul_factorial_eq_choose {β : ℝ} (hβ : -1 < β) {m j : ℕ}
    (hjm : j ≤ m) :
    Gamma ((m : ℝ) + β + 1) / (Gamma ((j : ℝ) + β + 1) * ((m - j)! : ℝ)) =
      Ring.choose ((m : ℝ) + β) (m - j) := by
  have h := Polynomial.Gamma_add_nat_add_one_div_factorial (α := β + j)
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) (m - j)
  have harg1 : β + (j : ℝ) + ((m - j : ℕ) : ℝ) + 1 = (m : ℝ) + β + 1 := by
    rw [Nat.cast_sub hjm]; ring
  have harg2 : β + (j : ℝ) + 1 = (j : ℝ) + β + 1 := by ring
  have harg3 : β + (j : ℝ) + ((m - j : ℕ) : ℝ) = (m : ℝ) + β := by
    rw [Nat.cast_sub hjm]; ring
  rw [harg1, harg2, harg3] at h
  have hΓj : Gamma ((j : ℝ) + β + 1) ≠ 0 :=
    (Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
  have hmj0 : ((m - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
  have h1 : Gamma ((m : ℝ) + β + 1) =
      Gamma ((j : ℝ) + β + 1) * Ring.choose ((m : ℝ) + β) (m - j) * ((m - j)! : ℝ) :=
    (div_eq_iff hmj0).mp h
  rw [div_eq_iff (mul_ne_zero hΓj hmj0)]
  linear_combination h1

/-- **Small-argument Muckenhoupt bound** for normalized Laguerre functions (`0 ≤ β`, `0 < R`):
for `ν = 4 * m + 2 * β + 2` and `0 < t ≤ R / ν`,
`|φ_m^{(β)}(t)| ≤ (I_0(2√R) / Γ(β + 1)) * (t * ν) ^ (β / 2)`. -/
theorem abs_laguerreFun_le_of_le_div_nu {β R : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) (m : ℕ)
    {t : ℝ} (ht0 : 0 < t) (htR : t ≤ R / (4 * (m : ℝ) + 2 * β + 2)) :
    |laguerreFun β m t| ≤
      (besselI 0 (2 * sqrt R) / Gamma (β + 1)) * (t * (4 * (m : ℝ) + 2 * β + 2)) ^ (β / 2) := by
  let ν : ℝ := 4 * (m : ℝ) + 2 * β + 2
  have hν : 0 < ν := by positivity
  have hmν : (m : ℝ) ≤ ν := by dsimp [ν]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmt : (m : ℝ) * t ≤ R := by
    have hνt : ν * t ≤ R := (le_div_iff₀' hν).mp htR
    exact (mul_le_mul_of_nonneg_right hmν ht0.le).trans hνt
  have hΓβ : 0 < Gamma (β + 1) := Gamma_pos_of_pos (by linarith)
  have hΓm : 0 < Gamma ((m : ℝ) + β + 1) :=
    Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hc₀_eq : Gamma ((m : ℝ) + β + 1) / (Gamma (β + 1) * (m ! : ℝ)) =
      Ring.choose ((m : ℝ) + β) m := by
    simpa using gamma_div_gamma_mul_factorial_eq_choose (β := β) (by linarith) (Nat.zero_le m)
  let c₀ : ℝ := Ring.choose ((m : ℝ) + β) m
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    rw [← hc₀_eq]
    positivity
  have hpoly_le : |(Polynomial.genLaguerre ℝ β m).eval t| ≤ c₀ * besselI 0 (2 * sqrt R) := by
    rw [Polynomial.genLaguerre_eval_eq_sum_gamma (by linarith) m t]
    have htri : |∑ j ∈ range (m + 1),
        Gamma ((m : ℝ) + β + 1) / (Gamma ((j : ℝ) + β + 1) * ((m - j)! : ℝ)) *
          ((-t) ^ j / (j ! : ℝ))| ≤
        c₀ * ∑ j ∈ range (m + 1), R ^ j / ((j ! : ℝ) * (j ! : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hΓj : 0 < Gamma ((j : ℝ) + β + 1) :=
        Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hch := gamma_div_gamma_mul_factorial_eq_choose (β := β) (by linarith) hjm
      have hratio := choose_add_div_choose_le hβ hjm
      rw [abs_mul, abs_of_nonneg (div_nonneg hΓm.le (mul_pos hΓj (by positivity)).le),
        abs_div, abs_pow, abs_neg, abs_of_nonneg ht0.le,
        abs_of_pos (by positivity : 0 < (j ! : ℝ)), hch]
      calc Ring.choose ((m : ℝ) + β) (m - j) * (t ^ j / (j ! : ℝ))
          = c₀ * ((Ring.choose ((m : ℝ) + β) (m - j) / c₀) * (t ^ j / (j ! : ℝ))) := by
            field_simp [hc₀.ne']
        _ ≤ c₀ * (((m : ℝ) ^ j / (j ! : ℝ)) * (t ^ j / (j ! : ℝ))) := by gcongr
        _ = c₀ * (((m : ℝ) * t) ^ j / ((j ! : ℝ) * (j ! : ℝ))) := by
            rw [mul_pow]; ring
        _ ≤ c₀ * (R ^ j / ((j ! : ℝ) * (j ! : ℝ))) := by gcongr
    have hb : HasSum (fun j : ℕ ↦ R ^ j / ((j ! : ℝ) * (j ! : ℝ))) (besselI 0 (2 * sqrt R)) := by
      have h := hasSum_besselI_natCast 0 (2 * sqrt R)
      rw [Nat.cast_zero] at h
      refine h.congr_fun fun j ↦ ?_
      have hbase : (2 * sqrt R / 2) ^ (2 * j + 0) = R ^ j := by
        rw [add_zero, mul_div_cancel_left₀ _ two_ne_zero, pow_mul, sq_sqrt hR.le]
      rw [hbase, add_zero]
    have hsum_le : ∑ j ∈ range (m + 1), R ^ j / ((j ! : ℝ) * (j ! : ℝ)) ≤ besselI 0 (2 * sqrt R) :=
      (hb.summable.sum_le_tsum (range (m + 1)) fun j _ ↦ by positivity).trans_eq hb.tsum_eq
    exact htri.trans (mul_le_mul_of_nonneg_left hsum_le hc₀.le)
  have hfront : sqrt ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1)) * c₀ ≤
      ν ^ (β / 2) / Gamma (β + 1) := by
    let G : ℝ := Gamma ((m : ℝ) + β + 1) / (m ! : ℝ)
    have hG_pos : 0 < G := by positivity
    have hsqrt_G : sqrt ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1)) * c₀ =
        sqrt G / Gamma (β + 1) := by
      have hc₀_G : c₀ = G / Gamma (β + 1) := by
        dsimp [c₀, G]
        rw [← hc₀_eq]
        ring
      have hinv : (m ! : ℝ) / Gamma ((m : ℝ) + β + 1) = G⁻¹ := by
        dsimp [G]
        rw [inv_div]
      rw [hc₀_G, hinv, sqrt_inv]
      have hsq : sqrt G * sqrt G = G := mul_self_sqrt hG_pos.le
      calc (sqrt G)⁻¹ * (G / Gamma (β + 1))
          = (sqrt G)⁻¹ * (sqrt G * sqrt G) / Gamma (β + 1) := by rw [hsq]; ring
        _ = sqrt G / Gamma (β + 1) := by
            rw [inv_mul_cancel_left₀ (sqrt_pos.mpr hG_pos).ne']
    have hG_le : G ≤ ν ^ β := by
      have hwend := Gamma_add_div_factorial_le_rpow hβ m
      have hmnu : (m : ℝ) + β + 1 ≤ ν := by
        dsimp [ν]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact hwend.trans (rpow_le_rpow (by positivity) hmnu hβ)
    have hsqrt_le : sqrt G ≤ ν ^ (β / 2) := by
      calc sqrt G ≤ sqrt (ν ^ β) := sqrt_le_sqrt hG_le
        _ = (ν ^ β) ^ (1 / 2 : ℝ) := sqrt_eq_rpow _
        _ = ν ^ (β * (1 / 2 : ℝ)) := by rw [← rpow_mul hν.le]
        _ = ν ^ (β / 2) := by ring_nf
    rw [hsqrt_G]
    exact div_le_div_of_nonneg_right hsqrt_le hΓβ.le
  rw [laguerreFun_def, Polynomial.unitLaguerrePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (rpow_nonneg ht0.le _), abs_of_pos (exp_pos _)]
  have hexp : exp (-t / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hI0_nn : 0 ≤ besselI 0 (2 * sqrt R) := (besselI_zero_left_pos _).le
  have hpow : ν ^ (β / 2) * t ^ (β / 2) = (t * ν) ^ (β / 2) := by
    rw [mul_comm, ← mul_rpow ht0.le hν.le]
  calc sqrt ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1)) * |(Polynomial.genLaguerre ℝ β m).eval t| *
        t ^ (β / 2) * exp (-t / 2)
      ≤ sqrt ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1)) * (c₀ * besselI 0 (2 * sqrt R)) *
          t ^ (β / 2) * 1 := by gcongr
    _ = (sqrt ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1)) * c₀) * besselI 0 (2 * sqrt R) *
          t ^ (β / 2) := by ring
    _ ≤ (ν ^ (β / 2) / Gamma (β + 1)) * besselI 0 (2 * sqrt R) * t ^ (β / 2) := by gcongr
    _ = (besselI 0 (2 * sqrt R) / Gamma (β + 1)) * (ν ^ (β / 2) * t ^ (β / 2)) := by ring
    _ = (besselI 0 (2 * sqrt R) / Gamma (β + 1)) * (t * ν) ^ (β / 2) := by rw [hpow]

/-! ### 2. Sonine–Pólya Energy Argument and Finite Low-Degree Bounds -/

private lemma exists_abs_laguerreFun_le_of_nat {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    ∃ C > 0, ∀ t ≥ 0, |laguerreFun β m t| ≤ C := by
  have htend : ∀ᶠ t in atTop, |laguerreFun β m t| < 1 := by
    have h := (tendsto_laguerreFun_atTop β m).abs.eventually
      (eventually_lt_nhds (by norm_num : |(0 : ℝ)| < 1))
    simpa using h
  rw [eventually_atTop] at htend
  obtain ⟨T₀, hT₀⟩ := htend
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right T₀ 1)
  have hcont : ContinuousOn (fun t ↦ |laguerreFun β m t|) (Icc 0 T) :=
    continuous_abs.comp_continuousOn ((continuousOn_laguerreFun_Ici hβ m).mono fun t ht ↦ ht.1)
  obtain ⟨tMax, _, htMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT_pos.le⟩ hcont
  refine ⟨max |laguerreFun β m tMax| 1, by positivity, fun t ht ↦ ?_⟩
  rcases le_total t T with htT | htT
  · exact (htMax ⟨ht, htT⟩).trans (le_max_left _ _)
  · exact (hT₀ t ((le_max_left T₀ 1).trans htT)).le.trans (le_max_right _ _)

private lemma exists_abs_laguerreFun_le_of_le_sq {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ {m : ℕ} {t : ℝ}, (m : ℝ) ≤ β ^ 2 → 0 ≤ t → |laguerreFun β m t| ≤ C := by
  let M : ℕ := ⌊β ^ 2⌋₊
  have hex : ∀ m : ℕ, ∃ C > 0, ∀ t ≥ 0, |laguerreFun β m t| ≤ C :=
    fun m ↦ exists_abs_laguerreFun_le_of_nat hβ m
  choose c hc_pos hc_bd using hex
  let C : ℝ := 1 + ∑ m ∈ range (M + 1), c m
  have hsum_nn : 0 ≤ ∑ j ∈ range (M + 1), c j := sum_nonneg fun j _ ↦ (hc_pos j).le
  refine ⟨C, by dsimp [C]; linarith, fun {m} {t} hm ht ↦ ?_⟩
  have hm_le : m ≤ M := Nat.le_floor hm
  have hmem : m ∈ range (M + 1) := mem_range.mpr (Nat.lt_succ_of_le hm_le)
  have hle_sum : c m ≤ ∑ j ∈ range (M + 1), c j :=
    single_le_sum (fun j _ ↦ (hc_pos j).le) hmem
  exact (hc_bd m t ht).trans (hle_sum.trans (by dsimp [C]; linarith))

private lemma exists_abs_laguerreFun_le_of_mid {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ {m : ℕ} {t : ℝ}, β ^ 2 < (m : ℝ) →
      (2 * β ^ 2 + 1) / (4 * (m : ℝ) + 2 * β + 2) ≤ t → t ≤ 2 * (m : ℝ) + β + 1 →
      |laguerreFun β m t| ≤ C := by
  let R : ℝ := 2 * β ^ 2 + 1
  have hR : 0 < R := by positivity
  let C₁ : ℝ := (besselI 0 (2 * sqrt R) / Gamma (β + 1)) * R ^ (β / 2)
  let C₂ : ℝ := (besselI 0 (2 * sqrt R) / Gamma (β + 2)) * R ^ ((β + 1) / 2)
  let C₃ : ℝ := (β / 2 + 1 / 2) * C₁ + (sqrt R / 2) * C₂
  let C : ℝ := sqrt (C₁ ^ 2 + 8 * C₃ ^ 2) + 1
  have hC₁ : 0 ≤ C₁ := by
    have := Gamma_pos_of_pos (by linarith : 0 < β + 1)
    have := besselI_zero_left_pos (2 * sqrt R)
    positivity
  have hC₂ : 0 ≤ C₂ := by
    have := Gamma_pos_of_pos (by linarith : 0 < β + 2)
    have := besselI_zero_left_pos (2 * sqrt R)
    positivity
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨C, by positivity, fun {m} {t} hm_gt htx₀ ht_top ↦ ?_⟩
  have hm1 : 1 ≤ m := by
    by_contra! hm0
    have : m = 0 := Nat.lt_one_iff.mp hm0
    subst this
    rw [Nat.cast_zero] at hm_gt
    nlinarith [sq_nonneg β]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  let ν : ℝ := 4 * ((k + 1 : ℕ) : ℝ) + 2 * β + 2
  let x₀ : ℝ := R / ν
  have hν : 0 < ν := by positivity
  have hx₀ : 0 < x₀ := div_pos hR hν
  have hx₀_lt : x₀ < 1 / 2 := by
    dsimp [x₀, R]
    rw [div_lt_div_iff₀ hν two_pos]
    dsimp [ν]
    push_cast at hm_gt ⊢
    linarith [hm_gt, show 0 ≤ 2 * β by linarith]
  have ht_top' : t ≤ ν / 2 := by
    dsimp [ν]
    push_cast at ht_top ⊢
    linarith [ht_top]
  let D : ℝ → ℝ := fun x ↦ (ν * x - x ^ 2 - β ^ 2) / 4
  have hD_low : ∀ x ∈ Icc x₀ (ν / 2), 1 / 8 ≤ D x := by
    intro x hx
    have hx1 : x₀ ≤ x := hx.1
    have hx2 : ν / 2 ≤ ν - x := by linarith [hx.2]
    have hmul : x₀ * (ν / 2) ≤ x * (ν - x) :=
      mul_le_mul hx1 hx2 (by positivity) (hx₀.le.trans hx1)
    have hx₀ν : x₀ * (ν / 2) = β ^ 2 + 1 / 2 := by
      dsimp [x₀, R]
      field_simp [hν.ne']
    dsimp [D]
    nlinarith
  let P := Polynomial.unitLaguerrePoly β (k + 1)
  let φ' : ℝ → ℝ := fun x ↦
    (β / (2 * x) - 1 / 2) * laguerreFun β (k + 1) x +
      P.derivative.eval x * x ^ (β / 2) * exp (-x / 2)
  let G : ℝ → ℝ := fun x ↦ (laguerreFun β (k + 1) x) ^ 2 + (x * φ' x) ^ 2 / D x
  have hG_deriv : ∀ x ∈ Icc x₀ (ν / 2),
      HasDerivAt G (-((x * φ' x) ^ 2 * (ν - 2 * x) / (4 * (D x) ^ 2))) x := by
    intro x hx
    have hx_pos : 0 < x := hx₀.trans_le hx.1
    have hD_pos : 0 < D x := lt_of_lt_of_le (by norm_num) (hD_low x hx)
    have hu : HasDerivAt (laguerreFun β (k + 1)) (φ' x) x :=
      hasDerivAt_laguerreFun β (k + 1) hx_pos
    have hv : HasDerivAt (fun y ↦ y * φ' y)
        (-((ν / 4 - x / 4 - β ^ 2 / (4 * x)) * laguerreFun β (k + 1) x)) x :=
      (laguerreFun_sturmLiouville_ode β (k + 1) hx_pos).congr_deriv (by dsimp [ν]; push_cast; ring)
    have hD : HasDerivAt D ((ν - 2 * x) / 4) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ ν * y - y ^ 2 - β ^ 2) (ν - 2 * x) x := by
        have hlin : HasDerivAt (fun y : ℝ ↦ ν * y) ν x := by
          simpa using (hasDerivAt_id x).const_mul ν
        have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_id x).fun_pow 2
        exact ((hlin.fun_sub hsq).sub_const _).congr_deriv (by ring)
      exact (h1.div_const 4).congr_deriv (by ring)
    have hG := (hu.fun_pow 2).fun_add ((hv.fun_pow 2).fun_div hD hD_pos.ne')
    refine hG.congr_deriv ?_
    have hDx_eq : ν / 4 - x / 4 - β ^ 2 / (4 * x) = D x / x := by
      dsimp [D]
      field_simp [hx_pos.ne']
    rw [hDx_eq]
    field_simp [hx_pos.ne', hD_pos.ne']
    ring
  have hG_anti : AntitoneOn G (Icc x₀ (ν / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x₀ (ν / 2))
      (fun x hx ↦ (hG_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hG_deriv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ ?_)
    have hx' := interior_subset hx
    have hν2x : 0 ≤ ν - 2 * x := by linarith [hx'.2]
    have hnum : 0 ≤ (x * φ' x) ^ 2 * (ν - 2 * x) := mul_nonneg (sq_nonneg _) hν2x
    have hden : 0 ≤ 4 * (D x) ^ 2 := by positivity
    exact neg_nonpos.mpr (div_nonneg hnum hden)
  have hφ₀ : |laguerreFun β (k + 1) x₀| ≤ C₁ := by
    have h := abs_laguerreFun_le_of_le_div_nu hβ hR (k + 1) hx₀ (by dsimp [x₀, ν]; exact le_rfl)
    have hprod : x₀ * (4 * ((k + 1 : ℕ) : ℝ) + 2 * β + 2) = R := by
      dsimp [x₀, ν]
      field_simp [hν.ne']
    rw [hprod] at h
    exact h
  have hφ'₀ : |x₀ * φ' x₀| ≤ C₃ := by
    let ν' : ℝ := 4 * (k : ℝ) + 2 * (β + 1) + 2
    have hν' : 0 < ν' := by positivity
    have hν'_le : ν' ≤ ν := by
      dsimp [ν', ν]
      push_cast
      linarith
    have hx₀_le' : x₀ ≤ R / ν' := by
      dsimp [x₀]
      exact div_le_div_of_nonneg_left hR.le hν' hν'_le
    have h1 := abs_laguerreFun_le_of_le_div_nu (by linarith : 0 ≤ β + 1) hR k hx₀ hx₀_le'
    have hpow_le : (x₀ * ν') ^ ((β + 1) / 2) ≤ R ^ ((β + 1) / 2) := by
      have hmul_le : x₀ * ν' ≤ R := by
        rw [mul_comm x₀ ν']
        exact (le_div_iff₀' hν').mp hx₀_le'
      exact rpow_le_rpow (by positivity) hmul_le (by positivity)
    have hφk : |laguerreFun (β + 1) k x₀| ≤ C₂ := by
      have hfac_nn : 0 ≤ besselI 0 (2 * sqrt R) / Gamma (β + 2) := by
        have := Gamma_pos_of_pos (by linarith : 0 < β + 2)
        have := besselI_zero_left_pos (2 * sqrt R)
        positivity
      rw [show (β + 1 + 1 : ℝ) = β + 2 by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hpow_le hfac_nn)
    have hderiv_term :
        x₀ * (P.derivative.eval x₀ * x₀ ^ (β / 2) * exp (-x₀ / 2)) =
          -sqrt (((k : ℝ) + 1) * x₀) * laguerreFun (β + 1) k x₀ := by
      have hd : P.derivative.eval x₀ =
          -sqrt ((k : ℝ) + 1) * (Polynomial.unitLaguerrePoly (β + 1) k).eval x₀ := by
        dsimp [P]
        rw [Polynomial.derivative_unitLaguerrePoly_succ, Polynomial.eval_mul,
          Polynomial.eval_neg, Polynomial.eval_C]
      have hxpow : x₀ * x₀ ^ (β / 2) = sqrt x₀ * x₀ ^ ((β + 1) / 2) := by
        nth_rw 1 [← rpow_one x₀]
        rw [sqrt_eq_rpow, ← rpow_add hx₀, ← rpow_add hx₀]
        congr 1
        ring
      have hsqrt_m : sqrt (((k : ℝ) + 1) * x₀) = sqrt ((k : ℝ) + 1) * sqrt x₀ :=
        sqrt_mul (by positivity) x₀
      rw [hd, laguerreFun_def, hsqrt_m]
      calc x₀ * (-sqrt ((k : ℝ) + 1) * (Polynomial.unitLaguerrePoly (β + 1) k).eval x₀ *
            x₀ ^ (β / 2) * exp (-x₀ / 2))
          = -sqrt ((k : ℝ) + 1) * (x₀ * x₀ ^ (β / 2)) *
              (Polynomial.unitLaguerrePoly (β + 1) k).eval x₀ * exp (-x₀ / 2) := by ring
        _ = -sqrt ((k : ℝ) + 1) * (sqrt x₀ * x₀ ^ ((β + 1) / 2)) *
              (Polynomial.unitLaguerrePoly (β + 1) k).eval x₀ * exp (-x₀ / 2) := by rw [hxpow]
        _ = _ := by ring
    have hm_x₀ : ((k : ℝ) + 1) * x₀ ≤ R / 4 := by
      dsimp [x₀, ν]
      rw [mul_div_assoc', div_le_div_iff₀ (by push_cast; positivity) (by norm_num)]
      push_cast
      nlinarith
    have hsqrt_le : sqrt (((k : ℝ) + 1) * x₀) ≤ sqrt R / 2 := by
      have h := sqrt_le_sqrt hm_x₀
      have h4 : sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      rwa [sqrt_div hR.le, h4] at h
    have hsplit : x₀ * φ' x₀ = (β / 2 - x₀ / 2) * laguerreFun β (k + 1) x₀ +
        (-sqrt (((k : ℝ) + 1) * x₀) * laguerreFun (β + 1) k x₀) := by
      rw [← hderiv_term]
      dsimp [φ']
      field_simp [hx₀.ne']
    have hcoeff1 : |β / 2 - x₀ / 2| ≤ β / 2 + 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [hsplit]
    calc |(β / 2 - x₀ / 2) * laguerreFun β (k + 1) x₀ +
            (-sqrt (((k : ℝ) + 1) * x₀) * laguerreFun (β + 1) k x₀)|
        ≤ |β / 2 - x₀ / 2| * |laguerreFun β (k + 1) x₀| +
            sqrt (((k : ℝ) + 1) * x₀) * |laguerreFun (β + 1) k x₀| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sqrt_nonneg _)]
      _ ≤ (β / 2 + 1 / 2) * C₁ + (sqrt R / 2) * C₂ := by gcongr
      _ = C₃ := rfl
  have hhalf : (1 : ℝ) / 2 ≤ ν / 2 := by
    dsimp [ν]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx₀_mem : x₀ ∈ Icc x₀ (ν / 2) := ⟨le_rfl, by linarith [hx₀_lt, hhalf]⟩
  have ht_mem : t ∈ Icc x₀ (ν / 2) := ⟨by dsimp [x₀, R, ν]; exact htx₀, ht_top'⟩
  have hDt_pos : 0 < D t := lt_of_lt_of_le (by norm_num) (hD_low t ht_mem)
  have hDx₀_ge : 1 / 8 ≤ D x₀ := hD_low x₀ hx₀_mem
  have hsq_le : (laguerreFun β (k + 1) t) ^ 2 ≤ C₁ ^ 2 + 8 * C₃ ^ 2 := by
    have h1 : (laguerreFun β (k + 1) t) ^ 2 ≤ G t := by
      dsimp [G]
      linarith [div_nonneg (sq_nonneg (t * φ' t)) hDt_pos.le]
    have h2 : G t ≤ G x₀ := hG_anti hx₀_mem ht_mem ht_mem.1
    have hG0 : G x₀ ≤ C₁ ^ 2 + 8 * C₃ ^ 2 := by
      dsimp [G]
      have hsq1 : (laguerreFun β (k + 1) x₀) ^ 2 ≤ C₁ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hφ₀ 2
      have hsq2 : (x₀ * φ' x₀) ^ 2 / D x₀ ≤ 8 * C₃ ^ 2 := by
        have hnum : (x₀ * φ' x₀) ^ 2 ≤ C₃ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hφ'₀ 2
        calc (x₀ * φ' x₀) ^ 2 / D x₀
            ≤ C₃ ^ 2 / (1 / 8 : ℝ) := div_le_div₀ (sq_nonneg _) hnum (by norm_num) hDx₀_ge
          _ = 8 * C₃ ^ 2 := by ring
      linarith
    exact (h1.trans h2).trans hG0
  rw [← sqrt_sq_eq_abs]
  exact (sqrt_le_sqrt hsq_le).trans (by dsimp [C]; linarith)

/-! ### 3. Full Muckenhoupt Pointwise Estimate and Sharpness Results -/

/-- **Muckenhoupt's uniform pointwise estimate** for normalized Laguerre functions (`0 ≤ β`):
there exists `C > 0` depending only on `β` such that for all `m : ℕ` and `t > 0`, letting
`ν = 4 * m + 2 * β + 2`,
1. `|φ_m^{(β)}(t)| ≤ C * (t * ν) ^ (β / 2)` for `0 < t ≤ 1 / ν`, and
2. `|φ_m^{(β)}(t)| ≤ C` for all `t > 0`. -/
theorem exists_muckenhoupt_laguerreFun_bounds {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ (m : ℕ) {t : ℝ}, 0 < t →
      (t ≤ 1 / (4 * (m : ℝ) + 2 * β + 2) →
        |laguerreFun β m t| ≤ C * (t * (4 * (m : ℝ) + 2 * β + 2)) ^ (β / 2)) ∧
      |laguerreFun β m t| ≤ C := by
  let C_small : ℝ := besselI 0 2 / Gamma (β + 1)
  have hC_small : 0 < C_small := by
    have := Gamma_pos_of_pos (by linarith : 0 < β + 1)
    have := besselI_zero_left_pos 2
    positivity
  let R : ℝ := 2 * β ^ 2 + 1
  have hR : 0 < R := by positivity
  let C_x0 : ℝ := (besselI 0 (2 * sqrt R) / Gamma (β + 1)) * R ^ (β / 2)
  have hC_x0 : 0 < C_x0 := by
    have := Gamma_pos_of_pos (by linarith : 0 < β + 1)
    have := besselI_zero_left_pos (2 * sqrt R)
    positivity
  obtain ⟨C_fin, hC_fin, hbd_fin⟩ := exists_abs_laguerreFun_le_of_le_sq hβ
  obtain ⟨C_mid, hC_mid, hbd_mid⟩ := exists_abs_laguerreFun_le_of_mid hβ
  obtain ⟨C_large, hC_large, hbd_large⟩ := exists_abs_laguerreFun_le_of_large hβ
  let C : ℝ := max C_small (max C_fin (max C_x0 (max C_mid C_large)))
  have hC_pos : 0 < C := lt_of_lt_of_le hC_small (le_max_left _ _)
  refine ⟨C, hC_pos, fun m t ht0 ↦ ⟨fun ht1 ↦ ?_, ?_⟩⟩
  · have h := abs_laguerreFun_le_of_le_div_nu hβ zero_lt_one m ht0 ht1
    have hC1 : C_small ≤ C := le_max_left _ _
    have hsm : besselI 0 (2 * sqrt 1) / Gamma (β + 1) = C_small := by
      simp [C_small]
    rw [hsm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC1 (rpow_nonneg (by positivity) _))
  · by_cases hm_sq : (m : ℝ) ≤ β ^ 2
    · exact (hbd_fin hm_sq ht0.le).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · push Not at hm_sq
      have hm1 : 1 ≤ m := by
        by_contra! hm0
        have : m = 0 := Nat.lt_one_iff.mp hm0
        subst this
        rw [Nat.cast_zero] at hm_sq
        nlinarith [sq_nonneg β]
      let ν : ℝ := 4 * (m : ℝ) + 2 * β + 2
      have hν : 0 < ν := by positivity
      rcases le_total t (R / ν) with htx₀ | htx₀
      · have h := abs_laguerreFun_le_of_le_div_nu hβ hR m ht0 htx₀
        have hmul_le : t * ν ≤ R := by
          rw [mul_comm t ν]
          exact (le_div_iff₀' hν).mp htx₀
        have htν : (t * ν) ^ (β / 2) ≤ R ^ (β / 2) :=
          rpow_le_rpow (by positivity) hmul_le (by positivity)
        have hfac : 0 ≤ besselI 0 (2 * sqrt R) / Gamma (β + 1) := by
          have := Gamma_pos_of_pos (by linarith : 0 < β + 1)
          have := besselI_zero_left_pos (2 * sqrt R)
          positivity
        have hCx : C_x0 ≤ C :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact h.trans ((mul_le_mul_of_nonneg_left htν hfac).trans hCx)
      · rcases le_total t (2 * (m : ℝ) + β + 1) with ht_mid | ht_big
        · have hCm : C_mid ≤ C :=
            (le_max_left _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))
          exact (hbd_mid hm_sq htx₀ ht_mid).trans hCm
        · have hCl : C_large ≤ C :=
            (le_max_right _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))
          exact (hbd_large hm1 ht_big).trans hCl

/-- Uniform global Muckenhoupt bound `∃ C > 0, ∀ m t, 0 < t → |φ_m^{(β)}(t)| ≤ C` for `0 ≤ β`. -/
theorem exists_abs_laguerreFun_le {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ (m : ℕ) {t : ℝ}, 0 < t → |laguerreFun β m t| ≤ C :=
  let ⟨C, hC, hbd⟩ := exists_muckenhoupt_laguerreFun_bounds hβ
  ⟨C, hC, fun m {_} ht ↦ (hbd m ht).2⟩

/-- Small-argument Muckenhoupt corollary with explicit constant `I_0(2) / Γ(β + 1)`:
for `0 < t ≤ 1 / (4 * m + 2 * β + 2)`,
`|φ_m^{(β)}(t)| ≤ (I_0(2) / Γ(β + 1)) * (t * (4 * m + 2 * β + 2)) ^ (β / 2)`. -/
theorem abs_laguerreFun_le_of_le_inv_nu {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / (4 * (m : ℝ) + 2 * β + 2)) :
    |laguerreFun β m t| ≤
      (besselI 0 2 / Gamma (β + 1)) * (t * (4 * (m : ℝ) + 2 * β + 2)) ^ (β / 2) := by
  simpa using abs_laguerreFun_le_of_le_div_nu hβ zero_lt_one m ht0 ht1

/-- Base case `m = 0, β = 0`: `|φ_0^{(0)}(t)| ≤ 1` for `t ≥ 0`. -/
theorem abs_laguerreFun_zero_zero {t : ℝ} (ht : 0 ≤ t) :
    |laguerreFun 0 0 t| ≤ 1 := by
  rw [laguerreFun_def, Polynomial.unitLaguerrePoly_zero]
  simp only [Polynomial.eval_C, zero_add, Gamma_one, div_one, sqrt_one, zero_div, rpow_zero,
    mul_one, one_mul, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (by linarith)

/-- Sharpness of `0 ≤ β`: for `β = -1 / 2`, `laguerreFun (-1 / 2) 0 t` is unbounded
as `t → 0⁺`. -/
theorem not_bddAbove_abs_laguerreFun_neg_half :
    ¬ ∃ C : ℝ, ∀ {t : ℝ}, 0 < t → |laguerreFun (-1 / 2) 0 t| ≤ C := by
  rintro ⟨C, hC⟩
  have hΓ : 0 < Gamma (1 / 2 : ℝ) := Gamma_pos_of_pos (by norm_num)
  let c₀ : ℝ := sqrt (1 / Gamma (1 / 2 : ℝ)) * exp (-1 / 2)
  have hc₀ : 0 < c₀ := by positivity
  let M : ℝ := max C 1
  have hM : 0 < M := by positivity
  let u : ℝ := c₀ / (2 * M)
  have hu : 0 < u := by positivity
  let t : ℝ := min (1 : ℝ) (u ^ 4)
  have ht0 : 0 < t := lt_min one_pos (pow_pos hu 4)
  have ht1 : t ≤ 1 := min_le_left 1 (u ^ 4)
  have htu : t ≤ u ^ 4 := min_le_right 1 (u ^ 4)
  have hval : laguerreFun (-1 / 2) 0 t =
      sqrt (1 / Gamma (1 / 2 : ℝ)) * t ^ (-(1 / 4 : ℝ)) * exp (-t / 2) := by
    rw [laguerreFun_def, Polynomial.unitLaguerrePoly_zero, Polynomial.eval_C]
    norm_num
  have hexp : exp (-1 / 2) ≤ exp (-t / 2) := exp_le_exp.mpr (by linarith)
  have hrpow : u⁻¹ ≤ t ^ (-(1 / 4 : ℝ)) := by
    have hpow : t ^ (1 / 4 : ℝ) ≤ u := by
      calc t ^ (1 / 4 : ℝ) ≤ (u ^ 4) ^ (1 / 4 : ℝ) :=
            rpow_le_rpow ht0.le htu (by norm_num)
        _ = u := by
            rw [← rpow_natCast u 4, ← rpow_mul hu.le]
            norm_num
    rw [rpow_neg ht0.le]
    exact (inv_anti₀ (rpow_pos_of_pos ht0 _) hpow)
  have hlower : 2 * M ≤ |laguerreFun (-1 / 2) 0 t| := by
    rw [hval, abs_of_pos (by positivity)]
    calc 2 * M = c₀ * u⁻¹ := by dsimp [u]; field_simp [hc₀.ne', hM.ne']
      _ = sqrt (1 / Gamma (1 / 2 : ℝ)) * u⁻¹ * exp (-1 / 2) := by dsimp [c₀]; ring
      _ ≤ sqrt (1 / Gamma (1 / 2 : ℝ)) * t ^ (-(1 / 4 : ℝ)) * exp (-t / 2) := by gcongr
  have hbad := hC ht0
  linarith [le_max_left C 1]

/-- Sharpness of the damping weight `√w(t)`: unweighted `unitLaguerrePoly 0 1` is
unbounded on `(0, ∞)`. -/
theorem not_bddAbove_abs_eval_unitLaguerrePoly :
    ¬ ∃ C : ℝ, ∀ {t : ℝ}, 0 < t → |(Polynomial.unitLaguerrePoly 0 1).eval t| ≤ C := by
  rintro ⟨C, hC⟩
  let t : ℝ := |C| + 2
  have ht0 : 0 < t := by positivity
  have heval : (Polynomial.unitLaguerrePoly 0 1).eval t = 1 - t := by
    rw [Polynomial.unitLaguerrePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.genLaguerre_one]
    norm_num
  have hbad := hC ht0
  rw [heval] at hbad
  have h1 : |1 - t| = |C| + 1 := by
    dsimp [t]
    rw [show 1 - (|C| + 2) = -(|C| + 1) by ring, abs_neg, abs_of_pos (by positivity)]
  linarith [le_abs_self C]

end Real
