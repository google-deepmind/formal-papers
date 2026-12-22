module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The Standard Function Scale, Singularity Transfer, and Tree Asymptotics

This module establishes the standard binomial function scale and the algebraic and polar
singularity transfer laws that convert local singular expansions of generating functions into
asymptotic equivalences for their coefficients, together with classical combinatorial applications:

1. **Generalized multichoose coefficients and Taylor series**: complementing Mathlib's binomial
   bridge `Ring.multichoose_eq`, the rising-factorial product formula for `Ring.multichoose` over
   characteristic-zero fields (`Ring.multichoose_eq_prod_range_div_factorial`) and the
   open-unit-disc Taylor expansion of `z ↦ 1 / (1 - z) ^ α` over `ℂ` and `ℝ`
   (`Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose`,
   `Real.hasFPowerSeriesOnBall_one_div_one_sub_rpow_multichoose`).
2. **Standard function scale**: Euler's Gauss-product limit yields
   `Ring.multichoose α n ~ n ^ (α - 1) / Γ(α)` as `n → ∞` for every scalar `α ∉ -ℕ` over `ℂ` and `ℝ`
   (`Complex.isEquivalent_multichoose`, `Real.isEquivalent_multichoose`).
3. **Algebraic and polar singularity transfer**: transfer of a dominant algebraic-logarithmic free
   term `c * Ring.multichoose α n * (ρ ^ n)⁻¹` modulo a subleading `o(n ^ (α - 1) * (ρ ^ n)⁻¹)`
   remainder or modulo coefficients of a formal power series `h` lying on a strictly larger open
   disc `R > ‖ρ‖`, together with order-`(m + 1)` polar specialization over `ℂ` and `ℝ`.
4. **Central binomial, Catalan, and Cayley tree asymptotics**: exact `4 ^ n * multichoose (1/2) n`
   representation and `4 ^ n / √(π n)` / `4 ^ n / (√π n ^ (3/2))` asymptotics for central binomial
   coefficients and Catalan numbers, and Stirling-derived singular-inversion asymptotics
   `[X^n] T_tree(X) ~ e ^ n / (√(2π) n ^ (3/2))` for Cayley's rooted labeled tree generating series.

## Main declarations

- `Ring.multichoose_eq_prod_range_div_factorial`,
  `Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose`,
  `Real.hasFPowerSeriesOnBall_one_div_one_sub_rpow_multichoose`.
- `Complex.isEquivalent_multichoose`, `Real.isEquivalent_multichoose`: standard function scale for
  binomial powers over `ℂ` and `ℝ`.
- `Complex.isEquivalent_of_eq_multichoose_mul_inv_pow_add_isLittleO`,
  `Real.isEquivalent_of_eq_multichoose_mul_inv_pow_add_isLittleO`,
  `PowerSeries.isLittleO_coeff_cpow_mul_inv_pow`,
  `PowerSeries.isLittleO_coeff_rpow_mul_inv_pow`,
  `PowerSeries.isEquivalent_of_eq_multichoose_mul_inv_pow_add_coeff_complex`,
  `PowerSeries.isEquivalent_of_eq_multichoose_mul_inv_pow_add_coeff_real`,
  `PowerSeries.isEquivalent_of_eq_choose_mul_inv_pow_add_coeff_complex`,
  `PowerSeries.isEquivalent_of_eq_choose_mul_inv_pow_add_coeff_real`,
  `PowerSeries.exists_singularity_transfer_witness_real`: algebraic and polar singularity transfer
  and non-vacuity witness.
- `Nat.cast_centralBinom_eq_four_pow_mul_multichoose`,
  `Nat.cast_two_mul_choose_eq_four_pow_mul_multichoose`,
  `Nat.isEquivalent_centralBinom`, `Nat.isEquivalent_two_mul_choose`,
  `Nat.isEquivalent_catalan`: central binomial and Catalan number asymptotics.
- `PowerSeries.isEquivalent_coeff_rootedTreeSeries_real`: Cayley rooted labeled tree generating
  series coefficient asymptotics.

## References

* Bernhard Gittenberger, Zbigniew Gołębiewski, *On the number of lambda terms with prescribed
  size of their De Bruijn representation*, arXiv:1509.06139 (2015) (source licensed under CC BY
  4.0).
-/

public section

open Filter Asymptotics
open scoped Nat Topology Asymptotics PowerSeries

/-! ### Generalized multichoose coefficients and binomial Taylor series -/

private theorem ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (n : ℕ) (r : R) :
    (ascPochhammer R n).eval r = ∏ j ∈ Finset.range n, (r + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

namespace Ring

/-- Over a field of characteristic zero, the generalized multichoose coefficient
`Ring.multichoose α n` equals the rising-factorial quotient `(∏_{j=0}^{n-1} (α + j)) / n!`. -/
theorem multichoose_eq_prod_range_div_factorial {K : Type*} [Field K] [CharZero K]
    (α : K) (n : ℕ) :
    Ring.multichoose α n = (∏ j ∈ Finset.range n, (α + (j : K))) / (n ! : K) := by
  have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [eq_div_iff hfac, mul_comm, ← nsmul_eq_mul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_eval_eq_prod_range]

end Ring

private theorem multichoose_nat_add_one {K : Type*} [Field K] [CharZero K] (m n : ℕ) :
    Ring.multichoose ((m : K) + 1) n = ((n + m).choose m : K) := by
  rw [Ring.multichoose_eq, add_right_comm, add_sub_cancel_right, ← Nat.cast_add,
    Ring.choose_natCast, add_comm m n, Nat.choose_symm_add]

namespace Complex

/-- On the complex open unit disc `‖z‖ < 1`, the binomial power `z ↦ 1 / (1 - z) ^ α` has formal
Taylor series at `0` with `n`-th scalar coefficient `Ring.multichoose α n`. -/
theorem hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose (α : ℂ) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ 1 / (1 - z) ^ α)
      (.ofScalars ℂ fun n ↦ Ring.multichoose α n) 0 1 := by
  simpa only [Ring.multichoose_eq] using one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α

/-! ### Standard function scale and subleading singularity transfer over `ℂ` -/

/-- **Standard function scale for complex binomial powers.** For every `α : ℂ` outside the
nonpositive integers (`∀ k : ℕ, α ≠ -k`), the generalized multichoose sequence satisfies
`Ring.multichoose α n ~ n ^ (α - 1) / Γ(α)` as `n → ∞`. -/
theorem isEquivalent_multichoose {α : ℂ} (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) :
    (fun n : ℕ ↦ Ring.multichoose α n) ~[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ (α - 1) / Complex.Gamma α) := by
  apply isEquivalent_of_tendsto_one
  have hΓ : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℂ) / (α + n)) atTop (𝓝 1) := by
    simpa only [add_comm α] using tendsto_natCast_div_add_atTop α
  have h1 : Tendsto (fun n : ℕ ↦ Complex.Gamma α / Complex.GammaSeq α n) atTop (𝓝 1) := by
    have hdiv := (tendsto_const_nhds (x := Complex.Gamma α)).div
      (Complex.GammaSeq_tendsto_Gamma α) hΓ
    rwa [div_self hΓ] at hdiv
  have hlim : Tendsto (fun n : ℕ ↦ Complex.Gamma α / Complex.GammaSeq α n * ((n : ℂ) / (α + n)))
      atTop (𝓝 1) := by
    simpa only [mul_one] using h1.mul hratio
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hprod_ne : (∏ j ∈ Finset.range n, (α + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ fun hj ↦ hα j (eq_neg_of_add_eq_zero_left hj)
  have hαn_ne : α + (n : ℂ) ≠ 0 := fun h ↦ hα n (eq_neg_of_add_eq_zero_left h)
  have hcpow : (n : ℂ) ^ α = (n : ℂ) ^ (α - 1) * n := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring, Complex.cpow_add _ _ hn_ne, Complex.cpow_one]
  have hcpow_ne : (n : ℂ) ^ (α - 1) ≠ 0 := by
    intro h0
    rw [Complex.cpow_eq_zero_iff] at h0
    exact hn_ne h0.1
  rw [Pi.div_apply, Complex.GammaSeq, Finset.prod_range_succ,
    Ring.multichoose_eq_prod_range_div_factorial, hcpow]
  field_simp

/-- **Complex algebraic singularity transfer (subleading remainder form).** If `c ≠ 0`, `ρ ≠ 0`,
`α : ℂ` avoids nonpositive integers (`∀ k : ℕ, α ≠ -k`), `a n = c * multichoose α n * (ρ ^ n)⁻¹ +
r n` for all `n : ℕ`, and `r =o[atTop] (n ↦ n ^ (α - 1) * (ρ ^ n)⁻¹)`, then
`a ~[atTop] (n ↦ c / Γ(α) * n ^ (α - 1) * (ρ ^ n)⁻¹)`. -/
theorem isEquivalent_of_eq_multichoose_mul_inv_pow_add_isLittleO
    {a r : ℕ → ℂ} {c ρ α : ℂ} (hc : c ≠ 0) (hρ : ρ ≠ 0) (hα : ∀ k : ℕ, α ≠ -(k : ℂ))
    (ha : ∀ n : ℕ, a n = c * Ring.multichoose α n * (ρ ^ n)⁻¹ + r n)
    (hr : r =o[atTop] (fun n : ℕ ↦ (n : ℂ) ^ (α - 1) * (ρ ^ n)⁻¹)) :
    a ~[atTop] (fun n : ℕ ↦ c / Complex.Gamma α * (n : ℂ) ^ (α - 1) * (ρ ^ n)⁻¹) := by
  apply isEquivalent_of_tendsto_one
  have hΓ : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
  have hcΓ : c / Complex.Gamma α ≠ 0 := div_ne_zero hc hΓ
  have hev_mc : ∀ᶠ n : ℕ in atTop, (n : ℂ) ^ (α - 1) / Complex.Gamma α ≠ 0 := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hcpow_ne : (n : ℂ) ^ (α - 1) ≠ 0 := by
      intro h0
      rw [Complex.cpow_eq_zero_iff] at h0
      exact hn_ne h0.1
    exact div_ne_zero hcpow_ne hΓ
  have hmc_lim : Tendsto
      (fun n : ℕ ↦ Ring.multichoose α n / ((n : ℂ) ^ (α - 1) / Complex.Gamma α)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hev_mc).mp (Complex.isEquivalent_multichoose hα)
  have hr' : r =o[atTop] (fun n : ℕ ↦ c / Complex.Gamma α * (n : ℂ) ^ (α - 1) * (ρ ^ n)⁻¹) := by
    refine ((isLittleO_const_smul_right hcΓ).mpr hr).congr_right fun n ↦ ?_
    simp only [smul_eq_mul, mul_assoc]
  have hsum : Tendsto
      (fun n : ℕ ↦ Ring.multichoose α n / ((n : ℂ) ^ (α - 1) / Complex.Gamma α) +
        r n / (c / Complex.Gamma α * (n : ℂ) ^ (α - 1) * (ρ ^ n)⁻¹)) atTop (𝓝 1) := by
    simpa only [add_zero] using hmc_lim.add hr'.tendsto_div_nhds_zero
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcpow_ne : (n : ℂ) ^ (α - 1) ≠ 0 := by
    intro h0
    rw [Complex.cpow_eq_zero_iff] at h0
    exact hn_ne h0.1
  have hρ_pow : (ρ ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hρ)
  rw [Pi.div_apply, ha n, add_div]
  congr 1
  field_simp

end Complex

namespace Real

/-- On the real open unit interval `|x| < 1`, the binomial power `x ↦ 1 / (1 - x) ^ α` has formal
Taylor series at `0` with `n`-th scalar coefficient `Ring.multichoose α n`. -/
theorem hasFPowerSeriesOnBall_one_div_one_sub_rpow_multichoose (α : ℝ) :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ 1 / (1 - x) ^ α)
      (.ofScalars ℝ fun n ↦ Ring.multichoose α n) 0 1 := by
  simpa only [Ring.multichoose_eq] using one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero α

/-! ### Standard function scale and subleading singularity transfer over `ℝ` -/

/-- **Standard function scale for real binomial powers.** For every `α : ℝ` outside the
nonpositive integers (`∀ k : ℕ, α ≠ -k`), the generalized multichoose sequence satisfies
`Ring.multichoose α n ~ n ^ (α - 1) / Γ(α)` as `n → ∞`. -/
theorem isEquivalent_multichoose {α : ℝ} (hα : ∀ k : ℕ, α ≠ -(k : ℝ)) :
    (fun n : ℕ ↦ Ring.multichoose α n) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) / Real.Gamma α) := by
  apply isEquivalent_of_tendsto_one
  have hΓ : Real.Gamma α ≠ 0 := Real.Gamma_ne_zero hα
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / (α + n)) atTop (𝓝 1) := by
    simpa only [add_comm α] using tendsto_natCast_div_add_atTop α
  have h1 : Tendsto (fun n : ℕ ↦ Real.Gamma α / Real.GammaSeq α n) atTop (𝓝 1) := by
    have hdiv := (tendsto_const_nhds (x := Real.Gamma α)).div
      (Real.GammaSeq_tendsto_Gamma α) hΓ
    rwa [div_self hΓ] at hdiv
  have hlim : Tendsto (fun n : ℕ ↦ Real.Gamma α / Real.GammaSeq α n * ((n : ℝ) / (α + n)))
      atTop (𝓝 1) := by
    simpa only [mul_one] using h1.mul hratio
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hprod_ne : (∏ j ∈ Finset.range n, (α + (j : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ fun hj ↦ hα j (eq_neg_of_add_eq_zero_left hj)
  have hαn_ne : α + (n : ℝ) ≠ 0 := fun h ↦ hα n (eq_neg_of_add_eq_zero_left h)
  have hrpow : (n : ℝ) ^ α = (n : ℝ) ^ (α - 1) * n := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add_one hn_ne]
  have hrpow_ne : (n : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [Pi.div_apply, Real.GammaSeq, Finset.prod_range_succ,
    Ring.multichoose_eq_prod_range_div_factorial, hrpow]
  field_simp

/-- **Real algebraic singularity transfer (subleading remainder form).** If `c ≠ 0`, `ρ ≠ 0`,
`α : ℝ` avoids nonpositive integers (`∀ k : ℕ, α ≠ -k`), `a n = c * multichoose α n * (ρ ^ n)⁻¹ +
r n` for all `n : ℕ`, and `r =o[atTop] (n ↦ n ^ (α - 1) * (ρ ^ n)⁻¹)`, then
`a ~[atTop] (n ↦ c / Γ(α) * n ^ (α - 1) * (ρ ^ n)⁻¹)`. -/
theorem isEquivalent_of_eq_multichoose_mul_inv_pow_add_isLittleO
    {a r : ℕ → ℝ} {c ρ α : ℝ} (hc : c ≠ 0) (hρ : ρ ≠ 0) (hα : ∀ k : ℕ, α ≠ -(k : ℝ))
    (ha : ∀ n : ℕ, a n = c * Ring.multichoose α n * (ρ ^ n)⁻¹ + r n)
    (hr : r =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * (ρ ^ n)⁻¹)) :
    a ~[atTop] (fun n : ℕ ↦ c / Real.Gamma α * (n : ℝ) ^ (α - 1) * (ρ ^ n)⁻¹) := by
  apply isEquivalent_of_tendsto_one
  have hΓ : Real.Gamma α ≠ 0 := Real.Gamma_ne_zero hα
  have hcΓ : c / Real.Gamma α ≠ 0 := div_ne_zero hc hΓ
  have hev_mc : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (α - 1) / Real.Gamma α ≠ 0 := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact div_ne_zero (Real.rpow_pos_of_pos hn_pos _).ne' hΓ
  have hmc_lim : Tendsto
      (fun n : ℕ ↦ Ring.multichoose α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hev_mc).mp (Real.isEquivalent_multichoose hα)
  have hr' : r =o[atTop] (fun n : ℕ ↦ c / Real.Gamma α * (n : ℝ) ^ (α - 1) * (ρ ^ n)⁻¹) := by
    refine ((isLittleO_const_smul_right hcΓ).mpr hr).congr_right fun n ↦ ?_
    simp only [smul_eq_mul, mul_assoc]
  have hsum : Tendsto
      (fun n : ℕ ↦ Ring.multichoose α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α) +
        r n / (c / Real.Gamma α * (n : ℝ) ^ (α - 1) * (ρ ^ n)⁻¹)) atTop (𝓝 1) := by
    simpa only [add_zero] using hmc_lim.add hr'.tendsto_div_nhds_zero
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hrpow_ne : (n : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hρ_pow : (ρ ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hρ)
  rw [Pi.div_apply, ha n, add_div]
  congr 1
  field_simp

end Real

/-! ### Larger-disc analytic remainder transfer and dominant pole specialization -/

private theorem tendsto_rpow_mul_pow_of_lt_one (s : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * q ^ n) atTop (𝓝 0) := by
  rcases hq0.eq_or_lt with rfl | hq
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [zero_pow hn]
  · have hb : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq1)
    have hexp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (-Real.log q) hb).comp
      tendsto_natCast_atTop_atTop
    refine hexp.congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply, neg_neg]
    rw [show Real.log q * (n : ℝ) = (n : ℝ) * Real.log q by ring,
      Real.exp_natCast_mul, Real.exp_log hq]

namespace PowerSeries

private theorem norm_coeff_mul_rpow_mul_norm_pow_tendsto_zero {K : Type*} [NormedField K]
    {h : K⟦X⟧} {R : ℝ} {ρ : K} (hρ : ρ ≠ 0) (hh : h.OnOpenDisc R) (hR : ‖ρ‖ < R) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ ‖coeff n h‖ * ((n : ℝ) ^ s * ‖ρ‖ ^ n)) atTop (𝓝 0) := by
  obtain ⟨R₁, hρR₁, hR₁⟩ := exists_between hR
  have hR₁_pos : 0 < R₁ := (norm_pos_iff.mpr hρ).trans hρR₁
  have hrest : Tendsto (fun n : ℕ ↦ ‖coeff n h‖ * R₁ ^ n) atTop (𝓝 0) :=
    (isRestricted_iff' R₁ h).mp ((onOpenDisc_iff.mp hh) R₁ hR₁_pos hR₁)
  have hev : ∀ᶠ n : ℕ in atTop, ‖coeff n h‖ * R₁ ^ n ≤ 1 := by
    filter_upwards [hrest.eventually (gt_mem_nhds zero_lt_one)] with n hn using hn.le
  set q : ℝ := ‖ρ‖ / R₁
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hR₁_pos).mpr hρR₁
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_
    (tendsto_rpow_mul_pow_of_lt_one s hq0 hq1)
  · exact mul_nonneg (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s) (pow_nonneg (norm_nonneg ρ) n))
  · filter_upwards [hev] with n hn1
    have hcoeff : ‖coeff n h‖ ≤ (R₁ ^ n)⁻¹ := by
      have hdiv := (le_div_iff₀ (pow_pos hR₁_pos n)).mpr hn1
      rwa [one_div] at hdiv
    calc
      ‖coeff n h‖ * ((n : ℝ) ^ s * ‖ρ‖ ^ n)
        ≤ (R₁ ^ n)⁻¹ * ((n : ℝ) ^ s * ‖ρ‖ ^ n) := by gcongr
      _ = (n : ℝ) ^ s * q ^ n := by rw [div_pow, inv_eq_one_div]; ring

/-- If a complex formal power series `h : ℂ⟦X⟧` lies on the open disc of radius `R > ‖ρ‖` around
`0` with `ρ ≠ 0`, then for every complex exponent `β : ℂ` its coefficients satisfy
`coeff n h = o(n ^ β * (ρ ^ n)⁻¹)` as `n → ∞`. -/
theorem isLittleO_coeff_cpow_mul_inv_pow {h : ℂ⟦X⟧} {R : ℝ} {ρ : ℂ}
    (hρ : ρ ≠ 0) (hh : h.OnOpenDisc R) (hR : ‖ρ‖ < R) (β : ℂ) :
    (fun n : ℕ ↦ coeff n h) =o[atTop] (fun n : ℕ ↦ (n : ℂ) ^ β * (ρ ^ n)⁻¹) := by
  rw [isLittleO_iff_tendsto']
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine (norm_coeff_mul_rpow_mul_norm_pow_tendsto_zero hρ hh hR (-β.re)).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hnorm_cpow : ‖(n : ℂ) ^ β‖ = (n : ℝ) ^ β.re := by
      simpa only [Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hn_pos β
    rw [norm_div, norm_mul, norm_inv, norm_pow, hnorm_cpow,
      div_eq_mul_inv, mul_inv, inv_inv, Real.rpow_neg hn_pos.le]
  · filter_upwards [eventually_ne_atTop 0] with n hn0 hzero
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hcpow_ne : (n : ℂ) ^ β ≠ 0 := by
      intro h0
      rw [Complex.cpow_eq_zero_iff] at h0
      exact hn_ne h0.1
    exact (mul_ne_zero hcpow_ne (inv_ne_zero (pow_ne_zero n hρ)) hzero).elim

/-- If a real formal power series `h : ℝ⟦X⟧` lies on the open disc of radius `R > ‖ρ‖` around `0`
with `ρ ≠ 0`, then for every real exponent `β : ℝ` its coefficients satisfy
`coeff n h = o(n ^ β * (ρ ^ n)⁻¹)` as `n → ∞`. -/
theorem isLittleO_coeff_rpow_mul_inv_pow {h : ℝ⟦X⟧} {R ρ : ℝ}
    (hρ : ρ ≠ 0) (hh : h.OnOpenDisc R) (hR : ‖ρ‖ < R) (β : ℝ) :
    (fun n : ℕ ↦ coeff n h) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ β * (ρ ^ n)⁻¹) := by
  rw [isLittleO_iff_tendsto']
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine (norm_coeff_mul_rpow_mul_norm_pow_tendsto_zero hρ hh hR (-β)).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [norm_div, norm_mul, norm_inv, norm_pow,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hn_pos β).le,
      div_eq_mul_inv, mul_inv, inv_inv, Real.rpow_neg hn_pos.le]
  · filter_upwards [eventually_ne_atTop 0] with n hn0 hzero
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    exact (mul_ne_zero (Real.rpow_pos_of_pos hn_pos β).ne'
      (inv_ne_zero (pow_ne_zero n hρ)) hzero).elim

/-- **Complex larger-disc analytic remainder singularity transfer.** If `c ≠ 0`, `ρ ≠ 0`,
`α : ℂ` avoids nonpositive integers, `h : ℂ⟦X⟧` lies on the open disc of radius `R > ‖ρ‖`, and
`a n = c * multichoose α n * (ρ ^ n)⁻¹ + coeff n h` for all `n : ℕ`, then
`coeff n h = o(n ^ (α - 1) * (ρ ^ n)⁻¹)` and
`a ~[atTop] (n ↦ c / Γ(α) * n ^ (α - 1) * (ρ ^ n)⁻¹)`. -/
theorem isEquivalent_of_eq_multichoose_mul_inv_pow_add_coeff_complex
    {a : ℕ → ℂ} {h : ℂ⟦X⟧} {R : ℝ} {c ρ α : ℂ} (hc : c ≠ 0) (hρ : ρ ≠ 0)
    (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) (hh : h.OnOpenDisc R) (hR : ‖ρ‖ < R)
    (ha : ∀ n : ℕ, a n = c * Ring.multichoose α n * (ρ ^ n)⁻¹ + coeff n h) :
    ((fun n : ℕ ↦ coeff n h) =o[atTop] (fun n : ℕ ↦ (n : ℂ) ^ (α - 1) * (ρ ^ n)⁻¹)) ∧
      (a ~[atTop] (fun n : ℕ ↦ c / Complex.Gamma α * (n : ℂ) ^ (α - 1) * (ρ ^ n)⁻¹)) := by
  have ho := isLittleO_coeff_cpow_mul_inv_pow hρ hh hR (α - 1)
  exact ⟨ho, Complex.isEquivalent_of_eq_multichoose_mul_inv_pow_add_isLittleO hc hρ hα ha ho⟩

/-- **Real larger-disc analytic remainder singularity transfer.** If `c ≠ 0`, `ρ ≠ 0`,
`α : ℝ` avoids nonpositive integers, `h : ℝ⟦X⟧` lies on the open disc of radius `R > ‖ρ‖`, and
`a n = c * multichoose α n * (ρ ^ n)⁻¹ + coeff n h` for all `n : ℕ`, then
`coeff n h = o(n ^ (α - 1) * (ρ ^ n)⁻¹)` and
`a ~[atTop] (n ↦ c / Γ(α) * n ^ (α - 1) * (ρ ^ n)⁻¹)`. -/
theorem isEquivalent_of_eq_multichoose_mul_inv_pow_add_coeff_real
    {a : ℕ → ℝ} {h : ℝ⟦X⟧} {R c ρ α : ℝ} (hc : c ≠ 0) (hρ : ρ ≠ 0)
    (hα : ∀ k : ℕ, α ≠ -(k : ℝ)) (hh : h.OnOpenDisc R) (hR : ‖ρ‖ < R)
    (ha : ∀ n : ℕ, a n = c * Ring.multichoose α n * (ρ ^ n)⁻¹ + coeff n h) :
    ((fun n : ℕ ↦ coeff n h) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * (ρ ^ n)⁻¹)) ∧
      (a ~[atTop] (fun n : ℕ ↦ c / Real.Gamma α * (n : ℝ) ^ (α - 1) * (ρ ^ n)⁻¹)) := by
  have ho := isLittleO_coeff_rpow_mul_inv_pow hρ hh hR (α - 1)
  exact ⟨ho, Real.isEquivalent_of_eq_multichoose_mul_inv_pow_add_isLittleO hc hρ hα ha ho⟩

/-- **Complex dominant pole transfer.** For any `m : ℕ` (a pole of order `m + 1` at `ρ`), if
`c ≠ 0`, `ρ ≠ 0`, `h : ℂ⟦X⟧` lies on the open disc of radius `R > ‖ρ‖`, and
`a n = c * ((n + m).choose m : ℂ) * (ρ ^ n)⁻¹ + coeff n h` for all `n : ℕ`, then
`a ~[atTop] (n ↦ c / m! * n ^ m * (ρ ^ n)⁻¹)`. -/
theorem isEquivalent_of_eq_choose_mul_inv_pow_add_coeff_complex
    {a : ℕ → ℂ} {h : ℂ⟦X⟧} {R : ℝ} {c ρ : ℂ} (m : ℕ) (hc : c ≠ 0) (hρ : ρ ≠ 0)
    (hh : h.OnOpenDisc R) (hR : ‖ρ‖ < R)
    (ha : ∀ n : ℕ, a n = c * ((n + m).choose m : ℂ) * (ρ ^ n)⁻¹ + coeff n h) :
    a ~[atTop] (fun n : ℕ ↦ c / (m ! : ℂ) * (n : ℂ) ^ m * (ρ ^ n)⁻¹) := by
  have hα : ∀ k : ℕ, ((m : ℂ) + 1) ≠ -(k : ℂ) := by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have ha' : ∀ n : ℕ,
      a n = c * Ring.multichoose ((m : ℂ) + 1) n * (ρ ^ n)⁻¹ + coeff n h := by
    intro n
    rw [multichoose_nat_add_one, ha n]
  have heq := (isEquivalent_of_eq_multichoose_mul_inv_pow_add_coeff_complex
    hc hρ hα hh hR ha').2
  refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [Complex.Gamma_nat_eq_factorial, add_sub_cancel_right, Complex.cpow_natCast]

/-- **Real dominant pole transfer.** For any `m : ℕ` (a pole of order `m + 1` at `ρ`), if
`c ≠ 0`, `ρ ≠ 0`, `h : ℝ⟦X⟧` lies on the open disc of radius `R > ‖ρ‖`, and
`a n = c * ((n + m).choose m : ℝ) * (ρ ^ n)⁻¹ + coeff n h` for all `n : ℕ`, then
`a ~[atTop] (n ↦ c / m! * n ^ m * (ρ ^ n)⁻¹)`. -/
theorem isEquivalent_of_eq_choose_mul_inv_pow_add_coeff_real
    {a : ℕ → ℝ} {h : ℝ⟦X⟧} {R c ρ : ℝ} (m : ℕ) (hc : c ≠ 0) (hρ : ρ ≠ 0)
    (hh : h.OnOpenDisc R) (hR : ‖ρ‖ < R)
    (ha : ∀ n : ℕ, a n = c * ((n + m).choose m : ℝ) * (ρ ^ n)⁻¹ + coeff n h) :
    a ~[atTop] (fun n : ℕ ↦ c / (m ! : ℝ) * (n : ℝ) ^ m * (ρ ^ n)⁻¹) := by
  have hα : ∀ k : ℕ, ((m : ℝ) + 1) ≠ -(k : ℝ) := by
    intro k hk
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have ha' : ∀ n : ℕ,
      a n = c * Ring.multichoose ((m : ℝ) + 1) n * (ρ ^ n)⁻¹ + coeff n h := by
    intro n
    rw [multichoose_nat_add_one, ha n]
  have heq := (isEquivalent_of_eq_multichoose_mul_inv_pow_add_coeff_real
    hc hρ hα hh hR ha').2
  refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast]

/-- Non-vacuity witness for larger-disc algebraic singularity transfer: at `c = 1`, `ρ = 1/2`,
`α = 1/2`, `R = 1`, and non-zero analytic remainder `h = mk 1` (geometric series on the unit disc),
all hypotheses hold simultaneously and `a n = multichoose (1/2) n * 2^n + 1` satisfies
`a ~[atTop] (n ↦ 1 / Γ(1/2) * n ^ (-1/2) * ((1/2)^n)⁻¹)`. -/
theorem exists_singularity_transfer_witness_real :
    ∃ (a : ℕ → ℝ) (h : ℝ⟦X⟧) (R c ρ α : ℝ),
      c ≠ 0 ∧ ρ ≠ 0 ∧ (∀ k : ℕ, α ≠ -(k : ℝ)) ∧ h ≠ 0 ∧ h.OnOpenDisc R ∧ ‖ρ‖ < R ∧
      (∀ n : ℕ, a n = c * Ring.multichoose α n * (ρ ^ n)⁻¹ + coeff n h) ∧
      (a ~[atTop] (fun n : ℕ ↦ c / Real.Gamma α * (n : ℝ) ^ (α - 1) * (ρ ^ n)⁻¹)) := by
  let h : ℝ⟦X⟧ := mk 1
  let a : ℕ → ℝ := fun n ↦
    (1 : ℝ) * Ring.multichoose (1 / 2 : ℝ) n * ((1 / 2 : ℝ) ^ n)⁻¹ + coeff n h
  have hc : (1 : ℝ) ≠ 0 := one_ne_zero
  have hρ : (1 / 2 : ℝ) ≠ 0 := by positivity
  have hα : ∀ k : ℕ, (1 / 2 : ℝ) ≠ -(k : ℝ) := fun k hk ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hh_ne : h ≠ 0 := by
    intro h0
    have h1 : coeff 0 h = 1 := by simp [h]
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hh : h.OnOpenDisc 1 := onOpenDisc_mk_one
  have hR : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  refine ⟨a, h, 1, 1, 1 / 2, 1 / 2, hc, hρ, hα, hh_ne, hh, hR, fun _ ↦ rfl, ?_⟩
  exact (isEquivalent_of_eq_multichoose_mul_inv_pow_add_coeff_real
    hc hρ hα hh hR (fun _ ↦ rfl)).2

end PowerSeries

/-! ### Central binomial, Catalan, and Cayley rooted labeled tree asymptotics -/

namespace Nat

/-- Exact algebraic representation of the central binomial coefficient `n.centralBinom` in terms
of the half-integer multichoose coefficient: `(n.centralBinom : ℝ) = 4 ^ n * multichoose (1/2) n`
for all `n : ℕ`. -/
theorem cast_centralBinom_eq_four_pow_mul_multichoose (n : ℕ) :
    (n.centralBinom : ℝ) = (4 : ℝ) ^ n * Ring.multichoose (1 / 2 : ℝ) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ((n + 1 : ℕ) : ℝ) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hmc : ((n + 1 : ℕ) : ℝ) * Ring.multichoose (1 / 2 : ℝ) (n + 1) =
        (1 / 2 + (n : ℝ)) * Ring.multichoose (1 / 2 : ℝ) n := by
      rw [Ring.multichoose_eq_prod_range_div_factorial,
        Ring.multichoose_eq_prod_range_div_factorial,
        Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
      have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp
    apply mul_left_cancel₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)
    calc
      ((n + 1 : ℕ) : ℝ) * (n + 1).centralBinom
        = 2 * (2 * n + 1) * (n.centralBinom : ℝ) := hstep
      _ = 2 * (2 * n + 1) * ((4 : ℝ) ^ n * Ring.multichoose (1 / 2 : ℝ) n) := by rw [ih]
      _ = (4 : ℝ) ^ (n + 1) * ((1 / 2 + (n : ℝ)) * Ring.multichoose (1 / 2 : ℝ) n) := by
        rw [pow_succ]; ring
      _ = ((n + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ (n + 1) * Ring.multichoose (1 / 2 : ℝ) (n + 1)) := by
        rw [← hmc]; ring

/-- Exact algebraic representation `((2 * n).choose n : ℝ) = 4 ^ n * multichoose (1/2) n` for all
`n : ℕ`. -/
theorem cast_two_mul_choose_eq_four_pow_mul_multichoose (n : ℕ) :
    ((2 * n).choose n : ℝ) = (4 : ℝ) ^ n * Ring.multichoose (1 / 2 : ℝ) n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  exact cast_centralBinom_eq_four_pow_mul_multichoose n

/-- **Asymptotics of central binomial coefficients.** As `n → ∞`,
`(n.centralBinom : ℝ) ~ 4 ^ n / √(π * n)`. -/
theorem isEquivalent_centralBinom :
    (fun n : ℕ ↦ (n.centralBinom : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) := by
  have hhalf : ∀ k : ℕ, (1 / 2 : ℝ) ≠ -(k : ℝ) := fun k hk ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmc := (IsEquivalent.refl (u := fun n : ℕ ↦ (4 : ℝ) ^ n)).mul
    (Real.isEquivalent_multichoose hhalf)
  refine (hmc.congr_left (Eventually.of_forall fun n ↦
    (cast_centralBinom_eq_four_pow_mul_multichoose n).symm)).congr_right ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [Pi.mul_apply]
  rw [Real.Gamma_one_half_eq, show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring,
    Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le]
  ring

/-- **Asymptotics of `binom(2n, n)`.** As `n → ∞`, `((2 * n).choose n : ℝ) ~ 4 ^ n / √(π * n)`. -/
theorem isEquivalent_two_mul_choose :
    (fun n : ℕ ↦ ((2 * n).choose n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) := by
  simpa only [← Nat.centralBinom_eq_two_mul_choose] using isEquivalent_centralBinom

/-- **Asymptotics of Catalan numbers.** As `n → ∞`,
`(catalan n : ℝ) ~ 4 ^ n / (√π * n ^ (3 / 2))`. -/
theorem isEquivalent_catalan :
    (fun n : ℕ ↦ (catalan n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n / (Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ))) := by
  have hlin : (fun n : ℕ ↦ (n : ℝ) + 1) ~[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    IsEquivalent.refl.add_isLittleO
      ((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto tendsto_natCast_atTop_atTop)
  have hdiv := isEquivalent_centralBinom.div hlin
  refine (hdiv.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hc : ((n : ℝ) + 1) * (catalan n : ℝ) = (n.centralBinom : ℝ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom n
    simp only [Pi.div_apply]
    rw [← hc, mul_div_cancel_left₀ _ (by positivity)]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hrpow : Real.sqrt (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hn_pos.ne']
      norm_num
    simp only [Pi.div_apply]
    rw [Real.sqrt_mul Real.pi_pos.le, div_div, mul_assoc, hrpow]

end Nat

namespace PowerSeries

/-- **Singular-inversion asymptotics of Cayley's rooted labeled tree series.** As `n → ∞`, the
coefficients of the real rooted labeled tree exponential generating series
`PowerSeries.rootedTreeSeries ℝ` satisfy
`coeff n (rootedTreeSeries ℝ) ~ exp n / (√(2 * π) * n ^ (3 / 2))`. -/
theorem isEquivalent_coeff_rootedTreeSeries_real :
    (fun n : ℕ ↦ coeff n (rootedTreeSeries ℝ)) ~[atTop]
      (fun n : ℕ ↦ Real.exp n / (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ (3 / 2 : ℝ))) := by
  apply isEquivalent_of_tendsto_one
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt Real.pi / Stirling.stirlingSeq n) atTop (𝓝 1) := by
    have hdiv := (tendsto_const_nhds (x := Real.sqrt Real.pi)).div
      Stirling.tendsto_stirlingSeq_sqrt_pi hsqrt_ne
    rwa [div_self hsqrt_ne] at hdiv
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hexp_pow : (Real.exp 1) ^ n = Real.exp n := by
    rw [← Real.exp_natCast_mul, mul_one]
  have hpow_pred : (n : ℝ) ^ (n - 1) * (n : ℝ) = (n : ℝ) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_add_one hn_ne]
    norm_num
  have hcoeff : coeff n (rootedTreeSeries ℝ) = (n : ℝ) ^ (n - 1) / (n ! : ℝ) := by
    rw [coeff_rootedTreeSeries_of_pos ℝ hn]
    simp
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrtn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have hexp_ne : Real.exp (n : ℝ) ≠ 0 := Real.exp_ne_zero _
  rw [Pi.div_apply, hcoeff, Stirling.stirlingSeq, Real.sqrt_mul zero_le_two,
    Real.sqrt_mul zero_le_two, hrpow, div_pow, hexp_pow]
  field_simp
  exact hpow_pred.symm

end PowerSeries
