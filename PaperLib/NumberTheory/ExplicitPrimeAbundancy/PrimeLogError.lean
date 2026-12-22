module

public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroFree
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Arbitrary Logarithmic-Power Error Bounds for Prime-Counting Functions

This module derives unconditional, (under standard Lean axioms) arbitrary logarithmic-power error
bounds for
Chebyshev's functions $\psi(x)$ and $\vartheta(x)$ and for the prime-counting function
$\pi(\lfloor x \rfloor_+)$ relative to the logarithmic integral
$\int_2^x (\log t)^{-1}\,dt$ and $x / \log x$:

- Combining the truncated explicit formula (`RiemannZeta.exists_psi_truncated_explicit_formula`),
  the Vinogradov-type zero-free region (`RiemannZeta.exists_vinogradov_zero_free_region`), and
  the global zero-counting bound (`RiemannZeta.exists_zetaZeroCount_zero_le`) at truncation
  height $T = (\log x_1)^{A + 3}$ gives $|\psi(x) - x| \le C x / (\log x)^A$ for every
  $A \in \mathbb{N}$ and all $x \ge 2$.
- Transferring via $|\psi(x) - \vartheta(x)| \le 2 \sqrt{x} \log x$ gives the same arbitrary
  logarithmic-power error bound and ratio limits for $\vartheta(x)$.
- Applying Abel summation (`Chebyshev.primeCounting_eq_theta_div_log_add_integral`) together with
  integration by parts for $\int_2^x (\log t)^{-1}\,dt$ yields
  $|\pi(\lfloor x \rfloor_+) - \int_2^x (\log t)^{-1}\,dt| \le C x / (\log x)^A$ for every
  $A \in \mathbb{N}$ and $|\pi(\lfloor x \rfloor_+) - x / \log x| \le C x / (\log x)^2$ for all
  $x \ge 2$.

## Main declarations

- `Chebyshev.exists_abs_psi_sub_self_le`
- `Chebyshev.tendsto_psi_sub_self_mul_log_pow_div_atTop`
- `Chebyshev.tendsto_psi_div_self_atTop`
- `Chebyshev.exists_abs_theta_sub_self_le`
- `Chebyshev.tendsto_theta_sub_self_mul_log_pow_div_atTop`
- `Chebyshev.tendsto_theta_sub_self_mul_log_div_atTop`
- `Chebyshev.tendsto_theta_div_self_atTop`
- `Chebyshev.exists_abs_primeCounting_sub_integral_inv_log_le`
- `Chebyshev.exists_abs_primeCounting_sub_div_log_le`
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology

namespace Chebyshev

/-! ### Elementary Decay, Zero-Norm, and Integral Helpers -/

/-- `Chebyshev.psi` is invariant under replacing `u` by `⌊u⌋₊ + 1 / 2`. -/
private lemma psi_floor_add_half_eq (u : ℝ) :
    Chebyshev.psi ((Nat.floor u : ℝ) + 1 / 2) = Chebyshev.psi u := by
  have hfl : Nat.floor ((Nat.floor u : ℝ) + 1 / 2) = Nat.floor u := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  simp only [Chebyshev.psi, hfl]

/-- Every zero of `riemannZeta` is bounded uniformly away from `0`. -/
private lemma exists_norm_ge_of_riemannZeta_eq_zero :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → r₀ ≤ ‖ρ‖ := by
  have hcont : ContinuousAt riemannZeta 0 :=
    (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).continuousAt
  have hne : riemannZeta 0 ≠ 0 := by
    rw [riemannZeta_zero]
    norm_num
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hne)
  refine ⟨r₀, hr₀, fun ρ hρ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hball (by simpa [dist_eq_norm] using hlt) hρ

/-- Elementary sub-exponential decay: for any `a > 0`, `γ > 0`, `B : ℝ`, and `ε > 0`, there exists
`X₁ ≥ 3` such that `(Real.log x) ^ B * Real.exp (-a * (Real.log x) ^ γ) ≤ ε` for all `x ≥ X₁`. -/
private lemma exists_log_rpow_mul_exp_neg_rpow_le {a γ B ε : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ X₁ : ℝ, 3 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      (Real.log x) ^ B * Real.exp (-a * (Real.log x) ^ γ) ≤ ε := by
  set k : ℕ := Nat.ceil (B / γ) + 1
  have hkγ : B + γ ≤ (k : ℝ) * γ := by
    have h1 : B / γ ≤ (Nat.ceil (B / γ) : ℝ) := Nat.le_ceil _
    have h2 : B ≤ (Nat.ceil (B / γ) : ℝ) * γ := (div_le_iff₀ hγ).mp h1
    dsimp only [k]; push_cast; nlinarith
  set M : ℝ := (k.factorial : ℝ) / a ^ k
  have hM_pos : 0 < M := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos ha k)
  set U₀ : ℝ := max 2 ((M / ε) ^ (1 / γ) + 1)
  have hU₀_ge2 : 2 ≤ U₀ := le_max_left _ _
  refine ⟨Real.exp U₀, by linarith [Real.add_one_le_exp U₀], fun x hx ↦ ?_⟩
  set u : ℝ := Real.log x
  have hu_ge : U₀ ≤ u := by
    have h1 := Real.log_le_log (Real.exp_pos U₀) hx
    rwa [Real.log_exp] at h1
  have hu_ge1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hexp_le : Real.exp (-a * u ^ γ) ≤ M * u ^ (-((k : ℝ) * γ)) := by
    have harg_nn : 0 ≤ a * u ^ γ := by positivity
    have hpow := Real.pow_div_factorial_le_exp (a * u ^ γ) harg_nn k
    rw [mul_pow, ← Real.rpow_natCast (u ^ γ), ← Real.rpow_mul hu_pos.le,
      mul_comm γ (k : ℝ)] at hpow
    rw [show -a * u ^ γ = -(a * u ^ γ) by ring, Real.exp_neg, Real.rpow_neg hu_pos.le,
      ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    rw [show M = (k.factorial : ℝ) / a ^ k from rfl, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos ha k)]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hpow
    linarith
  have hu_pow_le : u ^ B * u ^ (-((k : ℝ) * γ)) ≤ u ^ (-γ) := by
    rw [← Real.rpow_add hu_pos]
    exact Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)
  have hM_uγ : M * u ^ (-γ) ≤ ε := by
    have h1 : (M / ε) ^ (1 / γ) ≤ u := by
      have : (M / ε) ^ (1 / γ) + 1 ≤ U₀ := le_max_right _ _
      linarith
    have h2 : M / ε ≤ u ^ γ := by
      calc M / ε = ((M / ε) ^ (1 / γ)) ^ γ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
        _ ≤ u ^ γ := Real.rpow_le_rpow (by positivity) h1 hγ.le
    rw [Real.rpow_neg hu_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h3 := (div_le_iff₀ hε).mp h2
    linarith
  calc u ^ B * Real.exp (-a * u ^ γ)
      ≤ u ^ B * (M * u ^ (-((k : ℝ) * γ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = M * (u ^ B * u ^ (-((k : ℝ) * γ))) := by ring
    _ ≤ M * u ^ (-γ) := mul_le_mul_of_nonneg_left hu_pow_le hM_pos.le
    _ ≤ ε := hM_uγ

/-- For every `k : ℕ`, there is `M > 0` such that `√x ≤ M * x / (Real.log x) ^ k` for `x ≥ 2`. -/
private lemma exists_sqrt_le_mul_div_log_pow (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 2 ≤ x → Real.sqrt x ≤ M * x / (Real.log x) ^ k := by
  obtain ⟨X₁, hX₁, hdecay⟩ := exists_log_rpow_mul_exp_neg_rpow_le
    (a := 1 / 2) (γ := 1) (B := (k : ℝ)) (ε := 1) (by norm_num) zero_lt_one zero_lt_one
  have hlogX₁_pos : 0 < Real.log X₁ := Real.log_pos (by linarith)
  set M : ℝ := max 1 ((Real.log X₁) ^ k)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases le_or_gt X₁ x with hge | hlt
  · have hd := hdecay x hge
    rw [Real.rpow_one, Real.rpow_natCast] at hd
    have hexp : Real.exp (-(1 / 2 : ℝ) * Real.log x) = (Real.sqrt x)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx_pos.le, Real.rpow_def_of_pos hx_pos]
      congr 1; ring
    rw [hexp] at hd
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hmul : (Real.log x) ^ k ≤ Real.sqrt x := by
      have h1 := mul_le_mul_of_nonneg_right hd hsqrt_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one, one_mul] at h1
    have hle1 : Real.sqrt x ≤ x / (Real.log x) ^ k := by
      rw [le_div_iff₀ (pow_pos hlogx_pos k)]
      calc Real.sqrt x * (Real.log x) ^ k
          ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hmul hsqrt_pos.le
        _ = x := Real.mul_self_sqrt hx_pos.le
    calc Real.sqrt x ≤ 1 * x / (Real.log x) ^ k := by simpa only [one_mul] using hle1
      _ ≤ M * x / (Real.log x) ^ k := by gcongr; exact le_max_left _ _
  · have hlog_le : (Real.log x) ^ k ≤ (Real.log X₁) ^ k :=
      pow_le_pow_left₀ hlogx_pos.le (Real.log_le_log hx_pos hlt.le) k
    have hsqrt_le : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_mul_self hx_pos.le
    rw [le_div_iff₀ (pow_pos hlogx_pos k)]
    calc Real.sqrt x * (Real.log x) ^ k
        ≤ x * (Real.log X₁) ^ k :=
          mul_le_mul hsqrt_le hlog_le (pow_nonneg hlogx_pos.le k) hx_pos.le
      _ = (Real.log X₁) ^ k * x := mul_comm _ _
      _ ≤ M * x := mul_le_mul_of_nonneg_right (le_max_right _ _) hx_pos.le

/-- Generic deduction of `(f x - x) * (Real.log x) ^ A / x → 0` from an `(A + 1)`-power bound. -/
private lemma tendsto_sub_self_mul_log_pow_div_atTop_of_bound {f : ℝ → ℝ} (A : ℕ)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |f x - x| ≤ C * x / (Real.log x) ^ (A + 1)) :
    Tendsto (fun x : ℝ ↦ (f x - x) * (Real.log x) ^ A / x) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := h
  have hlim : Tendsto (fun x : ℝ ↦ C / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hlogx_pos A), abs_of_pos hx_pos]
  calc |f x - x| * (Real.log x) ^ A / x
      ≤ (C * x / (Real.log x) ^ (A + 1)) * (Real.log x) ^ A / x := by
        gcongr; exact hC x hx
    _ = C / Real.log x := by
        rw [pow_succ]
        field_simp [hx_pos.ne', hlogx_pos.ne']

/-- Generic deduction of `f x / x → 1` from `(f x - x) * (Real.log x) ^ 0 / x → 0`. -/
private lemma tendsto_div_self_atTop_of_tendsto_sub {f : ℝ → ℝ}
    (h : Tendsto (fun x : ℝ ↦ (f x - x) * (Real.log x) ^ 0 / x) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ f x / x) atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ ↦ (f x - x) / x) atTop (𝓝 0) := by
    simpa only [pow_zero, mul_one] using h
  have h1 : Tendsto (fun x : ℝ ↦ (f x - x) / x + 1) atTop (𝓝 (0 + 1)) :=
    h0.add tendsto_const_nhds
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne']
  ring

/-- `((Real.log t) ^ k)⁻¹` is interval-integrable on `[a, b]` whenever `2 ≤ a ≤ b`. -/
private lemma intervalIntegrable_inv_log_pow (k : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ k)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
  exact (((Real.continuousAt_log ht0).pow k).inv₀ (pow_ne_zero k hlogt)).continuousWithinAt

/-- Integration by parts for the logarithmic integral on `[2, x]`:
`∫ t in 2..x, (Real.log t)⁻¹ = x / Real.log x - 2 / Real.log 2 + ∫ t in 2..x, ((Real.log t)^2)⁻¹`.
-/
private lemma integral_inv_log_eq {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ =
      x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹ := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 x := by
    simpa only [pow_one] using intervalIntegrable_inv_log_pow 1 le_rfl hx
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ 2)⁻¹) volume 2 x :=
    intervalIntegrable_inv_log_pow 2 le_rfl hx
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ u / Real.log u) ((Real.log t)⁻¹ - ((Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hd : HasDerivAt (fun u : ℝ ↦ u / Real.log u)
        ((1 * Real.log t - t * t⁻¹) / (Real.log t) ^ 2) t :=
      (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) hlogt
    refine hd.congr_deriv ?_
    field_simp [ht0, hlogt]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  linarith

/-- For every `k : ℕ`, there is `C > 0` such that
`∫ t in 2..x, ((Real.log t) ^ k)⁻¹ ≤ C * x / (Real.log x) ^ k` for all `x ≥ 2`. -/
private lemma exists_integral_inv_log_pow_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∫ t in (2 : ℝ)..x, ((Real.log t) ^ k)⁻¹ ≤ C * x / (Real.log x) ^ k := by
  obtain ⟨M_s, hM_s, hsqrt⟩ := exists_sqrt_le_mul_div_log_pow k
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := max (M_s / (Real.log 2) ^ k + (2 : ℝ) ^ k) ((Real.log 4) ^ k / (Real.log 2) ^ k)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hmono_int : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      ∫ t in a..b, ((Real.log t) ^ k)⁻¹ ≤ (b - a) / (Real.log a) ^ k := by
    intro a b ha hab
    have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
    calc ∫ t in a..b, ((Real.log t) ^ k)⁻¹
        ≤ ∫ _t in a..b, ((Real.log a) ^ k)⁻¹ := by
          refine intervalIntegral.integral_mono_on hab (intervalIntegrable_inv_log_pow k ha hab)
            intervalIntegrable_const fun t ht ↦ ?_
          exact inv_anti₀ (pow_pos hloga_pos k)
            (pow_le_pow_left₀ hloga_pos.le (Real.log_le_log (by linarith) ht.1) k)
      _ = (b - a) / (Real.log a) ^ k := by
          rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases le_or_gt 4 x with hx4 | hx4
  · have h2_sqrt : 2 ≤ Real.sqrt x := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hx4
    have hsqrt_x : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_mul_self hx_pos.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log_pow k le_rfl h2_sqrt)
      (intervalIntegrable_inv_log_pow k h2_sqrt hsqrt_x)]
    have h1 : ∫ t in (2 : ℝ)..Real.sqrt x, ((Real.log t) ^ k)⁻¹ ≤
        Real.sqrt x / (Real.log 2) ^ k :=
      (hmono_int le_rfl h2_sqrt).trans (by gcongr; linarith)
    have h1' : Real.sqrt x / (Real.log 2) ^ k ≤
        (M_s / (Real.log 2) ^ k) * x / (Real.log x) ^ k := by
      calc Real.sqrt x / (Real.log 2) ^ k
          ≤ (M_s * x / (Real.log x) ^ k) / (Real.log 2) ^ k := by
            gcongr; exact hsqrt x hx
        _ = (M_s / (Real.log 2) ^ k) * x / (Real.log x) ^ k := by ring
    have h2 : ∫ t in Real.sqrt x..x, ((Real.log t) ^ k)⁻¹ ≤
        (2 : ℝ) ^ k * x / (Real.log x) ^ k := by
      have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx_pos.le
      have hstep := hmono_int h2_sqrt hsqrt_x
      rw [hlog_sq, div_pow, div_div_eq_mul_div] at hstep
      refine hstep.trans ?_
      have hsub : x - Real.sqrt x ≤ x := by linarith [Real.sqrt_nonneg x]
      have hmul : (x - Real.sqrt x) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * x := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsub (by positivity)
      exact div_le_div_of_nonneg_right hmul (pow_nonneg hlogx_pos.le k)
    calc (∫ t in (2 : ℝ)..Real.sqrt x, ((Real.log t) ^ k)⁻¹) +
            ∫ t in Real.sqrt x..x, ((Real.log t) ^ k)⁻¹
        ≤ (M_s / (Real.log 2) ^ k) * x / (Real.log x) ^ k +
            (2 : ℝ) ^ k * x / (Real.log x) ^ k := add_le_add (h1.trans h1') h2
      _ = (M_s / (Real.log 2) ^ k + (2 : ℝ) ^ k) * x / (Real.log x) ^ k := by ring
      _ ≤ C * x / (Real.log x) ^ k := by gcongr; exact le_max_left _ _
  · have hlog_le : (Real.log x) ^ k ≤ (Real.log 4) ^ k :=
      pow_le_pow_left₀ hlogx_pos.le (Real.log_le_log hx_pos hx4.le) k
    have h1 : ∫ t in (2 : ℝ)..x, ((Real.log t) ^ k)⁻¹ ≤ x / (Real.log 2) ^ k :=
      (hmono_int le_rfl hx).trans (by gcongr; linarith)
    have h2 : x / (Real.log 2) ^ k ≤
        ((Real.log 4) ^ k / (Real.log 2) ^ k) * x / (Real.log x) ^ k := by
      rw [le_div_iff₀ (pow_pos hlogx_pos k)]
      calc x / (Real.log 2) ^ k * (Real.log x) ^ k
          ≤ x / (Real.log 2) ^ k * (Real.log 4) ^ k := by gcongr
        _ = ((Real.log 4) ^ k / (Real.log 2) ^ k) * x := by ring
    calc ∫ t in (2 : ℝ)..x, ((Real.log t) ^ k)⁻¹
        ≤ ((Real.log 4) ^ k / (Real.log 2) ^ k) * x / (Real.log x) ^ k := h1.trans h2
      _ ≤ C * x / (Real.log x) ^ k := by gcongr; exact le_max_right _ _

/-! ### Arbitrary Logarithmic-Power Error Bounds for `Chebyshev.psi` -/

/-- For every `A : ℕ`, there exists `C > 0` such that
`|Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ A` for all `x ≥ 2`. -/
theorem exists_abs_psi_sub_self_le (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨C_exp, hC_exp, hexp⟩ := RiemannZeta.exists_psi_truncated_explicit_formula
  obtain ⟨c_zf, α, hc_zf, hα_pos, hα_lt1, hzf⟩ := RiemannZeta.exists_vinogradov_zero_free_region
  obtain ⟨C₀, hC₀, hzero⟩ := RiemannZeta.exists_zetaZeroCount_zero_le
  obtain ⟨r₀, hr₀, hnorm_ρ⟩ := exists_norm_ge_of_riemannZeta_eq_zero
  -- Decay threshold (1): `(log u) ^ (A + 3) / u ≤ 1 / 2` for `u ≥ X₁`.
  obtain ⟨X₁, hX₁_ge3, hX₁⟩ := exists_log_rpow_mul_exp_neg_rpow_le
    (a := 1) (γ := 1) (B := ((A + 3 : ℕ) : ℝ)) (ε := 1 / 2)
    zero_lt_one zero_lt_one (by norm_num)
  -- Decay threshold (2): `(log u) ^ (2 * A + 4) * exp (-c_zf * (log u) ^ (1 - α)) ≤ r₀ / (2 * C₀)`.
  have h1mα : 0 < 1 - α := by linarith
  obtain ⟨X₂, hX₂_ge3, hX₂⟩ := exists_log_rpow_mul_exp_neg_rpow_le
    (a := c_zf) (γ := 1 - α) (B := ((2 * A + 4 : ℕ) : ℝ)) (ε := r₀ / (2 * C₀))
    hc_zf h1mα (by positivity)
  set X₀ : ℝ := max (Real.exp 4) (2 * max X₁ X₂)
  have hX₀_ge16 : 16 ≤ X₀ := by
    have h4 : (2 : ℝ) ^ 4 ≤ Real.exp 4 := by
      have h1e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1e 4
      have hex : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num
      linarith
    have hle : Real.exp 4 ≤ X₀ := le_max_left _ _
    norm_num at h4; linarith
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  set C_large : ℝ := (2 * C_exp + 2) * (2 : ℝ) ^ (A + 1)
  set C_small : ℝ := (Real.log 4 + 5) * (Real.log X₀) ^ A
  set C : ℝ := max C_large C_small
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases le_or_gt X₀ x with hx_big | hx_small
  · -- Large regime `x ≥ X₀`: apply truncated explicit formula at `x₁ = ⌊x⌋₊ + 1 / 2`.
    set m : ℕ := Nat.floor x
    set x₁ : ℝ := (m : ℝ) + 1 / 2
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hm_gt : x - 1 < (m : ℝ) := Nat.sub_one_lt_floor x
    have hx₁_sub : |x₁ - x| ≤ 1 := by
      dsimp only [x₁]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hx₁_ge_half : x / 2 ≤ x₁ := by dsimp only [x₁]; linarith
    have hx₁_le_two : x₁ ≤ 2 * x := by dsimp only [x₁]; linarith
    have hx₁_ge8 : 8 ≤ x₁ := by linarith
    have hx₁_pos : 0 < x₁ := by linarith
    have hm_ge2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
    have hx₁_X₁ : X₁ ≤ x₁ := by
      have h1 : 2 * max X₁ X₂ ≤ X₀ := le_max_right _ _
      have h2 : X₁ ≤ max X₁ X₂ := le_max_left _ _
      linarith
    have hx₁_X₂ : X₂ ≤ x₁ := by
      have h1 : 2 * max X₁ X₂ ≤ X₀ := le_max_right _ _
      have h2 : X₂ ≤ max X₁ X₂ := le_max_right _ _
      linarith
    have hlogx_ge4 : 4 ≤ Real.log x := by
      have h1 : Real.exp 4 ≤ x := (le_max_left _ _).trans hx_big
      have h2 := Real.log_le_log (Real.exp_pos 4) h1
      rwa [Real.log_exp] at h2
    have hlogx₁_ge_half : Real.log x / 2 ≤ Real.log x₁ := by
      have hlog2_le2 : Real.log 2 ≤ 2 := by
        have h2e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
        have h := Real.log_le_log (by norm_num) h2e
        rwa [Real.log_exp] at h
      calc Real.log x / 2 ≤ Real.log x - Real.log 2 := by linarith
        _ = Real.log (x / 2) := (Real.log_div hx_pos.ne' two_ne_zero).symm
        _ ≤ Real.log x₁ := Real.log_le_log (by positivity) hx₁_ge_half
    have hlogx₁_ge2 : 2 ≤ Real.log x₁ := by linarith
    have hlogx₁_pos : 0 < Real.log x₁ := by linarith
    -- Set truncation height `T = (Real.log x₁) ^ (A + 3)`.
    set T : ℝ := (Real.log x₁) ^ (A + 3)
    have hT_ge2 : 2 ≤ T := by
      have h1 : (2 : ℝ) ^ (A + 3) ≤ T := pow_le_pow_left₀ (by norm_num) hlogx₁_ge2 (A + 3)
      have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (A + 3) :=
        pow_le_pow_right₀ one_le_two (by omega)
      linarith [pow_one (2 : ℝ)]
    have hT_le_half : T ≤ x₁ / 2 := by
      have hd := hX₁ x₁ hx₁_X₁
      rw [Real.rpow_one, Real.rpow_natCast, neg_one_mul, Real.exp_neg, Real.exp_log hx₁_pos] at hd
      have h1 := mul_le_mul_of_nonneg_right hd hx₁_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hx₁_pos.ne', mul_one] at h1
      dsimp only [T]; linarith
    have hT1_le_m : T + 1 ≤ (m : ℝ) := by dsimp only [x₁] at hx₁_ge8 hT_le_half; linarith
    obtain ⟨T', hT'_lo, hT'_hi, hformula⟩ := hexp T hT_ge2
    have hform := hformula m hm_ge2 hT1_le_m
    dsimp only at hform
    change ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) +
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ ≤
        C_exp * (x₁ * (Real.log x₁) ^ 2 / T + Real.log x₁) at hform
    have hT'_ge2 : 2 ≤ T' := hT_ge2.trans hT'_lo
    have hT'_le_2T : T' ≤ 2 * T := by linarith
    have hT'3_le_x₁ : T' + 3 ≤ x₁ := by linarith
    have hlogT'_le : Real.log T' ≤ Real.log x₁ :=
      Real.log_le_log (by linarith) (by linarith)
    -- Bound the zero sum `‖Z‖ ≤ x₁ / (Real.log x₁) ^ A`.
    set Z : ℂ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ
    have hZ_norm : ‖Z‖ ≤ x₁ / (Real.log x₁) ^ A := by
      have hterm : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ ≤
            (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              ((x₁ / r₀) * Real.exp (-c_zf * (Real.log x₁) ^ (1 - α))) := by
        intro ρ hρ
        obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        have hρ_norm : r₀ ≤ ‖ρ‖ := hnorm_ρ ρ hζ
        have hρ_lt : ρ.re < 1 - c_zf / (Real.log (|ρ.im| + 3)) ^ α := by
          by_contra hge
          push Not at hge
          exact hzf ρ hge hζ
        have hlog_im_pos : 0 < Real.log (|ρ.im| + 3) :=
          Real.log_pos (by linarith [abs_nonneg ρ.im])
        have hlog_im_le : Real.log (|ρ.im| + 3) ≤ Real.log x₁ :=
          Real.log_le_log (by linarith [abs_nonneg ρ.im]) (by linarith)
        have hpow_le : (Real.log (|ρ.im| + 3)) ^ α ≤ (Real.log x₁) ^ α :=
          Real.rpow_le_rpow hlog_im_pos.le hlog_im_le hα_pos.le
        have hre_sub : ρ.re - 1 ≤ -c_zf / (Real.log x₁) ^ α := by
          have hdiv : c_zf / (Real.log x₁) ^ α ≤ c_zf / (Real.log (|ρ.im| + 3)) ^ α :=
            div_le_div_of_nonneg_left hc_zf.le (Real.rpow_pos_of_pos hlog_im_pos α) hpow_le
          rw [neg_div]; linarith
        have hx_pow : x₁ ^ ρ.re ≤ x₁ * Real.exp (-c_zf * (Real.log x₁) ^ (1 - α)) := by
          have hsplit : x₁ ^ ρ.re = x₁ * x₁ ^ (ρ.re - 1) := by
            conv_lhs => rw [show ρ.re = 1 + (ρ.re - 1) by ring]
            rw [Real.rpow_add hx₁_pos, Real.rpow_one]
          have hmon : x₁ ^ (ρ.re - 1) ≤ x₁ ^ (-c_zf / (Real.log x₁) ^ α) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hre_sub
          have hexp_eq : x₁ ^ (-c_zf / (Real.log x₁) ^ α) =
              Real.exp (-c_zf * (Real.log x₁) ^ (1 - α)) := by
            rw [Real.rpow_def_of_pos hx₁_pos]
            congr 1
            have hdiv_pow : Real.log x₁ / (Real.log x₁) ^ α = (Real.log x₁) ^ (1 - α) := by
              rw [Real.rpow_sub hlogx₁_pos, Real.rpow_one]
            calc Real.log x₁ * (-c_zf / (Real.log x₁) ^ α)
                = -c_zf * (Real.log x₁ / (Real.log x₁) ^ α) := by ring
              _ = -c_zf * (Real.log x₁) ^ (1 - α) := by rw [hdiv_pow]
          rw [hsplit, ← hexp_eq]
          exact mul_le_mul_of_nonneg_left hmon hx₁_pos.le
        rw [norm_div, norm_mul, Complex.norm_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hx₁_pos]
        calc (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ ρ.re / ‖ρ‖
            ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                (x₁ * Real.exp (-c_zf * (Real.log x₁) ^ (1 - α))) / r₀ := by
              gcongr
          _ = (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                ((x₁ / r₀) * Real.exp (-c_zf * (Real.log x₁) ^ (1 - α))) := by ring
      have hcount : (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℝ)) ≤ 2 * C₀ * (Real.log x₁) ^ (A + 4) := by
        have hcast : (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
            (RiemannZeta.zetaZeroOrder ρ : ℝ)) = (RiemannZeta.zetaZeroCount 0 T' : ℝ) :=
          (Nat.cast_sum (RiemannZeta.zetaZerosInBox 0 T') RiemannZeta.zetaZeroOrder).symm
        rw [hcast]
        calc (RiemannZeta.zetaZeroCount 0 T' : ℝ)
            ≤ C₀ * T' * Real.log T' := hzero T' hT'_ge2
          _ ≤ C₀ * (2 * T) * Real.log x₁ := by
              gcongr; exact Real.log_nonneg (by linarith)
          _ = 2 * C₀ * (Real.log x₁) ^ (A + 4) := by
              dsimp only [T]; rw [pow_succ]; ring
      have hd2 := hX₂ x₁ hx₁_X₂
      rw [Real.rpow_natCast] at hd2
      have hd2' : (2 * C₀ / r₀) * (Real.log x₁) ^ (A + 4) *
          Real.exp (-c_zf * (Real.log x₁) ^ (1 - α)) ≤ 1 / (Real.log x₁) ^ A := by
        rw [le_div_iff₀ (pow_pos hlogx₁_pos A)]
        have hmul := mul_le_mul_of_nonneg_left hd2 (by positivity : (0 : ℝ) ≤ 2 * C₀ / r₀)
        have hcancel : (2 * C₀ / r₀) * (r₀ / (2 * C₀)) = 1 := by
          field_simp [hr₀.ne', hC₀.ne']
        rw [hcancel] at hmul
        have hpow_eq : (Real.log x₁) ^ (2 * A + 4) =
            (Real.log x₁) ^ (A + 4) * (Real.log x₁) ^ A := by
          rw [← pow_add]; congr 1; omega
        calc (2 * C₀ / r₀) * (Real.log x₁) ^ (A + 4) *
              Real.exp (-c_zf * (Real.log x₁) ^ (1 - α)) * (Real.log x₁) ^ A
            = (2 * C₀ / r₀) * ((Real.log x₁) ^ (2 * A + 4) *
                Real.exp (-c_zf * (Real.log x₁) ^ (1 - α))) := by rw [hpow_eq]; ring
          _ ≤ 1 := hmul
      calc ‖Z‖ ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                ((x₁ / r₀) * Real.exp (-c_zf * (Real.log x₁) ^ (1 - α))) :=
            Finset.sum_le_sum hterm
        _ = (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℝ)) *
              ((x₁ / r₀) * Real.exp (-c_zf * (Real.log x₁) ^ (1 - α))) := (Finset.sum_mul ..).symm
        _ ≤ (2 * C₀ * (Real.log x₁) ^ (A + 4)) *
              ((x₁ / r₀) * Real.exp (-c_zf * (Real.log x₁) ^ (1 - α))) := by
            exact mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = x₁ * ((2 * C₀ / r₀) * (Real.log x₁) ^ (A + 4) *
              Real.exp (-c_zf * (Real.log x₁) ^ (1 - α))) := by ring
        _ ≤ x₁ * (1 / (Real.log x₁) ^ A) := mul_le_mul_of_nonneg_left hd2' hx₁_pos.le
        _ = x₁ / (Real.log x₁) ^ A := by ring
    -- Bound the Perron terms and `|x₁ - x|` by `x₁ / (Real.log x₁) ^ A`.
    have hper1 : x₁ * (Real.log x₁) ^ 2 / T ≤ x₁ / (Real.log x₁) ^ A := by
      have hT_fac : T = (Real.log x₁) ^ A * (Real.log x₁) ^ 2 * Real.log x₁ := by
        dsimp only [T]
        rw [show A + 3 = A + 2 + 1 by omega, pow_succ, pow_add]
      rw [hT_fac]
      have heq : x₁ * (Real.log x₁) ^ 2 /
          ((Real.log x₁) ^ A * (Real.log x₁) ^ 2 * Real.log x₁) =
          (x₁ / (Real.log x₁) ^ A) / Real.log x₁ := by
        field_simp [hlogx₁_pos.ne']
      rw [heq]
      exact div_le_self (by positivity) (by linarith)
    have hper2 : Real.log x₁ ≤ x₁ / (Real.log x₁) ^ A := by
      rw [le_div_iff₀ (pow_pos hlogx₁_pos A)]
      calc Real.log x₁ * (Real.log x₁) ^ A
          = (Real.log x₁) ^ (A + 1) := by rw [pow_succ']
        _ ≤ (Real.log x₁) ^ (A + 3) :=
            pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ x₁ := by dsimp only [T] at hT_le_half; linarith
    have hone_le : (1 : ℝ) ≤ x₁ / (Real.log x₁) ^ A := by linarith
    -- Combine explicit formula, zero sum, and rounding.
    have hpsi_x₁ : |Chebyshev.psi x₁ - x₁| ≤ (2 * C_exp + 1) * (x₁ / (Real.log x₁) ^ A) := by
      have hnorm_eq : |Chebyshev.psi x₁ - x₁| = ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have htri : ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ)‖ ≤
          ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z‖ + ‖Z‖ := by
        have h := norm_sub_le ((Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z) Z
        rwa [add_sub_cancel_right] at h
      have hform' : ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z‖ ≤
          C_exp * (x₁ / (Real.log x₁) ^ A + x₁ / (Real.log x₁) ^ A) :=
        hform.trans (mul_le_mul_of_nonneg_left (add_le_add hper1 hper2) hC_exp.le)
      linarith
    have hpsi_x : |Chebyshev.psi x - x| ≤ (2 * C_exp + 2) * (x₁ / (Real.log x₁) ^ A) := by
      have htri : |Chebyshev.psi x - x| ≤ |Chebyshev.psi x₁ - x₁| + |x₁ - x| := by
        rw [← psi_floor_add_half_eq x]
        have hid : Chebyshev.psi x₁ - x = (Chebyshev.psi x₁ - x₁) + (x₁ - x) := by ring
        rw [hid]
        exact abs_add_le _ _
      linarith
    -- Convert `x₁ / (Real.log x₁) ^ A` to `2 ^ (A + 1) * x / (Real.log x) ^ A`.
    have hconv : x₁ / (Real.log x₁) ^ A ≤ (2 : ℝ) ^ (A + 1) * x / (Real.log x) ^ A := by
      have hpow_lo : (Real.log x) ^ A / (2 : ℝ) ^ A ≤ (Real.log x₁) ^ A := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity) hlogx₁_ge_half A
      calc x₁ / (Real.log x₁) ^ A
          ≤ (2 * x) / ((Real.log x) ^ A / (2 : ℝ) ^ A) :=
            div_le_div₀ (by positivity) hx₁_le_two (by positivity) hpow_lo
        _ = (2 : ℝ) ^ (A + 1) * x / (Real.log x) ^ A := by
            rw [div_div_eq_mul_div, pow_succ]; ring
    calc |Chebyshev.psi x - x|
        ≤ (2 * C_exp + 2) * (x₁ / (Real.log x₁) ^ A) := hpsi_x
      _ ≤ (2 * C_exp + 2) * ((2 : ℝ) ^ (A + 1) * x / (Real.log x) ^ A) :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
      _ = C_large * x / (Real.log x) ^ A := by dsimp only [C_large]; ring
      _ ≤ C * x / (Real.log x) ^ A := by gcongr; exact le_max_left _ _
  · -- Compact regime `2 ≤ x < X₀`: use Chebyshev's linear upper bound `psi x ≤ (log 4 + 4) * x`.
    have hpsi_ub : Chebyshev.psi x ≤ (Real.log 4 + 4) * x :=
      Chebyshev.psi_le_const_mul_self hx_pos.le
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have habs_lin : |Chebyshev.psi x - x| ≤ (Real.log 4 + 5) * x := by
      rw [abs_le]
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      constructor <;> nlinarith
    have hlog_le : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      pow_le_pow_left₀ hlogx_pos.le (Real.log_le_log hx_pos hx_small.le) A
    have hsmall : |Chebyshev.psi x - x| ≤ C_small * x / (Real.log x) ^ A := by
      rw [le_div_iff₀ (pow_pos hlogx_pos A)]
      calc |Chebyshev.psi x - x| * (Real.log x) ^ A
          ≤ ((Real.log 4 + 5) * x) * (Real.log X₀) ^ A :=
            mul_le_mul habs_lin hlog_le (pow_nonneg hlogx_pos.le A) (by positivity)
        _ = C_small * x := by dsimp only [C_small]; ring
    exact hsmall.trans (by gcongr; exact le_max_right _ _)

/-- For every `A : ℕ`, `(Chebyshev.psi x - x) * (Real.log x) ^ A / x → 0` as `x → ∞`. -/
theorem tendsto_psi_sub_self_mul_log_pow_div_atTop (A : ℕ) :
    Tendsto (fun x : ℝ ↦ (Chebyshev.psi x - x) * (Real.log x) ^ A / x) atTop (𝓝 0) :=
  tendsto_sub_self_mul_log_pow_div_atTop_of_bound A (exists_abs_psi_sub_self_le (A + 1))

/-- Prime Number Theorem for Chebyshev's second function: `Chebyshev.psi x / x → 1` as `x → ∞`. -/
theorem tendsto_psi_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) :=
  tendsto_div_self_atTop_of_tendsto_sub (tendsto_psi_sub_self_mul_log_pow_div_atTop 0)

/-! ### Arbitrary Logarithmic-Power Error Bounds for `Chebyshev.theta` -/

/-- For every `A : ℕ`, there exists `C > 0` such that
`|Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ A` for all `x ≥ 2`. -/
theorem exists_abs_theta_sub_self_le (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, hC₁, hpsi⟩ := exists_abs_psi_sub_self_le A
  obtain ⟨M, hM, hsqrt⟩ := exists_sqrt_le_mul_div_log_pow (A + 1)
  refine ⟨C₁ + 2 * M, by positivity, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hdiff : |Chebyshev.psi x - Chebyshev.theta x| ≤ 2 * M * x / (Real.log x) ^ A := by
    calc |Chebyshev.psi x - Chebyshev.theta x|
        ≤ 2 * Real.sqrt x * Real.log x :=
          Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)
      _ ≤ 2 * (M * x / (Real.log x) ^ (A + 1)) * Real.log x := by
          gcongr; exact hsqrt x hx
      _ = 2 * M * x / (Real.log x) ^ A := by
          rw [pow_succ]; field_simp [hlogx_pos.ne']
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
    have hid : Chebyshev.theta x - x =
        (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) := by ring
    rw [hid]
    exact abs_sub _ _
  calc |Chebyshev.theta x - x|
      ≤ C₁ * x / (Real.log x) ^ A + 2 * M * x / (Real.log x) ^ A :=
        htri.trans (add_le_add (hpsi x hx) hdiff)
    _ = (C₁ + 2 * M) * x / (Real.log x) ^ A := by ring

/-- For every `A : ℕ`, `(Chebyshev.theta x - x) * (Real.log x) ^ A / x → 0` as `x → ∞`. -/
theorem tendsto_theta_sub_self_mul_log_pow_div_atTop (A : ℕ) :
    Tendsto (fun x : ℝ ↦ (Chebyshev.theta x - x) * (Real.log x) ^ A / x) atTop (𝓝 0) :=
  tendsto_sub_self_mul_log_pow_div_atTop_of_bound A (exists_abs_theta_sub_self_le (A + 1))

/-- `(Chebyshev.theta x - x) / (x / Real.log x) → 0` as `x → ∞`. -/
theorem tendsto_theta_sub_self_mul_log_div_atTop :
    Tendsto (fun x : ℝ ↦ (Chebyshev.theta x - x) / (x / Real.log x)) atTop (𝓝 0) := by
  refine (tendsto_theta_sub_self_mul_log_pow_div_atTop 1).congr fun x ↦ ?_
  rw [pow_one, div_div_eq_mul_div]

/-- Prime Number Theorem for Chebyshev's first function: `Chebyshev.theta x / x → 1` as `x → ∞`. -/
theorem tendsto_theta_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) :=
  tendsto_div_self_atTop_of_tendsto_sub (tendsto_theta_sub_self_mul_log_pow_div_atTop 0)

/-! ### Arbitrary Logarithmic-Power Error Bounds for `Nat.primeCounting` -/

/-- For every `A : ℕ`, there exists `C > 0` such that
`|((⌊x⌋₊.primeCounting : ℝ) - ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹)| ≤ C * x / (Real.log x) ^ A`
for all `x ≥ 2`. -/
theorem exists_abs_primeCounting_sub_integral_inv_log_le (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹)| ≤
        C * x / (Real.log x) ^ A := by
  obtain ⟨C_θ, hC_θ, htheta⟩ := exists_abs_theta_sub_self_le A
  obtain ⟨C_int, hC_int, hint_bd⟩ := exists_integral_inv_log_pow_le (A + 2)
  obtain ⟨M, hM, hsqrt⟩ := exists_sqrt_le_mul_div_log_pow A
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := C_θ / Real.log 2 + 2 * M / Real.log 2 + C_θ * C_int / (Real.log 2) ^ 2
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  -- Express `π(⌊x⌋₊) - ∫_2^x (log t)⁻¹ dt` via Abel summation and integration by parts.
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  have hli := integral_inv_log_eq hx
  have hint_theta : IntervalIntegrable
      (fun t : ℝ ↦ Chebyshev.theta t / (t * (Real.log t) ^ 2)) volume 2 x := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hx, ← integrableOn_Icc_iff_integrableOn_Ioc]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hint_inv2 : IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ 2)⁻¹) volume 2 x :=
    intervalIntegrable_inv_log_pow 2 le_rfl hx
  have hint_sub : (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (Real.log t) ^ 2)) -
      (∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹) =
      ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) := by
    rw [← intervalIntegral.integral_sub hint_theta hint_inv2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    field_simp [ht0, hlogt]
  have hid : (⌊x⌋₊.primeCounting : ℝ) - ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ =
      (Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
        ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) := by
    rw [hpi, hli, ← hint_sub]
    ring
  -- Bound each of the three pieces.
  have hterm1 : |(Chebyshev.theta x - x) / Real.log x| ≤
      (C_θ / Real.log 2) * x / (Real.log x) ^ A := by
    rw [abs_div, abs_of_pos hlogx_pos]
    calc |Chebyshev.theta x - x| / Real.log x
        ≤ (C_θ * x / (Real.log x) ^ A) / Real.log 2 :=
          div_le_div₀ (by positivity) (htheta x hx) hlog2_pos hlog2_le
      _ = (C_θ / Real.log 2) * x / (Real.log x) ^ A := by ring
  have hterm2 : |2 / Real.log 2| ≤ (2 * M / Real.log 2) * x / (Real.log x) ^ A := by
    rw [abs_of_pos (by positivity)]
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h1_le : (1 : ℝ) ≤ M * x / (Real.log x) ^ A := h1_le_sqrt.trans (hsqrt x hx)
    calc 2 / Real.log 2 = (2 / Real.log 2) * 1 := (mul_one _).symm
      _ ≤ (2 / Real.log 2) * (M * x / (Real.log x) ^ A) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (2 * M / Real.log 2) * x / (Real.log x) ^ A := by ring
  have hterm3 : |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| ≤
      (C_θ * C_int / (Real.log 2) ^ 2) * x / (Real.log x) ^ A := by
    have hint_diff : IntervalIntegrable
        (fun t : ℝ ↦ (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)) volume 2 x := by
      rw [intervalIntegrable_iff]
      refine ((intervalIntegrable_iff.mp (hint_theta.sub hint_inv2)).congr_fun ?_
        measurableSet_uIoc)
      intro t ht
      rw [Set.uIoc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      field_simp [ht0, hlogt]
    have hint_pow : IntervalIntegrable
        (fun t : ℝ ↦ C_θ * ((Real.log t) ^ (A + 2))⁻¹) volume 2 x :=
      (intervalIntegrable_inv_log_pow (A + 2) le_rfl hx).const_mul C_θ
    have hpt : ∀ t ∈ Set.Icc (2 : ℝ) x,
        |(Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| ≤
          C_θ * ((Real.log t) ^ (A + 2))⁻¹ := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      rw [abs_div, abs_of_pos (mul_pos ht_pos (pow_pos hlogt_pos 2))]
      calc |Chebyshev.theta t - t| / (t * (Real.log t) ^ 2)
          ≤ (C_θ * t / (Real.log t) ^ A) / (t * (Real.log t) ^ 2) := by
            gcongr; exact htheta t ht.1
        _ = C_θ * ((Real.log t) ^ (A + 2))⁻¹ := by
            rw [pow_add]; field_simp [ht_pos.ne', hlogt_pos.ne']
    calc |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)|
        ≤ ∫ t in (2 : ℝ)..x, |(Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in (2 : ℝ)..x, C_θ * ((Real.log t) ^ (A + 2))⁻¹ :=
          intervalIntegral.integral_mono_on hx hint_diff.abs hint_pow hpt
      _ = C_θ * ∫ t in (2 : ℝ)..x, ((Real.log t) ^ (A + 2))⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ C_θ * (C_int * x / (Real.log x) ^ (A + 2)) :=
          mul_le_mul_of_nonneg_left (hint_bd x hx) hC_θ.le
      _ = (C_θ * C_int / (Real.log x) ^ 2) * x / (Real.log x) ^ A := by
          rw [pow_add]; field_simp [hlogx_pos.ne']
      _ ≤ (C_θ * C_int / (Real.log 2) ^ 2) * x / (Real.log x) ^ A := by gcongr
  rw [hid]
  have htri : |(Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
      ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| ≤
      |(Chebyshev.theta x - x) / Real.log x| + |2 / Real.log 2| +
        |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc |(Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
          ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)|
      ≤ (C_θ / Real.log 2) * x / (Real.log x) ^ A +
          (2 * M / Real.log 2) * x / (Real.log x) ^ A +
          (C_θ * C_int / (Real.log 2) ^ 2) * x / (Real.log x) ^ A :=
        htri.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
    _ = C * x / (Real.log x) ^ A := by dsimp only [C]; ring

/-- There exists `C > 0` such that
`|((⌊x⌋₊.primeCounting : ℝ) - x / Real.log x)| ≤ C * x / (Real.log x) ^ 2` for all `x ≥ 2`. -/
theorem exists_abs_primeCounting_sub_div_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - x / Real.log x)| ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨C₁, hC₁, hli_err⟩ := exists_abs_primeCounting_sub_integral_inv_log_le 2
  obtain ⟨C₂, hC₂, hint2⟩ := exists_integral_inv_log_pow_le 2
  obtain ⟨M, hM, hsqrt⟩ := exists_sqrt_le_mul_div_log_pow 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := C₁ + C₂ + 2 * M / Real.log 2
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hli := integral_inv_log_eq hx
  have hid : (⌊x⌋₊.primeCounting : ℝ) - x / Real.log x =
      ((⌊x⌋₊.primeCounting : ℝ) - ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹) +
        (∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹) - 2 / Real.log 2 := by
    linarith
  have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹ :=
    intervalIntegral.integral_nonneg hx fun t _ ↦ by positivity
  have h1_le : (1 : ℝ) ≤ M * x / (Real.log x) ^ 2 := by
    have h1_sq : (1 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    exact h1_sq.trans (hsqrt x hx)
  have hconst_bd : |2 / Real.log 2| ≤ (2 * M / Real.log 2) * x / (Real.log x) ^ 2 := by
    rw [abs_of_pos (by positivity)]
    calc 2 / Real.log 2 = (2 / Real.log 2) * 1 := (mul_one _).symm
      _ ≤ (2 / Real.log 2) * (M * x / (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (2 * M / Real.log 2) * x / (Real.log x) ^ 2 := by ring
  rw [hid]
  have htri : |((⌊x⌋₊.primeCounting : ℝ) - ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹) +
      (∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹) - 2 / Real.log 2| ≤
      |((⌊x⌋₊.primeCounting : ℝ) - ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹)| +
        |∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹| + |2 / Real.log 2| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_of_nonneg hint_nn] at htri
  calc |((⌊x⌋₊.primeCounting : ℝ) - ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹) +
          (∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹) - 2 / Real.log 2|
      ≤ C₁ * x / (Real.log x) ^ 2 + C₂ * x / (Real.log x) ^ 2 +
          (2 * M / Real.log 2) * x / (Real.log x) ^ 2 :=
        htri.trans (add_le_add (add_le_add (hli_err x hx) (hint2 x hx)) hconst_bd)
    _ = C * x / (Real.log x) ^ 2 := by dsimp only [C]; ring

end Chebyshev
