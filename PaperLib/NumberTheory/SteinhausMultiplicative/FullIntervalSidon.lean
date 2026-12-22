module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.Analysis.CompactAbelianProjection.PolytorusSidon
import PaperLib.NumberTheory.SteinhausMultiplicative.IntervalSidonLower
import PaperLib.NumberTheory.SteinhausMultiplicative.IntervalSidonSlice
import PaperLib.NumberTheory.SteinhausMultiplicative.RoughOmegaShell
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Full-Interval Dirichlet Sidon Asymptotic

This module proves under standard Lean axioms the Defant–Frerick–Ortega-Cerdà–Ounaïes–Seip
full-interval asymptotic for the Dirichlet Sidon constant `dirichletSidonConstant`:

$$\lim_{x \to \infty}
  \frac{\log\bigl(\sqrt{x} / \mathrm{Sid}_{\mathrm{Dir}}(\{1, \dots, \lfloor x \rfloor\})\bigr)}
       {\sqrt{\log x \log\log x}}
  = \frac{1}{\sqrt{2}}.$$

The proof combines the smooth-shell Kahane–Salem–Zygmund lower bound from `IntervalSidonLower`
with the smooth-rough Fourier coordinate splitting and slice estimates from `IntervalSidonSlice`,
the Rankin–Mertens rough-shell upper bound from `RoughOmegaShell`, and a three-regime asymptotic
optimization over homogeneous degrees $k$.

## Main declarations

- `SteinhausMultiplicative.dirichlet_sidon_asymptotic`: full-interval limit
  $\log(\sqrt{x} / \mathrm{Sid}_{\mathrm{Dir}}(\{1, \dots, \lfloor x \rfloor\})) /
  \sqrt{\log x \log\log x} \to 1 / \sqrt{2}$ as $x \to \infty$.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory PontryaginDual Set Topology
open scoped Real

namespace SteinhausMultiplicative

/-! ### 1. Elementary Asymptotic Scales and Multiplicity Bounds -/

private lemma two_pow_cardFactors_le :
    ∀ n : ℕ, 1 ≤ n → 2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  intro n; refine Nat.strongRecOn n fun m ih hm1 ↦ ?_
  by_cases hm2 : m = 1
  · subst hm2; simp
  · obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hm2
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h ↦ by subst h; omega
    have hcf : ArithmeticFunction.cardFactors (p * q) = 1 + ArithmeticFunction.cardFactors q := by
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega),
        ArithmeticFunction.cardFactors_apply_prime hp]
    rw [hcf, pow_add, pow_one]
    exact Nat.mul_le_mul hp.two_le (ih q (lt_mul_of_one_lt_left hq_pos hp.one_lt) hq_pos)

private lemma cardFactors_le_two_mul_log {n : ℕ} {x : ℝ} (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) :
    ArithmeticFunction.cardFactors n ≤ ⌊2 * Real.log x⌋₊ := by
  have hx1 : 1 ≤ x := (show (1 : ℝ) ≤ n by exact_mod_cast hn1).trans hnx
  have hpow : (2 : ℝ) ^ ArithmeticFunction.cardFactors n ≤ x :=
    (show (2 : ℝ) ^ ArithmeticFunction.cardFactors n ≤ n by
      exact_mod_cast two_pow_cardFactors_le n hn1).trans hnx
  have hlog : (ArithmeticFunction.cardFactors n : ℝ) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hpow; rwa [Real.log_pow] at this
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact Nat.le_floor (by nlinarith [show (0 : ℝ) ≤ ArithmeticFunction.cardFactors n by positivity])

private lemma tendsto_log_div_log_log :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (Real.log x)) atTop atTop := by
  have h1 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero,
      (eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦
        div_pos (Real.log_pos hu) (zero_lt_one.trans hu)⟩
  have hinv : Tendsto (fun u : ℝ ↦ u / Real.log u) atTop atTop :=
    h1.inv_tendsto_nhdsGT_zero.congr' <|
      (eventually_gt_atTop (1 : ℝ)).mono fun u _ ↦ by simp [inv_div]
  exact hinv.comp Real.tendsto_log_atTop

private lemma tendsto_S_atTop :
    Tendsto (fun x : ℝ ↦ √(Real.log x / Real.log (Real.log x))) atTop atTop := by
  have hsqrt : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨max b 0 ^ 2, fun x hx ↦ (le_max_left b 0).trans
      ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le (Real.sqrt_le_sqrt hx))⟩
  exact hsqrt.comp tendsto_log_div_log_log

private lemma tendsto_log_log_log_div_log_log :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x)) / Real.log (Real.log x))
      atTop (𝓝 0) :=
  (by simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0)).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

private lemma torusAnalyticL1Sphere_zero (n : ℕ) : torusAnalyticL1Sphere 0 n = {0} := by
  ext α; rw [mem_torusAnalyticL1Sphere, Finset.mem_singleton]
  refine ⟨fun ⟨hnn, hsum⟩ ↦ funext fun j ↦ ?_, fun h ↦ by subst h; simp⟩
  have hj_le : α j ≤ ∑ i : Fin n, α i := Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)
  have hj_nn := hnn j
  rw [hsum] at hj_le
  simp only [Pi.zero_apply]
  omega

/-! ### 2. Three-Regime Exponential Estimates across `k` -/

private lemma log_16_le_three : Real.log 16 ≤ 3 := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, Real.log_pow]; push_cast
  linarith [Real.log_two_lt_d9]

/-- Regime 1 (`1 ≤ k ≤ K₀` with `k ≤ S / 2`): trivial `|B_k| ≤ x` + Bohnenblust–Hille. -/
private lemma regime_small_k_bound {x lx llx L S δ : ℝ} {k : ℕ}
    (hx_pos : 0 < x) (hlx_eq : lx = Real.log x)
    (hS_pos : 0 < S) (hllx_ge12 : 12 / δ ≤ llx) (hδ_pos : 0 < δ)
    (hL_eq : L = S * llx) (hSL_eq : S * L = lx)
    (hk1 : 1 ≤ k) (hk_le : (k : ℝ) ≤ S / 2) :
    x ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) * (16 : ℝ) ^ k ≤ √x * Real.exp (-(1 / √2 - δ) * L) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hllx_pos : 0 < llx := lt_of_lt_of_le (by positivity) hllx_ge12
  have hL_nn : 0 ≤ L := by rw [hL_eq]; exact mul_nonneg hS_pos.le hllx_pos.le
  have hlx_div_2k : L ≤ lx / (2 * (k : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc L * (2 * (k : ℝ)) = 2 * (k : ℝ) * L := by ring
      _ ≤ S * L := mul_le_mul_of_nonneg_right (by linarith) hL_nn
      _ = lx := hSL_eq
  have hk_log16 : (k : ℝ) * Real.log 16 ≤ δ * L := by
    have hδll : 12 ≤ δ * llx := by linarith [(div_le_iff₀ hδ_pos).mp hllx_ge12]
    calc (k : ℝ) * Real.log 16
        ≤ (S / 2) * 3 := mul_le_mul hk_le log_16_le_three (Real.log_nonneg (by norm_num))
          (by positivity)
      _ ≤ S * (δ * llx) := by
          have : (S / 2) * 3 ≤ S * 12 := by linarith
          exact this.trans (mul_le_mul_of_nonneg_left hδll hS_pos.le)
      _ = δ * L := by rw [hL_eq]; ring
  have h1_ge_inv_sq2 : 1 / √2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
  have hexp_le : -lx / (2 * (k : ℝ)) + (k : ℝ) * Real.log 16 ≤ -(1 / √2 - δ) * L := by
    have hneg : -lx / (2 * (k : ℝ)) = -(lx / (2 * (k : ℝ))) := neg_div _ _
    have hsub : (1 / √2 - δ) * L ≤ (1 - δ) * L :=
      mul_le_mul_of_nonneg_right (by linarith) hL_nn
    linarith
  calc x ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) * (16 : ℝ) ^ k
      = Real.exp (Real.log x * (((k : ℝ) - 1) / (2 * (k : ℝ)))) *
          Real.exp ((k : ℝ) * Real.log 16) := by
        rw [Real.rpow_def_of_pos hx_pos, ← Real.rpow_natCast 16 k,
          Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 16)]
    _ = Real.exp (lx / 2) * Real.exp (-lx / (2 * (k : ℝ)) + (k : ℝ) * Real.log 16) := by
        rw [← hlx_eq, ← Real.exp_add, ← Real.exp_add]
        congr 1; field_simp [hk_pos.ne']; ring
    _ ≤ √x * Real.exp (-(1 / √2 - δ) * L) := by
        have hsqx : Real.exp (lx / 2) = √x := by
          rw [hlx_eq, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; ring_nf
        rw [hsqx]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Real.sqrt_nonneg x)

/-- Regime 2 (`K₀ < k ≤ K₁` with `S / 4 ≤ k ≤ (δ / 2) * L`): Rankin at `w = k / llx` + BH + AM–GM.
-/
private lemma regime_mid_k_bound {x y₀ lx llx L S δ : ℝ} {k : ℕ}
    (hx4 : 4 ≤ x) (hy₀4 : 4 ≤ y₀) (hlx_eq : lx = Real.log x) (hllx_eq : llx = Real.log lx)
    (hllx_ge16 : 16 ≤ llx) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hy₀_eq : y₀ = δ * S) (hL_eq : L = S * llx) (hSL_eq : S * L = lx)
    (hlogS_lb : (1 / 2 - δ / 8) * llx ≤ Real.log S - Real.log (4 * llx) - 10)
    (hk_lb : S / 4 ≤ (k : ℝ)) (hk_ub : (k : ℝ) ≤ (δ / 2) * L) :
    ((roughOmegaShell ⌊y₀⌋₊ ⌊x⌋₊ k).card : ℝ) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) * (16 : ℝ) ^ k ≤
      √x * Real.exp (-(1 / √2 - δ) * L) := by
  have hx_pos : 0 < x := by linarith
  have hllx_pos : 0 < llx := by linarith
  have hS_pos : 0 < S := by
    by_contra hnp
    have hS0 : S ≤ 0 := not_lt.mp hnp
    have hmul : δ * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ_pos.le hS0
    linarith [hy₀_eq, hy₀4]
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk_lb
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by intro h0; simp [h0] at hk_pos)
  set w : ℝ := (k : ℝ) / llx
  have hw_pos : 0 < w := div_pos hk_pos hllx_pos
  have hw_le_half_y₀ : w ≤ y₀ / 2 := by
    dsimp [w]
    rw [div_le_iff₀ hllx_pos]
    calc (k : ℝ) ≤ (δ / 2) * L := hk_ub
      _ = (y₀ / 2) * llx := by rw [hL_eq, hy₀_eq]; ring
  have hrankin := card_roughOmegaShell_le hx4 hy₀4 hw_pos hw_le_half_y₀ k
  rw [← hlx_eq, ← hllx_eq] at hrankin
  have hw_llx8 : w * (llx + 8) ≤ 2 * (k : ℝ) := by
    have h1 : w * llx = (k : ℝ) := div_mul_cancel₀ (k : ℝ) hllx_pos.ne'
    have h2 : 8 * w ≤ (k : ℝ) := by
      dsimp [w]; rw [mul_div_assoc', div_le_iff₀ hllx_pos]; nlinarith [hk_pos]
    linarith
  have hcard_le : ((roughOmegaShell ⌊y₀⌋₊ ⌊x⌋₊ k).card : ℝ) ≤
      x * (w ^ k)⁻¹ * Real.exp (2 * (k : ℝ)) :=
    hrankin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_llx8) (by positivity))
  set e : ℝ := ((k : ℝ) - 1) / (2 * (k : ℝ))
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have he_nn : 0 ≤ e := div_nonneg (by linarith) (by positivity)
  have hrpow_le := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le he_nn
  have hw_ge_S : S / (4 * llx) ≤ w := by
    dsimp [w]
    rw [div_le_div_iff₀ (by positivity) hllx_pos]
    calc S * llx = 4 * (S / 4) * llx := by ring
      _ ≤ 4 * (k : ℝ) * llx := by nlinarith [hllx_pos]
      _ = (k : ℝ) * (4 * llx) := by ring
  have hlogw_lb : ((1 - δ) / 4) * llx + 5 ≤ (1 / 2 : ℝ) * Real.log w := by
    have hlog_ge : Real.log (S / (4 * llx)) ≤ Real.log w :=
      Real.log_le_log (by positivity) hw_ge_S
    rw [Real.log_div hS_pos.ne' (by positivity)] at hlog_ge
    have hδllx_nn : 0 ≤ δ * llx := mul_nonneg hδ_pos.le hllx_pos.le
    linarith only [hlog_ge, hlogS_lb, hδllx_nn]
  have hw_le_k : w ≤ (k : ℝ) := div_le_self hk_pos.le (by linarith only [hllx_ge16])
  have hhalf_logw_le_k : (1 / 2 : ℝ) * Real.log w ≤ (k : ℝ) := by
    have hlw : Real.log w ≤ w :=
      (Real.log_le_sub_one_of_pos hw_pos).trans (by linarith only [hw_le_k])
    linarith only [hlw, hw_le_k, hk_pos]
  have hrhs_eq : (x * (w ^ k)⁻¹ * Real.exp (2 * (k : ℝ))) ^ e * (16 : ℝ) ^ k =
      √x * Real.exp (-lx / (2 * (k : ℝ)) - ((k : ℝ) / 2) * Real.log w +
        (1 / 2 : ℝ) * Real.log w + ((k : ℝ) - 1) + (k : ℝ) * Real.log 16) := by
    have hpos1 : 0 < x * (w ^ k)⁻¹ * Real.exp (2 * (k : ℝ)) := by positivity
    rw [Real.rpow_def_of_pos hpos1, ← Real.rpow_natCast 16 k,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16), ← Real.exp_add]
    have hsqx : √x = Real.exp (lx / 2) := by
      rw [hlx_eq, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; ring_nf
    rw [hsqx, ← Real.exp_add]
    congr 1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul hx_pos.ne' (inv_ne_zero (pow_ne_zero k hw_pos.ne')),
      Real.log_inv, Real.log_pow, Real.log_exp, ← hlx_eq]
    dsimp [e]
    field_simp [hk_pos.ne']; ring
  have hexp_bound : -lx / (2 * (k : ℝ)) - ((k : ℝ) / 2) * Real.log w +
      (1 / 2 : ℝ) * Real.log w + ((k : ℝ) - 1) + (k : ℝ) * Real.log 16 ≤
        -(1 / √2 - δ) * L := by
    have hk_log16 : (k : ℝ) * Real.log 16 ≤ 3 * (k : ℝ) :=
      (mul_le_mul_of_nonneg_left log_16_le_three hk_pos.le).trans_eq (mul_comm _ _)
    have hcoef_k : ((k : ℝ) / 2) * Real.log w - (1 / 2 : ℝ) * Real.log w -
        ((k : ℝ) - 1) - (k : ℝ) * Real.log 16 ≥ (((1 - δ) / 4) * llx) * (k : ℝ) := by
      have h1 : (k : ℝ) * ((1 / 2 : ℝ) * Real.log w) ≥
          (k : ℝ) * (((1 - δ) / 4) * llx + 5) :=
        mul_le_mul_of_nonneg_left hlogw_lb hk_pos.le
      nlinarith only [h1, hhalf_logw_le_k, hk_log16, hk_pos]
    have hamgm : 2 * √((lx / (2 * (k : ℝ))) * ((((1 - δ) / 4) * llx) * (k : ℝ))) ≤
        lx / (2 * (k : ℝ)) + (((1 - δ) / 4) * llx) * (k : ℝ) := by
      have ha : 0 ≤ lx / (2 * (k : ℝ)) := by
        have hlx_nn : 0 ≤ lx := by rw [← hSL_eq, hL_eq]; positivity
        positivity
      have hb : 0 ≤ (((1 - δ) / 4) * llx) * (k : ℝ) := by
        have : 0 ≤ 1 - δ := by linarith only [hδ_le]
        positivity
      have hsq := sq_nonneg (√(lx / (2 * (k : ℝ))) - √((((1 - δ) / 4) * llx) * (k : ℝ)))
      have hexp_sq : (√(lx / (2 * (k : ℝ))) - √((((1 - δ) / 4) * llx) * (k : ℝ))) ^ 2 =
          lx / (2 * (k : ℝ)) + (((1 - δ) / 4) * llx) * (k : ℝ) -
            2 * √((lx / (2 * (k : ℝ))) * ((((1 - δ) / 4) * llx) * (k : ℝ))) := by
        rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha]
        ring
      linarith only [hsq, hexp_sq]
    have hprod_eq : (lx / (2 * (k : ℝ))) * ((((1 - δ) / 4) * llx) * (k : ℝ)) =
        ((1 - δ) / 8) * L ^ 2 := by
      have hL2 : L ^ 2 = lx * llx := by
        calc L ^ 2 = L * L := sq L
          _ = (S * llx) * L := by rw [hL_eq]
          _ = (S * L) * llx := by ring
          _ = lx * llx := by rw [hSL_eq]
      rw [hL2]; field_simp [hk_pos.ne']; ring
    have hL_nn : 0 ≤ L := by rw [hL_eq]; positivity
    have hsqrt_prod : 2 * √(((1 - δ) / 8) * L ^ 2) = (√(1 - δ) / √2) * L := by
      have h1d_nn : 0 ≤ 1 - δ := by linarith only [hδ_le]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL_nn, Real.sqrt_div h1d_nn]
      have h8 : √(8 : ℝ) = 2 * √2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq zero_le_two]
      rw [h8]
      have hs2 : √2 ≠ 0 := by positivity
      field_simp [hs2]
    have hsq_1d : 1 - δ ≤ √(1 - δ) := by
      have h1d_nn : 0 ≤ 1 - δ := by linarith only [hδ_le]
      have h1d_le1 : 1 - δ ≤ 1 := by linarith only [hδ_pos]
      rw [Real.le_sqrt h1d_nn h1d_nn]
      nlinarith only [h1d_nn, h1d_le1]
    have hsub_sq2 : (1 / √2 - δ) ≤ √(1 - δ) / √2 := by
      have hs2_ge1 : 1 ≤ √2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
      calc 1 / √2 - δ ≤ 1 / √2 - δ / √2 :=
            sub_le_sub_left (div_le_self hδ_pos.le hs2_ge1) (1 / √2)
        _ = (1 - δ) / √2 := by ring
        _ ≤ √(1 - δ) / √2 := div_le_div_of_nonneg_right hsq_1d (by positivity)
    rw [hprod_eq, hsqrt_prod] at hamgm
    have hgoal_pos : (1 / √2 - δ) * L ≤ (√(1 - δ) / √2) * L :=
      mul_le_mul_of_nonneg_right hsub_sq2 hL_nn
    have hneg_lx : -lx / (2 * (k : ℝ)) = -(lx / (2 * (k : ℝ))) := neg_div _ _
    linarith only [hcoef_k, hamgm, hgoal_pos, hneg_lx]
  calc ((roughOmegaShell ⌊y₀⌋₊ ⌊x⌋₊ k).card : ℝ) ^ e * (16 : ℝ) ^ k
      ≤ (x * (w ^ k)⁻¹ * Real.exp (2 * (k : ℝ))) ^ e * (16 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hrpow_le (by positivity)
    _ = √x * Real.exp (-lx / (2 * (k : ℝ)) - ((k : ℝ) / 2) * Real.log w +
          (1 / 2 : ℝ) * Real.log w + ((k : ℝ) - 1) + (k : ℝ) * Real.log 16) := hrhs_eq
    _ ≤ √x * Real.exp (-(1 / √2 - δ) * L) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (Real.sqrt_nonneg x)

/-- Regime 3 (`K₁ < k`, i.e., `(δ / 2) * L < k`): Rankin at `w = y₀ / 2` + Parseval/Cauchy–Schwarz.
-/
private lemma regime_large_k_bound {x y₀ llx L S δ : ℝ} {k : ℕ}
    (hx4 : 4 ≤ x) (hy₀4 : 4 ≤ y₀) (hllx_eq : llx = Real.log (Real.log x))
    (hllx_ge : max 8 (18 / δ) ≤ llx) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hy₀_eq : y₀ = δ * S) (hL_eq : L = S * llx)
    (hlog_w_lb : (1 / 3 : ℝ) * llx ≤ Real.log (y₀ / 2))
    (hk_gt : (δ / 2) * L < (k : ℝ)) :
    √((roughOmegaShell ⌊y₀⌋₊ ⌊x⌋₊ k).card : ℝ) ≤ √x * Real.exp (-(1 / √2 - δ) * L) := by
  have hx_pos : 0 < x := by linarith
  have hllx_ge8 : 8 ≤ llx := le_trans (le_max_left _ _) hllx_ge
  have hllx_ge_δ : 18 / δ ≤ llx := le_trans (le_max_right _ _) hllx_ge
  set w : ℝ := y₀ / 2
  have hw_pos : 0 < w := by dsimp [w]; linarith
  have hrankin := card_roughOmegaShell_le hx4 hy₀4 hw_pos le_rfl k
  rw [← hllx_eq] at hrankin
  have hS_pos : 0 < S := by
    have : 0 < δ * S := by linarith [hy₀_eq, hy₀4]
    exact (mul_pos_iff_of_pos_left hδ_pos).mp this
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hw_llx8 : w * (llx + 8) ≤ L := by
    have h1 : w * (llx + 8) ≤ w * (2 * llx) :=
      mul_le_mul_of_nonneg_left (by linarith) hw_pos.le
    have h2 : w * (2 * llx) = δ * L := by dsimp [w]; rw [hy₀_eq, hL_eq]; ring
    have h3 : δ * L ≤ L := mul_le_of_le_one_left hL_pos.le (by linarith)
    linarith
  have hk_logw : 3 * L ≤ (k : ℝ) * Real.log w := by
    have hδll : 18 ≤ δ * llx := by linarith [(div_le_iff₀ hδ_pos).mp hllx_ge_δ]
    have hlw_nn : 0 ≤ Real.log w := le_trans (by positivity) hlog_w_lb
    calc 3 * L = 18 * (L / 6) := by ring
      _ ≤ (δ * llx) * (L / 6) := mul_le_mul_of_nonneg_right hδll (by positivity)
      _ = ((δ / 2) * L) * ((1 / 3 : ℝ) * llx) := by ring
      _ ≤ (k : ℝ) * Real.log w := mul_le_mul hk_gt.le hlog_w_lb (by positivity)
          (le_trans (by positivity) hk_gt.le)
  have hcard_exp : ((roughOmegaShell ⌊y₀⌋₊ ⌊x⌋₊ k).card : ℝ) ≤ x * Real.exp (-2 * L) := by
    have hw_inv : (w ^ k)⁻¹ = Real.exp (-(k : ℝ) * Real.log w) := by
      rw [← Real.rpow_natCast w k, Real.rpow_def_of_pos hw_pos, ← Real.exp_neg]
      congr 1; ring
    rw [hw_inv, mul_assoc, ← Real.exp_add] at hrankin
    refine hrankin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx_pos.le)
    linarith
  have h1_ge : 1 / √2 - δ ≤ 1 := by
    have : 1 / √2 ≤ 1 := by
      rw [div_le_one (by positivity), Real.le_sqrt zero_le_one zero_le_two]; norm_num
    linarith
  calc √((roughOmegaShell ⌊y₀⌋₊ ⌊x⌋₊ k).card : ℝ)
      ≤ √(x * Real.exp (-2 * L)) := Real.sqrt_le_sqrt hcard_exp
    _ = √x * Real.exp (-L) := by
        rw [Real.sqrt_mul hx_pos.le, Real.sqrt_eq_rpow (Real.exp (-2 * L)), ← Real.exp_mul]
        congr 2; ring
    _ ≤ √x * Real.exp (-(1 / √2 - δ) * L) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hL_pos])) (Real.sqrt_nonneg x)

/-! ### 3. Full-Interval Dirichlet Sidon Upper Bound and Asymptotic Assembly -/

private lemma primeCounting_le_self (N : ℕ) : Nat.primeCounting N ≤ N := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE N ⊆ Finset.Icc 1 N := fun p hp ↦
    let ⟨hpN, hpr⟩ := Nat.mem_primesLE.mp hp
    Finset.mem_Icc.mpr ⟨hpr.one_le, hpN⟩
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])

/-- Per-degree `k` coefficient sum bound on a slice fiber, dispatching across zero, small,
intermediate, and large `k` regimes. -/
private lemma slice_sphere_coeff_sum_le {x y₀ lx llx L S δ : ℝ} {N₀ N r₀ R M_max k : ℕ}
    (hx4 : 4 ≤ x) (hy₀4 : 4 ≤ y₀) (hlx_eq : lx = Real.log x) (hllx_eq : llx = Real.log lx)
    (hllx_ge16 : 16 ≤ llx) (hllx_ge192 : 192 / δ ≤ llx)
    (hδ_pos : 0 < δ) (hδ_le_qtr : δ ≤ 1 / 4)
    (hy₀_eq : y₀ = δ * S) (hL_eq : L = S * llx) (hSL_eq : S * L = lx)
    (hL_le_half_lx : L ≤ lx / 2) (hS_pos : 0 < S) (hL_pos : 0 < L)
    (hlogS_lb : (1 / 2 - δ / 8) * llx ≤ Real.log S - Real.log (4 * llx) - 10)
    (hlog_w_lb : (1 / 3 : ℝ) * llx ≤ Real.log (y₀ / 2))
    (hN₀_eq : N₀ = ⌊y₀⌋₊) (hN_eq : N = ⌊x⌋₊)
    (hr₀_eq : r₀ = Nat.primeCounting N₀) (hr : r₀ ≤ R)
    (hJ_card_x : (((Finset.Icc 1 N).image (truncExpVec R)).card : ℝ) ≤ x)
    (α₀ : Fin r₀ → ℤ) (c_slice : (Fin (R - r₀) → ℤ) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hball_bd : ∀ v : Fin (R - r₀) → Circle,
      ‖evalTorusPoly (torusAnalyticL1Ball M_max (R - r₀)) c_slice (fun j ↦ (v j : ℂ))‖ ≤ M)
    (hk : k ∈ Finset.range (M_max + 1)) :
    let J_vec := (Finset.Icc 1 N).image (truncExpVec R)
    ∑ β ∈ ((torusAnalyticL1Ball M_max (R - r₀)).filter
      (fun β ↦ spliceExpVec r₀ R α₀ β ∈ J_vec)).filter
        (fun β ↦ ∑ j : Fin (R - r₀), (β j).natAbs = k), ‖c_slice β‖ ≤
      (√x * Real.exp (-(1 / √2 - δ) * L)) * M := by
  intro J_vec
  have hx_pos : 0 < x := by linarith only [hx4]
  have hllx_ge18 : 18 / δ ≤ llx :=
    (div_le_div_of_nonneg_right (by norm_num) hδ_pos.le).trans hllx_ge192
  have hllx_ge12 : 12 / δ ≤ llx :=
    (div_le_div_of_nonneg_right (by norm_num) hδ_pos.le).trans hllx_ge192
  set T_exp : ℝ := √x * Real.exp (-(1 / √2 - δ) * L)
  have hT_exp_ge1 : 1 ≤ T_exp := by
    have h1_ge : 1 / √2 - δ ≤ 1 := by
      have : 1 / √2 ≤ 1 := by
        rw [div_le_one (by positivity), Real.le_sqrt zero_le_one zero_le_two]; norm_num
      linarith only [this, hδ_pos]
    have hsqx : √x = Real.exp (lx / 2) := by
      rw [hlx_eq, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos, ← div_eq_mul_one_div]
    dsimp [T_exp]
    rw [hsqx, ← Real.exp_add, Real.one_le_exp_iff]
    nlinarith only [hL_pos, hL_le_half_lx, h1_ge]
  set T_k := (torusAnalyticL1Sphere k (R - r₀)).filter
    (fun β ↦ spliceExpVec r₀ R α₀ β ∈ J_vec)
  have hfib_eq : ((torusAnalyticL1Ball M_max (R - r₀)).filter
      (fun β ↦ spliceExpVec r₀ R α₀ β ∈ J_vec)).filter
        (fun β ↦ ∑ j : Fin (R - r₀), (β j).natAbs = k) = T_k := by
    ext β
    simp only [Finset.mem_filter, mem_torusAnalyticL1Ball_iff_natAbs,
      mem_torusAnalyticL1Sphere_iff_natAbs, T_k]
    exact ⟨fun ⟨⟨⟨hnn, _⟩, hmem⟩, hsum⟩ ↦ ⟨⟨hnn, hsum⟩, hmem⟩,
      fun ⟨⟨hnn, hsum⟩, hmem⟩ ↦
        ⟨⟨⟨hnn, hsum.le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩, hmem⟩, hsum⟩⟩
  rw [hfib_eq]
  have hsphere_bd := homogeneous_proj_bound (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    c_slice hball_bd
  have hT_k_sub : T_k ⊆ torusAnalyticL1Sphere k (R - r₀) := Finset.filter_subset _ _
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hsub0 : T_k ⊆ {0} := hT_k_sub.trans (torusAnalyticL1Sphere_zero (R - r₀)).le
    have hsum0 : ∑ β ∈ T_k, ‖c_slice β‖ ≤ ‖c_slice 0‖ := by
      calc ∑ β ∈ T_k, ‖c_slice β‖
          ≤ ∑ β ∈ ({0} : Finset (Fin (R - r₀) → ℤ)), ‖c_slice β‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun _ _ _ ↦ norm_nonneg _
        _ = ‖c_slice 0‖ := Finset.sum_singleton _ _
    have hc0_norm : ‖c_slice 0‖ ≤ M := by
      have h0 := hsphere_bd (fun _ ↦ 1)
      rw [evalTorusPoly_circle _ (fun _ hβ ↦ (mem_torusAnalyticL1Sphere.mp hβ).1),
        torusAnalyticL1Sphere_zero, Finset.sum_singleton] at h0
      simpa using h0
    exact hsum0.trans (hc0_norm.trans (le_mul_of_one_le_left hM hT_exp_ge1))
  · have he_nn : 0 ≤ ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      exact div_nonneg (by linarith only [hk_ge1]) (by positivity)
    by_cases hk_small : (k : ℝ) ≤ S / 2
    · have hcard_x : (T_k.card : ℝ) ≤ x := by
        have hinj : Set.InjOn (spliceExpVec r₀ R α₀) (T_k : Set (Fin (R - r₀) → ℤ)) :=
          fun β₁ _ β₂ _ heq ↦ by
            rw [← highExpProj_splice hr α₀ β₁, ← highExpProj_splice hr α₀ β₂, heq]
        have hmaps : Set.MapsTo (spliceExpVec r₀ R α₀) (T_k : Set (Fin (R - r₀) → ℤ))
            (J_vec : Set (Fin R → ℤ)) := fun β hβ ↦ (Finset.mem_filter.mp hβ).2
        exact (by exact_mod_cast Finset.card_le_card_of_injOn _ hmaps hinj :
          (T_k.card : ℝ) ≤ J_vec.card).trans hJ_card_x
      have hbh := (sum_norm_sphere_le_card_rpow_mul_bh hk1 hT_k_sub c_slice hM
        hsphere_bd).trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_x he_nn) (by positivity))
      have hreg := regime_small_k_bound hx_pos hlx_eq hS_pos hllx_ge12 hδ_pos hL_eq hSL_eq
        hk1 hk_small
      calc ∑ β ∈ T_k, ‖c_slice β‖
          ≤ (x ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) * (16 : ℝ) ^ k) * M :=
            hbh.trans_eq (by ring)
        _ ≤ T_exp * M := mul_le_mul_of_nonneg_right hreg hM
    · have hk_lb : S / 4 ≤ (k : ℝ) := by linarith only [hk_small]
      have hcard_rough : (T_k.card : ℝ) ≤ ((roughOmegaShell N₀ N k).card : ℝ) := by
        have := card_slice_sphere_le_roughOmegaShell hr₀_eq hr α₀ (N := N) (k := k)
        exact_mod_cast this
      by_cases hk_mid : (k : ℝ) ≤ (δ / 2) * L
      · have hbh := (sum_norm_sphere_le_card_rpow_mul_bh hk1 hT_k_sub c_slice hM
          hsphere_bd).trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_rough he_nn) (by positivity))
        have hreg := regime_mid_k_bound hx4 hy₀4 hlx_eq hllx_eq hllx_ge16 hδ_pos hδ_le_qtr
          hy₀_eq hL_eq hSL_eq hlogS_lb hk_lb hk_mid
        subst hN₀_eq hN_eq
        calc ∑ β ∈ T_k, ‖c_slice β‖
            ≤ (((roughOmegaShell ⌊y₀⌋₊ ⌊x⌋₊ k).card : ℝ) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
                (16 : ℝ) ^ k) * M := hbh.trans_eq (by ring)
          _ ≤ T_exp * M := mul_le_mul_of_nonneg_right hreg hM
      · have hk_gt : (δ / 2) * L < (k : ℝ) := lt_of_not_ge hk_mid
        have hps := (sum_norm_sphere_le_sqrt_card_mul_norm hT_k_sub c_slice hM
          hsphere_bd).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_rough) hM)
        have hreg := regime_large_k_bound hx4 hy₀4 (by rw [hllx_eq, hlx_eq])
          (max_le (by linarith only [hllx_ge16]) hllx_ge18)
          hδ_pos hδ_le_qtr hy₀_eq hL_eq hlog_w_lb hk_gt
        subst hN₀_eq hN_eq
        exact hps.trans (mul_le_mul_of_nonneg_right hreg hM)

/-- Eventual upper bound for `dirichletSidonConstant (Icc 1 ⌊x⌋₊)`, expressed as the lower
bound on the normalized logarithmic ratio `log (√x / Sid) / √(log x * log log x)`. -/
private lemma dirichlet_sidon_upper_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      1 / √2 - ε ≤
        Real.log (√x / dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊)) /
          √(Real.log x * Real.log (Real.log x)) := by
  classical
  set ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right _ _
  set δ : ℝ := ε₀ / 10
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith only [hε₀_pos]
  have hδ_le_ten : δ ≤ 1 / 10 := by dsimp [δ]; linarith only [hε₀_le1]
  have hδ_le_qtr : δ ≤ 1 / 4 := by linarith only [hδ_le_ten]
  have h5δ_le_ε : 5 * δ ≤ ε := by dsimp [δ]; linarith only [hε₀_le, hε₀_pos]
  set ll_thresh : ℝ := max (max 16 (192 / δ)) (12 * |Real.log (δ / 2)|)
  have hev_ll : ∀ᶠ x : ℝ in atTop, ll_thresh ≤ Real.log (Real.log x) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop ll_thresh)
  have hev_S : ∀ᶠ x : ℝ in atTop, max 2 (4 / δ) ≤ √(Real.log x / Real.log (Real.log x)) :=
    tendsto_S_atTop.eventually (eventually_ge_atTop (max 2 (4 / δ)))
  have hev_ratio :
      ∀ᶠ x : ℝ in atTop,
        Real.log (Real.log (Real.log x)) / Real.log (Real.log x) < min (δ / 24) (1 / 6) :=
    tendsto_log_log_log_div_log_log.eventually
      (eventually_lt_nhds (lt_min (by positivity) (by norm_num)))
  filter_upwards [eventually_ge_atTop (16 : ℝ), hev_ll, hev_S, hev_ratio] with
    x hx16 hll_ge hS_ge hrat_lt
  have hx4 : 4 ≤ x := by linarith only [hx16]
  have hx_pos : 0 < x := by linarith only [hx16]
  set lx : ℝ := Real.log x
  set llx : ℝ := Real.log lx
  set L : ℝ := √(lx * llx)
  set S : ℝ := √(lx / llx)
  set y₀ : ℝ := δ * S
  set N₀ : ℕ := ⌊y₀⌋₊
  set N : ℕ := ⌊x⌋₊
  set r₀ : ℕ := Nat.primeCounting N₀
  set R : ℕ := Nat.primeCounting N
  set M_max : ℕ := ⌊2 * lx⌋₊
  have hllx_ge16 : 16 ≤ llx :=
    (le_max_left 16 (192 / δ)).trans ((le_max_left _ _).trans hll_ge)
  have hllx_ge192 : 192 / δ ≤ llx :=
    (le_max_right 16 (192 / δ)).trans ((le_max_left _ _).trans hll_ge)
  have hllx_ge_abs : 12 * |Real.log (δ / 2)| ≤ llx :=
    (le_max_right _ _).trans hll_ge
  have hllx_pos : 0 < llx := by linarith only [hllx_ge16]
  have hlx_pos : 0 < lx := Real.log_pos (by linarith only [hx16])
  have hlx_ge_exp16 : Real.exp 16 ≤ lx := by
    rw [← Real.exp_log hlx_pos]; exact Real.exp_le_exp.mpr hllx_ge16
  have hlx_ge1 : 1 ≤ lx := (le_trans (by norm_num) (Real.add_one_le_exp 16)).trans hlx_ge_exp16
  have hS_ge2 : 2 ≤ S := (le_max_left 2 (4 / δ)).trans hS_ge
  have hS_ge_δ : 4 / δ ≤ S := (le_max_right 2 (4 / δ)).trans hS_ge
  have hS_pos : 0 < S := by linarith only [hS_ge2]
  have hy₀4 : 4 ≤ y₀ := by
    calc (4 : ℝ) = δ * (4 / δ) := by field_simp [hδ_pos.ne']
      _ ≤ δ * S := mul_le_mul_of_nonneg_left hS_ge_δ hδ_pos.le
  have hL_eq : L = S * llx := by
    dsimp [L, S]; rw [Real.sqrt_mul hlx_pos.le, Real.sqrt_div hlx_pos.le]
    have hs : √llx ≠ 0 := (Real.sqrt_pos.mpr hllx_pos).ne'
    calc √lx * √llx = (√lx / √llx) * (√llx * √llx) := by field_simp [hs]
      _ = (√lx / √llx) * llx := by rw [Real.mul_self_sqrt hllx_pos.le]
  have hSL_eq : S * L = lx := by
    dsimp [S, L]
    rw [← Real.sqrt_mul (div_nonneg hlx_pos.le hllx_pos.le),
      show (lx / llx) * (lx * llx) = lx ^ 2 by field_simp [hllx_pos.ne']]
    exact Real.sqrt_sq hlx_pos.le
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hL_le_half_lx : L ≤ lx / 2 := by rw [← hSL_eq]; nlinarith only [hL_pos, hS_ge2]
  have hy₀_le_x : y₀ ≤ x := by
    have hS_le_lx : S ≤ lx := by
      have hsq : S ≤ √lx :=
        Real.sqrt_le_sqrt (div_le_self hlx_pos.le (by linarith only [hllx_ge16]))
      exact hsq.trans (Real.sqrt_le_iff.mpr ⟨hlx_pos.le, by nlinarith only [hlx_ge1]⟩)
    have hlx_le_x : lx ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith only)
    exact (mul_le_of_le_one_left hS_pos.le (by linarith only [hδ_le_ten])).trans
      (hS_le_lx.trans hlx_le_x)
  have hr : r₀ ≤ R := Nat.monotone_primeCounting (Nat.floor_mono hy₀_le_x)
  have hlogS : Real.log S = (1 / 2 : ℝ) * llx - (1 / 2 : ℝ) * Real.log llx := by
    dsimp [S]
    rw [Real.sqrt_eq_rpow, Real.log_rpow (div_pos hlx_pos hllx_pos),
      Real.log_div hlx_pos.ne' hllx_pos.ne']
    ring
  have hlogS_lb : (1 / 2 - δ / 8) * llx ≤ Real.log S - Real.log (4 * llx) - 10 := by
    have hlog4ll : Real.log (4 * llx) ≤ 2 + Real.log llx := by
      rw [Real.log_mul (by norm_num) hllx_pos.ne']
      have hl4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num; linarith only [Real.log_two_lt_d9]
      linarith only [hl4]
    have hrat1 : Real.log llx < (δ / 24) * llx :=
      (div_lt_iff₀ hllx_pos).mp (lt_of_lt_of_le hrat_lt (min_le_left _ _))
    have hδll : 192 ≤ δ * llx := by linarith only [(div_le_iff₀ hδ_pos).mp hllx_ge192]
    nlinarith only [hlogS, hlog4ll, hrat1, hδll]
  have hlog_w_lb : (1 / 3 : ℝ) * llx ≤ Real.log (y₀ / 2) := by
    have hlog_half : Real.log (y₀ / 2) = Real.log (δ / 2) + Real.log S := by
      rw [show y₀ / 2 = (δ / 2) * S by dsimp [y₀]; ring, Real.log_mul (by positivity) hS_pos.ne']
    have hrat2 : Real.log llx < (1 / 6 : ℝ) * llx :=
      (div_lt_iff₀ hllx_pos).mp (lt_of_lt_of_le hrat_lt (min_le_right _ _))
    have hneg_abs : -|Real.log (δ / 2)| ≤ Real.log (δ / 2) := neg_abs_le _
    linarith only [hlog_half, hlogS, hrat2, hneg_abs, hllx_ge_abs]
  set J : Finset ℕ := Finset.Icc 1 N
  have hJ_pos : ∀ n ∈ J, 1 ≤ n := fun _ hn ↦ (Finset.mem_Icc.mp hn).1
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith only [hx16])
  have hJ_ne : J.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩⟩
  have hR_supp : ∀ n ∈ J, ∀ k ≥ R, primeExpFinsupp n k = 0 := fun _ hn _ hk ↦
    primeExpFinsupp_eq_zero_of_le (Finset.mem_Icc.mp hn).2 hk
  have hR_cf_of_mem : ∀ n ∈ J,
      ∑ j : Fin R, (truncExpVec R n j).natAbs = ArithmeticFunction.cardFactors n := by
    intro n hn; rw [← sum_primeExpFinsupp_eq_cardFactors n]
    have hmap : (∑ j : Fin R, (truncExpVec R n j).natAbs) =
        ∑ k ∈ (Finset.univ : Finset (Fin R)).map Fin.valEmbedding,
          (primeExpFinsupp n k).natAbs := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by rw [truncExpVec_apply]; rfl
    rw [hmap]; symm
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hk ↦ ?_)
    · have hk_lt : k < R := by
        by_contra hge; exact Finsupp.mem_support_iff.mp hk (hR_supp n hn k (not_lt.mp hge))
      exact Finset.mem_map.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _, rfl⟩
    · simp [Finsupp.notMem_support_iff.mp hk]
  set J_vec : Finset (Fin R → ℤ) := J.image (truncExpVec R)
  have hJ_nn : ∀ α ∈ J_vec, ∀ j : Fin R, 0 ≤ α j := fun α hα j ↦ by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hα
    rw [truncExpVec_apply]; exact primeExpFinsupp_nonneg n j.val
  have hJ_card_x : (J_vec.card : ℝ) ≤ x :=
    (by exact_mod_cast Finset.card_image_le : (J_vec.card : ℝ) ≤ J.card).trans
      ((by rw [Nat.card_Icc, Nat.add_sub_cancel] : (J.card : ℝ) = N).trans_le
        (Nat.floor_le hx_pos.le))
  have hJ_high_ball : ∀ α ∈ J_vec, highExpProj hr α ∈ torusAnalyticL1Ball M_max (R - r₀) := by
    intro α hα
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    rw [mem_torusAnalyticL1Ball_iff_natAbs]
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [highExpProj_apply, truncExpVec_apply]; exact primeExpFinsupp_nonneg n _
    have hle_R : (∑ k : Fin (R - r₀), (highExpProj hr (truncExpVec R n) k).natAbs) ≤
        ∑ j : Fin R, (truncExpVec R n j).natAbs := by
      let emb : Fin (R - r₀) ↪ Fin R :=
        ⟨fun k ↦ ⟨r₀ + k.val, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
      calc ∑ k : Fin (R - r₀), (highExpProj hr (truncExpVec R n) k).natAbs
          = ∑ j ∈ Finset.univ.map emb, (truncExpVec R n j).natAbs := by
            rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [highExpProj_apply]; rfl
        _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin R)), (truncExpVec R n j).natAbs :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnN).trans (Nat.floor_le hx_pos.le)
    exact hle_R.trans ((hR_cf_of_mem n hn).symm ▸ cardFactors_le_two_mul_log hn1 hnx)
  set A₀ : Finset (Fin r₀ → ℤ) := J_vec.image (lowExpProj hr)
  have hA₀_sub : A₀ ⊆ Fintype.piFinset fun _ : Fin r₀ ↦ Finset.Icc (0 : ℤ) (M_max : ℤ) := by
    intro α₀ hα₀
    obtain ⟨α, hαJ, rfl⟩ := Finset.mem_image.mp hα₀
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hαJ
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hnn : 0 ≤ lowExpProj hr (truncExpVec R n) i := by
      rw [lowExpProj_apply, truncExpVec_apply]; exact primeExpFinsupp_nonneg n i.val
    have hle_sum : (lowExpProj hr (truncExpVec R n) i).natAbs ≤
        ∑ j : Fin R, (truncExpVec R n j).natAbs := by
      rw [lowExpProj_apply]
      exact Finset.single_le_sum (f := fun j : Fin R ↦ (truncExpVec R n j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨i.val, lt_of_lt_of_le i.isLt hr⟩ : Fin R))
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnN).trans (Nat.floor_le hx_pos.le)
    have hle_M : (lowExpProj hr (truncExpVec R n) i).natAbs ≤ M_max :=
      hle_sum.trans ((hR_cf_of_mem n hn).symm ▸ cardFactors_le_two_mul_log hn1 hnx)
    exact ⟨hnn, by omega⟩
  have hA₀_card : (A₀.card : ℝ) ≤ ((M_max + 1 : ℕ) : ℝ) ^ r₀ := by
    have hpi : (Fintype.piFinset fun _ : Fin r₀ ↦ Finset.Icc (0 : ℤ) (M_max : ℤ)).card =
        (M_max + 1) ^ r₀ := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hsub_eq : Finset.Icc (0 : ℤ) (M_max : ℤ) =
          (Finset.Icc 0 M_max).map ⟨Int.ofNat, fun _ _ ↦ Int.ofNat.inj⟩ := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_map]
        exact ⟨fun ⟨h0, hk⟩ ↦ ⟨k.toNat, ⟨Nat.zero_le _, by omega⟩, Int.toNat_of_nonneg h0⟩,
          fun ⟨m, ⟨_, hm⟩, heq⟩ ↦ by
            subst heq; exact ⟨Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩⟩
      rw [hsub_eq, Finset.card_map, Nat.card_Icc, Nat.sub_zero]
    exact_mod_cast (Finset.card_le_card hA₀_sub).trans hpi.le
  have hpref_exp : (A₀.card : ℝ) * ((M_max + 1 : ℕ) : ℝ) ≤ Real.exp (4 * δ * L) := by
    have hM_le : ((M_max + 1 : ℕ) : ℝ) ≤ 4 * lx := by
      have hfl : (M_max : ℝ) ≤ 2 * lx := Nat.floor_le (by positivity)
      push_cast; linarith only [hfl, hlx_ge1]
    have hr₀_le : (r₀ : ℝ) + 1 ≤ 2 * δ * S := by
      have hr₀_nat : (r₀ : ℝ) ≤ y₀ :=
        (by exact_mod_cast primeCounting_le_self N₀ : (r₀ : ℝ) ≤ N₀).trans
          (Nat.floor_le (by linarith only [hy₀4]))
      dsimp [y₀] at hr₀_nat
      linarith only [hr₀_nat, hy₀4]
    have hlog4lx : Real.log (4 * lx) ≤ 2 * llx := by
      rw [Real.log_mul (by norm_num) hlx_pos.ne']
      have hl4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num; linarith only [Real.log_two_lt_d9]
      linarith only [hl4, hllx_ge16]
    calc (A₀.card : ℝ) * ((M_max + 1 : ℕ) : ℝ)
        ≤ ((M_max + 1 : ℕ) : ℝ) ^ r₀ * ((M_max + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hA₀_card (Nat.cast_nonneg _)
      _ = ((M_max + 1 : ℕ) : ℝ) ^ (r₀ + 1) := (pow_succ _ _).symm
      _ ≤ (4 * lx) ^ (r₀ + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _
      _ = Real.exp (((r₀ : ℝ) + 1) * Real.log (4 * lx)) := by
          rw [← Real.rpow_natCast (4 * lx) (r₀ + 1), Real.rpow_def_of_pos (by positivity),
            Nat.cast_add, Nat.cast_one, mul_comm]
      _ ≤ Real.exp ((2 * δ * S) * (2 * llx)) := by
          apply Real.exp_le_exp.mpr
          have hlog4lx_nn : 0 ≤ Real.log (4 * lx) := Real.log_nonneg (by linarith only [hlx_ge1])
          exact mul_le_mul hr₀_le hlog4lx hlog4lx_nn (by positivity)
      _ = Real.exp (4 * δ * L) := by congr 1; rw [hL_eq]; ring
  set T_exp : ℝ := √x * Real.exp (-(1 / √2 - δ) * L)
  have hSid_le : dirichletSidonConstant J ≤ √x * Real.exp (-(1 / √2 - 5 * δ) * L) := by
    rw [dirichletSidonConstant_eq_torus_sidonConstant hR_supp,
      sidonConstant_le_iff (by positivity)]
    intro p
    set q : C(Fin R → Circle, ℂ) := p.val
    set M : ℝ := ‖p‖
    have hM : 0 ≤ M := norm_nonneg p
    let χOf : (Fin R → ℤ) → PontryaginDual (Fin R → Circle) :=
      fun α ↦ PaperLib.PontryaginDual.piChar fun j ↦ zpowHom (α j)
    let c : (Fin R → ℤ) → ℂ := fun α ↦ fourierCoeff q (χOf α)
    have hcoeff_sum : ∑ γ ∈ torusSpectrum J_vec,
        ‖fourierCoeff (p : C(Fin R → Circle, ℂ)) γ‖ = ∑ α ∈ J_vec, ‖c α‖ := by
      change ∑ γ ∈ torusSpectrum J_vec, ‖fourierCoeff q γ‖ = _
      rw [torusSpectrum_def, Finset.sum_map]; rfl
    have htorus : ∀ z : Fin R → Circle, ‖evalTorusPoly J_vec c (fun j ↦ (z j : ℂ))‖ ≤ M :=
      fun z ↦ by
        have hp_eq : q = ∑ γ ∈ torusSpectrum J_vec,
            fourierCoeff q γ • PontryaginDual.toContinuousMap γ :=
          PaperLib.PontryaginDual.eq_sum_fourierCoeff_of_mem_trigPolySubmodule p.property
        have hqz : evalTorusPoly J_vec c (fun j ↦ (z j : ℂ)) = q z := by
          rw [evalTorusPoly_circle J_vec hJ_nn]
          conv_rhs => rw [hp_eq, torusSpectrum_def]
          simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
            PontryaginDual.toContinuousMap_apply, smul_eq_mul, Finset.sum_map,
            Function.Embedding.coeFn_mk]
          refine Finset.sum_congr rfl fun α _ ↦ congrArg (c α * ·) ?_
          rw [PaperLib.PontryaginDual.piChar_apply]
          simp only [zpowHom_apply]
          change _ = Circle.coeHom (∏ j : Fin R, z j ^ α j)
          rw [map_prod]
          exact Finset.prod_congr rfl fun j _ ↦ (Circle.coe_zpow (z j) (α j)).symm
        rw [hqz]; exact q.norm_coe_le_norm z
    have hslice_bd : ∀ α₀ ∈ A₀,
        ∑ α ∈ J_vec.filter (fun α ↦ lowExpProj hr α = α₀), ‖c α‖ ≤
          ((M_max + 1 : ℕ) : ℝ) * (T_exp * M) := fun α₀ _ ↦ by
      let c_slice : (Fin (R - r₀) → ℤ) → ℂ := fun β ↦
        if spliceExpVec r₀ R α₀ β ∈ J_vec then c (spliceExpVec r₀ R α₀ β) else 0
      have hslice_eq : ∑ α ∈ J_vec.filter (fun α ↦ lowExpProj hr α = α₀), ‖c α‖ =
          ∑ β ∈ (torusAnalyticL1Ball M_max (R - r₀)).filter
            (fun β ↦ spliceExpVec r₀ R α₀ β ∈ J_vec), ‖c_slice β‖ := by
        refine Finset.sum_bij (fun α _ ↦ highExpProj hr α)
          (fun α hα ↦ Finset.mem_filter.mpr
            ⟨hJ_high_ball α (Finset.mem_filter.mp hα).1, by
              rw [← (Finset.mem_filter.mp hα).2, spliceExpVec_low_high]
              exact (Finset.mem_filter.mp hα).1⟩)
          (fun α₁ hα₁ α₂ hα₂ hhigh ↦ by
            rw [← spliceExpVec_low_high hr α₁, ← spliceExpVec_low_high hr α₂,
              (Finset.mem_filter.mp hα₁).2, (Finset.mem_filter.mp hα₂).2, hhigh])
          (fun β hβ ↦ ⟨spliceExpVec r₀ R α₀ β,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hβ).2, lowExpProj_splice hr α₀ β⟩,
            highExpProj_splice hr α₀ β⟩)
          (fun α hα ↦ by
            dsimp only [c_slice]
            rw [← (Finset.mem_filter.mp hα).2, spliceExpVec_low_high]
            simp only [(Finset.mem_filter.mp hα).1, ↓reduceIte])
      have hdeg_map : Set.MapsTo (fun β : Fin (R - r₀) → ℤ ↦ ∑ j : Fin (R - r₀), (β j).natAbs)
          ((torusAnalyticL1Ball M_max (R - r₀)).filter (fun β ↦ spliceExpVec r₀ R α₀ β ∈ J_vec) :
            Set (Fin (R - r₀) → ℤ)) (Finset.range (M_max + 1)) := fun β hβ ↦ by
        rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
        exact (mem_torusAnalyticL1Ball_iff_natAbs.mp (Finset.mem_filter.mp hβ).1).2
      have hball_bd := low_prime_slice_bound hr hJ_nn hJ_high_ball c htorus α₀
      have hk_bd : ∀ k ∈ Finset.range (M_max + 1),
          ∑ β ∈ ((torusAnalyticL1Ball M_max (R - r₀)).filter
            (fun β ↦ spliceExpVec r₀ R α₀ β ∈ J_vec)).filter
              (fun β ↦ ∑ j : Fin (R - r₀), (β j).natAbs = k), ‖c_slice β‖ ≤ T_exp * M :=
        fun k hk ↦ slice_sphere_coeff_sum_le hx4 hy₀4 rfl rfl hllx_ge16 hllx_ge192 hδ_pos
          hδ_le_qtr rfl hL_eq hSL_eq hL_le_half_lx hS_pos hL_pos hlogS_lb hlog_w_lb
          rfl rfl rfl hr hJ_card_x α₀ c_slice hM hball_bd hk
      rw [hslice_eq, ← Finset.sum_fiberwise_of_maps_to hdeg_map]
      calc ∑ k ∈ Finset.range (M_max + 1),
              ∑ β ∈ ((torusAnalyticL1Ball M_max (R - r₀)).filter
                (fun β ↦ spliceExpVec r₀ R α₀ β ∈ J_vec)).filter
                  (fun β ↦ ∑ j : Fin (R - r₀), (β j).natAbs = k), ‖c_slice β‖
          ≤ ∑ _k ∈ Finset.range (M_max + 1), T_exp * M := Finset.sum_le_sum hk_bd
        _ = ((M_max + 1 : ℕ) : ℝ) * (T_exp * M) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hcoeff_sum, ← Finset.sum_fiberwise_of_maps_to
      (fun α hα ↦ Finset.mem_image_of_mem (lowExpProj hr) hα)]
    calc ∑ α₀ ∈ A₀, ∑ α ∈ J_vec.filter (fun α ↦ lowExpProj hr α = α₀), ‖c α‖
        ≤ ∑ _α₀ ∈ A₀, ((M_max + 1 : ℕ) : ℝ) * (T_exp * M) := Finset.sum_le_sum hslice_bd
      _ = ((A₀.card : ℝ) * ((M_max + 1 : ℕ) : ℝ)) * (T_exp * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Real.exp (4 * δ * L) * (T_exp * M) :=
          mul_le_mul_of_nonneg_right hpref_exp (mul_nonneg (by positivity) hM)
      _ = √x * Real.exp (-(1 / √2 - 5 * δ) * L) * M := by
          dsimp [T_exp]
          rw [show Real.exp (4 * δ * L) * (√x * Real.exp (-(1 / √2 - δ) * L) * M) =
            √x * (Real.exp (4 * δ * L) * Real.exp (-(1 / √2 - δ) * L)) * M by ring,
            ← Real.exp_add]
          congr 3; ring
  have hSid_pos : 0 < dirichletSidonConstant J :=
    zero_lt_one.trans_le (dirichletSidonConstant_bounds_of_nonempty hJ_pos hJ_ne).1
  have hexp_le : Real.exp ((1 / √2 - 5 * δ) * L) ≤ √x / dirichletSidonConstant J := by
    rw [le_div_iff₀ hSid_pos]
    calc Real.exp ((1 / √2 - 5 * δ) * L) * dirichletSidonConstant J
        ≤ Real.exp ((1 / √2 - 5 * δ) * L) * (√x * Real.exp (-(1 / √2 - 5 * δ) * L)) :=
          mul_le_mul_of_nonneg_left hSid_le (Real.exp_pos _).le
      _ = √x * (Real.exp ((1 / √2 - 5 * δ) * L) * Real.exp (-((1 / √2 - 5 * δ) * L))) := by
          rw [neg_mul]; ring
      _ = √x := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hlog_ge : (1 / √2 - 5 * δ) * L ≤ Real.log (√x / dirichletSidonConstant J) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have hdiv_ge : 1 / √2 - 5 * δ ≤ Real.log (√x / dirichletSidonConstant J) / L :=
    (le_div_iff₀ hL_pos).mpr hlog_ge
  exact (sub_le_sub_left h5δ_le_ε (1 / √2)).trans hdiv_ge

/-- **Defant–Frerick–Ortega-Cerdà–Ounaïes–Seip full-interval Dirichlet Sidon asymptotic**:
$$\lim_{x \to \infty}
  \frac{\log\bigl(\sqrt{x} / \mathrm{Sid}_{\mathrm{Dir}}(\{1, \dots, \lfloor x \rfloor\})\bigr)}
       {\sqrt{\log x \log\log x}}
  = \frac{1}{\sqrt{2}}.$$ -/
theorem dirichlet_sidon_asymptotic :
    Tendsto (fun x : ℝ ↦
      Real.log (√x / dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊)) /
        √(Real.log x * Real.log (Real.log x)))
      atTop (𝓝 (1 / √2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev_lo := dirichlet_sidon_lower_eventually (half_pos hε)
  have hev_hi := dirichlet_sidon_upper_eventually (half_pos hε)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hev_lo.and hev_hi)
  refine ⟨M, fun x hx ↦ ?_⟩
  obtain ⟨hup, hlo⟩ := hM x hx
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end SteinhausMultiplicative

end

end
