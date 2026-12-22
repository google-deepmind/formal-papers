module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.PDE.Spectrum.Basic

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Positive Zeros of Integer-Order Bessel Functions and Unit-Disk Dirichlet Eigenmodes

Extension of `PaperLib.Analysis.RadonTransform.BesselZero` (order `0`) and
`PaperLib.Analysis.SpecialFunctions.Bessel` to arbitrary `n : ℕ`, with the polar Laplacian
identity, globally smooth Cartesian Bessel eigenmodes on `ℝ²`, and Dirichlet eigenvalues in
`TauCeti.PDE`.
-/

@[expose] public section
noncomputable section

open Filter Set TopologicalSpace
open Complex (I)
open scoped Nat Topology Real ContDiff InnerProductSpace Laplacian Gradient

namespace Real

/-! ### Reduced hypergeometric factor `besselJReduced` -/

/-- Reduced entire factor `besselJReduced n w = Re(₀F̃₁(; n + 1; -w / 4))` of `Real.besselJ n`. -/
def besselJReduced (n : ℕ) (w : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {(n : ℂ) + 1} (-(w : ℂ) / 4)).re

/-- Unfolding formula for `Real.besselJReduced`. -/
lemma besselJReduced_def (n : ℕ) (w : ℝ) :
    besselJReduced n w = (Complex.regularizedHGFun 0 {(n : ℂ) + 1} (-(w : ℂ) / 4)).re := rfl

/-- Value at the origin: `besselJReduced n 0 = (n!)⁻¹`. -/
@[simp, grind =] theorem besselJReduced_zero (n : ℕ) : besselJReduced n 0 = (n ! : ℝ)⁻¹ := by
  rw [besselJReduced, Complex.ofReal_zero, neg_zero, zero_div,
    show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ) : ℂ)) by push_cast; ring,
    Complex.regularizedHGFun_zero_singleton_ofReal_zero_re, Gamma_nat_eq_factorial]

/-- Factorization `J_n(r) = (r / 2)^n * besselJReduced n (r^2)` for all `n : ℕ` and `r : ℝ`. -/
theorem besselJ_natCast_eq_pow_mul_besselJReduced (n : ℕ) (r : ℝ) :
    besselJ (n : ℝ) r = (r / 2) ^ n * besselJReduced n (r ^ 2) := by
  rw [besselJ_eq_rpow_mul, rpow_natCast, besselJReduced,
    show (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 by push_cast; ring,
    show ((-((r / 2) ^ 2) : ℝ) : ℂ) = -((r ^ 2 : ℝ) : ℂ) / 4 by push_cast; ring]

/-- Real analyticity of `Real.besselJReduced n` everywhere on `ℝ`. -/
theorem analyticAt_besselJReduced (n : ℕ) (w : ℝ) : AnalyticAt ℝ (besselJReduced n) w := by
  let L : ℝ →L[ℝ] ℂ := (-(1 / 4 : ℝ)) • Complex.ofRealCLM
  rw [show besselJReduced n = fun y : ℝ ↦
      Complex.reCLM (Complex.regularizedHGFun 0 {(n : ℂ) + 1} (L y)) from funext fun y ↦ by
    simp only [besselJReduced, L, Complex.reCLM_apply, smul_apply, Complex.ofRealCLM_apply,
      Complex.real_smul]; congr 2; push_cast; ring]
  exact (Complex.reCLM.analyticAt _).comp
    (((Complex.analyticAt_regularizedHGFun_zero (L w)).restrictScalars).comp (L.analyticAt w))

/-- Smoothness (`C^∞`) of `Real.besselJReduced n` on all of `ℝ`. -/
@[fun_prop] theorem contDiff_besselJReduced (n : ℕ) : ContDiff ℝ ∞ (besselJReduced n) :=
  AnalyticOnNhd.contDiff fun w _ ↦ analyticAt_besselJReduced n w

private lemma hasDerivAt_regZeroSingleton (b w : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(y : ℂ) / 4)).re)
      (-(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 4) w := by
  have hq : HasDerivAt (fun y : ℝ ↦ -y / 4) (-1 / 4) w := by
    simpa [neg_div] using ((hasDerivAt_id' w).neg.div_const 4)
  refine (((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b (-w / 4)).comp w hq
    ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_apply]; congr 2; push_cast; ring)).congr_deriv ?_
  rw [show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring]; ring

/-- Differential equation `4 w φ''(w) + 4 (n + 1) φ'(w) + φ(w) = 0` for `besselJReduced n`. -/
theorem besselJReduced_ode (n : ℕ) (w : ℝ) :
    4 * w * deriv (deriv (besselJReduced n)) w + 4 * ((n : ℝ) + 1) * deriv (besselJReduced n) w +
      besselJReduced n w = 0 := by
  set b : ℝ := (n : ℝ) + 1
  have hfun : (fun z : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(z : ℂ) / 4)).re) =
      besselJReduced n := funext fun z ↦ by rw [besselJReduced]; congr 2; simp [b]
  have hd1 (y : ℝ) : deriv (besselJReduced n) y =
      -(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re / 4 :=
    (hfun ▸ hasDerivAt_regZeroSingleton b y).deriv
  have hd2 : HasDerivAt (deriv (besselJReduced n))
      ((Complex.regularizedHGFun 0 {((b + 2 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 16) w :=
    (show deriv (besselJReduced n) = fun y : ℝ ↦
        (-(1 / 4 : ℝ)) * (Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re from
      funext fun y ↦ by rw [hd1]; ring) ▸
    ((hasDerivAt_regZeroSingleton (b + 1) w).const_mul (-(1 / 4 : ℝ))).congr_deriv
      (by rw [show b + 1 + 1 = b + 2 by ring]; ring)
  have hc := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (b : ℂ) (-(w : ℂ) / 4))
  rw [Complex.add_re, Complex.re_ofReal_mul,
    show (-(w : ℂ) / 4) = ((-w / 4 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) + 2 = ((b + 2 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring] at hc
  rw [hd2.deriv, hd1 w, ← congrFun hfun w, hc]; dsimp only [b]; ring

/-! ### Liouville normal form and Sturm–Picone oscillation for `Real.besselJ n` -/

/-- Smoothness (`C^∞`) of `r ↦ √r * J_n(r)` on `(0, ∞)` for every `n : ℕ`. -/
theorem contDiffOn_sqrt_mul_besselJ_natCast (n : ℕ) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ √r * besselJ (n : ℝ) r) (Ioi 0) :=
  (show ContDiffOn ℝ ∞ sqrt (Ioi 0) from fun _ (hr : 0 < _) ↦
    (contDiffAt_sqrt hr.ne').contDiffWithinAt).mul (contDiff_besselJ_natCast n).contDiffOn

private lemma hasDerivAt_sqrt_mul_besselJ_natCast (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ √y * besselJ (n : ℝ) y)
      (1 / (2 * √r) * besselJ (n : ℝ) r + √r * deriv (besselJ (n : ℝ)) r) r :=
  (hasDerivAt_sqrt hr.ne').mul (analyticAt_besselJ_natCast n r).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_sqrt_mul_besselJ_natCast (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y) * besselJ (n : ℝ) y + √y * deriv (besselJ (n : ℝ)) y)
      (-(1 - (4 * (n : ℝ) ^ 2 - 1) / (4 * r ^ 2)) * (√r * besselJ (n : ℝ) r)) r := by
  have hs : √r ≠ 0 := (sqrt_pos.mpr hr).ne'
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * r * √r))) r := by
    refine ((((hasDerivAt_sqrt hr.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ one_div (2 * √y))).congr_deriv ?_
    field_simp [hr.ne', hs]; rw [sq_sqrt hr.le]; ring
  refine ((hd_inv.mul (analyticAt_besselJ_natCast n r).differentiableAt.hasDerivAt).add
    ((hasDerivAt_sqrt hr.ne').mul
      (analyticAt_besselJ_natCast n r).deriv.differentiableAt.hasDerivAt)).congr_deriv ?_
  have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) r; rw [Int.cast_natCast] at ho
  field_simp [hr.ne', hs]; rw [sq_sqrt hr.le]; linear_combination 8 * r * ho

/-- **Liouville normal-form ODE** for `u(r) = √r J_n(r)` on `(0, ∞)`. -/
theorem sqrt_mul_besselJ_natCast_liouville_ode (n : ℕ) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv 2 (fun y : ℝ ↦ √y * besselJ (n : ℝ) y) r +
      (1 - (4 * (n : ℝ) ^ 2 - 1) / (4 * r ^ 2)) * (√r * besselJ (n : ℝ) r) = 0 := by
  have h1 : deriv (fun y : ℝ ↦ √y * besselJ (n : ℝ) y) =ᶠ[𝓝 r]
      fun y : ℝ ↦ 1 / (2 * √y) * besselJ (n : ℝ) y + √y * deriv (besselJ (n : ℝ)) y :=
    eventually_of_mem (Ioi_mem_nhds hr) fun y hy ↦ (hasDerivAt_sqrt_mul_besselJ_natCast n hy).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    ((hasDerivAt_deriv_sqrt_mul_besselJ_natCast n hr).congr_of_eventuallyEq h1).deriv]; ring

private lemma sturm_picone_contradiction (n : ℕ) {a σ : ℝ} (ha : 0 < a)
    (hna_ge : (n : ℝ) * √2 ≤ a) (hpos : ∀ r ∈ Icc a (a + √2 * π), 0 ≤ σ * besselJ (n : ℝ) r)
    (ha_pos : 0 < σ * besselJ (n : ℝ) a) : False := by
  have hs2 : 0 < √2 := sqrt_pos.mpr zero_lt_two
  have hab : a ≤ a + √2 * π := by nlinarith [pi_pos, hs2]
  let W : ℝ → ℝ := fun y ↦ σ *
    ((1 / (2 * √y) * besselJ (n : ℝ) y + √y * deriv (besselJ (n : ℝ)) y) * sin ((y - a) / √2) -
      (√y * besselJ (n : ℝ) y) * ((1 / √2) * cos ((y - a) / √2)))
  let W' : ℝ → ℝ := fun y ↦ -((2 * y ^ 2 - (4 * (n : ℝ) ^ 2 - 1)) / (4 * y ^ 2)) *
    √y * (σ * besselJ (n : ℝ) y) * sin ((y - a) / √2)
  have hW_deriv : ∀ r ∈ uIcc a (a + √2 * π), HasDerivAt W (W' r) r := by
    rw [uIcc_of_le hab]; intro r hr
    have hr0 : 0 < r := ha.trans_le hr.1
    have hsin : HasDerivAt (fun y : ℝ ↦ sin ((y - a) / √2)) ((1 / √2) * cos ((r - a) / √2)) r :=
      ((((hasDerivAt_id' r).sub_const a).div_const √2).sin).congr_deriv (by ring)
    have hcos : HasDerivAt (fun y : ℝ ↦ (1 / √2) * cos ((y - a) / √2))
        (-(1 / 2) * sin ((r - a) / √2)) r := by
      refine (((((hasDerivAt_id' r).sub_const a).div_const √2).cos).const_mul (1 / √2)).congr_deriv
        (by field_simp; rw [sq_sqrt zero_le_two]; ring)
    refine ((((hasDerivAt_deriv_sqrt_mul_besselJ_natCast n hr0).mul hsin).sub
      ((hasDerivAt_sqrt_mul_besselJ_natCast n hr0).mul hcos)).const_mul σ).congr_deriv ?_
    dsimp only [W']; field_simp [hr0.ne']; ring
  have hW'_cont : ContinuousOn W' (Icc a (a + √2 * π)) :=
    (((ContinuousOn.neg (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun r (hr : r ∈ Icc a (a + √2 * π)) ↦
        mul_ne_zero four_ne_zero (pow_ne_zero 2 (ha.trans_le hr.1).ne'))).mul
      continuous_sqrt.continuousOn).mul (continuous_const.mul (continuous_besselJ_natCast n)
      ).continuousOn).mul (by fun_prop)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv
    (hW'_cont.intervalIntegrable_of_Icc hab)
  rw [show W (a + √2 * π) - W a = (1 / √2) * (√(a + √2 * π) * (σ * besselJ (n : ℝ) (a + √2 * π)) +
      √a * (σ * besselJ (n : ℝ) a)) by
    dsimp only [W]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs2.ne', sub_self, zero_div,
      sin_pi, cos_pi, sin_zero, cos_zero]; ring, intervalIntegral.integral_of_le hab] at hftc
  have hrhs : 0 < (1 / √2) * (√(a + √2 * π) * (σ * besselJ (n : ℝ) (a + √2 * π)) +
      √a * (σ * besselJ (n : ℝ) a)) := mul_pos (one_div_pos.mpr hs2) (add_pos_of_nonneg_of_pos
    (mul_nonneg (sqrt_nonneg _) (hpos _ ⟨hab, le_rfl⟩)) (mul_pos (sqrt_pos.mpr ha) ha_pos))
  have hlhs : ∫ r in Ioc a (a + √2 * π), W' r ≤ 0 := by
    refine MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun r hr ↦ ?_
    have hsq_le : ((n : ℝ) * √2) ^ 2 ≤ r ^ 2 := sq_le_sq'
      (by linarith [mul_nonneg (Nat.cast_nonneg n) hs2.le, ha.trans hr.1]) (hna_ge.trans hr.1.le)
    rw [mul_pow, sq_sqrt zero_le_two] at hsq_le
    have h1 : 0 ≤ (2 * r ^ 2 - (4 * (n : ℝ) ^ 2 - 1)) / (4 * r ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ sin ((r - a) / √2) := sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg (by linarith [hr.1]) hs2.le) ((div_le_iff₀ hs2).mpr (by linarith [hr.2]))
    have h3 := hpos r ⟨hr.1.le, hr.2⟩
    have h4 : 0 ≤ ((2 * r ^ 2 - (4 * (n : ℝ) ^ 2 - 1)) / (4 * r ^ 2)) *
        √r * (σ * besselJ (n : ℝ) r) * sin ((r - a) / √2) := by positivity
    dsimp only [W']; linarith
  linarith

/-- **Open-interval Sturm–Picone oscillation** for `J_n` on `(a, a + √2 * π)`. -/
theorem exists_besselJ_natCast_zero_mem_Ioo (n : ℕ) {a : ℝ} (ha : 0 < a)
    (hna_ge : (n : ℝ) * √2 ≤ a) (hna : besselJ (n : ℝ) a ≠ 0) :
    ∃ r ∈ Ioo a (a + √2 * π), besselJ (n : ℝ) r = 0 := by
  by_contra! hne
  let σ : ℝ := if 0 < besselJ (n : ℝ) a then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
  have ha_pos : 0 < σ * besselJ (n : ℝ) a := by
    dsimp only [σ]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hna]
  refine sturm_picone_contradiction n ha hna_ge (fun r hr ↦ ?_) ha_pos
  by_contra! hr_neg
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hr.1
    (continuous_const.mul (continuous_besselJ_natCast n) :
      Continuous fun x ↦ σ * besselJ (n : ℝ) x).continuousOn ⟨hr_neg.le, ha_pos.le⟩
  have hc_lt : c < a + √2 * π := lt_of_le_of_ne (hc.2.trans hr.2) fun heq ↦
    hr_neg.ne (by rw [le_antisymm hr.2 (heq ▸ hc.2), ← heq]; exact hc0)
  have hj0 : besselJ (n : ℝ) c = 0 := (mul_eq_zero.mp hc0).resolve_left hσ_ne
  exact (eq_or_lt_of_le hc.1).elim (fun h ↦ hna (h ▸ hj0)) fun hlt ↦ hne c ⟨hlt, hc_lt⟩ hj0

/-- **Sturm–Picone oscillation** for `J_n` on `[a, a + √2 * π]`. -/
theorem exists_besselJ_natCast_zero_mem_Icc (n : ℕ) {a : ℝ} (ha : 0 < a)
    (hna_ge : (n : ℝ) * √2 ≤ a) : ∃ r ∈ Icc a (a + √2 * π), besselJ (n : ℝ) r = 0 :=
  if h0 : besselJ (n : ℝ) a = 0 then
    ⟨a, ⟨le_rfl, by nlinarith [pi_pos, sqrt_pos.mpr zero_lt_two]⟩, h0⟩
  else let ⟨r, hr, hr0⟩ := exists_besselJ_natCast_zero_mem_Ioo n ha hna_ge h0
    ⟨r, Ioo_subset_Icc_self hr, hr0⟩

/-- The set of positive zeros `{r > 0 : J_n(r) = 0}` is unbounded above for every `n : ℕ`. -/
theorem not_bddAbove_posZeros_besselJ_natCast (n : ℕ) :
    ¬ BddAbove {r : ℝ | 0 < r ∧ besselJ (n : ℝ) r = 0} := by
  rintro ⟨M, hM⟩
  set a : ℝ := max (max M 0) ((n : ℝ) * √2) + 1
  have ha : 0 < a := by linarith [le_trans (le_max_right M 0) (le_max_left _ ((n : ℝ) * √2))]
  obtain ⟨r, hr, hr0⟩ := exists_besselJ_natCast_zero_mem_Icc n ha
    (by linarith [le_max_right (max M 0) ((n : ℝ) * √2)])
  exact (lt_of_le_of_lt ((le_max_left M 0).trans (le_max_left _ _)) (by linarith [hr.1])).not_ge
    (hM ⟨ha.trans_le hr.1, hr0⟩)

/-- The set of positive zeros `{r > 0 : J_n(r) = 0}` is infinite for every `n : ℕ`. -/
theorem infinite_posZeros_besselJ_natCast (n : ℕ) :
    {r : ℝ | 0 < r ∧ besselJ (n : ℝ) r = 0}.Infinite :=
  fun hfin ↦ not_bddAbove_posZeros_besselJ_natCast n hfin.bddAbove

/-! ### Isolation, simplicity, and enumeration `Real.besselJNatZero` -/

/-- Zeros of `J_n` are isolated at every `a : ℝ` for every `n : ℕ`. -/
theorem eventually_besselJ_natCast_zero_ne_zero (n : ℕ) (a : ℝ) :
    ∀ᶠ r in 𝓝[≠] a, besselJ (n : ℝ) r ≠ 0 := by
  have han : AnalyticOnNhd ℝ (besselJ (n : ℝ)) univ := fun z _ ↦ analyticAt_besselJ_natCast n z
  refine (han a trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦ ?_
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hzero
  have hred (k : ℕ) : besselJReduced n ((1 / ((k : ℝ) + 1)) ^ 2) = 0 := by
    have hj := heq (mem_univ (1 / ((k : ℝ) + 1)))
    rw [besselJ_natCast_eq_pow_mul_besselJReduced] at hj
    exact (mul_eq_zero.mp hj).resolve_left (pow_ne_zero n (by positivity))
  have h0 : besselJReduced n 0 = 0 := tendsto_nhds_unique
    (((contDiff_besselJReduced n).continuous.tendsto 0).comp
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hred k).symm))
  rw [besselJReduced_zero] at h0
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) h0

/-- Simplicity of positive zeros of `J_n`: if `0 < r` and `J_n(r) = 0`, then `J_n'(r) ≠ 0`. -/
theorem deriv_besselJ_natCast_ne_zero_of_eq_zero (n : ℕ) {r : ℝ} (hr : 0 < r)
    (hz : besselJ (n : ℝ) r = 0) : deriv (besselJ (n : ℝ)) r ≠ 0 := by
  intro hdz
  set C : ℝ := (n : ℝ) ^ 2 / r ^ 2
  let E : ℝ → ℝ := fun t ↦ besselJ (n : ℝ) t ^ 2 + deriv (besselJ (n : ℝ)) t ^ 2
  let F : ℝ → ℝ := fun t ↦ exp (-C * t) * E t
  have hF_deriv : ∀ t ∈ Ici r, HasDerivAt F
      (exp (-C * t) * (-(2 * deriv (besselJ (n : ℝ)) t ^ 2 / t) -
        ((n : ℝ) ^ 2 / t ^ 2) * (besselJ (n : ℝ) t - deriv (besselJ (n : ℝ)) t) ^ 2 -
        (C - (n : ℝ) ^ 2 / t ^ 2) * E t)) t := fun t (ht : r ≤ t) ↦ by
    have hE : HasDerivAt E (-2 * deriv (besselJ (n : ℝ)) t ^ 2 / t +
        2 * ((n : ℝ) ^ 2 / t ^ 2) * besselJ (n : ℝ) t * deriv (besselJ (n : ℝ)) t) t := by
      refine ((((analyticAt_besselJ_natCast n t).differentiableAt.hasDerivAt).pow 2).add
        (((analyticAt_besselJ_natCast n t).deriv.differentiableAt.hasDerivAt).pow 2)
        ).congr_deriv ?_
      have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) t; rw [Int.cast_natCast] at ho
      field_simp [(hr.trans_le ht).ne']; linear_combination 2 * deriv (besselJ (n : ℝ)) t * ho
    have hexp : HasDerivAt (fun y : ℝ ↦ exp (-C * y)) (-C * exp (-C * t)) t :=
      (((hasDerivAt_id' t).const_mul (-C)).exp).congr_deriv (by ring)
    exact (hexp.mul hE).congr_deriv (by dsimp only [E]; ring)
  have hanti : AntitoneOn F (Ici r) := antitoneOn_of_deriv_nonpos (convex_Ici r)
    (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht_le : r ≤ t := interior_subset ht; have ht_pos : 0 < t := hr.trans_le ht_le
      have hC_ge : (n : ℝ) ^ 2 / t ^ 2 ≤ C := by dsimp only [C]; gcongr
      rw [(hF_deriv t ht_le).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by
        have h3 : 0 ≤ (C - (n : ℝ) ^ 2 / t ^ 2) * E t := by
          exact mul_nonneg (sub_nonneg.mpr hC_ge) (by positivity)
        have h1 : 0 ≤ 2 * deriv (besselJ (n : ℝ)) t ^ 2 / t := by positivity
        have h2 : 0 ≤ ((n : ℝ) ^ 2 / t ^ 2) * (besselJ (n : ℝ) t - deriv (besselJ (n : ℝ)) t) ^ 2
          := by positivity
        linarith)
  have hzero_Ioi : ∀ t ∈ Ioi r, besselJ (n : ℝ) t = 0 := fun t (ht : r < t) ↦ by
    have hle : F t ≤ F r := hanti self_mem_Ici ht.le ht.le
    rw [show F r = 0 by simp [F, E, hz, hdz]] at hle
    have hEt : E t ≤ 0 := nonpos_of_mul_nonpos_right hle (exp_pos _)
    nlinarith [sq_nonneg (besselJ (n : ℝ) t), sq_nonneg (deriv (besselJ (n : ℝ)) t)]
  obtain ⟨t, ht⟩ := ((eventually_besselJ_natCast_zero_ne_zero n (r + 1)).and
    (nhdsWithin_le_nhds (eventually_of_mem (Ioi_mem_nhds (lt_add_one r)) hzero_Ioi))).exists
  exact ht.1 ht.2

private lemma sInf_besselJ_natCast_gt_spec (n : ℕ) (a : ℝ) :
    a < sInf {r : ℝ | a < r ∧ besselJ (n : ℝ) r = 0} ∧
      besselJ (n : ℝ) (sInf {r : ℝ | a < r ∧ besselJ (n : ℝ) r = 0}) = 0 := by
  let S : Set ℝ := {r : ℝ | a < r ∧ besselJ (n : ℝ) r = 0}
  have hne : S.Nonempty := by
    set b : ℝ := max (max a 0) ((n : ℝ) * √2) + 1
    have hb : 0 < b := by linarith [le_trans (le_max_right a 0) (le_max_left _ ((n : ℝ) * √2))]
    obtain ⟨r, hr, hr0⟩ := exists_besselJ_natCast_zero_mem_Icc n hb
      (by linarith [le_max_right (max a 0) ((n : ℝ) * √2)])
    exact ⟨r, lt_of_le_of_lt ((le_max_left a 0).trans (le_max_left _ _)) (by linarith [hr.1]), hr0⟩
  have hclos : sInf S ∈ closure S := csInf_mem_closure hne ⟨a, fun _ hx ↦ hx.1.le⟩
  refine ⟨lt_of_le_of_ne (le_csInf hne fun _ hx ↦ hx.1.le) fun heq ↦ ?_,
    ((isClosed_eq (continuous_besselJ_natCast n) continuous_const).closure_subset_iff.mpr
      fun _ (hr : _ ∈ S) ↦ hr.2) hclos⟩
  rw [← heq, Metric.mem_closure_iff] at hclos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_besselJ_natCast_zero_ne_zero n a))
  obtain ⟨y, hyS, hydist⟩ := hclos ε hε
  rw [dist_comm] at hydist; exact hball hydist hyS.1.ne' hyS.2

/-- Increasing enumeration `j_{n, m}` of positive zeros of `J_n`, anchored at `0`. -/
def besselJNatZero (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => sInf {r : ℝ | besselJNatZero n m < r ∧ besselJ (n : ℝ) r = 0}

/-- Unfolding formula for `Real.besselJNatZero`. -/
lemma besselJNatZero_def (n m : ℕ) : besselJNatZero n m = match m with
    | 0 => 0 | k + 1 => sInf {r : ℝ | besselJNatZero n k < r ∧ besselJ (n : ℝ) r = 0} := by
  cases m <;> rfl

/-- Anchor value `besselJNatZero n 0 = 0`. -/
@[simp, grind =] theorem besselJNatZero_zero (n : ℕ) : besselJNatZero n 0 = 0 := rfl

/-- Step recurrence `besselJNatZero n (m + 1) = sInf {r | besselJNatZero n m < r ∧ J_n(r) = 0}`. -/
@[simp, grind =] theorem besselJNatZero_succ (n m : ℕ) :
    besselJNatZero n (m + 1) = sInf {r : ℝ | besselJNatZero n m < r ∧ besselJ (n : ℝ) r = 0} := rfl

/-- Strict monotonicity of `m ↦ Real.besselJNatZero n m` for every `n : ℕ`. -/
theorem strictMono_besselJNatZero (n : ℕ) : StrictMono (besselJNatZero n) :=
  strictMono_nat_of_lt_succ fun m ↦ (sInf_besselJ_natCast_gt_spec n (besselJNatZero n m)).1

/-- Strict positivity `0 < Real.besselJNatZero n m` for every `n : ℕ` and `m ≥ 1`. -/
theorem besselJNatZero_pos (n : ℕ) {m : ℕ} (hm : 1 ≤ m) : 0 < besselJNatZero n m := by
  simpa [besselJNatZero_zero] using strictMono_besselJNatZero n (Nat.pos_of_ne_zero (by omega))

/-- Every `Real.besselJNatZero n m` (`m ≥ 1`) is a root of `J_n`. -/
@[simp, grind =] theorem besselJ_besselJNatZero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    besselJ (n : ℝ) (besselJNatZero n m) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact (sInf_besselJ_natCast_gt_spec n (besselJNatZero n k)).2

/-- Every `Real.besselJNatZero n m` (`m ≥ 1`) is a simple root: `J_n'(j_{n, m}) ≠ 0`. -/
theorem deriv_besselJ_besselJNatZero_ne_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    deriv (besselJ (n : ℝ)) (besselJNatZero n m) ≠ 0 :=
  deriv_besselJ_natCast_ne_zero_of_eq_zero n (besselJNatZero_pos n hm) (besselJ_besselJNatZero n hm)

/-- Divergence `lim_{m → ∞} j_{n, m} = ∞` for every `n : ℕ`. -/
theorem tendsto_besselJNatZero_atTop (n : ℕ) : Tendsto (besselJNatZero n) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  suffices ∃ m : ℕ, B ≤ besselJNatZero n m from
    let ⟨m, hm⟩ := this; ⟨m, fun k hk ↦ hm.trans ((strictMono_besselJNatZero n).monotone hk)⟩
  by_contra! hlt
  have hbdd : BddAbove (range (besselJNatZero n)) := ⟨B, forall_mem_range.mpr fun m ↦ (hlt m).le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (eventually_besselJ_natCast_zero_ne_zero n (⨆ m : ℕ, besselJNatZero n m)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_atTop_ciSup (strictMono_besselJNatZero n).monotone hbdd)) ε hε
  exact hball (hN (N + 1) (by omega))
    (lt_of_lt_of_le (strictMono_besselJNatZero n (Nat.lt_succ_self (N + 1)))
      (le_ciSup hbdd (N + 2))).ne (besselJ_besselJNatZero n (by omega))

/-- Positive zeros of `J_n` are precisely `besselJNatZero n m` (`m ≥ 1`). -/
theorem besselJ_natCast_eq_zero_iff_exists_besselJNatZero (n : ℕ) {r : ℝ} (hr : 0 < r) :
    besselJ (n : ℝ) r = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ r = besselJNatZero n m := by
  refine ⟨fun hfr ↦ ?_, fun ⟨m, hm, hrm⟩ ↦ hrm ▸ besselJ_besselJNatZero n hm⟩
  by_contra! hnot
  have hlt_all : ∀ m : ℕ, besselJNatZero n m < r := fun m ↦ by
    induction m with
    | zero => simpa [besselJNatZero_zero] using hr
    | succ m ih =>
      exact lt_of_le_of_ne (csInf_le ⟨besselJNatZero n m, fun _ hy ↦ hy.1.le⟩ ⟨ih, hfr⟩)
        (hnot (m + 1) (by omega)).symm
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJNatZero_atTop n)) r
  exact (hlt_all N).not_ge (hN N le_rfl)

/-- For every `n : ℕ` and `R : ℝ`, `J_n` has only finitely many positive zeros in `(0, R]`. -/
theorem finite_posZeros_besselJ_natCast_inter_Ioc (n : ℕ) (R : ℝ) :
    ({r : ℝ | 0 < r ∧ besselJ (n : ℝ) r = 0} ∩ Ioc 0 R).Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJNatZero_atTop n)) (R + 1)
  refine ((finite_lt_nat N).image (besselJNatZero n)).subset fun r ⟨hr, _, hrR⟩ ↦ ?_
  obtain ⟨m, _, rfl⟩ := (besselJ_natCast_eq_zero_iff_exists_besselJNatZero n hr.1).mp hr.2
  exact ⟨m, lt_of_not_ge fun hm ↦ by linarith [hN m hm], rfl⟩

/-- Uniqueness of `Real.besselJNatZero n` among strictly increasing enumerations anchored at `0`. -/
theorem eq_besselJNatZero_of_strictMono (n : ℕ) {s : ℕ → ℝ} (hs_mono : StrictMono s)
    (hs0 : s 0 = 0) (hs_exhaust : ∀ r > 0, besselJ (n : ℝ) r = 0 ↔ ∃ m ≥ 1, r = s m) :
    s = besselJNatZero n := by
  have hrange : ∀ (f : ℕ → ℝ), StrictMono f → f 0 = 0 →
      (∀ r > 0, besselJ (n : ℝ) r = 0 ↔ ∃ m ≥ 1, r = f m) →
      range f = insert 0 {r : ℝ | 0 < r ∧ besselJ (n : ℝ) r = 0} := fun f hf_mono hf0 hf_ex ↦ by
    ext r; simp only [mem_range, mem_insert_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ (Nat.eq_zero_or_pos m).elim (fun h ↦ Or.inl (h ▸ hf0))
        fun h ↦ Or.inr ⟨hf0 ▸ hf_mono h, (hf_ex _ (hf0 ▸ hf_mono h)).mpr ⟨m, h, rfl⟩⟩,
      fun h ↦ h.elim (fun h ↦ ⟨0, hf0.trans h.symm⟩) fun ⟨hr, hfr⟩ ↦
        let ⟨m, _, hm⟩ := (hf_ex r hr).mp hfr; ⟨m, hm.symm⟩⟩
  exact (hs_mono.range_inj_of_wellFoundedLT (strictMono_besselJNatZero n)).mp <| by
    rw [hrange s hs_mono hs0 hs_exhaust, hrange (besselJNatZero n) (strictMono_besselJNatZero n)
      (besselJNatZero_zero n) fun _ hr ↦ besselJ_natCast_eq_zero_iff_exists_besselJNatZero n hr]

/-- Compatibility at order `0`: `Real.besselJNatZero 0 = Real.besselJZero`. -/
theorem besselJNatZero_zero_eq_besselJZero : besselJNatZero 0 = besselJZero :=
  eq_besselJZero_of_strictMono (strictMono_besselJNatZero 0) (besselJNatZero_zero 0)
    fun _ hr ↦ by simpa using besselJ_natCast_eq_zero_iff_exists_besselJNatZero 0 hr

/-! ### Polar Laplacian identity for Bessel–Fourier modes -/

/-- Radial first derivative `d/dy (J_n(s y))|_{y = r} = s J_n'(s r)`. -/
theorem hasDerivAt_besselJ_natCast_mul (n : ℕ) (s r : ℝ) :
    HasDerivAt (fun y : ℝ ↦ besselJ (n : ℝ) (s * y)) (s * deriv (besselJ (n : ℝ)) (s * r)) r :=
  ((analyticAt_besselJ_natCast n (s * r)).differentiableAt.hasDerivAt.comp r
    (by simpa using (hasDerivAt_id' r).const_mul s)).congr_deriv (mul_comm _ _)

/-- Radial second derivative `d/dy (y ↦ d/dt J_n(s t)|_y)|_{y = r} = s^2 J_n''(s r)`. -/
theorem hasDerivAt_deriv_besselJ_natCast_mul (n : ℕ) (s r : ℝ) :
    HasDerivAt (fun y : ℝ ↦ deriv (fun t : ℝ ↦ besselJ (n : ℝ) (s * t)) y)
      (s ^ 2 * deriv (deriv (besselJ (n : ℝ))) (s * r)) r :=
  (show deriv (fun t : ℝ ↦ besselJ (n : ℝ) (s * t)) =
      fun y : ℝ ↦ s * deriv (besselJ (n : ℝ)) (s * y) from
    funext fun y ↦ (hasDerivAt_besselJ_natCast_mul n s y).deriv) ▸
  (((analyticAt_besselJ_natCast n (s * r)).deriv.differentiableAt.hasDerivAt.comp r
    (by simpa using (hasDerivAt_id' r).const_mul s)).const_mul s).congr_deriv (by ring)

private lemma polarLaplacian_besselJ_mul_aux (n : ℕ) (s : ℝ) {r : ℝ} (hr : 0 < r)
    (g : ℝ → ℝ) (θ : ℝ) (hg1 : ∀ ϕ, DifferentiableAt ℝ g ϕ)
    (hg2 : HasDerivAt (deriv g) (-((n : ℝ) ^ 2) * g θ) θ) :
    deriv (deriv (fun y : ℝ ↦ besselJ (n : ℝ) (s * y) * g θ)) r +
      deriv (fun y : ℝ ↦ besselJ (n : ℝ) (s * y) * g θ) r / r +
      deriv (deriv (fun ϕ : ℝ ↦ besselJ (n : ℝ) (s * r) * g ϕ)) θ / r ^ 2 =
      -s ^ 2 * (besselJ (n : ℝ) (s * r) * g θ) := by
  have hdR (y : ℝ) : deriv (fun z : ℝ ↦ besselJ (n : ℝ) (s * z) * g θ) y =
      deriv (fun z : ℝ ↦ besselJ (n : ℝ) (s * z)) y * g θ :=
    ((hasDerivAt_besselJ_natCast_mul n s y).mul_const (g θ)).deriv.trans
      (by rw [(hasDerivAt_besselJ_natCast_mul n s y).deriv])
  have hdR2 : deriv (deriv (fun z : ℝ ↦ besselJ (n : ℝ) (s * z) * g θ)) r =
      deriv (deriv (fun z : ℝ ↦ besselJ (n : ℝ) (s * z))) r * g θ :=
    funext hdR ▸ ((hasDerivAt_deriv_besselJ_natCast_mul n s r).mul_const (g θ)).deriv.trans
      (by rw [(hasDerivAt_deriv_besselJ_natCast_mul n s r).deriv])
  have hdθ2 : deriv (deriv (fun ψ : ℝ ↦ besselJ (n : ℝ) (s * r) * g ψ)) θ =
      besselJ (n : ℝ) (s * r) * (-((n : ℝ) ^ 2) * g θ) :=
    (show deriv (fun ψ : ℝ ↦ besselJ (n : ℝ) (s * r) * g ψ) = fun ϕ ↦ besselJ (n : ℝ) (s * r) *
      deriv g ϕ from funext fun ϕ ↦ ((hg1 ϕ).hasDerivAt.const_mul _).deriv) ▸
      (hg2.const_mul _).deriv
  have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) (s * r); rw [Int.cast_natCast] at ho
  rw [hdR2, hdR r, hdθ2, (hasDerivAt_deriv_besselJ_natCast_mul n s r).deriv,
    (hasDerivAt_besselJ_natCast_mul n s r).deriv]
  field_simp [hr.ne']; linear_combination g θ * ho

/-- **Polar Laplacian identity (cosine mode)** for `u(r, θ) = J_n(s r) cos(n θ)` on `r > 0`. -/
theorem polarLaplacian_besselJ_mul_cos (n : ℕ) (s : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    deriv (deriv (fun y : ℝ ↦ besselJ (n : ℝ) (s * y) * cos (n * θ))) r +
      deriv (fun y : ℝ ↦ besselJ (n : ℝ) (s * y) * cos (n * θ)) r / r +
      deriv (deriv (fun ϕ : ℝ ↦ besselJ (n : ℝ) (s * r) * cos (n * ϕ))) θ / r ^ 2 =
      -s ^ 2 * (besselJ (n : ℝ) (s * r) * cos (n * θ)) :=
  polarLaplacian_besselJ_mul_aux n s hr (fun ϕ ↦ cos ((n : ℝ) * ϕ)) θ (fun _ ↦ by fun_prop) <|
    (show deriv (fun ψ : ℝ ↦ cos ((n : ℝ) * ψ)) = fun ϕ ↦ -(n : ℝ) * sin ((n : ℝ) * ϕ) from
      funext fun ϕ ↦ by simp [mul_comm]) ▸
    ((((hasDerivAt_id' θ).const_mul (n : ℝ)).sin).const_mul (-(n : ℝ))).congr_deriv (by ring)

/-- **Polar Laplacian identity (sine mode)** for `u(r, θ) = J_n(s r) sin(n θ)` on `r > 0`. -/
theorem polarLaplacian_besselJ_mul_sin (n : ℕ) (s : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    deriv (deriv (fun y : ℝ ↦ besselJ (n : ℝ) (s * y) * sin (n * θ))) r +
      deriv (fun y : ℝ ↦ besselJ (n : ℝ) (s * y) * sin (n * θ)) r / r +
      deriv (deriv (fun ϕ : ℝ ↦ besselJ (n : ℝ) (s * r) * sin (n * ϕ))) θ / r ^ 2 =
      -s ^ 2 * (besselJ (n : ℝ) (s * r) * sin (n * θ)) :=
  polarLaplacian_besselJ_mul_aux n s hr (fun ϕ ↦ sin ((n : ℝ) * ϕ)) θ (fun _ ↦ by fun_prop) <|
    (show deriv (fun ψ : ℝ ↦ sin ((n : ℝ) * ψ)) = fun ϕ ↦ (n : ℝ) * cos ((n : ℝ) * ϕ) from
      funext fun ϕ ↦ by simp [mul_comm]) ▸
    ((((hasDerivAt_id' θ).const_mul (n : ℝ)).cos).const_mul (n : ℝ)).congr_deriv (by ring)

/-! ### Smooth global Cartesian unit-disk Bessel eigenmodes -/

/-- Smooth global Cartesian cosine Bessel eigenmode on `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
def unitDiskBesselCosMode (n : ℕ) (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (s / 2) ^ n * ((⟨p 0, p 1⟩ : ℂ) ^ n).re * besselJReduced n (s ^ 2 * (p 0 ^ 2 + p 1 ^ 2))

/-- Unfolding formula for `Real.unitDiskBesselCosMode`. -/
lemma unitDiskBesselCosMode_def (n : ℕ) (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    unitDiskBesselCosMode n s p = (s / 2) ^ n * ((⟨p 0, p 1⟩ : ℂ) ^ n).re *
      besselJReduced n (s ^ 2 * (p 0 ^ 2 + p 1 ^ 2)) := rfl

/-- Smooth global Cartesian sine Bessel eigenmode on `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
def unitDiskBesselSinMode (n : ℕ) (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (s / 2) ^ n * ((⟨p 0, p 1⟩ : ℂ) ^ n).im * besselJReduced n (s ^ 2 * (p 0 ^ 2 + p 1 ^ 2))

/-- Unfolding formula for `Real.unitDiskBesselSinMode`. -/
lemma unitDiskBesselSinMode_def (n : ℕ) (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    unitDiskBesselSinMode n s p = (s / 2) ^ n * ((⟨p 0, p 1⟩ : ℂ) ^ n).im *
      besselJReduced n (s ^ 2 * (p 0 ^ 2 + p 1 ^ 2)) := rfl

private def diskMode (L : ℂ →L[ℝ] ℝ) (n : ℕ) (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (s / 2) ^ n * L ((Complex.orthonormalBasisOneI.repr.symm p) ^ n) *
    besselJReduced n (s ^ 2 * ‖p‖ ^ 2)

private lemma complex_mk_eq_repr_symm (p : EuclideanSpace ℝ (Fin 2)) :
    (⟨p 0, p 1⟩ : ℂ) = Complex.orthonormalBasisOneI.repr.symm p := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]; exact Complex.ext (by simp) (by simp)

private lemma norm_sq_euclid_two (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma diskMode_re_eq (n : ℕ) (s : ℝ) :
    diskMode Complex.reCLM n s = unitDiskBesselCosMode n s := funext fun p ↦ by
  simp only [diskMode, unitDiskBesselCosMode, Complex.reCLM_apply, complex_mk_eq_repr_symm,
    norm_sq_euclid_two]

private lemma diskMode_im_eq (n : ℕ) (s : ℝ) :
    diskMode Complex.imCLM n s = unitDiskBesselSinMode n s := funext fun p ↦ by
  simp only [diskMode, unitDiskBesselSinMode, Complex.imCLM_apply, complex_mk_eq_repr_symm,
    norm_sq_euclid_two]

/-- Value of `Real.unitDiskBesselCosMode` at `0 : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem unitDiskBesselCosMode_zero_point (n : ℕ) (s : ℝ) :
    unitDiskBesselCosMode n s 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [unitDiskBesselCosMode]
  | succ k => simp [unitDiskBesselCosMode, show (⟨(0 : ℝ), 0⟩ : ℂ) = 0 from Complex.ext rfl rfl]

/-- Value of `Real.unitDiskBesselSinMode` at `0 : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem unitDiskBesselSinMode_zero_point (n : ℕ) (s : ℝ) :
    unitDiskBesselSinMode n s 0 = 0 := by
  cases n with
  | zero => simp [unitDiskBesselSinMode]
  | succ k => simp [unitDiskBesselSinMode, show (⟨(0 : ℝ), 0⟩ : ℂ) = 0 from Complex.ext rfl rfl]

private lemma diskMode_polar (L : ℂ →L[ℝ] ℝ) (n : ℕ) (s r θ : ℝ) :
    diskMode L n s (WithLp.toLp 2 ![r * cos θ, r * sin θ]) =
      besselJ (n : ℝ) (s * r) * L ((cos ((n : ℝ) * θ) : ℂ) + (sin ((n : ℝ) * θ) : ℂ) * I) := by
  have hsq : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * cos_sq_add_sin_sq θ
  have hz : (⟨r * cos θ, r * sin θ⟩ : ℂ) = (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact Complex.ext
      (by rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero])
      (by rw [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_add])
  rw [diskMode, ← complex_mk_eq_repr_symm, norm_sq_euclid_two]
  change (s / 2) ^ n * L ((⟨r * cos θ, r * sin θ⟩ : ℂ) ^ n) *
      besselJReduced n (s ^ 2 * ((r * cos θ) ^ 2 + (r * sin θ) ^ 2)) = _
  rw [hz, mul_pow, ← Complex.exp_natCast_mul,
    show (n : ℂ) * ((θ : ℂ) * I) = (((n : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow,
    ← Complex.real_smul, map_smul, smul_eq_mul, hsq, besselJ_natCast_eq_pow_mul_besselJReduced,
    show (s * r / 2) ^ n = (s / 2) ^ n * r ^ n by rw [← mul_pow]; congr 1; ring,
    show (s * r) ^ 2 = s ^ 2 * r ^ 2 by ring]; ring

/-- Polar evaluation `unitDiskBesselCosMode n s (r cos θ, r sin θ) = J_n(s r) cos(n θ)`. -/
theorem unitDiskBesselCosMode_polar (n : ℕ) (s r θ : ℝ) :
    unitDiskBesselCosMode n s (WithLp.toLp 2 ![r * cos θ, r * sin θ]) =
      besselJ (n : ℝ) (s * r) * cos (n * θ) := by
  have h := diskMode_polar Complex.reCLM n s r θ
  rw [diskMode_re_eq, Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero] at h; exact h

/-- Polar evaluation `unitDiskBesselSinMode n s (r cos θ, r sin θ) = J_n(s r) sin(n θ)`. -/
theorem unitDiskBesselSinMode_polar (n : ℕ) (s r θ : ℝ) :
    unitDiskBesselSinMode n s (WithLp.toLp 2 ![r * cos θ, r * sin θ]) =
      besselJ (n : ℝ) (s * r) * sin (n * θ) := by
  have h := diskMode_polar Complex.imCLM n s r θ
  rw [diskMode_im_eq, Complex.imCLM_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, zero_add] at h; exact h

private lemma contDiff_harmonicComplexPow (L : ℂ →L[ℝ] ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      L ((Complex.orthonormalBasisOneI.repr.symm p) ^ n)) :=
  (L.contDiff.comp ((contDiff_id.pow n : ContDiff ℂ ∞ _).restrict_scalars ℝ)).comp
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearMap.contDiff

/-- Smoothness (`C^∞`) of `Real.unitDiskBesselCosMode n s` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem contDiff_unitDiskBesselCosMode (n : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (unitDiskBesselCosMode n s) :=
  diskMode_re_eq n s ▸ (contDiff_const.mul (contDiff_harmonicComplexPow Complex.reCLM n)).mul
    ((contDiff_besselJReduced n).comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- Smoothness (`C^∞`) of `Real.unitDiskBesselSinMode n s` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem contDiff_unitDiskBesselSinMode (n : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (unitDiskBesselSinMode n s) :=
  diskMode_im_eq n s ▸ (contDiff_const.mul (contDiff_harmonicComplexPow Complex.imCLM n)).mul
    ((contDiff_besselJReduced n).comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

private lemma laplacian_diskMode (L : ℂ →L[ℝ] ℝ) (n : ℕ) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Δ (diskMode L n s) p = -s ^ 2 * diskMode L n s p := by
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ L ((Complex.orthonormalBasisOneI.repr.symm y) ^ n)
  let ρ : ℝ → ℝ := fun t ↦ besselJReduced n (s ^ 2 * t)
  let rad : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ρ (‖y‖ ^ 2)
  have hh_cd : ContDiff ℝ ∞ h := contDiff_harmonicComplexPow L n
  have hρ_cd : ContDiff ℝ ∞ ρ := (contDiff_besselJReduced n).comp (contDiff_const.mul contDiff_id)
  have hrad_cd : ContDiff ℝ ∞ rad := hρ_cd.comp (contDiff_norm_sq ℝ)
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  have hΔh : Δ h p = 0 := by
    change Δ ((fun z : ℂ ↦ L (z ^ n)) ∘ Complex.orthonormalBasisOneI.repr.symm) p = 0
    rw [TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply]
    exact ((analyticAt_id.pow n).harmonicAt.comp_CLM L).2.eq_of_nhds
  have hΔrad : Δ rad p = 4 * ‖p‖ ^ 2 * deriv (deriv ρ) (‖p‖ ^ 2) + 4 * deriv ρ (‖p‖ ^ 2) := by
    have h0 := (hρ_cd.contDiffAt.of_le h2le).laplacian_comp_norm_sq (x := p)
    rw [finrank_euclideanSpace_fin] at h0; simpa [rad] using by linear_combination h0
  have hfderiv_h : fderiv ℝ h p p = (n : ℝ) * h p := by
    have hscale : (fun t : ℝ ↦ h (t • p)) = fun t : ℝ ↦ t ^ n * h p := funext fun t ↦ by
      dsimp only [h]; rw [map_smul, Complex.real_smul, mul_pow, ← Complex.ofReal_pow,
        ← Complex.real_smul, map_smul, smul_eq_mul]
    have h1 : HasDerivAt (fun t : ℝ ↦ h (t • p)) (fderiv ℝ h p p) 1 :=
      (hh_cd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 1
        (by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const p) (one_smul ℝ p).symm
    exact h1.unique (hscale ▸ (by simpa using ((hasDerivAt_pow n (1 : ℝ)).mul_const (h p))))
  have hgrad_rad : ∇ rad p = (2 * deriv ρ (‖p‖ ^ 2)) • p := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      ((((hρ_cd.differentiable (by simp) (‖p‖ ^ 2)).hasDerivAt).comp_hasFDerivAt p
        (hasStrictFDerivAt_norm_sq p).hasFDerivAt).congr_fderiv ?_)).gradient
    ext v; simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hρ1 (t : ℝ) : deriv ρ t = s ^ 2 * deriv (besselJReduced n) (s ^ 2 * t) :=
    (((contDiff_besselJReduced n).differentiable (by simp) (s ^ 2 * t)).hasDerivAt.comp t
      (by simpa using (hasDerivAt_id' t).const_mul (s ^ 2))).congr_deriv (mul_comm _ _) |>.deriv
  have hρ2 : deriv (deriv ρ) (‖p‖ ^ 2) =
      s ^ 4 * deriv (deriv (besselJReduced n)) (s ^ 2 * ‖p‖ ^ 2) := by
    rw [funext hρ1]
    exact ((((analyticAt_besselJReduced n (s ^ 2 * ‖p‖ ^ 2)).deriv.differentiableAt.hasDerivAt.comp
      (‖p‖ ^ 2) (by simpa using (hasDerivAt_id' (‖p‖ ^ 2)).const_mul (s ^ 2))).const_mul
      (s ^ 2)).congr_deriv (by ring)).deriv
  have hprod : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ h y * rad y) p = -s ^ 2 * (h p * rad p) := by
    rw [(hh_cd.contDiffAt.of_le h2le).laplacian_fun_mul (hrad_cd.contDiffAt.of_le h2le),
      hΔh, hΔrad, hgrad_rad, real_inner_smul_right, inner_gradient_left, hfderiv_h, hρ2, hρ1]
    dsimp only [rad, ρ]; linear_combination h p * (s ^ 2 * besselJReduced_ode n (s ^ 2 * ‖p‖ ^ 2))
  have hsmul : diskMode L n s = (s / 2) ^ n • fun y : EuclideanSpace ℝ (Fin 2) ↦ h y * rad y :=
    funext fun y ↦ by simp [diskMode, h, rad, ρ, mul_assoc]
  rw [hsmul, InnerProductSpace.laplacian_smul _
    ((hh_cd.contDiffAt.of_le h2le).mul (hrad_cd.contDiffAt.of_le h2le)), hprod]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Cartesian Laplacian `Δ (unitDiskBesselCosMode n s) p = -s^2 * unitDiskBesselCosMode n s p`. -/
theorem laplacian_unitDiskBesselCosMode (n : ℕ) (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (unitDiskBesselCosMode n s) p = -s ^ 2 * unitDiskBesselCosMode n s p :=
  diskMode_re_eq n s ▸ laplacian_diskMode Complex.reCLM n s p

/-- Cartesian Laplacian `Δ (unitDiskBesselSinMode n s) p = -s^2 * unitDiskBesselSinMode n s p`. -/
theorem laplacian_unitDiskBesselSinMode (n : ℕ) (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (unitDiskBesselSinMode n s) p = -s ^ 2 * unitDiskBesselSinMode n s p :=
  diskMode_im_eq n s ▸ laplacian_diskMode Complex.imCLM n s p

private lemma diskMode_frontier_eq_zero (L : ℂ →L[ℝ] ℝ) {n : ℕ} {s : ℝ}
    (hs : besselJ (n : ℝ) s = 0) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) : diskMode L n s p = 0 := by
  rw [frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right] at hp
  rw [diskMode, hp, one_pow, mul_one, mul_right_comm,
    ← besselJ_natCast_eq_pow_mul_besselJReduced, hs, zero_mul]

/-- Boundary vanishing of `Real.unitDiskBesselCosMode n s` on `∂ B_1(0)` when `J_n(s) = 0`. -/
theorem unitDiskBesselCosMode_frontier_eq_zero {n : ℕ} {s : ℝ} (hs : besselJ (n : ℝ) s = 0)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    unitDiskBesselCosMode n s p = 0 :=
  diskMode_re_eq n s ▸ diskMode_frontier_eq_zero Complex.reCLM hs hp

/-- Boundary vanishing of `Real.unitDiskBesselSinMode n s` on `∂ B_1(0)` when `J_n(s) = 0`. -/
theorem unitDiskBesselSinMode_frontier_eq_zero {n : ℕ} {s : ℝ} (hs : besselJ (n : ℝ) s = 0)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    unitDiskBesselSinMode n s p = 0 :=
  diskMode_im_eq n s ▸ diskMode_frontier_eq_zero Complex.imCLM hs hp

private lemma exists_radius_mem_Ioo_besselJ_mul_ne_zero (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    ∃ r ∈ Ioo (0 : ℝ) 1, besselJ (n : ℝ) (s * r) ≠ 0 := by
  have hcont : Continuous fun t : ℝ ↦ besselJReduced n (s ^ 2 * t ^ 2) :=
    (contDiff_besselJReduced n).continuous.comp (continuous_const.mul (continuous_pow 2))
  have h0 : 0 < besselJReduced n (s ^ 2 * 0 ^ 2) := by
    rw [zero_pow two_ne_zero, mul_zero, besselJReduced_zero]; positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (Ioi_mem_nhds h0))
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr0 : 0 < r := lt_min (by positivity) (half_pos hδ)
  have hrδ : dist r 0 < δ := by
    rw [dist_zero_right, Real.norm_of_nonneg hr0.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨r, ⟨hr0, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  rw [besselJ_natCast_eq_pow_mul_besselJReduced, show (s * r) ^ 2 = s ^ 2 * r ^ 2 by ring]
  exact mul_ne_zero (pow_ne_zero n (div_ne_zero (mul_ne_zero hs hr0.ne') two_ne_zero))
    (hball hrδ).ne'

private lemma mem_ball_polar {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    WithLp.toLp 2 ![r * cos θ, r * sin θ] ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
    norm_sq_euclid_two, one_pow]
  change (r * cos θ) ^ 2 + (r * sin θ) ^ 2 < 1
  rw [show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 by
    linear_combination r ^ 2 * cos_sq_add_sin_sq θ]; nlinarith

/-- Non-vanishing of `Real.unitDiskBesselCosMode n s` on `Metric.ball 0 1` when `s ≠ 0 ∨ n = 0`. -/
theorem exists_mem_ball_unitDiskBesselCosMode_ne_zero (n : ℕ) {s : ℝ} (hs : s ≠ 0 ∨ n = 0) :
    ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, unitDiskBesselCosMode n s p ≠ 0 := by
  rcases hs with hs_ne | rfl
  · obtain ⟨r, ⟨hr0, hr1⟩, hJ⟩ := exists_radius_mem_Ioo_besselJ_mul_ne_zero n hs_ne
    refine ⟨WithLp.toLp 2 ![r * cos 0, r * sin 0], mem_ball_polar hr0 hr1 0, ?_⟩
    rw [unitDiskBesselCosMode_polar, mul_zero, cos_zero, mul_one]; exact hJ
  · exact ⟨0, Metric.mem_ball_self zero_lt_one, by simp⟩

/-- Non-vanishing of `Real.unitDiskBesselSinMode n s` on `Metric.ball 0 1` for `n ≥ 1`, `s ≠ 0`. -/
theorem exists_mem_ball_unitDiskBesselSinMode_ne_zero {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0) :
    ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, unitDiskBesselSinMode n s p ≠ 0 := by
  obtain ⟨r, ⟨hr0, hr1⟩, hJ⟩ := exists_radius_mem_Ioo_besselJ_mul_ne_zero n hs
  have hθ : (n : ℝ) * (π / (2 * n)) = π / 2 := by field_simp [(by positivity : (n : ℝ) ≠ 0)]
  let θ : ℝ := π / (2 * n)
  refine ⟨WithLp.toLp 2 ![r * cos θ, r * sin θ], mem_ball_polar hr0 hr1 θ, ?_⟩
  rw [unitDiskBesselSinMode_polar, hθ, sin_pi_div_two, mul_one]; exact hJ

/-- Linear independence of the cosine and sine Bessel modes on `ℝ²` for `n ≥ 1`, `s ≠ 0`. -/
theorem linearIndependent_unitDiskBesselModes {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0) :
    LinearIndependent ℝ ![unitDiskBesselCosMode n s, unitDiskBesselSinMode n s] := by
  obtain ⟨r, _, hJ⟩ := exists_radius_mem_Ioo_besselJ_mul_ne_zero n hs
  have hθ : (n : ℝ) * (π / (2 * n)) = π / 2 := by field_simp [(by positivity : (n : ℝ) ≠ 0)]
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h1 := congrFun hc (WithLp.toLp 2 ![r * cos 0, r * sin 0])
  have h2 := congrFun hc (WithLp.toLp 2 ![r * cos (π / (2 * n)), r * sin (π / (2 * n))])
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h1 h2
  rw [unitDiskBesselCosMode_polar, unitDiskBesselSinMode_polar, mul_zero, cos_zero, sin_zero,
    mul_one, mul_zero, mul_zero, add_zero] at h1
  rw [unitDiskBesselCosMode_polar, unitDiskBesselSinMode_polar, hθ, cos_pi_div_two, sin_pi_div_two,
    mul_zero, mul_zero, zero_add, mul_one] at h2
  intro i; fin_cases i
  · exact (mul_eq_zero.mp h1).resolve_right hJ
  · exact (mul_eq_zero.mp h2).resolve_right hJ

/-- `L²`-orthogonality of cosine and sine Bessel modes on `Metric.ball 0 1` by reflection. -/
theorem setIntegral_unitDiskBesselCosMode_mul_sinMode (n : ℕ) (s : ℝ) :
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      unitDiskBesselCosMode n s p * unitDiskBesselSinMode n s p ∂MeasureTheory.volume = 0 := by
  let σ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Complex.orthonormalBasisOneI.repr.symm.trans Complex.conjLIE).trans
      Complex.orthonormalBasisOneI.repr
  have hσ_neg (p : EuclideanSpace ℝ (Fin 2)) :
      unitDiskBesselCosMode n s (σ p) * unitDiskBesselSinMode n s (σ p) =
        -(unitDiskBesselCosMode n s p * unitDiskBesselSinMode n s p) := by
    have hc : σ p 0 = p 0 ∧ σ p 1 = -p 1 := ⟨by simp [σ], by simp [σ]⟩
    have hm : (⟨σ p 0, σ p 1⟩ : ℂ) = starRingEnd ℂ (⟨p 0, p 1⟩ : ℂ) := by
      rw [hc.1, hc.2]; exact Complex.ext (by simp) (by simp)
    rw [unitDiskBesselCosMode, unitDiskBesselSinMode, unitDiskBesselCosMode, unitDiskBesselSinMode,
      hm, ← map_pow, Complex.conj_re, Complex.conj_im, hc.1, hc.2, neg_sq]; ring
  have hint := σ.measurePreserving.setIntegral_preimage_emb σ.toHomeomorph.measurableEmbedding
    (fun p ↦ unitDiskBesselCosMode n s p * unitDiskBesselSinMode n s p) (Metric.ball 0 1)
  rw [show σ ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = Metric.ball 0 1 by
    ext p; simp [Metric.mem_ball]] at hint
  simp_rw [hσ_neg, MeasureTheory.integral_neg] at hint; linarith

end Real

/-! ### Unit-disk Dirichlet eigenvalues in `TauCeti.PDE` -/

namespace TauCeti.PDE

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-- The open unit disk `B_1(0) ⊂ ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
def openUnitDisk : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Membership characterization for `TauCeti.PDE.openUnitDisk`. -/
@[simp, grind =] theorem mem_openUnitDisk {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ openUnitDisk ↔ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := Iff.rfl

/-- Set coercion of `TauCeti.PDE.openUnitDisk`. -/
@[simp] theorem coe_openUnitDisk :
    (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := rfl

private abbrev DiskModeProp (w : EuclideanSpace ℝ (Fin 2) → ℝ) (kappa : ℝ) : Prop :=
  ∃ u : W1p0 volume openUnitDisk 2, W1p.value (u : W1p volume openUnitDisk 2)
      =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))] w ∧
    ∀ v : W1p0 volume openUnitDisk 2, energyFormH1 (fun _ => 1) 0 0
        (u : W1p volume openUnitDisk 2) (v : W1p volume openUnitDisk 2) =
      kappa * ⟪W1p.value (u : W1p volume openUnitDisk 2),
        W1p.value (v : W1p volume openUnitDisk 2)⟫_ℝ

private lemma diskModeProp_of_contDiff {w : EuclideanSpace ℝ (Fin 2) → ℝ} {s : ℝ}
    (hw : ContDiff ℝ ∞ w)
    (hw0 : ∀ p ∈ frontier (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))), w p = 0)
    (hΔ : ∀ p, Laplacian.laplacian w p = -s ^ 2 * w p) : DiskModeProp w (s ^ 2) :=
  exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume) Metric.isBounded_ball
    (hw.of_le (by norm_num)).contDiffOn hw.continuous.continuousOn hw0 fun p _ ↦ hΔ p

/-- Weak Dirichlet eigenfunction realization of `Real.unitDiskBesselCosMode n s`. -/
theorem exists_value_ae_eq_unitDiskBesselCosMode_and_energyFormH1_eq (n : ℕ) {s : ℝ}
    (hs : Real.besselJ (n : ℝ) s = 0) :
    ∃ u : W1p0 volume openUnitDisk 2, W1p.value (u : W1p volume openUnitDisk 2)
        =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
      Real.unitDiskBesselCosMode n s ∧
      ∀ v : W1p0 volume openUnitDisk 2, energyFormH1 (fun _ => 1) 0 0
          (u : W1p volume openUnitDisk 2) (v : W1p volume openUnitDisk 2) =
        s ^ 2 * ⟪W1p.value (u : W1p volume openUnitDisk 2),
          W1p.value (v : W1p volume openUnitDisk 2)⟫_ℝ :=
  diskModeProp_of_contDiff (Real.contDiff_unitDiskBesselCosMode n s)
    (fun _ ↦ Real.unitDiskBesselCosMode_frontier_eq_zero hs)
    (Real.laplacian_unitDiskBesselCosMode n s)

/-- Weak Dirichlet eigenfunction realization of `Real.unitDiskBesselSinMode n s`. -/
theorem exists_value_ae_eq_unitDiskBesselSinMode_and_energyFormH1_eq (n : ℕ) {s : ℝ}
    (hs : Real.besselJ (n : ℝ) s = 0) :
    ∃ u : W1p0 volume openUnitDisk 2, W1p.value (u : W1p volume openUnitDisk 2)
        =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
      Real.unitDiskBesselSinMode n s ∧
      ∀ v : W1p0 volume openUnitDisk 2, energyFormH1 (fun _ => 1) 0 0
          (u : W1p volume openUnitDisk 2) (v : W1p volume openUnitDisk 2) =
        s ^ 2 * ⟪W1p.value (u : W1p volume openUnitDisk 2),
          W1p.value (v : W1p volume openUnitDisk 2)⟫_ℝ :=
  diskModeProp_of_contDiff (Real.contDiff_unitDiskBesselSinMode n s)
    (fun _ ↦ Real.unitDiskBesselSinMode_frontier_eq_zero hs)
    (Real.laplacian_unitDiskBesselSinMode n s)

private lemma ne_zero_of_value_ae_eq {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : Continuous w)
    (hne : ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, w p ≠ 0)
    {u : W1p0 volume openUnitDisk 2}
    (hu : W1p.value (u : W1p volume openUnitDisk 2)
      =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))] w) : u ≠ 0 := fun h0 ↦ by
  have hval : W1p.value (u : W1p volume openUnitDisk 2) = 0 := by
    rw [← W1p0.valueL_apply, h0, map_zero]
  obtain ⟨p, hp, hp_ne⟩ := hne
  exact hp_ne (Measure.eqOn_open_of_ae_eq (μ := volume) (by
    filter_upwards [hu, Lp.coeFn_zero ℝ 2
      (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))] with q h1 h2
    rw [← h1, hval, h2]; rfl) openUnitDisk.isOpen hw.continuousOn continuousOn_const hp)

/-- Every squared positive Bessel zero `j_{n, m}^2` is a Dirichlet eigenvalue on `openUnitDisk`. -/
theorem isDirichletEigenvalue_laplacian_openUnitDisk (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    IsDirichletEigenvalue volume openUnitDisk (fun _ => 1) 0 0 (Real.besselJNatZero n m ^ 2) := by
  obtain ⟨u, hu, heq⟩ := exists_value_ae_eq_unitDiskBesselCosMode_and_energyFormH1_eq n
    (Real.besselJ_besselJNatZero n hm)
  exact (isDirichletEigenvalue_iff_setIntegral _).2 ⟨u, ne_zero_of_value_ae_eq
    (Real.contDiff_unitDiskBesselCosMode n _).continuous
    (Real.exists_mem_ball_unitDiskBesselCosMode_ne_zero n
      (Or.inl (Real.besselJNatZero_pos n hm).ne')) hu,
    fun v ↦ by rw [heq v, W1p.inner_value_eq_setIntegral]⟩

private lemma two_eigenfunctions_of_exists {n : ℕ} {s kappa : ℝ}
    (h1 : DiskModeProp (Real.unitDiskBesselCosMode n s) kappa)
    (h2 : DiskModeProp (Real.unitDiskBesselSinMode n s) kappa)
    (hcos_ne : ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Real.unitDiskBesselCosMode n s p ≠ 0)
    (hsin_ne : ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Real.unitDiskBesselSinMode n s p ≠ 0) :
    ∃ u : Fin 2 → W1p0 volume openUnitDisk 2, LinearIndependent ℝ u ∧
      ⟪W1p.value (u 0 : W1p volume openUnitDisk 2),
        W1p.value (u 1 : W1p volume openUnitDisk 2)⟫_ℝ = 0 ∧
      ∀ i : Fin 2, ∀ v : W1p0 volume openUnitDisk 2, energyFormH1 (fun _ => 1) 0 0
          (u i : W1p volume openUnitDisk 2) (v : W1p volume openUnitDisk 2) =
        kappa * ⟪W1p.value (u i : W1p volume openUnitDisk 2),
          W1p.value (v : W1p volume openUnitDisk 2)⟫_ℝ := by
  rcases h1 with ⟨u₁, hu₁, heq₁⟩; rcases h2 with ⟨u₂, hu₂, heq₂⟩
  let v₁ := W1p.value (u₁ : W1p volume openUnitDisk 2)
  let v₂ := W1p.value (u₂ : W1p volume openUnitDisk 2)
  have horth : ⟪v₁, v₂⟫_ℝ = 0 := by
    rw [W1p.inner_value_eq_setIntegral, integral_congr_ae (by
        filter_upwards [hu₁, hu₂] with p hp1 hp2; rw [hp1, hp2]),
      coe_openUnitDisk, Real.setIntegral_unitDiskBesselCosMode_mul_sinMode]
  refine ⟨![u₁, u₂], ?_, horth, Fin.forall_fin_two.mpr ⟨heq₁, heq₂⟩⟩
  have h0val : W1p.value ((0 : W1p0 volume openUnitDisk 2) : W1p volume openUnitDisk 2) = 0 := by
    rw [← W1p0.valueL_apply, map_zero]
  have hv₁ : v₁ ≠ 0 := fun h ↦ ne_zero_of_value_ae_eq
    (Real.contDiff_unitDiskBesselCosMode n s).continuous hcos_ne hu₁
    (Subtype.ext (W1p.ext_value (h.trans h0val.symm)))
  have hv₂ : v₂ ≠ 0 := fun h ↦ ne_zero_of_value_ae_eq
    (Real.contDiff_unitDiskBesselSinMode n s).continuous hsin_ne hu₂
    (Subtype.ext (W1p.ext_value (h.trans h0val.symm)))
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hval0 : c 0 • v₁ + c 1 • v₂ = 0 := by
    simpa only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_smul, map_zero, W1p0.valueL_apply, v₁, v₂] using
      congrArg (W1p0.valueL (mu := volume) (Omega := openUnitDisk) (p := 2)) hc
  intro i; fin_cases i
  · have h := congrArg (fun x ↦ ⟪x, v₁⟫_ℝ) hval0
    rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm v₁ v₂, horth,
      mul_zero, add_zero, inner_zero_left, conj_trivial] at h
    exact (mul_eq_zero.mp h).resolve_right (inner_self_ne_zero.mpr hv₁)
  · have h := congrArg (fun x ↦ ⟪x, v₂⟫_ℝ) hval0
    rw [inner_add_left, inner_smul_left, inner_smul_left, horth,
      mul_zero, zero_add, inner_zero_left, conj_trivial] at h
    exact (mul_eq_zero.mp h).resolve_right (inner_self_ne_zero.mpr hv₂)

/-- **Multiplicity `≥ 2` for `n ≥ 1`**: two linearly independent, `L²`-orthogonal eigenfunctions. -/
theorem exists_two_orthogonal_dirichletEigenfunctions_openUnitDisk
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    ∃ u : Fin 2 → W1p0 volume openUnitDisk 2, LinearIndependent ℝ u ∧
      ⟪W1p.value (u 0 : W1p volume openUnitDisk 2),
        W1p.value (u 1 : W1p volume openUnitDisk 2)⟫_ℝ = 0 ∧
      ∀ i : Fin 2, ∀ v : W1p0 volume openUnitDisk 2, energyFormH1 (fun _ => 1) 0 0
          (u i : W1p volume openUnitDisk 2) (v : W1p volume openUnitDisk 2) =
        Real.besselJNatZero n m ^ 2 * ⟪W1p.value (u i : W1p volume openUnitDisk 2),
          W1p.value (v : W1p volume openUnitDisk 2)⟫_ℝ :=
  let hz := Real.besselJ_besselJNatZero n hm
  let hpos := (Real.besselJNatZero_pos n hm).ne'
  two_eigenfunctions_of_exists (exists_value_ae_eq_unitDiskBesselCosMode_and_energyFormH1_eq n hz)
    (exists_value_ae_eq_unitDiskBesselSinMode_and_energyFormH1_eq n hz)
    (Real.exists_mem_ball_unitDiskBesselCosMode_ne_zero n (Or.inl hpos))
    (Real.exists_mem_ball_unitDiskBesselSinMode_ne_zero hn hpos)

end TauCeti.PDE

end
