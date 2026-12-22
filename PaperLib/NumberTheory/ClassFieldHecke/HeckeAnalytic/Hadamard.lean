/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor
public import TauCeti.Analysis.Complex.GrowthOrder.Exponential
public import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic

/-!
# Hadamard factorization and logarithmic derivative for order at most one

This module establishes the Hadamard factorization theorem for entire functions of growth
order at most one (`TauCeti.OrderLE f 1`), the resulting partial-fraction expansion of the
logarithmic derivative, and its specialization to completed L-functions (`AnalyticLFunctionData`)
satisfying a functional equation.

## Main definitions

* `TauCeti.LFunctions.canonicalProductOne`: the genus-one Weierstrass canonical product over
  the nonzero zeros of `f`, counted with multiplicity `analyticOrderNatAt f ρ`.

## Main results

* `TauCeti.LFunctions.multipliable_canonicalProductOne`,
  `TauCeti.LFunctions.differentiable_canonicalProductOne`,
  `TauCeti.LFunctions.analyticOrderNatAt_canonicalProductOne`,
  `TauCeti.LFunctions.orderLE_canonicalProductOne`: convergence, holomorphy, zero multiplicities,
  and order bound for the genus-one canonical product.
* `TauCeti.LFunctions.exists_hadamard_factorization_orderOne`: every nonzero entire function `f`
  of order at most one factors as
  `f z = z ^ (analyticOrderNatAt f 0) * exp (A + B * z) * canonicalProductOne f z`.
* `TauCeti.LFunctions.hasSum_logDeriv_hadamard_orderOne`,
  `TauCeti.LFunctions.re_logDeriv_hadamard_orderOne`,
  `TauCeti.LFunctions.logDeriv_sub_logDeriv_hadamard_orderOne`: partial-fraction and shifted
  difference formulas for `deriv f s / f s`.
* `TauCeti.LFunctions.re_hadamardB_eq_neg_tsum`,
  `TauCeti.LFunctions.re_logDeriv_entireCompletion_eq_tsum`: symmetry of `Re B` from the
  functional equation of an `AnalyticLFunctionData` and the clean identity
  `(deriv d.entireCompletion s / d.entireCompletion s).re = ∑' ρ, m(ρ) * Re ((s - ρ)⁻¹)`.
-/

public section

open Complex ComplexConjugate Filter Metric Bornology Topology Asymptotics
open scoped BigOperators

namespace TauCeti.LFunctions

/-! ### Elementary real and complex estimates -/

private theorem real_exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hx' : ‖(x : ℂ)‖ ≤ 1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have h := Complex.norm_exp_sub_one_le (x := (x : ℂ)) hx'
  have hnorm : ‖Complex.exp (x : ℂ) - 1‖ = Real.exp x - 1 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx0))]
  rwa [hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at h

private theorem real_exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hpos : 0 < 1 + 2 * t := by linarith
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * t)
  have hinv : Real.exp (-2 * t) ≤ (1 + 2 * t)⁻¹ := by
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
    exact inv_anti₀ hpos hexp
  exact hinv.trans ((inv_le_iff_one_le_mul₀' hpos).mpr (by nlinarith))

private theorem norm_weierstrassFactorOne_le_exp_rpow {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (w : ℂ) : ‖Complex.weierstrassFactor 1 w‖ ≤ Real.exp (3 * ‖w‖ ^ p) := by
  rcases le_or_gt ‖w‖ 1 with hw | hw
  · refine (Complex.norm_weierstrassFactor_le_exp 1 w).trans (Real.exp_le_exp.mpr ?_)
    have hpow : ‖w‖ ^ (1 + 1 : ℕ) ≤ ‖w‖ ^ p := by
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [show p ≠ 0 by linarith]
      · rw [← Real.rpow_natCast, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]
        exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hw0) hw hp2
    have hcoeff : ((1 : ℕ) : ℝ) + 1 ≤ 3 := by norm_num
    exact mul_le_mul hcoeff hpow (by positivity) (by positivity)
  · refine (Complex.norm_weierstrassFactor_one_le_exp w).trans (Real.exp_le_exp.mpr ?_)
    have hpow : ‖w‖ ≤ ‖w‖ ^ p := by simpa using Real.rpow_le_rpow_of_exponent_le hw.le hp1
    linarith [norm_nonneg w]

private theorem exp_neg_le_norm_weierstrassFactorOne {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    Real.exp (-6 * ‖w‖ ^ 2) ≤ ‖Complex.weierstrassFactor 1 w‖ := by
  have hsub : ‖Complex.weierstrassFactor 1 w - 1‖ ≤ ‖w‖ ^ 2 :=
    Complex.norm_weierstrassFactor_sub_one_le 1 (hw.trans (by norm_num))
  have htri := norm_sub_norm_le (1 : ℂ) (Complex.weierstrassFactor 1 w)
  rw [norm_one, norm_sub_rev] at htri
  calc Real.exp (-6 * ‖w‖ ^ 2)
      = Real.exp (-2 * (3 * ‖w‖ ^ 2)) := by ring_nf
    _ ≤ 1 - 3 * ‖w‖ ^ 2 :=
        real_exp_neg_two_mul_le_one_sub (by positivity) (by nlinarith [norm_nonneg w])
    _ ≤ ‖Complex.weierstrassFactor 1 w‖ := by nlinarith [sq_nonneg ‖w‖]

private theorem norm_pow_sub_one_le (u : ℂ) (m : ℕ) :
    ‖(1 + u) ^ m - 1‖ ≤ Real.exp ((m : ℝ) * ‖u‖) - 1 := by
  simpa [Finset.prod_const, Finset.sum_const, nsmul_eq_mul] using
    Finset.norm_prod_one_add_sub_one_le (Finset.range m) (fun _ ↦ u)

private theorem real_log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at hlog
  rw [le_div_iff₀ hδ]
  linarith

/-! ### Reduction to functions nonzero at the origin and zero summability -/

private theorem analyticOrderAt_ne_top_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hf.analyticAt]
  exact hne

private theorem meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (z : ℂ) :
    meromorphicOrderAt f z = (analyticOrderNatAt f z : WithTop ℤ) := by
  rw [(hf.analyticAt z).meromorphicOrderAt_eq, analyticOrderNatAt,
    ← ENat.natCast_toNat (analyticOrderAt_ne_top_of_differentiable hf hne z)]
  simp

private theorem exists_div_pow_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) :
    ∃ f₀ : ℂ → ℂ, Differentiable ℂ f₀ ∧ f₀ 0 ≠ 0 ∧ TauCeti.OrderLE f₀ 1 ∧
      (∀ z : ℂ, f z = z ^ (analyticOrderNatAt f 0) * f₀ z) ∧
      (∀ ρ : ℂ, ρ ≠ 0 → analyticOrderNatAt f₀ ρ = analyticOrderNatAt f ρ) := by
  set m₀ : ℕ := analyticOrderNatAt f 0
  have hpow_an (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ w ^ m₀) z := by fun_prop
  set q : ℂ → ℂ := f / fun w : ℂ ↦ w ^ m₀
  have hqm : MeromorphicOn q Set.univ :=
    MeromorphicOn.div (fun z _ ↦ (hf.analyticAt z).meromorphicAt)
      (fun z _ ↦ (hpow_an z).meromorphicAt)
  set f₀ : ℂ → ℂ := toMeromorphicNFOn q Set.univ
  have hf₀_nf : MeromorphicNFOn f₀ Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hord_pow (z : ℂ) :
      meromorphicOrderAt (fun w : ℂ ↦ w ^ m₀) z = if z = 0 then (m₀ : WithTop ℤ) else 0 := by
    by_cases hz : z = 0
    · subst hz
      have heq : (fun w : ℂ ↦ w ^ m₀) = fun x : ℂ ↦ (x - 0) ^ m₀ := by ext w; simp
      rw [heq, ite_eq_left rfl]
      exact meromorphicOrderAt_pow_id_sub_const
    · simp [hz, (hpow_an z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (pow_ne_zero m₀ hz)]
  have hord_f₀ (z : ℂ) :
      meromorphicOrderAt f₀ z = if z = 0 then 0 else (analyticOrderNatAt f z : WithTop ℤ) := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (Set.mem_univ z),
      meromorphicOrderAt_div (hf.analyticAt z).meromorphicAt (hpow_an z).meromorphicAt,
      meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf hne z, hord_pow z]
    split_ifs with hz
    · subst hz; simp [m₀]
    · simp
  have hf₀_an (z : ℂ) : AnalyticAt ℂ f₀ z :=
    (hf₀_nf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (by rw [hord_f₀ z]; split_ifs <;> simp)
  have hf₀_diff : Differentiable ℂ f₀ := fun z ↦ (hf₀_an z).differentiableAt
  have hf₀_0 : f₀ 0 ≠ 0 :=
    (hf₀_nf (Set.mem_univ 0)).meromorphicOrderAt_eq_zero_iff.mp (by simp [hord_f₀ 0])
  have hf₀_eq_mul (z : ℂ) : f z = z ^ m₀ * f₀ z := by
    have hne0 : ∀ᶠ w in 𝓝[≠] z, w ≠ 0 := by
      by_cases hz : z = 0
      · subst hz; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)
    have hev : f =ᶠ[𝓝[≠] z] fun w ↦ w ^ m₀ * f₀ w := by
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z), hne0]
        with w hw hw0
      change f w = w ^ m₀ * toMeromorphicNFOn q Set.univ w
      rw [hw]
      simp only [q, Pi.div_apply, mul_div_cancel₀ _ (pow_ne_zero m₀ hw0)]
    exact (((hf.analyticAt z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (((hpow_an z).mul (hf₀_an z)).continuousAt)).mp hev).eq_of_nhds
  have hf₀_bigO : f₀ =O[cobounded ℂ] f := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_cobounded_le_norm 1] with z hz1
    have heq := congrArg norm (hf₀_eq_mul z)
    rw [norm_mul, norm_pow] at heq
    rw [one_mul, heq]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz1)
  have hf₀_ord : ∀ ρ : ℂ, ρ ≠ 0 → analyticOrderNatAt f₀ ρ = analyticOrderNatAt f ρ := by
    intro ρ hρ
    have hm := hord_f₀ ρ
    rw [ite_eq_right hρ, meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf₀_diff
      (fun h ↦ hf₀_0 (by simp [h])) ρ] at hm
    exact_mod_cast WithTop.coe_inj.mp hm
  exact ⟨f₀, hf₀_diff, hf₀_0, hf₀_bigO.orderLE ho, hf₀_eq_mul, hf₀_ord⟩

private theorem divisor_eq_analyticOrderNatAt_univ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ρ : ℂ) :
    MeromorphicOn.divisor f Set.univ ρ = (analyticOrderNatAt f ρ : ℤ) :=
  MeromorphicOn.divisor_eq_analyticOrderNatAt (fun z _ ↦ (hf.analyticAt z).meromorphicAt)
    (hf.analyticAt ρ) (Set.mem_univ ρ)

private theorem summable_analyticOrderNatAt_mul_norm_rpow_of_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (_hf0 : f 0 ≠ 0) (ho : TauCeti.OrderLE f 1) {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p)) := by
  have hind : Summable (Set.indicator (MeromorphicOn.divisor f Set.univ).support
      (fun ρ : ℂ ↦ (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖ρ‖ ^ (-p))) :=
    summable_subtype_iff_indicator.mp (ho.summable_divisor_mul_norm_rpow hf hp)
  refine hind.congr fun ρ ↦ ?_
  by_cases hρ : ρ ∈ (MeromorphicOn.divisor f Set.univ).support
  · simp [Set.indicator_of_mem hρ, divisor_eq_analyticOrderNatAt_univ hf ρ]
  · rw [Set.indicator_of_notMem hρ]
    have h0 : MeromorphicOn.divisor f Set.univ ρ = 0 := Function.notMem_support.mp hρ
    rw [divisor_eq_analyticOrderNatAt_univ hf ρ] at h0
    have hm0 : analyticOrderNatAt f ρ = 0 := by exact_mod_cast h0
    simp [hm0]

private theorem summable_analyticOrderNatAt_mul_norm_rpow {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : ℂ ↦
      if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p)) := by
  obtain ⟨f₀, hf₀, hf₀0, ho₀, _, hord⟩ := exists_div_pow_zero hf hne ho
  refine (summable_analyticOrderNatAt_mul_norm_rpow_of_ne_zero hf₀ hf₀0 ho₀ hp).congr fun ρ ↦ ?_
  by_cases hρ : ρ = 0
  · subst hρ
    have hm0 : analyticOrderNatAt f₀ 0 = 0 := by
      rw [analyticOrderNatAt, (hf₀.analyticAt 0).analyticOrderAt_eq_zero.mpr hf₀0]; simp
    simp [hm0]
  · simp [hρ, hord ρ hρ]

private theorem finite_zeros_in_closedBall {f : ℂ → ℂ} (hf : Differentiable ℂ f) (R : ℝ) :
    {ρ : ℂ | analyticOrderNatAt f ρ ≠ 0 ∧ ‖ρ‖ ≤ R}.Finite := by
  have hd : ((fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ (ρ : ℂ)) ''
      {ρ : (MeromorphicOn.divisor f Set.univ).support | ‖(ρ : ℂ)‖ ≤ R}).Finite :=
    Set.Finite.image _ (MeromorphicOn.divisor_norm_sublevel_finite f R)
  refine hd.subset fun ρ ⟨hm, hnorm⟩ ↦ ⟨⟨ρ, ?_⟩, hnorm, rfl⟩
  rw [Function.mem_support, divisor_eq_analyticOrderNatAt_univ hf ρ]
  exact_mod_cast hm

/-! ### The genus-one canonical product -/

/-- The genus-one Weierstrass canonical product formed from the nonzero zeros of `f`, counted
with multiplicity `analyticOrderNatAt f ρ`. -/
noncomputable def canonicalProductOne (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∏' ρ : ℂ,
    if ρ = 0 then (1 : ℂ) else (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ)

/-- The defining infinite product of `canonicalProductOne`. -/
theorem canonicalProductOne_def (f : ℂ → ℂ) (z : ℂ) :
    canonicalProductOne f z =
      ∏' ρ : ℂ, if ρ = 0 then (1 : ℂ)
        else (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ) :=
  (rfl)

/-- The genus-one canonical product is normalized to `1` at the origin. -/
@[simp]
theorem canonicalProductOne_zero (f : ℂ → ℂ) : canonicalProductOne f 0 = 1 := by
  simp [canonicalProductOne_def]

/-- A constant nonzero function has trivial canonical product. -/
@[simp]
theorem canonicalProductOne_const {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    canonicalProductOne (fun _ : ℂ ↦ c) z = 1 := by
  have hm (ρ : ℂ) : analyticOrderNatAt (fun _ : ℂ ↦ c) ρ = 0 := by
    rw [analyticOrderNatAt, analyticAt_const.analyticOrderAt_eq_zero.mpr hc]; simp
  simp [canonicalProductOne_def, hm]

private noncomputable def canonicalFactor (f : ℂ → ℂ) (ρ z : ℂ) : ℂ :=
  if ρ = 0 then (1 : ℂ) else (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ)

private theorem differentiable_canonicalFactor (f : ℂ → ℂ) (ρ : ℂ) :
    Differentiable ℂ (canonicalFactor f ρ) := by
  by_cases hρ : ρ = 0
  · subst hρ
    have heq : canonicalFactor f 0 = fun _ ↦ (1 : ℂ) := funext fun _ ↦ by simp [canonicalFactor]
    rw [heq]; exact differentiable_const 1
  · have heq : canonicalFactor f ρ =
        fun z ↦ (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ) :=
      funext fun z ↦ by simp [canonicalFactor, hρ]
    rw [heq]
    exact ((Complex.differentiable_weierstrassFactor 1).comp
      (differentiable_id.div_const ρ)).pow _

private theorem summable_canonicalMajorant {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) (c : ℝ) :
    Summable (fun ρ : ℂ ↦
      if ρ = 0 then (0 : ℝ) else c * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ)) := by
  have hsum2 := summable_analyticOrderNatAt_mul_norm_rpow hf hne ho (by norm_num : (1 : ℝ) < 2)
  refine (hsum2.mul_left c).congr fun ρ ↦ ?_
  by_cases hρ : ρ = 0 <;> simp [hρ, mul_assoc]

private theorem eventually_norm_canonicalFactor_sub_one_le {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) (R : ℝ) :
    ∀ᶠ ρ : ℂ in cofinite, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖canonicalFactor f ρ z - 1‖ ≤
        if ρ = 0 then (0 : ℝ)
        else 6 * (max R 0) ^ 2 * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ) := by
  set R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hsum2 := summable_analyticOrderNatAt_mul_norm_rpow hf hne ho (by norm_num : (1 : ℝ) < 2)
  have hsmall : ∀ᶠ ρ : ℂ in cofinite,
      3 * R' ^ 2 *
        (if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ)) ≤ 1 := by
    have ht := hsum2.tendsto_cofinite_zero.const_mul (3 * R' ^ 2)
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  filter_upwards [hsmall, (finite_zeros_in_closedBall hf R').eventually_cofinite_notMem]
    with ρ hρ_small hρ_far z hz
  by_cases hρ0 : ρ = 0
  · simp [canonicalFactor, hρ0]
  by_cases hm0 : analyticOrderNatAt f ρ = 0
  · simp [canonicalFactor, hρ0, hm0]
  have hρR : R' < ‖ρ‖ := by
    by_contra hle; exact hρ_far ⟨hm0, not_lt.mp hle⟩
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  have hzR' : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp hz).trans (le_max_left R 0)
  have hw1 : ‖z / ρ‖ ≤ 1 := by
    rw [norm_div, div_le_one hρpos]; exact hzR'.trans hρR.le
  have hu : ‖Complex.weierstrassFactor 1 (z / ρ) - 1‖ ≤ 3 * R' ^ 2 * ‖ρ‖ ^ (-2 : ℝ) := by
    calc ‖Complex.weierstrassFactor 1 (z / ρ) - 1‖
        ≤ 3 * ‖z / ρ‖ ^ 2 :=
          (Complex.norm_weierstrassFactor_sub_one_le 1 hw1).trans (by nlinarith [sq_nonneg ‖z / ρ‖])
      _ = 3 * ‖z‖ ^ 2 * ‖ρ‖ ^ (-2 : ℝ) := by
          rw [norm_div, div_pow, Real.rpow_neg hρpos.le, Real.rpow_two, div_eq_mul_inv, mul_assoc]
      _ ≤ 3 * R' ^ 2 * ‖ρ‖ ^ (-2 : ℝ) := by gcongr
  have hprod_le : (analyticOrderNatAt f ρ : ℝ) * ‖Complex.weierstrassFactor 1 (z / ρ) - 1‖ ≤
      3 * R' ^ 2 * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (analyticOrderNatAt f ρ))
    linarith
  rw [ite_eq_right hρ0] at hρ_small
  simp only [canonicalFactor, ite_eq_right hρ0]
  have hstep := norm_pow_sub_one_le (Complex.weierstrassFactor 1 (z / ρ) - 1)
    (analyticOrderNatAt f ρ)
  rw [add_sub_cancel] at hstep
  calc ‖Complex.weierstrassFactor 1 (z / ρ) ^ analyticOrderNatAt f ρ - 1‖
      ≤ Real.exp ((analyticOrderNatAt f ρ : ℝ) *
          ‖Complex.weierstrassFactor 1 (z / ρ) - 1‖) - 1 := hstep
    _ ≤ 2 * ((analyticOrderNatAt f ρ : ℝ) * ‖Complex.weierstrassFactor 1 (z / ρ) - 1‖) :=
        real_exp_sub_one_le_two_mul (by positivity) (by linarith)
    _ ≤ 6 * R' ^ 2 * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ) := by linarith

private theorem hasProdLocallyUniformlyOn_family {g : ℂ → ℂ → ℂ} {u : ℂ → ℝ} (R : ℝ)
    (hu : Summable u) (hg_diff : ∀ ρ : ℂ, Differentiable ℂ (g ρ))
    (hbd : ∀ᶠ ρ : ℂ in cofinite, ∀ z ∈ closedBall (0 : ℂ) R, ‖g ρ z - 1‖ ≤ u ρ) :
    HasProdLocallyUniformlyOn g (fun z ↦ ∏' ρ : ℂ, g ρ z) (ball (0 : ℂ) R) := by
  have hbd' : ∀ᶠ ρ : ℂ in cofinite, ∀ z ∈ ball (0 : ℂ) R, ‖g ρ z - 1‖ ≤ u ρ :=
    hbd.mono fun _ h z hz ↦ h z (ball_subset_closedBall hz)
  have hprod := Summable.hasProdLocallyUniformlyOn_one_add isOpen_ball hu hbd'
    (fun ρ ↦ ((hg_diff ρ).continuous.sub continuous_const).continuousOn)
  have h1 : (fun ρ z ↦ 1 + (g ρ z - 1)) = g := by ext ρ z; ring
  have h2 : (fun z ↦ ∏' ρ : ℂ, (1 + (g ρ z - 1))) = fun z ↦ ∏' ρ : ℂ, g ρ z := by
    funext z; exact tprod_congr fun ρ ↦ by ring
  rwa [h1, h2] at hprod

private theorem differentiable_tprod_family {g : ℂ → ℂ → ℂ}
    (hg_diff : ∀ ρ : ℂ, Differentiable ℂ (g ρ))
    (hloc : ∀ R : ℝ, HasProdLocallyUniformlyOn g (fun z ↦ ∏' ρ : ℂ, g ρ z) (ball (0 : ℂ) R)) :
    Differentiable ℂ (fun z ↦ ∏' ρ : ℂ, g ρ z) := by
  intro z
  have hdo : DifferentiableOn ℂ (fun ζ ↦ ∏' ρ : ℂ, g ρ ζ) (ball (0 : ℂ) (‖z‖ + 1)) := by
    refine (hloc (‖z‖ + 1)).differentiableOn (Eventually.of_forall fun s ↦ ?_) isOpen_ball
    have hfun (ρ : ℂ) : DifferentiableOn ℂ (g ρ) (ball (0 : ℂ) (‖z‖ + 1)) :=
      (hg_diff ρ).differentiableOn
    fun_prop
  exact hdo.differentiableAt (isOpen_ball.mem_nhds (by simp [mem_ball]))

private theorem hasProdLocallyUniformlyOn_canonicalFactor {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) (R : ℝ) :
    HasProdLocallyUniformlyOn (canonicalFactor f) (canonicalProductOne f) (ball (0 : ℂ) R) := by
  have h := hasProdLocallyUniformlyOn_family R
    (summable_canonicalMajorant hf hne ho (6 * (max R 0) ^ 2))
    (differentiable_canonicalFactor f) (eventually_norm_canonicalFactor_sub_one_le hf hne ho R)
  have hP : (fun z ↦ ∏' ρ : ℂ, canonicalFactor f ρ z) = canonicalProductOne f := by
    funext z; simp [canonicalProductOne_def, canonicalFactor]
  rwa [hP] at h

private theorem summable_norm_canonicalFactor_sub_one {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) (z : ℂ) :
    Summable (fun ρ : ℂ ↦ ‖canonicalFactor f ρ z - 1‖) := by
  refine (summable_canonicalMajorant hf hne ho (6 * (max ‖z‖ 0) ^ 2)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_norm_canonicalFactor_sub_one_le hf hne ho ‖z‖] with ρ hρ
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    hρ z (mem_closedBall_zero_iff.mpr le_rfl)

/-- The genus-one canonical product of a nonzero entire function of order at most one converges
at every complex point. -/
theorem multipliable_canonicalProductOne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) (z : ℂ) :
    Multipliable (fun ρ : ℂ ↦ if ρ = 0 then (1 : ℂ) else
      (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ)) := by
  simpa only [add_sub_cancel, canonicalFactor] using
    multipliable_one_add_of_summable (summable_norm_canonicalFactor_sub_one hf hne ho z)

/-- The genus-one canonical product of a nonzero entire function of order at most one is entire. -/
theorem differentiable_canonicalProductOne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) : Differentiable ℂ (canonicalProductOne f) := by
  have hP : (fun z ↦ ∏' ρ : ℂ, canonicalFactor f ρ z) = canonicalProductOne f := by
    funext z; simp [canonicalProductOne_def, canonicalFactor]
  rw [← hP]
  refine differentiable_tprod_family (differentiable_canonicalFactor f) fun R ↦ ?_
  rw [hP]
  exact hasProdLocallyUniformlyOn_canonicalFactor hf hne ho R

private theorem canonicalProductOne_eq_mul_compl {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) (w : ℂ) :
    ∃ P_w : ℂ → ℂ, Differentiable ℂ P_w ∧ P_w w ≠ 0 ∧
      ∀ z : ℂ, canonicalProductOne f z = canonicalFactor f w z * P_w z := by
  classical
  let g : ℂ → ℂ → ℂ := fun ρ z ↦ if ρ = w then 1 else canonicalFactor f ρ z
  have hg_diff (ρ : ℂ) : Differentiable ℂ (g ρ) := by
    by_cases hρ : ρ = w
    · have heq : g ρ = fun _ ↦ (1 : ℂ) := funext fun _ ↦ by simp [g, hρ]
      rw [heq]; exact differentiable_const 1
    · have heq : g ρ = canonicalFactor f ρ := funext fun _ ↦ by simp [g, hρ]
      rw [heq]; exact differentiable_canonicalFactor f ρ
  have hg_bd (R : ℝ) : ∀ᶠ ρ : ℂ in cofinite, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖g ρ z - 1‖ ≤
        if ρ = 0 then (0 : ℝ)
        else 6 * (max R 0) ^ 2 * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ) := by
    filter_upwards [eventually_norm_canonicalFactor_sub_one_le hf hne ho R] with ρ hρ z hz
    by_cases hρw : ρ = w
    · simp only [g, ite_eq_left hρw, sub_self, norm_zero]
      split_ifs <;> positivity
    · simpa [g, hρw] using hρ z hz
  have hPw_diff : Differentiable ℂ (fun z ↦ ∏' ρ : ℂ, g ρ z) :=
    differentiable_tprod_family hg_diff fun R ↦
      hasProdLocallyUniformlyOn_family R
        (summable_canonicalMajorant hf hne ho (6 * (max R 0) ^ 2)) hg_diff (hg_bd R)
  have hg_norm_sum (z : ℂ) : Summable (fun ρ : ℂ ↦ ‖g ρ z - 1‖) := by
    have hu := summable_canonicalMajorant hf hne ho (6 * (max ‖z‖ 0) ^ 2)
    refine hu.of_norm_bounded_eventually ?_
    filter_upwards [hg_bd ‖z‖] with ρ hρ
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hρ z (mem_closedBall_zero_iff.mpr le_rfl)
  have hPw_ne : ∏' ρ : ℂ, g ρ w ≠ 0 := by
    have hne_all (ρ : ℂ) : 1 + (g ρ w - 1) ≠ 0 := by
      rw [add_sub_cancel]
      by_cases hρw : ρ = w
      · simp [g, hρw]
      · simp only [g, ite_eq_right hρw, canonicalFactor]
        by_cases hρ0 : ρ = 0
        · simp [hρ0]
        · simp only [ite_eq_right hρ0]
          refine pow_ne_zero _ ((Complex.weierstrassFactor_eq_zero_iff 1).not.mpr fun hdiv ↦ ?_)
          exact hρw ((div_eq_one_iff_eq hρ0).mp hdiv).symm
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hne_all (hg_norm_sum w)
  refine ⟨fun z ↦ ∏' ρ : ℂ, g ρ z, hPw_diff, hPw_ne, fun z ↦ ?_⟩
  have hm_upd : Multipliable (Function.update (fun ρ ↦ canonicalFactor f ρ z) w 1) := by
    have heq : Function.update (fun ρ ↦ canonicalFactor f ρ z) w 1 = fun ρ ↦ 1 + (g ρ z - 1) := by
      funext ρ; by_cases hρw : ρ = w <;> simp [Function.update, g, hρw]
    rw [heq]
    exact multipliable_one_add_of_summable (hg_norm_sum z)
  simpa only [canonicalProductOne_def, canonicalFactor, g] using
    Multipliable.tprod_eq_mul_tprod_ite' w hm_upd

/-- At every nonzero point `ρ`, the genus-one canonical product vanishes to the exact same order
as `f`. -/
theorem analyticOrderNatAt_canonicalProductOne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) {ρ : ℂ} (hρ : ρ ≠ 0) :
    analyticOrderNatAt (canonicalProductOne f) ρ = analyticOrderNatAt f ρ := by
  obtain ⟨P_ρ, hP_diff, hP_ne, hfac⟩ := canonicalProductOne_eq_mul_compl hf hne ho ρ
  have heq : canonicalProductOne f = canonicalFactor f ρ * P_ρ := funext hfac
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z / ρ) ρ := by fun_prop
  have hwf_ord : analyticOrderAt (fun z : ℂ ↦ Complex.weierstrassFactor 1 (z / ρ)) ρ = 1 := by
    have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := Complex.weierstrassFactor 1)
      (g := fun z : ℂ ↦ z / ρ) hlin (by rw [deriv_div_const, deriv_id'']; exact one_div_ne_zero hρ)
    rwa [div_self hρ, Complex.analyticOrderAt_weierstrassFactor_one 1] at hcomp
  have hcf_ord : analyticOrderAt (canonicalFactor f ρ) ρ = (analyticOrderNatAt f ρ : ENat) := by
    have hcf_eq : canonicalFactor f ρ =
        (fun z ↦ Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ) :=
      funext fun z ↦ by simp [canonicalFactor, hρ]
    rw [hcf_eq, analyticOrderAt_pow (f := fun z ↦ Complex.weierstrassFactor 1 (z / ρ))
      ((Complex.analyticAt_weierstrassFactor 1 _).comp hlin) (analyticOrderNatAt f ρ),
      hwf_ord, nsmul_eq_mul, mul_one]
  have htot : analyticOrderAt (canonicalProductOne f) ρ = (analyticOrderNatAt f ρ : ENat) := by
    rw [heq, analyticOrderAt_mul ((differentiable_canonicalFactor f ρ).analyticAt ρ)
      (hP_diff.analyticAt ρ), hcf_ord, (hP_diff.analyticAt ρ).analyticOrderAt_eq_zero.mpr hP_ne,
      add_zero]
  rw [analyticOrderNatAt, htot, ENat.toNat_natCast]

/-- The genus-one canonical product does not vanish away from the nonzero zeros of `f`. -/
theorem canonicalProductOne_ne_zero_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) {z : ℂ} (hz : f z ≠ 0) : canonicalProductOne f z ≠ 0 := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · obtain ⟨P_z, _, hP_ne, hfac⟩ := canonicalProductOne_eq_mul_compl hf hne ho z
    have hm0 : analyticOrderNatAt f z = 0 := by
      rw [analyticOrderNatAt, (hf.analyticAt z).analyticOrderAt_eq_zero.mpr hz]; simp
    rw [hfac z]
    simpa [canonicalFactor, hz0, hm0] using hP_ne

/-- The genus-one canonical product of a nonzero entire function of order at most one itself has
order at most one. -/
theorem orderLE_canonicalProductOne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) : TauCeti.OrderLE (canonicalProductOne f) 1 := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  set p : ℝ := (1 + min A' 2) / 2
  have hp1 : 1 < p := by have := lt_min hA' (by norm_num : (1 : ℝ) < 2); dsimp [p]; linarith
  have hp2 : p ≤ 2 := by have := min_le_right A' 2; dsimp [p]; linarith
  have hpA' : p < A' := by have := min_le_left A' 2; dsimp [p]; linarith
  have hsum := summable_analyticOrderNatAt_mul_norm_rpow hf hne ho hp1
  set M : ℝ := ∑' ρ : ℂ, if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p)
  have hbound (z : ℂ) : ‖canonicalProductOne f z‖ ≤ Real.exp ((3 * M) * ‖z‖ ^ p) := by
    have hmult := multipliable_canonicalProductOne hf hne ho z
    have hprod_norm :
        Tendsto (fun s : Finset ℂ ↦ ∏ ρ ∈ s, ‖canonicalFactor f ρ z‖)
          (SummationFilter.unconditional ℂ).filter (𝓝 ‖canonicalProductOne f z‖) := by
      rw [canonicalProductOne_def]
      exact (hmult.hasProd.norm).congr fun s ↦ by simp [canonicalFactor]
    refine le_of_tendsto hprod_norm (Eventually.of_forall fun s ↦ ?_)
    have hterm (ρ : ℂ) : ‖canonicalFactor f ρ z‖ ≤
        Real.exp (3 * ‖z‖ ^ p *
          (if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p))) := by
      by_cases hρ : ρ = 0
      · simp [canonicalFactor, hρ]
      · simp only [canonicalFactor, ite_eq_right hρ, norm_pow]
        have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
        have hdiv_rpow : ‖z / ρ‖ ^ p = ‖z‖ ^ p * ‖ρ‖ ^ (-p) := by
          rw [norm_div, div_eq_mul_inv, Real.mul_rpow (norm_nonneg z) (inv_nonneg.mpr hρpos.le),
            Real.inv_rpow hρpos.le, Real.rpow_neg hρpos.le]
        calc ‖Complex.weierstrassFactor 1 (z / ρ)‖ ^ analyticOrderNatAt f ρ
            ≤ (Real.exp (3 * ‖z / ρ‖ ^ p)) ^ analyticOrderNatAt f ρ :=
              pow_le_pow_left₀ (norm_nonneg _)
                (norm_weierstrassFactorOne_le_exp_rpow hp1.le hp2 (z / ρ)) _
          _ = Real.exp ((analyticOrderNatAt f ρ : ℝ) * (3 * (‖z‖ ^ p * ‖ρ‖ ^ (-p)))) := by
              rw [← Real.exp_natCast_mul, hdiv_rpow]
          _ = Real.exp (3 * ‖z‖ ^ p * ((analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p))) := by ring_nf
    calc ∏ ρ ∈ s, ‖canonicalFactor f ρ z‖
        ≤ ∏ ρ ∈ s, Real.exp (3 * ‖z‖ ^ p *
            (if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p))) :=
          Finset.prod_le_prod₀ (fun ρ _ ↦ norm_nonneg _) (fun ρ _ ↦ hterm ρ)
      _ = Real.exp (3 * ‖z‖ ^ p * ∑ ρ ∈ s,
            (if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p))) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp ((3 * M) * ‖z‖ ^ p) := by
          rw [show (3 * M) * ‖z‖ ^ p = 3 * ‖z‖ ^ p * M by ring]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact hsum.sum_le_tsum s fun ρ _ ↦ by split_ifs <;> positivity
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)).trans
    (TauCeti.isBigO_exp_mul_norm_rpow (3 * M) hpA')
  simpa only [one_mul, Real.norm_eq_abs, Real.abs_exp] using hbound z

/-! ### Circle avoidance and Hadamard factorization for order at most one -/

private theorem exists_avoiding_radius {a b : ℝ} (hab : a < b) (T : Finset ℝ) :
    ∃ r ∈ Set.Ioo a b, ∀ t ∈ T, (b - a) / (2 * (T.card + 1 : ℝ)) ≤ |r - t| := by
  classical
  set n : ℕ := T.card
  set δ : ℝ := (b - a) / (n + 1 : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
  have havoid : ∃ j : Fin (n + 1), ∀ t ∈ T,
      ¬ (a + (j : ℝ) * δ < t ∧ t < a + ((j : ℝ) + 1) * δ) := by
    by_contra h
    push Not at h
    let φ : Fin (n + 1) → T := fun j ↦ ⟨(h j).choose, (h j).choose_spec.1⟩
    have hφ_in (j : Fin (n + 1)) :
        a + (j : ℝ) * δ < (φ j : ℝ) ∧ (φ j : ℝ) < a + ((j : ℝ) + 1) * δ :=
      (h j).choose_spec.2
    have hφ_inj : Function.Injective φ := by
      intro j₁ j₂ hjeq
      by_contra hne
      have hval : (φ j₁ : ℝ) = (φ j₂ : ℝ) := congrArg Subtype.val hjeq
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : ((j₁ : ℕ) : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hmul := mul_le_mul_of_nonneg_right hle hδ.le
        linarith [(hφ_in j₁).2, (hφ_in j₂).1]
      · have hle : ((j₂ : ℕ) : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hmul := mul_le_mul_of_nonneg_right hle hδ.le
        linarith [(hφ_in j₂).2, (hφ_in j₁).1]
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  obtain ⟨j, hj⟩ := havoid
  refine ⟨a + ((j : ℝ) + 1 / 2) * δ, ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)], ?_⟩,
    fun t ht ↦ ?_⟩
  · have hjle : (j : ℝ) + 1 / 2 < (n + 1 : ℝ) := by
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      linarith
    have hmul : ((j : ℝ) + 1 / 2) * δ < (n + 1 : ℝ) * δ := mul_lt_mul_of_pos_right hjle hδ
    have hprod : (n + 1 : ℝ) * δ = b - a := mul_div_cancel₀ (b - a) (by positivity)
    linarith
  · have hnot := hj t ht
    rw [not_and_or, not_lt, not_lt] at hnot
    have hhalf : (b - a) / (2 * (n + 1 : ℝ)) = δ / 2 := by
      dsimp [δ]; rw [div_div, mul_comm (2 : ℝ)]
    rw [hhalf]
    rcases hnot with hle | hge
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith

private theorem norm_outer_canonicalProductOne_ge {f₀ : ℂ → ℂ} {p r : ℝ} (hp2 : p < 2)
    (hrpos : 0 < r) (hm0 : analyticOrderNatAt f₀ 0 = 0)
    (hsum_p : Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p)))
    {S_in : Finset ℂ} {z : ℂ} (hz_norm : ‖z‖ = r)
    (hfar : ∀ ρ : ℂ, ρ ∉ S_in → analyticOrderNatAt f₀ ρ ≠ 0 → 4 * r ≤ ‖ρ‖)
    (hmult_out : Multipliable ((fun ρ ↦ canonicalFactor f₀ ρ z) ∘ (↑) : ↑(S_in : Set ℂ)ᶜ → ℂ)) :
    Real.exp (-6 * (∑' ρ : ℂ, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p)) * r ^ p) ≤
      ‖∏' ρ : ↑(S_in : Set ℂ)ᶜ, canonicalFactor f₀ ρ z‖ := by
  have hprod_norm :
      Tendsto (fun t : Finset ↑(S_in : Set ℂ)ᶜ ↦ ∏ ρ ∈ t, ‖canonicalFactor f₀ ρ z‖)
        (SummationFilter.unconditional ↑(S_in : Set ℂ)ᶜ).filter
        (𝓝 ‖∏' ρ : ↑(S_in : Set ℂ)ᶜ, canonicalFactor f₀ ρ z‖) :=
    (hmult_out.hasProd.norm).congr fun t ↦ by simp
  refine ge_of_tendsto hprod_norm (Eventually.of_forall fun t ↦ ?_)
  have hterm (ρ : ↑(S_in : Set ℂ)ᶜ) :
      Real.exp (-6 * r ^ p * ((analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p))) ≤
        ‖canonicalFactor f₀ ρ z‖ := by
    by_cases hm : analyticOrderNatAt f₀ ρ = 0
    · simp [canonicalFactor, hm]
    · have hρ0 : (ρ : ℂ) ≠ 0 := fun h ↦ hm (h ▸ hm0)
      have hρpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
      have hρfar : 4 * r ≤ ‖(ρ : ℂ)‖ := hfar ρ ρ.property hm
      have hw14 : ‖z / (ρ : ℂ)‖ ≤ 1 / 4 := by
        rw [norm_div, hz_norm, div_le_div_iff₀ hρpos (by norm_num : (0 : ℝ) < 4)]; linarith
      have hwpos : 0 < ‖z / (ρ : ℂ)‖ := by rw [norm_div, hz_norm]; exact div_pos hrpos hρpos
      have hrpow_le : ‖z / (ρ : ℂ)‖ ^ 2 ≤ ‖z / (ρ : ℂ)‖ ^ p := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge hwpos (hw14.trans (by norm_num)) hp2.le
      have hdiv_rpow : ‖z / (ρ : ℂ)‖ ^ p = r ^ p * ‖(ρ : ℂ)‖ ^ (-p) := by
        rw [norm_div, hz_norm, div_eq_mul_inv, Real.mul_rpow hrpos.le (inv_nonneg.mpr hρpos.le),
          Real.inv_rpow hρpos.le, Real.rpow_neg hρpos.le]
      have hwf : Real.exp (-6 * (r ^ p * ‖(ρ : ℂ)‖ ^ (-p))) ≤
          ‖Complex.weierstrassFactor 1 (z / (ρ : ℂ))‖ :=
        (Real.exp_le_exp.mpr (by rw [← hdiv_rpow]; linarith)).trans
          (exp_neg_le_norm_weierstrassFactorOne hw14)
      simp only [canonicalFactor, ite_eq_right hρ0, norm_pow]
      calc Real.exp (-6 * r ^ p * ((analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p)))
          = (Real.exp (-6 * (r ^ p * ‖(ρ : ℂ)‖ ^ (-p)))) ^ analyticOrderNatAt f₀ ρ := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ ‖Complex.weierstrassFactor 1 (z / (ρ : ℂ))‖ ^ analyticOrderNatAt f₀ ρ :=
              pow_le_pow_left₀ (Real.exp_nonneg _) hwf _
  have hsum_le : ∑ ρ ∈ t, (analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p) ≤
      ∑' ρ : ℂ, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p) := by
    have heq : ∑ ρ ∈ t, (analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p) =
        ∑ ρ ∈ t.map (Function.Embedding.subtype _), (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p) := by
      rw [Finset.sum_map]; rfl
    rw [heq]
    exact hsum_p.sum_le_tsum _ fun ρ _ ↦ by positivity
  calc Real.exp (-6 * (∑' ρ : ℂ, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p)) * r ^ p)
      ≤ Real.exp (-6 * r ^ p * ∑ ρ ∈ t, (analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 6 * r ^ p)
        linarith
    _ = ∏ ρ ∈ t, Real.exp (-6 * r ^ p * ((analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p))) := by
        rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ ρ ∈ t, ‖canonicalFactor f₀ ρ z‖ :=
        Finset.prod_le_prod₀ (fun ρ _ ↦ Real.exp_nonneg _) (fun ρ _ ↦ hterm ρ)

private theorem norm_weierstrassFactorOne_div_ge {p r c : ℝ} (hp1 : 1 < p) (hrpos : 0 < r)
    (hc : 0 < c) {z ρ : ℂ} (hz : ‖z‖ = r) (hρ0 : ρ ≠ 0) (hρlt : ‖ρ‖ < 4 * r)
    (h1sub : c⁻¹ ≤ ‖1 - z / ρ‖) :
    Real.exp (-(4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log c)) ≤
      ‖Complex.weierstrassFactor 1 (z / ρ)‖ := by
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  have hexp_ge : Real.exp (-(4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p))) ≤ Real.exp (z / ρ).re := by
    refine Real.exp_le_exp.mpr ?_
    have hre : -‖z / ρ‖ ≤ (z / ρ).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
    have hpow1 : 1 ≤ (4 * r / ‖ρ‖) ^ (p - 1) :=
      Real.one_le_rpow ((one_le_div hρpos).mpr hρlt.le) (by linarith)
    have hnorm_le : ‖z / ρ‖ ≤ 4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) := by
      rw [norm_div, hz]
      have hfac : (4 * r / ‖ρ‖) ^ (p - 1) =
          4 ^ (p - 1) * (r ^ (p - 1) * ‖ρ‖ ^ (-(p - 1))) := by
        rw [mul_div_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
          div_eq_mul_inv, Real.mul_rpow hrpos.le (inv_nonneg.mpr hρpos.le),
          Real.inv_rpow hρpos.le, Real.rpow_neg hρpos.le]
      have hrp : r * r ^ (p - 1) = r ^ p := by
        rw [mul_comm, ← Real.rpow_add_one hrpos.ne']; ring_nf
      have hρp : ‖ρ‖⁻¹ * ‖ρ‖ ^ (-(p - 1)) = ‖ρ‖ ^ (-p) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hρpos]; ring_nf
      calc r / ‖ρ‖ = (r / ‖ρ‖) * 1 := (mul_one _).symm
        _ ≤ (r / ‖ρ‖) * (4 * r / ‖ρ‖) ^ (p - 1) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = 4 ^ (p - 1) * (r * r ^ (p - 1)) * (‖ρ‖⁻¹ * ‖ρ‖ ^ (-(p - 1))) := by
            rw [hfac, div_eq_mul_inv]; ring
        _ = 4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) := by rw [hrp, hρp]
    linarith
  rw [Complex.weierstrassFactor_one_left, norm_mul, Complex.norm_exp,
    show -(4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log c) =
      -Real.log c + -(4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p)) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log hc]
  exact mul_le_mul h1sub hexp_ge (Real.exp_nonneg _) (norm_nonneg _)

private theorem exists_circle_lower_bound_canonicalProductOne {f₀ : ℂ → ℂ}
    (hf₀ : Differentiable ℂ f₀) (hf₀0 : f₀ 0 ≠ 0) (ho : TauCeti.OrderLE f₀ 1)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C > 0, ∀ R : ℝ, 1 ≤ R → ∃ r ∈ Set.Ioo R (2 * R),
      ∀ z ∈ sphere (0 : ℂ) r, Real.exp (-C * r ^ p) ≤ ‖canonicalProductOne f₀ z‖ := by
  classical
  have hne : f₀ ≠ 0 := fun h ↦ hf₀0 (by simp [h])
  have hm0 : analyticOrderNatAt f₀ 0 = 0 := by
    rw [analyticOrderNatAt, (hf₀.analyticAt 0).analyticOrderAt_eq_zero.mpr hf₀0]; simp
  set q : ℝ := (1 + p) / 2
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hqp : q < p := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hsum_q := summable_analyticOrderNatAt_mul_norm_rpow_of_ne_zero hf₀ hf₀0 ho hq1
  have hsum_p := summable_analyticOrderNatAt_mul_norm_rpow_of_ne_zero hf₀ hf₀0 ho hp1
  set M_q : ℝ := ∑' ρ : ℂ, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-q)
  set M_p : ℝ := ∑' ρ : ℂ, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p)
  have hMq : 0 ≤ M_q := tsum_nonneg fun ρ ↦ by positivity
  have hMp : 0 ≤ M_p := tsum_nonneg fun ρ ↦ by positivity
  set δ : ℝ := (p - q) / q
  have hδ : 0 < δ := div_pos (sub_pos.mpr hqp) hq0
  set C₂ : ℝ := 16 * (8 ^ q * M_q + 1)
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  set C₃ : ℝ := 8 ^ q * M_q * (C₂ ^ δ / δ)
  have hC₃ : 0 ≤ C₃ := by positivity
  set C : ℝ := 6 * M_p + 4 ^ (p - 1) * M_p + C₃ + 1
  refine ⟨C, by positivity, fun R hR ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  set S₈ : Finset ℂ := (finite_zeros_in_closedBall hf₀ (8 * R)).toFinset
  have hS₈_mem {ρ : ℂ} : ρ ∈ S₈ ↔ analyticOrderNatAt f₀ ρ ≠ 0 ∧ ‖ρ‖ ≤ 8 * R := by simp [S₈]
  have hS₈_sum : ∑ ρ ∈ S₈, (analyticOrderNatAt f₀ ρ : ℝ) ≤ 8 ^ q * M_q * R ^ q := by
    have hterm (ρ : ℂ) (hρ : ρ ∈ S₈) : (analyticOrderNatAt f₀ ρ : ℝ) ≤
        (8 * R) ^ q * ((analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-q)) := by
      have ⟨hm, hnorm⟩ := hS₈_mem.mp hρ
      have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr (fun h ↦ hm (h ▸ hm0))
      have h1 : 1 ≤ (8 * R) ^ q * ‖ρ‖ ^ (-q) := by
        rw [Real.rpow_neg hρpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hρpos q)]
        exact Real.rpow_le_rpow hρpos.le hnorm hq0.le
      calc (analyticOrderNatAt f₀ ρ : ℝ) = (analyticOrderNatAt f₀ ρ : ℝ) * 1 := (mul_one _).symm
        _ ≤ (analyticOrderNatAt f₀ ρ : ℝ) * ((8 * R) ^ q * ‖ρ‖ ^ (-q)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = (8 * R) ^ q * ((analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-q)) := by ring
    calc ∑ ρ ∈ S₈, (analyticOrderNatAt f₀ ρ : ℝ)
        ≤ (8 * R) ^ q * ∑ ρ ∈ S₈, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-q) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (8 * R) ^ q * M_q :=
          mul_le_mul_of_nonneg_left (hsum_q.sum_le_tsum S₈ fun ρ _ ↦ by positivity) (by positivity)
      _ = 8 ^ q * M_q * R ^ q := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hRpos.le]; ring
  set T : Finset ℝ := S₈.image norm
  have hT_card : (T.card : ℝ) ≤ 8 ^ q * M_q * R ^ q := by
    have hcard_le : (S₈.card : ℝ) ≤ ∑ ρ ∈ S₈, (analyticOrderNatAt f₀ ρ : ℝ) := by
      have h1 : (S₈.card : ℝ) = ∑ _ρ ∈ S₈, (1 : ℝ) := by simp
      rw [h1]
      exact Finset.sum_le_sum fun ρ hρ ↦ by exact_mod_cast Nat.pos_of_ne_zero (hS₈_mem.mp hρ).1
    exact ((Nat.cast_le.mpr Finset.card_image_le).trans hcard_le).trans hS₈_sum
  obtain ⟨r, ⟨hrR, hr2R⟩, hr_avoid⟩ := exists_avoiding_radius (show R < 2 * R by linarith) T
  have hrpos : 0 < r := hRpos.trans hrR
  refine ⟨r, ⟨hrR, hr2R⟩, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
  set S_in : Finset ℂ := S₈.filter fun ρ ↦ ‖ρ‖ < 4 * r
  have hmult_in :
      Multipliable ((fun ρ ↦ canonicalFactor f₀ ρ z) ∘ (↑) : ↥(S_in : Set ℂ) → ℂ) :=
    Multipliable.of_finite
  have hmult_out :
      Multipliable ((fun ρ ↦ canonicalFactor f₀ ρ z) ∘ (↑) : ↥(S_in : Set ℂ)ᶜ → ℂ) := by
    have hsub := (summable_norm_canonicalFactor_sub_one hf₀ hne ho z).subtype (· ∈ (S_in : Set ℂ)ᶜ)
    simpa only [Function.comp_def, add_sub_cancel] using multipliable_one_add_of_summable hsub
  have hsplit : canonicalProductOne f₀ z =
      (∏ ρ ∈ S_in, canonicalFactor f₀ ρ z) *
        (∏' ρ : ↑(S_in : Set ℂ)ᶜ, canonicalFactor f₀ ρ z) := by
    have h := Multipliable.tprod_mul_tprod_compl (s := (S_in : Set ℂ)) hmult_in hmult_out
    have hfin : (∏' x : ↥(S_in : Set ℂ), canonicalFactor f₀ x z) =
        ∏ ρ ∈ S_in, canonicalFactor f₀ ρ z :=
      S_in.tprod_subtype' (fun ρ ↦ canonicalFactor f₀ ρ z)
    rw [hfin] at h
    simpa only [canonicalProductOne_def, canonicalFactor] using h.symm
  have hout : Real.exp (-6 * M_p * r ^ p) ≤ ‖∏' ρ : ↑(S_in : Set ℂ)ᶜ, canonicalFactor f₀ ρ z‖ := by
    refine norm_outer_canonicalProductOne_ge hp2 hrpos hm0 hsum_p hz_norm (fun ρ hρ hm ↦ ?_)
      hmult_out
    by_contra hlt
    push Not at hlt
    exact hρ (Finset.mem_filter.mpr ⟨hS₈_mem.mpr ⟨hm, by linarith⟩, hlt⟩)
  have hCR_pos : 0 < C₂ * R ^ q := mul_pos hC₂_pos (Real.rpow_pos_of_pos hRpos q)
  have hCR_ge1 : 1 ≤ C₂ * R ^ q := by
    have hRq : 1 ≤ R ^ q := Real.one_le_rpow hR hq0.le
    have hC₂_ge : 16 ≤ C₂ := by
      have h8 : 0 ≤ (8 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) q
      dsimp [C₂]; nlinarith
    nlinarith
  have hterm_in (ρ : ℂ) (hρ : ρ ∈ S_in) :
      Real.exp (-((analyticOrderNatAt f₀ ρ : ℝ) *
        (4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log (C₂ * R ^ q)))) ≤
        ‖canonicalFactor f₀ ρ z‖ := by
    have ⟨hρ8, hρlt⟩ := Finset.mem_filter.mp hρ
    have hρ0 : ρ ≠ 0 := fun h ↦ (hS₈_mem.mp hρ8).1 (h ▸ hm0)
    have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
    have hdiff_ge : R / (2 * (T.card + 1 : ℝ)) ≤ ‖z - ρ‖ := by
      have hav := hr_avoid ‖ρ‖ (Finset.mem_image.mpr ⟨ρ, hρ8, rfl⟩)
      rw [show 2 * R - R = R by ring] at hav
      exact hav.trans (by rw [← hz_norm]; exact abs_norm_sub_norm_le z ρ)
    have h1sub : (C₂ * R ^ q)⁻¹ ≤ ‖1 - z / ρ‖ := by
      have heq1 : ‖1 - z / ρ‖ = ‖z - ρ‖ / ‖ρ‖ := by
        rw [show (1 : ℂ) - z / ρ = -(z - ρ) / ρ by field_simp [hρ0]; ring, norm_div, norm_neg]
      rw [heq1]
      have hden : 16 * (T.card + 1 : ℝ) ≤ C₂ * R ^ q := by
        have hRq : 1 ≤ R ^ q := Real.one_le_rpow hR hq0.le
        dsimp [C₂]; nlinarith
      have hden_pos : 0 < 16 * (T.card + 1 : ℝ) := by positivity
      calc (C₂ * R ^ q)⁻¹ ≤ (16 * (T.card + 1 : ℝ))⁻¹ := inv_anti₀ hden_pos hden
        _ ≤ R / (8 * r * (T.card + 1 : ℝ)) := by
            rw [inv_eq_one_div, div_le_div_iff₀ hden_pos (by positivity)]; nlinarith
        _ ≤ ‖z - ρ‖ / (4 * r) := by
            rw [show R / (8 * r * (T.card + 1 : ℝ)) = (R / (2 * (T.card + 1 : ℝ))) / (4 * r) by
              rw [div_div]; congr 1; ring]
            exact div_le_div_of_nonneg_right hdiff_ge (by positivity)
        _ ≤ ‖z - ρ‖ / ‖ρ‖ := div_le_div_of_nonneg_left (norm_nonneg _) hρpos hρlt.le
    have hwf := norm_weierstrassFactorOne_div_ge hp1 hrpos hCR_pos hz_norm hρ0 hρlt h1sub
    simp only [canonicalFactor, ite_eq_right hρ0, norm_pow]
    calc Real.exp (-((analyticOrderNatAt f₀ ρ : ℝ) *
            (4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log (C₂ * R ^ q))))
        = (Real.exp (-(4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log (C₂ * R ^ q)))) ^
            analyticOrderNatAt f₀ ρ := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ ‖Complex.weierstrassFactor 1 (z / ρ)‖ ^ analyticOrderNatAt f₀ ρ :=
            pow_le_pow_left₀ (Real.exp_nonneg _) hwf _
  have hlog_le : Real.log (C₂ * R ^ q) ≤ (C₂ ^ δ / δ) * R ^ (p - q) := by
    have h1 := real_log_le_rpow_div hCR_pos hδ
    have hpow : (C₂ * R ^ q) ^ δ = C₂ ^ δ * R ^ (p - q) := by
      rw [Real.mul_rpow hC₂_pos.le (Real.rpow_nonneg hRpos.le q), ← Real.rpow_mul hRpos.le,
        show q * δ = p - q from mul_div_cancel₀ (p - q) hq0.ne']
    rwa [hpow, mul_div_right_comm] at h1
  have hsum_in_m : ∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ) ≤ 8 ^ q * M_q * R ^ q :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ Nat.cast_nonneg _).trans hS₈_sum
  have hprod_log : (∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ)) * Real.log (C₂ * R ^ q) ≤
      C₃ * r ^ p := by
    have hRqp : R ^ q * R ^ (p - q) = R ^ p := by rw [← Real.rpow_add hRpos]; ring_nf
    calc (∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ)) * Real.log (C₂ * R ^ q)
        ≤ (8 ^ q * M_q * R ^ q) * ((C₂ ^ δ / δ) * R ^ (p - q)) :=
          mul_le_mul hsum_in_m hlog_le (Real.log_nonneg hCR_ge1) (by positivity)
      _ = C₃ * R ^ p := by rw [← hRqp]; dsimp [C₃]; ring
      _ ≤ C₃ * r ^ p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRpos.le hrR.le hp0.le) hC₃
  have hin : Real.exp (-(4 ^ (p - 1) * M_p + C₃) * r ^ p) ≤
      ∏ ρ ∈ S_in, ‖canonicalFactor f₀ ρ z‖ := by
    have hsum_in_p : ∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p) ≤ M_p :=
      hsum_p.sum_le_tsum S_in fun ρ _ ↦ by positivity
    calc Real.exp (-(4 ^ (p - 1) * M_p + C₃) * r ^ p)
        ≤ Real.exp (-(4 ^ (p - 1) * r ^ p *
              (∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p)) +
            (∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ)) * Real.log (C₂ * R ^ q))) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_mul_of_nonneg_left hsum_in_p (by positivity : 0 ≤ 4 ^ (p - 1) * r ^ p)
          linarith
      _ = ∏ ρ ∈ S_in, Real.exp (-((analyticOrderNatAt f₀ ρ : ℝ) *
            (4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log (C₂ * R ^ q)))) := by
          rw [← Real.exp_sum]; congr 1
          rw [Finset.sum_neg_distrib, neg_inj, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ρ _ ↦ by ring
      _ ≤ ∏ ρ ∈ S_in, ‖canonicalFactor f₀ ρ z‖ :=
          Finset.prod_le_prod₀ (fun ρ _ ↦ Real.exp_nonneg _) hterm_in
  rw [hsplit, norm_mul, norm_prod]
  calc Real.exp (-C * r ^ p)
      ≤ Real.exp (-(4 ^ (p - 1) * M_p + C₃) * r ^ p) * Real.exp (-6 * M_p * r ^ p) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hrpos p
        dsimp [C]; nlinarith
    _ ≤ (∏ ρ ∈ S_in, ‖canonicalFactor f₀ ρ z‖) *
          ‖∏' ρ : ↑(S_in : Set ℂ)ᶜ, canonicalFactor f₀ ρ z‖ :=
        mul_le_mul hin hout (Real.exp_nonneg _) (Finset.prod_nonneg fun ρ _ ↦ norm_nonneg _)

/-- **Hadamard factorization theorem for order at most one.** Every nonzero entire function `f`
of order at most one factors as
`f z = z ^ (analyticOrderNatAt f 0) * exp (A + B * z) * canonicalProductOne f z`. -/
theorem exists_hadamard_factorization_orderOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) :
    ∃ A B : ℂ, ∀ z : ℂ,
      f z = z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z) * canonicalProductOne f z := by
  obtain ⟨f₀, hf₀, hf₀0, ho₀, hmul, hord⟩ := exists_div_pow_zero hf hne ho
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ hf₀0 (by simp [h])
  have hP_eq : canonicalProductOne f₀ = canonicalProductOne f := by
    funext z
    rw [canonicalProductOne_def, canonicalProductOne_def]
    exact tprod_congr fun ρ ↦ by by_cases hρ : ρ = 0 <;> simp [hρ, hord]
  set P : ℂ → ℂ := canonicalProductOne f₀
  have hP_diff : Differentiable ℂ P := differentiable_canonicalProductOne hf₀ hf₀_ne ho₀
  have hP_ne : P ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by have h0 := congrFun h 0; simpa [P] using h0.symm)
  set q : ℂ → ℂ := f₀ / P
  have hqm : MeromorphicOn q Set.univ :=
    MeromorphicOn.div (fun z _ ↦ (hf₀.analyticAt z).meromorphicAt)
      (fun z _ ↦ (hP_diff.analyticAt z).meromorphicAt)
  set g : ℂ → ℂ := toMeromorphicNFOn q Set.univ
  have hg_nf : MeromorphicNFOn g Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hord_g (z : ℂ) : meromorphicOrderAt g z = 0 := by
    have hord_eq : analyticOrderNatAt P z = analyticOrderNatAt f₀ z := by
      by_cases hz : z = 0
      · subst hz
        have hP0 : analyticOrderNatAt P 0 = 0 := by
          rw [analyticOrderNatAt, (hP_diff.analyticAt 0).analyticOrderAt_eq_zero.mpr (by simp [P])]
          simp
        have hf0 : analyticOrderNatAt f₀ 0 = 0 := by
          rw [analyticOrderNatAt, (hf₀.analyticAt 0).analyticOrderAt_eq_zero.mpr hf₀0]; simp
        rw [hP0, hf0]
      · exact analyticOrderNatAt_canonicalProductOne hf₀ hf₀_ne ho₀ hz
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (Set.mem_univ z),
      meromorphicOrderAt_div (hf₀.analyticAt z).meromorphicAt (hP_diff.analyticAt z).meromorphicAt,
      meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf₀ hf₀_ne z,
      meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hP_diff hP_ne z, hord_eq]
    simp
  have hg_an (z : ℂ) : AnalyticAt ℂ g z :=
    (hg_nf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hord_g z])
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z).differentiableAt
  have hg_ne (z : ℂ) : g z ≠ 0 :=
    (hg_nf (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp (hord_g z)
  have hf₀_fac (z : ℂ) : f₀ z = g z * P z := by
    have hP_ev : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 :=
      (hP_diff.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦
        analyticOrderAt_ne_top_of_differentiable hP_diff hP_ne z (analyticOrderAt_eq_top.mpr hzero)
    have hev : f₀ =ᶠ[𝓝[≠] z] fun w ↦ g w * P w := by
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z), hP_ev]
        with w hw hPw
      change f₀ w = toMeromorphicNFOn q Set.univ w * P w
      rw [hw]
      simp only [q, Pi.div_apply, div_mul_cancel₀ _ hPw]
    exact (((hf₀.analyticAt z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (((hg_an z).mul (hP_diff.analyticAt z)).continuousAt)).mp hev).eq_of_nhds
  have hg_ord : TauCeti.OrderLE g 1 := by
    rw [TauCeti.orderLE_def]
    intro A' hA'
    set p : ℝ := (1 + min A' 2) / 2
    have hp1 : 1 < p := by have := lt_min hA' (by norm_num : (1 : ℝ) < 2); dsimp [p]; linarith
    have hp2 : p < 2 := by have := min_le_right A' 2; dsimp [p]; linarith
    have hpA' : p < A' := by have := min_le_left A' 2; dsimp [p]; linarith
    obtain ⟨C, hC, hcircle⟩ := exists_circle_lower_bound_canonicalProductOne hf₀ hf₀0 ho₀ hp1 hp2
    obtain ⟨C₁, hC₁, hb⟩ := (ho₀.isBigO hp1).exists_pos
    obtain ⟨L, _, hL⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hb.bound
    set K : ℝ := (1 + C) * 2 ^ p
    have hg_bound : g =O[cobounded ℂ] fun w : ℂ ↦ Real.exp (K * ‖w‖ ^ p) := by
      refine IsBigO.of_bound C₁ ?_
      filter_upwards [eventually_cobounded_le_norm (max L 1)] with w hw
      have hw1 : 1 ≤ ‖w‖ := (le_max_right L 1).trans hw
      obtain ⟨r, ⟨hwr, hr2w⟩, hPlow⟩ := hcircle ‖w‖ hw1
      have hrpos : 0 < r := (zero_lt_one.trans_le hw1).trans hwr
      have hbound_sphere : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ C₁ * Real.exp (K * ‖w‖ ^ p) := by
        intro z hz
        have hz_norm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
        have hfz : ‖f₀ z‖ ≤ C₁ * Real.exp (r ^ p) := by
          have h := hL (hz_norm.symm ▸ ((le_max_left L 1).trans hw).trans hwr.le)
          simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hz_norm] using h
        have hPz : Real.exp (-C * r ^ p) ≤ ‖P z‖ := hPlow z hz
        have hPz_pos : 0 < ‖P z‖ := (Real.exp_pos _).trans_le hPz
        have hdiv : ‖g z‖ = ‖f₀ z‖ / ‖P z‖ :=
          (eq_div_iff hPz_pos.ne').mpr (by rw [hf₀_fac z, norm_mul])
        rw [hdiv, div_le_iff₀ hPz_pos]
        have hr2p : r ^ p ≤ 2 ^ p * ‖w‖ ^ p := by
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg w)]
          exact Real.rpow_le_rpow hrpos.le hr2w.le (by linarith)
        calc ‖f₀ z‖ ≤ C₁ * Real.exp (r ^ p) := hfz
          _ = C₁ * Real.exp ((1 + C) * r ^ p) * Real.exp (-C * r ^ p) := by
                rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ C₁ * Real.exp (K * ‖w‖ ^ p) * ‖P z‖ := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁.le)
                  hPz (Real.exp_nonneg _) (by positivity)
                dsimp [K]; nlinarith
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r)
        Metric.isBounded_ball ⟨hg_diff.differentiableOn, hg_diff.continuous.continuousOn⟩
        (fun z hz ↦ hbound_sphere z (Metric.frontier_ball_subset_sphere hz))
        (subset_closure (by simpa [mem_ball] using hwr))
      simpa only [Real.norm_eq_abs, Real.abs_exp] using hmax
    exact hg_bound.trans (TauCeti.isBigO_exp_mul_norm_rpow K hpA')
  obtain ⟨A, B, hg_exp⟩ := hg_ord.exists_eq_cexp_affine_of_forall_ne_zero hg_diff hg_ne
  exact ⟨A, B, fun z ↦ by rw [hmul z, hf₀_fac z, hg_exp z, hP_eq, mul_assoc]⟩

/-! ### Logarithmic derivative partial-fraction expansion -/

/-- The partial-fraction series of the logarithmic derivative of a nonzero entire function of
order at most one converges absolutely for every complex `s`. -/
theorem summable_logDeriv_hadamard_orderOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) (s : ℂ) :
    Summable (fun ρ : ℂ ↦
      if ρ = 0 then (0 : ℂ) else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹)) := by
  refine Summable.of_norm_bounded_eventually (summable_canonicalMajorant hf hne ho (2 * ‖s‖)) ?_
  filter_upwards [(finite_zeros_in_closedBall hf (2 * ‖s‖)).eventually_cofinite_notMem]
    with ρ hρ_far
  by_cases hρ0 : ρ = 0
  · simp [hρ0]
  by_cases hm0 : analyticOrderNatAt f ρ = 0
  · simp [hρ0, hm0]
  have hρgt : 2 * ‖s‖ < ‖ρ‖ := by
    by_contra hle; exact hρ_far ⟨hm0, not_lt.mp hle⟩
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  have hsρ_ge : ‖ρ‖ / 2 ≤ ‖s - ρ‖ := by
    have htri := norm_sub_norm_le ρ s; rw [norm_sub_rev] at htri; linarith
  have hsρ_ne : s - ρ ≠ 0 := norm_pos_iff.mp (by linarith)
  have halg : (s - ρ)⁻¹ + ρ⁻¹ = s / ((s - ρ) * ρ) := by field_simp [hsρ_ne, hρ0]; ring
  simp only [ite_eq_right hρ0, norm_mul, Complex.norm_natCast, halg, norm_div]
  calc (analyticOrderNatAt f ρ : ℝ) * (‖s‖ / (‖s - ρ‖ * ‖ρ‖))
      ≤ (analyticOrderNatAt f ρ : ℝ) * (‖s‖ / (‖ρ‖ / 2 * ‖ρ‖)) := by gcongr
    _ = 2 * ‖s‖ * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hρpos.le, Real.rpow_two]; field_simp [hρpos.ne']

private theorem logDeriv_canonicalProductOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) {s : ℂ} (hs : f s ≠ 0) :
    logDeriv (canonicalProductOne f) s =
      ∑' ρ : ℂ, if ρ = 0 then (0 : ℂ)
        else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹) := by
  have hm_s : analyticOrderNatAt f s = 0 := by
    rw [analyticOrderNatAt, (hf.analyticAt s).analyticOrderAt_eq_zero.mpr hs]; simp
  have hterm (ρ : ℂ) : logDeriv (canonicalFactor f ρ) s =
      if ρ = 0 then (0 : ℂ) else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹) := by
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have heq : canonicalFactor f 0 = fun _ ↦ (1 : ℂ) := funext fun _ ↦ by simp [canonicalFactor]
      simp [heq]
    by_cases hρs : ρ = s
    · subst hρs
      have heq : canonicalFactor f ρ = fun _ ↦ (1 : ℂ) :=
        funext fun _ ↦ by simp [canonicalFactor, hρ0, hm_s]
      simp [heq, hρ0, hm_s]
    · have heq : canonicalFactor f ρ =
          fun z ↦ (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ) :=
        funext fun z ↦ by simp [canonicalFactor, hρ0]
      have hdiff1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.weierstrassFactor 1 (z / ρ)) s :=
        ((Complex.differentiable_weierstrassFactor 1).comp (differentiable_id.div_const ρ)) s
      rw [heq, ite_eq_right hρ0, logDeriv_fun_pow hdiff1,
        logDeriv_fun_comp (f := Complex.weierstrassFactor 1) (g := fun z : ℂ ↦ z / ρ)
          (Complex.differentiable_weierstrassFactor 1 _) (differentiable_id.div_const ρ s),
        Complex.logDeriv_weierstrassFactor 1, pow_one, deriv_div_const, deriv_id'']
      have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρs)
      have h1div : (1 : ℂ) - s / ρ ≠ 0 := fun h0 ↦
        hρs ((div_eq_one_iff_eq hρ0).mp (sub_eq_zero.mp h0).symm).symm
      congr 1; field_simp [hρ0, hsρ, h1div]; ring
  have hne_fac (ρ : ℂ) : canonicalFactor f ρ s ≠ 0 := by
    by_cases hρ0 : ρ = 0
    · simp [canonicalFactor, hρ0]
    by_cases hρs : ρ = s
    · subst hρs; simp [canonicalFactor, hρ0, hm_s]
    · simp only [canonicalFactor, ite_eq_right hρ0]
      exact pow_ne_zero _ ((Complex.weierstrassFactor_eq_zero_iff 1).not.mpr fun hdiv ↦
        hρs ((div_eq_one_iff_eq hρ0).mp hdiv).symm)
  have hld := logDeriv_tprod_eq_tsum (s := ball (0 : ℂ) (‖s‖ + 1)) isOpen_ball
    (by simp [mem_ball]) hne_fac
    (fun ρ ↦ (differentiable_canonicalFactor f ρ).differentiableOn)
    ((summable_logDeriv_hadamard_orderOne hf hne ho s).congr fun ρ ↦ (hterm ρ).symm)
    ⟨_, hasProdLocallyUniformlyOn_canonicalFactor hf hne ho (‖s‖ + 1)⟩
    (by simpa only [canonicalProductOne_def, canonicalFactor] using
      canonicalProductOne_ne_zero_of_ne_zero hf hne ho hs)
  have hP_eq : (fun z ↦ ∏' ρ : ℂ, canonicalFactor f ρ z) = canonicalProductOne f :=
    funext fun z ↦ by simp [canonicalProductOne_def, canonicalFactor]
  rw [hP_eq] at hld
  exact hld.trans (tsum_congr hterm)

/-- **Logarithmic derivative of a Hadamard factorization of order at most one.** Away from zeros,
`deriv f s / f s` splits into the origin pole, the linear exponent `B`, and the convergent
partial-fraction series over nonzero zeros. -/
theorem logDeriv_hadamard_orderOne {f : ℂ → ℂ} {A B : ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1)
    (hfac : ∀ z : ℂ,
      f z = z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z) * canonicalProductOne f z)
    {s : ℂ} (hs : f s ≠ 0) :
    deriv f s / f s = (analyticOrderNatAt f 0 : ℂ) * s⁻¹ + B +
      ∑' ρ : ℂ, if ρ = 0 then (0 : ℂ)
        else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹) := by
  have hs_pow : s ^ (analyticOrderNatAt f 0) ≠ 0 := fun h0 ↦
    hs (by rw [hfac s, h0, zero_mul, zero_mul])
  have hP_ne : canonicalProductOne f s ≠ 0 := canonicalProductOne_ne_zero_of_ne_zero hf hne ho hs
  have hP_diff : Differentiable ℂ (canonicalProductOne f) :=
    differentiable_canonicalProductOne hf hne ho
  have hexp_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (A + B * z)) :=
    ((differentiable_const A).add ((differentiable_const B).mul differentiable_id)).cexp
  have hpow_diff : Differentiable ℂ (fun z : ℂ ↦ z ^ (analyticOrderNatAt f 0)) :=
    differentiable_id.pow _
  have hld_exp : logDeriv (fun z : ℂ ↦ Complex.exp (A + B * z)) s = B := by
    have hlin : HasDerivAt (fun z : ℂ ↦ A + B * z) (0 + B * 1) s :=
      (hasDerivAt_const s A).add ((hasDerivAt_id s).const_mul B)
    rw [zero_add, mul_one] at hlin
    rw [logDeriv_apply, hlin.cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hld_pow : logDeriv (fun z : ℂ ↦ z ^ (analyticOrderNatAt f 0)) s =
      (analyticOrderNatAt f 0 : ℂ) * s⁻¹ := by
    rw [logDeriv_pow, div_eq_mul_inv]
  have hf_eq : f = fun z ↦
      (z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z)) * canonicalProductOne f z :=
    funext hfac
  conv_lhs =>
    rw [← logDeriv_apply, hf_eq,
      logDeriv_fun_mul (f := fun z ↦ z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z))
        (g := canonicalProductOne f) s (mul_ne_zero hs_pow (Complex.exp_ne_zero _)) hP_ne
        (hpow_diff.mul hexp_diff s) (hP_diff s),
      logDeriv_fun_mul (f := fun z ↦ z ^ (analyticOrderNatAt f 0))
        (g := fun z ↦ Complex.exp (A + B * z)) s hs_pow (Complex.exp_ne_zero _)
        (hpow_diff s) (hexp_diff s)]
  rw [hld_pow, hld_exp, logDeriv_canonicalProductOne hf hne ho hs]

/-- `HasSum` form of the Hadamard logarithmic-derivative partial-fraction identity. -/
theorem hasSum_logDeriv_hadamard_orderOne {f : ℂ → ℂ} {A B : ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1)
    (hfac : ∀ z : ℂ,
      f z = z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z) * canonicalProductOne f z)
    {s : ℂ} (hs : f s ≠ 0) :
    HasSum (fun ρ : ℂ ↦ if ρ = 0 then (0 : ℂ)
        else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹))
      (deriv f s / f s - (analyticOrderNatAt f 0 : ℂ) * s⁻¹ - B) := by
  rw [(summable_logDeriv_hadamard_orderOne hf hne ho s).hasSum_iff]
  linear_combination -(logDeriv_hadamard_orderOne hf hne ho hfac hs)

/-- Real-part version of the Hadamard logarithmic-derivative partial-fraction identity. -/
theorem re_logDeriv_hadamard_orderOne {f : ℂ → ℂ} {A B : ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1)
    (hfac : ∀ z : ℂ,
      f z = z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z) * canonicalProductOne f z)
    {s : ℂ} (hs : f s ≠ 0) :
    Summable (fun ρ : ℂ ↦ if ρ = 0 then (0 : ℝ)
        else (analyticOrderNatAt f ρ : ℝ) * ((s - ρ)⁻¹ + ρ⁻¹).re) ∧
      (deriv f s / f s).re = (analyticOrderNatAt f 0 : ℝ) * (s⁻¹).re + B.re +
        ∑' ρ : ℂ, if ρ = 0 then (0 : ℝ)
          else (analyticOrderNatAt f ρ : ℝ) * ((s - ρ)⁻¹ + ρ⁻¹).re := by
  have hhs := (hasSum_logDeriv_hadamard_orderOne hf hne ho hfac hs).map Complex.reCLM
    Complex.reCLM.continuous
  have hfn : (Complex.reCLM ∘ fun ρ : ℂ ↦ if ρ = 0 then (0 : ℂ)
        else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹)) =
      fun ρ : ℂ ↦ if ρ = 0 then (0 : ℝ)
        else (analyticOrderNatAt f ρ : ℝ) * ((s - ρ)⁻¹ + ρ⁻¹).re :=
    funext fun ρ ↦ by by_cases hρ : ρ = 0 <;> simp [hρ]
  rw [hfn] at hhs
  refine ⟨hhs.summable, ?_⟩
  have hval := hhs.tsum_eq
  simp only [Complex.reCLM_apply, sub_re, mul_re, natCast_re, natCast_im, zero_mul,
    sub_zero] at hval
  linarith

/-- **Shifted difference of logarithmic derivatives.** Subtracting the partial-fraction formulas at
two nonzeros `s₁` and `s₂` eliminates both `B` and the convergence terms `ρ⁻¹`, yielding an
absolutely convergent series over all zeros (including `ρ = 0`). -/
theorem logDeriv_sub_logDeriv_hadamard_orderOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) {s₁ s₂ : ℂ} (hs₁ : f s₁ ≠ 0) (hs₂ : f s₂ ≠ 0) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ - (s₂ - ρ)⁻¹)) ∧
      deriv f s₁ / f s₁ - deriv f s₂ / f s₂ =
        ∑' ρ : ℂ, (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ - (s₂ - ρ)⁻¹) := by
  obtain ⟨A, B, hfac⟩ := exists_hadamard_factorization_orderOne hf hne ho
  have hsub := (hasSum_logDeriv_hadamard_orderOne hf hne ho hfac hs₁).sub
    (hasSum_logDeriv_hadamard_orderOne hf hne ho hfac hs₂)
  have hfn : (fun ρ : ℂ ↦
      (if ρ = 0 then (0 : ℂ) else (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ + ρ⁻¹)) -
      (if ρ = 0 then (0 : ℂ) else (analyticOrderNatAt f ρ : ℂ) * ((s₂ - ρ)⁻¹ + ρ⁻¹))) =
      fun ρ : ℂ ↦ if ρ = 0 then (0 : ℂ)
        else (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ - (s₂ - ρ)⁻¹) := by
    funext ρ
    by_cases hρ : ρ = 0
    · simp [hρ]
    · simp only [ite_eq_right hρ]; ring
  rw [hfn] at hsub
  have hfull : Summable (fun ρ : ℂ ↦
      (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ - (s₂ - ρ)⁻¹)) := by
    refine hsub.summable.congr_cofinite ?_
    filter_upwards [(Set.finite_singleton (0 : ℂ)).eventually_cofinite_notMem] with ρ hρ
    simp [show ρ ≠ 0 by simpa using hρ]
  refine ⟨hfull, ?_⟩
  rw [hfull.tsum_eq_add_tsum_ite (0 : ℂ), hsub.tsum_eq]
  simp only [sub_zero]; ring

/-- Real-part version of the shifted logarithmic-derivative difference formula. -/
theorem re_logDeriv_sub_re_logDeriv_hadamard_orderOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) {s₁ s₂ : ℂ} (hs₁ : f s₁ ≠ 0) (hs₂ : f s₂ ≠ 0) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * (((s₁ - ρ)⁻¹).re - ((s₂ - ρ)⁻¹).re)) ∧
      (deriv f s₁ / f s₁).re - (deriv f s₂ / f s₂).re =
        ∑' ρ : ℂ, (analyticOrderNatAt f ρ : ℝ) * (((s₁ - ρ)⁻¹).re - ((s₂ - ρ)⁻¹).re) := by
  obtain ⟨hsum, heq⟩ := logDeriv_sub_logDeriv_hadamard_orderOne hf hne ho hs₁ hs₂
  have hhs := hsum.hasSum.map Complex.reCLM Complex.reCLM.continuous
  have hfn : (Complex.reCLM ∘ fun ρ : ℂ ↦
        (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ - (s₂ - ρ)⁻¹)) =
      fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * (((s₁ - ρ)⁻¹).re - ((s₂ - ρ)⁻¹).re) :=
    funext fun ρ ↦ by simp
  rw [hfn] at hhs
  refine ⟨hhs.summable, ?_⟩
  rw [← sub_re, heq, ← Complex.reCLM_apply, ← hhs.tsum_eq]

/-! ### Functional-equation specialization for `AnalyticLFunctionData` -/

/-- If all zeros of an order-at-most-one entire function `f` with `f 0 ≠ 0` lie in a vertical
strip `|Re ρ| ≤ M`, then `∑' ρ, analyticOrderNatAt f ρ * Re (ρ⁻¹)` converges absolutely. -/
theorem summable_re_inv_of_bdd_re {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (ho : TauCeti.OrderLE f 1) (hre : ∃ M : ℝ, ∀ ρ : ℂ, f ρ = 0 → |ρ.re| ≤ M) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * (ρ⁻¹).re) := by
  obtain ⟨M, hM⟩ := hre
  have hsum2 := summable_analyticOrderNatAt_mul_norm_rpow_of_ne_zero hf hf0 ho
    (by norm_num : (1 : ℝ) < 2)
  refine Summable.of_norm_bounded (hsum2.mul_left (max M 0)) fun ρ ↦ ?_
  by_cases hm : analyticOrderNatAt f ρ = 0
  · simp only [hm, Nat.cast_zero, zero_mul, norm_zero]; positivity
  · have hfz : f ρ = 0 := by
      by_contra hne
      exact hm (by rw [analyticOrderNatAt, (hf.analyticAt ρ).analyticOrderAt_eq_zero.mpr hne]; simp)
    have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr (fun h ↦ hf0 (h ▸ hfz))
    have hinv_re : |(ρ⁻¹).re| = |ρ.re| * ‖ρ‖ ^ (-2 : ℝ) := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq, abs_div, abs_of_nonneg (sq_nonneg ‖ρ‖),
        div_eq_mul_inv, Real.rpow_neg hρpos.le, Real.rpow_two]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hinv_re]
    have hMρ : |ρ.re| ≤ max M 0 := (hM ρ hfz).trans (le_max_left M 0)
    calc (analyticOrderNatAt f ρ : ℝ) * (|ρ.re| * ‖ρ‖ ^ (-2 : ℝ))
        ≤ (analyticOrderNatAt f ρ : ℝ) * (max M 0 * ‖ρ‖ ^ (-2 : ℝ)) := by gcongr
      _ = max M 0 * ((analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ)) := by ring

/-- Summability of `m(ρ) * Re (ρ⁻¹)` over the zeros of an `AnalyticLFunctionData` entire
completion whose zeros lie in the critical strip `0 ≤ Re ρ ≤ 1`. -/
theorem summable_re_inv_entireCompletion {d : AnalyticLFunctionData}
    (hmc : d.HasMeromorphicContinuation) (ho : TauCeti.OrderLE d.entireCompletion 1)
    (h0 : d.entireCompletion 0 ≠ 0)
    (hstrip : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re) :=
  summable_re_inv_of_bdd_re hmc.differentiable_entireCompletion h0 ho
    ⟨1, fun ρ hρ ↦ abs_le.mpr ⟨by linarith [(hstrip ρ hρ).1], (hstrip ρ hρ).2⟩⟩

/-- **Symmetry of `Re B` in the Hadamard factorization of an L-function.** From the functional
equation and critical-strip zero location of `d.entireCompletion`, the real part of the linear
exponent `B` equals `- ∑' ρ, m(ρ) * Re (ρ⁻¹)`. -/
theorem re_hadamardB_eq_neg_tsum {d : AnalyticLFunctionData} {A B : ℂ}
    (hmc : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (ho : TauCeti.OrderLE d.entireCompletion 1) (h0 : d.entireCompletion 0 ≠ 0)
    (hstrip : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    (hfac : ∀ z : ℂ, d.entireCompletion z =
      z ^ (analyticOrderNatAt d.entireCompletion 0) * Complex.exp (A + B * z) *
        canonicalProductOne d.entireCompletion z) :
    B.re = - ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re := by
  have hf := hmc.differentiable_entireCompletion
  have hne : d.entireCompletion ≠ 0 := fun h ↦ h0 (by simp [h])
  have hm0 : analyticOrderNatAt d.entireCompletion 0 = 0 := by
    rw [analyticOrderNatAt, (hf.analyticAt 0).analyticOrderAt_eq_zero.mpr h0]; simp
  have h1_ne : d.entireCompletion 1 ≠ 0 := by
    have hsym := hfe.entireCompletion_one_sub_conj hmc 0
    simp only [map_zero, sub_zero] at hsym
    rw [hsym]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (norm_ne_zero_iff.mp (by simp [hfe.norm_rootNumber])))
      (by simpa using h0)
  have hld0 := logDeriv_hadamard_orderOne hf hne ho hfac h0
  have hsum0 : (∑' ρ : ℂ, if ρ = 0 then (0 : ℂ)
      else (analyticOrderNatAt d.entireCompletion ρ : ℂ) * ((0 - ρ)⁻¹ + ρ⁻¹)) = 0 :=
    (tsum_congr fun ρ ↦ by by_cases hρ : ρ = 0 <;> simp [hρ]).trans tsum_zero
  rw [hm0, Nat.cast_zero, zero_mul, zero_add, hsum0, add_zero] at hld0
  have hfe0 := hfe.logDeriv_entireCompletion_one_sub_conj hmc 0
  simp only [map_zero, sub_zero, logDeriv_apply] at hfe0
  rw [hld0] at hfe0
  have hre1_fe : (deriv d.entireCompletion 1 / d.entireCompletion 1).re = -B.re := by
    simpa using congrArg Complex.re hfe0
  obtain ⟨_, hre1_had⟩ := re_logDeriv_hadamard_orderOne hf hne ho hfac h1_ne
  rw [hm0, Nat.cast_zero, zero_mul, zero_add] at hre1_had
  have hsum_inv := summable_re_inv_entireCompletion hmc ho h0 hstrip
  let e : ℂ ≃ ℂ :=
    { toFun := fun ρ ↦ 1 - conj ρ, invFun := fun ρ ↦ 1 - conj ρ,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  have hord_sym (ρ : ℂ) :
      analyticOrderNatAt d.entireCompletion (1 - conj ρ) =
        analyticOrderNatAt d.entireCompletion ρ := by
    have hm := hfe.meromorphicOrderAt_entireCompletion_one_sub_conj hmc ρ
    rw [meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf hne (1 - conj ρ),
      meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf hne ρ] at hm
    exact_mod_cast WithTop.coe_inj.mp hm
  have hinv_sym (ρ : ℂ) : ((1 - conj ρ)⁻¹).re = ((1 - ρ)⁻¹).re := by
    rw [show (1 - conj ρ)⁻¹ = conj ((1 - ρ)⁻¹) by simp, Complex.conj_re]
  have hsum_one_sub :
      Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((1 - ρ)⁻¹).re) :=
    (hsum_inv.comp_injective e.injective).congr fun ρ ↦ by
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, hord_sym ρ, hinv_sym ρ]
  have htsum_one_sub :
      (∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((1 - ρ)⁻¹).re) =
        ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re := by
    rw [← e.tsum_eq (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re)]
    exact tsum_congr fun ρ ↦ by simp only [e, Equiv.coe_fn_mk, hord_sym ρ, hinv_sym ρ]
  have hcongr : (fun ρ : ℂ ↦ if ρ = 0 then (0 : ℝ)
        else (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((1 - ρ)⁻¹ + ρ⁻¹).re) =
      fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((1 - ρ)⁻¹).re +
        (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re := by
    funext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [hm0]
    · simp only [ite_eq_right hρ, add_re, mul_add]
  rw [hcongr, hsum_one_sub.tsum_add hsum_inv, htsum_one_sub] at hre1_had
  linarith

/-- **Clean positive partial-fraction identity for completed L-functions.** For every `s` where
`d.entireCompletion s ≠ 0`, the series `∑' ρ, m(ρ) * Re ((s - ρ)⁻¹)` converges and equals
`Re (deriv d.entireCompletion s / d.entireCompletion s)`. -/
theorem re_logDeriv_entireCompletion_eq_tsum {d : AnalyticLFunctionData}
    (hmc : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (ho : TauCeti.OrderLE d.entireCompletion 1) (h0 : d.entireCompletion 0 ≠ 0)
    (hstrip : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {s : ℂ} (hs : d.entireCompletion s ≠ 0) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re) ∧
      (deriv d.entireCompletion s / d.entireCompletion s).re =
        ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re := by
  have hf := hmc.differentiable_entireCompletion
  have hne : d.entireCompletion ≠ 0 := fun h ↦ h0 (by simp [h])
  have hm0 : analyticOrderNatAt d.entireCompletion 0 = 0 := by
    rw [analyticOrderNatAt, (hf.analyticAt 0).analyticOrderAt_eq_zero.mpr h0]; simp
  obtain ⟨A, B, hfac⟩ := exists_hadamard_factorization_orderOne hf hne ho
  obtain ⟨hsum_pair, hre_had⟩ := re_logDeriv_hadamard_orderOne hf hne ho hfac hs
  have hB := re_hadamardB_eq_neg_tsum hmc hfe ho h0 hstrip hfac
  have hsum_inv := summable_re_inv_entireCompletion hmc ho h0 hstrip
  have hpair_eq : (fun ρ : ℂ ↦ if ρ = 0 then (0 : ℝ)
        else (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹ + ρ⁻¹).re) =
      fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re +
        (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re := by
    funext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [hm0]
    · simp only [ite_eq_right hρ, add_re, mul_add]
  rw [hpair_eq] at hsum_pair hre_had
  have hsum_s :
      Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re) := by
    simpa only [add_sub_cancel_right] using hsum_pair.sub hsum_inv
  refine ⟨hsum_s, ?_⟩
  rw [hm0, Nat.cast_zero, zero_mul, zero_add, hsum_s.tsum_add hsum_inv, hB] at hre_had
  linarith

end TauCeti.LFunctions
