/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HadamardFactorization.Factorization
public import Mathlib.Data.EReal.Operations
public import TauCeti.Analysis.Complex.FiniteOrder

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Extended-Real Growth Order of Entire Functions and Quantitative Criteria

This module defines the extended-real growth order `Complex.exactGrowthOrder` taking values in
`EReal` (`[-∞, +∞]`), proves equivalence with `Complex.growthOrder` on finite-order entire
functions and `⊤` on infinite-order entire functions, and develops quantitative maximum-modulus
upper and lower comparison criteria together with concrete benchmark witnesses across orders `0`,
`n ≥ 1`, and `+∞`.

## Main declarations

* `Complex.exactGrowthOrder`, `Complex.exactGrowthOrder_def`: extended-real order
  `limsup_{r → ∞} (log (log (maxModulus f r)) / log r)` in `EReal`.
* `Complex.exactGrowthOrder_const`, `Complex.exactGrowthOrder_of_isConst`: constant maps have
  extended-real growth order `0`.
* `Complex.exactGrowthOrder_eq_growthOrder`,
  `Complex.exactGrowthOrder_eq_top_of_not_isFiniteOrder`, `Complex.exactGrowthOrder_nonneg`,
  `Complex.orderLE_iff_exactGrowthOrder_le`: identification with `Complex.growthOrder` on
  finite-order entire functions, `+∞` on infinite-order entire functions, and `TauCeti.OrderLE`.
* `Complex.exactGrowthOrder_le_of_eventually_maxModulus_le_exp`,
  `Complex.exactGrowthOrder_le_of_eventually_maxModulus_le_mul_exp`,
  `Complex.exactGrowthOrder_eq_zero_of_eventually_maxModulus_le`,
  `Complex.exactGrowthOrder_eq_zero_of_eventually_maxModulus_le_exp_of_tendsto`,
  `Complex.exactGrowthOrder_eq_zero_of_eventually_maxModulus_le_exp_div_log_log`,
  `Complex.le_exactGrowthOrder_of_frequently_le`,
  `Complex.le_exactGrowthOrder_of_maxModulus_ge_seq`,
  `Complex.exactGrowthOrder_eq_top_of_maxModulus_ge_exp_exp_seq`: upper and lower growth-order
  comparison criteria.
* `Complex.exactGrowthOrder_polynomial`, `Complex.exactGrowthOrder_cexp_pow`,
  `Complex.exactGrowthOrder_cexp`, `Complex.exactGrowthOrder_cexp_cexp`: benchmark witnesses at
  orders `0`, `n ≥ 1`, and `⊤`.

## References

* Adi Glücksam, Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire
  Functions*, arXiv:2511.23343 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Bornology Asymptotics Topology

namespace Complex

/-! ### 1. Extended-real growth order and equivalence with finite order -/

/-- Extended-real growth order `limsup_{r → ∞} (log (log (maxModulus f r)) / log r)` in
`EReal`, taking finite nonnegative values on finite-order entire functions and `⊤` on
infinite-order entire functions. -/
noncomputable def exactGrowthOrder (f : ℂ → ℂ) : EReal :=
  Filter.limsup
    (fun r : ℝ ↦ ((Real.log (Real.log (maxModulus f r)) / Real.log r : ℝ) : EReal)) atTop

/-- Definitional formula for `Complex.exactGrowthOrder`. -/
theorem exactGrowthOrder_def (f : ℂ → ℂ) :
    exactGrowthOrder f =
      Filter.limsup
        (fun r : ℝ ↦ ((Real.log (Real.log (maxModulus f r)) / Real.log r : ℝ) : EReal)) atTop :=
  rfl

private theorem tendsto_const_div_log_atTop (K : ℝ) :
    Tendsto (fun r : ℝ ↦ K / Real.log r) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

/-- Every constant complex function has extended-real growth order `0`. -/
@[simp]
theorem exactGrowthOrder_const (c : ℂ) : exactGrowthOrder (fun _ : ℂ ↦ c) = 0 := by
  rw [exactGrowthOrder_def]
  have ht :
      Tendsto (fun r : ℝ ↦
        ((Real.log (Real.log (maxModulus (fun _ : ℂ ↦ c) r)) / Real.log r : ℝ) : EReal))
        atTop (nhds (0 : EReal)) := by
    have hreal :
        Tendsto (fun r : ℝ ↦ Real.log (Real.log (maxModulus (fun _ : ℂ ↦ c) r)) / Real.log r)
          atTop (nhds 0) := by
      refine (tendsto_const_div_log_atTop (Real.log (Real.log ‖c‖))).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [maxModulus_const c hr]
    exact EReal.tendsto_coe.mpr hreal
  exact ht.limsup_eq

/-- Any constant function `f : ℂ → ℂ` satisfies `exactGrowthOrder f = 0`. -/
theorem exactGrowthOrder_of_isConst {f : ℂ → ℂ} (hc : f.IsConst) : exactGrowthOrder f = 0 := by
  have hf : f = fun _ : ℂ ↦ f 0 := funext fun z ↦ hc z 0
  rw [hf]
  exact exactGrowthOrder_const (f 0)

private theorem isCoboundedUnder_le_ereal (u : ℝ → EReal) :
    IsCoboundedUnder (· ≤ ·) atTop u :=
  ⟨⊥, by simp⟩

private theorem isBoundedUnder_le_ereal (u : ℝ → EReal) :
    IsBoundedUnder (· ≤ ·) atTop u :=
  ⟨⊤, by simp⟩

private theorem limsup_coe_eq_coe_limsup {q : ℝ → ℝ}
    (hcobdd : IsCoboundedUnder (· ≤ ·) atTop q) (hbdd : IsBoundedUnder (· ≤ ·) atTop q) :
    Filter.limsup (fun r : ℝ ↦ (q r : EReal)) atTop =
      ((Filter.limsup q atTop : ℝ) : EReal) := by
  set L : ℝ := Filter.limsup q atTop
  refine le_antisymm ?_ ?_
  · refine EReal.le_of_forall_lt_iff_le.mp fun a ha ↦ ?_
    have ha' : L < a := EReal.coe_lt_coe_iff.mp ha
    have hev : ∀ᶠ r : ℝ in atTop, (q r : EReal) ≤ (a : EReal) :=
      (Filter.eventually_lt_of_limsup_lt ha' hbdd).mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h.le
    exact Filter.limsup_le_of_le (isCoboundedUnder_le_ereal _) hev
  · by_contra! hlt
    obtain ⟨q₀, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt hlt
    have ha : (q₀ : ℝ) < L := EReal.coe_lt_coe_iff.mp hq₂
    have hfreq : ∃ᶠ r : ℝ in atTop, ((q₀ : ℝ) : EReal) ≤ (q r : EReal) :=
      (Filter.frequently_lt_of_lt_limsup hcobdd ha).mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h.le
    exact not_le_of_gt hq₁ (Filter.le_limsup_of_frequently_le hfreq (isBoundedUnder_le_ereal _))

/-- On finite-order entire functions, `Complex.exactGrowthOrder` agrees with `Complex.growthOrder`.
-/
theorem exactGrowthOrder_eq_growthOrder {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hfin : TauCeti.IsFiniteOrder f) : exactGrowthOrder f = (growthOrder f : EReal) := by
  by_cases hc : f.IsConst
  · rw [exactGrowthOrder_of_isConst hc, growthOrder_of_isConst hc, EReal.coe_zero]
  set q : ℝ → ℝ := fun r ↦ Real.log (Real.log (maxModulus f r)) / Real.log r
  have hev_exp : ∀ᶠ r : ℝ in atTop, Real.exp 1 ≤ maxModulus f r :=
    (tendsto_maxModulus_atTop hf hc).eventually_ge_atTop (Real.exp 1)
  have hev_nonneg : ∀ᶠ r : ℝ in atTop, 0 ≤ q r := by
    filter_upwards [hev_exp, eventually_gt_atTop (1 : ℝ)] with r hM hr1
    have hlogM : 1 ≤ Real.log (maxModulus f r) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hM
    exact div_nonneg (Real.log_nonneg hlogM) (Real.log_pos hr1).le
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop q :=
    isCoboundedUnder_le_of_eventually_le atTop hev_nonneg
  have hev_upper : ∀ᶠ r : ℝ in atTop, q r ≤ growthOrder f + 1 := by
    set A'' : ℝ := growthOrder f + 1 / 2
    have hA''_pos : 0 < A'' := by
      have := growthOrder_nonneg f
      dsimp [A'']
      linarith
    have hA''_gt : growthOrder f < A'' := by dsimp [A'']; linarith
    obtain ⟨C, _, hO⟩ := ((orderLE_growthOrder hfin).isBigO hA''_gt).exists_pos
    obtain ⟨R₀, _, hR₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hO.bound
    set C' : ℝ := max C 1
    have hC'_pos : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
    have hev_rpow : ∀ᶠ r : ℝ in atTop, Real.log C' ≤ r ^ A'' :=
      (tendsto_rpow_atTop hA''_pos).eventually_ge_atTop (Real.log C')
    have hev_log2 : ∀ᶠ r : ℝ in atTop, Real.log 2 / Real.log r ≤ 1 / 2 :=
      ((tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
    filter_upwards [hev_exp, eventually_gt_atTop (max R₀ 1), hev_rpow, hev_log2]
      with r hM hrR hlogC hlog2
    have hr1 : 1 < r := (le_max_right R₀ 1).trans_lt hrR
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hM_le : maxModulus f r ≤ Real.exp (2 * r ^ A'') := by
      have hsph : maxModulus f r ≤ C' * Real.exp (r ^ A'') := by
        refine (maxModulus_le_iff hf.continuous hr_pos.le).mpr fun z hz ↦ ?_
        have hz_norm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
        have h := hR₀ (hz_norm.symm ▸ ((le_max_left R₀ 1).trans hrR.le))
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hz_norm] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      refine hsph.trans ?_
      rw [← Real.exp_log hC'_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hlogM_ge1 : 1 ≤ Real.log (maxModulus f r) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hM
    have hlogM_le : Real.log (maxModulus f r) ≤ 2 * r ^ A'' := by
      simpa only [Real.log_exp] using
        Real.log_le_log ((Real.exp_pos 1).trans_le hM) hM_le
    have hloglog_le :
        Real.log (Real.log (maxModulus f r)) ≤ Real.log 2 + A'' * Real.log r := by
      calc Real.log (Real.log (maxModulus f r))
          ≤ Real.log (2 * r ^ A'') := Real.log_le_log (zero_lt_one.trans_le hlogM_ge1) hlogM_le
        _ = Real.log 2 + A'' * Real.log r := by
            rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hr_pos A'').ne',
              Real.log_rpow hr_pos]
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
    have hq_le : q r ≤ Real.log 2 / Real.log r + A'' := by
      dsimp [q]
      rw [div_le_iff₀ hlogr_pos, add_mul, div_mul_cancel₀ _ hlogr_pos.ne']
      exact hloglog_le
    dsimp [A''] at hq_le
    linarith
  have hbdd : IsBoundedUnder (· ≤ ·) atTop q := isBoundedUnder_of_eventually_le hev_upper
  have hlim := limsup_coe_eq_coe_limsup hcobdd hbdd
  rw [exactGrowthOrder_def]
  change Filter.limsup (fun r : ℝ ↦ (q r : EReal)) atTop = (growthOrder f : EReal)
  rw [hlim, growthOrder_eq_limsup_log_log_maxModulus hf hfin hc]

/-- Every entire function not of finite order has extended-real growth order `⊤`. -/
theorem exactGrowthOrder_eq_top_of_not_isFiniteOrder {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hinf : ¬ TauCeti.IsFiniteOrder f) : exactGrowthOrder f = ⊤ := by
  by_contra! hne
  obtain ⟨q, hq1, _⟩ := EReal.exists_rat_btwn_of_lt (lt_top_iff_ne_top.mpr hne)
  set M : ℝ := (q : ℝ)
  have hq1' : exactGrowthOrder f < (M : EReal) := by simpa [M] using hq1
  set A : ℝ := max M 0 + 1
  have hno : ¬ TauCeti.OrderLE f A := fun hA ↦ hinf hA.isFiniteOrder
  rw [TauCeti.orderLE_def] at hno
  push Not at hno
  obtain ⟨A', hA', hnotO⟩ := hno
  have hM_lt : M < A' := by have := le_max_left M 0; dsimp [A] at hA'; linarith
  have hfreq :
      ∃ᶠ r : ℝ in atTop,
        (M : EReal) ≤
          ((Real.log (Real.log (maxModulus f r)) / Real.log r : ℝ) : EReal) := by
    rw [Filter.frequently_atTop]
    intro R₀
    have hfreq_z : ∃ᶠ z : ℂ in cobounded ℂ, ¬ (‖f z‖ ≤ 1 * ‖Real.exp (‖z‖ ^ A')‖) := by
      intro hev
      have hev' : ∀ᶠ z : ℂ in cobounded ℂ, ‖f z‖ ≤ 1 * ‖Real.exp (‖z‖ ^ A')‖ := by
        simpa using hev
      exact hnotO (IsBigO.of_bound 1 hev')
    have hR₀_ev : ∀ᶠ z : ℂ in cobounded ℂ, max (max R₀ (Real.exp 1)) 2 ≤ ‖z‖ :=
      eventually_cobounded_le_norm (max (max R₀ (Real.exp 1)) 2)
    obtain ⟨z, hnz, hz_norm⟩ := (hfreq_z.and_eventually hR₀_ev).exists
    have hfz : Real.exp (‖z‖ ^ A') < ‖f z‖ := by
      simpa [one_mul, Real.norm_eq_abs, Real.abs_exp] using lt_of_not_ge hnz
    have hrR₀ : R₀ ≤ ‖z‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hz_norm)
    have hr1 : 1 < ‖z‖ := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hz_norm)
    have hr_pos : 0 < ‖z‖ := zero_lt_one.trans hr1
    have hM_gt : Real.exp (‖z‖ ^ A') < maxModulus f ‖z‖ :=
      hfz.trans_le (norm_le_maxModulus_self hf.continuous z)
    have hlogM : ‖z‖ ^ A' < Real.log (maxModulus f ‖z‖) := by
      rw [← Real.log_exp (‖z‖ ^ A')]
      exact Real.log_lt_log (Real.exp_pos _) hM_gt
    have hloglog : A' * Real.log ‖z‖ < Real.log (Real.log (maxModulus f ‖z‖)) := by
      rw [← Real.log_rpow hr_pos]
      exact Real.log_lt_log (Real.rpow_pos_of_pos hr_pos A') hlogM
    have hq : M ≤ Real.log (Real.log (maxModulus f ‖z‖)) / Real.log ‖z‖ :=
      hM_lt.le.trans ((lt_div_iff₀ (Real.log_pos hr1)).mpr hloglog).le
    exact ⟨‖z‖, hrR₀, EReal.coe_le_coe_iff.mpr hq⟩
  exact not_le_of_gt hq1' (Filter.le_limsup_of_frequently_le hfreq (isBoundedUnder_le_ereal _))

/-- Every entire function `f : ℂ → ℂ` has nonnegative extended-real growth order. -/
theorem exactGrowthOrder_nonneg {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    0 ≤ exactGrowthOrder f := by
  by_cases hfin : TauCeti.IsFiniteOrder f
  · rw [exactGrowthOrder_eq_growthOrder hf hfin, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact growthOrder_nonneg f
  · rw [exactGrowthOrder_eq_top_of_not_isFiniteOrder hf hfin]
    exact le_top

/-- For every entire function `f : ℂ → ℂ` and `0 ≤ A`, `TauCeti.OrderLE f A` holds if and only
if `exactGrowthOrder f ≤ (A : EReal)`. -/
theorem orderLE_iff_exactGrowthOrder_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A : ℝ}
    (hA : 0 ≤ A) : TauCeti.OrderLE f A ↔ exactGrowthOrder f ≤ (A : EReal) := by
  by_cases hfin : TauCeti.IsFiniteOrder f
  · rw [orderLE_iff_growthOrder_le hfin hA, exactGrowthOrder_eq_growthOrder hf hfin,
      EReal.coe_le_coe_iff]
  · refine ⟨fun h ↦ False.elim (hfin h.isFiniteOrder), fun h ↦ ?_⟩
    rw [exactGrowthOrder_eq_top_of_not_isFiniteOrder hf hfin] at h
    exact False.elim (by simp at h)

/-! ### 2. Maximum-modulus upper and lower order criteria -/

/-- **Finite-order upper bound via `maxModulus`:** if `α ≥ 0`, `C > 0`, and eventually
`maxModulus f r ≤ Real.exp (C * r ^ α)`, then `TauCeti.OrderLE f α` and
`exactGrowthOrder f ≤ (α : EReal)`. -/
theorem exactGrowthOrder_le_of_eventually_maxModulus_le_exp {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {α C : ℝ} (hα : 0 ≤ α) (_ : 0 < C)
    (hM : ∀ᶠ r : ℝ in atTop, maxModulus f r ≤ Real.exp (C * r ^ α)) :
    TauCeti.OrderLE f α ∧ exactGrowthOrder f ≤ (α : EReal) := by
  have ho : TauCeti.OrderLE f α := by
    rw [TauCeti.orderLE_def]
    intro A' hA'
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hM
    have hpow : ∀ᶠ r : ℝ in atTop, C ≤ r ^ (A' - α) :=
      (tendsto_rpow_atTop (sub_pos.mpr hA')).eventually_ge_atTop C
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (hpow.and (eventually_gt_atTop (1 : ℝ)))
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_cobounded_le_norm (max R₀ R₁)] with z hz
    have hzR₀ : R₀ ≤ ‖z‖ := (le_max_left R₀ R₁).trans hz
    have hzR₁ : R₁ ≤ ‖z‖ := (le_max_right R₀ R₁).trans hz
    have hMz := hR₀ ‖z‖ hzR₀
    obtain ⟨hC_le, hgt1⟩ := hR₁ ‖z‖ hzR₁
    have hr_pos : 0 < ‖z‖ := zero_lt_one.trans hgt1
    have hC_rpow : C * ‖z‖ ^ α ≤ ‖z‖ ^ A' := by
      calc C * ‖z‖ ^ α ≤ ‖z‖ ^ (A' - α) * ‖z‖ ^ α :=
            mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hr_pos.le α)
        _ = ‖z‖ ^ A' := by rw [← Real.rpow_add hr_pos, sub_add_cancel]
    have hfz :=
      (norm_le_maxModulus_self hf.continuous z).trans (hMz.trans (Real.exp_le_exp.mpr hC_rpow))
    simpa [Real.norm_eq_abs, Real.abs_exp] using hfz
  exact ⟨ho, (orderLE_iff_exactGrowthOrder_le hf hα).mp ho⟩

/-- **Finite-order upper bound via scalar multiple of `exp (r ^ α)`:** if `α ≥ 0`, `C > 0`, and
eventually `maxModulus f r ≤ C * Real.exp (r ^ α)`, then `TauCeti.OrderLE f α` and
`exactGrowthOrder f ≤ (α : EReal)`. -/
theorem exactGrowthOrder_le_of_eventually_maxModulus_le_mul_exp {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {α C : ℝ} (hα : 0 ≤ α) (hC : 0 < C)
    (hM : ∀ᶠ r : ℝ in atTop, maxModulus f r ≤ C * Real.exp (r ^ α)) :
    TauCeti.OrderLE f α ∧ exactGrowthOrder f ≤ (α : EReal) := by
  have hev : ∀ᶠ r : ℝ in atTop, maxModulus f r ≤ Real.exp ((1 + max (Real.log C) 0) * r ^ α) := by
    filter_upwards [hM, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    have hrpow : 1 ≤ r ^ α := Real.one_le_rpow hr1 hα
    have hlogC : Real.log C ≤ max (Real.log C) 0 * r ^ α := by
      calc Real.log C ≤ max (Real.log C) 0 := le_max_left _ _
        _ = max (Real.log C) 0 * 1 := (mul_one _).symm
        _ ≤ max (Real.log C) 0 * r ^ α := mul_le_mul_of_nonneg_left hrpow (le_max_right _ _)
    refine hr.trans ?_
    calc C * Real.exp (r ^ α) = Real.exp (Real.log C + r ^ α) := by
          rw [Real.exp_add, Real.exp_log hC]
      _ ≤ Real.exp ((1 + max (Real.log C) 0) * r ^ α) := by
          apply Real.exp_le_exp.mpr
          rw [add_mul, one_mul]
          linarith
  exact exactGrowthOrder_le_of_eventually_maxModulus_le_exp hf hα (by positivity) hev

/-- **Zero-order criterion:** if `maxModulus f r ≤ Real.exp (r ^ ε)` eventually for every `ε > 0`,
then `exactGrowthOrder f = 0`. -/
theorem exactGrowthOrder_eq_zero_of_eventually_maxModulus_le {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, maxModulus f r ≤ Real.exp (r ^ ε)) :
    exactGrowthOrder f = 0 := by
  refine le_antisymm ?_ (exactGrowthOrder_nonneg hf)
  have h0 : TauCeti.OrderLE f 0 := by
    rw [TauCeti.orderLE_def]
    intro A' hA'
    have hev : ∀ᶠ r : ℝ in atTop, maxModulus f r ≤ Real.exp (1 * r ^ (A' / 2)) := by
      simpa only [one_mul] using hM (A' / 2) (half_pos hA')
    have ho' :=
      (exactGrowthOrder_le_of_eventually_maxModulus_le_exp hf (half_pos hA').le one_pos hev).1
    exact ho'.isBigO (half_lt_self hA')
  simpa using (orderLE_iff_exactGrowthOrder_le hf le_rfl).mp h0

/-- **Log-log slow-growth zero-order criterion:** if eventually
`maxModulus f r ≤ Real.exp (Real.exp (Real.log r / Real.log (Real.log r)))`, then
`exactGrowthOrder f = 0`. -/
theorem exactGrowthOrder_eq_zero_of_eventually_maxModulus_le_exp_div_log_log {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (hM : ∀ᶠ r : ℝ in atTop,
      maxModulus f r ≤ Real.exp (Real.exp (Real.log r / Real.log (Real.log r)))) :
    exactGrowthOrder f = 0 := by
  refine exactGrowthOrder_eq_zero_of_eventually_maxModulus_le hf fun ε hε ↦ ?_
  have hev_log : ∀ᶠ r : ℝ in atTop, Real.exp (ε⁻¹) ≤ Real.log r :=
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp (ε⁻¹))
  filter_upwards [hM, eventually_gt_atTop (1 : ℝ), hev_log] with r hrM hr1 hlog
  refine hrM.trans (Real.exp_le_exp.mpr ?_)
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hlog_pos : 0 < Real.log r := Real.log_pos hr1
  have hloglog : ε⁻¹ ≤ Real.log (Real.log r) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlog
  have hloglog_pos : 0 < Real.log (Real.log r) := lt_of_lt_of_le (inv_pos.mpr hε) hloglog
  have hdiv : Real.log r / Real.log (Real.log r) ≤ ε * Real.log r := by
    rw [div_le_iff₀ hloglog_pos, mul_assoc, mul_comm (Real.log r), ← mul_assoc]
    calc Real.log r = 1 * Real.log r := (one_mul _).symm
      _ = (ε * ε⁻¹) * Real.log r := by rw [mul_inv_cancel₀ hε.ne']
      _ ≤ (ε * Real.log (Real.log r)) * Real.log r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hloglog hε.le) hlog_pos.le
  calc Real.exp (Real.log r / Real.log (Real.log r))
      ≤ Real.exp (ε * Real.log r) := Real.exp_le_exp.mpr hdiv
    _ = r ^ ε := by rw [Real.rpow_def_of_pos hr_pos, mul_comm]

/-- Frequent lower bound for `log (log (maxModulus f r)) / log r` passes to `exactGrowthOrder`. -/
theorem le_exactGrowthOrder_of_frequently_le {f : ℂ → ℂ} {L : EReal}
    (hfreq : ∀ A : ℝ, (A : EReal) < L →
      ∃ᶠ r : ℝ in atTop, A ≤ Real.log (Real.log (maxModulus f r)) / Real.log r) :
    L ≤ exactGrowthOrder f := by
  by_contra! hlt
  obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hlt
  have hfr :
      ∃ᶠ r : ℝ in atTop,
        ((q : ℝ) : EReal) ≤
          ((Real.log (Real.log (maxModulus f r)) / Real.log r : ℝ) : EReal) :=
    (hfreq q hq2).mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h
  exact not_le_of_gt hq1 (Filter.le_limsup_of_frequently_le hfr (isBoundedUnder_le_ereal _))

/-- **Power-exponential lower order bound along a diverging sequence:** if `α > 0`, `c > 0`,
`d > 0`, `r k → ∞`, and `c * Real.exp ((d * r k) ^ α) ≤ maxModulus f (r k)` for all sufficiently
large `k`, then `(α : EReal) ≤ exactGrowthOrder f`. -/
theorem le_exactGrowthOrder_of_maxModulus_ge_seq {f : ℂ → ℂ} {α c d : ℝ} (hα : 0 < α)
    (hc : 0 < c) (hd : 0 < d) {r : ℕ → ℝ} (hr_tend : Tendsto r atTop atTop)
    (hM : ∀ᶠ k : ℕ in atTop, c * Real.exp ((d * r k) ^ α) ≤ maxModulus f (r k)) :
    (α : EReal) ≤ exactGrowthOrder f := by
  refine le_exactGrowthOrder_of_frequently_le fun A hA ↦ ?_
  have hA_lt : A < α := EReal.coe_lt_coe_iff.mp hA
  set ε : ℝ := (α - A) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hev_log : ∀ᶠ k : ℕ in atTop,
      2 ≤ c * Real.exp ((1 / 2 : ℝ) * (d * r k) ^ α) ∧
      Real.exp 2 < r k ∧
      (α * Real.log (r k) + (α * Real.log d - Real.log 2) ≥ (α - ε) * Real.log (r k)) := by
    have ht_drpow : Tendsto (fun k ↦ (d * r k) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα).comp (hr_tend.const_mul_atTop hd)
    have ht_exp : Tendsto (fun k ↦ c * Real.exp ((1 / 2 : ℝ) * (d * r k) ^ α)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (ht_drpow.const_mul_atTop (by norm_num))).const_mul_atTop hc
    have ht_rlog : Tendsto (fun k ↦ Real.log (r k)) atTop atTop :=
      Real.tendsto_log_atTop.comp hr_tend
    have h1 := ht_exp.eventually_ge_atTop (2 : ℝ)
    have h2 := hr_tend.eventually_gt_atTop (Real.exp 2)
    have h3 : ∀ᶠ k in atTop, Real.log 2 - α * Real.log d ≤ ε * Real.log (r k) :=
      (ht_rlog.const_mul_atTop hε).eventually_ge_atTop (Real.log 2 - α * Real.log d)
    filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
    exact ⟨hk1, hk2, by linarith⟩
  have hev_k : ∀ᶠ k : ℕ in atTop,
      A ≤ Real.log (Real.log (maxModulus f (r k))) / Real.log (r k) := by
    filter_upwards [hM, hev_log] with k hkM ⟨hc_ge, hr_gt, hbound⟩
    have hr_pos : 0 < r k := (Real.exp_pos 2).trans hr_gt
    have hdr_pos : 0 < d * r k := mul_pos hd hr_pos
    have hM_ge : Real.exp ((1 / 2 : ℝ) * (d * r k) ^ α) ≤ maxModulus f (r k) := by
      have hsplit : c * Real.exp ((d * r k) ^ α) =
          (c * Real.exp ((1 / 2 : ℝ) * (d * r k) ^ α)) *
            Real.exp ((1 / 2 : ℝ) * (d * r k) ^ α) := by
        rw [mul_assoc, ← Real.exp_add, ← add_mul]
        norm_num
      have h1 : 1 * Real.exp ((1 / 2 : ℝ) * (d * r k) ^ α) ≤
          (c * Real.exp ((1 / 2 : ℝ) * (d * r k) ^ α)) *
            Real.exp ((1 / 2 : ℝ) * (d * r k) ^ α) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      rw [one_mul, ← hsplit] at h1
      exact h1.trans hkM
    have hlogM_ge : (1 / 2 : ℝ) * (d * r k) ^ α ≤ Real.log (maxModulus f (r k)) := by
      have hexp_pos : 0 < Real.exp ((1 / 2 : ℝ) * (d * r k) ^ α) := Real.exp_pos _
      simpa only [Real.log_exp] using Real.log_le_log hexp_pos hM_ge
    have hloglog_ge :
        α * Real.log (r k) + (α * Real.log d - Real.log 2) ≤
          Real.log (Real.log (maxModulus f (r k))) := by
      have hpos : 0 < (1 / 2 : ℝ) * (d * r k) ^ α :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hdr_pos α)
      calc α * Real.log (r k) + (α * Real.log d - Real.log 2)
          = Real.log ((1 / 2 : ℝ) * (d * r k) ^ α) := by
              rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hdr_pos α).ne',
                Real.log_rpow hdr_pos, Real.log_mul hd.ne' hr_pos.ne', one_div, Real.log_inv]
              ring
        _ ≤ Real.log (Real.log (maxModulus f (r k))) := Real.log_le_log hpos hlogM_ge
    have hlogr_pos : 0 < Real.log (r k) :=
      Real.log_pos ((by norm_num : (1 : ℝ) < Real.exp 2).trans_le
        (by linarith [Real.add_one_lt_exp (two_ne_zero)]))
    have hq_ge : α - ε ≤ Real.log (Real.log (maxModulus f (r k))) / Real.log (r k) := by
      rw [le_div_iff₀ hlogr_pos]
      exact hbound.trans hloglog_ge
    exact (by dsimp [ε]; linarith : A ≤ α - ε).trans hq_ge
  rw [Filter.frequently_atTop]
  intro R₀
  obtain ⟨k, hk1, hk2⟩ := (hev_k.and (hr_tend.eventually_ge_atTop R₀)).exists
  exact ⟨r k, hk2, hk1⟩

/-- **Infinite-order criterion along a diverging sequence:** if `c > 0`, `d > 0`, `r k → ∞`, and
eventually `c * Real.exp (Real.exp (d * r k)) ≤ maxModulus f (r k)`, then `exactGrowthOrder f = ⊤`
and `¬ TauCeti.IsFiniteOrder f` (assuming `Differentiable ℂ f`). -/
theorem exactGrowthOrder_eq_top_of_maxModulus_ge_exp_exp_seq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {r : ℕ → ℝ} (hr_tend : Tendsto r atTop atTop)
    (hM : ∀ᶠ k : ℕ in atTop, c * Real.exp (Real.exp (d * r k)) ≤ maxModulus f (r k)) :
    exactGrowthOrder f = ⊤ ∧ ¬ TauCeti.IsFiniteOrder f := by
  have hge_nat : ∀ n : ℕ, ((n + 1 : ℕ) : EReal) ≤ exactGrowthOrder f := by
    intro n
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hpow : ∀ᶠ k : ℕ in atTop, (d * r k) ^ (n + 1 : ℕ) ≤ Real.exp (d * r k) := by
      have ht_dr : Tendsto (fun k ↦ d * r k) atTop atTop := hr_tend.const_mul_atTop hd
      have ho := (isLittleO_pow_exp_pos_mul_atTop (n + 1) one_pos).bound one_pos
      filter_upwards [ht_dr.eventually ho, ht_dr.eventually_ge_atTop 0] with k hk h0
      have h1 : ‖(d * r k) ^ (n + 1)‖ ≤ 1 * ‖Real.exp (1 * (d * r k))‖ := hk
      rwa [Real.norm_of_nonneg (pow_nonneg h0 _), one_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at h1
    have hM' : ∀ᶠ k : ℕ in atTop,
        c * Real.exp ((d * r k) ^ ((n + 1 : ℕ) : ℝ)) ≤ maxModulus f (r k) := by
      filter_upwards [hM, hpow] with k hkM hkpow
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le).trans hkM
      simpa only [Real.rpow_natCast] using hkpow
    exact le_exactGrowthOrder_of_maxModulus_ge_seq hn_pos hc hd hr_tend hM'
  have htop : exactGrowthOrder f = ⊤ := by
    by_contra! hlt
    have hlt_top : exactGrowthOrder f < ⊤ := lt_top_iff_ne_top.mpr hlt
    obtain ⟨q, hq1, _⟩ := EReal.exists_rat_btwn_of_lt hlt_top
    obtain ⟨n, hn⟩ := exists_nat_gt (q : ℝ)
    have hle : ((q : ℝ) : EReal) ≤ exactGrowthOrder f :=
      (EReal.coe_le_coe_iff.mpr (hn.le.trans (by exact_mod_cast Nat.le_succ n))).trans (hge_nat n)
    exact not_le_of_gt hq1 hle
  refine ⟨htop, fun hfin ↦ ?_⟩
  rw [exactGrowthOrder_eq_growthOrder hf hfin] at htop
  exact EReal.coe_ne_top (growthOrder f) htop

/-! ### 3. Benchmark witnesses at orders `0`, `n ≥ 1`, and `⊤` -/

/-- Every complex polynomial has extended-real growth order `0`. -/
@[simp]
theorem exactGrowthOrder_polynomial (p : Polynomial ℂ) : exactGrowthOrder p.eval = 0 := by
  have hd : Differentiable ℂ p.eval := p.differentiable
  have hfin : TauCeti.IsFiniteOrder p.eval := p.isFiniteOrder_eval
  have hle : growthOrder p.eval ≤ 0 := growthOrder_le_of_orderLE le_rfl p.orderLE_eval
  have h0 : growthOrder p.eval = 0 := le_antisymm hle (growthOrder_nonneg _)
  rw [exactGrowthOrder_eq_growthOrder hd hfin, h0, EReal.coe_zero]

/-- For every nonzero natural number `n`, `z ↦ Complex.exp (z ^ n)` has extended-real growth
order `n`. -/
theorem exactGrowthOrder_cexp_pow {n : ℕ} (hn : n ≠ 0) :
    exactGrowthOrder (fun z : ℂ ↦ Complex.exp (z ^ n)) = (n : EReal) := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (z ^ n)) := by fun_prop
  have ho : TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (z ^ n)) n := by
    simpa using TauCeti.orderLE_cexp_mul_pow (1 : ℂ) n
  have hgo : growthOrder (fun z : ℂ ↦ Complex.exp (z ^ n)) = n := by
    refine le_antisymm (growthOrder_le_of_orderLE (Nat.cast_nonneg n) ho) ?_
    exact (TauCeti.orderLE_cexp_pow_iff hn).mp (orderLE_growthOrder ho.isFiniteOrder)
  rw [exactGrowthOrder_eq_growthOrder hd ho.isFiniteOrder, hgo]
  rfl

/-- `Complex.exp` has extended-real growth order `1`. -/
@[simp]
theorem exactGrowthOrder_cexp : exactGrowthOrder Complex.exp = 1 := by
  simpa using exactGrowthOrder_cexp_pow one_ne_zero

/-- The double exponential `z ↦ Complex.exp (Complex.exp z)` has extended-real growth order `⊤`. -/
@[simp]
theorem exactGrowthOrder_cexp_cexp :
    exactGrowthOrder (fun z : ℂ ↦ Complex.exp (Complex.exp z)) = ⊤ :=
  exactGrowthOrder_eq_top_of_not_isFiniteOrder (by fun_prop) TauCeti.not_isFiniteOrder_cexp_cexp

end Complex
