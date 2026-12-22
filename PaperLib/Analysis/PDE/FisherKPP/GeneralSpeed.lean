/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Fisher--KPP Traveling Fronts at All Supercritical Speeds

This module extends `PaperLib.Analysis.PDE.FisherKPP.TravelingWave` by proving the exact
traveling-front existence threshold under standard Lean axioms: for every `C¹([0, 1])`
Fisher--KPP nonlinearity `f`, a traveling front `IsTravelingFront f c φ` exists if and only if
`kppMinimalSpeed f ≤ c`:

* `TauCeti.PDE.exists_isTravelingFront_of_ge_minimalSpeed`: shooting construction of a
  normalized traveling front `φ 0 = 1 / 2` for every `c ≥ kppMinimalSpeed f`.
* `TauCeti.PDE.IsTravelingFront.speed_pos`: any traveling front for a Fisher--KPP nonlinearity has
  strictly positive speed `0 < c`, proved from monotonicity of `φ' + c * φ` via
  `(φ' + c * φ)' = -f(φ) < 0`.
* `TauCeti.PDE.not_exists_isTravelingFront_of_lt_minimalSpeed`: non-existence of traveling fronts
  at speeds `c < kppMinimalSpeed f` via comparison of `φ' / φ` near `+∞`.
* `TauCeti.PDE.isTravelingFront_exists_iff`: exact equivalence
  `(∃ φ, IsTravelingFront f c φ) ↔ kppMinimalSpeed f ≤ c`.
* `TauCeti.PDE.logistic_supercritical_travelingFront_witness`: concrete supercritical witness at
  speed `c = 3` and nonexistence witness at speed `c = 1` for the logistic reaction.

## Main declarations

* `TauCeti.PDE.exists_isTravelingFront_of_ge_minimalSpeed`
* `TauCeti.PDE.IsTravelingFront.speed_pos`
* `TauCeti.PDE.not_exists_isTravelingFront_of_lt_minimalSpeed`
* `TauCeti.PDE.isTravelingFront_exists_iff`
* `TauCeti.PDE.logistic_supercritical_travelingFront_witness`

## References

* Carles Falcó, Rebecca M. Crossley, Ruth E. Baker, *Travelling waves in a minimal go-or-grow
  model of cell invasion*, arXiv:2404.11251 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Filter
open scoped NNReal Topology

section ShootingHelpers

private theorem exists_first_zero_of_continuousOn_gs {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (ha : 0 < g a) (hneg : ∃ x ∈ Icc a b, g x ≤ 0) :
    ∃ x₀ ∈ Ioc a b, g x₀ = 0 ∧ ∀ x ∈ Icc a x₀, 0 ≤ g x := by
  let S : Set ℝ := Icc a b ∩ g ⁻¹' Iic 0
  have hSne : S.Nonempty := hneg
  have hSbdd : BddBelow S := ⟨a, fun x hx ↦ hx.1.1⟩
  have hSclosed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set x₀ := sInf S
  have hx₀ : x₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hx₀_gt : a < x₀ := lt_of_le_of_ne hx₀.1.1 fun h ↦ by
    have : g a ≤ 0 := h ▸ hx₀.2
    linarith
  have hnn_lt : ∀ x ∈ Ico a x₀, 0 < g x := fun x hx ↦ by
    by_contra h
    push Not at h
    exact not_le_of_gt hx.2 (csInf_le hSbdd ⟨⟨hx.1, hx.2.le.trans hx₀.1.2⟩, h⟩)
  have hgx₀_nn : 0 ≤ g x₀ := by
    have hcont : ContinuousWithinAt g (Icc a b) x₀ := hg x₀ hx₀.1
    have htend : Tendsto g (𝓝[Ico a x₀] x₀) (𝓝 (g x₀)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono x₀ fun x hx ↦ ⟨hx.1, hx.2.le.trans hx₀.1.2⟩)
    have hne : (𝓝[Ico a x₀] x₀).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hx₀_gt]
      infer_instance
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hnn_lt x hx).le
  refine ⟨x₀, ⟨hx₀_gt, hx₀.1.2⟩, le_antisymm hx₀.2 hgx₀_nn, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact hgx₀_nn
  · exact (hnn_lt x ⟨hx.1, hlt⟩).le

private theorem exists_pos_lower_bound_kppExt_gs {f : ℝ → ℝ} (hf : IsFisherKPP f) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ m > 0, ∀ s ∈ Icc a b, m ≤ kppExt f s := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩
    (hf.continuousOn.mono fun s hs ↦ Ioo_subset_Icc_self (hsub hs))
  refine ⟨f s₀, hf.pos_of_mem_Ioo (hsub hs₀), fun s hs ↦ ?_⟩
  rw [kppExt_of_mem_Icc (Ioo_subset_Icc_self (hsub hs))]
  exact hmin hs

private theorem kppExt_le_kppDerivZero_gs {f : ℝ → ℝ} (hf : IsFisherKPP f) (s : ℝ) :
    kppExt f s ≤ kppDerivZero f := by
  by_cases hs : s ∈ Icc 0 1
  · calc kppExt f s ≤ kppDerivZero f * s := hf.kppExt_le_mul_derivZero hs.1
      _ ≤ kppDerivZero f * 1 := mul_le_mul_of_nonneg_left hs.2 hf.derivWithin_pos.le
      _ = kppDerivZero f := mul_one _
  · rw [kppExt_def, ite_eq_right hs]
    exact hf.derivWithin_pos.le

private def kppFieldGS (f : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2, kppExt f p.1 - c * p.2)

private theorem lipschitzWith_kppFieldGS {f : ℝ → ℝ} (hf : IsFisherKPP f) (c : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (kppFieldGS f c) := by
  obtain ⟨L, hL⟩ := hf.exists_lipschitzWith_kppExt
  refine ⟨L + ‖c‖₊ + 1, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  have hm : 0 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_of_le_left dist_nonneg
  have h1 : dist (-p.2) (-q.2) ≤ ((L : ℝ) + ‖c‖ + 1) * max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [dist_neg_neg]
    have hle : dist p.2 q.2 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_right _ _
    nlinarith [L.coe_nonneg, norm_nonneg c]
  have hL' : |kppExt f p.1 - kppExt f q.1| ≤ (L : ℝ) * dist p.1 q.1 := by
    simpa [Real.dist_eq] using hL.dist_le_mul p.1 q.1
  have h2 : dist (kppExt f p.1 - c * p.2) (kppExt f q.1 - c * q.2) ≤
      ((L : ℝ) + ‖c‖ + 1) * max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [Real.dist_eq]
    have hsub : (kppExt f p.1 - c * p.2) - (kppExt f q.1 - c * q.2) =
        (kppExt f p.1 - kppExt f q.1) - c * (p.2 - q.2) := by ring
    rw [hsub]
    calc |(kppExt f p.1 - kppExt f q.1) - c * (p.2 - q.2)|
        ≤ |kppExt f p.1 - kppExt f q.1| + |c * (p.2 - q.2)| := abs_sub _ _
      _ = |kppExt f p.1 - kppExt f q.1| + ‖c‖ * dist p.2 q.2 := by
          rw [abs_mul, Real.norm_eq_abs, Real.dist_eq]
      _ ≤ (L : ℝ) * dist p.1 q.1 + ‖c‖ * dist p.2 q.2 := by linarith
      _ ≤ (L : ℝ) * max (dist p.1 q.1) (dist p.2 q.2) +
            ‖c‖ * max (dist p.1 q.1) (dist p.2 q.2) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ ≤ ((L : ℝ) + ‖c‖ + 1) * max (dist p.1 q.1) (dist p.2 q.2) := by nlinarith
  simpa [kppFieldGS, NNReal.coe_add, NNReal.coe_one, coe_nnNorm] using max_le h1 h2

private theorem hasDerivAt_fst_kppFlowGS {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK p₀ s).1)
      (-(ODE.globalSolution (kppFieldGS f c) hK p₀ t).2) t :=
  (ODE.hasDerivAt_globalSolution (kppFieldGS f c) hK p₀ t).fst

private theorem hasDerivAt_snd_kppFlowGS {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK p₀ s).2)
      (kppExt f (ODE.globalSolution (kppFieldGS f c) hK p₀ t).1 -
        c * (ODE.globalSolution (kppFieldGS f c) hK p₀ t).2) t :=
  (ODE.hasDerivAt_globalSolution (kppFieldGS f c) hK p₀ t).snd

private theorem contDiff_fst_kppFlowGS {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) (p₀ : ℝ × ℝ) :
    ContDiff ℝ 2 (fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK p₀ s).1) := by
  let u := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK p₀ s).1
  let v := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK p₀ s).2
  have hu : Differentiable ℝ u := fun t ↦ (hasDerivAt_fst_kppFlowGS hK p₀ t).differentiableAt
  have hu' : deriv u = fun t ↦ -v t := funext fun t ↦ (hasDerivAt_fst_kppFlowGS hK p₀ t).deriv
  have hv_deriv : ∀ t, HasDerivAt (fun s ↦ -v s) (-(kppExt f (u t) - c * v t)) t :=
    fun t ↦ (hasDerivAt_snd_kppFlowGS hK p₀ t).neg
  have hcd1 : ContDiff ℝ 1 (deriv u) := by
    rw [hu', contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hv_deriv t).differentiableAt, ?_⟩
    rw [show deriv (fun s ↦ -v s) = fun t ↦ -(kppExt f (u t) - c * v t) from
      funext fun t ↦ (hv_deriv t).deriv]
    exact ((hf.continuous_kppExt.comp (ODE.continuous_globalSolution_apply _ hK p₀).fst).sub
      (continuous_const.mul (ODE.continuous_globalSolution_apply _ hK p₀).snd)).neg
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) u := by
    rw [contDiff_succ_iff_deriv]
    exact ⟨hu, by simp, hcd1⟩
  exact_mod_cast h2

private theorem ode_fst_kppFlowGS {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    deriv (deriv (fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK p₀ s).1)) t +
      c * deriv (fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK p₀ s).1) t +
      kppExt f (ODE.globalSolution (kppFieldGS f c) hK p₀ t).1 = 0 := by
  let u := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK p₀ s).1
  let v := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK p₀ s).2
  have hu' : deriv u = fun s ↦ -v s := funext fun s ↦ (hasDerivAt_fst_kppFlowGS hK p₀ s).deriv
  have hd2 : deriv (deriv u) t = -(kppExt f (u t) - c * v t) := by
    rw [hu']; exact (hasDerivAt_snd_kppFlowGS hK p₀ t).neg.deriv
  rw [hd2, congrFun hu' t]
  ring

private theorem monotone_exp_mul_snd_kppFlowGS {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) (p₀ : ℝ × ℝ) :
    Monotone (fun t ↦ Real.exp (c * t) * (ODE.globalSolution (kppFieldGS f c) hK p₀ t).2) := by
  have hderiv : ∀ t, HasDerivAt
      (fun s ↦ Real.exp (c * s) * (ODE.globalSolution (kppFieldGS f c) hK p₀ s).2)
      (Real.exp (c * t) * kppExt f (ODE.globalSolution (kppFieldGS f c) hK p₀ t).1) t := by
    intro t
    have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
    convert hexp.mul (hasDerivAt_snd_kppFlowGS hK p₀ t) using 1
    ring
  exact monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
    rw [(hderiv t).deriv]
    exact mul_nonneg (Real.exp_pos _).le (kppExt_nonneg hf _)

private theorem hasDerivAt_snd_sub_mul_fst_kppFlowGS {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK p₀ s).2 -
        c * (ODE.globalSolution (kppFieldGS f c) hK p₀ s).1)
      (kppExt f (ODE.globalSolution (kppFieldGS f c) hK p₀ t).1) t := by
  convert (hasDerivAt_snd_kppFlowGS hK p₀ t).sub
    ((hasDerivAt_fst_kppFlowGS hK p₀ t).const_mul c) using 1
  ring

private theorem dist_kppFlowGS_lt {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) {t gap α₀ α : ℝ} (ht : t < 0)
    (hα : dist α α₀ < gap / Real.exp ((K : ℝ) * |t|)) {r : ℝ} (hr : r ∈ Icc t 0) :
    dist (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) r)
      (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) r) < gap := by
  have habs : |r| ≤ |t| := by
    rw [abs_of_nonpos hr.2, abs_of_neg ht]; linarith [hr.1]
  have h1 := ODE.dist_globalSolution_le (kppFieldGS f c) hK (1 / 2, α) (1 / 2, α₀) r
  have hinit : dist ((1 / 2 : ℝ), α) ((1 / 2 : ℝ), α₀) = dist α α₀ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  rw [hinit] at h1
  have hE : 0 < Real.exp ((K : ℝ) * |t|) := Real.exp_pos _
  have h2 : Real.exp ((K : ℝ) * |r|) ≤ Real.exp ((K : ℝ) * |t|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs K.coe_nonneg)
  exact h1.trans_lt ((mul_le_mul_of_nonneg_left h2 dist_nonneg).trans_lt ((lt_div_iff₀ hE).mp hα))

private theorem kppFlowGS_forward_behavior {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    (hc : kppMinimalSpeed f ≤ c) {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c))
    {α : ℝ} (hα : α ∈ Ioc 0 (c / 4)) :
    (∀ t ≥ 0,
        0 < (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).1 ∧
        (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).1 ≤ 1 / 2 ∧
        0 < (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).2 ∧
        (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).2 ≤
          c / 2 * (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).1) ∧
    Tendsto (fun t ↦ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).1)
      atTop (𝓝 0) := by
  set a := c / 2
  have hc_pos : 0 < c := hf.minimalSpeed_pos.trans_le hc
  have ha_sq : kppDerivZero f ≤ a ^ 2 := by
    have hms := kppMinimalSpeed_sq hf.derivWithin_pos.le
    have hsq : kppMinimalSpeed f ^ 2 ≤ c ^ 2 := by nlinarith [hf.minimalSpeed_pos]
    dsimp only [a]
    nlinarith
  let u := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hu_cont : Continuous u := (ODE.continuous_globalSolution_apply _ hK _).fst
  have hv_pos : ∀ t ≥ 0, 0 < v t := fun t ht ↦ by
    have hmono := monotone_exp_mul_snd_kppFlowGS hf hK (1 / 2, α) ht
    simp only [mul_zero, Real.exp_zero, one_mul, ODE.globalSolution_zero] at hmono
    have hexp : 0 < Real.exp (c * t) := Real.exp_pos _
    change Real.exp (c * t) * v t ≥ α at hmono
    nlinarith [hα.1]
  have hg_deriv : ∀ t, HasDerivAt (fun s ↦ Real.exp (a * s) * (a * u s - v s))
      (Real.exp (a * t) * (a ^ 2 * u t - kppExt f (u t))) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp
    have hw : HasDerivAt (fun s ↦ a * u s - v s)
        (a * (-v t) - (kppExt f (u t) - c * v t)) t :=
      ((hasDerivAt_fst_kppFlowGS hK (1 / 2, α) t).const_mul a).fun_sub
        (hasDerivAt_snd_kppFlowGS hK (1 / 2, α) t)
    convert hexp.mul hw using 1
    dsimp only [a, u, v]; ring
  have hg_mono : ∀ {T : ℝ}, 0 ≤ T → (∀ t ∈ Icc 0 T, 0 ≤ u t) →
      ∀ t ∈ Icc 0 T, v t ≤ a * u t := by
    intro T hT hu_nn t ht
    have hmono : MonotoneOn (fun s ↦ Real.exp (a * s) * (a * u s - v s)) (Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hg_deriv s).deriv]
          have hlin := hf.kppExt_le_mul_derivZero (hu_nn s (interior_subset hs))
          have hmul : kppDerivZero f * u s ≤ a ^ 2 * u s :=
            mul_le_mul_of_nonneg_right ha_sq (hu_nn s (interior_subset hs))
          exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hlin.trans hmul))
    have h0t := hmono (left_mem_Icc.mpr hT) ht ht.1
    simp only [mul_zero, Real.exp_zero, one_mul, hu0, hv0] at h0t
    have hg0 : 0 ≤ a * (1 / 2) - α := by dsimp only [a]; linarith [hα.2]
    have hexp : 0 < Real.exp (a * t) := Real.exp_pos _
    nlinarith
  have hu_pos : ∀ t ≥ 0, 0 < u t := by
    intro T hT
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, hu_zero, hu_nn⟩ := exists_first_zero_of_continuousOn_gs
      hu_cont.continuousOn (by rw [hu0]; norm_num) ⟨T, right_mem_Icc.mpr hT, hnot⟩
    have hv_le := hg_mono ht₀.1.le hu_nn t₀ (right_mem_Icc.mpr ht₀.1.le)
    rw [hu_zero, mul_zero] at hv_le
    linarith [hv_pos t₀ ht₀.1.le]
  have hu_anti : AntitoneOn u (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hu_cont.continuousOn
      (fun t _ ↦ (hasDerivAt_fst_kppFlowGS hK _ t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hasDerivAt_fst_kppFlowGS hK _ t).deriv]
        exact neg_nonpos.mpr (hv_pos t (interior_subset ht)).le
  have hwedge : ∀ t ≥ 0, 0 < u t ∧ u t ≤ 1 / 2 ∧ 0 < v t ∧ v t ≤ a * u t := fun t ht ↦
    ⟨hu_pos t ht, (hu_anti self_mem_Ici ht ht).trans_eq hu0, hv_pos t ht,
      hg_mono ht (fun s hs ↦ (hu_pos s hs.1).le) t (right_mem_Icc.mpr ht)⟩
  refine ⟨hwedge, ?_⟩
  have hbdd : BddBelow (u '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hu_pos t ht).le⟩
  set L := sInf (u '' Ici 0)
  have htendL : Tendsto u atTop (𝓝 L) := by
    have ht := tendsto_atTop_ciInf (f := fun t : Ici (0 : ℝ) ↦ u t)
      (fun s t hst ↦ hu_anti s.property t.property hst)
      ⟨0, by rintro _ ⟨t, rfl⟩; exact (hu_pos t.val t.property).le⟩
    have hrange : range (fun t : Ici (0 : ℝ) ↦ u t) = u '' Ici 0 := by ext y; simp [mem_image]
    rw [iInf, hrange, Metric.tendsto_atTop] at ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨⟨N, hN⟩, hN'⟩ := ht ε hε
    exact ⟨N, fun t ht' ↦ hN' ⟨t, hN.trans ht'⟩ ht'⟩
  have hL_nn : 0 ≤ L := le_csInf ⟨u 0, ⟨0, self_mem_Ici, rfl⟩⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact (hu_pos t ht).le)
  have hL_le : L ≤ 1 / 2 := hu0 ▸ csInf_le hbdd ⟨0, self_mem_Ici, rfl⟩
  have hL_zero : L = 0 := by
    by_contra hne
    obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt_gs hf
      (lt_of_le_of_ne hL_nn (Ne.symm hne)) hL_le (by norm_num)
    set T := (c + 1) / m
    have hT_pos : 0 < T := by positivity
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ v r - c * u r)
      (fun r ↦ kppExt f (u r)) hT_pos
      (fun s _ ↦ (hasDerivAt_snd_sub_mul_fst_kppFlowGS hK _ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hasDerivAt_snd_sub_mul_fst_kppFlowGS hK _ s)
    have hge : m ≤ kppExt f (u ξ) := hm (u ξ)
      ⟨csInf_le hbdd ⟨ξ, hξ.1.le, rfl⟩, (hwedge ξ hξ.1.le).2.1⟩
    rw [hξeq, le_div_iff₀ (by linarith : (0 : ℝ) < T - 0), hv0, hu0] at hge
    have hmT : m * (T - 0) = c + 1 := by dsimp only [T]; field_simp [hm_pos.ne']; ring
    have hTw := hwedge T hT_pos.le
    dsimp only [a] at hTw
    nlinarith [hα.1]
  rwa [hL_zero] at htendL

private def kppShootAGS {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) : Set ℝ :=
  {α | ∃ t < 0, (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).2 < 0 ∧
    ∀ r ∈ Icc t 0, (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) r).1 < 1}

private def kppShootBGS {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) : Set ℝ :=
  {α | ∃ t < 0, 1 < (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).1 ∧
    ∀ r ∈ Icc t 0, 0 < (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) r).2}

private theorem disjoint_kppShootAGS_kppShootBGS {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) :
    Disjoint (kppShootAGS hK) (kppShootBGS hK) := by
  rw [Set.disjoint_left]
  rintro α ⟨t₁, ht₁, hv₁, hu₁⟩ ⟨t₂, ht₂, hu₂, hv₂⟩
  rcases le_total t₁ t₂ with h12 | h21
  · linarith [hu₁ t₂ ⟨h12, ht₂.le⟩]
  · linarith [hv₂ t₁ ⟨h21, ht₁.le⟩]

private theorem isOpen_kppShootAGS {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) : IsOpen (kppShootAGS hK) := by
  rw [Metric.isOpen_iff]
  rintro α₀ ⟨t, ht, hv_neg, hu_lt⟩
  obtain ⟨r₀, hr₀, hrmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, right_mem_Icc.mpr ht.le⟩
    (ODE.continuous_globalSolution_apply _ hK (1 / 2, α₀)).fst.continuousOn
  set M := (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) r₀).1
  set gap := min (1 - M) (-(ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) t).2)
  have hgap : 0 < gap := lt_min (sub_pos.mpr (hu_lt r₀ hr₀)) (neg_pos.mpr hv_neg)
  refine ⟨gap / Real.exp ((K : ℝ) * |t|), div_pos hgap (Real.exp_pos _), fun α hα ↦ ?_⟩
  rw [Metric.mem_ball] at hα
  refine ⟨t, ht, ?_, fun r hr ↦ ?_⟩
  · have hd := dist_kppFlowGS_lt hK ht hα (left_mem_Icc.mpr ht.le)
    rw [Prod.dist_eq] at hd
    have hvd : dist (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).2
        (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) t).2 < gap :=
      (le_max_right _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hvd
    linarith [min_le_right (1 - M) (-(ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) t).2)]
  · have hd := dist_kppFlowGS_lt hK ht hα hr
    rw [Prod.dist_eq] at hd
    have hud : dist (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) r).1
        (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) r).1 < gap :=
      (le_max_left _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hud
    have hle1 : (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) r).1 ≤ M := hrmax hr
    linarith [min_le_left (1 - M) (-(ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) t).2)]

private theorem isOpen_kppShootBGS {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppFieldGS f c)) : IsOpen (kppShootBGS hK) := by
  rw [Metric.isOpen_iff]
  rintro α₀ ⟨t, ht, hu_gt, hv_pos⟩
  obtain ⟨r₀, hr₀, hrmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, right_mem_Icc.mpr ht.le⟩
    (ODE.continuous_globalSolution_apply _ hK (1 / 2, α₀)).snd.continuousOn
  set m := (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) r₀).2
  set gap := min ((ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) t).1 - 1) m
  have hgap : 0 < gap := lt_min (sub_pos.mpr hu_gt) (hv_pos r₀ hr₀)
  refine ⟨gap / Real.exp ((K : ℝ) * |t|), div_pos hgap (Real.exp_pos _), fun α hα ↦ ?_⟩
  rw [Metric.mem_ball] at hα
  refine ⟨t, ht, ?_, fun r hr ↦ ?_⟩
  · have hd := dist_kppFlowGS_lt hK ht hα (left_mem_Icc.mpr ht.le)
    rw [Prod.dist_eq] at hd
    have hud : dist (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).1
        (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) t).1 < gap :=
      (le_max_left _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hud
    linarith [min_le_left ((ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) t).1 - 1) m]
  · have hd := dist_kppFlowGS_lt hK ht hα hr
    rw [Prod.dist_eq] at hd
    have hvd : dist (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) r).2
        (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) r).2 < gap :=
      (le_max_right _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hvd
    have hle1 : m ≤ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) r).2 := hrmin hr
    linarith [min_le_right ((ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α₀) t).1 - 1) m]

private theorem kppShootAGS_inter_nonempty {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    (hc : kppMinimalSpeed f ≤ c) {K : ℝ≥0} (hK : LipschitzWith K (kppFieldGS f c)) :
    (Ioc 0 (c / 4) ∩ kppShootAGS hK).Nonempty := by
  have hc_pos : 0 < c := hf.minimalSpeed_pos.trans_le hc
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt_gs hf
    (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  set α := min (c / 4) (min (Real.exp (-c) / 4) (Real.exp (-c) * m / 2))
  have hα_pos : 0 < α := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hα_exp : α * Real.exp c ≤ 1 / 4 := by
    have h1 : α ≤ Real.exp (-c) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos c).le
    rwa [div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have hα_m : α < Real.exp (-c) * m := by
    have h1 : α ≤ Real.exp (-c) * m / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < Real.exp (-c) * m := by positivity
    linarith
  let u := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hv_ub : ∀ s ∈ Icc (-1 : ℝ) 0, v s ≤ α * Real.exp c := fun s hs ↦ by
    have hmono := monotone_exp_mul_snd_kppFlowGS hf hK (1 / 2, α) hs.2
    simp only [mul_zero, Real.exp_zero, one_mul, ODE.globalSolution_zero] at hmono
    change Real.exp (c * s) * v s ≤ α at hmono
    have h1 : v s ≤ α * Real.exp (-(c * s)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have h2 : Real.exp (-(c * s)) ≤ Real.exp c :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1, hc_pos])
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hα_pos.le)
  have hu_ub : ∀ r ∈ Icc (-1 : ℝ) 0, u r ≤ 3 / 4 := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · rw [hu0]; norm_num
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ -v s) hlt
        (fun s _ ↦ (hasDerivAt_fst_kppFlowGS hK _ s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hasDerivAt_fst_kppFlowGS hK _ s)
      have hslope : -(α * Real.exp c) ≤ (u 0 - u r) / (0 - r) := by
        rw [← hξeq]; linarith [hv_ub ξ ⟨hr.1.trans hξ.1.le, hξ.2.le⟩]
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 0 - r), hu0] at hslope
      have hprod : α * Real.exp c * (-r) ≤ α * Real.exp c := by
        have hpos : 0 < α * Real.exp c := mul_pos hα_pos (Real.exp_pos c)
        nlinarith [hr.1]
      linarith
  have hex_neg : ∃ t ∈ Icc (-1 : ℝ) 0, v t < 0 := by
    by_contra hnot
    push Not at hnot
    have hanti : AntitoneOn u (Icc (-1) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
        (ODE.continuous_globalSolution_apply _ hK _).fst.continuousOn
        (fun s _ ↦ (hasDerivAt_fst_kppFlowGS hK _ s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [(hasDerivAt_fst_kppFlowGS hK _ s).deriv]
          exact neg_nonpos.mpr (hnot s (interior_subset hs))
    have hderiv_w : ∀ s, HasDerivAt (fun r ↦ Real.exp (c * r) * v r)
        (Real.exp (c * s) * kppExt f (u s)) s := fun s ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
      convert hexp.mul (hasDerivAt_snd_kppFlowGS hK _ s) using 1
      ring
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Real.exp (c * r) * v r)
      (fun s ↦ Real.exp (c * s) * kppExt f (u s)) (by norm_num : (-1 : ℝ) < 0)
      (fun s _ ↦ (hderiv_w s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hderiv_w s)
    have hξmem : ξ ∈ Icc (-1 : ℝ) 0 := Ioo_subset_Icc_self hξ
    have hfξ : m ≤ kppExt f (u ξ) := hm (u ξ)
      ⟨hu0 ▸ hanti hξmem (right_mem_Icc.mpr (by norm_num)) hξmem.2, hu_ub ξ hξmem⟩
    have hexpξ : Real.exp (-c) ≤ Real.exp (c * ξ) :=
      Real.exp_le_exp.mpr (by nlinarith [hξmem.1, hc_pos])
    have hprod : Real.exp (-c) * m ≤ Real.exp (c * ξ) * kppExt f (u ξ) :=
      mul_le_mul hexpξ hfξ hm_pos.le (Real.exp_pos _).le
    rw [hξeq] at hprod
    simp only [mul_zero, Real.exp_zero, one_mul, hv0, mul_neg_one, sub_neg_eq_add,
      zero_add, div_one] at hprod
    have hv_nn : 0 ≤ Real.exp (-c) * v (-1) :=
      mul_nonneg (Real.exp_pos _).le (hnot (-1) (left_mem_Icc.mpr (by norm_num)))
    linarith
  obtain ⟨t, ht, hvt⟩ := hex_neg
  have ht_neg : t < 0 := lt_of_le_of_ne ht.2 fun h0 ↦ by rw [h0, hv0] at hvt; linarith
  exact ⟨α, ⟨hα_pos, min_le_left _ _⟩, t, ht_neg, hvt,
    fun r hr ↦ (hu_ub r ⟨ht.1.trans hr.1, hr.2⟩).trans_lt (by norm_num)⟩

private theorem kppShootBGS_inter_nonempty {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    (hc : kppMinimalSpeed f ≤ c) {K : ℝ≥0} (hK : LipschitzWith K (kppFieldGS f c)) :
    (Ioc 0 (c / 4) ∩ kppShootBGS hK).Nonempty := by
  have hc_pos : 0 < c := hf.minimalSpeed_pos.trans_le hc
  let u := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, c / 4) s).1
  let v := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, c / 4) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = c / 4 := by simp [v]
  have hderiv_q : ∀ t, HasDerivAt (fun s ↦ Real.exp (c * s) * (v s - c / 4))
      (Real.exp (c * t) * (kppExt f (u t) - c ^ 2 / 4)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
    convert hexp.mul ((hasDerivAt_snd_kppFlowGS hK _ t).sub_const (c / 4)) using 1
    ring
  have hderiv_le : kppDerivZero f ≤ c ^ 2 / 4 := by
    have := kppMinimalSpeed_sq hf.derivWithin_pos.le
    have hsq : kppMinimalSpeed f ^ 2 ≤ c ^ 2 := by nlinarith [hf.minimalSpeed_pos]
    linarith
  have hanti_q : Antitone (fun s ↦ Real.exp (c * s) * (v s - c / 4)) :=
    antitone_of_deriv_nonpos (fun t ↦ (hderiv_q t).differentiableAt) fun t ↦ by
      rw [(hderiv_q t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr ((kppExt_le_kppDerivZero_gs hf _).trans hderiv_le))
  have hv_lb : ∀ r ≤ 0, c / 4 ≤ v r := fun r hr ↦ by
    have h1 := hanti_q hr
    simp only [mul_zero, Real.exp_zero, hv0, sub_self, mul_zero] at h1
    nlinarith [Real.exp_pos (c * r)]
  set t₀ := -(4 / c)
  have ht₀_neg : t₀ < 0 := neg_neg_of_pos (by positivity)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ -v s) ht₀_neg
    (fun s _ ↦ (hasDerivAt_fst_kppFlowGS hK _ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_fst_kppFlowGS hK _ s)
  have hslope : (u 0 - u t₀) / (0 - t₀) ≤ -(c / 4) := by
    rw [← hξeq]; linarith [hv_lb ξ hξ.2.le]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 0 - t₀), hu0] at hslope
  have hprod : -(c / 4) * (0 - t₀) = -1 := by dsimp only [t₀]; field_simp [hc_pos.ne']; ring
  rw [hprod] at hslope
  refine ⟨c / 4, ⟨by positivity, le_rfl⟩, t₀, ht₀_neg, by linarith, fun r hr ↦ ?_⟩
  exact (by positivity : (0 : ℝ) < c / 4).trans_le (hv_lb r hr.2)

private theorem kppFlowGS_backward_invariance {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    {K : ℝ≥0} (hK : LipschitzWith K (kppFieldGS f c))
    {α : ℝ} (hα : α ∈ Ioc 0 (c / 4))
    (hαA : α ∉ kppShootAGS hK) (hαB : α ∉ kppShootBGS hK) :
    ∀ t ≤ 0,
      0 < (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).2 ∧
      (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t).1 < 1 := by
  let u := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hu_cont : Continuous u := (ODE.continuous_globalSolution_apply _ hK _).fst
  have hv_cont : Continuous v := (ODE.continuous_globalSolution_apply _ hK _).snd
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t | t ≤ 0 ∧ (v t ≤ 0 ∨ 1 ≤ u t)}
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hbad⟩ := hnot
    refine ⟨t, ht, ?_⟩
    by_cases hv : v t ≤ 0
    · exact Or.inl hv
    · push Not at hv; exact Or.inr (hbad hv)
  have hSbdd : BddAbove S := ⟨0, fun t ht ↦ ht.1⟩
  have hSclosed : IsClosed S :=
    isClosed_Iic.inter
      ((isClosed_le hv_cont continuous_const).union (isClosed_le continuous_const hu_cont))
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hSclosed.csSup_mem hSne hSbdd
  have ht₀_neg : t₀ < 0 := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ by
    rcases ht₀_mem.2 with hv | hu
    · rw [h0, hv0] at hv; linarith [hα.1]
    · rw [h0, hu0] at hu; norm_num at hu
  have hgood : ∀ r ∈ Ioc t₀ 0, 0 < v r ∧ u r < 1 := fun r hr ↦ by
    have hr_not : r ∉ S := fun hmem ↦ not_le_of_gt hr.1 (le_csSup hSbdd hmem)
    simp only [S, mem_ofPred_eq, not_and, not_or, not_le] at hr_not
    exact hr_not hr.2
  have hv₀_nn : 0 ≤ v t₀ := ge_of_tendsto
    (hv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioc_mem_nhdsGT ht₀_neg] with r hr; exact (hgood r hr).1.le)
  have hu₀_le : u t₀ ≤ 1 := le_of_tendsto
    (hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioc_mem_nhdsGT ht₀_neg] with r hr; exact (hgood r hr).2.le)
  have hu_anti_seg : AntitoneOn u (Icc t₀ 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ 0) hu_cont.continuousOn
      (fun s _ ↦ (hasDerivAt_fst_kppFlowGS hK _ s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hasDerivAt_fst_kppFlowGS hK _ s).deriv]
        exact neg_nonpos.mpr (hgood s ⟨hs.1, hs.2.le⟩).1.le
  have hu₀_ge : 1 / 2 ≤ u t₀ :=
    hu0 ▸ hu_anti_seg (left_mem_Icc.mpr ht₀_neg.le) (right_mem_Icc.mpr ht₀_neg.le) ht₀_neg.le
  by_cases hv_zero : v t₀ = 0
  · by_cases hu_one : u t₀ = 1
    · have hconst : ∀ s : ℝ,
          HasDerivAt (fun _ : ℝ ↦ ((1 : ℝ), (0 : ℝ))) (kppFieldGS f c (1, 0)) s := fun s ↦ by
        rw [show kppFieldGS f c (1, 0) = (0, 0) by simp [kppFieldGS, hf.map_one]]
        exact hasDerivAt_const s ((1 : ℝ), (0 : ℝ))
      have hsol_const := ODE.eq_globalSolution (kppFieldGS f c) hK hconst
      have hflow := ODE.globalSolution_add (kppFieldGS f c) hK (1 / 2, α) t₀ (-t₀)
      rw [add_neg_cancel, ODE.globalSolution_zero,
        show ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) t₀ = (1, 0) from
          Prod.ext hu_one hv_zero, ← hsol_const] at hflow
      have := congrArg Prod.fst hflow
      norm_num at this
    · have hu₀_lt : u t₀ < 1 := lt_of_le_of_ne hu₀_le hu_one
      have hv'_pos : 0 < kppExt f (u t₀) - c * v t₀ := by
        rw [hv_zero, mul_zero, sub_zero, kppExt_of_mem_Icc ⟨by linarith, hu₀_lt.le⟩]
        exact hf.pos_of_mem_Ioo ⟨by linarith, hu₀_lt⟩
      have hslope_v : Tendsto (fun t ↦ (v t - v t₀) / (t - t₀)) (𝓝[<] t₀)
          (𝓝 (kppExt f (u t₀) - c * v t₀)) := by
        have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_snd_kppFlowGS hK (1 / 2, α) t₀)
        exact (h.mono_left (nhdsWithin_mono t₀ fun x hx ↦ ne_of_lt hx)).congr fun x ↦
          slope_def_field _ _ _
      have hev_v : ∀ᶠ t in 𝓝[<] t₀, v t < 0 := by
        filter_upwards [hslope_v.eventually (Ioi_mem_nhds hv'_pos), self_mem_nhdsWithin]
          with t ht hlt
        rw [hv_zero, sub_zero] at ht
        exact ((div_pos_iff.mp ht).resolve_left fun h ↦ not_lt_of_gt (sub_neg.mpr hlt) h.2).1
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        (hu_cont.continuousAt.eventually (Iio_mem_nhds hu₀_lt))
      obtain ⟨t, ⟨hv_t, ht_gt⟩, ht_lt⟩ :=
        ((hev_v.and (Ioo_mem_nhdsLT (a := t₀ - δ) (by linarith))).and self_mem_nhdsWithin).exists
      refine hαA ⟨t, ht_lt.trans ht₀_neg, hv_t, fun r hr ↦ ?_⟩
      rcases le_or_gt r t₀ with hle | hgt
      · exact hball (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hr.1, ht_gt.1])
      · exact (hgood r ⟨hgt, hr.2⟩).2
  · have hv₀_pos : 0 < v t₀ := lt_of_le_of_ne hv₀_nn (Ne.symm hv_zero)
    have hu_one : u t₀ = 1 :=
      le_antisymm hu₀_le (ht₀_mem.2.resolve_left (not_le_of_gt hv₀_pos))
    have hslope_u : Tendsto (fun t ↦ (u t - u t₀) / (t - t₀)) (𝓝[<] t₀) (𝓝 (-v t₀)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_fst_kppFlowGS hK (1 / 2, α) t₀)
      exact (h.mono_left (nhdsWithin_mono t₀ fun x hx ↦ ne_of_lt hx)).congr fun x ↦
        slope_def_field _ _ _
    have hev_u : ∀ᶠ t in 𝓝[<] t₀, 1 < u t := by
      filter_upwards [hslope_u.eventually (Iio_mem_nhds (neg_neg_of_pos hv₀_pos)),
        self_mem_nhdsWithin] with t ht hlt
      rw [hu_one] at ht
      have := ((div_neg_iff.mp ht).resolve_right fun h ↦ not_lt_of_gt (sub_neg.mpr hlt) h.2).1
      linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hv_cont.continuousAt.eventually (Ioi_mem_nhds hv₀_pos))
    obtain ⟨t, ⟨hu_t, ht_gt⟩, ht_lt⟩ :=
      ((hev_u.and (Ioo_mem_nhdsLT (a := t₀ - δ) (by linarith))).and self_mem_nhdsWithin).exists
    refine hαB ⟨t, ht_lt.trans ht₀_neg, hu_t, fun r hr ↦ ?_⟩
    rcases le_or_gt r t₀ with hle | hgt
    · exact hball (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hr.1, ht_gt.1])
    · exact (hgood r ⟨hgt, hr.2⟩).1

end ShootingHelpers

section SpeedThreshold

/-- **Existence of Fisher--KPP traveling fronts at all speeds `c ≥ kppMinimalSpeed f`.**
Every `C¹([0, 1])` Fisher--KPP nonlinearity `f` admits a `C²` traveling front `φ` of speed `c`
normalized by `φ 0 = 1 / 2` whenever `kppMinimalSpeed f ≤ c`. -/
theorem exists_isTravelingFront_of_ge_minimalSpeed {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    (hc : kppMinimalSpeed f ≤ c) :
    ∃ φ : ℝ → ℝ, IsTravelingFront f c φ ∧ φ 0 = 1 / 2 := by
  have hc_pos : 0 < c := hf.minimalSpeed_pos.trans_le hc
  obtain ⟨K, hK⟩ := lipschitzWith_kppFieldGS hf c
  have hex_star : ∃ α ∈ Ioc 0 (c / 4), α ∉ kppShootAGS hK ∧ α ∉ kppShootBGS hK := by
    by_contra hnot
    push Not at hnot
    have hcov : Ioc 0 (c / 4) ⊆ kppShootAGS hK ∪ kppShootBGS hK := fun α hα ↦ by
      by_cases hA : α ∈ kppShootAGS hK
      · exact Or.inl hA
      · exact Or.inr (hnot α hα hA)
    obtain ⟨α, -, hαA, hαB⟩ := isPreconnected_Ioc (a := (0 : ℝ)) (b := c / 4) _ _
      (isOpen_kppShootAGS hK) (isOpen_kppShootBGS hK) hcov
      (kppShootAGS_inter_nonempty hf hc hK) (kppShootBGS_inter_nonempty hf hc hK)
    exact Set.disjoint_left.mp (disjoint_kppShootAGS_kppShootBGS hK) hαA hαB
  obtain ⟨α, hα, hαA, hαB⟩ := hex_star
  let u := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppFieldGS f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  obtain ⟨hfwd, htend_top⟩ := kppFlowGS_forward_behavior hf hc hK hα
  have hbwd := kppFlowGS_backward_invariance hf hK hα hαA hαB
  have hv_all : ∀ t : ℝ, 0 < v t := fun t ↦
    if ht : 0 ≤ t then (hfwd t ht).2.2.1 else (hbwd t (le_of_not_ge ht)).1
  have hu_strictAnti : StrictAnti u := strictAnti_of_deriv_neg fun t ↦ by
    rw [(hasDerivAt_fst_kppFlowGS hK _ t).deriv]; exact neg_neg_of_pos (hv_all t)
  have hu_Ioo : ∀ t : ℝ, u t ∈ Ioo 0 1 := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact ⟨(hfwd t ht).1, (hfwd t ht).2.1.trans_lt (by norm_num)⟩
    · exact ⟨by linarith [hu0 ▸ hu_strictAnti.antitone ht], (hbwd t ht).2⟩
  have htend_bot : Tendsto u atBot (𝓝 1) := by
    have hbdd_top : BddAbove (u '' Iic 0) := ⟨1, by rintro _ ⟨t, -, rfl⟩; exact (hu_Ioo t).2.le⟩
    set L := sSup (u '' Iic 0)
    have htendL : Tendsto u atBot (𝓝 L) := by
      have ht := tendsto_atTop_ciSup (f := fun t : Ici (0 : ℝ) ↦ u (-t))
        (fun s t hst ↦ hu_strictAnti.antitone (neg_le_neg hst))
        ⟨1, by rintro _ ⟨t, rfl⟩; exact (hu_Ioo (-t)).2.le⟩
      have hrange : range (fun t : Ici (0 : ℝ) ↦ u (-t)) = u '' Iic 0 := by
        ext y
        simp only [mem_range, mem_image, mem_Iic, Subtype.exists, mem_Ici]
        exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨-t, neg_nonpos.mpr ht, h⟩,
          fun ⟨t, ht, h⟩ ↦ ⟨-t, neg_nonneg.mpr ht, by simpa using h⟩⟩
      rw [iSup, hrange] at ht
      have ht' : Tendsto (fun t : ℝ ↦ u (-t)) atTop (𝓝 L) := by
        rw [Metric.tendsto_atTop] at ht ⊢
        intro ε hε
        obtain ⟨⟨N, hN⟩, hN'⟩ := ht ε hε
        exact ⟨N, fun t ht' ↦ hN' ⟨t, hN.trans ht'⟩ ht'⟩
      simpa [Function.comp_def] using ht'.comp tendsto_neg_atBot_atTop
    have hL_ge : 1 / 2 ≤ L := hu0 ▸ le_csSup hbdd_top ⟨0, self_mem_Iic, rfl⟩
    have hL_le : L ≤ 1 := csSup_le ⟨u 0, ⟨0, self_mem_Iic, rfl⟩⟩
      (by rintro _ ⟨t, -, rfl⟩; exact (hu_Ioo t).2.le)
    have hL_one : L = 1 := by
      by_contra hne
      obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt_gs hf
        (by norm_num) hL_ge (lt_of_le_of_ne hL_le hne)
      set T := -((c + α + 1) / m)
      have hT_neg : T < 0 := neg_neg_of_pos (div_pos (by linarith [hα.1]) hm_pos)
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ v r - c * u r)
        (fun s ↦ kppExt f (u s)) hT_neg
        (fun s _ ↦ (hasDerivAt_snd_sub_mul_fst_kppFlowGS hK _ s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hasDerivAt_snd_sub_mul_fst_kppFlowGS hK _ s)
      have hfξ : m ≤ kppExt f (u ξ) := hm (u ξ)
        ⟨hu0 ▸ hu_strictAnti.antitone hξ.2.le, le_csSup hbdd_top ⟨ξ, hξ.2.le, rfl⟩⟩
      rw [hξeq, le_div_iff₀ (by linarith : (0 : ℝ) < 0 - T), hv0, hu0] at hfξ
      have hmT : m * (0 - T) = c + α + 1 := by dsimp only [T]; field_simp [hm_pos.ne']; ring
      nlinarith [(hu_Ioo T).2, hv_all T]
    rwa [hL_one] at htendL
  refine ⟨u, (isTravelingFront_iff _ _ _).mpr ⟨contDiff_fst_kppFlowGS hf hK _, hu_Ioo,
    hu_strictAnti, htend_bot, htend_top, ode_fst_kppFlowGS hK _⟩, hu0⟩

/-- Every traveling front for a Fisher--KPP nonlinearity `f` propagates at strictly positive speed
`0 < c`. -/
theorem IsTravelingFront.speed_pos {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTravelingFront f c φ) : 0 < c := by
  by_contra hc
  push Not at hc
  have h1 : deriv (fun s ↦ deriv φ s + c * φ s) = fun s ↦ -f (φ s) := by
    funext s
    have hd : HasDerivAt (fun t ↦ deriv φ t + c * φ t)
        (deriv (deriv φ) s + c * deriv φ s) s :=
      (hφ.differentiable_deriv s).hasDerivAt.add ((hφ.differentiable s).hasDerivAt.const_mul c)
    rw [hd.deriv]
    have hode := hφ.ode s
    rw [kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ.mem_Ioo s))] at hode
    linarith
  have hanti : Antitone (fun s ↦ deriv φ s + c * φ s) := by
    refine antitone_of_deriv_nonpos ?_ fun s ↦ ?_
    · exact hφ.differentiable_deriv.add (hφ.differentiable.const_mul c)
    · rw [congrFun h1 s]
      exact neg_nonpos.mpr (hf.pos_of_mem_Ioo (hφ.mem_Ioo s)).le
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt_gs hf
    (a := φ 1) (b := φ 0) (hφ.mem_Ioo 1).1 (hφ.strictAnti (by norm_num)).le (hφ.mem_Ioo 0).2
  have hm_f : ∀ s ∈ Icc (0 : ℝ) 1, m ≤ f (φ s) := fun s hs ↦ by
    have hmem : φ s ∈ Icc (φ 1) (φ 0) := ⟨hφ.strictAnti.antitone hs.2, hφ.strictAnti.antitone hs.1⟩
    have hm' := hm (φ s) hmem
    rwa [kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ.mem_Ioo s))] at hm'
  set g : ℝ → ℝ := fun s ↦ deriv φ s + c * φ s
  have hg_lt : g 1 < g 0 := by
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ -f (φ s))
      (by norm_num : (0 : ℝ) < 1)
      (fun s _ ↦ ((hφ.differentiable_deriv s).add
        ((hφ.differentiable s).const_mul c)).continuousAt.continuousWithinAt)
      (fun s _ ↦ by
        have := (hφ.differentiable_deriv s).hasDerivAt.add
          ((hφ.differentiable s).hasDerivAt.const_mul c)
        have hode := hφ.ode s
        rw [kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ.mem_Ioo s))] at hode
        convert this using 1
        linarith)
    have hneg_ξ := hm_f ξ (Ioo_subset_Icc_self hξ)
    linarith
  have hgt_0 : g 0 < 0 := by
    have h0 := hφ.deriv_neg hf 0
    have hφ0 := (hφ.mem_Ioo 0).1
    dsimp only [g]; nlinarith
  set gap := -(g 1)
  have hgap : 0 < gap := neg_pos.mpr (hg_lt.trans hgt_0)
  have htail : Tendsto (fun s ↦ -(c * φ s)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hφ.tendsto_atTop).neg
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (htail.eventually (Iio_mem_nhds (half_pos hgap)))
  set S := max 1 S₀
  have hS1 : 1 ≤ S := le_max_left 1 S₀
  have hφ'_bd : ∀ s ≥ S, deriv φ s ≤ -(gap / 2) := fun s hs ↦ by
    have hg_bd : g s ≤ g 1 := hanti (hS1.trans hs)
    have hc_bd : -(c * φ s) < gap / 2 := hS₀ s ((le_max_right 1 S₀).trans hs)
    dsimp only [g, gap] at hg_bd hc_bd ⊢
    linarith
  have hslope_ub : ∀ T > S, (φ T - φ S) / (T - S) ≤ -(gap / 2) := fun T hT ↦ by
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hT
      hφ.continuous.continuousOn (fun s _ ↦ (hφ.differentiable s).hasDerivAt)
    rw [← hξeq]
    exact hφ'_bd ξ hξ.1.le
  set T := S + 4 / gap
  have hTS : S < T := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hgap]
  have hlin := hslope_ub T hTS
  rw [div_le_iff₀ (by linarith)] at hlin
  have hprod : -(gap / 2) * (T - S) = -2 := by
    have hTsub : T - S = 4 / gap := by dsimp only [T]; ring
    rw [hTsub]
    field_simp [hgap.ne']
    norm_num
  linarith [(hφ.mem_Ioo T).1, (hφ.mem_Ioo S).2]

/-- **Non-existence of Fisher--KPP traveling fronts below the minimal speed.**
No `C¹([0, 1])` Fisher--KPP nonlinearity `f` admits a traveling front of speed
`c < kppMinimalSpeed f`. -/
theorem not_exists_isTravelingFront_of_lt_minimalSpeed {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    (hc : c < kppMinimalSpeed f) : ¬ ∃ φ : ℝ → ℝ, IsTravelingFront f c φ := by
  rintro ⟨φ, hφ⟩
  have hc_pos : 0 < c := hφ.speed_pos hf
  have hsq : c ^ 2 / 4 < kppDerivZero f := by
    have hms := kppMinimalSpeed_sq hf.derivWithin_pos.le
    have hlt : c ^ 2 < kppMinimalSpeed f ^ 2 := by nlinarith [hf.minimalSpeed_pos]
    linarith
  set μ := (c ^ 2 / 4 + kppDerivZero f) / 2
  have hμ_gt : c ^ 2 / 4 < μ := by dsimp only [μ]; linarith
  have hμ_lt : μ < kppDerivZero f := by dsimp only [μ]; linarith
  have hμ_pos : 0 < μ := (by positivity : (0 : ℝ) ≤ c ^ 2 / 4).trans_lt hμ_gt
  have h_disc : μ - c ^ 2 / 4 > 0 := sub_pos.mpr hμ_gt
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hf.tendsto_div_nhdsGT_zero)
    (kppDerivZero f - μ) (sub_pos.mpr hμ_lt)
  have hev_top : ∀ᶠ s in atTop, φ s < min δ 1 :=
    hφ.tendsto_atTop.eventually (Iio_mem_nhds (lt_min hδ_pos one_pos))
  rw [eventually_atTop] at hev_top
  obtain ⟨S, hS⟩ := hev_top
  have hlin_f : ∀ s ≥ S, μ * φ s ≤ kppExt f (φ s) := fun s hs ↦ by
    have hmem := hφ.mem_Ioo s
    have hlt_δ : φ s < δ := (hS s hs).trans_le (min_le_left _ _)
    have hdist : dist (φ s) 0 < δ := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos hmem.1]
    have hdiff := hδ hmem.1 hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    have hdiv : μ < f (φ s) / φ s := by linarith
    have hmul : μ * φ s ≤ f (φ s) := ((lt_div_iff₀ hmem.1).mp hdiv).le
    rwa [kppExt_of_mem_Icc (Ioo_subset_Icc_self hmem)]
  set q : ℝ → ℝ := fun s ↦ -(deriv φ s / φ s)
  have hφ_ne : ∀ s, φ s ≠ 0 := fun s ↦ (hφ.mem_Ioo s).1.ne'
  have hq_pos : ∀ s, 0 < q s := fun s ↦
    neg_pos_of_neg (div_neg_of_neg_of_pos (hφ.deriv_neg hf s) (hφ.mem_Ioo s).1)
  have hq_hasd_explicit : ∀ s, HasDerivAt q
      (-((deriv (deriv φ) s * φ s - deriv φ s * deriv φ s) / (φ s) ^ 2)) s := fun s ↦
    ((hφ.differentiable_deriv s).hasDerivAt.div (hφ.differentiable s).hasDerivAt (hφ_ne s)).neg
  have hq_hasd : ∀ s, HasDerivAt q (deriv q s) s := fun s ↦
    (hq_hasd_explicit s).differentiableAt.hasDerivAt
  have hq_deriv : ∀ s ≥ S, μ - c * q s + (q s) ^ 2 ≤ deriv q s := fun s hs ↦ by
    rw [(hq_hasd_explicit s).deriv]
    have hode : deriv (deriv φ) s = -c * deriv φ s - kppExt f (φ s) := by
      linarith [hφ.ode s]
    have hnum : -((deriv (deriv φ) s * φ s - deriv φ s * deriv φ s) / (φ s) ^ 2) =
        kppExt f (φ s) / φ s - c * q s + (q s) ^ 2 := by
      rw [hode]
      dsimp only [q]
      field_simp [hφ_ne s]
      ring
    rw [hnum]
    have hdiv_ge : μ ≤ kppExt f (φ s) / φ s := (le_div_iff₀ (hφ.mem_Ioo s).1).mpr (hlin_f s hs)
    linarith
  have hq_lb : ∀ s ≥ S, μ - c ^ 2 / 4 ≤ deriv q s := fun s hs ↦ by
    have hdiff : (μ - c * q s + (q s) ^ 2) - (μ - c ^ 2 / 4) = (q s - c / 2) ^ 2 := by ring
    linarith [hq_deriv s hs, sq_nonneg (q s - c / 2)]
  have hq_slope : ∀ T ≥ S, (μ - c ^ 2 / 4) * (T - S) ≤ q T - q S := fun T hT ↦ by
    rcases eq_or_lt_of_le hT with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope q (deriv q) hlt
        (fun s _ ↦ (hq_hasd s).continuousAt.continuousWithinAt) (fun s _ ↦ hq_hasd s)
      have hge := hq_lb ξ hξ.1.le
      rw [hξeq, le_div_iff₀ (by linarith)] at hge
      exact hge
  set L := μ - c ^ 2 / 4
  have hL : 0 < L := h_disc
  set M := max (2 * c + 1) (q S + 1)
  have hM_pos : 0 < M := by positivity
  set T₁ := S + (M - q S) / L
  have hT₁_ge : S ≤ T₁ := by
    have : 0 ≤ (M - q S) / L := div_nonneg (by linarith [le_max_right (2 * c + 1) (q S + 1)]) hL.le
    linarith
  have hq_large : ∀ s ≥ T₁, 2 * c + 1 ≤ q s := fun s hs ↦ by
    have hsS : S ≤ s := hT₁_ge.trans hs
    have h1 := hq_slope s hsS
    have h2 : (M - q S) / L ≤ s - S := by dsimp only [T₁] at hs; linarith
    have h3 : L * ((M - q S) / L) ≤ L * (s - S) := mul_le_mul_of_nonneg_left h2 hL.le
    have h4 : L * ((M - q S) / L) = M - q S := by field_simp [hL.ne']
    linarith [le_max_left (2 * c + 1) (q S + 1)]
  have hq_sq_lb : ∀ s ≥ T₁, (q s) ^ 2 / 2 ≤ deriv q s := fun s hs ↦ by
    have hqs : 2 * c + 1 ≤ q s := hq_large s hs
    have h1 : (q s) ^ 2 / 2 ≤ μ - c * q s + (q s) ^ 2 := by
      have hpos : 0 ≤ (q s - 2 * c) * q s := by nlinarith
      nlinarith
    exact h1.trans (hq_deriv s (hT₁_ge.trans hs))
  have hinv_hasd : ∀ s, HasDerivAt (fun t ↦ -(1 / q t)) (deriv q s / (q s) ^ 2) s := fun s ↦ by
    have hqs_ne : q s ≠ 0 := (hq_pos s).ne'
    have hdiv := ((hasDerivAt_const s (1 : ℝ)).div (hq_hasd s) hqs_ne).neg
    convert hdiv using 1
    ring
  have hinv_deriv : ∀ s ≥ T₁, 1 / 2 ≤ deriv (fun t ↦ -(1 / q t)) s := fun s hs ↦ by
    have hqs_ne : q s ≠ 0 := (hq_pos s).ne'
    rw [(hinv_hasd s).deriv, le_div_iff₀ (sq_pos_of_ne_zero hqs_ne)]
    have := hq_sq_lb s hs
    linarith
  set T₂ := T₁ + 2 / q T₁ + 1
  have hT₁_lt : T₁ < T₂ := by
    have : 0 < 2 / q T₁ := div_pos two_pos (hq_pos T₁)
    linarith
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ -(1 / q t))
    (fun s ↦ deriv (fun t ↦ -(1 / q t)) s) hT₁_lt
    (fun s _ ↦ (hinv_hasd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hinv_hasd s).differentiableAt.hasDerivAt)
  have hslope_inv : 1 / 2 ≤ (-(1 / q T₂) - -(1 / q T₁)) / (T₂ - T₁) := by
    rw [← hξeq]
    exact hinv_deriv ξ hξ.1.le
  rw [le_div_iff₀ (by linarith)] at hslope_inv
  have hinv_pos : 0 < 1 / q T₂ := div_pos one_pos (hq_pos T₂)
  have hbound : 1 / 2 * (T₂ - T₁) ≤ 1 / q T₁ := by linarith
  have hT21 : 1 / 2 * (T₂ - T₁) = 1 / q T₁ + 1 / 2 := by dsimp only [T₂]; ring
  linarith

/-- **Exact speed-threshold equivalence for Fisher--KPP traveling fronts.**
A `C¹([0, 1])` Fisher--KPP nonlinearity `f` admits a `C²` traveling front of speed `c` if and only
if `kppMinimalSpeed f ≤ c`. -/
theorem isTravelingFront_exists_iff {f : ℝ → ℝ} (hf : IsFisherKPP f) (c : ℝ) :
    (∃ φ : ℝ → ℝ, IsTravelingFront f c φ) ↔ kppMinimalSpeed f ≤ c := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact not_exists_isTravelingFront_of_lt_minimalSpeed hf hlt h
  · intro hc
    obtain ⟨φ, hφ, -⟩ := exists_isTravelingFront_of_ge_minimalSpeed hf hc
    exact ⟨φ, hφ⟩

end SpeedThreshold

section Witness

/-- Concrete speed-threshold witness for the classical logistic reaction `s ↦ s * (1 - s)`:
traveling fronts exist at supercritical speed `c = 3 > 2` and do not exist at speed `c = 1 < 2`. -/
theorem logistic_supercritical_travelingFront_witness :
    (∃ φ : ℝ → ℝ, IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) 3 φ ∧ φ 0 = 1 / 2) ∧
      ¬ ∃ φ : ℝ → ℝ, IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) 1 φ := by
  have hf := isFisherKPP_logistic
  have hspeed := kppMinimalSpeed_logistic
  refine ⟨exists_isTravelingFront_of_ge_minimalSpeed hf (by rw [hspeed]; norm_num),
    not_exists_isTravelingFront_of_lt_minimalSpeed hf (by rw [hspeed]; norm_num)⟩

end Witness

end TauCeti.PDE
