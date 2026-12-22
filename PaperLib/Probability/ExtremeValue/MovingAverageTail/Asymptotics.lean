/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.ExtremeValue.MovingAverageTail.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Single-Big-Jump Tail Asymptotics for Infinite Moving Averages

Exact right-tail, left-tail, and two-sided tail ratio limits for countable infinite linear series
$Z(\omega) = \sum_{u \in \iota} \psi_u \xi_u(\omega)$ with i.i.d. regularly varying innovations,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Single-big-jump tail asymptotics**: exact two-sided, right-tail, left-tail, and joint tail
   ratio limits (`PaperLib.ProbabilityTheory.tendsto_infiniteLinear_abs_tail_div`,
   `PaperLib.ProbabilityTheory.tendsto_infiniteLinear_right_tail_div`,
   `PaperLib.ProbabilityTheory.tendsto_infiniteLinear_left_tail_div`,
   `PaperLib.ProbabilityTheory.tendsto_infiniteLinear_tail_div`), together with regular-variation
   inheritance when at least one coefficient is nonzero
   (`PaperLib.ProbabilityTheory.isRegularlyVarying_abs_tsum_of_regularlyVarying`).
2. **Concrete infinite-series witness**: explicit geometric moving average with weights
   $\psi_n = 2^{-n}$ over i.i.d. $\mathrm{Pareto}(1, \alpha)$ innovations
   (`PaperLib.ProbabilityTheory.tendsto_pareto_geometric_movingAverage_tail`).

## Main results

- `PaperLib.ProbabilityTheory.tailBalance_mem_Icc_of_tendsto`: upper tail-balance limits lie in
  `[0, 1]`.
- `PaperLib.ProbabilityTheory.tendsto_infiniteLinear_abs_tail_div`: two-sided tail ratio limit.
- `PaperLib.ProbabilityTheory.tendsto_infiniteLinear_right_tail_div`: right-tail ratio limit.
- `PaperLib.ProbabilityTheory.tendsto_infiniteLinear_left_tail_div`: left-tail ratio limit.
- `PaperLib.ProbabilityTheory.tendsto_infiniteLinear_tail_div`: joint right, left, and two-sided
  tail ratio limits.
- `PaperLib.ProbabilityTheory.isRegularlyVarying_abs_tsum_of_regularlyVarying`: regular-variation
  inheritance for nonzero coefficient families.
- `PaperLib.ProbabilityTheory.tendsto_pareto_geometric_movingAverage_tail`: concrete geometric
  moving average realization over i.i.d. `paretoMeasure 1 α` innovations.

## References

- D. B. H. Cline, *Infinite Series of Random Variables with Regularly Varying Tails*, Technical
  Report No. 83-24, Institute of Applied Mathematics and Statistics, University of British Columbia,
  1983.
- R. A. Davis and S. I. Resnick, *Limit theory for moving averages of random variables with
  regularly varying tail probabilities*, Ann. Probab. 13 (1985), no. 1, 179–195,
  doi:10.1214/aop/1176993074.
- D. B. H. Cline and G. Samorodnitsky, *Subexponentiality of the product of independent random
  variables*, Stochastic Process. Appl. 49 (1994), no. 1, 75–98, doi:10.1016/0304-4149(94)90113-9.
- P. Embrechts, C. Klüppelberg, and T. Mikosch, *Modelling Extremal Events*, Applications of
  Mathematics 33, Springer, Berlin, 1997, doi:10.1007/978-3-642-33483-2.
- T. Mikosch and G. Samorodnitsky, *The supremum of a negative drift random walk with dependent
  heavy-tailed steps*, Ann. Appl. Probab. 10 (2000), no. 3, 1025–1064,
  doi:10.1214/aoap/1019487517.
- S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer, New York,
  2007, doi:10.1007/978-0-387-45024-7.
- H. Hult and G. Samorodnitsky, *Tail probabilities for infinite series of regularly varying random
  vectors*, Bernoulli 14 (2008), no. 3, 838–864, doi:10.3150/08-bej125.
* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).

## Tags

extreme value theory, moving average, regular variation, single big jump, heavy tails
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Asymptotics ENNReal NNReal

namespace PaperLib

open ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Single-Big-Jump Asymptotics for Finite and Countable Linear Series -/

section SingleBigJumpAsymptotics

private lemma exists_measurable_iid_ae_eq {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P) :
    ∃ ξ' : ι → Ω → ℝ, (∀ u, Measurable (ξ' u)) ∧ iIndepFun ξ' P ∧
      (∀ u, IdentDistrib (ξ' u) (ξ' u₀) P P) ∧ IdentDistrib (ξ' u₀) (ξ u₀) P P ∧
      (∀ᵐ ω ∂P, ∀ u, ξ u ω = ξ' u ω) :=
  ⟨fun u ↦ (h_ident u).aemeasurable_fst.mk (ξ u),
    fun u ↦ (h_ident u).aemeasurable_fst.measurable_mk,
    h_indep.congr fun u ↦ (h_ident u).aemeasurable_fst.ae_eq_mk,
    fun u ↦ (((h_ident u).aemeasurable_fst.identDistrib_mk.symm).trans (h_ident u)).trans
      (h_ident u₀).aemeasurable_fst.identDistrib_mk,
    (h_ident u₀).aemeasurable_fst.identDistrib_mk.symm,
    ae_all_iff.mpr fun u ↦ (h_ident u).aemeasurable_fst.ae_eq_mk⟩

private lemma measureReal_congr_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s ↔ ω ∈ t) : P.real s = P.real t := by
  rw [measureReal_def, measureReal_def, measure_congr (eventuallyEqSet_iff.mpr h)]

private lemma measureReal_preimage_eq_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (h : IdentDistrib X Y P P) {s : Set ℝ} (hs : MeasurableSet s) :
    P.real (X ⁻¹' s) = P.real (Y ⁻¹' s) :=
  congr_arg ENNReal.toReal (h.measure_mem_eq hs)

private lemma tsum_eq_finset_sum_add_compl {ι : Type*} [DecidableEq ι] {f : ι → ℝ}
    (hf : Summable f) (F : Finset ι) :
    (∑' u : ι, f u) = (∑ u ∈ F, f u) + ∑' u : ι, if u ∈ F then 0 else f u := by
  have h1 : Summable (fun u : ι ↦ if u ∈ F then f u else 0) :=
    summable_of_ne_finset_zero fun _ hu ↦ ite_eq_right hu
  have h2 : Summable (fun u : ι ↦ if u ∈ F then 0 else f u) :=
    Summable.of_abs <| hf.abs.of_norm_bounded fun u ↦ by
      split_ifs
      · simp
      · rw [Real.norm_of_nonneg (abs_nonneg _)]
  have hadd := h1.tsum_add h2
  have hpt : (fun u : ι ↦ (if u ∈ F then f u else 0) + (if u ∈ F then 0 else f u)) = f :=
    funext fun u ↦ by split_ifs <;> simp
  rw [hpt, tsum_eq_sum fun _ hu ↦ ite_eq_right hu,
    Finset.sum_congr rfl fun _ hu ↦ ite_eq_left hu] at hadd
  exact hadd

private lemma max_pos_add_max_neg_rpow (a : ℝ) {α : ℝ} (hα : 0 < α) :
    (max a 0) ^ α + (max (-a) 0) ^ α = |a| ^ α := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [max_eq_right ha.le, max_eq_left (neg_nonneg.mpr ha.le), abs_of_neg ha,
      Real.zero_rpow hα.ne', zero_add]
  · simp [Real.zero_rpow hα.ne']
  · rw [max_eq_left ha.le, max_eq_right (neg_nonpos.mpr ha.le), abs_of_pos ha,
      Real.zero_rpow hα.ne', add_zero]

private lemma tendsto_abs_const_mul_tail_div {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ι → Ω → ℝ} {X₀ : Ω → ℝ} (h_ident : ∀ u, IdentDistrib (ξ u) X₀ P P)
    {α : ℝ} (hα : 0 < α)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |X₀ ω|}) (-α))
    (u : ι) (c : ℝ) :
    Tendsto
      (fun x : ℝ ↦ P.real {ω | x < |c * ξ u ω|} / P.real {ω | x < |X₀ ω|})
      atTop (𝓝 (|c| ^ α)) := by
  rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hc_pos
  · have hc_eq : c = 0 := abs_eq_zero.mp hc0.symm
    subst hc_eq
    rw [abs_zero, Real.zero_rpow hα.ne']
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hempty : {ω : Ω | x < |(0 : ℝ) * ξ u ω|} = ∅ := by ext; simp [hx.not_gt]
    dsimp only; rw [hempty, measureReal_empty, zero_div]
  · have hlim := h_rv.tendsto_div (one_div_pos.mpr hc_pos)
    rw [one_div, Real.inv_rpow hc_pos.le, ← Real.rpow_neg hc_pos.le, neg_neg] at hlim
    refine hlim.congr fun x ↦ ?_
    have heq_set : {ω : Ω | x < |c * ξ u ω|} = (abs ∘ ξ u) ⁻¹' Ioi (|c|⁻¹ * x) := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_Ioi, abs_mul,
        inv_mul_eq_div]
      exact (div_lt_iff₀' hc_pos).symm
    rw [heq_set, measureReal_preimage_eq_of_identDistrib
      ((h_ident u).comp continuous_abs.measurable) measurableSet_Ioi]
    rfl

/-- Any upper tail-balance limit $p = \lim_{t \to +\infty} \mathbb{P}(X > t) / \mathbb{P}(|X| > t)$
against a regularly varying two-sided tail lies in $[0, 1]$. -/
theorem tailBalance_mem_Icc_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {α p : ℝ}
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |X ω|}) (-α))
    (h_pos : Tendsto (fun t : ℝ ↦ P.real {ω | t < X ω} / P.real {ω | t < |X ω|}) atTop (𝓝 p)) :
    p ∈ Icc (0 : ℝ) 1 :=
  ⟨ge_of_tendsto h_pos
      (h_rv.eventually_pos.mono fun _ ht ↦ div_nonneg measureReal_nonneg ht.le),
    le_of_tendsto h_pos
      (h_rv.eventually_pos.mono fun _ ht ↦ (div_le_one ht).mpr
        (measureReal_mono fun _ (h : _ < X _) ↦ h.trans_le (le_abs_self _)))⟩

private lemma tendsto_lt_neg_div_abs_of_tendsto_gt {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {α p : ℝ}
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |X ω|}) (-α))
    (h_pos : Tendsto (fun t : ℝ ↦ P.real {ω | t < X ω} / P.real {ω | t < |X ω|}) atTop (𝓝 p)) :
    p ∈ Icc (0 : ℝ) 1 ∧
      Tendsto (fun t : ℝ ↦ P.real {ω | X ω < -t} / P.real {ω | t < |X ω|}) atTop (𝓝 (1 - p)) := by
  refine ⟨tailBalance_mem_Icc_of_tendsto h_rv h_pos, (tendsto_const_nhds.sub h_pos).congr' ?_⟩
  let X' : Ω → ℝ := hX.mk X
  have hae : X =ᵐ[P] X' := hX.ae_eq_mk
  filter_upwards [eventually_gt_atTop (0 : ℝ), h_rv.eventually_pos] with t ht0 hgt
  have hc_abs : P.real {ω | t < |X ω|} = P.real {ω | t < |X' ω|} :=
    measureReal_congr_ae_eq (hae.mono fun _ h ↦ by simp only [Set.mem_ofPred_eq, h])
  have hc_pos : P.real {ω | t < X ω} = P.real {ω | t < X' ω} :=
    measureReal_congr_ae_eq (hae.mono fun _ h ↦ by simp only [Set.mem_ofPred_eq, h])
  have hc_neg : P.real {ω | X ω < -t} = P.real {ω | X' ω < -t} :=
    measureReal_congr_ae_eq (hae.mono fun _ h ↦ by simp only [Set.mem_ofPred_eq, h])
  have hunion : {ω | t < |X' ω|} = {ω | t < X' ω} ∪ {ω | X' ω < -t} := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_union, lt_abs, lt_neg]
  have hdisj : Disjoint {ω | t < X' ω} {ω | X' ω < -t} :=
    Set.disjoint_left.mpr fun _ (h1 : t < _) (h2 : _ < -t) ↦ by linarith
  have hadd : P.real {ω | t < |X ω|} = P.real {ω | t < X ω} + P.real {ω | X ω < -t} := by
    rw [hc_abs, hc_pos, hc_neg, hunion,
      measureReal_union hdisj (measurableSet_lt hX.measurable_mk measurable_const)]
  rw [sub_div' hgt.ne', one_mul, hadd]
  ring_nf

private lemma tendsto_const_mul_right_tail_div {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {X₀ : Ω → ℝ} (h_ident : ∀ u, IdentDistrib (ξ u) X₀ P P)
    {α p : ℝ} (hα : 0 < α)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |X₀ ω|}) (-α))
    (h_pos : Tendsto
      (fun t : ℝ ↦ P.real {ω | t < X₀ ω} / P.real {ω | t < |X₀ ω|}) atTop (𝓝 p))
    (u : ι) (c : ℝ) :
    Tendsto
      (fun x : ℝ ↦ P.real {ω | x < c * ξ u ω} / P.real {ω | x < |X₀ ω|})
      atTop (𝓝 (p * (max c 0) ^ α + (1 - p) * (max (-c) 0) ^ α)) := by
  obtain ⟨_, h_neg⟩ := tendsto_lt_neg_div_abs_of_tendsto_gt (h_ident u).aemeasurable_snd h_rv h_pos
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · let b : ℝ := -c
    have hb : 0 < b := neg_pos.mpr hc
    rw [max_eq_right hc.le, max_eq_left hb.le, Real.zero_rpow hα.ne', mul_zero, zero_add]
    have h1 := h_neg.comp (tendsto_id.const_mul_atTop (one_div_pos.mpr hb))
    have h2 := h_rv.tendsto_div (one_div_pos.mpr hb)
    rw [one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le, neg_neg] at h2
    refine (h1.mul h2).congr' ?_
    filter_upwards [(tendsto_id.const_mul_atTop (one_div_pos.mpr hb)).eventually
      h_rv.eventually_pos] with x hgbx
    dsimp only [Function.comp_apply, id_eq] at hgbx ⊢
    have heq_set : {ω : Ω | x < c * ξ u ω} = ξ u ⁻¹' Iio (-(b⁻¹ * x)) := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iio, inv_mul_eq_div]
      rw [show c * ξ u ω = -(b * ξ u ω) by dsimp only [b]; ring, lt_neg, ← neg_div]
      exact (lt_div_iff₀' hb).symm
    rw [heq_set, measureReal_preimage_eq_of_identDistrib (h_ident u) measurableSet_Iio]
    rw [one_div] at hgbx ⊢
    change P.real {ω | X₀ ω < -(b⁻¹ * x)} / P.real {ω | b⁻¹ * x < |X₀ ω|} *
        (P.real {ω | b⁻¹ * x < |X₀ ω|} / P.real {ω | x < |X₀ ω|}) =
      P.real {ω | X₀ ω < -(b⁻¹ * x)} / P.real {ω | x < |X₀ ω|}
    exact div_mul_div_cancel₀ hgbx.ne'
  · simp only [neg_zero, max_self, Real.zero_rpow hα.ne', mul_zero, add_zero]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hempty : {ω : Ω | x < (0 : ℝ) * ξ u ω} = ∅ := by ext; simp [hx.not_gt]
    dsimp only; rw [hempty, measureReal_empty, zero_div]
  · rw [max_eq_left hc.le, max_eq_right (neg_nonpos.mpr hc.le), Real.zero_rpow hα.ne',
      mul_zero, add_zero]
    have h1 := h_pos.comp (tendsto_id.const_mul_atTop (one_div_pos.mpr hc))
    have h2 := h_rv.tendsto_div (one_div_pos.mpr hc)
    rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, neg_neg] at h2
    refine (h1.mul h2).congr' ?_
    filter_upwards [(tendsto_id.const_mul_atTop (one_div_pos.mpr hc)).eventually
      h_rv.eventually_pos] with x hgcx
    dsimp only [Function.comp_apply, id_eq] at hgcx ⊢
    have heq_set : {ω : Ω | x < c * ξ u ω} = ξ u ⁻¹' Ioi (c⁻¹ * x) := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_preimage, mem_Ioi, inv_mul_eq_div]
      exact (div_lt_iff₀' hc).symm
    rw [heq_set, measureReal_preimage_eq_of_identDistrib (h_ident u) measurableSet_Ioi]
    rw [one_div] at hgcx ⊢
    change P.real {ω | c⁻¹ * x < X₀ ω} / P.real {ω | c⁻¹ * x < |X₀ ω|} *
        (P.real {ω | c⁻¹ * x < |X₀ ω|} / P.real {ω | x < |X₀ ω|}) =
      P.real {ω | c⁻¹ * x < X₀ ω} / P.real {ω | x < |X₀ ω|}
    exact div_mul_div_cancel₀ hgcx.ne'

private lemma tendsto_inter_abs_mul_tail_div_zero {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α : ℝ} (hα : 0 < α)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {u v : ι} (huv : u ≠ v) (a b : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto
      (fun x : ℝ ↦ P.real ({ω | θ * x < |a * ξ u ω|} ∩ {ω | θ * x < |b * ξ v ω|}) /
        P.real {ω | x < |ξ u₀ ω|})
      atTop (𝓝 0) := by
  have hind_ab : (fun ω ↦ |a * ξ u ω|) ⟂ᵢ[P] (fun ω ↦ |b * ξ v ω|) :=
    (h_indep.indepFun huv).comp
      (continuous_abs.measurable.comp (measurable_const.mul measurable_id))
      (continuous_abs.measurable.comp (measurable_const.mul measurable_id))
  have h1 : Tendsto (fun x : ℝ ↦ P.real {ω | θ * x < |a * ξ u ω|} / P.real {ω | x < |ξ u₀ ω|})
      atTop (𝓝 ((|a| / θ) ^ α)) := by
    have ha := (tendsto_abs_const_mul_tail_div h_ident hα h_rv u a).comp
      (tendsto_id.const_mul_atTop hθ)
    have hmul := ha.mul (h_rv.tendsto_div hθ)
    rw [Real.rpow_neg hθ.le, ← Real.inv_rpow hθ.le,
      ← Real.mul_rpow (abs_nonneg a) (inv_nonneg.mpr hθ.le), ← div_eq_mul_inv] at hmul
    refine hmul.congr' ?_
    filter_upwards [(tendsto_id.const_mul_atTop hθ).eventually h_rv.eventually_pos] with x hgθx
    dsimp only [Function.comp_apply, id_eq] at hgθx ⊢; field_simp [hgθx.ne']
  have h2 : Tendsto (fun x : ℝ ↦ P.real {ω | θ * x < |b * ξ v ω|}) atTop (𝓝 0) := by
    let g : ℝ → ℝ := fun t ↦ P.real {ω | t < |ξ u₀ ω|}
    have hg_meas : Measurable g :=
      (show Antitone g from fun _ _ hst ↦
        measureReal_mono fun _ hω ↦ lt_of_le_of_lt hst hω).measurable
    have hL : Asymptotics.IsSlowlyVarying (fun t ↦ t ^ α * g t) := by
      simpa only [neg_neg] using
        Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp h_rv
    have hg0 : Tendsto g atTop (𝓝 0) :=
      (hL.tendsto_rpow_neg_mul_nhds_zero ((measurable_id.pow_const α).mul hg_meas) hα).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
          rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul])
    rcases eq_or_lt_of_le (abs_nonneg b) with hb0 | hb_pos
    · have hb_eq : b = 0 := abs_eq_zero.mp hb0.symm
      subst hb_eq
      refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      have hempty : {ω : Ω | θ * x < |(0 : ℝ) * ξ v ω|} = ∅ := by
        ext; simp [(mul_pos hθ hx).not_gt]
      dsimp only; rw [hempty, measureReal_empty]
    · refine (hg0.comp (tendsto_id.const_mul_atTop (div_pos hθ hb_pos))).congr fun x ↦ ?_
      have heq_set : {ω : Ω | θ * x < |b * ξ v ω|} = (abs ∘ ξ v) ⁻¹' Ioi ((θ / |b|) * x) := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_Ioi, abs_mul,
          div_mul_eq_mul_div]
        exact (div_lt_iff₀' hb_pos).symm
      rw [heq_set, measureReal_preimage_eq_of_identDistrib
        ((h_ident v).comp continuous_abs.measurable) measurableSet_Ioi]
      rfl
  have hprod := h1.mul h2
  rw [mul_zero] at hprod
  refine hprod.congr fun x ↦ ?_
  have hinter : P.real ({ω | θ * x < |a * ξ u ω|} ∩ {ω | θ * x < |b * ξ v ω|}) =
      P.real {ω | θ * x < |a * ξ u ω|} * P.real {ω | θ * x < |b * ξ v ω|} := by
    change P.real ((fun ω ↦ |a * ξ u ω|) ⁻¹' Ioi (θ * x) ∩
      (fun ω ↦ |b * ξ v ω|) ⁻¹' Ioi (θ * x)) = _
    rw [measureReal_def, measureReal_def, measureReal_def,
      hind_ab.measure_inter_preimage_eq_mul (Ioi (θ * x)) (Ioi (θ * x))
        measurableSet_Ioi measurableSet_Ioi, ENNReal.toReal_mul]
    rfl
  rw [hinter, div_mul_eq_mul_div]

private lemma tendsto_of_rpow_sandwich {q : ℝ → ℝ} {W : ℝ} (α : ℝ)
    (h : ∀ η ∈ Ioo (0 : ℝ) (1 / 4), ∀ δ₀ > 0,
      ∀ᶠ x in atTop, (1 + η) ^ (-α) * W - δ₀ ≤ q x ∧ q x ≤ (1 - η) ^ (-α) * W + δ₀) :
    Tendsto q atTop (𝓝 W) := by
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  have hcm : ContinuousAt (fun η : ℝ ↦ (1 - η) ^ (-α) * W) 0 :=
    ((continuousAt_const.sub continuousAt_id).rpow_const
      (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))).mul continuousAt_const
  have hcp : ContinuousAt (fun η : ℝ ↦ (1 + η) ^ (-α) * W) 0 :=
    ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).mul continuousAt_const
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hcm (ε₀ / 2) (half_pos hε₀)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hcp (ε₀ / 2) (half_pos hε₀)
  let η : ℝ := min (1 / 8) (min (δ₁ / 2) (δ₂ / 2))
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min (half_pos hδ₁) (half_pos hδ₂))
  have hη14 : η < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have ⟨_, hd₁_hi⟩ := abs_lt.mp <| show |(1 - η) ^ (-α) * W - W| < ε₀ / 2 by
    simpa [Real.dist_eq, abs_of_pos hη0] using h1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁))
  have ⟨hd₂_lo, _⟩ := abs_lt.mp <| show |(1 + η) ^ (-α) * W - W| < ε₀ / 2 by
    simpa [Real.dist_eq, abs_of_pos hη0] using h2 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (h η ⟨hη0, hη14⟩ (ε₀ / 2) (half_pos hε₀))
  refine ⟨X₀, fun x hx ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hX₀ x hx
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma exists_two_gt_of_sum_gt {ι : Type*} [DecidableEq ι] {F : Finset ι}
    {f : ι → ℝ} {x η : ℝ} (hF : F.Nonempty) (hx : 0 < x) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hsum : x < ∑ u ∈ F, f u) (hle : ∀ u ∈ F, f u ≤ (1 - η) * x) :
    ∃ u₁ ∈ F, ∃ u₂ ∈ F.erase u₁,
      (η / F.card) * x < f u₁ ∧ (η / F.card) * x < f u₂ := by
  let k : ℝ := F.card
  have hk_pos : 0 < k := Nat.cast_pos.mpr hF.card_pos
  have hex₁ : ∃ u₁ ∈ F, x / k < f u₁ := by
    by_contra hall; push Not at hall
    have hc := Finset.sum_le_card_nsmul F f (x / k) hall
    rw [nsmul_eq_mul, show (F.card : ℝ) * (x / k) = x by dsimp only [k]; field_simp [hk_pos.ne']]
      at hc
    exact hsum.not_ge hc
  obtain ⟨u₁, hu₁F, hu₁_gt⟩ := hex₁
  have hrem : η * x < ∑ u ∈ F.erase u₁, f u := by
    linarith [Finset.add_sum_erase F f hu₁F, hle u₁ hu₁F]
  have hex₂ : ∃ u₂ ∈ F.erase u₁, (η / k) * x < f u₂ := by
    by_contra hall; push Not at hall
    have hcard_le : ((F.erase u₁).card : ℝ) ≤ k := by
      dsimp only [k]; exact_mod_cast Finset.card_erase_le
    have hc := Finset.sum_le_card_nsmul (F.erase u₁) f ((η / k) * x) hall
    rw [nsmul_eq_mul] at hc
    have hb : ((F.erase u₁).card : ℝ) * ((η / k) * x) ≤ η * x := by
      calc ((F.erase u₁).card : ℝ) * ((η / k) * x)
          ≤ k * ((η / k) * x) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = η * x := by field_simp [hk_pos.ne']
    exact hrem.not_ge (hc.trans hb)
  obtain ⟨u₂, hu₂E, hu₂_gt⟩ := hex₂
  refine ⟨u₁, hu₁F, u₂, hu₂E, ?_, hu₂_gt⟩
  calc (η / k) * x ≤ (1 / k) * x :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hη1 hk_pos.le) hx.le
    _ = x / k := one_div_mul_eq_div k x
    _ < f u₁ := hu₁_gt

private lemma measureReal_single_jump_lower {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Finset ι} {A B : ι → Set Ω} {S : Set Ω}
    (hA_meas : ∀ u ∈ F, MeasurableSet (A u)) (hB_meas : ∀ u ∈ F, MeasurableSet (B u))
    (hAB : ∀ u ∈ F, A u ⊆ B u)
    (hsub_S : ∀ u ∈ F, A u \ (⋃ v ∈ F.erase u, B v) ⊆ S) :
    (∑ u ∈ F, P.real (A u)) -
      (∑ u₁ ∈ F, ∑ u₂ ∈ F.erase u₁, P.real (B u₁ ∩ B u₂)) ≤ P.real S := by
  let E : ι → Set Ω := fun u ↦ A u \ (⋃ v ∈ F.erase u, B v)
  have hE_meas : ∀ u ∈ F, MeasurableSet (E u) := fun u hu ↦
    (hA_meas u hu).diff (Finset.measurableSet_biUnion _ fun v hv ↦
      hB_meas v (Finset.mem_of_mem_erase hv))
  have hE_disj : Set.PairwiseDisjoint (F : Set ι) E := fun u₁ _ u₂ hu₂ huv ↦
    Set.disjoint_left.mpr fun _ hω₁ hω₂ ↦
      hω₁.2 (mem_biUnion (Finset.mem_erase.mpr ⟨huv.symm, hu₂⟩) (hAB u₂ hu₂ hω₂.1))
  have hsum_E : ∑ u ∈ F, P.real (E u) ≤ P.real S := by
    rw [← measureReal_biUnion_finset hE_disj hE_meas]
    exact measureReal_mono (μ := P) (iUnion₂_subset hsub_S)
  have hA_le : ∀ u ∈ F, P.real (A u) ≤ P.real (E u) + ∑ v ∈ F.erase u, P.real (B u ∩ B v) :=
    fun u hu ↦ by
      have hcov : A u ⊆ E u ∪ ⋃ v ∈ F.erase u, (B u ∩ B v) := fun ω hω ↦ by
        by_cases hmem : ω ∈ ⋃ v ∈ F.erase u, B v
        · obtain ⟨v, hv, hBv⟩ := Set.mem_iUnion₂.mp hmem
          exact Or.inr (mem_biUnion hv ⟨hAB u hu hω, hBv⟩)
        · exact Or.inl ⟨hω, hmem⟩
      exact ((measureReal_mono (μ := P) hcov).trans (measureReal_union_le _ _)).trans
        (add_le_add le_rfl (measureReal_biUnion_finset_le (F.erase u) _))
  linarith [Finset.sum_le_sum hA_le, Finset.sum_add_distrib (s := F)
    (f := fun u ↦ P.real (E u)) (g := fun u ↦ ∑ v ∈ F.erase u, P.real (B u ∩ B v))]

/-- Finite-sum single-big-jump limit for measurable subadditive functionals `Φ`. -/
private lemma tendsto_finsetLinear_op_tail_div {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ' : ι → Ω → ℝ} {u₀ : ι} (hmeas' : ∀ u, Measurable (ξ' u))
    (hindep' : iIndepFun ξ' P) (hident' : ∀ u, IdentDistrib (ξ' u) (ξ' u₀) P P)
    {α : ℝ} (hα : 0 < α)
    (h_rv' : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ' u₀ ω|}) (-α))
    {ψ w : ι → ℝ} {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ) (hΦ0 : Φ 0 = 0)
    (hΦ_le_abs : ∀ z, Φ z ≤ |z|)
    (hΦ_add : ∀ a b, Φ (a + b) ≤ Φ a + Φ b)
    (hΦ_rev : ∀ a b, Φ a - |b| ≤ Φ (a + b))
    (h_single : ∀ u,
      Tendsto (fun x : ℝ ↦ P.real {ω | x < Φ (ψ u * ξ' u ω)} / P.real {ω | x < |ξ' u₀ ω|})
        atTop (𝓝 (w u)))
    (F : Finset ι) :
    Tendsto
      (fun x : ℝ ↦ P.real {ω | x < Φ (∑ u ∈ F, ψ u * ξ' u ω)} / P.real {ω | x < |ξ' u₀ ω|})
      atTop (𝓝 (∑ u ∈ F, w u)) := by
  classical
  let g : ℝ → ℝ := fun t ↦ P.real {ω | t < |ξ' u₀ ω|}
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · simp only [Finset.sum_empty, hΦ0]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hempty : {_ω : Ω | x < (0 : ℝ)} = ∅ := by simp [hx.not_gt]
    dsimp only; rw [hempty, measureReal_empty, zero_div]
  let WF : ℝ := ∑ u ∈ F, w u
  let k : ℝ := F.card
  have hk_pos : 0 < k := Nat.cast_pos.mpr hF_ne.card_pos
  have hk1 : 1 ≤ k := by dsimp only [k]; exact_mod_cast Nat.succ_le_of_lt hF_ne.card_pos
  refine tendsto_of_rpow_sandwich α fun η ⟨hη0, hη14⟩ δ₀ hδ₀ ↦ ?_
  -- Step 1: Scaled single-term sums and pairwise large-jump probabilities
  have h_sum_lim : ∀ c > 0, Tendsto
      (fun x : ℝ ↦ (∑ u ∈ F, P.real {ω | c * x < Φ (ψ u * ξ' u ω)}) / g x)
      atTop (𝓝 (c ^ (-α) * WF)) := fun c hc ↦ by
    have hs : Tendsto (fun x : ℝ ↦ ∑ u ∈ F, P.real {ω | c * x < Φ (ψ u * ξ' u ω)} / g x)
        atTop (𝓝 (∑ u ∈ F, c ^ (-α) * w u)) :=
      tendsto_finsetSum F fun u _ ↦ by
        refine ((h_rv'.tendsto_div hc).mul
          ((h_single u).comp (tendsto_id.const_mul_atTop hc))).congr' ?_
        filter_upwards [(tendsto_id.const_mul_atTop hc).eventually h_rv'.eventually_pos]
          with x hgcx
        dsimp only [Function.comp_apply, id_eq, g] at hgcx ⊢; field_simp [hgcx.ne']
    rw [← Finset.mul_sum] at hs
    exact hs.congr fun _ ↦ (Finset.sum_div _ _ _).symm
  have h_pair_lim : Tendsto
      (fun x : ℝ ↦ (∑ u₁ ∈ F, ∑ u₂ ∈ F.erase u₁,
        P.real ({ω | (η / k) * x < |ψ u₁ * ξ' u₁ ω|} ∩
          {ω | (η / k) * x < |ψ u₂ * ξ' u₂ ω|})) / g x)
      atTop (𝓝 0) := by
    have hd : Tendsto
        (fun x : ℝ ↦ ∑ u₁ ∈ F, ∑ u₂ ∈ F.erase u₁,
          P.real ({ω | (η / k) * x < |ψ u₁ * ξ' u₁ ω|} ∩
            {ω | (η / k) * x < |ψ u₂ * ξ' u₂ ω|}) / g x)
        atTop (𝓝 (∑ _u₁ ∈ F, ∑ _u₂ ∈ F.erase _u₁, (0 : ℝ))) :=
      tendsto_finsetSum F fun u₁ _ ↦ tendsto_finsetSum (F.erase u₁) fun u₂ hu₂ ↦
        tendsto_inter_abs_mul_tail_div_zero hindep' hident' hα h_rv'
          (Finset.ne_of_mem_erase hu₂).symm (ψ u₁) (ψ u₂) (div_pos hη0 hk_pos)
    simp only [Finset.sum_const_zero] at hd
    exact hd.congr fun _ ↦ by simp_rw [← Finset.sum_div]
  have hΦ_sum_le : ∀ (s : Finset ι) (ω : Ω), Φ (∑ u ∈ s, ψ u * ξ' u ω) ≤
      ∑ u ∈ s, Φ (ψ u * ξ' u ω) := fun s ω ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [hΦ0]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (hΦ_add _ _).trans (add_le_add le_rfl ih)
  -- Step 2: Inclusion-exclusion sandwich for the finite sum at thresholds `(1 ± η) x`
  filter_upwards [eventually_gt_atTop (0 : ℝ), h_rv'.eventually_pos,
    (h_sum_lim (1 - η) (by linarith)).eventually
      (gt_mem_nhds (by linarith : (1 - η) ^ (-α) * WF < (1 - η) ^ (-α) * WF + δ₀ / 2)),
    (h_sum_lim (1 + η) (by linarith)).eventually
      (lt_mem_nhds (by linarith : (1 + η) ^ (-α) * WF - δ₀ / 2 < (1 + η) ^ (-α) * WF)),
    h_pair_lim.eventually (gt_mem_nhds (half_pos hδ₀))]
    with x hx0 hgx hup_s hlo_s hpair_s
  have hsub_up : {ω | x < Φ (∑ u ∈ F, ψ u * ξ' u ω)} ⊆
      (⋃ u ∈ F, {ω | (1 - η) * x < Φ (ψ u * ξ' u ω)}) ∪
        (⋃ u₁ ∈ F, ⋃ u₂ ∈ F.erase u₁,
          {ω | (η / k) * x < |ψ u₁ * ξ' u₁ ω|} ∩ {ω | (η / k) * x < |ψ u₂ * ξ' u₂ ω|}) := by
    intro ω (hω : x < Φ (∑ u ∈ F, ψ u * ξ' u ω))
    by_cases h1 : ∃ u ∈ F, (1 - η) * x < Φ (ψ u * ξ' u ω)
    · obtain ⟨u, hu, hlt⟩ := h1
      exact Or.inl (mem_biUnion hu hlt)
    · push Not at h1
      obtain ⟨u₁, hu₁, u₂, hu₂, hgt₁, hgt₂⟩ := exists_two_gt_of_sum_gt hF_ne hx0 hη0
        (by linarith) (hω.trans_le (hΦ_sum_le F ω)) h1
      exact Or.inr (mem_biUnion hu₁ (mem_biUnion hu₂
        ⟨hgt₁.trans_le (hΦ_le_abs _), hgt₂.trans_le (hΦ_le_abs _)⟩))
  have hP_up : P.real {ω | x < Φ (∑ u ∈ F, ψ u * ξ' u ω)} ≤
      (∑ u ∈ F, P.real {ω | (1 - η) * x < Φ (ψ u * ξ' u ω)}) +
        ∑ u₁ ∈ F, ∑ u₂ ∈ F.erase u₁,
          P.real ({ω | (η / k) * x < |ψ u₁ * ξ' u₁ ω|} ∩
            {ω | (η / k) * x < |ψ u₂ * ξ' u₂ ω|}) :=
    ((measureReal_mono (μ := P) hsub_up).trans (measureReal_union_le _ _)).trans
      (add_le_add (measureReal_biUnion_finset_le F _)
        ((measureReal_biUnion_finset_le F _).trans
          (Finset.sum_le_sum fun u₁ _ ↦ measureReal_biUnion_finset_le (F.erase u₁) _)))
  have hP_lo : (∑ u ∈ F, P.real {ω | (1 + η) * x < Φ (ψ u * ξ' u ω)}) -
      (∑ u₁ ∈ F, ∑ u₂ ∈ F.erase u₁,
        P.real ({ω | (η / k) * x < |ψ u₁ * ξ' u₁ ω|} ∩
          {ω | (η / k) * x < |ψ u₂ * ξ' u₂ ω|})) ≤
      P.real {ω | x < Φ (∑ u ∈ F, ψ u * ξ' u ω)} := by
    refine measureReal_single_jump_lower
      (fun u _ ↦ measurableSet_lt measurable_const
        (hΦ_meas.comp (measurable_const.mul (hmeas' u))))
      (fun u _ ↦ measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_const.mul (hmeas' u))))
      (fun u _ _ (hω : (1 + η) * x < Φ _) ↦ ?_)
      (fun u huF ω ⟨(hbig : (1 + η) * x < Φ _), hsmall⟩ ↦ ?_)
    · have hle_c : η / k ≤ 1 + η := (div_le_self hη0.le hk1).trans (by linarith)
      exact ((mul_le_mul_of_nonneg_right hle_c hx0.le).trans_lt hω).trans_le (hΦ_le_abs _)
    · simp only [Set.mem_ofPred_eq]
      have hsmall' : ∀ v ∈ F.erase u, |ψ v * ξ' v ω| ≤ (η / k) * x := fun v hv ↦
        not_lt.mp fun hgt ↦ hsmall (mem_biUnion hv hgt)
      have hrem_le : |∑ v ∈ F.erase u, ψ v * ξ' v ω| ≤ η * x := by
        have hcard_le : ((F.erase u).card : ℝ) ≤ k := by
          dsimp only [k]; exact_mod_cast Finset.card_erase_le
        calc |∑ v ∈ F.erase u, ψ v * ξ' v ω|
            ≤ ∑ v ∈ F.erase u, |ψ v * ξ' v ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ((F.erase u).card : ℝ) * ((η / k) * x) := by
              simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hsmall'
          _ ≤ k * ((η / k) * x) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = η * x := by field_simp [hk_pos.ne']
      have hsplit := (Finset.add_sum_erase F (fun v ↦ ψ v * ξ' v ω) huF).symm
      have hrev := hΦ_rev (ψ u * ξ' u ω) (∑ v ∈ F.erase u, ψ v * ξ' v ω)
      linarith [hsplit ▸ hrev]
  have hdiv_up := div_le_div_of_nonneg_right hP_up hgx.le
  have hdiv_lo := div_le_div_of_nonneg_right hP_lo hgx.le
  rw [add_div] at hdiv_up; rw [sub_div] at hdiv_lo
  exact ⟨by linarith, by linarith⟩

/-- Unified single-big-jump limit engine for subadditive functionals $\Phi : \mathbb{R} \to
\mathbb{R}$ (instantiated below at $\Phi(y) = |y|$ and $\Phi(y) = y$). -/
private lemma tendsto_infiniteLinear_op_tail_div {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α : ℝ} (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {ψ w : ι → ℝ}
    (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ))
    (hw_sum : Summable w)
    {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ) (hΦ0 : Φ 0 = 0)
    (hΦ_le_abs : ∀ z, Φ z ≤ |z|)
    (hΦ_add : ∀ a b, Φ (a + b) ≤ Φ a + Φ b)
    (hΦ_rev : ∀ a b, Φ a - |b| ≤ Φ (a + b))
    (h_single : ∀ {ξ' : ι → Ω → ℝ}, (∀ u, IdentDistrib (ξ' u) (ξ u₀) P P) → ∀ u,
      Tendsto (fun x : ℝ ↦ P.real {ω | x < Φ (ψ u * ξ' u ω)} / P.real {ω | x < |ξ u₀ ω|})
        atTop (𝓝 (w u))) :
    Tendsto
      (fun x : ℝ ↦ P.real {ω | x < Φ (∑' u : ι, ψ u * ξ u ω)} / P.real {ω | x < |ξ u₀ ω|})
      atTop (𝓝 (∑' u : ι, w u)) := by
  classical
  -- Step 1: Pass to measurable versions `ξ'` and invoke finite-sum asymptotics
  obtain ⟨ξ', hmeas', hindep', hident', hid₀', hae'⟩ := exists_measurable_iid_ae_eq h_indep h_ident
  let g : ℝ → ℝ := fun t ↦ P.real {ω | t < |ξ u₀ ω|}
  have hg_eq' : ∀ t : ℝ, P.real {ω | t < |ξ' u₀ ω|} = g t := fun _ ↦
    measureReal_preimage_eq_of_identDistrib (hid₀'.comp continuous_abs.measurable) measurableSet_Ioi
  have h_rv' : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ' u₀ ω|}) (-α) := by
    simpa only [hg_eq'] using h_rv
  have hae_sum : ∀ᵐ ω ∂P, Summable (fun u ↦ |ψ u * ξ' u ω|) :=
    ae_summable_mul_of_regularlyVarying hident' h_rv' hψ
  obtain ⟨δ, hδ0, hδα, hδ1, hψδ⟩ := hψ
  have hα : 0 < α := hδ0.trans hδα
  have h_finset : ∀ F : Finset ι, Tendsto
      (fun x : ℝ ↦ P.real {ω | x < Φ (∑ u ∈ F, ψ u * ξ' u ω)} / g x)
      atTop (𝓝 (∑ u ∈ F, w u)) := fun F ↦ by
    have hlim := tendsto_finsetLinear_op_tail_div hmeas' hindep' hident' hα h_rv' hΦ_meas hΦ0
      hΦ_le_abs hΦ_add hΦ_rev
      (fun u ↦ (h_single (fun v ↦ (hident' v).trans hid₀') u).congr fun x ↦ by
        rw [hg_eq']) F
    simpa only [hg_eq'] using hlim
  -- Step 2: Infinite-series sandwich via finite truncation and Chernoff-Potter remainder
  let W : ℝ := ∑' u : ι, w u
  refine tendsto_of_rpow_sandwich α fun η ⟨hη0, hη14⟩ δ₀ hδ₀ ↦ ?_
  have hrem_lim := tendsto_limsup_tail_tsum_div_nhds_zero hindep' hident' h_rv'
    ⟨δ, hδ0, hδα, hδ1, hψδ⟩ hη0
  obtain ⟨F, hFm, hFp, hFrem⟩ :=
    (((hw_sum.hasSum.const_mul ((1 - η) ^ (-α))).eventually (gt_mem_nhds
        (by linarith : (1 - η) ^ (-α) * W < (1 - η) ^ (-α) * W + δ₀ / 3))).and <|
      ((hw_sum.hasSum.const_mul ((1 + η) ^ (-α))).eventually (lt_mem_nhds
        (by linarith : (1 + η) ^ (-α) * W - δ₀ / 3 < (1 + η) ^ (-α) * W))).and <|
      (hrem_lim.eventually (gt_mem_nhds (show 0 < δ₀ / 6 by positivity)))).exists
  let ψF : ι → ℝ := fun u ↦ if u ∈ F then 0 else ψ u
  have hψFδ : Summable (fun u ↦ |ψF u| ^ δ) :=
    hψδ.of_norm_bounded fun u ↦ by
      dsimp only [ψF]; split_ifs
      · simp [Real.zero_rpow hδ0.ne', Real.rpow_nonneg (abs_nonneg (ψ u)) δ]
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) δ)]
  have hsub_tsum : ∀ ω : Ω,
      (∑' u : {u : ι // u ∉ F}, |ψ u * ξ' u ω|) = ∑' u : ι, |ψF u * ξ' u ω| := fun ω ↦ by
    change (∑' u : ((F : Set ι)ᶜ : Set ι), |ψ u * ξ' u ω|) = _
    rw [tsum_subtype (s := (F : Set ι)ᶜ) (f := fun u ↦ |ψ u * ξ' u ω|)]
    congr 1; ext u; dsimp only [ψF]; by_cases hu : u ∈ F <;> simp [hu]
  have hbdd_rem : IsBoundedUnder (· ≤ ·) atTop
      (fun x : ℝ ↦ P.real {ω | η * x < ∑' u : {u : ι // u ∉ F}, |ψ u * ξ' u ω|} /
        P.real {ω | x < |ξ' u₀ ω|}) := by
    simp_rw [hsub_tsum]
    exact isBoundedUnder_abs_tsum_tail_div hindep' hident' h_rv' ⟨δ, hδ0, hδα, hδ1, hψFδ⟩ hη0
  have hev_rem : ∀ᶠ x in atTop,
      P.real {ω | η * x < ∑' u : ι, if u ∈ F then 0 else |ψ u * ξ' u ω|} / g x < δ₀ / 3 := by
    have hlt : limsup
        (fun x : ℝ ↦ P.real {ω | η * x < ∑' u : {u : ι // u ∉ F}, |ψ u * ξ' u ω|} /
          P.real {ω | x < |ξ' u₀ ω|}) atTop < δ₀ / 3 := by linarith
    refine (eventually_lt_of_limsup_lt hlt hbdd_rem).mono fun x hx ↦ ?_
    have heq_r : ∀ ω : Ω,
        (∑' u : ι, if u ∈ F then 0 else |ψ u * ξ' u ω|) =
          ∑' u : {u : ι // u ∉ F}, |ψ u * ξ' u ω| := fun ω ↦ by
      rw [hsub_tsum]; congr 1; ext u; dsimp only [ψF]; split_ifs <;> simp
    simpa only [heq_r, hg_eq'] using hx
  have hfin_scaled : ∀ c > 0, Tendsto
      (fun x : ℝ ↦ P.real {ω | c * x < Φ (∑ u ∈ F, ψ u * ξ' u ω)} / g x)
      atTop (𝓝 (c ^ (-α) * ∑ u ∈ F, w u)) := fun c hc ↦
    ((h_rv.tendsto_div hc).mul ((h_finset F).comp (tendsto_id.const_mul_atTop hc))).congr'
      (((tendsto_id.const_mul_atTop hc).eventually h_rv.eventually_pos).mono fun x hgcx ↦ by
        dsimp only [Function.comp_apply, id_eq, g] at hgcx ⊢; field_simp [hgcx.ne'])
  filter_upwards [eventually_gt_atTop (0 : ℝ), h_rv.eventually_pos, hev_rem,
    (hfin_scaled (1 - η) (by linarith)).eventually (gt_mem_nhds
      (by linarith : (1 - η) ^ (-α) * ∑ u ∈ F, w u < (1 - η) ^ (-α) * ∑ u ∈ F, w u + δ₀ / 3)),
    (hfin_scaled (1 + η) (by linarith)).eventually (lt_mem_nhds
      (by linarith : (1 + η) ^ (-α) * ∑ u ∈ F, w u - δ₀ / 3 < (1 + η) ^ (-α) * ∑ u ∈ F, w u))]
    with x _ hgx hrem_x hup_F hlo_F
  rw [measureReal_congr_ae_eq (hae'.mono fun ω hω ↦
    show ω ∈ {ω | x < Φ (∑' u : ι, ψ u * ξ u ω)} ↔
        ω ∈ {ω | x < Φ (∑' u : ι, ψ u * ξ' u ω)} by
      simp only [Set.mem_ofPred_eq, hω])]
  let ZF : Ω → ℝ := fun ω ↦ ∑ u ∈ F, ψ u * ξ' u ω
  let RF : Ω → ℝ := fun ω ↦ ∑' u : ι, if u ∈ F then 0 else |ψ u * ξ' u ω|
  have h_ae_decomp : ∀ᵐ ω ∂P,
      Φ (∑' u : ι, ψ u * ξ' u ω) ≤ Φ (ZF ω) + RF ω ∧
        Φ (ZF ω) ≤ Φ (∑' u : ι, ψ u * ξ' u ω) + RF ω := by
    refine hae_sum.mono fun ω hω ↦ ?_
    have hsplit := tsum_eq_finset_sum_add_compl hω.of_abs F
    have hrem_abs_sum : Summable (fun u : ι ↦ |if u ∈ F then 0 else ψ u * ξ' u ω|) :=
      hω.of_norm_bounded fun u ↦ by
        split_ifs
        · rw [abs_zero, norm_zero]; exact abs_nonneg _
        · simp [Real.norm_eq_abs]
    have hrem_le : |∑' u : ι, if u ∈ F then 0 else ψ u * ξ' u ω| ≤ RF ω := by
      calc |∑' u : ι, if u ∈ F then 0 else ψ u * ξ' u ω|
          = ‖∑' u : ι, if u ∈ F then 0 else ψ u * ξ' u ω‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' u : ι, ‖if u ∈ F then 0 else ψ u * ξ' u ω‖ := norm_tsum_le_tsum_norm hrem_abs_sum
        _ = RF ω := by dsimp only [RF]; congr 1; ext u; split_ifs <;> simp
    refine ⟨?_, ?_⟩
    · calc Φ (∑' u : ι, ψ u * ξ' u ω)
          ≤ Φ (ZF ω) + Φ (∑' u : ι, if u ∈ F then 0 else ψ u * ξ' u ω) :=
            hsplit ▸ hΦ_add (ZF ω) _
        _ ≤ Φ (ZF ω) + RF ω := add_le_add le_rfl ((hΦ_le_abs _).trans hrem_le)
    · have hrev := hΦ_rev (ZF ω) (∑' u : ι, if u ∈ F then 0 else ψ u * ξ' u ω)
      rw [← hsplit] at hrev
      linarith
  have hP_up : P.real {ω | x < Φ (∑' u : ι, ψ u * ξ' u ω)} ≤
      P.real {ω | (1 - η) * x < Φ (ZF ω)} + P.real {ω | η * x < RF ω} := by
    rw [measureReal_congr_ae_eq
      (t := {ω | x < Φ (∑' u : ι, ψ u * ξ' u ω) ∧ Φ (∑' u : ι, ψ u * ξ' u ω) ≤ Φ (ZF ω) + RF ω})
      (h_ae_decomp.mono fun _ h ↦ ⟨fun hx ↦ ⟨hx, h.1⟩, fun hx ↦ hx.1⟩)]
    calc P.real {ω | x < Φ (∑' u : ι, ψ u * ξ' u ω) ∧
            Φ (∑' u : ι, ψ u * ξ' u ω) ≤ Φ (ZF ω) + RF ω}
        ≤ P.real ({ω | (1 - η) * x < Φ (ZF ω)} ∪ {ω | η * x < RF ω}) :=
          measureReal_mono fun ω ⟨hx, hle⟩ ↦ by
            by_cases hr : η * x < RF ω; · exact Or.inr hr
            · exact Or.inl (show (1 - η) * x < Φ (ZF ω) by linarith)
      _ ≤ P.real {ω | (1 - η) * x < Φ (ZF ω)} + P.real {ω | η * x < RF ω} :=
          measureReal_union_le _ _
  have hP_lo : P.real {ω | (1 + η) * x < Φ (ZF ω)} ≤
      P.real {ω | x < Φ (∑' u : ι, ψ u * ξ' u ω)} + P.real {ω | η * x < RF ω} := by
    rw [measureReal_congr_ae_eq
      (t := {ω | (1 + η) * x < Φ (ZF ω) ∧ Φ (ZF ω) ≤ Φ (∑' u : ι, ψ u * ξ' u ω) + RF ω})
      (h_ae_decomp.mono fun _ h ↦ ⟨fun hx ↦ ⟨hx, h.2⟩, fun hx ↦ hx.1⟩)]
    calc P.real {ω | (1 + η) * x < Φ (ZF ω) ∧ Φ (ZF ω) ≤ Φ (∑' u : ι, ψ u * ξ' u ω) + RF ω}
        ≤ P.real ({ω | x < Φ (∑' u : ι, ψ u * ξ' u ω)} ∪ {ω | η * x < RF ω}) :=
          measureReal_mono fun ω ⟨hx, hle⟩ ↦ by
            by_cases hr : η * x < RF ω; · exact Or.inr hr
            · exact Or.inl (show x < Φ (∑' u : ι, ψ u * ξ' u ω) by linarith)
      _ ≤ P.real {ω | x < Φ (∑' u : ι, ψ u * ξ' u ω)} + P.real {ω | η * x < RF ω} :=
          measureReal_union_le _ _
  have hdiv_up := div_le_div_of_nonneg_right hP_up hgx.le
  have hdiv_lo := div_le_div_of_nonneg_right hP_lo hgx.le
  rw [add_div] at hdiv_up hdiv_lo
  exact ⟨by linarith, by linarith⟩

/-- Two-sided tail asymptotics of a countable infinite linear series
$Z = \sum_{u \in \iota} \psi_u \xi_u$: when $(\xi_u)_{u \in \iota}$ are mutually independent and
identically distributed with regularly varying two-sided tail of index $-\alpha < 0$ (even without
tail balance) and $\sum_{u \in \iota} |\psi_u|^\delta < \infty$ for some
$\delta \in (0, \alpha) \cap (0, 1]$, the ratio
$\mathbb{P}(|\sum_{u \in \iota} \psi_u \xi_u| > x) / \mathbb{P}(|\xi_{u_0}| > x)$ converges to
$\sum_{u \in \iota} |\psi_u|^\alpha$. -/
theorem tendsto_infiniteLinear_abs_tail_div {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α : ℝ} (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {ψ : ι → ℝ}
    (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ)) :
    Tendsto
      (fun x : ℝ ↦ P.real {ω | x < |∑' u : ι, ψ u * ξ u ω|} / P.real {ω | x < |ξ u₀ ω|})
      atTop (𝓝 (∑' u : ι, |ψ u| ^ α)) := by
  obtain ⟨δ, hδ0, hδα, hδ1, hψδ⟩ := hψ
  exact tendsto_infiniteLinear_op_tail_div h_indep h_ident h_rv ⟨δ, hδ0, hδα, hδ1, hψδ⟩
    (summable_abs_rpow_of_le hδ0 hδα.le hψδ) continuous_abs.measurable abs_zero
    (fun _ ↦ le_rfl) abs_add_le
    (fun a b ↦ by simpa only [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub a (-b))
    fun hid' u ↦ tendsto_abs_const_mul_tail_div hid' (hδ0.trans hδα) h_rv u (ψ u)

/-- Right-tail asymptotics of a countable infinite linear series
$Z = \sum_{u \in \iota} \psi_u \xi_u$ under i.i.d. regularly varying innovations of index
$-\alpha < 0$ with upper tail-balance parameter $p \in [0, 1]$. -/
theorem tendsto_infiniteLinear_right_tail_div {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α p : ℝ} (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    (h_pos : Tendsto
      (fun t : ℝ ↦ P.real {ω | t < ξ u₀ ω} / P.real {ω | t < |ξ u₀ ω|}) atTop (𝓝 p))
    {ψ : ι → ℝ}
    (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ)) :
    Tendsto
      (fun x : ℝ ↦ P.real {ω | x < ∑' u : ι, ψ u * ξ u ω} / P.real {ω | x < |ξ u₀ ω|})
      atTop (𝓝 (∑' u : ι, (p * (max (ψ u) 0) ^ α + (1 - p) * (max (-ψ u) 0) ^ α))) := by
  obtain ⟨⟨hp0, hp1⟩, _⟩ :=
    tendsto_lt_neg_div_abs_of_tendsto_gt (h_ident u₀).aemeasurable_snd h_rv h_pos
  obtain ⟨δ, hδ0, hδα, hδ1, hψδ⟩ := hψ
  have hα : 0 < α := hδ0.trans hδα
  have hw_sum : Summable (fun u ↦ p * (max (ψ u) 0) ^ α + (1 - p) * (max (-ψ u) 0) ^ α) := by
    refine (summable_abs_rpow_of_le hδ0 hδα.le hψδ).of_norm_bounded fun u ↦ ?_
    have hnn : 0 ≤ p * (max (ψ u) 0) ^ α + (1 - p) * (max (-ψ u) 0) ^ α := add_nonneg
      (mul_nonneg hp0 (Real.rpow_nonneg (le_max_right _ _) α))
      (mul_nonneg (sub_nonneg.mpr hp1) (Real.rpow_nonneg (le_max_right _ _) α))
    rw [Real.norm_of_nonneg hnn, ← max_pos_add_max_neg_rpow (ψ u) hα]
    linarith [mul_le_mul_of_nonneg_right hp1 (Real.rpow_nonneg (le_max_right (ψ u) 0) α),
      mul_le_mul_of_nonneg_right (show 1 - p ≤ 1 by linarith)
        (Real.rpow_nonneg (le_max_right (-ψ u) 0) α)]
  exact tendsto_infiniteLinear_op_tail_div (Φ := id) h_indep h_ident h_rv ⟨δ, hδ0, hδα, hδ1, hψδ⟩
    hw_sum measurable_id rfl le_abs_self (fun _ _ ↦ le_rfl)
    (fun a b ↦ by dsimp only [id_eq]; linarith [neg_le_abs b])
    fun hid' u ↦ tendsto_const_mul_right_tail_div hid' hα h_rv h_pos u (ψ u)

/-- Left-tail asymptotics of a countable infinite linear series
$Z = \sum_{u \in \iota} \psi_u \xi_u$ under i.i.d. regularly varying innovations with upper
tail-balance parameter $p \in [0, 1]$. -/
theorem tendsto_infiniteLinear_left_tail_div {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α p : ℝ} (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    (h_pos : Tendsto
      (fun t : ℝ ↦ P.real {ω | t < ξ u₀ ω} / P.real {ω | t < |ξ u₀ ω|}) atTop (𝓝 p))
    {ψ : ι → ℝ}
    (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ)) :
    Tendsto
      (fun x : ℝ ↦ P.real {ω | (∑' u : ι, ψ u * ξ u ω) < -x} / P.real {ω | x < |ξ u₀ ω|})
      atTop (𝓝 (∑' u : ι, ((1 - p) * (max (ψ u) 0) ^ α + p * (max (-ψ u) 0) ^ α))) := by
  have hψ_neg : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |-ψ u| ^ δ) := by
    obtain ⟨δ, h1, h2, h3, h4⟩ := hψ
    exact ⟨δ, h1, h2, h3, by simpa only [abs_neg] using h4⟩
  have hlim := tendsto_infiniteLinear_right_tail_div h_indep h_ident h_rv h_pos hψ_neg
  have hrhs : (∑' u : ι, (p * (max (-ψ u) 0) ^ α + (1 - p) * (max (- -ψ u) 0) ^ α)) =
      ∑' u : ι, ((1 - p) * (max (ψ u) 0) ^ α + p * (max (-ψ u) 0) ^ α) := by
    congr 1; ext u; rw [neg_neg]; ring
  rw [hrhs] at hlim
  refine hlim.congr fun x ↦ ?_
  congr 2; ext ω
  simp only [Set.mem_ofPred_eq, neg_mul, tsum_neg]
  exact lt_neg

/-- Joint right-tail, left-tail, and two-sided tail asymptotics for countable infinite moving
averages $Z = \sum_{u \in \iota} \psi_u \xi_u$ with i.i.d. regularly varying innovations
(Embrechts–Kluppelberg–Mikosch, 1997; Mikosch–Samorodnitsky, 2000). -/
theorem tendsto_infiniteLinear_tail_div {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α p : ℝ} (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    (h_pos : Tendsto
      (fun t : ℝ ↦ P.real {ω | t < ξ u₀ ω} / P.real {ω | t < |ξ u₀ ω|}) atTop (𝓝 p))
    {ψ : ι → ℝ}
    (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ)) :
    Tendsto
        (fun x : ℝ ↦ P.real {ω | x < ∑' u : ι, ψ u * ξ u ω} / P.real {ω | x < |ξ u₀ ω|})
        atTop (𝓝 (∑' u : ι, (p * (max (ψ u) 0) ^ α + (1 - p) * (max (-ψ u) 0) ^ α))) ∧
      Tendsto
        (fun x : ℝ ↦ P.real {ω | (∑' u : ι, ψ u * ξ u ω) < -x} / P.real {ω | x < |ξ u₀ ω|})
        atTop (𝓝 (∑' u : ι, ((1 - p) * (max (ψ u) 0) ^ α + p * (max (-ψ u) 0) ^ α))) ∧
      Tendsto
        (fun x : ℝ ↦ P.real {ω | x < |∑' u : ι, ψ u * ξ u ω|} / P.real {ω | x < |ξ u₀ ω|})
        atTop (𝓝 (∑' u : ι, |ψ u| ^ α)) :=
  ⟨tendsto_infiniteLinear_right_tail_div h_indep h_ident h_rv h_pos hψ,
    tendsto_infiniteLinear_left_tail_div h_indep h_ident h_rv h_pos hψ,
    tendsto_infiniteLinear_abs_tail_div h_indep h_ident h_rv hψ⟩

/-- Regular-variation inheritance: when at least one weight $\psi_u$ is nonzero, the two-sided tail
$x \mapsto \mathbb{P}(|\sum_{u \in \iota} \psi_u \xi_u| > x)$ is itself regularly varying of index
$-\alpha$. -/
theorem isRegularlyVarying_abs_tsum_of_regularlyVarying {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α : ℝ} (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {ψ : ι → ℝ} (h_ne : ∃ u, ψ u ≠ 0)
    (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ)) :
    Asymptotics.IsRegularlyVarying
      (fun x : ℝ ↦ P.real {ω | x < |∑' u : ι, ψ u * ξ u ω|}) (-α) := by
  have hlim := tendsto_infiniteLinear_abs_tail_div h_indep h_ident h_rv hψ
  obtain ⟨u₁, hu₁⟩ := h_ne
  obtain ⟨δ, hδ0, hδα, _, hψδ⟩ := hψ
  have hψα : Summable (fun u ↦ |ψ u| ^ α) := summable_abs_rpow_of_le hδ0 hδα.le hψδ
  have hc_pos : 0 < ∑' u : ι, |ψ u| ^ α :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hu₁) α)
      (hψα.le_tsum u₁ fun u _ ↦ Real.rpow_nonneg (abs_nonneg (ψ u)) α)
  have hL := Asymptotics.IsSlowlyVarying.of_tendsto_nhds hc_pos hlim
  have hrv_mul := h_rv.mul hL.isRegularlyVarying
  rw [add_zero] at hrv_mul
  exact hrv_mul.congr (h_rv.eventually_ne_zero.mono fun _ hx ↦ mul_div_cancel₀ _ hx)

end SingleBigJumpAsymptotics

/-! ### 2. Concrete Realization: Geometric Moving Average of i.i.d. Pareto Innovations -/

section ParetoGeometricWitness

/-- Explicit infinite-series realization on $\Omega = (\mathbb{N} \to \mathbb{R})$ under the
product probability measure $P = \bigotimes_{n \in \mathbb{N}} \mathrm{Pareto}(1, \alpha)$
($\alpha > 0$) with geometric weights $\psi_n = 2^{-n}$: the series
$\sum_{n=0}^\infty 2^{-n} \omega_n$ converges absolutely $P$-almost surely and satisfies
$\lim_{x \to +\infty} x^\alpha \, P\{\omega : \sum_{n=0}^\infty 2^{-n} \omega_n > x\} =
(1 - 2^{-\alpha})^{-1}$. -/
theorem tendsto_pareto_geometric_movingAverage_tail {α : ℝ} (hα : 0 < α) :
    let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
      isProbabilityMeasure_paretoMeasure zero_lt_one hα
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ paretoMeasure 1 α)
    (∀ᵐ ω ∂P, Summable (fun n : ℕ ↦ |(1 / 2 : ℝ) ^ n * ω n|)) ∧
      Tendsto
        (fun x : ℝ ↦ x ^ α * P.real {ω : ℕ → ℝ | x < ∑' n : ℕ, (1 / 2 : ℝ) ^ n * ω n})
        atTop (𝓝 ((1 - (1 / 2 : ℝ) ^ α)⁻¹)) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ paretoMeasure 1 α)
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have h_meas : ∀ n : ℕ, Measurable (ξ n) := fun n ↦ measurable_pi_apply n
  have h_indep : iIndepFun ξ P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have h_map : ∀ n : ℕ, P.map (ξ n) = paretoMeasure 1 α :=
    fun n ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ paretoMeasure 1 α) n
  have h_ident : ∀ n : ℕ, IdentDistrib (ξ n) (ξ 0) P P := fun n ↦
    ⟨(h_meas n).aemeasurable, (h_meas 0).aemeasurable, by rw [h_map n, h_map 0]⟩
  have h_pos_tail_eq : ∀ t ≥ (1 : ℝ), P.real {ω | t < ξ 0 ω} = t ^ (-α) := fun t ht ↦ by
    have hpre : P.real {ω | t < ξ 0 ω} = (paretoMeasure 1 α).real (Ioi t) := by
      change P.real (ξ 0 ⁻¹' Ioi t) = _
      rw [measureReal_def, ← Measure.map_apply (h_meas 0) measurableSet_Ioi, h_map 0,
        measureReal_def]
    have hcdf : (paretoMeasure 1 α).real (Ioi t) = 1 - cdf (paretoMeasure 1 α) t := by
      rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic,
        show (paretoMeasure 1 α).real univ = 1 by simp [measureReal_def], ← cdf_eq_real]
    rw [hpre, hcdf, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα t,
      ite_eq_right (not_lt.mpr ht), sub_sub_cancel, one_div,
      Real.inv_rpow (zero_lt_one.trans_le ht).le, ← Real.rpow_neg (zero_lt_one.trans_le ht).le]
  have h_neg_zero : ∀ t ≥ (0 : ℝ), P.real {ω | ξ 0 ω < -t} = 0 := fun t ht ↦ by
    have hsub : {ω : ℕ → ℝ | ξ 0 ω < -t} ⊆ ξ 0 ⁻¹' Iic 0 :=
      fun _ (h : _ < -t) ↦ le_of_lt (h.trans_le (by linarith))
    have hle : P.real {ω | ξ 0 ω < -t} ≤ (paretoMeasure 1 α).real (Iic 0) := by
      refine (measureReal_mono (μ := P) hsub).trans (le_of_eq ?_)
      rw [measureReal_def, ← Measure.map_apply (h_meas 0) measurableSet_Iic, h_map 0,
        measureReal_def]
    have hcdf0 : (paretoMeasure 1 α).real (Iic 0) = 0 := by
      rw [← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα 0,
        ite_eq_left zero_lt_one]
    exact le_antisymm (hle.trans_eq hcdf0) measureReal_nonneg
  have h_abs_tail_eq : ∀ t ≥ (1 : ℝ), P.real {ω | t < |ξ 0 ω|} = t ^ (-α) := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hunion : {ω : ℕ → ℝ | t < |ξ 0 ω|} = {ω | t < ξ 0 ω} ∪ {ω | ξ 0 ω < -t} := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_union, lt_abs, lt_neg]
    have hdisj : Disjoint {ω : ℕ → ℝ | t < ξ 0 ω} {ω | ξ 0 ω < -t} :=
      Set.disjoint_left.mpr fun _ (h1 : t < _) (h2 : _ < -t) ↦ by linarith
    rw [hunion, measureReal_union hdisj (measurableSet_lt (h_meas 0) measurable_const),
      h_pos_tail_eq t ht, h_neg_zero t ht0.le, add_zero]
  have h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ 0 ω|}) (-α) :=
    (Asymptotics.isRegularlyVarying_rpow (-α)).congr
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ (h_abs_tail_eq t ht).symm)
  have h_pos : Tendsto
      (fun t : ℝ ↦ P.real {ω | t < ξ 0 ω} / P.real {ω | t < |ξ 0 ω|}) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
      dsimp only
      rw [h_pos_tail_eq t ht, h_abs_tail_eq t ht,
        div_self (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) (-α)).ne'])
  let ψ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  let δ : ℝ := min (α / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hα) (by norm_num)
  have hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun n ↦ |ψ n| ^ δ) := by
    refine ⟨δ, hδ0, (min_le_left _ _).trans_lt (half_lt_self hα),
      (min_le_right _ _).trans (by norm_num), ?_⟩
    have heq : (fun n : ℕ ↦ |ψ n| ^ δ) = fun n : ℕ ↦ ((1 / 2 : ℝ) ^ δ) ^ n := funext fun n ↦ by
      dsimp only [ψ]
      rw [abs_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [heq]
    exact summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) hδ0)
  refine ⟨ae_summable_mul_of_regularlyVarying h_ident h_rv hψ, ?_⟩
  have hmain := tendsto_infiniteLinear_right_tail_div h_indep h_ident h_rv h_pos hψ
  have hrhs : (∑' n : ℕ, ((1 : ℝ) * (max (ψ n) 0) ^ α + (1 - 1) * (max (-ψ n) 0) ^ α)) =
      (1 - (1 / 2 : ℝ) ^ α)⁻¹ := by
    have hterm : (fun n : ℕ ↦ (1 : ℝ) * (max (ψ n) 0) ^ α + (1 - 1) * (max (-ψ n) 0) ^ α) =
        fun n : ℕ ↦ ((1 / 2 : ℝ) ^ α) ^ n := funext fun n ↦ by
      dsimp only [ψ]
      rw [sub_self, zero_mul, add_zero, one_mul, max_eq_left (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hterm]
    exact tsum_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  rw [hrhs] at hmain
  refine hmain.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only [ξ]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [h_abs_tail_eq x hx, div_eq_inv_mul, ← Real.rpow_neg hx0.le, neg_neg]

end ParetoGeometricWitness

end ProbabilityTheory

end PaperLib
