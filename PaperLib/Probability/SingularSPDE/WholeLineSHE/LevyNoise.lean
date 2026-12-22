/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.NoiseContinuity

import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMartingale
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Predictability and Lévy Characterization Helpers for Space-Time White Noise

This module provides predictability closures and Lévy-type conditional characteristic-function
characterizations used in the martingale representation of positive-time SHE solutions:

* `walshMulBddL2_Ioi_mem_predictable`: restricting predictable Walsh integrands to `{r > s}`.
* `orthoGen_mem_predictable`: every elementary `OrthoGen` integrand lies in
  `lineWalshPredictableSubspace`.
* `condCharFun_of_martingale_and_sq_sub`: conditional Gaussian characteristic function for a
  continuous `L²` martingale with quadratic variation `t`.
* `whiteNoise_and_indep_of_rect_condCharFun`: upgrading one-step rectangle conditional
  characteristic functions to a causal space-time white noise with future-independent increments.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace ProbabilityTheory

section PredictableHelpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {T α lam : ℝ} {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}

/-- Restricting any predictable Walsh integrand to `{r > s}` preserves
`lineWalshPredictableSubspace`. -/
theorem walshMulBddL2_Ioi_mem_predictable [IsProbabilityMeasure μ] (s : ℝ)
    (v : lineWalshPredictableSubspace μ ℱ T) :
    walshMulBddL2 (memLp_top_Ioi_spaceTime (μ := μ) s) v.val ∈
      lineWalshPredictableSubspace μ ℱ T := by
  have hpred := isLinePredictableWalshIntegrand_restrict_Ioi s
    (isLinePredictableWalshIntegrand_curry_coe v)
  have heq : walshMulBddL2 (memLp_top_Ioi_spaceTime (μ := μ) s) v.val = hpred.memLp.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Ioi_spaceTime (μ := μ) s) v.val,
      hpred.memLp.coeFn_toLp] with p h1 h2
    rw [h1, h2]
    change (if s < p.1.1 then (1 : ℝ) else 0) * (v.val : (ℝ × ℝ) × Ω → ℝ) p =
      if s < p.1.1 then (v.val : (ℝ × ℝ) × Ω → ℝ) p else 0
    by_cases hp : s < p.1.1 <;> simp [hp]
  rw [heq]; exact hpred.choose_spec

/-- Event-localized $L^2$ isometry for future increments of an adapted Walsh integral. -/
theorem setIntegral_walsh_Ioi_sq [IsProbabilityMeasure μ] {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J) {s : ℝ} (hs : 0 ≤ s)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) (v : lineWalshPredictableSubspace μ ℱ T) :
    ∫ om in A,
        (hJ.toLpIsometry ⟨walshMulBddL2 (memLp_top_Ioi_spaceTime (μ := μ) s) v.val,
          walshMulBddL2_Ioi_mem_predictable s v⟩) om ^ 2 ∂μ =
      ∫ p : (ℝ × ℝ) × Ω,
        (by classical exact if s < p.1.1 ∧ p.2 ∈ A then (v.val : (ℝ × ℝ) × Ω → ℝ) p ^ 2 else 0)
        ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
  classical
  let Y : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hYm : Measurable[ℱ s] Y := measurable_const.indicator hA
  have hYinf : MemLp Y ⊤ μ :=
    memLp_top_of_bound (hYm.mono (ℱ.le s) le_rfl).aestronglyMeasurable 1
      (.of_forall fun om ↦ by dsimp only [Y]; by_cases h : om ∈ A <;> simp [h])
  have hpred1 := isLinePredictableWalshIntegrand_restrict_Ioi s
    (isLinePredictableWalshIntegrand_curry_coe v)
  have hpredY := isLinePredictableWalshIntegrand_mul_future_bounded hs hYm hYinf
    (isLinePredictableWalshIntegrand_curry_coe v)
  have hv1 : (⟨walshMulBddL2 (memLp_top_Ioi_spaceTime (μ := μ) s) v.val,
      walshMulBddL2_Ioi_mem_predictable s v⟩ : lineWalshPredictableSubspace μ ℱ T) =
      ⟨hpred1.memLp.toLp _, hpred1.choose_spec⟩ := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Ioi_spaceTime (μ := μ) s) v.val,
      hpred1.memLp.coeFn_toLp] with p h1 h2
    rw [h1, h2]
    change (if s < p.1.1 then (1 : ℝ) else 0) * (v.val : (ℝ × ℝ) × Ω → ℝ) p =
      if s < p.1.1 then (v.val : (ℝ × ℝ) × Ω → ℝ) p else 0
    by_cases hp : s < p.1.1 <;> simp [hp]
  rw [← integral_indicator (ℱ.le s A hA)]
  have hae : A.indicator (fun om ↦ (hJ.toLpIsometry ⟨walshMulBddL2
        (memLp_top_Ioi_spaceTime (μ := μ) s) v.val,
        walshMulBddL2_Ioi_mem_predictable s v⟩) om ^ 2) =ᵐ[μ]
      fun om ↦ (J (fun z om ↦ if s < z.1 then Y om * Function.curry (v.val : (ℝ × ℝ) × Ω → ℝ) z om
        else 0) om) ^ 2 := by
    rw [hv1]
    filter_upwards [hJ.toLpIsometry_coeFn_ae hpred1.memLp hpred1.choose_spec,
      hJ.mul_future_bounded_ae_eq hs hYm hYinf (isLinePredictableWalshIntegrand_curry_coe v)]
      with om h1 h2
    by_cases hom : om ∈ A
    · rw [indicator_of_mem hom, h1, h2]; simp [Y, hom]
    · rw [indicator_of_notMem hom, h2]; simp [Y, hom]
  rw [integral_congr_ae hae, (hJ.isometry _ hpredY).2.2]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [Y]
  by_cases h1 : s < p.1.1
  · by_cases h2 : p.2 ∈ A <;> simp [h1, h2]
  · simp [h1]

/-- Every elementary generator `g : OrthoGen` has $L^2(\nu \otimes \mu)$ integrand inside
`lineWalshPredictableSubspace μ ℱ T`. -/
theorem orthoGen_mem_predictable (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (g : OrthoGen μ ℱ T α lam Z) :
    g.toLp hZ ∈ lineWalshPredictableSubspace μ ℱ T := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μ ℱ T
  have hP_closed : IsClosed (P : Set (Lp ℝ 2 (ν.prod μ))) := Submodule.isClosed_topologicalClosure _
  by_cases hab : g.a < g.b
  · obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_support_radius g.hsupp
    let R : ℝ := R₀ + 1
    have hR_pos : 0 < R := by positivity
    have hφ_zero : ∀ y : ℝ, R ≤ |y| → g.φ y = 0 := fun y hy ↦
      hR₀ y (by dsimp only [R] at hy; linarith)
    have hφ_lp : MemLp g.φ 2 (volume : Measure ℝ) :=
      g.hφ.continuous.memLp_of_hasCompactSupport g.hsupp
    have hlamF_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
        if p.1.1 ∈ Ioc g.a g.b then lam * g.φ p.1.2 * g.Y p.2 else 0) 2 (ν.prod μ) := by
      refine ((memLp_two_rect_prod (a := g.a) (b := g.b) hφ_lp g.hYinf).const_mul lam).ae_eq
        (.of_forall fun p ↦ ?_)
      dsimp only
      by_cases hp : p.1.1 ∈ Ioc g.a g.b
      · rw [ite_eq_left (mem_Ioc.mp hp), ite_eq_left hp]; ring
      · rw [ite_eq_right (fun h ↦ hp (mem_Ioc.mpr h)), ite_eq_right hp, mul_zero]
    let trunc : ℕ → ℝ → ℝ := fun n r ↦ max (-(n : ℝ)) (min (n : ℝ) r)
    have htr_cont : ∀ n, Continuous (trunc n) := fun n ↦ by fun_prop
    have htr_bd : ∀ n r, |trunc n r| ≤ (n : ℝ) := fun n r ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (min_le_left _ _)⟩
    have htr_le_abs : ∀ n r, |trunc n r| ≤ |r| := fun n r ↦ by
      dsimp only [trunc]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      by_cases hr : 0 ≤ r
      · rw [abs_of_nonneg hr, max_eq_right (by linarith [le_min hn hr]),
          abs_of_nonneg (le_min hn hr)]
        exact min_le_right _ _
      · have hr' : r < 0 := not_le.mp hr
        rw [abs_of_neg hr', min_eq_right (by linarith)]
        exact abs_le.mpr ⟨by linarith [le_max_right (-(n : ℝ)) r],
          max_le (by linarith) (by linarith)⟩
    have htr_tend : ∀ r, Tendsto (fun n : ℕ ↦ trunc n r) atTop (𝓝 r) := fun r ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge |r|
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hle : |r| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      have ⟨h1, h2⟩ := abs_le.mp hle
      dsimp only [trunc]; rw [min_eq_right h2, max_eq_right h1]
    let fn_n : ℕ → (ℝ × ℝ) × Ω → ℝ := fun n p ↦
      if p.1.1 ∈ Ioc g.a g.b then trunc n (posEvalZ T Z p) * (lam * g.φ p.1.2 * g.Y p.2) else 0
    have hfn_lp : ∀ n, MemLp (fn_n n) 2 (ν.prod μ) := fun n ↦ by
      have htr_inf : MemLp (fun p : (ℝ × ℝ) × Ω ↦ trunc n (posEvalZ T Z p)) ⊤ (ν.prod μ) :=
        memLp_top_of_bound ((htr_cont n).measurable.comp
          (measurable_posEvalZ hZ.measurable)).aestronglyMeasurable (n : ℝ)
          (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact htr_bd n _)
      refine (htr_inf.mul hlamF_lp).ae_eq (.of_forall fun p ↦ ?_)
      dsimp only [fn_n, Pi.mul_apply]
      by_cases hp : p.1.1 ∈ Ioc g.a g.b
      · simp only [ite_eq_left hp]
      · simp only [ite_eq_right hp, mul_zero]
    have hfn_mem : ∀ n, (hfn_lp n).toLp (fn_n n) ∈ P := fun n ↦ by
      change _ ∈ (P : Set (Lp ℝ 2 (ν.prod μ)))
      rw [← hP_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have htend := tendsto_grid_freeze_L2 hZ g.ha hab g.hb hR_pos hφ_zero (Y := g.Y)
        (h := trunc n) (htr_cont n) (Mh := (n : ℝ)) (htr_bd n) (A := fun _ ↦ lam) hlamF_lp
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend (ε ^ 2 / 4) (by positivity)
      specialize hm m le_rfl
      let t : Fin (m + 2) → ℝ := fun k ↦ g.a + (k.val : ℝ) * (g.b - g.a) / (m + 1 : ℝ)
      let x : Fin (m + 2) → ℝ := fun j ↦ -R + (j.val : ℝ) * (2 * R) / (m + 1 : ℝ)
      have ht_mem : ∀ k : Fin (m + 1), t k.castSucc ∈ Ioc (0 : ℝ) T := fun k ↦
        ⟨lt_of_lt_of_le g.ha (grid_pt_ge_start hab.le m k.val),
          (grid_pt_le_end hab.le k.isLt.le).trans g.hb⟩
      let cellFn : Fin (m + 1) → Fin (m + 1) → (ℝ × ℝ) × Ω → ℝ := fun k j p ↦
        if p.1.1 ∈ Ioc (t k.castSucc) (t k.succ) ∧ p.1.2 ∈ Ioc (x j.castSucc) (x j.succ)
        then trunc n (Z p.2 ⟨t k.castSucc, ht_mem k⟩ (x j.castSucc)) *
          (lam * g.φ p.1.2 * g.Y p.2) else 0
      have hcell_P : ∀ (k j : Fin (m + 1)),
          ∃ hc : MemLp (cellFn k j) 2 (ν.prod μ), hc.toLp (cellFn k j) ∈ P := fun k j ↦ by
        obtain ⟨U, hUm, hUae⟩ := hZ.adapted ⟨t k.castSucc, ht_mem k⟩ (x j.castSucc)
        let W : Ω → ℝ := fun om ↦ lam * trunc n (U om) * g.Y om
        have htk_ge : g.a ≤ t k.castSucc := grid_pt_ge_start hab.le m k.val
        have hWm : Measurable[ℱ (t k.castSucc)] W :=
          (measurable_const.mul ((htr_cont n).measurable.comp hUm)).mul
            (g.hYm.mono (ℱ.mono htk_ge) le_rfl)
        have hWinf : MemLp W ⊤ μ :=
          ((memLp_top_of_bound ((htr_cont n).measurable.comp
            (hUm.mono (ℱ.le _) le_rfl)).aestronglyMeasurable (n : ℝ)
            (.of_forall fun om ↦ by rw [Real.norm_eq_abs]; exact htr_bd n _)).const_mul lam).mul
            g.hYinf
        let ψj : ℝ → ℝ := (Ioc (x j.castSucc) (x j.succ)).indicator g.φ
        have hψj_lp : MemLp ψj 2 (volume : Measure ℝ) :=
          hφ_lp.indicator measurableSet_Ioc.nullMeasurableSet
        have htk_le : t k.castSucc ≤ t k.succ := by
          dsimp only [t, Fin.val_succ, Fin.val_castSucc]
          have hle : (k.val : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k.val
          linarith [div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab.le))
            (show (0 : ℝ) ≤ m + 1 by positivity)]
        have htk_T : t k.succ ≤ T := (grid_pt_le_end hab.le k.isLt).trans g.hb
        have hpred := isLinePredictableWalshIntegrand_of_rect (ht_mem k).1.le htk_le htk_T
          hψj_lp hWm hWinf
        have hae : (fun p : (ℝ × ℝ) × Ω ↦
              if t k.castSucc < p.1.1 ∧ p.1.1 ≤ t k.succ then ψj p.1.2 * W p.2 else 0) =ᵐ[ν.prod μ]
            cellFn k j := by
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp hUae] with p hp
          dsimp only [ψj, W, cellFn]
          by_cases h1 : p.1.1 ∈ Ioc (t k.castSucc) (t k.succ)
          · rw [ite_eq_left (mem_Ioc.mp h1)]
            by_cases h2 : p.1.2 ∈ Ioc (x j.castSucc) (x j.succ)
            · rw [ite_eq_left ⟨h1, h2⟩, indicator_of_mem h2,
                show Z p.2 ⟨t k.castSucc, ht_mem k⟩ (x j.castSucc) = U p.2 from hp]; ring
            · rw [ite_eq_right (fun hc ↦ h2 hc.2), indicator_of_notMem h2, zero_mul]
          · rw [ite_eq_right (fun h ↦ h1 (mem_Ioc.mpr h)), ite_eq_right (fun hc ↦ h1 hc.1)]
        refine ⟨hpred.memLp.ae_eq hae, ?_⟩
        have hto : (hpred.memLp.ae_eq hae).toLp _ = hpred.memLp.toLp _ := by
          refine Lp.ext ?_
          filter_upwards [(hpred.memLp.ae_eq hae).coeFn_toLp, hpred.memLp.coeFn_toLp, hae]
            with p h1 h2 h3
          rw [h1, h2, ← h3]; rfl
        rw [hto]; exact hpred.choose_spec
      choose hcell_lp hcell_mem using hcell_P
      let sumLp : Lp ℝ 2 (ν.prod μ) :=
        ∑ k : Fin (m + 1), ∑ j : Fin (m + 1), (hcell_lp k j).toLp (cellFn k j)
      refine ⟨sumLp, P.sum_mem fun k _ ↦ P.sum_mem fun j _ ↦ hcell_mem k j, ?_⟩
      rw [dist_eq_norm]
      have hsum_ae : (sumLp : (ℝ × ℝ) × Ω → ℝ) =ᵐ[ν.prod μ]
          fun p ↦ ∑ k : Fin (m + 1), ∑ j : Fin (m + 1), cellFn k j p := by
        have hrow : ∀ k : Fin (m + 1),
            ((∑ j : Fin (m + 1), (hcell_lp k j).toLp (cellFn k j) : Lp ℝ 2 (ν.prod μ)) :
              (ℝ × ℝ) × Ω → ℝ) =ᵐ[ν.prod μ] fun p ↦ ∑ j : Fin (m + 1), cellFn k j p := by
          intro k
          have hind : ∀ s : Finset (Fin (m + 1)),
              ((∑ j ∈ s, (hcell_lp k j).toLp (cellFn k j) : Lp ℝ 2 (ν.prod μ)) :
                (ℝ × ℝ) × Ω → ℝ) =ᵐ[ν.prod μ] fun p ↦ ∑ j ∈ s, cellFn k j p := by
            intro s; induction s using Finset.induction_on with
            | empty =>
              filter_upwards [Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p hp
              simpa only [Finset.sum_empty, Pi.zero_apply] using hp
            | insert j s hj ih =>
              rw [Finset.sum_insert hj]
              filter_upwards [Lp.coeFn_add ((hcell_lp k j).toLp (cellFn k j))
                  (∑ j' ∈ s, (hcell_lp k j').toLp (cellFn k j')),
                (hcell_lp k j).coeFn_toLp, ih] with p ha h1 h2
              rw [ha, Pi.add_apply, h1, h2, Finset.sum_insert hj]
          exact hind Finset.univ
        have hind : ∀ s : Finset (Fin (m + 1)),
            ((∑ k ∈ s, ∑ j : Fin (m + 1), (hcell_lp k j).toLp (cellFn k j) :
              Lp ℝ 2 (ν.prod μ)) : (ℝ × ℝ) × Ω → ℝ) =ᵐ[ν.prod μ]
              fun p ↦ ∑ k ∈ s, ∑ j : Fin (m + 1), cellFn k j p := by
          intro s; induction s using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p hp
            simpa only [Finset.sum_empty, Pi.zero_apply] using hp
          | insert k s hk ih =>
            rw [Finset.sum_insert hk]
            filter_upwards [Lp.coeFn_add (∑ j : Fin (m + 1), (hcell_lp k j).toLp (cellFn k j))
                (∑ k' ∈ s, ∑ j : Fin (m + 1), (hcell_lp k' j).toLp (cellFn k' j)),
              hrow k, ih] with p ha h1 h2
            rw [ha, Pi.add_apply, h1, h2, Finset.sum_insert hk]
        exact hind Finset.univ
      have hsq : ‖(hfn_lp n).toLp (fn_n n) - sumLp‖ ^ 2 < ε ^ 2 / 4 := by
        rw [lp_norm_sq_eq_integral_sq]
        have hae : (fun p ↦ (((hfn_lp n).toLp (fn_n n) - sumLp) p) ^ 2) =ᵐ[ν.prod μ] fun p ↦
            ((∑ k : Fin (m + 1), ∑ j : Fin (m + 1), cellFn k j p) - fn_n n p) ^ 2 := by
          filter_upwards [Lp.coeFn_sub ((hfn_lp n).toLp (fn_n n)) sumLp, (hfn_lp n).coeFn_toLp,
            hsum_ae] with p hs h1 h2
          rw [hs, Pi.sub_apply, h1, h2]; ring
        rw [integral_congr_ae hae]
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hm
        exact hm
      nlinarith [norm_nonneg ((hfn_lp n).toLp (fn_n n) - sumLp), hsq]
    have htend_sq : Tendsto (fun n : ℕ ↦ ∫ p, (fn_n n p - g.fn p) ^ 2 ∂(ν.prod μ))
        atTop (𝓝 0) := by
      have hdom : Integrable (fun p : (ℝ × ℝ) × Ω ↦ 4 * g.fn p ^ 2) (ν.prod μ) :=
        (g.fnMemLp hZ).integrable_sq.const_mul 4
      have h0 : ∫ _ : (ℝ × ℝ) × Ω, (0 : ℝ) ∂(ν.prod μ) = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun p ↦ 4 * g.fn p ^ 2)
        (fun n ↦ ((hfn_lp n).sub (g.fnMemLp hZ)).aestronglyMeasurable.pow 2) hdom (fun n ↦ ?_) ?_
      · refine .of_forall fun p ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [fn_n]; rw [OrthoGen.fn_def]
        by_cases hp : p.1.1 ∈ Ioc g.a g.b
        · rw [ite_eq_left hp, dite_eq_left hp]
          have hpos_eq : posEvalZ T Z p =
              Z p.2 ⟨p.1.1, g.ha.trans hp.1, hp.2.trans g.hb⟩ p.1.2 := by
            rw [posEvalZ_def, dite_eq_left ⟨g.ha.trans hp.1, hp.2.trans g.hb⟩]
          rw [hpos_eq]
          set z := Z p.2 ⟨p.1.1, g.ha.trans hp.1, hp.2.trans g.hb⟩ p.1.2
          set c := lam * g.φ p.1.2 * g.Y p.2
          have hdiff : (trunc n z * c - lam * z * g.φ p.1.2 * g.Y p.2) ^ 2 =
              (trunc n z - z) ^ 2 * c ^ 2 := by ring
          have h4 : 4 * (lam * z * g.φ p.1.2 * g.Y p.2) ^ 2 = (4 * z ^ 2) * c ^ 2 := by ring
          rw [hdiff, h4]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have habs : |trunc n z - z| ≤ 2 * |z| := by
            linarith [abs_sub (trunc n z) z, htr_le_abs n z]
          nlinarith [sq_abs (trunc n z - z), sq_abs z, habs, abs_nonneg (trunc n z - z),
            abs_nonneg z]
        · rw [ite_eq_right hp, dite_eq_right hp]; norm_num
      · refine .of_forall fun p ↦ ?_
        dsimp only [fn_n]; rw [OrthoGen.fn_def]
        by_cases hp : p.1.1 ∈ Ioc g.a g.b
        · simp only [ite_eq_left hp, dite_eq_left hp]
          have hpos_eq : posEvalZ T Z p =
              Z p.2 ⟨p.1.1, g.ha.trans hp.1, hp.2.trans g.hb⟩ p.1.2 := by
            rw [posEvalZ_def, dite_eq_left ⟨g.ha.trans hp.1, hp.2.trans g.hb⟩]
          simp only [hpos_eq]
          set z := Z p.2 ⟨p.1.1, g.ha.trans hp.1, hp.2.trans g.hb⟩ p.1.2
          have hlim : Tendsto (fun n : ℕ ↦
              (trunc n z * (lam * g.φ p.1.2 * g.Y p.2) - lam * z * g.φ p.1.2 * g.Y p.2) ^ 2)
              atTop (𝓝 ((z * (lam * g.φ p.1.2 * g.Y p.2) - lam * z * g.φ p.1.2 * g.Y p.2) ^ 2)) :=
            (((htr_tend z).mul_const _).sub_const _).pow 2
          simpa [show z * (lam * g.φ p.1.2 * g.Y p.2) - lam * z * g.φ p.1.2 * g.Y p.2 = 0 by ring]
            using hlim
        · have hnp : ¬ (g.a < p.1.1 ∧ p.1.1 ≤ g.b) := fun h ↦ hp (mem_Ioc.mpr h)
          simp only [mem_Ioc, ite_eq_right hnp, dite_eq_right hnp, sub_self,
            zero_pow (by norm_num : 2 ≠ 0), tendsto_const_nhds]
    have hlim : Tendsto (fun n : ℕ ↦ (hfn_lp n).toLp (fn_n n)) atTop (𝓝 (g.toLp hZ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_eq : (fun n : ℕ ↦ ‖(hfn_lp n).toLp (fn_n n) - g.toLp hZ‖) =
          fun n ↦ √(∫ p, (fn_n n p - g.fn p) ^ 2 ∂(ν.prod μ)) := by
        ext n
        rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_integral_sq]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hfn_lp n).toLp (fn_n n)) (g.toLp hZ), (hfn_lp n).coeFn_toLp,
          (g.fnMemLp hZ).coeFn_toLp] with p hs h1 h2
        rw [hs, Pi.sub_apply, h1, show (g.toLp hZ) p = g.fn p from h2]
      rw [hnorm_eq]
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
      rwa [Real.sqrt_zero] at hsqrt
    exact hP_closed.mem_of_tendsto hlim (.of_forall hfn_mem)
  · have hzero : g.toLp hZ = 0 := by
      refine Lp.ext ?_
      filter_upwards [(g.fnMemLp hZ).coeFn_toLp, Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p h1 h0
      rw [show (g.toLp hZ) p = g.fn p from h1, h0, Pi.zero_apply, OrthoGen.fn_def,
        dite_eq_right fun hp ↦ hab (hp.1.trans_le hp.2)]
    rw [hzero]; exact P.zero_mem

end PredictableHelpers

section LevyWhiteNoiseCore

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}

private lemma norm_exp_I_mul_sub_exp_I_mul_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hfac : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, show Complex.I * (b : ℂ) = (b : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  calc 2 * |Real.sin ((a - b) / 2)| ≤ 2 * |(a - b) / 2| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by positivity)
    _ = |a - b| := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring

private lemma integral_mul_le_sqrt_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ x, f x * g x ∂ν ≤ √(∫ x, f x ^ 2 ∂ν) * √(∫ x, g x ^ 2 ∂ν) := by
  have hcs := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  have hinner : @inner ℝ _ _ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  have hn1 : ‖hf.toLp f‖ = √(∫ x, f x ^ 2 ∂ν) := by
    rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_integral_sq]
    congr 1; exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hn2 : ‖hg.toLp g‖ = √(∫ x, g x ^ 2 ∂ν) := by
    rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_integral_sq]
    congr 1; exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hinner, hn1, hn2] at hcs
  exact (le_abs_self _).trans hcs

/-- **Conditional characteristic function from Lévy's theorem**: any continuous $L^2$ martingale
`B` on `nnrealAugFiltration ℱ μ` starting at `0` with `B^2 - t` a martingale has conditionally
Gaussian increments independent of `ℱ s`. -/
theorem condCharFun_of_martingale_and_sq_sub [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hBc : ∀ om, Continuous (fun t : ℝ≥0 ↦ B t om))
    (hB0 : B 0 =ᵐ[μ] 0) (hBlp : ∀ t : ℝ≥0, MemLp (B t) 2 μ)
    (hBmart : Martingale B (nnrealAugFiltration ℱ μ) μ)
    (hBsq : Martingale (fun t om ↦ B t om ^ 2 - (t : ℝ)) (nnrealAugFiltration ℱ μ) μ)
    {s t : ℝ≥0} (hst : s ≤ t) (θ : ℝ) {Y : Ω → ℂ} (hYm : Measurable[ℱ (s : ℝ)] Y)
    {CY : ℝ} (hYbd : ∀ om, ‖Y om‖ ≤ CY) :
    ∫ om, Y om * Complex.exp (Complex.I * ((θ * (B t om - B s om) : ℝ) : ℂ)) ∂μ =
      (∫ om, Y om ∂μ) * Complex.exp (-(1 / 2 : ℂ) * (θ : ℂ) ^ 2 * (((t : ℝ) - s : ℝ) : ℂ)) := by
  let 𝒢 := nnrealAugFiltration ℱ μ
  have hadp : Adapted 𝒢 B := fun r ↦ (hBmart.stronglyAdapted r).measurable
  have hexp : ∀ θ' : ℝ, Martingale (levyComplexExp θ' B) 𝒢 μ :=
    (forall_martingale_levyComplexExp_iff_martingale_and_sq_sub hadp (.of_forall hBc) hB0).mpr
      ⟨hBmart, hBlp, hBsq⟩
  let f : Ω → ℂ := fun om ↦
    Complex.exp (-Complex.I * (θ : ℂ) * (B s om : ℂ) - (1 / 2 : ℂ) * (θ : ℂ) ^ 2 * (t : ℂ))
  have hfm : StronglyMeasurable[𝒢 s] f :=
    (Complex.continuous_exp.measurable.comp
      (((Complex.continuous_ofReal.measurable.comp (hadp s)).const_mul
        (-Complex.I * (θ : ℂ))).sub_const _)).stronglyMeasurable
  have hfb : ∀ᵐ om ∂μ, ‖f om‖ ≤ Real.exp (-(θ ^ 2 * (t : ℝ) / 2)) := .of_forall fun om ↦ by
    dsimp only [f]
    have heq : -Complex.I * (θ : ℂ) * (B s om : ℂ) - (1 / 2 : ℂ) * (θ : ℂ) ^ 2 * (t : ℂ) =
        Complex.I * ((-(θ * B s om) : ℝ) : ℂ) + ((-(θ ^ 2 * (t : ℝ) / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.norm_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add, le_refl]
  have hfg_eq : (fun om ↦ Complex.exp (Complex.I * ((θ * (B t om - B s om) : ℝ) : ℂ))) =
      fun om ↦ f om * levyComplexExp θ B t om := by
    ext om; simp only [f, levyComplexExp_apply, ← Complex.exp_add]; congr 1; push_cast; ring
  have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
    (𝒢.le s) hfm (hadp.integrable_levyComplexExp θ t) (Real.exp (-(θ ^ 2 * (t : ℝ) / 2))) hfb
  have hcond : μ[fun om ↦ Complex.exp (Complex.I * ((θ * (B t om - B s om) : ℝ) : ℂ)) | 𝒢 s] =ᵐ[μ]
      fun _ ↦ Complex.exp (-(1 / 2 : ℂ) * (θ : ℂ) ^ 2 * (((t : ℝ) - s : ℝ) : ℂ)) := by
    rw [hfg_eq]
    filter_upwards [hpull, (hexp θ).condExp_ae_eq hst] with om h1 h2
    dsimp only [ContinuousLinearMap.mul_apply'] at h1
    rw [h1, h2]; simp only [f, levyComplexExp_apply, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hYmG : StronglyMeasurable[𝒢 s] Y :=
    (hYm.mono ((Filtration.ambientNullAugmentation μ).le_closure ℱ (s : ℝ))
      le_rfl).stronglyMeasurable
  have hint_e : Integrable
      (fun om ↦ Complex.exp (Complex.I * ((θ * (B t om - B s om) : ℝ) : ℂ))) μ :=
    Integrable.of_bound
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul ((hadp t).mono (𝒢.le t) le_rfl |>.sub
            ((hadp s).mono (𝒢.le s) le_rfl)))))).aestronglyMeasurable 1
      (.of_forall fun om ↦ by
        rw [show Complex.I * ((θ * (B t om - B s om) : ℝ) : ℂ) =
          ((θ * (B t om - B s om) : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I])
  have hpullY := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
    (𝒢.le s) hYmG hint_e CY (.of_forall hYbd)
  rw [← integral_condExp (𝒢.le s) (f := fun om ↦ Y om * _)]
  have hae_tot : μ[fun om ↦ Y om * Complex.exp (Complex.I * ((θ * (B t om - B s om) : ℝ) : ℂ)) |
        𝒢 s] =ᵐ[μ]
      fun om ↦ Y om * Complex.exp (-(1 / 2 : ℂ) * (θ : ℂ) ^ 2 * (((t : ℝ) - s : ℝ) : ℂ)) := by
    filter_upwards [hpullY, hcond] with om h1 h2
    dsimp only [ContinuousLinearMap.mul_apply'] at h1
    rw [h1, h2]
  rw [integral_congr_ae hae_tot, integral_mul_const]

private lemma whiteNoise_sub_ae {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW_add : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure →
      MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure → W (ψ₁ + ψ₂) =ᵐ[μ] W ψ₁ + W ψ₂)
    (hW_smul : ∀ (c : ℝ) ψ, MemLp ψ 2 posHalfLineSpaceTimeMeasure → W (c • ψ) =ᵐ[μ] c • W ψ)
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (h₁ : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure)
    (h₂ : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure) :
    W (ψ₁ - ψ₂) =ᵐ[μ] W ψ₁ - W ψ₂ := by
  have hsub : ψ₁ - ψ₂ = ψ₁ + (-1 : ℝ) • ψ₂ := by ext z; simp [sub_eq_add_neg]
  rw [hsub]
  filter_upwards [hW_add ψ₁ ((-1 : ℝ) • ψ₂) h₁ (h₂.const_smul (-1)),
    hW_smul (-1) ψ₂ h₂] with om h1 h2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

private lemma whiteNoise_ae_congr {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW_lp : ∀ ψ, MemLp (W ψ) 2 μ)
    (hW_add : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure →
      MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure → W (ψ₁ + ψ₂) =ᵐ[μ] W ψ₁ + W ψ₂)
    (hW_smul : ∀ (c : ℝ) ψ, MemLp ψ 2 posHalfLineSpaceTimeMeasure → W (c • ψ) =ᵐ[μ] c • W ψ)
    (hW_mul : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure →
      MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure →
      ∫ om, W ψ₁ om * W ψ₂ om ∂μ = ∫ z, ψ₁ z * ψ₂ z ∂posHalfLineSpaceTimeMeasure)
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (h₁ : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure)
    (h₂ : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure)
    (hae : ψ₁ =ᵐ[posHalfLineSpaceTimeMeasure] ψ₂) :
    W ψ₁ =ᵐ[μ] W ψ₂ := by
  have hsq0 : ∫ om, (W ψ₁ om - W ψ₂ om) ^ 2 ∂μ = 0 := by
    have hae_sq : (fun om ↦ (W ψ₁ om - W ψ₂ om) ^ 2) =ᵐ[μ]
        fun om ↦ W (ψ₁ - ψ₂) om * W (ψ₁ - ψ₂) om := by
      filter_upwards [whiteNoise_sub_ae hW_add hW_smul h₁ h₂] with om hom
      rw [hom, Pi.sub_apply]; ring
    rw [integral_congr_ae hae_sq, hW_mul _ _ (h₁.sub h₂) (h₁.sub h₂)]
    refine integral_eq_zero_of_ae (hae.mono fun z hz ↦ ?_)
    simp [hz]
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    ((hW_lp ψ₁).sub (hW_lp ψ₂)).integrable_sq).mp hsq0
  filter_upwards [hae0] with om hom
  simp only [Pi.sub_apply, Pi.zero_apply, sq_eq_zero_iff] at hom
  linarith

private lemma whiteNoise_finset_sum {ι : Type*} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW_map_zero : W 0 =ᵐ[μ] 0)
    (hW_add : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure →
      MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure → W (ψ₁ + ψ₂) =ᵐ[μ] W ψ₁ + W ψ₂)
    (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 posHalfLineSpaceTimeMeasure) :
    MemLp (fun z ↦ ∑ i ∈ s, f i z) 2 posHalfLineSpaceTimeMeasure ∧
      W (fun z ↦ ∑ i ∈ s, f i z) =ᵐ[μ] fun om ↦ ∑ i ∈ s, W (f i) om := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨(MemLp.zero (p := 2) (μ := posHalfLineSpaceTimeMeasure)).ae_eq
      (.of_forall fun _ ↦ by simp), ?_⟩
    have h0 : (fun z : ℝ × ℝ ↦ ∑ i ∈ (∅ : Finset ι), f i z) = (0 : ℝ × ℝ → ℝ) := by
      ext z; simp
    rw [h0]
    exact hW_map_zero.mono fun om hom ↦ by simpa only [Finset.sum_empty, Pi.zero_apply] using hom
  | insert a s ha ih =>
    have hfa : MemLp (f a) 2 posHalfLineSpaceTimeMeasure := hf a (Finset.mem_insert_self _ _)
    obtain ⟨hs_lp, hs_ae⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + (fun z ↦ ∑ i ∈ s, f i z) := by
      ext z; simp [Finset.sum_insert ha]
    refine ⟨heq ▸ hfa.add hs_lp, ?_⟩
    rw [heq]
    filter_upwards [hW_add (f a) (fun z ↦ ∑ i ∈ s, f i z) hfa hs_lp, hs_ae] with om h1 h2
    simp only [Pi.add_apply, Finset.sum_insert ha] at h1 ⊢
    linarith

private lemma step_condCharFun_of_rect_condCharFun
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW_map_zero : W 0 =ᵐ[μ] 0)
    (hW_add : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure →
      MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure → W (ψ₁ + ψ₂) =ᵐ[μ] W ψ₁ + W ψ₂)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hrect_cf : ∀ (s t : ℝ), 0 ≤ s → s ≤ t → ∀ φ : ℝ → ℝ, MemLp φ 2 (volume : Measure ℝ) →
      ∀ (Y : Ω → ℂ) (CY : ℝ), Measurable[ℱ s] Y → (∀ om, ‖Y om‖ ≤ CY) →
      let ψ : ℝ × ℝ → ℝ := fun z ↦ if s < z.1 ∧ z.1 ≤ t then φ z.2 else 0
      ∫ om, Y om * Complex.exp (Complex.I * (W ψ om : ℂ)) ∂μ =
        (∫ om, Y om ∂μ) *
          Complex.exp (-(1 / 2 : ℂ) * ((∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure : ℝ) : ℂ)))
    (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (t : Fin (n + 1) → ℝ)
    (ht0 : t 0 = s) (hmono : ∀ k : Fin n, t k.castSucc ≤ t k.succ)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ k, MemLp (φ k) 2 (volume : Measure ℝ))
    (Y : Ω → ℂ) (CY : ℝ) (hYm : Measurable[ℱ s] Y) (hYbd : ∀ om, ‖Y om‖ ≤ CY) :
    let S : ℝ × ℝ → ℝ := fun z ↦
      ∑ k : Fin n, if z.1 ∈ Ioc (t k.castSucc) (t k.succ) then φ k z.2 else 0
    ∫ om, Y om * Complex.exp (Complex.I * (W S om : ℂ)) ∂μ =
      (∫ om, Y om ∂μ) *
        Complex.exp (-(1 / 2 : ℂ) * ((∫ z, S z ^ 2 ∂posHalfLineSpaceTimeMeasure : ℝ) : ℂ)) := by
  let ν := posHalfLineSpaceTimeMeasure
  revert s hs t ht0 hmono φ hφ Y CY hYm hYbd
  induction n with
  | zero =>
    intro s _ t _ _ φ _ Y _ _ _
    dsimp only
    have hS0 : (fun z : ℝ × ℝ ↦
        ∑ k : Fin 0, if z.1 ∈ Ioc (t k.castSucc) (t k.succ) then φ k z.2 else 0) = 0 := by
      ext z; simp
    rw [hS0]
    have hae : (fun om ↦ Y om * Complex.exp (Complex.I * (W 0 om : ℂ))) =ᵐ[μ] Y := by
      filter_upwards [hW_map_zero] with om hom; simp [hom]
    rw [integral_congr_ae hae]; simp
  | succ n ih =>
    intro s hs t ht0 hmono φ hφ Y CY hYm hYbd
    let term : Fin (n + 1) → ℝ × ℝ → ℝ := fun k z ↦
      if z.1 ∈ Ioc (t k.castSucc) (t k.succ) then φ k z.2 else 0
    have hterm_lp : ∀ k : Fin (n + 1), MemLp (term k) 2 ν := fun k ↦
      (memLp_two_rect_spaceTime (a := t k.castSucc) (b := t k.succ) (hφ k)).ae_eq
        (.of_forall fun z ↦ by
          dsimp only [term]
          by_cases h : z.1 ∈ Ioc (t k.castSucc) (t k.succ)
          · rw [ite_eq_left (mem_Ioc.mp h), ite_eq_left h]
          · rw [ite_eq_right (fun hc ↦ h (mem_Ioc.mpr hc)), ite_eq_right h])
    let t_init : Fin (n + 1) → ℝ := fun j ↦ t j.castSucc
    let φ_init : Fin n → ℝ → ℝ := fun k ↦ φ k.castSucc
    let S_init : ℝ × ℝ → ℝ := fun z ↦
      ∑ k : Fin n, if z.1 ∈ Ioc (t_init k.castSucc) (t_init k.succ) then φ_init k z.2 else 0
    let S_last : ℝ × ℝ → ℝ := fun z ↦
      if t (Fin.last n).castSucc < z.1 ∧ z.1 ≤ t (Fin.last n).succ
      then φ (Fin.last n) z.2 else 0
    have hS_split : (fun z : ℝ × ℝ ↦ ∑ k : Fin (n + 1), term k z) = S_init + S_last := by
      ext z; rw [Pi.add_apply, Fin.sum_univ_castSucc]; rfl
    have hS_init_lp : MemLp S_init 2 ν :=
      (whiteNoise_finset_sum hW_map_zero hW_add Finset.univ
        (fun k : Fin n ↦ term k.castSucc) (fun k _ ↦ hterm_lp k.castSucc)).1
    have hS_last_lp : MemLp S_last 2 ν := memLp_two_rect_spaceTime (hφ (Fin.last n))
    have ht_mono_all : ∀ {i j : Fin (n + 2)}, i ≤ j → t i ≤ t j := by
      have hstep : ∀ (a b : ℕ) (ha : a < n + 2) (hb : b < n + 2), a ≤ b →
          t ⟨a, ha⟩ ≤ t ⟨b, hb⟩ := by
        intro a b ha hb hab
        induction b with
        | zero =>
          have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
          subst ha0; exact le_rfl
        | succ b ihb =>
          by_cases hlt : a ≤ b
          · exact (ihb (by omega) hlt).trans (hmono ⟨b, by omega⟩)
          · have heq : a = b + 1 := by omega
            subst heq; exact le_rfl
      intro i j hij; exact hstep i.val j.val i.isLt j.isLt hij
    have ht_last_ge : s ≤ t (Fin.last n).castSucc := by
      rw [← ht0]; exact ht_mono_all (Fin.zero_le _)
    have hS_init_supp : ∀ z : ℝ × ℝ, t (Fin.last n).castSucc < z.1 → S_init z = 0 := by
      intro z hz
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hmem ↦ ?_
      have hle : t_init k.succ ≤ t (Fin.last n).castSucc :=
        ht_mono_all (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k.succ))
      linarith [hmem.2]
    obtain ⟨U, hUm, hUae⟩ := hcausal (t (Fin.last n).castSucc) (hs.trans ht_last_ge)
      S_init hS_init_lp hS_init_supp
    let Y' : Ω → ℂ := fun om ↦ Y om * Complex.exp (Complex.I * (U om : ℂ))
    have hY'm : Measurable[ℱ (t (Fin.last n).castSucc)] Y' :=
      (hYm.mono (ℱ.mono ht_last_ge) le_rfl).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp hUm)))
    have hY'bd : ∀ om, ‖Y' om‖ ≤ max CY 0 := fun om ↦ by
      dsimp only [Y']
      rw [norm_mul, show Complex.I * (U om : ℂ) = (U om : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (hYbd om).trans (le_max_left _ _)
    have hrect := hrect_cf (t (Fin.last n).castSucc) (t (Fin.last n).succ)
      (hs.trans ht_last_ge) (hmono (Fin.last n)) (φ (Fin.last n)) (hφ (Fin.last n))
      Y' (max CY 0) hY'm hY'bd
    have hae_lhs : (fun om ↦ Y om * Complex.exp (Complex.I * (W (S_init + S_last) om : ℂ))) =ᵐ[μ]
        fun om ↦ Y' om * Complex.exp (Complex.I * (W S_last om : ℂ)) := by
      filter_upwards [hW_add S_init S_last hS_init_lp hS_last_lp, hUae] with om h1 h2
      dsimp only [Y']
      rw [h1, Pi.add_apply, h2, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hae_Y' : Y' =ᵐ[μ] fun om ↦ Y om * Complex.exp (Complex.I * (W S_init om : ℂ)) := by
      filter_upwards [hUae] with om hom; dsimp only [Y']; rw [hom]
    have hih := ih s hs t_init ht0 (fun k ↦ hmono k.castSucc) φ_init (fun k ↦ hφ k.castSucc)
      Y CY hYm hYbd
    have hsq_add : ∫ z, (S_init + S_last) z ^ 2 ∂ν =
        (∫ z, S_init z ^ 2 ∂ν) + ∫ z, S_last z ^ 2 ∂ν := by
      have hpt : (fun z ↦ (S_init + S_last) z ^ 2) = fun z ↦ S_init z ^ 2 + S_last z ^ 2 := by
        ext z; rw [Pi.add_apply]
        by_cases hz : t (Fin.last n).castSucc < z.1
        · rw [hS_init_supp z hz]; ring
        · have hl0 : S_last z = 0 := ite_eq_right fun h ↦ hz h.1
          rw [hl0]; ring
      rw [hpt, integral_add hS_init_lp.integrable_sq hS_last_lp.integrable_sq]
    change ∫ om, Y om * Complex.exp (Complex.I * (W (fun z ↦ ∑ k : Fin (n + 1), term k z) om :
        ℂ)) ∂μ = _
    rw [hS_split, integral_congr_ae hae_lhs, hrect, integral_congr_ae hae_Y', hih,
      mul_assoc, ← Complex.exp_add, hsq_add]
    congr 2; push_cast; ring

private lemma master_condCharFun_of_rect_condCharFun [IsProbabilityMeasure μ]
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hWm : ∀ ψ, Measurable (W ψ))
    (hW_lp : ∀ ψ, MemLp (W ψ) 2 μ)
    (hW_map_zero : W 0 =ᵐ[μ] 0)
    (hW_add : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure →
      MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure → W (ψ₁ + ψ₂) =ᵐ[μ] W ψ₁ + W ψ₂)
    (hW_smul : ∀ (c : ℝ) ψ, MemLp ψ 2 posHalfLineSpaceTimeMeasure → W (c • ψ) =ᵐ[μ] c • W ψ)
    (hW_mul : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure →
      MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure →
      ∫ om, W ψ₁ om * W ψ₂ om ∂μ = ∫ z, ψ₁ z * ψ₂ z ∂posHalfLineSpaceTimeMeasure)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hrect_cf : ∀ (s t : ℝ), 0 ≤ s → s ≤ t → ∀ φ : ℝ → ℝ, MemLp φ 2 (volume : Measure ℝ) →
      ∀ (Y : Ω → ℂ) (CY : ℝ), Measurable[ℱ s] Y → (∀ om, ‖Y om‖ ≤ CY) →
      let ψ : ℝ × ℝ → ℝ := fun z ↦ if s < z.1 ∧ z.1 ≤ t then φ z.2 else 0
      ∫ om, Y om * Complex.exp (Complex.I * (W ψ om : ℂ)) ∂μ =
        (∫ om, Y om ∂μ) *
          Complex.exp (-(1 / 2 : ℂ) * ((∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure : ℝ) : ℂ)))
    (s : ℝ) (hs : 0 ≤ s) (ψ : ℝ × ℝ → ℝ) (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ s → ψ z = 0)
    (Y : Ω → ℂ) (CY : ℝ) (hYm : Measurable[ℱ s] Y) (hYbd : ∀ om, ‖Y om‖ ≤ CY) :
    ∫ om, Y om * Complex.exp (Complex.I * (W ψ om : ℂ)) ∂μ =
      (∫ om, Y om ∂μ) *
        Complex.exp (-(1 / 2 : ℂ) * ((∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure : ℝ) : ℂ)) := by
  let ν := posHalfLineSpaceTimeMeasure
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  let f_rhs : ℝ → ℂ := fun r ↦ (∫ om, Y om ∂μ) * Complex.exp (-(1 / 2 : ℂ) * (r : ℂ))
  have hf_cont : Continuous f_rhs :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  obtain ⟨δ_r, hδ_r, hcont_r⟩ := Metric.continuousAt_iff.mp
    (hf_cont.continuousAt (x := ∫ z, ψ z ^ 2 ∂ν)) (ε / 2) (by linarith)
  let Mψ : ℝ := √(∫ z, ψ z ^ 2 ∂ν)
  let CY' : ℝ := max CY 0
  let δ : ℝ := min (min (ε / (2 * (CY' + 1))) 1) (δ_r / (2 * Mψ + 2))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) zero_lt_one) (by positivity)
  obtain ⟨b, m, φ, hs_lt_b, hφ_lp, happrox⟩ :=
    exists_time_step_approx_L2 hs hψ hsupp (show 0 < δ ^ 2 by positivity)
  let t : Fin (m + 2) → ℝ := fun k ↦ s + (k.val : ℝ) * (b - s) / (m + 1 : ℝ)
  let S : ℝ × ℝ → ℝ := fun z ↦
    ∑ k : Fin (m + 1), if z.1 ∈ Ioc (t k.castSucc) (t k.succ) then φ k z.2 else 0
  have hS_lp : MemLp S 2 ν :=
    (whiteNoise_finset_sum hW_map_zero hW_add Finset.univ
      (fun (k : Fin (m + 1)) (z : ℝ × ℝ) ↦
        if z.1 ∈ Ioc (t k.castSucc) (t k.succ) then φ k z.2 else 0) fun k _ ↦
      (memLp_two_rect_spaceTime (a := t k.castSucc) (b := t k.succ) (hφ_lp k)).ae_eq
        (.of_forall fun z ↦ by
          dsimp only
          by_cases h : z.1 ∈ Ioc (t k.castSucc) (t k.succ)
          · rw [ite_eq_left (mem_Ioc.mp h), ite_eq_left h]
          · rw [ite_eq_right (fun hc ↦ h (mem_Ioc.mpr hc)), ite_eq_right h])).1
  have hS_cf : ∫ om, Y om * Complex.exp (Complex.I * (W S om : ℂ)) ∂μ = f_rhs (∫ z, S z ^ 2 ∂ν) :=
    step_condCharFun_of_rect_condCharFun hW_map_zero hW_add hcausal hrect_cf
      (m + 1) s hs t (by simp [t]) (fun k ↦ by
      dsimp only [t, Fin.val_succ, Fin.val_castSucc]
      have hle : (k.val : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k.val
      linarith [div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hs_lt_b.le))
        (show (0 : ℝ) ≤ m + 1 by positivity)]) φ hφ_lp Y CY hYm hYbd
  have hdiff_L2 : ∫ z, (ψ z - S z) ^ 2 ∂ν ≤ δ ^ 2 := happrox
  have hint_Ye : ∀ χ : ℝ × ℝ → ℝ, Integrable
      (fun om ↦ Y om * Complex.exp (Complex.I * (W χ om : ℂ))) μ := fun χ ↦
    Integrable.of_bound
      ((hYm.mono (ℱ.le s) le_rfl).aestronglyMeasurable.mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (hWm χ)))).aestronglyMeasurable) CY' (.of_forall fun om ↦ by
        rw [norm_mul, show Complex.I * (W χ om : ℂ) = (W χ om : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hYbd om).trans (le_max_left _ _))
  have hlhs_dist : dist (∫ om, Y om * Complex.exp (Complex.I * (W ψ om : ℂ)) ∂μ)
      (∫ om, Y om * Complex.exp (Complex.I * (W S om : ℂ)) ∂μ) ≤ ε / 2 := by
    rw [dist_eq_norm, ← integral_sub (hint_Ye ψ) (hint_Ye S)]
    have hcs : ∫ om, |W ψ om - W S om| ∂μ ≤ δ := by
      have hsq : ∫ om, (W ψ om - W S om) ^ 2 ∂μ ≤ δ ^ 2 := by
        have hae : (fun om ↦ (W ψ om - W S om) ^ 2) =ᵐ[μ]
            fun om ↦ W (ψ - S) om * W (ψ - S) om := by
          filter_upwards [whiteNoise_sub_ae hW_add hW_smul hψ hS_lp] with om hom
          rw [hom, Pi.sub_apply]; ring
        rw [integral_congr_ae hae, hW_mul _ _ (hψ.sub hS_lp) (hψ.sub hS_lp)]
        simpa only [Pi.sub_apply, sq] using hdiff_L2
      have h1 : (∫ om, |W ψ om - W S om| ∂μ) ^ 2 ≤ ∫ om, (W ψ om - W S om) ^ 2 ∂μ := by
        have hnorm := integral_mul_le_sqrt_sq (ν := μ)
          (f := fun _ : Ω ↦ (1 : ℝ)) (g := fun om ↦ |W ψ om - W S om|)
          (memLp_const 1) ((hW_lp ψ).sub (hW_lp S)).norm
        simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
          Real.sqrt_one, sq_abs] at hnorm
        have hsq' := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hnorm 2
        rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq'
      nlinarith [integral_nonneg (μ := μ) fun om ↦ abs_nonneg (W ψ om - W S om), h1, hsq, hδ_pos]
    have hbound : ‖∫ om, (Y om * Complex.exp (Complex.I * (W ψ om : ℂ)) -
        Y om * Complex.exp (Complex.I * (W S om : ℂ))) ∂μ‖ ≤
          CY' * ∫ om, |W ψ om - W S om| ∂μ := by
      calc ‖∫ om, (Y om * Complex.exp (Complex.I * (W ψ om : ℂ)) -
            Y om * Complex.exp (Complex.I * (W S om : ℂ))) ∂μ‖
          ≤ ∫ om, ‖Y om * Complex.exp (Complex.I * (W ψ om : ℂ)) -
              Y om * Complex.exp (Complex.I * (W S om : ℂ))‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ om, CY' * |W ψ om - W S om| ∂μ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              ((((hW_lp ψ).sub (hW_lp S)).integrable one_le_two).norm.const_mul CY')
              (.of_forall fun om ↦ ?_)
            dsimp only; rw [← mul_sub, norm_mul]
            exact mul_le_mul ((hYbd om).trans (le_max_left _ _))
              (norm_exp_I_mul_sub_exp_I_mul_le _ _) (norm_nonneg _) (le_max_right _ _)
        _ = CY' * ∫ om, |W ψ om - W S om| ∂μ := integral_const_mul _ _
    have hδ_le : δ ≤ ε / (2 * (CY' + 1)) := (min_le_left _ _).trans (min_le_left _ _)
    have hCY'_nn : 0 ≤ CY' := le_max_right _ _
    have hpos : 0 < 2 * (CY' + 1) := by positivity
    calc ‖∫ om, (Y om * Complex.exp (Complex.I * (W ψ om : ℂ)) -
          Y om * Complex.exp (Complex.I * (W S om : ℂ))) ∂μ‖
        ≤ CY' * ∫ om, |W ψ om - W S om| ∂μ := hbound
      _ ≤ CY' * δ := mul_le_mul_of_nonneg_left hcs hCY'_nn
      _ ≤ (CY' + 1) * (ε / (2 * (CY' + 1))) :=
          mul_le_mul (by linarith) hδ_le hδ_pos.le (by positivity)
      _ = ε / 2 := by field_simp
  have hrhs_dist : dist (f_rhs (∫ z, S z ^ 2 ∂ν)) (f_rhs (∫ z, ψ z ^ 2 ∂ν)) < ε / 2 := by
    refine hcont_r ?_
    rw [Real.dist_eq]
    have hS_norm : √(∫ z, S z ^ 2 ∂ν) ≤ Mψ + δ := by
      have htri : ‖hS_lp.toLp S‖ ≤ ‖hψ.toLp ψ‖ + ‖(hψ.sub hS_lp).toLp (ψ - S)‖ := by
        have hsub : hS_lp.toLp S = hψ.toLp ψ - (hψ.sub hS_lp).toLp (ψ - S) := by
          refine Lp.ext ?_
          filter_upwards [hS_lp.coeFn_toLp,
            Lp.coeFn_sub (hψ.toLp ψ) ((hψ.sub hS_lp).toLp (ψ - S)),
            hψ.coeFn_toLp, (hψ.sub hS_lp).coeFn_toLp] with z h1 h2 h3 h4
          rw [h1, h2, Pi.sub_apply, h3, h4, Pi.sub_apply]; ring
        rw [hsub]; exact norm_sub_le _ _
      have h1 : ‖hS_lp.toLp S‖ = √(∫ z, S z ^ 2 ∂ν) := by
        rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_integral_sq]
        congr 1; exact integral_congr_ae (hS_lp.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
      have h2 : ‖hψ.toLp ψ‖ = Mψ := by
        rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_integral_sq]
        congr 1; exact integral_congr_ae (hψ.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
      have h3 : ‖(hψ.sub hS_lp).toLp (ψ - S)‖ ≤ δ := by
        have hsq : ‖(hψ.sub hS_lp).toLp (ψ - S)‖ ^ 2 ≤ δ ^ 2 := by
          rw [lp_norm_sq_eq_integral_sq]
          have hae : (fun z ↦ ((hψ.sub hS_lp).toLp (ψ - S) z) ^ 2) =ᵐ[ν]
              fun z ↦ (ψ z - S z) ^ 2 :=
            (hψ.sub hS_lp).coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz, Pi.sub_apply]
          rwa [integral_congr_ae hae]
        nlinarith [norm_nonneg ((hψ.sub hS_lp).toLp (ψ - S))]
      linarith
    have habs : |∫ z, S z ^ 2 ∂ν - ∫ z, ψ z ^ 2 ∂ν| ≤ δ * (2 * Mψ + δ) := by
      rw [← integral_sub hS_lp.integrable_sq hψ.integrable_sq]
      calc |∫ z, (S z ^ 2 - ψ z ^ 2) ∂ν|
          ≤ ∫ z, |S z ^ 2 - ψ z ^ 2| ∂ν := abs_integral_le_integral_abs
        _ = ∫ z, |ψ z - S z| * |ψ z + S z| ∂ν := by
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp only
            rw [← abs_mul, show (ψ z - S z) * (ψ z + S z) = -(S z ^ 2 - ψ z ^ 2) by ring, abs_neg]
        _ ≤ √(∫ z, (ψ z - S z) ^ 2 ∂ν) * √(∫ z, (ψ z + S z) ^ 2 ∂ν) := by
            simpa only [Real.norm_eq_abs, Pi.sub_apply, Pi.add_apply, sq_abs] using
              integral_mul_le_sqrt_sq (ν := ν) ((hψ.sub hS_lp).norm) ((hψ.add hS_lp).norm)
        _ ≤ δ * (2 * Mψ + δ) := by
            have hA : √(∫ z, (ψ z - S z) ^ 2 ∂ν) ≤ δ :=
              (Real.sqrt_le_sqrt hdiff_L2).trans_eq (Real.sqrt_sq hδ_pos.le)
            have hB : √(∫ z, (ψ z + S z) ^ 2 ∂ν) ≤ 2 * Mψ + δ := by
              have htri := norm_add_le (hψ.toLp ψ) (hS_lp.toLp S)
              have h1 : ‖hψ.toLp ψ + hS_lp.toLp S‖ = √(∫ z, (ψ z + S z) ^ 2 ∂ν) := by
                rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_integral_sq]
                congr 1; refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_add (hψ.toLp ψ) (hS_lp.toLp S), hψ.coeFn_toLp,
                  hS_lp.coeFn_toLp] with z ha h1 h2; rw [ha, Pi.add_apply, h1, h2]
              have h2 : ‖hψ.toLp ψ‖ = Mψ := by
                rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_integral_sq]
                congr 1
                exact integral_congr_ae (hψ.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
              have h3 : ‖hS_lp.toLp S‖ = √(∫ z, S z ^ 2 ∂ν) := by
                rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_integral_sq]
                congr 1
                exact integral_congr_ae (hS_lp.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
              linarith
            exact mul_le_mul hA hB (Real.sqrt_nonneg _) hδ_pos.le
    have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le2 : δ ≤ δ_r / (2 * Mψ + 2) := min_le_right _ _
    have hposM : 0 < 2 * Mψ + 2 := by positivity
    calc |∫ z, S z ^ 2 ∂ν - ∫ z, ψ z ^ 2 ∂ν| ≤ δ * (2 * Mψ + δ) := habs
      _ < δ * (2 * Mψ + 2) := mul_lt_mul_of_pos_left (by linarith) hδ_pos
      _ ≤ (δ_r / (2 * Mψ + 2)) * (2 * Mψ + 2) :=
          mul_le_mul_of_nonneg_right hδ_le2 hposM.le
      _ = δ_r := div_mul_cancel₀ _ hposM.ne'
  calc dist (∫ om, Y om * Complex.exp (Complex.I * (W ψ om : ℂ)) ∂μ) (f_rhs (∫ z, ψ z ^ 2 ∂ν))
      ≤ dist (∫ om, Y om * Complex.exp (Complex.I * (W ψ om : ℂ)) ∂μ)
          (∫ om, Y om * Complex.exp (Complex.I * (W S om : ℂ)) ∂μ) +
        dist (∫ om, Y om * Complex.exp (Complex.I * (W S om : ℂ)) ∂μ) (f_rhs (∫ z, ψ z ^ 2 ∂ν)) :=
          dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hlhs_dist (by rw [hS_cf]; exact hrhs_dist.le)
    _ = ε := add_halves ε

/-- **White noise and future independence from one-step conditional characteristic functions**:
if a linear $L^2$-isometric causal random linear functional `W` satisfies the Gaussian conditional
characteristic-function identity on all space-time rectangles `(s, t] × φ`, then `W` is a
space-time white noise (`IsLineSpaceTimeWhiteNoise μ W`) with increments independent of the past
filtration `ℱ`. -/
theorem whiteNoise_and_indep_of_rect_condCharFun [IsProbabilityMeasure μ]
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hWm : ∀ ψ, Measurable (W ψ))
    (hW_lp : ∀ ψ, MemLp (W ψ) 2 μ)
    (hW_zero_nonLp : ∀ ψ, ¬ MemLp ψ 2 posHalfLineSpaceTimeMeasure → W ψ = 0)
    (hW_map_zero : W 0 =ᵐ[μ] 0)
    (hW_add : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure →
      MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure → W (ψ₁ + ψ₂) =ᵐ[μ] W ψ₁ + W ψ₂)
    (hW_smul : ∀ (c : ℝ) ψ, MemLp ψ 2 posHalfLineSpaceTimeMeasure → W (c • ψ) =ᵐ[μ] c • W ψ)
    (hW_int0 : ∀ ψ, MemLp ψ 2 posHalfLineSpaceTimeMeasure → ∫ om, W ψ om ∂μ = 0)
    (hW_mul : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure →
      MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure →
      ∫ om, W ψ₁ om * W ψ₂ om ∂μ = ∫ z, ψ₁ z * ψ₂ z ∂posHalfLineSpaceTimeMeasure)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hrect_cf : ∀ (s t : ℝ), 0 ≤ s → s ≤ t → ∀ φ : ℝ → ℝ, MemLp φ 2 (volume : Measure ℝ) →
      ∀ (Y : Ω → ℂ) (CY : ℝ), Measurable[ℱ s] Y → (∀ om, ‖Y om‖ ≤ CY) →
      let ψ : ℝ × ℝ → ℝ := fun z ↦ if s < z.1 ∧ z.1 ≤ t then φ z.2 else 0
      ∫ om, Y om * Complex.exp (Complex.I * (W ψ om : ℂ)) ∂μ =
        (∫ om, Y om ∂μ) *
          Complex.exp (-(1 / 2 : ℂ) * ((∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure : ℝ) : ℂ))) :
    IsLineSpaceTimeWhiteNoise μ W ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
        (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) →
        ∀ A : Set Ω, MeasurableSet[ℱ t] A →
          IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ) := by
  classical
  let ν := posHalfLineSpaceTimeMeasure
  have hW_ae_congr : ∀ ψ₁ ψ₂, MemLp ψ₁ 2 ν → MemLp ψ₂ 2 ν → ψ₁ =ᵐ[ν] ψ₂ → W ψ₁ =ᵐ[μ] W ψ₂ :=
    fun _ _ h₁ h₂ hae ↦ whiteNoise_ae_congr hW_lp hW_add hW_smul hW_mul h₁ h₂ hae
  have hmaster_cf := master_condCharFun_of_rect_condCharFun hWm hW_lp hW_map_zero hW_add hW_smul
    hW_mul hcausal hrect_cf
  -- Step 3: Every 1D marginal W ψ is centered Gaussian with variance ∫ ψ^2 ∂ν
  have hgauss_1d : ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 ν →
      μ.map (W ψ) = gaussianReal 0
        (NNReal.mk (∫ z, ψ z ^ 2 ∂ν) (integral_nonneg fun _ ↦ sq_nonneg _)) := by
    intro ψ hψ
    apply Measure.ext_of_charFun
    ext θ
    rw [charFun_apply_real, integral_map (hWm ψ).aemeasurable (by fun_prop), charFun_gaussianReal]
    let ψpos : ℝ × ℝ → ℝ := fun z ↦ if 0 < z.1 then θ * ψ z else 0
    have hψpos_ae : (θ • ψ) =ᵐ[ν] ψpos := by
      have hae : ∀ᵐ z ∂ν, 0 < z.1 := by
        dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
        have h1 : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))), 0 < r :=
          ae_restrict_mem measurableSet_Ioi
        exact Measure.quasiMeasurePreserving_fst.ae h1
      filter_upwards [hae] with z hz; simp [ψpos, hz]
    have hψpos_lp : MemLp ψpos 2 ν := (hψ.const_smul θ).ae_eq hψpos_ae
    have hW_eq : (fun om ↦ Complex.exp ((θ : ℂ) * (W ψ om : ℂ) * Complex.I)) =ᵐ[μ]
        fun om ↦ (1 : ℂ) * Complex.exp (Complex.I * (W ψpos om : ℂ)) := by
      filter_upwards [(hW_smul θ ψ hψ).symm.trans (hW_ae_congr (θ • ψ) ψpos
        (hψ.const_smul θ) hψpos_lp hψpos_ae)] with om hom
      rw [one_mul]; congr 1
      have h' : θ * W ψ om = W ψpos om := hom
      rw [← h']; push_cast; ring
    rw [integral_congr_ae hW_eq, hmaster_cf 0 le_rfl ψpos hψpos_lp
      (fun z hz ↦ ite_eq_right (not_lt.mpr hz)) (fun _ ↦ (1 : ℂ)) 1 measurable_const
      (fun _ ↦ by norm_num)]
    have hsq_eq : ∫ z, ψpos z ^ 2 ∂ν = θ ^ 2 * ∫ z, ψ z ^ 2 ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hψpos_ae.symm.mono fun z hz ↦ ?_)
      dsimp only; rw [hz, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsq_eq, integral_const, probReal_univ, one_smul, one_mul]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mk]
    congr 1; push_cast; ring
  -- Step 4: Joint Gaussianity via isGaussian_of_map_eq_gaussianReal + future independence
  refine ⟨⟨⟨fun I ↦ ⟨(Measurable.of_eval fun i : I ↦ hWm i.val).aemeasurable, ?_⟩⟩,
      hW_map_zero, hW_add, hW_smul, hW_int0, hW_mul⟩, ?_⟩
  · refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    let I_lp : Finset I := Finset.univ.filter fun i : I ↦ MemLp i.val 2 ν
    let ψL : ℝ × ℝ → ℝ := fun z ↦ ∑ i ∈ I_lp, L (Pi.single i 1) * i.val z
    obtain ⟨hψL_lp, hψL_sum⟩ := whiteNoise_finset_sum hW_map_zero hW_add I_lp
      (fun i : I ↦ L (Pi.single i 1) • i.val)
      fun i hi ↦ ((Finset.mem_filter.mp hi).2).const_smul _
    have hψL_eq : ψL = fun z ↦ ∑ i ∈ I_lp, (L (Pi.single i 1) • i.val) z := by
      ext z; simp [ψL]
    have hL_ae : (fun om ↦ L (I.restrict (W · om))) =ᵐ[μ] W ψL := by
      have hdecomp : ∀ om, L (I.restrict (W · om)) =
          ∑ i ∈ I_lp, L (Pi.single i 1) * W i.val om := by
        intro om
        have hx : I.restrict (W · om) = ∑ i : I, W i.val om • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hx, map_sum]
        have hsum_eq : ∑ i : I, L (W i.val om • Pi.single i (1 : ℝ)) =
            ∑ i ∈ I_lp, L (W i.val om • Pi.single i (1 : ℝ)) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have hnot : ¬ MemLp i.val 2 ν := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hW_zero_nonLp i.val hnot, Pi.zero_apply, zero_smul, map_zero]
        rw [hsum_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hsm_all : ∀ᵐ om ∂μ, ∀ i ∈ I_lp,
          W (L (Pi.single i 1) • i.val) om = L (Pi.single i 1) * W i.val om :=
        (Filter.eventually_all_finset I_lp).mpr fun i hi ↦
          hW_smul _ i.val (Finset.mem_filter.mp hi).2
      filter_upwards [hψL_sum, hsm_all] with om h1 h2
      rw [hdecomp om, hψL_eq, h1]
      exact Finset.sum_congr rfl fun i hi ↦ (h2 i hi).symm
    have hres_m : Measurable (fun om : Ω ↦ I.restrict (W · om)) :=
      Measurable.of_eval fun i : I ↦ hWm i.val
    refine ⟨0, NNReal.mk (∫ z, ψL z ^ 2 ∂ν) (integral_nonneg fun _ ↦ sq_nonneg _), ?_⟩
    rw [Measure.map_map L.continuous.measurable hres_m]
    exact (Measure.map_congr hL_ae).trans (hgauss_1d ψL (hψL_eq ▸ hψL_lp))
  · intro t ht ψ hψ hsupp A hA
    have hmap_eq : (μ.restrict A).map (W ψ) = (μ A) • μ.map (W ψ) := by
      have : IsFiniteMeasure ((μ A) • μ.map (W ψ)) := ⟨by simp [smul_apply]⟩
      apply Measure.ext_of_charFun
      ext θ
      rw [charFun_apply_real, integral_map (hWm ψ).aemeasurable (by fun_prop),
        charFun_apply_real, integral_smul_measure, ← charFun_apply_real,
        hgauss_1d ψ hψ, charFun_gaussianReal]
      rw [← integral_indicator (ℱ.le t A hA)]
      let Y : Ω → ℂ := A.indicator fun _ ↦ (1 : ℂ)
      have hYm : Measurable[ℱ t] Y := measurable_const.indicator hA
      have hae : A.indicator (fun om ↦ Complex.exp ((θ : ℂ) * (W ψ om : ℂ) * Complex.I)) =ᵐ[μ]
          fun om ↦ Y om * Complex.exp (Complex.I * (W (θ • ψ) om : ℂ)) := by
        filter_upwards [hW_smul θ ψ hψ] with om hom
        dsimp only [Y]
        have h' : W (θ • ψ) om = θ * W ψ om := hom
        by_cases h : om ∈ A
        · rw [indicator_of_mem h, indicator_of_mem h, one_mul, h']; congr 1; push_cast; ring
        · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
      rw [integral_congr_ae hae, hmaster_cf t ht (θ • ψ) (hψ.const_smul θ)
        (fun z hz ↦ by simp [hsupp z hz]) Y 1 hYm (fun om ↦ by
          dsimp only [Y]; by_cases h : om ∈ A <;> simp [h])]
      have hsq_eq : ∫ z, (θ • ψ) z ^ 2 ∂ν = θ ^ 2 * ∫ z, ψ z ^ 2 ∂ν := by
        rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun z ↦ by simp; ring)
      have hY_int : ∫ om, Y om ∂μ = ((μ A).toReal : ℂ) := by
        dsimp only [Y]
        rw [integral_indicator (ℱ.le t A hA), setIntegral_const, Measure.real_def,
          Complex.real_smul, mul_one]
      rw [hsq_eq, hY_int]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mk,
        Complex.real_smul]
      congr 2; push_cast; ring
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro B C hB hC
    have h1 : ∀ S : Set Ω, S = A → μ (W ψ ⁻¹' B ∩ S) = μ (W ψ ⁻¹' B) * μ S := by
      rintro _ rfl
      have hB' := congrArg (fun ρ : Measure ℝ ↦ ρ B) hmap_eq
      simp only [Measure.map_apply (hWm ψ) hB, Measure.restrict_apply (hB.preimage (hWm ψ)),
        smul_apply, smul_eq_mul] at hB'
      rw [hB', mul_comm]
    by_cases h0 : (0 : ℝ) ∈ C <;> by_cases h1C : (1 : ℝ) ∈ C
    · have hpre : (A.indicator fun _ ↦ (1 : ℝ)) ⁻¹' C = univ := by
        ext om; by_cases h : om ∈ A <;> simp [h, h0, h1C]
      rw [hpre, inter_univ, measure_univ, mul_one]
    · have hpre : (A.indicator fun _ ↦ (1 : ℝ)) ⁻¹' C = Aᶜ := by
        ext om; by_cases h : om ∈ A <;> simp [h, h0, h1C]
      rw [hpre]
      have htot : μ (W ψ ⁻¹' B ∩ A) + μ (W ψ ⁻¹' B ∩ Aᶜ) = μ (W ψ ⁻¹' B) := by
        rw [← measure_union
          (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right)
          ((hB.preimage (hWm ψ)).inter (ℱ.le t A hA).compl),
          ← inter_union_distrib_left, union_compl_self, inter_univ]
      have hA_compl : μ A + μ Aᶜ = 1 := by
        rw [← measure_union disjoint_compl_right (ℱ.le t A hA).compl,
          union_compl_self, measure_univ]
      have hmulA := h1 A rfl
      have hfin : μ (W ψ ⁻¹' B ∩ A) ≠ ⊤ := measure_ne_top _ _
      have hrhs : μ (W ψ ⁻¹' B) * μ A + μ (W ψ ⁻¹' B) * μ Aᶜ = μ (W ψ ⁻¹' B) := by
        rw [← mul_add, hA_compl, mul_one]
      rw [hmulA] at htot
      exact (ENNReal.add_right_inj (by rw [← hmulA]; exact hfin)).mp (htot.trans hrhs.symm)
    · have hpre : (A.indicator fun _ ↦ (1 : ℝ)) ⁻¹' C = A := by
        ext om; by_cases h : om ∈ A <;> simp [h, h0, h1C]
      rw [hpre]; exact h1 A rfl
    · have hpre : (A.indicator fun _ ↦ (1 : ℝ)) ⁻¹' C = ∅ := by
        ext om; by_cases h : om ∈ A <;> simp [h, h0, h1C]
      rw [hpre, inter_empty, measure_empty, mul_zero]

end LevyWhiteNoiseCore

end ProbabilityTheory
