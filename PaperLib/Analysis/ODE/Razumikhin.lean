module

public import PaperLib.Analysis.ODE.Halanay

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dini Calculus for Pointwise Suprema and Razumikhin-Type Delay Stability Theorems

This module develops right Dini derivative calculus for absolute values, finite pointwise maxima,
and finite-dimensional $L^\infty$ (`Pi`) norms, proves barrier-free monotonicity, strict decrease,
and sign-unrestricted exponential decay criteria via `Real.upperRightDini`, and establishes the
general Razumikhin trapping, window-supremum nonincrease, and asymptotic convergence theorems for
delayed differential inequalities on `[−τ, ∞)`.

## Main declarations

* `namespace Real` (Dini calculus for `abs`, finite suprema, and `Pi` norms):
  `Real.upperRightDini_comp_add_left`, `Real.hasDerivWithinAt_abs_of_pos`,
  `Real.hasDerivWithinAt_abs_of_neg`, `Real.hasDerivWithinAt_abs_of_zero`,
  `Real.upperRightDini_abs_of_zero`, `Real.upperRightDini_abs_eq`,
  `Real.upperRightDini_finset_sup'_le`, `Real.upperRightDini_finset_sup'_abs_le`,
  `Real.upperRightDini_pi_norm_le`, `Real.upperRightDini_pi_norm_le_of_hasDerivWithinAt`.
* `namespace Real` (monotonicity, strict decrease, and exponential decay):
  `Real.upperRightDini_mul_le_of_hasDerivWithinAt`,
  `Real.antitoneOn_of_pos_of_upperRightDini_neg_Icc`, `Real.lt_of_pos_of_upperRightDini_neg_Ico`,
  `Real.strictAntiOn_of_upperRightDini_neg`, `Real.le_mul_exp_of_upperRightDini_le_neg_mul`.
* `namespace ODE` (delay window continuity and Razumikhin stability):
  `ODE.delayWindowSup_comp_add_left`, `ODE.continuousOn_delayWindowSup_Icc`,
  `ODE.continuousOn_delayWindowSup`, `ODE.le_of_delayWindowSup_razumikhin`,
  `ODE.antitoneOn_delayWindowSup_of_razumikhin`, `ODE.tendsto_zero_of_razumikhin`,
  `ODE.tendsto_zero_of_razumikhin_mul`.
* Witnesses and sharpness counterexamples: `ODE.razumikhin_exp_decay_witness`,
  `Real.upperRightDini_pi_norm_fin2_witness`, `ODE.razumikhin_weak_p_sharpness_counterexample`,
  `ODE.razumikhin_const_strict_trigger_counterexample`.

## References

* Luisa Estrada, Sasha Glendinning, Andrew Nugent, *Speaking of Opinions: Comparing Approaches
  to Modelling Opinion Manipulation*, arXiv:2601.07619 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

/-! ### Part 1: Right Dini Calculus for Absolute Values and Pointwise Suprema -/

namespace Real

/-- Translation invariance of `upperRightDini`: shifting the domain by `a` evaluates the upper
right Dini derivative at `a + t`. -/
theorem upperRightDini_comp_add_left (f : ℝ → ℝ) (a t : ℝ) :
    upperRightDini (fun s ↦ f (a + s)) t = upperRightDini f (a + t) := by
  have hm : Filter.map (fun y : ℝ ↦ a + y) (𝓝[>] t) = 𝓝[>] (a + t) := by
    simpa [image_const_add_Ioi, add_comm] using
      (Homeomorph.addLeft a).isEmbedding.map_nhdsWithin_eq (Set.Ioi t) t
  rw [upperRightDini_def, upperRightDini_def, ← hm]
  change Filter.limsSup (Filter.map (fun y ↦ ((slope (fun s ↦ f (a + s)) t y : ℝ) : EReal))
      (𝓝[>] t)) =
    Filter.limsSup (Filter.map (fun z ↦ ((slope f (a + t) z : ℝ) : EReal))
      (Filter.map (fun y ↦ a + y) (𝓝[>] t)))
  rw [Filter.map_map]
  congr 1; ext y; simp [Function.comp_def, slope_def_field]

/-- If `w` has right derivative `w'` within `Set.Ici t` at `t` and `0 < w t`, then `s ↦ |w s|` has
right derivative `w'` within `Set.Ici t` at `t`. -/
theorem hasDerivWithinAt_abs_of_pos {w : ℝ → ℝ} {t w' : ℝ}
    (hw : HasDerivWithinAt w w' (Set.Ici t) t) (hpos : 0 < w t) :
    HasDerivWithinAt (fun s ↦ |w s|) w' (Set.Ici t) t := by
  have hev : (fun s ↦ |w s|) =ᶠ[𝓝[Set.Ici t] t] w := by
    filter_upwards [hw.continuousWithinAt.eventually (lt_mem_nhds hpos)] with s hs
    exact abs_of_pos hs
  exact hw.congr_of_eventuallyEq hev (abs_of_pos hpos)

/-- If `w` has right derivative `w'` within `Set.Ici t` at `t` and `w t < 0`, then `s ↦ |w s|` has
right derivative `-w'` within `Set.Ici t` at `t`. -/
theorem hasDerivWithinAt_abs_of_neg {w : ℝ → ℝ} {t w' : ℝ}
    (hw : HasDerivWithinAt w w' (Set.Ici t) t) (hneg : w t < 0) :
    HasDerivWithinAt (fun s ↦ |w s|) (-w') (Set.Ici t) t := by
  have hev : (fun s ↦ |w s|) =ᶠ[𝓝[Set.Ici t] t] fun s ↦ -w s := by
    filter_upwards [hw.continuousWithinAt.eventually (gt_mem_nhds hneg)] with s hs
    exact abs_of_neg hs
  exact hw.neg.congr_of_eventuallyEq hev (abs_of_neg hneg)

/-- If `w` has right derivative `w'` within `Set.Ici t` at `t` and `w t = 0`, then `s ↦ |w s|` has
right derivative `|w'|` within `Set.Ici t` at `t`. -/
theorem hasDerivWithinAt_abs_of_zero {w : ℝ → ℝ} {t w' : ℝ}
    (hw : HasDerivWithinAt w w' (Set.Ici t) t) (hzero : w t = 0) :
    HasDerivWithinAt (fun s ↦ |w s|) |w'| (Set.Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hw ⊢
  have hdiff : Set.Ici t \ {t} = Set.Ioi t := by
    ext x; simp [lt_iff_le_and_ne]
  rw [hdiff] at hw ⊢
  refine (continuous_abs.tendsto w' |>.comp hw).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : t < y)
  have hpos : 0 < y - t := sub_pos.mpr hy
  simp only [Function.comp_def, slope_def_field, hzero, sub_zero, abs_zero, abs_div,
    abs_of_pos hpos]

/-- If `w` has right derivative `w'` within `Set.Ici t` at `t` and `w t = 0`, then
`upperRightDini (fun s ↦ |w s|) t = ((|w'| : ℝ) : EReal)`. -/
theorem upperRightDini_abs_of_zero {w : ℝ → ℝ} {t w' : ℝ}
    (hw : HasDerivWithinAt w w' (Set.Ici t) t) (hzero : w t = 0) :
    upperRightDini (fun s ↦ |w s|) t = ((|w'| : ℝ) : EReal) :=
  upperRightDini_eq_of_hasDerivWithinAt (hasDerivWithinAt_abs_of_zero hw hzero)

/-- Exact formula for `upperRightDini (fun s ↦ |w s|) t` whenever `w` admits a right derivative
`w'` within `Set.Ici t` at `t`. -/
theorem upperRightDini_abs_eq {w : ℝ → ℝ} {t w' : ℝ}
    (hw : HasDerivWithinAt w w' (Set.Ici t) t) :
    upperRightDini (fun s ↦ |w s|) t =
      ((if 0 < w t then w' else if w t < 0 then -w' else |w'| : ℝ) : EReal) := by
  split_ifs with hpos hneg
  · exact upperRightDini_eq_of_hasDerivWithinAt (hasDerivWithinAt_abs_of_pos hw hpos)
  · exact upperRightDini_eq_of_hasDerivWithinAt (hasDerivWithinAt_abs_of_neg hw hneg)
  · exact upperRightDini_abs_of_zero hw (le_antisymm (not_lt.mp hpos) (not_lt.mp hneg))

private lemma ereal_le_of_forall_coe_gt {x C : EReal}
    (h : ∀ B : ℝ, C < (B : EReal) → x ≤ (B : EReal)) : x ≤ C := by
  induction C using EReal.rec with
  | bot =>
    induction x using EReal.rec with
    | bot => exact le_rfl
    | coe r =>
      have h1 := h (r - 1) (EReal.bot_lt_coe _)
      rw [EReal.coe_le_coe_iff] at h1; linarith
    | top =>
      exact (not_le_of_gt (EReal.coe_lt_top 0) (h 0 (EReal.bot_lt_coe 0))).elim
  | coe c =>
    induction x using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      exact EReal.coe_le_coe_iff.mp (h (c + ε) (EReal.coe_lt_coe_iff.mpr (by linarith)))
    | top =>
      exact (not_le_of_gt (EReal.coe_lt_top (c + 1))
        (h (c + 1) (EReal.coe_lt_coe_iff.mpr (by linarith)))).elim
  | top => exact le_top

/-- **Active-index finite supremum Dini bound**: for a nonempty finite family of right-continuous
functions `g : ι → ℝ → ℝ`, if every active index achieving `M = s.sup' hs (fun j ↦ g j t)` has
`upperRightDini (g i) t ≤ C`, then the pointwise supremum also satisfies
`upperRightDini (fun u ↦ s.sup' hs (fun i ↦ g i u)) t ≤ C`. -/
theorem upperRightDini_finset_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℝ → ℝ} {t : ℝ} {C : EReal}
    (hcont : ∀ i ∈ s, ContinuousWithinAt (g i) (Set.Ici t) t)
    (hact : ∀ i ∈ s, g i t = s.sup' hs (fun j ↦ g j t) → upperRightDini (g i) t ≤ C) :
    upperRightDini (fun u ↦ s.sup' hs (fun i ↦ g i u)) t ≤ C := by
  set M : ℝ := s.sup' hs (fun j ↦ g j t)
  refine ereal_le_of_forall_coe_gt fun B hCB ↦ ?_
  have hall : ∀ i ∈ s, ∀ᶠ y in 𝓝[>] t, g i y ≤ M + B * (y - t) := by
    intro i hi
    by_cases hgi : g i t = M
    · have hlt : upperRightDini (g i) t < (B : EReal) := (hact i hi hgi).trans_lt hCB
      rw [upperRightDini_def] at hlt
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault),
        self_mem_nhdsWithin] with y hy (hty : t < y)
      have hslope : slope (g i) t y < B := EReal.coe_lt_coe_iff.mp hy
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hty)] at hslope
      linarith
    · have hlt : g i t < M :=
        lt_of_le_of_ne (Finset.le_sup' (f := fun j ↦ g j t) hi) hgi
      have hsub_cont : ContinuousWithinAt (fun y ↦ g i y - (M + B * (y - t))) (Set.Ioi t) t :=
        ((hcont i hi).mono Ioi_subset_Ici_self).sub
          (continuousWithinAt_const.add (continuousWithinAt_const.mul
            (continuousWithinAt_id.sub continuousWithinAt_const)))
      have hval : g i t - (M + B * (t - t)) < 0 := by simp [hlt]
      filter_upwards [hsub_cont.eventually (gt_mem_nhds hval)] with y hy
      linarith
  have hev : ∀ᶠ y in 𝓝[>] t, ∀ i ∈ s, g i y ≤ M + B * (y - t) :=
    (Finset.eventually_all s).mpr hall
  rw [upperRightDini_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev, self_mem_nhdsWithin] with y hy (hty : t < y)
  rw [EReal.coe_le_coe_iff, slope_def_field, div_le_iff₀ (sub_pos.mpr hty)]
  have hsup : s.sup' hs (fun i ↦ g i y) ≤ M + B * (y - t) := Finset.sup'_le hs _ hy
  linarith

/-- Active-index Dini upper bound for a finite supremum of absolute values
`u ↦ s.sup' hs (fun i ↦ |w i u|)`. -/
theorem upperRightDini_finset_sup'_abs_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ → ℝ} {t : ℝ} {C : EReal}
    (hcont : ∀ i ∈ s, ContinuousWithinAt (w i) (Set.Ici t) t)
    (hact : ∀ i ∈ s, |w i t| = s.sup' hs (fun j ↦ |w j t|) →
      upperRightDini (fun u ↦ |w i u|) t ≤ C) :
    upperRightDini (fun u ↦ s.sup' hs (fun i ↦ |w i u|)) t ≤ C :=
  upperRightDini_finset_sup'_le hs (g := fun i u ↦ |w i u|)
    (fun i hi ↦ continuous_abs.continuousAt.comp_continuousWithinAt (hcont i hi)) hact

private lemma pi_norm_eq_finset_sup'_abs {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ‖x‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) := by
  rw [Pi.norm_def]
  refine le_antisymm ?_ ?_
  · have hle : Finset.univ.sup (fun i ↦ ‖x i‖₊) ≤
        ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|),
          le_trans (abs_nonneg (x (Classical.arbitrary ι)))
            (Finset.le_sup' (f := fun i ↦ |x i|) (Finset.mem_univ _))⟩ := by
      refine Finset.sup_le fun i _ ↦ ?_
      change |x i| ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j|)
      exact Finset.le_sup' (f := fun j ↦ |x j|) (Finset.mem_univ i)
    exact NNReal.coe_le_coe.mpr hle
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    exact le_trans (by simp [Real.norm_eq_abs]) (norm_le_pi_norm x i)

/-- Active-coordinate Dini upper bound for the `L^∞` norm `u ↦ ‖w u‖` on `ι → ℝ`. -/
theorem upperRightDini_pi_norm_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ℝ → ι → ℝ} {t : ℝ} {C : EReal}
    (hcont : ∀ i : ι, ContinuousWithinAt (fun u ↦ w u i) (Set.Ici t) t)
    (hact : ∀ i : ι, |w t i| = ‖w t‖ → upperRightDini (fun u ↦ |w u i|) t ≤ C) :
    upperRightDini (fun u ↦ ‖w u‖) t ≤ C := by
  have heq : (fun u ↦ ‖w u‖) = fun u ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |w u i|) :=
    funext fun u ↦ pi_norm_eq_finset_sup'_abs (w u)
  rw [heq]
  exact upperRightDini_finset_sup'_abs_le Finset.univ_nonempty (w := fun i u ↦ w u i)
    (fun i _ ↦ hcont i) fun i _ hi ↦ hact i (by rwa [pi_norm_eq_finset_sup'_abs])

/-- Active-coordinate Dini upper bound for `u ↦ ‖w u‖` on `ι → ℝ` when each coordinate admits a
right derivative `w' i` within `Set.Ici t` at `t`. -/
theorem upperRightDini_pi_norm_le_of_hasDerivWithinAt {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ℝ → ι → ℝ} {w' : ι → ℝ} {t : ℝ} {C : EReal}
    (hderiv : ∀ i : ι, HasDerivWithinAt (fun u ↦ w u i) (w' i) (Set.Ici t) t)
    (hact : ∀ i : ι, |w t i| = ‖w t‖ →
      ((if 0 < w t i then w' i else if w t i < 0 then -w' i else |w' i| : ℝ) : EReal) ≤ C) :
    upperRightDini (fun u ↦ ‖w u‖) t ≤ C :=
  upperRightDini_pi_norm_le (fun i ↦ (hderiv i).continuousWithinAt) fun i hi ↦ by
    rw [upperRightDini_abs_eq (hderiv i)]
    exact hact i hi

/-! ### Part 2: Strict Decrease and Barrier-Free Exponential Decay via Dini Derivatives -/

private lemma exists_crossing_time_gt_Icc {w : ℝ → ℝ} {a b : ℝ}
    (hw_cont : ContinuousOn w (Set.Icc a b)) (hwa : w a < 0) (hwb : 0 < w b) (hab : a ≤ b) :
    ∃ tStar ∈ Set.Ico a b, w tStar = 0 ∧ (∀ t ∈ Set.Ico a tStar, w t ≤ 0) ∧
      (0 : EReal) ≤ upperRightDini w tStar := by
  let S : Set ℝ := {t ∈ Set.Icc a b | 0 < w t}
  have hS_ne : S.Nonempty := ⟨b, right_mem_Icc.mpr hab, hwb⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
  let tStar : ℝ := sInf S
  have htStar_ge : a ≤ tStar := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have htStar_le : tStar ≤ b := csInf_le hS_bdd ⟨right_mem_Icc.mpr hab, hwb⟩
  have htStar_mem : tStar ∈ Set.Icc a b := ⟨htStar_ge, htStar_le⟩
  have hw_le_left : ∀ t ∈ Set.Ico a tStar, w t ≤ 0 := fun t ⟨hta, htt⟩ ↦ by
    by_contra! hpos
    exact not_le_of_gt htt (csInf_le hS_bdd ⟨⟨hta, htt.le.trans htStar_le⟩, hpos⟩)
  have hw_tStar_le : w tStar ≤ 0 := by
    rcases htStar_ge.eq_or_lt with hzero | hpos
    · rw [← hzero]; exact hwa.le
    · have htend : Tendsto w (𝓝[<] tStar) (𝓝 (w tStar)) :=
        (hw_cont tStar htStar_mem).mono_left <| nhdsWithin_le_iff.mpr <|
          mem_of_superset (Ioo_mem_nhdsLT hpos) fun t ht ↦
            ⟨ht.1.le, ht.2.le.trans htStar_le⟩
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
      exact hw_le_left t ⟨ht.1.le, ht.2⟩
  have hw_tStar_ge : 0 ≤ w tStar := by
    by_contra! hneg
    have hmem : {t | w t < 0} ∈ 𝓝[Set.Icc a b] tStar :=
      (hw_cont tStar htStar_mem).eventually (gt_mem_nhds hneg)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right tStar hδ)
    have hy_ge : tStar ≤ y := csInf_le hS_bdd hyS
    have hy_ball : y ∈ Metric.ball tStar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)]; linarith
    exact not_lt_of_gt hyS.2 (hball ⟨hy_ball, hyS.1⟩)
  have hw_tStar : w tStar = 0 := le_antisymm hw_tStar_le hw_tStar_ge
  have htStar_not_S : tStar ∉ S := fun hS ↦ by linarith [hS.2]
  have htStar_lt : tStar < b := lt_of_le_of_ne htStar_le fun heq ↦ by
    obtain ⟨y, hyS⟩ := hS_ne
    have hy_eq : y = tStar := le_antisymm (by linarith [hyS.1.2]) (csInf_le hS_bdd hyS)
    exact htStar_not_S (hy_eq ▸ hyS)
  have hfreq : ∃ᶠ y in 𝓝[>] tStar, w tStar < w y := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right tStar hδ)
    have hy_ge : tStar ≤ y := csInf_le hS_bdd hyS
    have hy_gt : tStar < y := lt_of_le_of_ne hy_ge fun heq ↦ htStar_not_S (heq ▸ hyS)
    have hy_ball : y ∈ Metric.ball tStar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)]; linarith
    exact ⟨y, hsub ⟨hy_ball, hy_gt⟩, by linarith [hyS.2]⟩
  exact ⟨tStar, ⟨htStar_ge, htStar_lt⟩, hw_tStar, hw_le_left,
    nonneg_upperRightDini_of_frequently_gt hfreq⟩

/-- Product rule upper bound for `upperRightDini`: if `g` has right derivative `g'` within
`Set.Ici t` at `t` with `0 < g t` and `upperRightDini v t ≤ (c : EReal)`, then
`upperRightDini (fun s ↦ v s * g s) t ≤ ((c * g t + v t * g' : ℝ) : EReal)`. -/
theorem upperRightDini_mul_le_of_hasDerivWithinAt {v g : ℝ → ℝ} {t g' c : ℝ}
    (hg : HasDerivWithinAt g g' (Set.Ici t) t) (hgt : 0 < g t)
    (hv : upperRightDini v t ≤ (c : EReal)) :
    upperRightDini (fun s ↦ v s * g s) t ≤ ((c * g t + v t * g' : ℝ) : EReal) := by
  have hg_slope : Tendsto (slope g t) (𝓝[>] t) (𝓝 g') :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Set.Ioi t ↦ lt_irrefl t h)).mp
      (hg.mono Ioi_subset_Ici_self)
  have hg_cont : Tendsto g (𝓝[>] t) (𝓝 (g t)) :=
    (hg.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
  refine ereal_le_of_forall_coe_gt fun B hB ↦ ?_
  have hB' : c * g t + v t * g' < B := EReal.coe_lt_coe_iff.mp hB
  let ε : ℝ := (B - (c * g t + v t * g')) / (2 * g t)
  have hε : 0 < ε := div_pos (sub_pos.mpr hB') (mul_pos zero_lt_two hgt)
  have hε_mul : ε * g t = (B - (c * g t + v t * g')) / 2 := by
    dsimp [ε]; field_simp [hgt.ne']
  have hv_lt : upperRightDini v t < ((c + ε : ℝ) : EReal) :=
    hv.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [upperRightDini_def] at hv_lt ⊢
  have hrhs_tend : Tendsto (fun y ↦ (c + ε) * g y + v t * slope g t y) (𝓝[>] t)
      (𝓝 ((c + ε) * g t + v t * g')) :=
    (tendsto_const_nhds.mul hg_cont).add (tendsto_const_nhds.mul hg_slope)
  have hrhs_lt : (c + ε) * g t + v t * g' < B := by linarith
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt hv_lt (by isBoundedDefault),
    hg_cont.eventually (lt_mem_nhds hgt), hrhs_tend.eventually (gt_mem_nhds hrhs_lt),
    self_mem_nhdsWithin] with y hyv hgy hrhs (hty : t < y)
  have hslope_eq : slope (fun s ↦ v s * g s) t y = g y * slope v t y + v t * slope g t y := by
    have hne : y - t ≠ 0 := sub_ne_zero.mpr hty.ne'
    simp only [slope_def_field]; field_simp [hne]; ring
  have hv_le : slope v t y ≤ c + ε := (EReal.coe_lt_coe_iff.mp hyv).le
  have hmul : g y * slope v t y ≤ (c + ε) * g y := by
    rw [mul_comm (c + ε)]; exact mul_le_mul_of_nonneg_left hv_le hgy.le
  rw [EReal.coe_le_coe_iff, hslope_eq]
  linarith

/-- If `V` is continuous and nonnegative on `Set.Icc a b` and has strictly negative upper right
Dini derivative at every point `t ∈ Set.Ico a b` where `0 < V t`, then `V` is antitone on
`Set.Icc a b`. -/
theorem antitoneOn_of_pos_of_upperRightDini_neg_Icc {V : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn V (Set.Icc a b))
    (hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ V t)
    (hdini : ∀ t ∈ Set.Ico a b, 0 < V t → upperRightDini V t < 0) :
    AntitoneOn V (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_contra! hVlt
  let c : ℝ := (V x + V y) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith [hnonneg x hx]
  have hIcc : Set.Icc x y ⊆ Set.Icc a b := Icc_subset_Icc hx.1 hy.2
  have hw_cont : ContinuousOn (fun t ↦ V t - c) (Set.Icc x y) :=
    (hcont.mono hIcc).sub continuousOn_const
  obtain ⟨tStar, htStar, hw0, -, hdini_nonneg⟩ :=
    exists_crossing_time_gt_Icc hw_cont (by dsimp [c]; linarith) (by dsimp [c]; linarith) hlt.le
  have hVtStar : V tStar = c := sub_eq_zero.mp hw0
  have hdini_eq : upperRightDini (fun t ↦ V t - c) tStar = upperRightDini V tStar := by
    simpa [sub_eq_add_neg] using upperRightDini_add_linear V 0 (-c) tStar
  have hdini_neg : upperRightDini V tStar < 0 :=
    hdini tStar ⟨hx.1.trans htStar.1, htStar.2.trans_le hy.2⟩ (hVtStar ▸ hc_pos)
  rw [hdini_eq] at hdini_nonneg
  exact not_lt_of_ge hdini_nonneg hdini_neg

/-- Under the hypotheses of `antitoneOn_of_pos_of_upperRightDini_neg_Icc` on `Set.Icc t₁ t₂` with
`t₁ < t₂`, strict positivity `0 < V t₁` implies strict decrease `V t₂ < V t₁`. -/
theorem lt_of_pos_of_upperRightDini_neg_Ico {V : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hlt : t₁ < t₂) (hcont : ContinuousOn V (Set.Icc t₁ t₂))
    (hnonneg : ∀ s ∈ Set.Icc t₁ t₂, 0 ≤ V s)
    (hdini : ∀ s ∈ Set.Ico t₁ t₂, 0 < V s → upperRightDini V s < 0)
    (hpos : 0 < V t₁) : V t₂ < V t₁ := by
  have hanti : AntitoneOn V (Set.Icc t₁ t₂) :=
    antitoneOn_of_pos_of_upperRightDini_neg_Icc hcont hnonneg hdini
  have hle : V t₂ ≤ V t₁ := hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hconst : V =ᶠ[𝓝[>] t₁] fun _ ↦ V t₁ := by
    filter_upwards [Ioc_mem_nhdsGT hlt] with s hs
    have h1 : V s ≤ V t₁ := hanti (left_mem_Icc.mpr hlt.le) ⟨hs.1.le, hs.2⟩ hs.1.le
    have h2 : V t₂ ≤ V s := hanti ⟨hs.1.le, hs.2⟩ (right_mem_Icc.mpr hlt.le) hs.2
    linarith
  have hd0 : upperRightDini V t₁ = 0 := by
    rw [upperRightDini_congr hconst rfl, upperRightDini_const]
  exact lt_irrefl (0 : EReal) (hd0 ▸ hdini t₁ ⟨le_rfl, hlt⟩ hpos)

/-- If `f` is continuous on a convex set `s : Set ℝ` and `upperRightDini f t < 0` at every point
`t ∈ s` that is not a right endpoint of `s`, then `f` is strictly antitone on `s`. -/
theorem strictAntiOn_of_upperRightDini_neg {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hcont : ContinuousOn f s)
    (hdini : ∀ t ∈ s, (∃ y ∈ s, t < y) → upperRightDini f t < 0) :
    StrictAntiOn f s := by
  intro x hx y hy hxy
  have hIcc : Set.Icc x y ⊆ s := hs.ordConnected.out hx hy
  have hanti : AntitoneOn f (Set.Icc x y) := by
    refine antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc x y) (hcont.mono hIcc)
      (Set.countable_singleton y) fun t ⟨htIcc, htne⟩ ↦ ?_
    have hty : t < y := lt_of_le_of_ne htIcc.2 (Set.mem_singleton_iff.not.mp htne)
    exact (lowerRightDini_le_upperRightDini f t).trans (hdini t (hIcc htIcc) ⟨y, hy, hty⟩).le
  have hle : f y ≤ f x := hanti (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hconst : f =ᶠ[𝓝[>] x] fun _ ↦ f x := by
    filter_upwards [Ioc_mem_nhdsGT hxy] with u hu
    have h1 : f u ≤ f x := hanti (left_mem_Icc.mpr hxy.le) ⟨hu.1.le, hu.2⟩ hu.1.le
    have h2 : f y ≤ f u := hanti ⟨hu.1.le, hu.2⟩ (right_mem_Icc.mpr hxy.le) hu.2
    linarith
  have hd0 : upperRightDini f x = 0 := by
    rw [upperRightDini_congr hconst rfl, upperRightDini_const]
  exact lt_irrefl (0 : EReal) (hd0 ▸ hdini x hx ⟨y, hy, hxy⟩)

/-- **Sign-unrestricted Dini exponential comparison**: for any `μ : ℝ` and any continuous function
`v` on `Set.Ici a` (with arbitrary sign of `v a`) satisfying
`upperRightDini v t ≤ ((-μ * v t : ℝ) : EReal)` on `Set.Ici a`, one has
`v t ≤ v a * Real.exp (-μ * (t - a))` for all `t ≥ a`. -/
theorem le_mul_exp_of_upperRightDini_le_neg_mul {v : ℝ → ℝ} {a μ : ℝ}
    (hcont : ContinuousOn v (Set.Ici a))
    (hdini : ∀ t ∈ Set.Ici a, upperRightDini v t ≤ ((-μ * v t : ℝ) : EReal)) :
    ∀ t : ℝ, a ≤ t → v t ≤ v a * Real.exp (-μ * (t - a)) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (μ * (s - a))
  let w : ℝ → ℝ := fun s ↦ v s * g s
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hw_cont : ContinuousOn w (Set.Ici a) := hcont.mul hg_cont.continuousOn
  have hw_anti : AntitoneOn w (Set.Ici a) := by
    refine antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici a) hw_cont
      Set.countable_empty fun t ⟨ht, _⟩ ↦ ?_
    have hg_deriv : HasDerivAt g (μ * g t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ μ * (s - a)) μ t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul μ
      convert h1.exp using 1; dsimp [g]; ring
    have hmul := upperRightDini_mul_le_of_hasDerivWithinAt hg_deriv.hasDerivWithinAt
      (Real.exp_pos _) (hdini t ht)
    have hzero : (-μ * v t) * g t + v t * (μ * g t) = 0 := by ring
    rw [hzero, EReal.coe_zero] at hmul
    exact (lowerRightDini_le_upperRightDini w t).trans hmul
  intro t ht
  have hle : w t ≤ w a := hw_anti self_mem_Ici ht ht
  dsimp [w, g] at hle
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-μ * (t - a))).le
  rwa [mul_assoc, ← Real.exp_add, show μ * (t - a) + -μ * (t - a) = 0 by ring,
    Real.exp_zero, mul_one] at hmul

end Real

/-! ### Part 3: Delay Window Continuity and Razumikhin Stability Theorems -/

namespace ODE

section DelayWindowContinuity

/-- Translating a function commutes with `ODE.delayWindowSup`. -/
theorem delayWindowSup_comp_add_left (v : ℝ → ℝ) (a τ t : ℝ) :
    delayWindowSup (fun s ↦ v (a + s)) τ t = delayWindowSup v τ (a + t) := by
  rw [delayWindowSup_def, delayWindowSup_def]
  simp_rw [add_assoc]

/-- Continuity of `delayWindowSup v τ` on `Set.Icc 0 T` when `0 ≤ τ` and `v` is continuous on
`Set.Icc (-τ) T`. -/
theorem continuousOn_delayWindowSup_Icc {v : ℝ → ℝ} {τ T : ℝ} (hτ : 0 ≤ τ)
    (hcont : ContinuousOn v (Set.Icc (-τ) T)) :
    ContinuousOn (delayWindowSup v τ) (Set.Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t' ht' hdist ↦ ?_⟩
  have hcont_t : ContinuousOn v (Set.Icc (t - τ) t) :=
    hcont.mono (Icc_subset_Icc (by linarith [ht.1]) ht.2)
  have hcont_t' : ContinuousOn v (Set.Icc (t' - τ) t') :=
    hcont.mono (Icc_subset_Icc (by linarith [ht'.1]) ht'.2)
  have h1 : delayWindowSup v τ t' ≤ delayWindowSup v τ t + ε / 2 := by
    refine delayWindowSup_le hτ fun s hs ↦ ?_
    have hstep := huc (t' + s) ⟨by linarith [ht'.1, hs.1], by linarith [ht'.2, hs.2]⟩
      (t + s) ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
      (by simpa [Real.dist_eq] using hdist)
    rw [Real.dist_eq] at hstep
    linarith [(abs_le.mp hstep.le).2, le_delayWindowSup hcont_t hs]
  have h2 : delayWindowSup v τ t ≤ delayWindowSup v τ t' + ε / 2 := by
    refine delayWindowSup_le hτ fun s hs ↦ ?_
    have hstep := huc (t + s) ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
      (t' + s) ⟨by linarith [ht'.1, hs.1], by linarith [ht'.2, hs.2]⟩
      (by simpa [Real.dist_eq, abs_sub_comm] using hdist)
    rw [Real.dist_eq] at hstep
    linarith [(abs_le.mp hstep.le).2, le_delayWindowSup hcont_t' hs]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Continuity of `delayWindowSup v τ` on `Set.Ici 0` when `0 ≤ τ` and `v` is continuous on
`Set.Ici (-τ)`. -/
theorem continuousOn_delayWindowSup {v : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hcont : ContinuousOn v (Set.Ici (-τ))) :
    ContinuousOn (delayWindowSup v τ) (Set.Ici 0) := by
  intro t ht
  have hIcc : ContinuousOn (delayWindowSup v τ) (Set.Icc 0 (t + 1)) :=
    continuousOn_delayWindowSup_Icc hτ (hcont.mono Icc_subset_Ici_self)
  have hmem : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, by simp, fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
  exact (hIcc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

end DelayWindowContinuity

section RazumikhinStability

/-- **Razumikhin Trapping Theorem**: if `v` is continuous on `Set.Ici (-τ)` (`0 ≤ τ`), bounded
above by `M` on `[-τ, 0]`, and satisfies `Real.upperRightDini v t < 0` whenever `t ≥ 0`,
`v t = delayWindowSup v τ t`, and `M < v t`, then `v t ≤ M` for all `t ≥ -τ`. -/
theorem le_of_delayWindowSup_razumikhin {v : ℝ → ℝ} {τ M : ℝ}
    (hτ : 0 ≤ τ) (hcont : ContinuousOn v (Set.Ici (-τ)))
    (hinit : ∀ s ∈ Set.Icc (-τ) 0, v s ≤ M)
    (hraz : ∀ t : ℝ, 0 ≤ t → v t = delayWindowSup v τ t → M < v t →
      Real.upperRightDini v t < 0) :
    ∀ t : ℝ, -τ ≤ t → v t ≤ M := by
  by_contra! hnot
  obtain ⟨t₀, ht₀_ge, hgt⟩ := hnot
  have ht₀_pos : 0 < t₀ := by
    by_contra! hle
    exact not_le_of_gt hgt (hinit t₀ ⟨ht₀_ge, hle⟩)
  let c : ℝ := (M + v t₀) / 2
  have hMc : M < c := by dsimp [c]; linarith
  have hcv : c < v t₀ := by dsimp [c]; linarith
  have hv0 : v 0 ≤ M := hinit 0 (right_mem_Icc.mpr (neg_nonpos.mpr hτ))
  have hw_cont : ContinuousOn (fun t ↦ v t - c) (Set.Icc 0 t₀) :=
    (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ)))).sub
      continuousOn_const
  obtain ⟨tStar, htStar, hw0, hw_left, hdini_nonneg⟩ :=
    Real.exists_crossing_time_gt_Icc hw_cont (by linarith) (by linarith) ht₀_pos.le
  have hvtStar : v tStar = c := sub_eq_zero.mp hw0
  have hv_eq_sup : v tStar = delayWindowSup v τ tStar := by
    refine le_antisymm
      (self_le_delayWindowSup hτ (hcont.mono fun u hu ↦ by
        simp only [mem_Ici]; linarith [htStar.1, hu.1]))
      (delayWindowSup_le hτ fun s hs ↦ ?_)
    rcases le_or_gt (tStar + s) 0 with hle0 | hgt0
    · exact (hinit (tStar + s) ⟨by linarith [htStar.1, hs.1], hle0⟩).trans
        (hMc.le.trans hvtStar.symm.le)
    · rcases (show tStar + s ≤ tStar by linarith [hs.2]).eq_or_lt with heq | hlt
      · rw [heq]
      · have hle := hw_left (tStar + s) ⟨hgt0.le, hlt⟩
        linarith
  have hdini_eq : Real.upperRightDini (fun t ↦ v t - c) tStar = Real.upperRightDini v tStar := by
    simpa [sub_eq_add_neg] using Real.upperRightDini_add_linear v 0 (-c) tStar
  rw [hdini_eq] at hdini_nonneg
  exact not_lt_of_ge hdini_nonneg (hraz tStar htStar.1 hv_eq_sup (hvtStar ▸ hMc))

/-- **Razumikhin Window-Supremum Nonincrease Theorem**: if `v` is continuous and nonnegative on
`Set.Ici (-τ)` (`0 ≤ τ`) and satisfies `Real.upperRightDini v t < 0` whenever `t ≥ 0`, `0 < v t`,
and `v t = delayWindowSup v τ t`, then `t ↦ delayWindowSup v τ t` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_delayWindowSup_of_razumikhin {v : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hcont : ContinuousOn v (Set.Ici (-τ)))
    (hnonneg : ∀ t : ℝ, -τ ≤ t → 0 ≤ v t)
    (hraz : ∀ t : ℝ, 0 ≤ t → 0 < v t → v t = delayWindowSup v τ t →
      Real.upperRightDini v t < 0) :
    AntitoneOn (delayWindowSup v τ) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  let M : ℝ := delayWindowSup v τ t₁
  have hM_nonneg : 0 ≤ M := delayWindowSup_nonneg fun s hs ↦
    hnonneg (t₁ + s) (by linarith [mem_Ici.mp ht₁, hs.1])
  let u : ℝ → ℝ := fun s ↦ v (t₁ + s)
  have hu_cont : ContinuousOn u (Set.Ici (-τ)) :=
    hcont.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith [mem_Ici.mp ht₁]
  have hcont_t₁ : ContinuousOn v (Set.Icc (t₁ - τ) t₁) :=
    hcont.mono fun s hs ↦ by simp only [mem_Ici]; linarith [mem_Ici.mp ht₁, hs.1]
  have hu_init : ∀ s ∈ Set.Icc (-τ) 0, u s ≤ M := fun s hs ↦ le_delayWindowSup hcont_t₁ hs
  have hu_raz : ∀ s : ℝ, 0 ≤ s → u s = delayWindowSup u τ s → M < u s →
      Real.upperRightDini u s < 0 := by
    intro s hs hu_eq hMu
    rw [delayWindowSup_comp_add_left] at hu_eq
    rw [Real.upperRightDini_comp_add_left]
    exact hraz (t₁ + s) (by linarith [mem_Ici.mp ht₁]) (hM_nonneg.trans_lt hMu) hu_eq
  have hu_bound : ∀ s : ℝ, -τ ≤ s → u s ≤ M :=
    le_of_delayWindowSup_razumikhin hτ hu_cont hu_init hu_raz
  refine delayWindowSup_le hτ fun θ hθ ↦ ?_
  simpa [u, show t₁ + (t₂ - t₁ + θ) = t₂ + θ by ring] using
    hu_bound (t₂ - t₁ + θ) (by linarith [hθ.1])

private lemma tendsto_of_antitoneOn_Ici {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ici 0))
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) :
    Tendsto f atTop (𝓝 (sInf (f '' Set.Ici 0))) := by
  let L : ℝ := sInf (f '' Set.Ici 0)
  have hne : (f '' Set.Ici 0).Nonempty := ⟨f 0, 0, self_mem_Ici, rfl⟩
  have hbdd : BddBelow (f '' Set.Ici 0) := ⟨0, forall_mem_image.mpr hnonneg⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨T, hT, rfl⟩, hLT⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (mem_Ici.mp hT).trans ht
  have h1 : L ≤ f t := csInf_le hbdd ⟨t, ht0, rfl⟩
  have h2 : f t ≤ f T := hf hT ht0 ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

/-- **General Razumikhin Asymptotic Convergence Theorem**: if `v` is continuous and nonnegative on
`Set.Ici (-τ)` (`0 ≤ τ`), `p` is continuous on `Set.Ioi 0` with `r < p r` for all `r > 0`, and
every compact positive band `[a, b]` admits a uniform decay rate `η > 0` whenever
`delayWindowSup v τ t ≤ p (v t)`, then `Tendsto v atTop (𝓝 0)`. -/
theorem tendsto_zero_of_razumikhin {v p : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hcont : ContinuousOn v (Set.Ici (-τ)))
    (hnonneg : ∀ t : ℝ, -τ ≤ t → 0 ≤ v t)
    (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hp_gt : ∀ r : ℝ, 0 < r → r < p r)
    (hraz : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ η > 0, ∀ t : ℝ, 0 ≤ t → v t ∈ Set.Icc a b → delayWindowSup v τ t ≤ p (v t) →
        Real.upperRightDini v t ≤ ((-η : ℝ) : EReal)) :
    Tendsto v atTop (𝓝 0) := by
  let M : ℝ → ℝ := delayWindowSup v τ
  have hM_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ M t := fun t ht ↦
    delayWindowSup_nonneg fun s hs ↦ hnonneg (t + s) (by linarith [hs.1])
  have hM_anti : AntitoneOn M (Set.Ici 0) := by
    refine antitoneOn_delayWindowSup_of_razumikhin hτ hcont hnonneg fun t ht hvpos hveq ↦ ?_
    obtain ⟨η, hη, hdec⟩ := hraz (v t) (v t) hvpos le_rfl
    have hle : M t ≤ p (v t) := hveq ▸ (hp_gt (v t) hvpos).le
    exact (hdec t ht ⟨le_rfl, le_rfl⟩ hle).trans_lt (EReal.coe_neg'.mpr (neg_lt_zero.mpr hη))
  let L : ℝ := sInf (M '' Set.Ici 0)
  have hM_tend : Tendsto M atTop (𝓝 L) := tendsto_of_antitoneOn_Ici hM_anti hM_nonneg
  have hL_nonneg : 0 ≤ L := Real.sInf_nonneg (forall_mem_image.mpr hM_nonneg)
  have hL_zero : L = 0 := by
    by_contra hL_ne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
    let m : ℝ := (L + p L) / 2
    have hLm : L < m := by dsimp [m]; linarith [hp_gt L hL_pos]
    have hmp : m < p L := by dsimp [m]; linarith [hp_gt L hL_pos]
    have hp_at : ContinuousAt p L := hp_cont.continuousAt (Ioi_mem_nhds hL_pos)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hp_at (p L - m) (sub_pos.mpr hmp)
    let δ : ℝ := min (min (L / 2) (δ₁ / 2)) ((m - L) / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hL_pos) (half_pos hδ₁_pos))
      (half_pos (sub_pos.mpr hLm))
    let a : ℝ := L - δ
    let b : ℝ := L + δ
    have ha_pos : 0 < a := by
      have : δ ≤ L / 2 := (min_le_left _ _).trans (min_le_left _ _)
      dsimp [a]; linarith
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hb_lt_p : ∀ r ∈ Set.Icc a b, b < p r := fun r hr ↦ by
      have hdist : dist r L < δ₁ := by
        have hδ_le : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        rw [Real.dist_eq, abs_lt]
        dsimp [a, b] at hr; constructor <;> linarith [hr.1, hr.2]
      have hpr := hδ₁ hdist
      rw [Real.dist_eq, abs_lt] at hpr
      have hδ_le' : δ ≤ (m - L) / 2 := min_le_right _ _
      dsimp [b]; linarith
    obtain ⟨η, hη_pos, hdec⟩ := hraz a b ha_pos hab
    obtain ⟨T₀, hT₀⟩ := (Filter.eventually_atTop.mp (hM_tend.eventually (gt_mem_nhds
      (show L < b by dsimp [b]; linarith)))).imp fun T hT ↦ hT
    let T : ℝ := max T₀ 0
    have hT_nonneg : 0 ≤ T := le_max_right _ _
    have hM_le_b : ∀ t : ℝ, T ≤ t → M t ≤ b := fun t ht ↦ (hT₀ t ((le_max_left _ _).trans ht)).le
    have hv_le_b : ∀ t : ℝ, T ≤ t → v t ≤ b := fun t ht ↦ by
      have hct : ContinuousOn v (Set.Icc (t - τ) t) :=
        hcont.mono fun u hu ↦ by simp only [mem_Ici]; linarith [hT_nonneg.trans ht, hu.1]
      exact (self_le_delayWindowSup hτ hct).trans (hM_le_b t ht)
    let Δ : ℝ := (b - a) / η + 1
    have hΔ_pos : 0 < Δ := add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hab) hη_pos.le)
      zero_lt_one
    have hex_below : ∃ t₁ ∈ Set.Icc T (T + Δ), v t₁ < a := by
      by_contra! hall
      let u : ℝ → ℝ := fun s ↦ v s + (η * s + 0)
      have hu_cont : ContinuousOn u (Set.Icc T (T + Δ)) :=
        (hcont.mono fun s hs ↦ by simp only [mem_Ici]; linarith [hT_nonneg, hs.1]).add
          ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      have hu_anti : AntitoneOn u (Set.Icc T (T + Δ)) := by
        refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc T (T + Δ))
          hu_cont Set.countable_empty fun t ⟨ht, _⟩ ↦ ?_
        have hvt_mem : v t ∈ Set.Icc a b := ⟨hall t ht, hv_le_b t ht.1⟩
        have hd_le := hdec t (hT_nonneg.trans ht.1) hvt_mem
          ((hM_le_b t ht.1).trans (hb_lt_p (v t) hvt_mem).le)
        have hu_dini : Real.upperRightDini u t ≤ 0 := by
          dsimp [u]; rw [Real.upperRightDini_add_linear]
          calc
            Real.upperRightDini v t + (η : EReal) ≤ ((-η : ℝ) : EReal) + (η : EReal) :=
              add_le_add_left hd_le _
            _ = 0 := by rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
        exact (Real.lowerRightDini_le_upperRightDini u t).trans hu_dini
      have hstep := hu_anti (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
        (by linarith)
      dsimp [u] at hstep
      have hηΔ : η * Δ = b - a + η := by dsimp [Δ]; field_simp [hη_pos.ne']
      have hvT := hv_le_b T le_rfl
      have hvΔ := hall (T + Δ) (right_mem_Icc.mpr (by linarith))
      linarith
    obtain ⟨t₁, ht₁, hvt₁⟩ := hex_below
    have hstay : ∀ t : ℝ, t₁ ≤ t → v t ≤ a := by
      by_contra! hnot
      obtain ⟨t₂, ht₂_ge, hvt₂⟩ := hnot
      have hw_cont : ContinuousOn (fun s ↦ v s - a) (Set.Icc t₁ t₂) :=
        (hcont.mono fun s hs ↦ by simp only [mem_Ici]; linarith [hT_nonneg, ht₁.1, hs.1]).sub
          continuousOn_const
      obtain ⟨tStar, htStar, hw0, -, hdini_nonneg⟩ :=
        Real.exists_crossing_time_gt_Icc hw_cont (by linarith) (by linarith) ht₂_ge
      have hvtStar : v tStar = a := sub_eq_zero.mp hw0
      have hvtStar_mem : v tStar ∈ Set.Icc a b := by rw [hvtStar]; exact left_mem_Icc.mpr hab
      have hd_le := hdec tStar (by linarith [hT_nonneg, ht₁.1, htStar.1]) hvtStar_mem
        ((hM_le_b tStar (ht₁.1.trans htStar.1)).trans (hb_lt_p (v tStar) hvtStar_mem).le)
      have hdini_eq :
          Real.upperRightDini (fun s ↦ v s - a) tStar = Real.upperRightDini v tStar := by
        simpa [sub_eq_add_neg] using Real.upperRightDini_add_linear v 0 (-a) tStar
      rw [hdini_eq] at hdini_nonneg
      exact not_lt_of_ge hdini_nonneg (hd_le.trans_lt (EReal.coe_neg'.mpr (neg_lt_zero.mpr hη_pos)))
    have hM_le_a : M (t₁ + τ) ≤ a :=
      delayWindowSup_le hτ fun s hs ↦ hstay (t₁ + τ + s) (by linarith [hs.1])
    have hL_le_M : L ≤ M (t₁ + τ) :=
      csInf_le ⟨0, forall_mem_image.mpr hM_nonneg⟩
        ⟨t₁ + τ, mem_Ici.mpr (by linarith [hT_nonneg, ht₁.1]), rfl⟩
    dsimp [a] at hM_le_a
    linarith
  rw [hL_zero] at hM_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hnonneg t (by linarith)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact self_le_delayWindowSup hτ (hcont.mono fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1])

/-- **Multiplicative Razumikhin Asymptotic Convergence Corollary**: if `0 ≤ κ < 1`, `w` is
continuous and strictly positive on `Set.Ioi 0`, and
`Real.upperRightDini v t ≤ ((-w (v t) : ℝ) : EReal)` whenever `t ≥ 0`, `0 < v t`, and
`κ * delayWindowSup v τ t ≤ v t`, then `Tendsto v atTop (𝓝 0)`. -/
theorem tendsto_zero_of_razumikhin_mul {v w : ℝ → ℝ} {τ κ : ℝ}
    (hτ : 0 ≤ τ) (hκ : κ ∈ Set.Ico (0 : ℝ) 1)
    (hcont : ContinuousOn v (Set.Ici (-τ)))
    (hnonneg : ∀ t : ℝ, -τ ≤ t → 0 ≤ v t)
    (hw_cont : ContinuousOn w (Set.Ioi 0))
    (hw_pos : ∀ r : ℝ, 0 < r → 0 < w r)
    (hraz : ∀ t : ℝ, 0 ≤ t → 0 < v t → κ * delayWindowSup v τ t ≤ v t →
      Real.upperRightDini v t ≤ ((-w (v t) : ℝ) : EReal)) :
    Tendsto v atTop (𝓝 0) := by
  let p : ℝ → ℝ := if κ = 0 then fun r ↦ 2 * r else fun r ↦ r / κ
  have hp_cont : ContinuousOn p (Set.Ioi 0) := by
    by_cases h0 : κ = 0
    · simp only [p, h0, ite_true]; exact (continuous_const.mul continuous_id).continuousOn
    · simp only [p, h0, ite_false]; exact (continuous_id.div_const κ).continuousOn
  have hp_gt : ∀ r : ℝ, 0 < r → r < p r := fun r hr ↦ by
    by_cases h0 : κ = 0
    · simp only [p, h0, ite_true]; linarith
    · simp only [p, h0, ite_false]
      have hκ_pos : 0 < κ := lt_of_le_of_ne hκ.1 (Ne.symm h0)
      rw [lt_div_iff₀ hκ_pos]
      nlinarith [hκ.2]
  refine tendsto_zero_of_razumikhin hτ hcont hnonneg hp_cont hp_gt fun a b ha hab ↦ ?_
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun r hr ↦ ha.trans_le hr.1
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (hw_cont.mono hsub)
  refine ⟨w r₀, hw_pos r₀ (hsub hr₀_mem), fun t ht hvt hsup ↦ ?_⟩
  have hvt_pos : 0 < v t := hsub hvt
  have hκ_le : κ * delayWindowSup v τ t ≤ v t := by
    by_cases h0 : κ = 0
    · rw [h0, zero_mul]; exact hvt_pos.le
    · simp only [p, h0, ite_false] at hsup
      have hκ_pos : 0 < κ := lt_of_le_of_ne hκ.1 (Ne.symm h0)
      rwa [mul_comm, ← le_div_iff₀ hκ_pos]
  have hw_le : w r₀ ≤ w (v t) := hr₀_min hvt
  exact (hraz t ht hvt_pos hκ_le).trans (EReal.coe_le_coe_iff.mpr (by linarith))

end RazumikhinStability

end ODE

/-! ### Part 4: Positive and Sharpness Witnesses -/

section Witnesses

private lemma delayWindowSup_exp_neg_mul {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (t : ℝ) :
    ODE.delayWindowSup (fun s ↦ Real.exp (-c * s)) r t = Real.exp (c * r) * Real.exp (-c * t) := by
  refine le_antisymm ?_ ?_
  · refine ODE.delayWindowSup_le hr fun s hs ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hs.1])
  · have hle := ODE.le_delayWindowSup (v := fun s ↦ Real.exp (-c * s)) (t := t)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      (left_mem_Icc.mpr (neg_nonpos.mpr hr))
    rwa [← Real.exp_add, show c * r + -c * t = -c * (t + -r) by ring]

/-- **Active exponential decay and delayed Razumikhin contraction witness**: for every `c > 0`,
`v(t) = exp(-c t)` on `[-1, ∞)` with delay `τ = 1` and multiplicative Razumikhin factor
`κ = exp(-c) ∈ [0, 1)` satisfies exact Dini decay, window-supremum nonincrease, trapping on
`[-1, ∞)`, and convergence `v(t) → 0`. -/
theorem ODE.razumikhin_exp_decay_witness {c : ℝ} (hc : 0 < c) :
    let v : ℝ → ℝ := fun t ↦ Real.exp (-c * t)
    let κ : ℝ := Real.exp (-c)
    κ ∈ Set.Ico (0 : ℝ) 1 ∧
      ContinuousOn v (Set.Ici (-1)) ∧
      (∀ t : ℝ, 0 ≤ t → κ * ODE.delayWindowSup v 1 t = v t) ∧
      (∀ t : ℝ, Real.upperRightDini v t = ((-c * v t : ℝ) : EReal)) ∧
      AntitoneOn (ODE.delayWindowSup v 1) (Set.Ici 0) ∧
      Tendsto v atTop (𝓝 0) := by
  intro v κ
  have hκ_mem : κ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)⟩
  have hcont : ContinuousOn v (Set.Ici (-1)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hnonneg : ∀ t : ℝ, -1 ≤ t → 0 ≤ v t := fun t _ ↦ (Real.exp_pos _).le
  have hmul : ∀ t : ℝ, 0 ≤ t → κ * ODE.delayWindowSup v 1 t = v t := fun t _ ↦ by
    rw [delayWindowSup_exp_neg_mul hc.le zero_le_one t, mul_one]
    dsimp [κ, v]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hdini : ∀ t : ℝ, Real.upperRightDini v t = ((-c * v t : ℝ) : EReal) := fun t ↦ by
    have hd : HasDerivAt v (-c * Real.exp (-c * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      convert h1.exp using 1; ring
    exact Real.upperRightDini_eq_of_hasDerivAt hd
  have hanti : AntitoneOn (ODE.delayWindowSup v 1) (Set.Ici 0) :=
    ODE.antitoneOn_delayWindowSup_of_razumikhin zero_le_one hcont hnonneg fun t _ hvpos _ ↦ by
      rw [hdini t]; exact EReal.coe_neg'.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hvpos)
  have htend : Tendsto v atTop (𝓝 0) :=
    ODE.tendsto_zero_of_razumikhin_mul (w := fun r ↦ c * r) zero_le_one hκ_mem hcont hnonneg
      (continuous_const.mul continuous_id).continuousOn (fun r hr ↦ mul_pos hc hr)
      fun t _ _ _ ↦ by rw [hdini t]; simp [neg_mul]
  exact ⟨hκ_mem, hcont, hmul, hdini, hanti, htend⟩

/-- **Multi-component `Fin 2 → ℝ` sup-norm Dini strict decrease witness**: the trajectory
`w(t) = (exp(-t), -2 exp(-2t))` has opposite-sign components that tie at `t = log 2`
(`|w(log 2)_0| = |w(log 2)_1| = ‖w(log 2)‖ = 1 / 2`), satisfies
`D^+ ‖w(t)‖ ≤ -‖w(t)‖` for all `t`, is strictly antitone on `[0, ∞)`, and decays exponentially
`‖w(t)‖ ≤ 2 exp(-t)` for `t ≥ 0`. -/
theorem Real.upperRightDini_pi_norm_fin2_witness :
    let w : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then Real.exp (-t) else -2 * Real.exp (-2 * t)
    |w (Real.log 2) 0| = (1 / 2 : ℝ) ∧ |w (Real.log 2) 1| = (1 / 2 : ℝ) ∧
      ‖w (Real.log 2)‖ = (1 / 2 : ℝ) ∧
      (∀ t : ℝ, Real.upperRightDini (fun u ↦ ‖w u‖) t ≤ ((-‖w t‖ : ℝ) : EReal)) ∧
      StrictAntiOn (fun u ↦ ‖w u‖) (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ 2 * Real.exp (-t)) := by
  intro w
  have hexp_log2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hexp_2log2 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = -Real.log 2 + -Real.log 2 by ring, Real.exp_add, hexp_log2]
    norm_num
  have h0_log2 : |w (Real.log 2) 0| = 1 / 2 := by
    simp only [w, ite_true, hexp_log2]; norm_num
  have h1_log2 : |w (Real.log 2) 1| = 1 / 2 := by
    simp only [w, show (1 : Fin 2) ≠ 0 by decide, ite_false, hexp_2log2]; norm_num
  have hnorm_log2 : ‖w (Real.log 2)‖ = 1 / 2 := by
    rw [Real.pi_norm_eq_finset_sup'_abs]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · exact h0_log2.le
      · exact h1_log2.le
    · exact h0_log2.symm.le.trans (Finset.le_sup' (f := fun i ↦ |w (Real.log 2) i|)
        (Finset.mem_univ 0))
  have hderiv : ∀ t : ℝ, ∀ i : Fin 2,
      HasDerivWithinAt (fun u ↦ w u i)
        (if i = 0 then -Real.exp (-t) else 4 * Real.exp (-2 * t)) (Set.Ici t) t := by
    intro t i
    fin_cases i
    · simp only [w]
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      exact hd.hasDerivWithinAt
    · simp only [w]
      have h1 : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2)
      have hd : HasDerivAt (fun u : ℝ ↦ -2 * Real.exp (-2 * u)) (4 * Real.exp (-2 * t)) t := by
        convert (h1.exp).const_mul (-2) using 1; ring
      exact hd.hasDerivWithinAt
  have hdini : ∀ t : ℝ, Real.upperRightDini (fun u ↦ ‖w u‖) t ≤ ((-‖w t‖ : ℝ) : EReal) := by
    intro t
    refine Real.upperRightDini_pi_norm_le_of_hasDerivWithinAt (hderiv t) fun i hi ↦ ?_
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue] at hi ⊢
      have hpos : 0 < w t 0 := by simp [w, Real.exp_pos]
      simp only [hpos, ite_true, EReal.coe_le_coe_iff]
      simp only [w, ite_true] at hi
      rw [abs_of_pos (Real.exp_pos _)] at hi
      linarith
    · dsimp only [Fin.mk_one, Fin.isValue] at hi ⊢
      have hneg : w t 1 < 0 := by
        simp only [w, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false]
        linarith [Real.exp_pos (-2 * t)]
      simp only [not_lt.mpr hneg.le, ite_false, hneg, ite_true, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, EReal.coe_le_coe_iff]
      simp only [w, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false] at hi
      have habs : |-2 * Real.exp (-2 * t)| = 2 * Real.exp (-2 * t) := by
        rw [abs_of_neg (by linarith [Real.exp_pos (-2 * t)])]; ring
      rw [habs] at hi
      linarith [Real.exp_pos (-2 * t)]
  have hnorm_pos : ∀ t : ℝ, 0 < ‖w t‖ := fun t ↦ by
    have h0 : |w t 0| ≤ ‖w t‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (w t) 0
    have hpos : 0 < |w t 0| := by simp [w, Real.exp_pos]
    exact hpos.trans_le h0
  have hcont_norm : ContinuousOn (fun u ↦ ‖w u‖) (Set.Ici 0) := by
    have hcw : Continuous w := continuous_pi fun i ↦ by
      fin_cases i
      · simp only [w]; exact Real.continuous_exp.comp continuous_neg
      · simp only [w]
        exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact hcw.norm.continuousOn
  have hstrict : StrictAntiOn (fun u ↦ ‖w u‖) (Set.Ici 0) :=
    Real.strictAntiOn_of_upperRightDini_neg (convex_Ici 0) hcont_norm fun t _ _ ↦
      (hdini t).trans_lt (EReal.coe_neg'.mpr (neg_lt_zero.mpr (hnorm_pos t)))
  have hnorm0 : ‖w 0‖ = 2 := by
    rw [Real.pi_norm_eq_finset_sup'_abs]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [w]
    · have h1 : |w 0 1| = 2 := by simp [w]
      exact h1.symm.le.trans (Finset.le_sup' (f := fun i ↦ |w 0 i|) (Finset.mem_univ 1))
  have hexp : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ 2 * Real.exp (-t) := fun t ht ↦ by
    have h := Real.le_mul_exp_of_upperRightDini_le_neg_mul (a := 0) (μ := 1) hcont_norm
      (fun s _ ↦ by simpa using hdini s) t ht
    simpa [hnorm0] using h
  exact ⟨h0_log2, h1_log2, hnorm_log2, hdini, hstrict, hexp⟩

/-- **Sharpness counterexample for `r < p r` (and `κ < 1`)**: relaxing `r < p r` to `r ≤ p r`
(equivalently `p = id`, `κ = 1`) allows the strictly decreasing trajectory `v(t) = 1 + exp(-t)`
on `[-1, ∞)` with delay `τ = 1`, which satisfies the Razumikhin decay condition with rate `η = 1`
(since `v(t) < delayWindowSup v 1 t` for all `t`) yet converges to `1` rather than `0`. -/
theorem ODE.razumikhin_weak_p_sharpness_counterexample :
    let v : ℝ → ℝ := fun t ↦ 1 + Real.exp (-t)
    let p : ℝ → ℝ := id
    ContinuousOn v (Set.Ici (-1)) ∧
      (∀ t : ℝ, -1 ≤ t → 0 ≤ v t) ∧
      ContinuousOn p (Set.Ioi 0) ∧
      (∀ r : ℝ, 0 < r → r ≤ p r) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b →
        ∃ η > 0, ∀ t : ℝ, 0 ≤ t → v t ∈ Set.Icc a b → ODE.delayWindowSup v 1 t ≤ p (v t) →
          Real.upperRightDini v t ≤ ((-η : ℝ) : EReal)) ∧
      ¬ Tendsto v atTop (𝓝 0) := by
  intro v p
  have hcont : ContinuousOn v (Set.Ici (-1)) :=
    (continuous_const.add (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hnonneg : ∀ t : ℝ, -1 ≤ t → 0 ≤ v t := fun t _ ↦ by linarith [Real.exp_pos (-t)]
  have hlt_sup : ∀ t : ℝ, v t < ODE.delayWindowSup v 1 t := fun t ↦ by
    have hle := ODE.le_delayWindowSup (v := v) (r := 1) (t := t)
      (continuous_const.add (Real.continuous_exp.comp continuous_neg)).continuousOn
      (left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 0))
    have hexp_lt : Real.exp (-t) < Real.exp (-(t + -1)) :=
      Real.exp_lt_exp.mpr (by linarith)
    dsimp [v] at hle ⊢
    linarith
  have hnot_tend : ¬ Tendsto v atTop (𝓝 0) := by
    intro h0
    have h1 : Tendsto v atTop (𝓝 1) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using tendsto_const_nhds.add hexp0
    exact zero_ne_one (tendsto_nhds_unique h0 h1)
  exact ⟨hcont, hnonneg, continuousOn_id, fun _ _ ↦ le_rfl,
    fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun t _ _ hsup ↦ (not_lt_of_ge hsup (hlt_sup t)).elim⟩,
    hnot_tend⟩

/-- **Sharpness counterexample for constant trajectories under `p = id`**: `v ≡ 1` is continuous
and nonnegative on `[-1, ∞)` with `delayWindowSup v 1 t = 1 = p (v t)`, satisfies any strict-trigger
condition `delayWindowSup v 1 t < p (v t) → upperRightDini v t ≤ -η` vacuously, and fails
`Tendsto v atTop (𝓝 0)`. -/
theorem ODE.razumikhin_const_strict_trigger_counterexample :
    let v : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    let p : ℝ → ℝ := id
    ContinuousOn v (Set.Ici (-1)) ∧
      (∀ t : ℝ, -1 ≤ t → 0 ≤ v t) ∧
      (∀ t : ℝ, ODE.delayWindowSup v 1 t = v t) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b →
        ∃ η > 0, ∀ t : ℝ, 0 ≤ t → v t ∈ Set.Icc a b → ODE.delayWindowSup v 1 t < p (v t) →
          Real.upperRightDini v t ≤ ((-η : ℝ) : EReal)) ∧
      ¬ Tendsto v atTop (𝓝 0) := by
  intro v p
  have hsup : ∀ t : ℝ, ODE.delayWindowSup v 1 t = v t := fun t ↦
    ODE.delayWindowSup_const 1 zero_le_one t
  refine ⟨continuousOn_const, fun _ _ ↦ zero_le_one, hsup, fun _ _ _ _ ↦
    ⟨1, zero_lt_one, fun t _ _ hlt ↦ by simp [hsup, p, v] at hlt⟩,
    fun h0 ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)⟩

end Witnesses
