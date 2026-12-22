module

public import PaperLib.Probability.MarkovProcess.CountableJumpInvariant

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Resolvent and First-Step Identity for Countable Jump Processes

This module defines the `λ`-resolvent `ProbabilityTheory.MarkJumpProcess.resolvent` of the
continuous-time transition semigroup for a non-explosive `ProbabilityTheory.MarkJumpProcess`, proves
measurability of singleton transition probabilities on `(0, ∞)`, establishes resolvent bounds, and
proves the first-step resolvent identity under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.MarkJumpProcess.resolvent`, `ProbabilityTheory.MarkJumpProcess.resolvent_def`:
  Laplace transform (`λ`-resolvent) of singleton transition probabilities on `(0, ∞)`.
* `ProbabilityTheory.MarkJumpProcess.aestronglyMeasurable_transitionKernel_real_Ioi`:
  a.e. strong measurability of `t ↦ (M.transitionKernel t u).real {y}` on `(0, ∞)`.
* `ProbabilityTheory.MarkJumpProcess.resolvent_nonneg`,
  `ProbabilityTheory.MarkJumpProcess.resolvent_le_inv`: non-negativity and `λ⁻¹` upper bound.
* `ProbabilityTheory.MarkJumpProcess.resolvent_identity`: first-step resolvent equation from the
  first jump holding time and winning mark.

## References

* Felipe Penafiel, Kádmo Laxa, *Metastability and phase transition in a social network model
  with multiple opinions*, arXiv:2607.19651 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkJumpProcess

universe u v

variable {S : Type u} {ι : Type v} [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)

/-- The `lam`-resolvent `∫ t in Ioi 0, exp (-lam * t) * (M.transitionKernel t u).real {y}` of a
`MarkJumpProcess`. -/
noncomputable def resolvent [MeasurableSpace S] [DiscreteMeasurableSpace S] (lam : ℝ) (u y : S) :
    ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * (M.transitionKernel t u).real {y}

/-- Definitional unfolding of `ProbabilityTheory.MarkJumpProcess.resolvent`. -/
theorem resolvent_def [MeasurableSpace S] [DiscreteMeasurableSpace S] (lam : ℝ) (u y : S) :
    M.resolvent lam u y =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * (M.transitionKernel t u).real {y} := by rfl

private lemma measurableSet_jumpIntervals [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (u y : S) :
    MeasurableSet (⋃ m : ℕ, {p : ℝ × JumpClockSpace ι |
      M.jumpTime u p.2 m ≤ p.1 ∧ p.1 < M.jumpTime u p.2 (m + 1) ∧ M.stateAtStep u p.2 m = y}) :=
  MeasurableSet.iUnion fun m ↦
    (measurableSet_le ((M.measurable_jumpTime u m).comp measurable_snd) measurable_fst).inter
      ((measurableSet_lt measurable_fst
          ((M.measurable_jumpTime u (m + 1)).comp measurable_snd)).inter
        ((measurableSet_singleton y).preimage
          ((M.measurable_stateAtStep u m).comp measurable_snd)))

private lemma jumpIntervals_indicator_eq_of_explosion
    [DecidableEq S] (u y : S) {t : ℝ} (ht : 0 ≤ t)
    {ω : JumpClockSpace ι} (htop : M.explosionTime u ω = ⊤) :
    (⋃ m : ℕ, {p : ℝ × JumpClockSpace ι |
        M.jumpTime u p.2 m ≤ p.1 ∧ p.1 < M.jumpTime u p.2 (m + 1) ∧
          M.stateAtStep u p.2 m = y}).indicator
        (fun _ ↦ (1 : ℝ)) (t, ω) =
      if M.processAt u t ω = y then 1 else 0 := by
  let E := ⋃ m : ℕ, {p : ℝ × JumpClockSpace ι |
    M.jumpTime u p.2 m ≤ p.1 ∧ p.1 < M.jumpTime u p.2 (m + 1) ∧ M.stateAtStep u p.2 m = y}
  change E.indicator (fun _ ↦ (1 : ℝ)) (t, ω) = _
  by_cases hmem : (t, ω) ∈ E
  · rw [Set.indicator_of_mem hmem]
    simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨m, hm_le, hm_lt, hm_st⟩
    rw [M.processAt_eq_of_jumpTime_le_lt u ω hm_le hm_lt, hm_st]; simp
  · rw [Set.indicator_of_notMem hmem]
    obtain ⟨m, hm_le, hm_lt⟩ := M.exists_jumpTime_lt_gt ht htop
    have hne : M.processAt u t ω ≠ y := fun heq ↦ by
      rw [M.processAt_eq_of_jumpTime_le_lt u ω hm_le hm_lt] at heq
      exact hmem (Set.mem_iUnion.mpr ⟨m, hm_le, hm_lt, heq⟩)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Almost-everywhere strong measurability of `t ↦ (M.transitionKernel t u).real {y}` on
`Set.Ioi 0` for non-explosive processes. -/
theorem aestronglyMeasurable_transitionKernel_real_Ioi [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (u y : S)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) :
    AEStronglyMeasurable (fun t : ℝ ↦ (M.transitionKernel t u).real {y})
      (volume.restrict (Set.Ioi 0)) := by
  classical
  let E : Set (ℝ × JumpClockSpace ι) := ⋃ m : ℕ, {p : ℝ × JumpClockSpace ι |
    M.jumpTime u p.2 m ≤ p.1 ∧ p.1 < M.jumpTime u p.2 (m + 1) ∧ M.stateAtStep u p.2 m = y}
  have hE_meas : MeasurableSet E := M.measurableSet_jumpIntervals u y
  let g : ℝ × JumpClockSpace ι → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hg_sm : StronglyMeasurable g :=
    (measurable_const.indicator hE_meas).stronglyMeasurable
  have hg_int_sm : StronglyMeasurable (fun t : ℝ ↦ ∫ ω, g (t, ω) ∂markJumpClockMeasure ι) :=
    hg_sm.integral_prod_right'
  refine hg_int_sm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Measure.real, M.transitionKernel_singleton]
  change _ = (markJumpClockMeasure ι).real (M.processAt u t ⁻¹' {y})
  rw [← integral_indicator_one ((measurableSet_singleton y).preimage (M.measurable_processAt u t))]
  refine integral_congr_ae ?_
  filter_upwards [hexp] with ω htop
  dsimp only [g]
  rw [M.jumpIntervals_indicator_eq_of_explosion u y ht.le htop]
  by_cases h : M.processAt u t ω = y <;> simp [h]

private lemma integral_Ioi_exp_neg_mul {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) = lam⁻¹ := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-lam * x) / lam) (Real.exp (-lam * t)) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_id' t).const_mul (-lam)).exp.neg.div_const lam
    exact h1.congr_deriv (by simp only [mul_one]; field_simp [hlam.ne'])
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-lam * x) / lam) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -lam * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp h1).neg).div_const lam
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (exp_neg_integrableOn_Ioi 0 hlam) htend
  simpa [div_eq_inv_mul] using heq

/-- Non-negativity of `M.resolvent lam u y`. -/
theorem resolvent_nonneg [MeasurableSpace S] [DiscreteMeasurableSpace S] (lam : ℝ)
    (u y : S) : 0 ≤ M.resolvent lam u y :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le measureReal_nonneg

/-- Upper bound `M.resolvent lam u y ≤ lam⁻¹` for `lam > 0` and non-explosive `u`. -/
theorem resolvent_le_inv [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {lam : ℝ} (hlam : 0 < lam) (u y : S)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) :
    M.resolvent lam u y ≤ lam⁻¹ := by
  rw [resolvent, ← integral_Ioi_exp_neg_mul hlam]
  refine setIntegral_mono_on ?_ (exp_neg_integrableOn_Ioi 0 hlam) measurableSet_Ioi fun t _ ↦ ?_
  · refine (exp_neg_integrableOn_Ioi 0 hlam).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (M.aestronglyMeasurable_transitionKernel_real_Ioi u y hexp))
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one
  · exact mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one

private lemma resolvent_eq_integral_omega [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [DecidableEq S] {lam : ℝ} (hlam : 0 < lam) (u y : S)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) :
    M.resolvent lam u y = ∫ ω, (∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-lam * t) * if M.processAt u t ω = y then 1 else 0) ∂markJumpClockMeasure ι := by
  let E : Set (ℝ × JumpClockSpace ι) := ⋃ m : ℕ, {p : ℝ × JumpClockSpace ι |
    M.jumpTime u p.2 m ≤ p.1 ∧ p.1 < M.jumpTime u p.2 (m + 1) ∧ M.stateAtStep u p.2 m = y}
  have hE_meas : MeasurableSet E := M.measurableSet_jumpIntervals u y
  let F : ℝ × JumpClockSpace ι → ℝ := fun p ↦ Real.exp (-lam * p.1) * E.indicator (fun _ ↦ 1) p
  have hF_meas : Measurable F :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      (measurable_const.indicator hE_meas)
  have hF_int : Integrable F ((volume.restrict (Set.Ioi 0)).prod (markJumpClockMeasure ι)) := by
    have hdom : Integrable (fun p : ℝ × JumpClockSpace ι ↦ Real.exp (-lam * p.1))
        ((volume.restrict (Set.Ioi 0)).prod (markJumpClockMeasure ι)) :=
      (exp_neg_integrableOn_Ioi 0 hlam).comp_fst (markJumpClockMeasure ι)
    refine hdom.mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp only [Set.indicator]
    split_ifs
    · rw [abs_one, mul_one]
    · rw [abs_zero, mul_zero]; exact (Real.exp_pos _).le
  have hfub :
      ∫ t in Set.Ioi (0 : ℝ), (∫ ω, F (t, ω) ∂markJumpClockMeasure ι) =
        ∫ ω, (∫ t in Set.Ioi (0 : ℝ), F (t, ω)) ∂markJumpClockMeasure ι :=
    (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
  have hlhs : ∫ t, (∫ ω, F (t, ω) ∂markJumpClockMeasure ι) ∂(volume.restrict (Set.Ioi 0)) =
      M.resolvent lam u y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp only [F]
    rw [integral_const_mul, Measure.real, M.transitionKernel_singleton]
    change _ = Real.exp (-lam * t) * (markJumpClockMeasure ι).real (M.processAt u t ⁻¹' {y})
    rw [← integral_indicator_one
      ((measurableSet_singleton y).preimage (M.measurable_processAt u t))]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hexp] with ω htop
    rw [M.jumpIntervals_indicator_eq_of_explosion u y ht.le htop]
    by_cases h : M.processAt u t ω = y <;> simp [h]
  have hrhs : ∫ ω, (∫ t, F (t, ω) ∂(volume.restrict (Set.Ioi 0))) ∂markJumpClockMeasure ι =
      ∫ ω, (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-lam * t) * if M.processAt u t ω = y then 1 else 0) ∂markJumpClockMeasure ι := by
    refine integral_congr_ae ?_
    filter_upwards [hexp] with ω htop
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp only [F]
    rw [M.jumpIntervals_indicator_eq_of_explosion u y ht.le htop]
  rw [← hlhs, ← hrhs, hfub]

private lemma measurableSet_processAt_eq_of_explosion (v y : S) {ω : JumpClockSpace ι}
    (htop : M.explosionTime v ω = ⊤) :
    MeasurableSet {t : ℝ | M.processAt v t ω = y} := by
  have heq : {t : ℝ | 0 ≤ t ∧ M.processAt v t ω = y} =
      ⋃ m : ℕ, {t : ℝ | 0 ≤ t ∧ M.jumpTime v ω m ≤ t ∧
        t < M.jumpTime v ω (m + 1) ∧ M.stateAtStep v ω m = y} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun ⟨ht0, hpt⟩ ↦ ?_, fun ⟨m, ht0, hm_le, hm_lt, hst⟩ ↦
      ⟨ht0, (M.processAt_eq_of_jumpTime_le_lt v ω hm_le hm_lt).trans hst⟩⟩
    obtain ⟨m, hm_le, hm_lt⟩ := M.exists_jumpTime_lt_gt ht0 htop
    exact ⟨m, ht0, hm_le, hm_lt,
      (M.processAt_eq_of_jumpTime_le_lt v ω hm_le hm_lt).symm.trans hpt⟩
  have heq_all : {t : ℝ | M.processAt v t ω = y} =
      ({t : ℝ | t < 0 ∧ v = y}) ∪ {t : ℝ | 0 ≤ t ∧ M.processAt v t ω = y} := by
    ext t; simp only [Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨ht, hu⟩ ↦ by
      rw [M.processAt_of_neg v ht, hu]) And.right⟩
    rcases lt_or_ge t 0 with ht | ht
    · exact Or.inl ⟨ht, (M.processAt_of_neg v ht ω).symm.trans h⟩
    · exact Or.inr ⟨ht, h⟩
  rw [heq_all, heq]
  refine ((measurableSet_lt measurable_id measurable_const).inter
    (MeasurableSet.const (v = y))).union (MeasurableSet.iUnion fun m ↦ ?_)
  exact (measurableSet_le measurable_const measurable_id).inter
    ((measurableSet_le measurable_const measurable_id).inter
      ((measurableSet_lt measurable_id measurable_const).inter
        (MeasurableSet.const (M.stateAtStep v ω m = y))))

private lemma integrable_resolvent_path [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [DecidableEq S] {lam : ℝ} (hlam : 0 < lam) (v y : S)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime v ω = ⊤) :
    Integrable (fun ω ↦ ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-lam * t) * if M.processAt v t ω = y then 1 else 0) (markJumpClockMeasure ι) := by
  let E : Set (ℝ × JumpClockSpace ι) := ⋃ m : ℕ, {p : ℝ × JumpClockSpace ι |
    M.jumpTime v p.2 m ≤ p.1 ∧ p.1 < M.jumpTime v p.2 (m + 1) ∧ M.stateAtStep v p.2 m = y}
  have hE_meas : MeasurableSet E := M.measurableSet_jumpIntervals v y
  let F : ℝ × JumpClockSpace ι → ℝ := fun p ↦ Real.exp (-lam * p.1) * E.indicator (fun _ ↦ 1) p
  have hF_meas : Measurable F :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      (measurable_const.indicator hE_meas)
  have hF_sm : AEStronglyMeasurable (fun ω ↦ ∫ t, F (t, ω) ∂(volume.restrict (Set.Ioi 0)))
      (markJumpClockMeasure ι) :=
    (hF_meas.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
  have hae : (fun ω ↦ ∫ t, F (t, ω) ∂(volume.restrict (Set.Ioi 0))) =ᵐ[markJumpClockMeasure ι]
      fun ω ↦ ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-lam * t) * if M.processAt v t ω = y then 1 else 0 := by
    filter_upwards [hexp] with ω htop
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp only [F]
    rw [M.jumpIntervals_indicator_eq_of_explosion v y ht.le htop]
  refine (integrable_const lam⁻¹).mono' (hF_sm.congr hae) ?_
  filter_upwards [hexp] with ω htop
  have hnn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-lam * t) * if M.processAt v t ω = y then 1 else 0 :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦
      mul_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, ← integral_Ioi_exp_neg_mul hlam]
  refine setIntegral_mono_on ?_ (exp_neg_integrableOn_Ioi 0 hlam) measurableSet_Ioi fun t _ ↦ ?_
  · refine (exp_neg_integrableOn_Ioi 0 hlam).mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Measurable.ite (M.measurableSet_processAt_eq_of_explosion v y htop)
          measurable_const measurable_const).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      split_ifs <;> simp [(Real.exp_pos _).le]
  · split_ifs <;> simp [(Real.exp_pos _).le]

/-- **First-step resolvent identity.** For a non-explosive `MarkJumpProcess` and `lam > 0`,
`(lam + M.totalRate u) * M.resolvent lam u y` equals
`(if u = y then 1 else 0) + ∑ i, M.rate u i * M.resolvent lam (M.step i u) y`. -/
theorem resolvent_identity [MeasurableSpace S] [DiscreteMeasurableSpace S] [DecidableEq S]
    (hexp : ∀ u, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    {lam : ℝ} (hlam : 0 < lam) (u y : S) :
    (lam + M.totalRate u) * M.resolvent lam u y =
      (if u = y then 1 else 0) + ∑ i : ι, M.rate u i * M.resolvent lam (M.step i u) y := by
  let pathRes : S → JumpClockSpace ι → ℝ := fun v ω ↦
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * if M.processAt v t ω = y then 1 else 0
  have hpath_ae : ∀ᵐ ω ∂markJumpClockMeasure ι,
      pathRes u ω =
        (if u = y then 1 else 0) * ((1 - Real.exp (-lam * M.stepHold u (ω 0))) / lam) +
          Real.exp (-lam * M.stepHold u (ω 0)) *
            pathRes (M.step (M.stepMark u (ω 0)) u) (shiftJumpClock 1 ω) := by
    filter_upwards [M.ae_holdAtStep_pos u, hexp u] with ω hpos htop
    let h₀ : ℝ := M.stepHold u (ω 0)
    have hh₀_pos : 0 < h₀ := by simpa [h₀, holdAtStep_apply] using hpos 0
    have hjt0 : M.jumpTime u ω 0 = 0 := M.jumpTime_zero u ω
    have hjt1 : M.jumpTime u ω 1 = h₀ := by simp [h₀, jumpTime_succ, holdAtStep_apply]
    let f : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * if M.processAt u t ω = y then 1 else 0
    have hf_meas : Measurable f :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (Measurable.ite (M.measurableSet_processAt_eq_of_explosion u y htop)
          measurable_const measurable_const)
    have hf_int : IntegrableOn f (Set.Ioi 0) := by
      refine (exp_neg_integrableOn_Ioi 0 hlam).mono' hf_meas.aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      split_ifs <;> simp [(Real.exp_pos _).le]
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), f t =
        (∫ t in Set.Ioc 0 h₀, f t) + (∫ t in Set.Ioi h₀, f t) := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf_int.mono_set Set.Ioc_subset_Ioi_self)
        (hf_int.mono_set (Set.Ioi_subset_Ioi hh₀_pos.le)),
        Set.Ioc_union_Ioi_eq_Ioi hh₀_pos.le]
    have hleft : ∫ t in Set.Ioc 0 h₀, f t =
        (if u = y then 1 else 0) * ((1 - Real.exp (-lam * h₀)) / lam) := by
      rw [integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ t in Set.Ioo 0 h₀, f t =
          ∫ t in Set.Ioo 0 h₀, (if u = y then 1 else 0) * Real.exp (-lam * t) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, hth⟩ ↦ ?_
        have hpt : M.processAt u t ω = u := by
          simpa using M.processAt_eq_of_jumpTime_le_lt u ω (m := 0) (by linarith [hjt0])
            (by linarith [hjt1])
        simp only [f, hpt]; ring
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh₀_pos.le,
        intervalIntegral.integral_const_mul]
      have hderiv : ∀ t ∈ Set.uIcc 0 h₀,
          HasDerivAt (fun x : ℝ ↦ -Real.exp (-lam * x) / lam) (Real.exp (-lam * t)) t :=
        fun t _ ↦ by
          have h1 := ((hasDerivAt_id' t).const_mul (-lam)).exp.neg.div_const lam
          exact h1.congr_deriv (by simp only [mul_one]; field_simp [hlam.ne'])
      have hint_iv : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t)) volume 0 h₀ :=
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-lam * t)).intervalIntegrable 0 h₀
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
      congr 1; simp only [mul_zero, Real.exp_zero]; ring
    have hright : ∫ t in Set.Ioi h₀, f t =
        Real.exp (-lam * h₀) * pathRes (M.step (M.stepMark u (ω 0)) u) (shiftJumpClock 1 ω) := by
      have htrans : ∫ t in Set.Ioi h₀, f t = ∫ s in Set.Ioi (0 : ℝ), f (h₀ + s) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← integral_add_left_eq_self (μ := volume) _ h₀]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        dsimp only
        by_cases hs : 0 < s
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
            Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : h₀ < h₀ + s))]
        · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hs),
            Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (by linarith : ¬ h₀ < h₀ + s))]
      rw [htrans, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hproc_shift : M.processAt u (h₀ + s) ω =
          M.processAt (M.step (M.stepMark u (ω 0)) u) s (shiftJumpClock 1 ω) := by
        have hst1 : M.stateAtStep u ω 1 = M.step (M.stepMark u (ω 0)) u := by
          simp [stateAtStep_succ]
        have hs_pos : 0 < s := Set.mem_Ioi.mp hs
        obtain ⟨k, hk_le, hk_lt⟩ := M.exists_jumpTime_lt_gt (t₀ := h₀ + s)
          (by linarith [hh₀_pos, hs_pos]) htop
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          obtain rfl : k = 0 := by omega
          rw [hjt1] at hk_lt; linarith
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk_pos)
        rw [Nat.succ_eq_add_one] at hk_le hk_lt
        have hle' : M.jumpTime (M.step (M.stepMark u (ω 0)) u) (shiftJumpClock 1 ω) m ≤ s := by
          rw [← hst1, M.jumpTime_shiftJumpClock, hjt1]; linarith
        have hlt' :
            s < M.jumpTime (M.step (M.stepMark u (ω 0)) u) (shiftJumpClock 1 ω) (m + 1) := by
          rw [← hst1, M.jumpTime_shiftJumpClock, hjt1]; linarith
        rw [M.processAt_eq_of_jumpTime_le_lt u ω hk_le hk_lt,
          M.processAt_eq_of_jumpTime_le_lt _ (shiftJumpClock 1 ω) hle' hlt',
          ← hst1, M.stateAtStep_shiftJumpClock]
      dsimp only [f]
      rw [hproc_shift, show -lam * (h₀ + s) = -lam * h₀ + -lam * s by ring, Real.exp_add, mul_assoc]
    change ∫ t in Set.Ioi (0 : ℝ), f t = _
    rw [hsplit, hleft, hright]
  have hlaw0 := hasLaw_eval_markJumpClockMeasure (ι := ι) 0
  have hmgf : ∫ w : ι → ℝ, Real.exp (-lam * M.stepHold u w) ∂jumpClockStepMeasure ι =
      M.totalRate u / (M.totalRate u + lam) := by
    have hlawH := M.hasLaw_stepHold u
    have hq : 0 < M.totalRate u := M.totalRate_pos u
    have hneg : -lam < M.totalRate u := by linarith
    have hm_eq : ∫ w : ι → ℝ, Real.exp (-lam * M.stepHold u w) ∂jumpClockStepMeasure ι =
        ∫ x : ℝ, Real.exp (-lam * x) ∂expMeasure (M.totalRate u) := by
      rw [← hlawH.map_eq]
      exact (integral_map hlawH.aemeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).symm
    rw [hm_eq]
    simpa [ProbabilityTheory.mgf, sub_neg_eq_add] using
      TauCeti.Probability.mgf_id_expMeasure hq hneg
  have hterm1 : ∫ ω, (if u = y then 1 else 0) * ((1 - Real.exp (-lam * M.stepHold u (ω 0))) / lam)
      ∂markJumpClockMeasure ι = (if u = y then 1 else 0) / (lam + M.totalRate u) := by
    have hcomp : ∫ ω, (if u = y then 1 else 0) *
          ((1 - Real.exp (-lam * M.stepHold u (ω 0))) / lam) ∂markJumpClockMeasure ι =
        ∫ w : ι → ℝ, (if u = y then 1 else 0) * ((1 - Real.exp (-lam * M.stepHold u w)) / lam)
          ∂jumpClockStepMeasure ι := by
      rw [← hlaw0.map_eq, integral_map hlaw0.aemeasurable]
      exact (Measurable.const_mul ((Measurable.const_sub
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (M.measurable_stepHold u))) 1).div_const lam)
        _).aestronglyMeasurable
    rw [hcomp, integral_const_mul, integral_div, integral_sub (integrable_const 1) ?_]
    · rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        hmgf]
      have hq : 0 < M.totalRate u := M.totalRate_pos u
      have h1 : lam + M.totalRate u ≠ 0 := by linarith
      have h2 : M.totalRate u + lam ≠ 0 := by linarith
      field_simp [hlam.ne', h1, h2]; ring
    · refine (integrable_const (1 : ℝ)).mono'
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (M.measurable_stepHold u))).aestronglyMeasurable
        (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) (M.stepHold_nonneg u w)
  let _ : MeasurableSpace ι := ⊤
  have hint_i : ∀ i : ι, Integrable (fun ω ↦
      Real.exp (-lam * M.stepHold u (ω 0)) *
        (({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) (M.stepMark u (ω 0))) *
        pathRes (M.step i u) (shiftJumpClock 1 ω)) (markJumpClockMeasure ι) := fun i ↦ by
    have hg₂ : Integrable (fun ω ↦ pathRes (M.step i u) (shiftJumpClock 1 ω))
        (markJumpClockMeasure ι) :=
      (measurePreserving_shiftJumpClock (ι := ι) 1).integrable_comp_of_integrable
        (M.integrable_resolvent_path hlam (M.step i u) y (hexp (M.step i u)))
    have hm₁ : Measurable fun ω : JumpClockSpace ι ↦
        Real.exp (-lam * M.stepHold u (ω 0)) *
          (({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) (M.stepMark u (ω 0))) :=
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (M.measurable_stepHold u))).mul
        ((measurable_const.indicator (measurableSet_singleton i)).comp
          (M.measurable_stepMark u))).comp (measurable_pi_apply 0)
    refine hg₂.mono' (hm₁.aestronglyMeasurable.mul hg₂.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    have hpath_nn : 0 ≤ pathRes (M.step i u) (shiftJumpClock 1 ω) :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hpath_nn]
    have hexp_le : Real.exp (-lam * M.stepHold u (ω 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
        (M.stepHold_nonneg u (ω 0)))
    have hind_le : |(({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) (M.stepMark u (ω 0)))| ≤ 1 := by
      dsimp only [Set.indicator]; split_ifs <;> norm_num
    have hmul_le : Real.exp (-lam * M.stepHold u (ω 0)) *
        |(({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) (M.stepMark u (ω 0)))| ≤ 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) hexp_le).trans hind_le
    exact mul_le_of_le_one_left hpath_nn hmul_le
  have hterm2_i : ∀ i : ι,
      ∫ ω, Real.exp (-lam * M.stepHold u (ω 0)) *
        (({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) (M.stepMark u (ω 0))) *
        pathRes (M.step i u) (shiftJumpClock 1 ω) ∂markJumpClockMeasure ι =
      (M.rate u i / (lam + M.totalRate u)) * M.resolvent lam (M.step i u) y := fun i ↦ by
    have hind_shift : IndepFun (fun ω : JumpClockSpace ι ↦ ω 0) (shiftJumpClock 1)
        (markJumpClockMeasure ι) :=
      (indepFun_prefix_shiftJumpClock (ι := ι) 1).comp
        (measurable_pi_apply (0 : Fin 1)) measurable_id
    let g₁ : (ι → ℝ) → ℝ := fun w ↦
      Real.exp (-lam * M.stepHold u w) * ({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) (M.stepMark u w)
    have hg₁_meas : Measurable g₁ :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul (M.measurable_stepHold u))).mul
        ((measurable_const.indicator (measurableSet_singleton i)).comp (M.measurable_stepMark u))
    have hg₂_int : Integrable (pathRes (M.step i u)) (markJumpClockMeasure ι) :=
      M.integrable_resolvent_path hlam (M.step i u) y (hexp (M.step i u))
    have hg₁_map : AEStronglyMeasurable g₁
        ((markJumpClockMeasure ι).map fun ω : JumpClockSpace ι ↦ ω 0) := by
      rw [hlaw0.map_eq]; exact hg₁_meas.aestronglyMeasurable
    have hg₂_map : AEStronglyMeasurable (pathRes (M.step i u))
        ((markJumpClockMeasure ι).map (shiftJumpClock 1)) := by
      rw [(measurePreserving_shiftJumpClock (ι := ι) 1).map_eq]
      exact hg₂_int.aestronglyMeasurable
    have hind_int := ProbabilityTheory.IndepFun.integral_fun_comp_mul_comp hind_shift
      (measurable_pi_apply 0).aemeasurable (measurable_shiftJumpClock 1).aemeasurable
      hg₁_map hg₂_map
    change ∫ ω, g₁ (ω 0) * pathRes (M.step i u) (shiftJumpClock 1 ω) ∂markJumpClockMeasure ι = _
    rw [hind_int, ← integral_map (measurable_pi_apply 0).aemeasurable hg₁_map, hlaw0.map_eq,
      ← integral_map (measurable_shiftJumpClock 1).aemeasurable hg₂_map,
      (measurePreserving_shiftJumpClock (ι := ι) 1).map_eq]
    have hg₂_eq : ∫ ω', pathRes (M.step i u) ω' ∂markJumpClockMeasure ι =
        M.resolvent lam (M.step i u) y :=
      (M.resolvent_eq_integral_omega hlam (M.step i u) y (hexp (M.step i u))).symm
    have hind_hm := M.indepFun_stepHold_stepMark u
    have h_e_int : Integrable (fun w ↦ Real.exp (-lam * M.stepHold u w))
        (jumpClockStepMeasure ι) :=
      (integrable_const (1 : ℝ)).mono'
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (M.measurable_stepHold u))).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) (M.stepHold_nonneg u w))
    have h_m_int : Integrable (fun w ↦ ({i} : Set ι).indicator (fun _ ↦ (1 : ℝ))
        (M.stepMark u w)) (jumpClockStepMeasure ι) :=
      (integrable_const (1 : ℝ)).mono'
        ((measurable_const.indicator (measurableSet_singleton i)).comp
          (M.measurable_stepMark u)).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by dsimp only [Set.indicator]; split_ifs <;> norm_num)
    have hind_step_ind : IndepFun (fun w : ι → ℝ ↦ Real.exp (-lam * M.stepHold u w))
        (fun w : ι → ℝ ↦ ({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) (M.stepMark u w))
        (jumpClockStepMeasure ι) :=
      hind_hm.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
        (measurable_const.indicator (measurableSet_singleton i))
    have hind_step := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
      hind_step_ind h_e_int.aestronglyMeasurable h_m_int.aestronglyMeasurable
    have hmark_int : ∫ w, ({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) (M.stepMark u w)
        ∂jumpClockStepMeasure ι = M.rate u i / M.totalRate u := by
      have hpre : (fun w ↦ ({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) (M.stepMark u w)) =
          {w | M.stepMark u w = i}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext w; dsimp only [Set.indicator]; by_cases h : M.stepMark u w = i <;> simp [h]
      rw [hpre, integral_indicator (M.measurableSet_stepMark_eq u i), setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, M.jumpClockStepMeasure_stepMark_eq u i,
        ENNReal.toReal_ofReal (div_nonneg (M.rate_pos u i).le (M.totalRate_pos u).le)]
    rw [show ∫ w, g₁ w ∂jumpClockStepMeasure ι =
        ∫ w, Real.exp (-lam * M.stepHold u w) *
          ({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) (M.stepMark u w) ∂jumpClockStepMeasure ι
        from rfl,
      hind_step, hmgf, hmark_int, hg₂_eq]
    have hq : M.totalRate u ≠ 0 := (M.totalRate_pos u).ne'
    have hden : M.totalRate u + lam ≠ 0 := by linarith [M.totalRate_pos u]
    have hden' : lam + M.totalRate u ≠ 0 := by linarith [M.totalRate_pos u]
    congr 1; field_simp [hq, hden, hden']; ring
  have hdecomp : ∀ ω : JumpClockSpace ι,
      Real.exp (-lam * M.stepHold u (ω 0)) *
        pathRes (M.step (M.stepMark u (ω 0)) u) (shiftJumpClock 1 ω) =
      ∑ i : ι, Real.exp (-lam * M.stepHold u (ω 0)) *
        (({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) (M.stepMark u (ω 0))) *
        pathRes (M.step i u) (shiftJumpClock 1 ω) := fun ω ↦ by
    rw [Finset.sum_eq_single (M.stepMark u (ω 0)) (fun j _ hj ↦ by
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hj.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hterm2_sum :
      ∫ ω, Real.exp (-lam * M.stepHold u (ω 0)) *
        pathRes (M.step (M.stepMark u (ω 0)) u) (shiftJumpClock 1 ω) ∂markJumpClockMeasure ι =
      ∑ i : ι, (M.rate u i / (lam + M.totalRate u)) * M.resolvent lam (M.step i u) y := by
    simp_rw [hdecomp]
    rw [integral_finsetSum _ fun i _ ↦ hint_i i]
    exact Finset.sum_congr rfl fun i _ ↦ hterm2_i i
  have hint1 : Integrable (fun ω ↦ (if u = y then 1 else 0) *
      ((1 - Real.exp (-lam * M.stepHold u (ω 0))) / lam)) (markJumpClockMeasure ι) := by
    refine (integrable_const lam⁻¹).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (Measurable.const_mul ((Measurable.const_sub (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((M.measurable_stepHold u).comp (measurable_pi_apply 0))))
        1).div_const lam) _).aestronglyMeasurable
    · have h01 : 0 ≤ 1 - Real.exp (-lam * M.stepHold u (ω 0)) := sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
          (M.stepHold_nonneg u (ω 0))))
      have hbd1 : |(if u = y then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have hbd2 : |1 - Real.exp (-lam * M.stepHold u (ω 0))| ≤ 1 := by
        rw [abs_of_nonneg h01]; linarith [Real.exp_pos (-lam * M.stepHold u (ω 0))]
      calc
        ‖(if u = y then (1 : ℝ) else 0) *
            ((1 - Real.exp (-lam * M.stepHold u (ω 0))) / lam)‖
            = |(if u = y then (1 : ℝ) else 0)| *
                (|1 - Real.exp (-lam * M.stepHold u (ω 0))| / lam) := by
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hlam]
        _ ≤ 1 * (1 / lam) := by gcongr
        _ = lam⁻¹ := by rw [one_mul, one_div]
  have hint2 : Integrable (fun ω ↦ Real.exp (-lam * M.stepHold u (ω 0)) *
      pathRes (M.step (M.stepMark u (ω 0)) u) (shiftJumpClock 1 ω))
      (markJumpClockMeasure ι) :=
    (integrable_finsetSum _ fun i _ ↦ hint_i i).congr (ae_of_all _ fun ω ↦ (hdecomp ω).symm)
  have hres_eq : M.resolvent lam u y =
      (if u = y then 1 else 0) / (lam + M.totalRate u) +
        ∑ i : ι, (M.rate u i / (lam + M.totalRate u)) * M.resolvent lam (M.step i u) y := by
    rw [M.resolvent_eq_integral_omega hlam u y (hexp u)]
    change ∫ ω, pathRes u ω ∂markJumpClockMeasure ι = _
    rw [integral_congr_ae hpath_ae, integral_add hint1 hint2, hterm1, hterm2_sum]
  have hden : lam + M.totalRate u ≠ 0 := by linarith [M.totalRate_pos u]
  rw [hres_eq, mul_add, mul_div_cancel₀ _ hden, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hden]

end ProbabilityTheory.MarkJumpProcess
