module

public import PaperLib.Probability.LevyProcess.SymmetricGenerator

/-!
# Closed-Ball Strict Exit Times and Stopped Pure-Jump Dynkin Identities

This module develops the closed-ball strict exit time and stopped pure-jump Dynkin identities for
symmetric pure-jump Lévy processes on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), building on
`PaperLib.Probability.LevyProcess.SymmetricGenerator`:

1. **Closed-ball strict exit time** (`ProbabilityTheory.closedBallExitTime`): rational-skeleton
   representation (`ProbabilityTheory.setOf_closedBallExitTime_lt_ofReal`), measurability
   (`ProbabilityTheory.measurable_closedBallExitTime`), monotonicity in radius, and boundary norm
   lower bound at finite exit (`ProbabilityTheory.le_norm_eval_closedBallExitTime`).
2. **Stopped pure-jump Dynkin identities**: finite-horizon stopped expectation identity
   (`ProbabilityTheory.integral_eval_min_closedBallExitTime_sub_eq`), infinite-horizon upper
   bound (`ProbabilityTheory.lintegral_closedBallExitTime_le`), almost-sure finiteness
   (`ProbabilityTheory.ae_closedBallExitTime_lt_top`), integrability of $\tau_\rho^x$, terminal
   stopped Dynkin identity (`ProbabilityTheory.integral_eval_closedBallExitTime_eq`), and
   exterior lower bound (`ProbabilityTheory.le_lintegral_closedBallExitTime`).
3. **Non-vacuity and separation witnesses**: explicit symmetric compound Poisson witness and
   asymmetric separation witness showing reflection symmetry of $\nu$ is essential.

## Main declarations

* `ProbabilityTheory.closedBallExitTime`,
  `ProbabilityTheory.closedBallExitTime_def`,
  `ProbabilityTheory.closedBallExitTime_apply`,
  `ProbabilityTheory.closedBallExitTime_mono`,
  `ProbabilityTheory.setOf_closedBallExitTime_lt_ofReal`,
  `ProbabilityTheory.measurable_closedBallExitTime`,
  `ProbabilityTheory.le_norm_eval_closedBallExitTime`,
  `ProbabilityTheory.integral_eval_min_closedBallExitTime_sub_eq`,
  `ProbabilityTheory.lintegral_closedBallExitTime_le`,
  `ProbabilityTheory.ae_closedBallExitTime_lt_top`,
  `ProbabilityTheory.integrable_toReal_closedBallExitTime`,
  `ProbabilityTheory.integral_eval_closedBallExitTime_eq`,
  `ProbabilityTheory.le_lintegral_closedBallExitTime`.

## References

* Michal Ryznar, *On the mean exit time from a ball for a symmetric stable process*,
  arXiv:2503.12272 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Closed-ball strict exit time and stopped pure-jump Dynkin identity -/

section ClosedBallExitTime

variable {d : ℕ}

/-- First strict exit time $\tau_\rho^x(\omega) = \inf\{t > 0 : \|x + X_t(\omega)\| > \rho\}$ of the
shifted path $t \mapsto x + X_t(\omega)$ from the closed ball $\overline{B}(0, \rho)$. -/
def closedBallExitTime {Ω : Type*} (ρ : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 < t ∧ ρ < ‖x + X t ω‖})

/-- Defining equation for `ProbabilityTheory.closedBallExitTime`. -/
theorem closedBallExitTime_def {Ω : Type*} (ρ : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    closedBallExitTime ρ X x =
      fun ω ↦ sInf (ENNReal.ofReal '' {t : ℝ | 0 < t ∧ ρ < ‖x + X t ω‖}) := (rfl)

@[simp, grind =]
theorem closedBallExitTime_apply {Ω : Type*} (ρ : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    closedBallExitTime ρ X x ω =
      sInf (ENNReal.ofReal '' {t : ℝ | 0 < t ∧ ρ < ‖x + X t ω‖}) := (rfl)

/-- Enlarging the ball radius $\rho_1 \le \rho_2$ increases `closedBallExitTime` pathwise. -/
theorem closedBallExitTime_mono {Ω : Type*} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    closedBallExitTime ρ₁ X x ω ≤ closedBallExitTime ρ₂ X x ω :=
  sInf_le_sInf (Set.image_mono fun _ ht ↦ ⟨ht.1, hρ.trans_lt ht.2⟩)

private lemma continuousWithinAt_Ici_of_isCadlag {E : Type*} [TopologicalSpace E] {g : ℝ → E}
    (hg : IsCadlag (fun s : ℝ≥0 ↦ g (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt g (Ici t) t := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  let t' : ℝ≥0 := ⟨t, ht⟩
  have hmap : Tendsto Real.toNNReal (𝓝[>] t) (𝓝[>] t') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hc := (continuous_real_toNNReal.tendsto t).mono_left
            (nhdsWithin_le_nhds (s := Ioi t)); rwa [Real.toNNReal_of_nonneg ht] at hc)
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
          change t' < Real.toNNReal s
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s (ht.trans hs.le)]; exact hs)
  exact ((hg.isRightContinuous t').tendsto.comp hmap).congr'
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        simp [Real.coe_toNNReal s (ht.trans hs.le)])

/-- Rational-skeleton representation of strict pre-`t` exit events for a càdlàg Lévy process. -/
theorem setOf_closedBallExitTime_lt_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    {ω | closedBallExitTime ρ X x ω < ENNReal.ofReal t} =
      ⋃ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < t}, {ω | ρ < ‖x + X (q.val : ℝ) ω‖} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion, closedBallExitTime_apply]
  refine ⟨fun hlt ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have ht_pos : 0 < t := by
      by_contra hle; simp [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)] at hlt
    obtain ⟨_, ⟨s, ⟨hs0, hnorm⟩, rfl⟩, hst_enn⟩ := sInf_lt_iff.mp hlt
    have hst : s < t := (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp hst_enn
    have hrc : ContinuousWithinAt (fun r : ℝ ↦ ‖x + X r ω‖) (Ici s) s :=
      (continuous_norm.comp (continuous_const_add x)).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_Ici_of_isCadlag (hX.isCadlag ω) hs0.le)
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp hrc
      (‖x + X s ω‖ - ρ) (sub_pos.mpr hnorm)
    obtain ⟨q, hsq, hqb⟩ := exists_rat_btwn (lt_min hst (lt_add_of_pos_right s hδ))
    refine ⟨⟨q, hs0.trans hsq, hqb.trans_le (min_le_left _ _)⟩, ?_⟩
    have hd := hc hsq.le (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsq.le)]
      linarith [hqb.trans_le (min_le_right _ _)])
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  · have hin : ENNReal.ofReal (q.val : ℝ) ∈
        ENNReal.ofReal '' {s : ℝ | 0 < s ∧ ρ < ‖x + X s ω‖} :=
            ⟨(q.val : ℝ), ⟨q.property.1, hq⟩, rfl⟩
    exact (sInf_le hin).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
        (q.property.1.trans q.property.2)).mpr q.property.2)

/-- Measurability of `closedBallExitTime ρ X x` for any càdlàg Lévy process `X`. -/
theorem measurable_closedBallExitTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (closedBallExitTime ρ X x) := by
  refine measurable_of_Iio fun c ↦ ?_
  change MeasurableSet {ω | closedBallExitTime ρ X x ω < c}
  have hm_ofReal (t : ℝ) : MeasurableSet {ω | closedBallExitTime ρ X x ω < ENNReal.ofReal t} := by
    rw [setOf_closedBallExitTime_lt_ofReal hX ρ x t]
    exact MeasurableSet.iUnion fun q ↦ measurableSet_lt measurable_const
      (((measurable_const_add x).comp (hX.measurable_eval q.property.1.le)).norm)
  rcases eq_or_ne c ⊤ with rfl | hfin
  · rw [show {ω | closedBallExitTime ρ X x ω < ⊤} =
        ⋃ n : ℕ, {ω | closedBallExitTime ρ X x ω < ENNReal.ofReal ((n : ℝ) + 1)} by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, lt_top_iff_ne_top]
      exact ⟨fun hne ↦ let ⟨n, hn⟩ := exists_nat_gt (closedBallExitTime ρ X x ω).toReal
          ⟨n, ENNReal.ofReal_toReal hne ▸
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)⟩,
        fun ⟨_, hlt⟩ ↦ (hlt.trans ENNReal.ofReal_lt_top).ne⟩]
    exact MeasurableSet.iUnion fun n ↦ hm_ofReal ((n : ℝ) + 1)
  · rw [← ENNReal.ofReal_toReal hfin]; exact hm_ofReal c.toReal

/-- At any finite strict exit time, right-continuity of `X` forces
$\|x + X_{\tau_\rho^x(\omega)}(\omega)\| \ge \rho$. -/
theorem le_norm_eval_closedBallExitTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ω : Ω} (hfin : closedBallExitTime ρ X x ω ≠ ⊤) :
    ρ ≤ ‖x + X (closedBallExitTime ρ X x ω).toReal ω‖ := by
  set t₀ : ℝ := (closedBallExitTime ρ X x ω).toReal
  have ht₀_nn : 0 ≤ t₀ := ENNReal.toReal_nonneg
  have hofReal : ENNReal.ofReal t₀ = closedBallExitTime ρ X x ω := ENNReal.ofReal_toReal hfin
  have hex (k : ℕ) : ∃ s : ℝ, t₀ ≤ s ∧ s < t₀ + ((k : ℝ) + 1)⁻¹ ∧ ρ < ‖x + X s ω‖ := by
    have hpos_k : 0 < t₀ + ((k : ℝ) + 1)⁻¹ := add_pos_of_nonneg_of_pos ht₀_nn (by positivity)
    have hlt : closedBallExitTime ρ X x ω < ENNReal.ofReal (t₀ + ((k : ℝ) + 1)⁻¹) := by
      rw [← hofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_k).mpr (lt_add_of_pos_right t₀ (by positivity))
    obtain ⟨_, ⟨s, ⟨hs0, hnorm⟩, rfl⟩, hs_lt⟩ := sInf_lt_iff.mp hlt
    have hs_ge : t₀ ≤ s := (ENNReal.ofReal_le_ofReal_iff hs0.le).mp
      (hofReal ▸ sInf_le ⟨s, ⟨hs0, hnorm⟩, rfl⟩)
    exact ⟨s, hs_ge, (ENNReal.ofReal_lt_ofReal_iff hpos_k).mp hs_lt, hnorm⟩
  choose s hs_ge hs_lt hs_norm using hex
  have hs_lim : Tendsto s atTop (𝓝[Ici t₀] t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_add t₀)
        hs_ge fun k ↦ (hs_lt k).le)
      (Eventually.of_forall hs_ge)
  have hrc : ContinuousWithinAt (fun r : ℝ ↦ ‖x + X r ω‖) (Ici t₀) t₀ :=
    (continuous_norm.comp (continuous_const_add x)).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_Ici_of_isCadlag (hX.isCadlag ω) ht₀_nn)
  exact ge_of_tendsto' (hrc.tendsto.comp hs_lim) fun k ↦ (hs_norm k).le

private lemma measurable_eval_of_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : Ω → ℝ}
    (hτ : Measurable τ) (hnn : ∀ ω, 0 ≤ τ ω) :
    Measurable (fun ω ↦ X (τ ω) ω) := by
  let g (k : ℕ) (r : ℝ) : ℝ := ((⌊(2 : ℝ) ^ k * r⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k
  refine measurable_of_tendsto_metrizable (f := fun k ω ↦ X (g k (τ ω)) ω)
    (fun k ↦ (measurable_from_prod_countable_left
      (f := fun q : Ω × ℕ ↦ X (((q.2 : ℝ) + 1) / (2 : ℝ) ^ k) q.1)
      fun m : ℕ ↦ hX.measurable_eval
        (div_nonneg (add_nonneg (Nat.cast_nonneg m) zero_le_one) (by positivity))).comp
      (measurable_id.prodMk ((measurable_const.mul hτ).nat_floor)))
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hge (k : ℕ) : τ ω ≤ g k (τ ω) :=
    le_of_lt ((lt_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact Nat.lt_floor_add_one _))
  have hle (k : ℕ) : g k (τ ω) ≤ τ ω + ((2 : ℝ) ^ k)⁻¹ := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc g k (τ ω) = (⌊(2 : ℝ) ^ k * τ ω⌋₊ : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          simp [g, add_div, one_div]
      _ ≤ ((2 : ℝ) ^ k * τ ω) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          gcongr; exact Nat.floor_le (mul_nonneg h2.le (hnn ω))
      _ = τ ω + ((2 : ℝ) ^ k)⁻¹ := by rw [mul_div_cancel_left₀ _ h2.ne']
  exact (continuousWithinAt_Ici_of_isCadlag (g := fun s ↦ X s ω)
    (hX.isCadlag ω) (hnn ω)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add (τ ω))
        hge hle) (Eventually.of_forall hge))

private def dyadicSurvive {a : ℕ → EuclideanSpace ℝ (Fin d)} (ρ : ℝ) (k : ℕ) : Prop :=
  ∀ j ≤ k, ‖a j‖ ≤ ρ

private def dyadicExitStepCount (a : ℕ → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (N : ℕ) : ℕ :=
  by classical exact ∑ k ∈ Finset.range N, if dyadicSurvive (a := a) ρ k then 1 else 0

private lemma dyadicExitStep_props {a : ℕ → EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (ha0 : ‖a 0‖ ≤ ρ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (N : ℕ)
    [DecidablePred (dyadicSurvive (a := a) ρ)] :
    dyadicExitStepCount a ρ N ≤ N ∧
      (∑ k ∈ Finset.range N,
        if dyadicSurvive (a := a) ρ k then f (a (k + 1)) - f (a k) else 0) =
        f (a (dyadicExitStepCount a ρ N)) - f (a 0) ∧
      (∑ k ∈ Finset.range N, if dyadicSurvive (a := a) ρ k then h else 0) =
        (dyadicExitStepCount a ρ N : ℝ) * h ∧
      (dyadicExitStepCount a ρ N < N →
        0 < dyadicExitStepCount a ρ N ∧ ρ < ‖a (dyadicExitStepCount a ρ N)‖) ∧
      (∀ j ≤ N, ρ < ‖a j‖ → dyadicExitStepCount a ρ N ≤ j) := by
  have hK_def : ∀ M, dyadicExitStepCount a ρ M =
      ∑ k ∈ Finset.range M, if dyadicSurvive (a := a) ρ k then 1 else 0 := fun M ↦ by
    unfold dyadicExitStepCount
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : dyadicSurvive (a := a) ρ k <;> simp [hk]
  induction N with
  | zero => simp [hK_def 0]
  | succ N ih =>
    rcases ih with ⟨hKN_le, hsum_f, hsum_h, hlt_exit, hmin⟩
    have hK_succ : dyadicExitStepCount a ρ (N + 1) =
        dyadicExitStepCount a ρ N + if dyadicSurvive (a := a) ρ N then 1 else 0 := by
      rw [hK_def (N + 1), hK_def N, Finset.sum_range_succ]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hK_succ]
    by_cases hsN : dyadicSurvive (a := a) ρ N
    · have hall : ∀ k ∈ Finset.range N, dyadicSurvive (a := a) ρ k := fun k hk j hj ↦
        hsN j (hj.trans (Nat.le_of_lt (Finset.mem_range.mp hk)))
      have hK₀_eq : dyadicExitStepCount a ρ N = N := by
        rw [hK_def N]
        calc (∑ k ∈ Finset.range N, if dyadicSurvive (a := a) ρ k then 1 else 0)
              = ∑ _k ∈ Finset.range N, 1 := Finset.sum_congr rfl fun k hk ↦ by simp [hall k hk]
          _ = N := by simp
      simp only [hsN, ↓reduceIte, hK₀_eq] at hsum_f hsum_h ⊢
      refine ⟨le_rfl, by linarith, by rw [hsum_h]; push_cast; ring,
        fun hlt ↦ absurd hlt (lt_irrefl _), fun j hj hgt ↦ by
          by_contra hlt; exact not_le_of_gt hgt (hsN j (by omega))⟩
    · simp only [hsN, ↓reduceIte, add_zero]
      refine ⟨hKN_le.trans (Nat.le_succ N), hsum_f, hsum_h, fun _ ↦ ?_, fun j hj hgt ↦ ?_⟩
      · rcases lt_or_eq_of_le hKN_le with hlt₀ | heq
        · exact hlt_exit hlt₀
        · have hN_pos : 0 < N := by
            by_contra hN0
            exact hsN ((Nat.eq_zero_of_not_pos hN0) ▸
              fun j hj ↦ by rw [Nat.le_zero.mp hj]; exact ha0)
          have hprev : dyadicSurvive (a := a) ρ (N - 1) := by
            by_contra hnp
            have hlt_sum : dyadicExitStepCount a ρ N < ∑ _k ∈ Finset.range N, 1 := by
              rw [hK_def N]
              refine Finset.sum_lt_sum (fun k _ ↦ by split_ifs <;> omega)
                ⟨N - 1, Finset.mem_range.mpr (Nat.sub_lt hN_pos zero_lt_one), by simp [hnp]⟩
            simp [heq] at hlt_sum
          rw [heq]; refine ⟨hN_pos, ?_⟩
          by_contra hle_N
          exact hsN fun j hj ↦ by
            rcases eq_or_lt_of_le hj with rfl | hlt_j
            · exact not_lt.mp hle_N
            · exact hprev j (Nat.le_sub_one_of_lt hlt_j)
      · rcases eq_or_lt_of_le hj with rfl | hlt_j
        · exact hKN_le.trans (Nat.le_succ N)
        · exact hmin j (Nat.lt_succ_iff.mp hlt_j) hgt

private lemma indepFun_pre_step_aux {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} {X : ℝ → Ω → E} (hX : IsLevyProcess P X)
    {h : ℝ} (hh : 0 < h) (x : E) (ρ : ℝ) (k : ℕ) :
    IndepFun
      (fun ω : Ω ↦
        (({ω' : Ω | ∀ j ≤ k, ‖x + X ((j : ℝ) * h) ω'‖ ≤ ρ}.indicator (fun _ ↦ (1 : ℝ)) ω),
          x + X ((k : ℝ) * h) ω))
      (fun ω : Ω ↦ X (((k + 1 : ℕ) : ℝ) * h) ω - X ((k : ℝ) * h) ω) P := by
  let := hX.isProbabilityMeasure
  let u : ℕ → ℝ≥0 := fun j ↦ ⟨(j : ℝ) * h, by positivity⟩
  have hu_mono : Monotone u := fun i j hij ↦ by
    change (i : ℝ) * h ≤ (j : ℝ) * h
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh.le
  let Δ (r : ℕ) (ω : Ω) : E := X (u (r + 1) : ℝ) ω - X (u r : ℝ) ω
  have hΔ_meas (r : ℕ) : Measurable (Δ r) :=
    (hX.measurable_eval (u (r + 1)).val_nonneg).sub (hX.measurable_eval (u r).val_nonneg)
  have hind_B := (hX.hasIndepIncrements.nat hu_mono).indepFun_finset
    (Finset.range k) {k} (Finset.disjoint_singleton_right.mpr (Finset.notMem_range_self)) hΔ_meas
  let pref (v : Finset.range k → E) (j : ℕ) : E :=
    x + ∑ r : Finset.range k, if r.val < j then v r else 0
  have hpref_meas (j : ℕ) : Measurable (fun v : Finset.range k → E ↦ pref v j) :=
    (measurable_const_add x).comp (Finset.measurable_sum Finset.univ fun r _ ↦ by
      by_cases hrj : r.val < j
      · simp only [hrj, ite_true]; exact measurable_pi_apply r
      · simp only [hrj, ite_false]; exact measurable_const)
  let S : Set (Finset.range k → E) := ⋂ j ∈ Finset.range (k + 1), {v | ‖pref v j‖ ≤ ρ}
  have hS : MeasurableSet S := MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet
    fun j _ ↦ measurableSet_le (hpref_meas j).norm measurable_const
  let ψ : (Finset.range k → E) → ℝ × E :=
    fun v ↦ (S.indicator (fun _ ↦ (1 : ℝ)) v, pref v k)
  have hψ_meas : Measurable ψ := (measurable_const.indicator hS).prodMk (hpref_meas k)
  let proj (g : (({k} : Finset ℕ) → E)) : E := g ⟨k, Finset.mem_singleton_self k⟩
  have hproj_meas : Measurable proj :=
    measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ))
  have hpref_eq (ω : Ω) {j : ℕ} (hj : j ≤ k) :
      pref (fun r : Finset.range k ↦ Δ r.val ω) j = x + X ((j : ℝ) * h) ω := by
    have hsum : (∑ r : Finset.range k, if r.val < j then Δ r.val ω else 0) =
        ∑ m ∈ Finset.range j, (X (((m + 1 : ℕ) : ℝ) * h) ω - X ((m : ℝ) * h) ω) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun r ↦ r.val)
        (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
        (fun _ _ _ _ h12 ↦ Subtype.ext h12)
        (fun m hm ↦ ⟨⟨m, Finset.mem_range.mpr ((Finset.mem_range.mp hm).trans_le hj)⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩),
          rfl⟩)
        (fun _ _ ↦ rfl)
    rw [Finset.sum_range_sub (fun m ↦ X ((m : ℝ) * h) ω) j, Nat.cast_zero, zero_mul,
      hX.zero_apply ω, sub_zero] at hsum
    dsimp only [pref]; rw [hsum]
  refine (hind_B.comp hψ_meas hproj_meas).congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  dsimp only [Function.comp_apply, ψ]
  rw [hpref_eq ω le_rfl]; congr 1
  have hmem : (fun r : Finset.range k ↦ Δ r.val ω) ∈ S ↔
      ω ∈ {ω' : Ω | ∀ j ≤ k, ‖x + X ((j : ℝ) * h) ω'‖ ≤ ρ} := by
    simp only [S, mem_iInter, Finset.mem_range, Nat.lt_succ_iff, mem_ofPred_eq]
    exact ⟨fun hall j hj ↦ by simpa [hpref_eq ω hj] using hall j hj,
      fun hall j hj ↦ by simpa [hpref_eq ω hj] using hall j hj⟩
  by_cases hω : ω ∈ {ω' : Ω | ∀ j ≤ k, ‖x + X ((j : ℝ) * h) ω'‖ ≤ ρ}
  · rw [Set.indicator_of_mem (hmem.mpr hω), Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem (mt hmem.mp hω), Set.indicator_of_notMem hω]

private lemma dyadicExitStep_cond_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : LevyTriplet d}
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {ρ M c h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (k : ℕ) :
    ∫ ω, ({ω' : Ω | dyadicSurvive (a := fun j ↦ x + X ((j : ℝ) * h) ω') ρ k}.indicator
        (fun ω' ↦ f (x + X (((k + 1 : ℕ) : ℝ) * h) ω') - f (x + X ((k : ℝ) * h) ω') + c * h) ω)
        ∂P =
      ∫ ω, ({ω' : Ω | dyadicSurvive (a := fun j ↦ x + X ((j : ℝ) * h) ω') ρ k}.indicator
        (fun ω' ↦ (∫ w, f (x + X ((k : ℝ) * h) ω' + w)
            ∂(levyKhintchineSemigroup τ h.toNNReal)) -
          f (x + X ((k : ℝ) * h) ω') + c * h) ω) ∂P := by
  let := hX.isProbabilityMeasure
  set M₀ : ℝ := max M 0
  have hf_bd : ∀ y, |f y| ≤ M₀ := fun y ↦ (hM y).trans (le_max_left _ _)
  let E : Set Ω := {ω | dyadicSurvive (a := fun j ↦ x + X ((j : ℝ) * h) ω) ρ k}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ j : Fin (k + 1), {ω | ‖x + X ((j.val : ℝ) * h) ω‖ ≤ ρ} by
      ext ω; simp only [E, dyadicSurvive, mem_ofPred_eq, mem_iInter]
      exact ⟨fun hall j ↦ hall j.val (Nat.lt_succ_iff.mp j.isLt),
        fun hall j hj ↦ hall ⟨j, Nat.lt_succ_of_le hj⟩⟩]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      (((measurable_const_add x).comp (hX.measurable_eval
        (mul_nonneg (Nat.cast_nonneg _) hh.le))).norm) measurable_const
  let U (ω : Ω) : ℝ × EuclideanSpace ℝ (Fin d) :=
    (E.indicator (fun _ ↦ (1 : ℝ)) ω, x + X ((k : ℝ) * h) ω)
  let W (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
    X (((k + 1 : ℕ) : ℝ) * h) ω - X ((k : ℝ) * h) ω
  have hU_meas : Measurable U :=
    (measurable_const.indicator hE_meas).prodMk
      ((measurable_const_add x).comp (hX.measurable_eval (mul_nonneg (Nat.cast_nonneg _) hh.le)))
  have hW_meas : Measurable W :=
    (hX.measurable_eval (mul_nonneg (Nat.cast_nonneg _) hh.le)).sub
      (hX.measurable_eval (mul_nonneg (Nat.cast_nonneg _) hh.le))
  have hind_UW : IndepFun U W P := indepFun_pre_step_aux hX hh x ρ k
  have hW_law : P.map W = levyKhintchineSemigroup τ h.toNNReal := by
    have hmap := hX.map_sub_eq (s := (k : ℝ) * h) (t := ((k + 1 : ℕ) : ℝ) * h)
      (mul_nonneg (Nat.cast_nonneg _) hh.le) (by push_cast; nlinarith)
    have hdiff : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = (h.toNNReal : ℝ) := by
      rw [Real.coe_toNNReal h hh.le]; push_cast; ring
    rw [hmap, hdiff, hlaw h.toNNReal]
  let Φ : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    max 0 (min 1 p.1.1) * (f (p.1.2 + p.2) - f p.1.2 + c * h)
  have hΦ_cont : Continuous Φ :=
    (continuous_const.max (continuous_const.min continuous_fst.fst)).mul
      (((hf_uc.continuous.comp (continuous_fst.snd.add continuous_snd)).sub
        (hf_uc.continuous.comp continuous_fst.snd)).add continuous_const)
  have hΦ_bd (p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
      ‖Φ p‖ ≤ 2 * M₀ + |c| * h := by
    dsimp only [Φ]
    have h01 : 0 ≤ max 0 (min 1 p.1.1) ∧ max 0 (min 1 p.1.1) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h01.1]
    calc max 0 (min 1 p.1.1) * |f (p.1.2 + p.2) - f p.1.2 + c * h|
          ≤ 1 * (|f (p.1.2 + p.2) - f p.1.2| + |c * h|) :=
            mul_le_mul h01.2 (abs_add_le _ _) (abs_nonneg _) zero_le_one
      _ ≤ 2 * M₀ + |c| * h := by
            rw [one_mul, abs_mul, abs_of_pos hh]
            linarith [abs_sub (f (p.1.2 + p.2)) (f p.1.2), hf_bd (p.1.2 + p.2), hf_bd p.1.2]
  let Ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    ∫ w, Φ (q, w) ∂(levyKhintchineSemigroup τ h.toNNReal)
  have hΨ_meas : Measurable Ψ := hΦ_cont.stronglyMeasurable.integral_prod_right'.measurable
  have hprod_eq := hind_UW.map_prod_eq_prod_map_map hU_meas.aemeasurable hW_meas.aemeasurable
  have hint_prod : Integrable Φ ((P.map U).prod (P.map W)) :=
    Integrable.of_bound hΦ_cont.aestronglyMeasurable (2 * M₀ + |c| * h) (ae_of_all _ hΦ_bd)
  have hstep1 : ∫ ω, Φ (U ω, W ω) ∂P = ∫ ω, Ψ (U ω) ∂P := by
    rw [← integral_map (hU_meas.prodMk hW_meas).aemeasurable hΦ_cont.aestronglyMeasurable,
      hprod_eq, integral_prod _ hint_prod]
    have hinner_eq : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
        ∫ w, Φ (q, w) ∂(P.map W) = Ψ q := fun q ↦ by rw [hW_law]
    simp_rw [hinner_eq]
    exact integral_map hU_meas.aemeasurable hΨ_meas.aestronglyMeasurable
  have hlhs : ∀ ω : Ω,
      E.indicator (fun ω' ↦
        f (x + X (((k + 1 : ℕ) : ℝ) * h) ω') - f (x + X ((k : ℝ) * h) ω') + c * h) ω =
      Φ (U ω, W ω) := fun ω ↦ by
    dsimp only [Φ, U, W]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
        show max 0 (min (1 : ℝ) 1) = 1 by norm_num, one_mul]
      congr 2; congr 1; abel
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω,
        show max 0 (min (1 : ℝ) 0) = 0 by norm_num, zero_mul]
  have hrhs : ∀ ω : Ω,
      E.indicator (fun ω' ↦
        (∫ w, f (x + X ((k : ℝ) * h) ω' + w) ∂(levyKhintchineSemigroup τ h.toNNReal)) -
          f (x + X ((k : ℝ) * h) ω') + c * h) ω =
      Ψ (U ω) := fun ω ↦ by
    dsimp only [Ψ, Φ, U]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      simp_rw [show max 0 (min (1 : ℝ) 1) = 1 by norm_num, one_mul]
      set μ := levyKhintchineSemigroup τ h.toNNReal
      have hf_int : Integrable (fun w ↦ f (x + X ((k : ℝ) * h) ω + w)) μ :=
        Integrable.of_bound
          (hf_uc.continuous.comp (continuous_const_add _)).aestronglyMeasurable M₀
          (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hf_bd _)
      have hsub : ∫ w, (f (x + X ((k : ℝ) * h) ω + w) - f (x + X ((k : ℝ) * h) ω)) ∂μ =
          (∫ w, f (x + X ((k : ℝ) * h) ω + w) ∂μ) - f (x + X ((k : ℝ) * h) ω) := by
        have hs := integral_sub hf_int (integrable_const (f (x + X ((k : ℝ) * h) ω)))
        rw [integral_const, probReal_univ, one_smul] at hs; exact hs
      have hadd : ∫ w, ((f (x + X ((k : ℝ) * h) ω + w) - f (x + X ((k : ℝ) * h) ω)) + c * h) ∂μ =
          (∫ w, (f (x + X ((k : ℝ) * h) ω + w) - f (x + X ((k : ℝ) * h) ω)) ∂μ) +
            ∫ _, c * h ∂μ :=
        integral_add (hf_int.sub (integrable_const (f (x + X ((k : ℝ) * h) ω))))
          (integrable_const (c * h))
      rw [hsub, integral_const, probReal_univ, one_smul] at hadd; exact hadd.symm
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
      simp_rw [show max 0 (min (1 : ℝ) 0) = 0 by norm_num, zero_mul]
      exact (integral_zero (EuclideanSpace ℝ (Fin d)) ℝ).symm
  rw [funext hlhs, funext hrhs]; exact hstep1

/-- **Finite-horizon stopped pure-jump Dynkin identity on closed balls**: for a symmetric pure-jump
càdlàg Lévy process $X$ starting inside $\overline{B}(0, \rho)$ ($\|x\| \le \rho < R$), if $f$ is
uniformly continuous, bounded, $C^2$ on $B(0, R)$, and satisfies
`symJumpGenerator τ.levyMeasure f = -c` on $\overline{B}(0, \rho)$, then for all $t \ge 0$,
$\mathbb{E}[f(x + X_{t \wedge \tau_\rho^x})] - f(x) = -c\,\mathbb{E}[t \wedge \tau_\rho^x]$. -/
theorem integral_eval_min_closedBallExitTime_sub_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X)
    {τ : LevyTriplet d} (hdrift : τ.drift = 0) (hcov : τ.cov = 0)
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {ρ R M c : ℝ} (hρR : ρ < R) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 R))
    (hgen : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
      symJumpGenerator τ.levyMeasure f y = -c)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, f (x + X (min (ENNReal.ofReal t) (closedBallExitTime ρ X x ω)).toReal ω) ∂P - f x =
      -c * ∫ ω, (min (ENNReal.ofReal t) (closedBallExitTime ρ X x ω)).toReal ∂P := by
  classical
  let := hX.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hX.zero_apply]
  set M₀ : ℝ := max M 0
  have hf_bd : ∀ y, |f y| ≤ M₀ := fun y ↦ (hM y).trans (le_max_left _ _)
  set σ : Ω → ℝ := fun ω ↦ (min (ENNReal.ofReal t) (closedBallExitTime ρ X x ω)).toReal
  have hσ_nn (ω : Ω) : 0 ≤ σ ω := ENNReal.toReal_nonneg
  have hσ_le (ω : Ω) : σ ω ≤ t :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
      (ENNReal.toReal_ofReal ht_pos.le)
  have hσ_meas : Measurable σ :=
    (measurable_const.min (measurable_closedBallExitTime hX ρ x)).ennreal_toReal
  let hn (n : ℕ) : ℝ := t / (2 : ℝ) ^ n
  have hhn_pos (n : ℕ) : 0 < hn n := by dsimp only [hn]; positivity
  let Kn (n : ℕ) (ω : Ω) : ℕ :=
    dyadicExitStepCount (fun j ↦ x + X ((j : ℝ) * hn n) ω) ρ (2 ^ n)
  let τn (n : ℕ) (ω : Ω) : ℝ := (Kn n ω : ℝ) * hn n
  have hsurv_meas (n k : ℕ) :
      MeasurableSet {ω | dyadicSurvive (a := fun j ↦ x + X ((j : ℝ) * hn n) ω) ρ k} := by
    rw [show {ω | dyadicSurvive (a := fun j ↦ x + X ((j : ℝ) * hn n) ω) ρ k} =
        ⋂ j : Fin (k + 1), {ω | ‖x + X ((j.val : ℝ) * hn n) ω‖ ≤ ρ} by
      ext ω; simp only [dyadicSurvive, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h j ↦ h j.val (Nat.lt_succ_iff.mp j.isLt),
        fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩⟩]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      (((measurable_const_add x).comp (hX.measurable_eval (by positivity))).norm) measurable_const
  have hτn_meas (n : ℕ) : Measurable (τn n) := by
    refine ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp ?_).mul_const (hn n)
    have hKn_eq : Kn n = fun ω ↦ ∑ k ∈ Finset.range (2 ^ n),
        if dyadicSurvive (a := fun j ↦ x + X ((j : ℝ) * hn n) ω) ρ k then 1 else 0 := by
      ext ω; simp [Kn, dyadicExitStepCount]
    rw [hKn_eq]
    exact Finset.measurable_sum (Finset.range (2 ^ n)) fun k _ ↦
      Measurable.ite (hsurv_meas n k) measurable_const measurable_const
  have hprops (n : ℕ) (ω : Ω) :=
    dyadicExitStep_props (a := fun j ↦ x + X ((j : ℝ) * hn n) ω) (ρ := ρ)
      (by simpa [hX.zero_apply ω] using hx) f (hn n) (2 ^ n)
  have hτn_ge (n : ℕ) (ω : Ω) : σ ω ≤ τn n ω := by
    rcases hprops n ω with ⟨hK_le, _, _, hlt_exit, _⟩
    rcases lt_or_eq_of_le hK_le with hlt | heq
    · obtain ⟨hK_pos, hnorm⟩ := hlt_exit hlt
      have hexit_le : closedBallExitTime ρ X x ω ≤ ENNReal.ofReal (τn n ω) :=
        sInf_le ⟨τn n ω, ⟨mul_pos (Nat.cast_pos.mpr hK_pos) (hhn_pos n), hnorm⟩, rfl⟩
      exact (ENNReal.toReal_mono (ENNReal.ofReal_ne_top)
        ((min_le_right _ _).trans hexit_le)).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (hhn_pos n).le))
    · have hτn_eq : τn n ω = t := by
        dsimp only [τn, Kn, hn]; rw [heq]; push_cast
        have h2pow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        field_simp [h2pow]
      rw [hτn_eq]; exact hσ_le ω
  have hτn_le (n : ℕ) (ω : Ω) : τn n ω ≤ t := by
    rcases hprops n ω with ⟨hK_le, _, _, _, _⟩
    have hcast : (Kn n ω : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hK_le
    dsimp only [τn, hn]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hcast ht_pos.le).trans_eq (mul_comm _ _)
  have hτn_lim (ω : Ω) : Tendsto (fun n : ℕ ↦ τn n ω) atTop (𝓝 (σ ω)) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    by_cases hge_t : ENNReal.ofReal t ≤ closedBallExitTime ρ X x ω
    · have hσ_eq : σ ω = t := by
        dsimp only [σ]; rw [min_eq_left hge_t, ENNReal.toReal_ofReal ht_pos.le]
      refine ⟨0, fun n _ ↦ ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτn_ge n ω))]
      linarith [hτn_le n ω, hσ_eq]
    · have hlt_t : closedBallExitTime ρ X x ω < ENNReal.ofReal t := not_le.mp hge_t
      have hfin : closedBallExitTime ρ X x ω ≠ ⊤ := (hlt_t.trans ENNReal.ofReal_lt_top).ne
      have hσ_eq : σ ω = (closedBallExitTime ρ X x ω).toReal := by
        dsimp only [σ]; rw [min_eq_right hlt_t.le]
      have hσ_lt_t : σ ω < t := by
        rw [hσ_eq]
        exact ((ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt_t).trans_eq
          (ENNReal.toReal_ofReal ht_pos.le)
      set b₁ : ℝ := min t (σ ω + δ)
      have hσ_lt_b₁ : closedBallExitTime ρ X x ω < ENNReal.ofReal b₁ := by
        rw [← ENNReal.ofReal_toReal hfin, ← hσ_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_min ht_pos (by linarith [hσ_nn ω]))).mpr
          (lt_min hσ_lt_t (lt_add_of_pos_right _ hδ))
      obtain ⟨_, ⟨s, ⟨hs0, hnorm_s⟩, rfl⟩, hs_lt_b₁⟩ := sInf_lt_iff.mp hσ_lt_b₁
      have hs_lt : s < b₁ :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_min ht_pos (by linarith [hσ_nn ω]))).mp hs_lt_b₁
      have hrc : ContinuousWithinAt (fun r : ℝ ↦ ‖x + X r ω‖) (Ici s) s :=
        (continuous_norm.comp (continuous_const_add x)).continuousAt.comp_continuousWithinAt
          (continuousWithinAt_Ici_of_isCadlag (hX.isCadlag ω) hs0.le)
      obtain ⟨δs, hδs, hc_s⟩ := Metric.continuousWithinAt_iff.mp hrc
        (‖x + X s ω‖ - ρ) (sub_pos.mpr hnorm_s)
      set b : ℝ := min b₁ (s + δs)
      have hsb : s < b := lt_min hs_lt (lt_add_of_pos_right s hδs)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / (b - s))
      refine ⟨N₀, fun n hn_ge ↦ ?_⟩
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hmesh : hn n < b - s := by
        dsimp only [hn]; rw [div_lt_iff₀ h2n_pos]
        have hlt_pow : (N₀ : ℝ) < (2 : ℝ) ^ n :=
          (Nat.cast_le.mpr hn_ge).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
        nlinarith [(div_lt_iff₀ (sub_pos.mpr hsb)).mp hN₀, sub_pos.mpr hsb]
      let j : ℕ := ⌊s / hn n⌋₊ + 1
      have hj_gt : s < (j : ℝ) * hn n := by
        have := (div_lt_iff₀ (hhn_pos n)).mp (Nat.lt_floor_add_one (s / hn n))
        simpa only [j, Nat.cast_add, Nat.cast_one] using this
      have hj_lt : (j : ℝ) * hn n < b := by
        have hfl : (⌊s / hn n⌋₊ : ℝ) * hn n ≤ s :=
          (le_div_iff₀ (hhn_pos n)).mp (Nat.floor_le (div_nonneg hs0.le (hhn_pos n).le))
        have hexp_j : (j : ℝ) * hn n = (⌊s / hn n⌋₊ : ℝ) * hn n + hn n := by
          simp only [j, Nat.cast_add, Nat.cast_one]; ring
        linarith
      have hj_le_2n : j ≤ 2 ^ n := by
        have hlt_t' : (j : ℝ) * hn n < t :=
          hj_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        dsimp only [hn] at hlt_t'
        have : (j : ℝ) < (2 : ℝ) ^ n := by
          rw [mul_div_assoc', div_lt_iff₀ h2n_pos] at hlt_t'; nlinarith
        exact Nat.le_of_lt (by exact_mod_cast this)
      have hnorm_j : ρ < ‖x + X ((j : ℝ) * hn n) ω‖ := by
        have hd := hc_s hj_gt.le (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj_gt.le)]
          linarith [hj_lt.trans_le (min_le_right _ _)])
        rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
      have hτn_lt : τn n ω < σ ω + δ := by
        calc τn n ω ≤ (j : ℝ) * hn n :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((hprops n ω).2.2.2.2 j hj_le_2n hnorm_j))
                (hhn_pos n).le
          _ < b := hj_lt
          _ ≤ σ ω + δ := (min_le_left _ _).trans (min_le_right _ _)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτn_ge n ω))]; linarith
  have hlim_f : Tendsto (fun n : ℕ ↦ ∫ ω, f (x + X (τn n ω) ω) ∂P) atTop
      (𝓝 (∫ ω, f (x + X (σ ω) ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M₀)
      (fun n ↦ (hf_uc.continuous.measurable.comp ((measurable_const_add x).comp
        (measurable_eval_of_measurable hX (hτn_meas n)
          fun ω ↦ mul_nonneg (Nat.cast_nonneg _) (hhn_pos n).le))).aestronglyMeasurable)
      (integrable_const M₀)
      (fun n ↦ ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hf_bd _)
      (ae_of_all _ fun ω ↦ ?_)
    have hrc : ContinuousWithinAt (fun r : ℝ ↦ f (x + X r ω)) (Ici (σ ω)) (σ ω) :=
      (hf_uc.continuous.comp (continuous_const_add x)).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_Ici_of_isCadlag (hX.isCadlag ω) (hσ_nn ω))
    exact hrc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hτn_lim ω) (Eventually.of_forall fun n ↦ hτn_ge n ω))
  have hlim_t : Tendsto (fun n : ℕ ↦ ∫ ω, τn n ω ∂P) atTop (𝓝 (∫ ω, σ ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ t)
      (fun n ↦ (hτn_meas n).aestronglyMeasurable) (integrable_const t)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hhn_pos n).le)]; exact hτn_le n ω)
      (ae_of_all _ hτn_lim)
  have hlim_diff : Tendsto (fun n : ℕ ↦
      ((∫ ω, f (x + X (τn n ω) ω) ∂P) - f x) - (-c * ∫ ω, τn n ω ∂P)) atTop
      (𝓝 (((∫ ω, f (x + X (σ ω) ω) ∂P) - f x) - (-c * ∫ ω, σ ω ∂P))) :=
    (hlim_f.sub tendsto_const_nhds).sub (hlim_t.const_mul (-c))
  suffices hzero : ((∫ ω, f (x + X (σ ω) ω) ∂P) - f x) - (-c * ∫ ω, σ ω ∂P) = 0 by linarith
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
  rw [sub_zero]
  have hunif := uniform_tendsto_semigroup_generator_closedBall hdrift hcov hsym hρR hf_uc hM hf_c2
    (ε / t) (div_pos hε ht_pos)
  have hhn_lim : Tendsto hn atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [hn, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul t)
      (Eventually.of_forall hhn_pos)
  refine le_of_tendsto hlim_diff.abs ?_
  filter_upwards [hhn_lim.eventually hunif] with n hn_gen
  let Ek (k : ℕ) : Set Ω := {ω | dyadicSurvive (a := fun j ↦ x + X ((j : ℝ) * hn n) ω) ρ k}
  have hstep_int (k : ℕ) : Integrable (fun ω ↦
      (Ek k).indicator (fun ω' ↦
        f (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω') - f (x + X ((k : ℝ) * hn n) ω') + c * hn n) ω)
      P := by
    have hm : Measurable fun ω' ↦
        f (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω') - f (x + X ((k : ℝ) * hn n) ω') + c * hn n :=
      (((hf_uc.continuous.measurable.comp ((measurable_const_add x).comp
        (hX.measurable_eval (mul_nonneg (Nat.cast_nonneg _) (hhn_pos n).le)))).sub
        (hf_uc.continuous.measurable.comp ((measurable_const_add x).comp
          (hX.measurable_eval (mul_nonneg (Nat.cast_nonneg _) (hhn_pos n).le))))).add
        measurable_const)
    refine Integrable.of_bound (hm.indicator (hsurv_meas n k)).aestronglyMeasurable
      (2 * M₀ + |c| * hn n) (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ Ek k
    · rw [Set.indicator_of_mem hω, Real.norm_eq_abs]
      calc |f (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω) - f (x + X ((k : ℝ) * hn n) ω) + c * hn n|
            ≤ |f (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω) - f (x + X ((k : ℝ) * hn n) ω)| +
                |c * hn n| := abs_add_le _ _
        _ ≤ 2 * M₀ + |c| * hn n := by
            rw [abs_mul, abs_of_pos (hhn_pos n)]
            linarith [abs_sub (f (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω))
              (f (x + X ((k : ℝ) * hn n) ω)),
              hf_bd (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω),
              hf_bd (x + X ((k : ℝ) * hn n) ω)]
    · rw [Set.indicator_of_notMem hω, norm_zero]; positivity
  have htel_eq : ((∫ ω, f (x + X (τn n ω) ω) ∂P) - f x) - (-c * ∫ ω, τn n ω ∂P) =
      ∑ k ∈ Finset.range (2 ^ n), ∫ ω,
        (Ek k).indicator (fun ω' ↦
          f (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω') - f (x + X ((k : ℝ) * hn n) ω') + c * hn n) ω
        ∂P := by
    rw [← integral_finsetSum (Finset.range (2 ^ n)) fun k _ ↦ hstep_int k]
    have hpt : ∀ ω : Ω,
        (∑ k ∈ Finset.range (2 ^ n),
          (Ek k).indicator (fun ω' ↦
            f (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω') - f (x + X ((k : ℝ) * hn n) ω') +
              c * hn n) ω) =
          (f (x + X (τn n ω) ω) - f x) + c * τn n ω := fun ω ↦ by
      rcases hprops n ω with ⟨_, hsum_f, hsum_h, _, _⟩
      rw [Nat.cast_zero, zero_mul, hX.zero_apply ω, add_zero] at hsum_f
      have hsplit_k : ∀ k ∈ Finset.range (2 ^ n),
          (Ek k).indicator (fun ω' ↦
            f (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω') - f (x + X ((k : ℝ) * hn n) ω') +
              c * hn n) ω =
          (if dyadicSurvive (a := fun j ↦ x + X ((j : ℝ) * hn n) ω) ρ k then
            f (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω) - f (x + X ((k : ℝ) * hn n) ω) else 0) +
            c * (if dyadicSurvive (a := fun j ↦ x + X ((j : ℝ) * hn n) ω) ρ k then
              hn n else 0) := fun k _ ↦ by
        by_cases hk : dyadicSurvive (a := fun j ↦ x + X ((j : ℝ) * hn n) ω) ρ k
        · have hmem : ω ∈ Ek k := hk; rw [Set.indicator_of_mem hmem]; simp [hk]
        · have hnmem : ω ∉ Ek k := hk; rw [Set.indicator_of_notMem hnmem]; simp [hk]
      rw [Finset.sum_congr rfl hsplit_k, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_f, hsum_h]
    have hf_τn_int : Integrable (fun ω ↦ f (x + X (τn n ω) ω)) P :=
      Integrable.of_bound (hf_uc.continuous.measurable.comp ((measurable_const_add x).comp
        (measurable_eval_of_measurable hX (hτn_meas n)
          fun ω ↦ mul_nonneg (Nat.cast_nonneg _) (hhn_pos n).le))).aestronglyMeasurable M₀
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hf_bd _)
    have hτn_int : Integrable (τn n) P :=
      Integrable.of_bound (hτn_meas n).aestronglyMeasurable t (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hhn_pos n).le)]; exact hτn_le n ω)
    simp_rw [hpt]
    have hint_eq : ∫ ω, (f (x + X (τn n ω) ω) - f x + c * τn n ω) ∂P =
        (∫ ω, f (x + X (τn n ω) ω) ∂P - f x) + c * ∫ ω, τn n ω ∂P := by
      have hf_sub : ∫ ω, (f (x + X (τn n ω) ω) - f x) ∂P =
          ∫ ω, f (x + X (τn n ω) ω) ∂P - f x := by
        have hs := integral_sub hf_τn_int (integrable_const (f x))
        rw [integral_const, probReal_univ, one_smul] at hs; exact hs
      have hsum : ∫ ω, ((f (x + X (τn n ω) ω) - f x) + c * τn n ω) ∂P =
          (∫ ω, (f (x + X (τn n ω) ω) - f x) ∂P) + ∫ ω, c * τn n ω ∂P :=
        integral_add (hf_τn_int.sub (integrable_const (f x))) (hτn_int.const_mul c)
      rw [hf_sub, integral_const_mul] at hsum; exact hsum
    rw [hint_eq]; ring
  rw [htel_eq]
  calc |∑ k ∈ Finset.range (2 ^ n), ∫ ω,
          (Ek k).indicator (fun ω' ↦
            f (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω') - f (x + X ((k : ℝ) * hn n) ω') + c * hn n) ω
          ∂P|
        ≤ ∑ k ∈ Finset.range (2 ^ n), |∫ ω,
            (Ek k).indicator (fun ω' ↦
              f (x + X (((k + 1 : ℕ) : ℝ) * hn n) ω') - f (x + X ((k : ℝ) * hn n) ω') +
                c * hn n) ω ∂P| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (2 ^ n), hn n * (ε / t) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [dyadicExitStep_cond_integral hX hlaw (hhn_pos n) x hf_uc hM k]
          set G : Ω → ℝ := fun ω ↦
            (Ek k).indicator (fun ω' ↦
              (∫ w, f (x + X ((k : ℝ) * hn n) ω' + w)
                ∂(levyKhintchineSemigroup τ (hn n).toNNReal)) -
                f (x + X ((k : ℝ) * hn n) ω') + c * hn n) ω
          have hG_bd : ∀ ω, |G ω| ≤ hn n * (ε / t) := fun ω ↦ by
            dsimp only [G]
            by_cases hsurv : ω ∈ Ek k
            · rw [Set.indicator_of_mem hsurv]
              have hy_mem : x + X ((k : ℝ) * hn n) ω ∈
                  Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := by
                simpa [Metric.mem_closedBall] using hsurv k le_rfl
              have hrew : (∫ w, f (x + X ((k : ℝ) * hn n) ω + w)
                  ∂(levyKhintchineSemigroup τ (hn n).toNNReal)) -
                  f (x + X ((k : ℝ) * hn n) ω) + c * hn n =
                  hn n * (((∫ w, f (x + X ((k : ℝ) * hn n) ω + w)
                    ∂(levyKhintchineSemigroup τ (hn n).toNNReal)) -
                    f (x + X ((k : ℝ) * hn n) ω)) / hn n -
                    symJumpGenerator τ.levyMeasure f (x + X ((k : ℝ) * hn n) ω)) := by
                rw [hgen _ hy_mem]; field_simp [(hhn_pos n).ne']; ring
              rw [hrew, abs_mul, abs_of_pos (hhn_pos n)]
              exact mul_le_mul_of_nonneg_left (hn_gen _ hy_mem) (hhn_pos n).le
            · rw [Set.indicator_of_notMem hsurv, abs_zero]; positivity
          by_cases hG_int : Integrable G P
          · calc |∫ ω, G ω ∂P| ≤ ∫ ω, |G ω| ∂P := by
                  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm G
              _ ≤ ∫ _, hn n * (ε / t) ∂P := integral_mono hG_int.abs (integrable_const _) hG_bd
              _ = hn n * (ε / t) := by rw [integral_const, probReal_univ, one_smul]
          · rw [integral_undef hG_int, abs_zero]; positivity
    _ = ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [hn]; push_cast
          have h2pow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
          field_simp [ht_pos.ne', h2pow]

/-- **Expected exit-time upper bound**: under `c > 0` and `f ≥ 0`,
$\mathbb{E}[\tau_\rho^x] \le f(x) / c$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem lintegral_closedBallExitTime_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0)
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {ρ R M c : ℝ} (hc : 0 < c) (hρR : ρ < R) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 R))
    (hgen : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
      symJumpGenerator τ.levyMeasure f y = -c) :
    ∫⁻ ω, closedBallExitTime ρ X x ω ∂P ≤ ENNReal.ofReal (f x / c) := by
  let := hX.isProbabilityMeasure
  have hτ_meas := measurable_closedBallExitTime hX ρ x
  have hiSup : ∀ ω, (⨆ n : ℕ, min (ENNReal.ofReal (n : ℝ)) (closedBallExitTime ρ X x ω)) =
      closedBallExitTime ρ X x ω := fun ω ↦ by
    refine le_antisymm (iSup_le fun n ↦ min_le_right _ _) ?_
    rcases eq_or_ne (closedBallExitTime ρ X x ω) ⊤ with htop | hfin
    · rw [htop, top_le_iff]
      refine le_antisymm le_top (le_of_forall_lt fun r hr ↦ ?_)
      obtain ⟨n, hn⟩ := exists_nat_gt r.toReal
      refine lt_iSup_iff.mpr ⟨n, ?_⟩
      rw [min_top_right, ← ENNReal.ofReal_toReal hr.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hn)).mpr hn
    · obtain ⟨n, hn⟩ := exists_nat_ge (closedBallExitTime ρ X x ω).toReal
      refine le_trans ?_ (le_iSup (fun m : ℕ ↦
        min (ENNReal.ofReal (m : ℝ)) (closedBallExitTime ρ X x ω)) n)
      rw [min_eq_right]
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hn
  have hmono : Monotone fun n : ℕ ↦
      fun ω ↦ min (ENNReal.ofReal (n : ℝ)) (closedBallExitTime ρ X x ω) :=
    fun _ _ hmn ω ↦ min_le_min_right _ (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hmn))
  calc ∫⁻ ω, closedBallExitTime ρ X x ω ∂P
        = ∫⁻ ω, ⨆ n : ℕ, min (ENNReal.ofReal (n : ℝ)) (closedBallExitTime ρ X x ω) ∂P :=
          lintegral_congr fun ω ↦ (hiSup ω).symm
    _ = ⨆ n : ℕ, ∫⁻ ω, min (ENNReal.ofReal (n : ℝ)) (closedBallExitTime ρ X x ω) ∂P :=
          lintegral_iSup (fun n ↦ measurable_const.min hτ_meas) hmono
    _ ≤ ENNReal.ofReal (f x / c) := by
          refine iSup_le fun n ↦ ?_
          set σn : Ω → ℝ :=
            fun ω ↦ (min (ENNReal.ofReal (n : ℝ)) (closedBallExitTime ρ X x ω)).toReal
          have hσn_int : Integrable σn P :=
            Integrable.of_bound
              (measurable_const.min hτ_meas).ennreal_toReal.aestronglyMeasurable n
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
                exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
                  (ENNReal.toReal_ofReal (Nat.cast_nonneg n)))
          have hofReal_σn : ∀ ω, ENNReal.ofReal (σn ω) =
              min (ENNReal.ofReal (n : ℝ)) (closedBallExitTime ρ X x ω) := fun ω ↦
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))
          have hle_eq : (∫⁻ ω, min (ENNReal.ofReal (n : ℝ)) (closedBallExitTime ρ X x ω) ∂P) =
              ENNReal.ofReal (∫ ω, σn ω ∂P) := by
            rw [ofReal_integral_eq_lintegral_ofReal hσn_int
              (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
            exact lintegral_congr fun ω ↦ (hofReal_σn ω).symm
          rw [hle_eq]
          refine ENNReal.ofReal_le_ofReal ?_
          have hdyn := integral_eval_min_closedBallExitTime_sub_eq hX hdrift hcov hsym hlaw
            hρR hx hf_uc hM hf_c2 hgen (Nat.cast_nonneg n)
          have hf_int_nn : 0 ≤ ∫ ω, f (x + X (σn ω) ω) ∂P := integral_nonneg fun _ ↦ hf_nn _
          rw [le_div_iff₀ hc]; linarith

/-- **Almost-sure finiteness of closed-ball exit time**: under `c > 0` and `f ≥ 0`,
`closedBallExitTime ρ X x < ⊤` almost surely. -/
theorem ae_closedBallExitTime_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0)
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {ρ R M c : ℝ} (hc : 0 < c) (hρR : ρ < R) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 R))
    (hgen : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
      symJumpGenerator τ.levyMeasure f y = -c) :
    ∀ᵐ ω ∂P, closedBallExitTime ρ X x ω < ⊤ :=
  ae_lt_top (measurable_closedBallExitTime hX ρ x)
    ((lintegral_closedBallExitTime_le hX hdrift hcov hsym hlaw hc hρR hx hf_uc hM hf_nn hf_c2
      hgen).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Integrability of the real-valued closed-ball exit time**: under `c > 0` and `f ≥ 0`,
`ω ↦ (closedBallExitTime ρ X x ω).toReal` is `P`-integrable. -/
theorem integrable_toReal_closedBallExitTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0)
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {ρ R M c : ℝ} (hc : 0 < c) (hρR : ρ < R) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 R))
    (hgen : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
      symJumpGenerator τ.levyMeasure f y = -c) :
    Integrable (fun ω ↦ (closedBallExitTime ρ X x ω).toReal) P :=
  integrable_toReal_of_lintegral_ne_top (measurable_closedBallExitTime hX ρ x).aemeasurable
    ((lintegral_closedBallExitTime_le hX hdrift hcov hsym hlaw hc hρR hx hf_uc hM hf_nn hf_c2
      hgen).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Infinite-horizon stopped pure-jump Dynkin identity**: under `c > 0` and `f ≥ 0`,
$\mathbb{E}[f(x + X_{\tau_\rho^x})] = f(x) - c\,\mathbb{E}[\tau_\rho^x]$. -/
theorem integral_eval_closedBallExitTime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0)
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {ρ R M c : ℝ} (hc : 0 < c) (hρR : ρ < R) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 R))
    (hgen : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
      symJumpGenerator τ.levyMeasure f y = -c) :
    ∫ ω, f (x + X (closedBallExitTime ρ X x ω).toReal ω) ∂P =
      f x - c * ∫ ω, (closedBallExitTime ρ X x ω).toReal ∂P := by
  let := hX.isProbabilityMeasure
  have hτ_meas := measurable_closedBallExitTime hX ρ x
  have hae := ae_closedBallExitTime_lt_top hX hdrift hcov hsym hlaw hc hρR hx hf_uc hM hf_nn
    hf_c2 hgen
  have hint_τ := integrable_toReal_closedBallExitTime hX hdrift hcov hsym hlaw hc hρR hx hf_uc
    hM hf_nn hf_c2 hgen
  set σ : ℕ → Ω → ℝ := fun n ω ↦
    (min (ENNReal.ofReal (n : ℝ)) (closedBallExitTime ρ X x ω)).toReal
  have hev_eq : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      σ n ω = (closedBallExitTime ρ X x ω).toReal := by
    filter_upwards [hae] with ω hlt
    obtain ⟨N, hN⟩ := exists_nat_ge (closedBallExitTime ρ X x ω).toReal
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : closedBallExitTime ρ X x ω ≤ ENNReal.ofReal (n : ℝ) := by
      rw [← ENNReal.ofReal_toReal hlt.ne]
      exact ENNReal.ofReal_le_ofReal (hN.trans (Nat.cast_le.mpr hn))
    dsimp only [σ]; rw [min_eq_right hle]
  have hlim_f : Tendsto (fun n : ℕ ↦ ∫ ω, f (x + X (σ n ω) ω) ∂P) atTop
      (𝓝 (∫ ω, f (x + X (closedBallExitTime ρ X x ω).toReal ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ max M 0)
      (fun n ↦ (hf_uc.continuous.measurable.comp ((measurable_const_add x).comp
        (measurable_eval_of_measurable hX (measurable_const.min hτ_meas).ennreal_toReal
          fun _ ↦ ENNReal.toReal_nonneg))).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (hM _).trans (le_max_left _ _))
      (hev_eq.mono fun ω hω ↦ tendsto_const_nhds.congr'
        (hω.mono fun n hn ↦ by dsimp only; rw [hn]))
  have hlim_τ : Tendsto (fun n : ℕ ↦ ∫ ω, σ n ω ∂P) atTop
      (𝓝 (∫ ω, (closedBallExitTime ρ X x ω).toReal ∂P)) :=
    tendsto_integral_of_dominated_convergence
      (fun ω ↦ (closedBallExitTime ρ X x ω).toReal)
      (fun n ↦ (measurable_const.min hτ_meas).ennreal_toReal.aestronglyMeasurable)
      hint_τ
      (fun n ↦ hae.mono fun ω hlt ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hlt.ne (min_le_right _ _))
      (hev_eq.mono fun ω hω ↦ tendsto_const_nhds.congr' (hω.mono fun n hn ↦ hn.symm))
  have hstep : ∀ n : ℕ, ∫ ω, f (x + X (σ n ω) ω) ∂P = f x - c * ∫ ω, σ n ω ∂P := fun n ↦ by
    have hdyn := integral_eval_min_closedBallExitTime_sub_eq hX hdrift hcov hsym hlaw hρR hx
      hf_uc hM hf_c2 hgen (Nat.cast_nonneg n)
    linarith
  exact tendsto_nhds_unique hlim_f
    ((tendsto_const_nhds.sub (hlim_τ.const_mul c)).congr fun n ↦ (hstep n).symm)

/-- **Expected exit-time lower bound**: if in addition $f(z) \le B$ on the exterior
$\{\|z\| \ge \rho\}$, then $\mathrm{ofReal}((f(x) - B) / c) \le \mathbb{E}[\tau_\rho^x]$. -/
theorem le_lintegral_closedBallExitTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0)
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {ρ R M c B : ℝ} (hc : 0 < c) (hρR : ρ < R) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 R))
    (hgen : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
      symJumpGenerator τ.levyMeasure f y = -c)
    (hB : ∀ z, ρ ≤ ‖z‖ → f z ≤ B) :
    ENNReal.ofReal ((f x - B) / c) ≤ ∫⁻ ω, closedBallExitTime ρ X x ω ∂P := by
  let := hX.isProbabilityMeasure
  have hτ_meas := measurable_closedBallExitTime hX ρ x
  have hae := ae_closedBallExitTime_lt_top hX hdrift hcov hsym hlaw hc hρR hx hf_uc hM hf_nn
    hf_c2 hgen
  have hint_τ := integrable_toReal_closedBallExitTime hX hdrift hcov hsym hlaw hc hρR hx hf_uc
    hM hf_nn hf_c2 hgen
  have hid := integral_eval_closedBallExitTime_eq hX hdrift hcov hsym hlaw hc hρR hx hf_uc hM
    hf_nn hf_c2 hgen
  have hf_int : Integrable (fun ω ↦ f (x + X (closedBallExitTime ρ X x ω).toReal ω)) P :=
    Integrable.of_bound (hf_uc.continuous.measurable.comp ((measurable_const_add x).comp
      (measurable_eval_of_measurable hX hτ_meas.ennreal_toReal
        fun _ ↦ ENNReal.toReal_nonneg))).aestronglyMeasurable (max M 0)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (hM _).trans (le_max_left _ _))
  have hf_le_B : ∫ ω, f (x + X (closedBallExitTime ρ X x ω).toReal ω) ∂P ≤ B := by
    calc ∫ ω, f (x + X (closedBallExitTime ρ X x ω).toReal ω) ∂P ≤ ∫ _, B ∂P :=
          integral_mono_ae hf_int (integrable_const B)
            (hae.mono fun ω hlt ↦ hB _ (le_norm_eval_closedBallExitTime hX hlt.ne))
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  have hreal_le : (f x - B) / c ≤ ∫ ω, (closedBallExitTime ρ X x ω).toReal ∂P := by
    rw [div_le_iff₀ hc]; linarith
  calc ENNReal.ofReal ((f x - B) / c)
        ≤ ENNReal.ofReal (∫ ω, (closedBallExitTime ρ X x ω).toReal ∂P) :=
          ENNReal.ofReal_le_ofReal hreal_le
    _ = ∫⁻ ω, ENNReal.ofReal (closedBallExitTime ρ X x ω).toReal ∂P :=
          ofReal_integral_eq_lintegral_ofReal hint_τ (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    _ = ∫⁻ ω, closedBallExitTime ρ X x ω ∂P :=
          lintegral_congr_ae (hae.mono fun ω hlt ↦ ENNReal.ofReal_toReal hlt.ne)

end ClosedBallExitTime

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete positive witness for `symJumpGenerator`, `map_neg_levyKhintchineSemigroup`, and the
pure-jump Dynkin exit theory: the 1D symmetric compound Poisson triplet with jump measure
$\nu = \delta_1 + \delta_{-1}$ has reflection-symmetric Lévy measure and semigroup, and its
generator on $f(x) = \cos x$ evaluates explicitly to $\cos 1 - 1 < 0$ at $x = 0$. -/
theorem exists_symmetric_pureJump_generator_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ∃ (τ : LevyTriplet 1),
      τ.drift = 0 ∧ τ.cov = 0 ∧ τ.levyMeasure = Measure.dirac e₀ + Measure.dirac (-e₀) ∧
      τ.levyMeasure.map Neg.neg = τ.levyMeasure ∧
      (∀ t : ℝ≥0, (levyKhintchineSemigroup τ t).map Neg.neg = levyKhintchineSemigroup τ t) ∧
      symJumpGenerator τ.levyMeasure (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (x 0)) 0 =
        2 * (Real.cos 1 - 1) := by
  intro e₀
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac e₀ + Measure.dirac (-e₀)
  have he0_ne : e₀ ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [e₀] at this
  have hν_levy : IsLevyMeasure ν :=
    (isLevyMeasure_dirac he0_ne).add (isLevyMeasure_dirac (neg_ne_zero.mpr he0_ne))
  have hν_sym : ν.map Neg.neg = ν := by
    dsimp only [ν]
    rw [Measure.map_add _ _ measurable_neg, Measure.map_dirac' (f := Neg.neg) measurable_neg e₀,
      Measure.map_dirac' (f := Neg.neg) measurable_neg (-e₀), neg_neg, add_comm]
  refine ⟨⟨0, 0, Matrix.PosSemidef.zero, ν, hν_levy⟩, rfl, rfl, rfl, hν_sym,
    fun t ↦ map_neg_levyKhintchineSemigroup rfl rfl hν_sym t, ?_⟩
  have he0_0 : e₀ 0 = 1 := by simp [e₀]
  have hne0_0 : (-e₀) 0 = -1 := by simp [e₀]
  have hf_meas : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (x 0) :=
    Real.continuous_cos.measurable.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hsm : StronglyMeasurable fun y : EuclideanSpace ℝ (Fin 1) ↦
      Real.cos ((0 + y) 0) + Real.cos ((0 - y) 0) -
        2 * Real.cos ((0 : EuclideanSpace ℝ (Fin 1)) 0) :=
    (((hf_meas.comp (measurable_const_add 0)).add
      (hf_meas.comp (measurable_const.sub measurable_id))).sub measurable_const).stronglyMeasurable
  rw [symJumpGenerator_apply]
  change (1 / 2 : ℝ) * ∫ y, (Real.cos ((0 + y) 0) + Real.cos ((0 - y) 0) -
      2 * Real.cos ((0 : EuclideanSpace ℝ (Fin 1)) 0))
    ∂(Measure.dirac e₀ + Measure.dirac (-e₀)) = 2 * (Real.cos 1 - 1)
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac' _ e₀ hsm, integral_dirac' _ (-e₀) hsm]
  simp [he0_0, hne0_0, Real.cos_neg]; ring

/-- Concrete negative witness for `symJumpGenerator`: for the asymmetric Dirac jump measure
$\nu = \delta_{e_0}$ on $\mathbb{R}^1$ and $f(x) = \sin(x_0)$, `symJumpGenerator ν f 0 = 0` whereas
the true compound Poisson generator `compoundPoissonGenerator ν f 0 = sin 1 ≠ 0`, showing
reflection symmetry of $\nu$ is essential for generator equivalence. -/
theorem symJumpGenerator_ne_compoundPoissonGenerator_asymmetric :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac e₀
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (x 0)
    symJumpGenerator ν f 0 = 0 ∧ compoundPoissonGenerator ν f 0 = Real.sin 1 ∧
      symJumpGenerator ν f 0 ≠ compoundPoissonGenerator ν f 0 := by
  intro e₀ ν f
  have he0_0 : e₀ 0 = 1 := by simp [e₀]
  have hf_meas : Measurable f :=
    Real.continuous_sin.measurable.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hsm1 : StronglyMeasurable fun y : EuclideanSpace ℝ (Fin 1) ↦
      f (0 + y) + f (0 - y) - 2 * f 0 :=
    (((hf_meas.comp (measurable_const_add 0)).add
      (hf_meas.comp (measurable_const.sub measurable_id))).sub measurable_const).stronglyMeasurable
  have hsm2 : StronglyMeasurable fun y : EuclideanSpace ℝ (Fin 1) ↦ f (0 + y) - f 0 :=
    ((hf_meas.comp (measurable_const_add 0)).sub measurable_const).stronglyMeasurable
  have h1 : symJumpGenerator ν f 0 = 0 := by
    rw [symJumpGenerator_apply]; dsimp only [ν]
    rw [integral_dirac' _ e₀ hsm1]; simp [f, he0_0, Real.sin_neg]
  have h2 : compoundPoissonGenerator ν f 0 = Real.sin 1 := by
    rw [compoundPoissonGenerator_apply]; dsimp only [ν]
    rw [integral_dirac' _ e₀ hsm2]; simp [f, he0_0]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne

end Witnesses

end ProbabilityTheory
