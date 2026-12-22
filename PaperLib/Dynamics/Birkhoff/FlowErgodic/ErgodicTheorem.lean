module

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Continuous-Time Bochner–Birkhoff Flow Ergodic Theorems and Circle Witnesses

This module proves the semiflow-invariant measurable modification lemma, the continuous-time
Banach-valued Bochner–Birkhoff pointwise and $L^1$ mean ergodic theorems (both
conditional-expectation and ergodic-semiflow forms on finite and probability measure spaces), and
unit-speed circle translation flow witnesses separating semiflow ergodicity from time-one ergodicity
(`MeasureTheory.exists_stronglyMeasurable_semiflowInvariants_eq_ae`,
`MeasureTheory.ae_tendsto_flowBirkhoffAverage_condExp`,
`MeasureTheory.tendsto_integral_norm_flowBirkhoffAverage_sub_condExp`,
`MeasureTheory.IsErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_average`, and
`MeasureTheory.circleTranslationFlow`).

## Main declarations

- `MeasureTheory.exists_stronglyMeasurable_semiflowInvariants_eq_ae`,
  `MeasureTheory.aestronglyMeasurable_semiflowInvariants_of_ae_eq`: semiflow-invariant measurable
  modification.
- `MeasureTheory.ae_tendsto_flowBirkhoffAverage_condExp`,
  `MeasureTheory.tendsto_integral_norm_flowBirkhoffAverage_sub_condExp`,
  `MeasureTheory.tendsto_eLpNorm_one_flowBirkhoffAverage_sub_condExp`,
  `MeasureTheory.IsErgodicSemiflow.condExp_ae_eq_average`,
  `MeasureTheory.IsErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_average`,
  `MeasureTheory.IsErgodicSemiflow.tendsto_integral_norm_flowBirkhoffAverage_sub_average`,
  `MeasureTheory.IsErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_integral`,
  `MeasureTheory.IsErgodicSemiflow.tendsto_integral_norm_flowBirkhoffAverage_sub_integral`:
  continuous-time Bochner–Birkhoff pointwise and $L^1$ mean ergodic theorems.
- `MeasureTheory.circleTranslationFlow`, `MeasureTheory.not_ergodic_circleTranslationFlow_one`,
  `MeasureTheory.isErgodicSemiflow_circleTranslationFlow`,
  `MeasureTheory.ae_tendsto_flowBirkhoffAverage_circleTranslationFlow`,
  `MeasureTheory.tendsto_integral_norm_flowBirkhoffAverage_circleTranslationFlow`,
  `MeasureTheory.not_isErgodicSemiflow_stationary_addCircle`: unit-circle ergodic flow and
  non-ergodic witnesses.

## References

* Dominic Phillips, Charles Matthews, Benedict Leimkuhler, *Numerical Methods with Coordinate
  Transforms for Efficient Brownian Dynamics Simulations*, arXiv:2307.02913 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

section SemiflowInvariantModification

variable {Ω E : Type*}

private noncomputable def cauchyLimitOrZero [NormedAddCommGroup E] (u : ℕ → Ω → E) : Ω → E :=
  {x : Ω | CauchySeq (fun n ↦ u n x)}.indicator (fun x ↦ limUnder atTop (fun n ↦ u n x))

private lemma stronglyMeasurable_cauchyLimitOrZero [MeasurableSpace Ω] [NormedAddCommGroup E]
    [CompleteSpace E] {u : ℕ → Ω → E} (hu : ∀ n, StronglyMeasurable (u n)) :
    StronglyMeasurable (cauchyLimitOrZero u) := by
  set C : Set Ω := {x : Ω | CauchySeq (fun n ↦ u n x)}
  have hC : MeasurableSet C := by
    have heq : C = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m), ⋂ n : ℕ, ⋂ (_ : N ≤ n),
          {x : Ω | ‖u m x - u n x‖ < 1 / ((k : ℝ) + 1)} := by
      ext x
      simp only [C, Set.mem_ofPred_eq, Metric.cauchySeq_iff, dist_eq_norm, mem_iInter, mem_iUnion]
      refine ⟨fun hx k ↦ hx (1 / ((k : ℝ) + 1)) (by positivity), fun hx ε hε ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hx k
      exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans hk⟩
    rw [heq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        ((hu m).sub (hu n)).norm.measurable measurableSet_Iio
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ (hu n).indicator hC) (tendsto_pi_nhds.mpr ?_)
  intro x
  by_cases hx : x ∈ C
  · have hcx : CauchySeq (fun n ↦ u n x) := hx
    simpa only [cauchyLimitOrZero, C, indicator_of_mem hx] using hcx.tendsto_limUnder
  · simpa only [cauchyLimitOrZero, C, indicator_of_notMem hx] using tendsto_const_nhds

private lemma cauchyLimitOrZero_apply_of_tendsto [NormedAddCommGroup E] [CompleteSpace E]
    {u : ℕ → Ω → E} {x : Ω} {v : E} (h : Tendsto (fun n ↦ u n x) atTop (𝓝 v)) :
    cauchyLimitOrZero u x = v := by
  have hc : x ∈ {y : Ω | CauchySeq (fun n ↦ u n y)} := h.cauchySeq
  change {y : Ω | CauchySeq (fun n ↦ u n y)}.indicator
    (fun y ↦ limUnder atTop (fun n ↦ u n y)) x = v
  rw [indicator_of_mem hc]; exact tendsto_nhds_unique h.cauchySeq.tendsto_limUnder h

private lemma cauchyLimitOrZero_eq_of_sub_tendsto_zero [NormedAddCommGroup E] [CompleteSpace E]
    {u : ℕ → Ω → E} {x y : Ω} (h : Tendsto (fun n ↦ u n y - u n x) atTop (𝓝 0)) :
    cauchyLimitOrZero u y = cauchyLimitOrZero u x := by
  have hcau_iff : CauchySeq (fun n ↦ u n y) ↔ CauchySeq (fun n ↦ u n x) :=
    ⟨fun hy ↦ by simpa only [sub_sub_cancel] using (hy.tendsto_limUnder.sub h).cauchySeq,
      fun hx ↦ by simpa only [add_sub_cancel] using (hx.tendsto_limUnder.add h).cauchySeq⟩
  by_cases hx : CauchySeq (fun n ↦ u n x)
  · have hlim_y : Tendsto (fun n ↦ u n y) atTop (𝓝 (limUnder atTop (fun n ↦ u n x))) := by
      simpa only [add_sub_cancel, add_zero] using hx.tendsto_limUnder.add h
    rw [cauchyLimitOrZero_apply_of_tendsto hlim_y,
      cauchyLimitOrZero_apply_of_tendsto hx.tendsto_limUnder]
  · have hy : ¬ CauchySeq (fun n ↦ u n y) := mt hcau_iff.mp hx
    change {z : Ω | CauchySeq (fun n ↦ u n z)}.indicator
        (fun z ↦ limUnder atTop (fun n ↦ u n z)) y =
      {z : Ω | CauchySeq (fun n ↦ u n z)}.indicator (fun z ↦ limUnder atTop (fun n ↦ u n z)) x
    rw [indicator_of_notMem hy, indicator_of_notMem hx]

private lemma stronglyMeasurable_semiflowInvariants_of_invariant [MeasurableSpace Ω]
    [NormedAddCommGroup E] {φ : ℝ → Ω → Ω} {g : Ω → E} (hg : StronglyMeasurable g)
    (hinv : ∀ x : Ω, ∀ ⦃s : ℝ⦄, 0 ≤ s → g (φ s x) = g x) :
    StronglyMeasurable[semiflowInvariants φ] g := by
  borelize E
  rw [stronglyMeasurable_iff_measurable_separable] at hg ⊢
  refine ⟨fun B hB ↦ measurableSet_semiflowInvariants_iff.mpr ⟨hg.1 hB, fun t ht ↦ ?_⟩, hg.2⟩
  ext x; simp [hinv x ht]

private lemma norm_flowBirkhoffAverage_comp_sub_le [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → Ω → Ω}
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    {w : Ω → E} (hw_sm : StronglyMeasurable w) {M : ℝ} (hw_le : ∀ y, ‖w y‖ ≤ M)
    {s : ℝ} (hs : 0 ≤ s) (x : Ω) (n : ℕ) :
    ‖flowBirkhoffAverage φ w n (φ s x) - flowBirkhoffAverage φ w n x‖ ≤ (2 * s * M) / (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hint : IntervalIntegrable (fun t ↦ w (φ t x)) volume 0 (s + n) :=
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
      (hw_sm.comp_measurable
        (hφ_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ hw_le (φ t x))
  have hbound_s : ∀ y : Ω, ‖flowOrbitalIntegral φ w s y‖ ≤ s * M := fun y ↦ by
    rw [flowOrbitalIntegral_def, intervalIntegral.integral_of_le hs]
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
      fun t _ ↦ hw_le (φ t y)).trans ?_
    simp [Real.volume_real_Ioc_of_le hs, mul_comm]
  rw [flowBirkhoffAverage_def, flowBirkhoffAverage_def, ← smul_sub,
    flowOrbitalIntegral_comm_sub hadd w hs hn0 x hint, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hn0)]
  calc (n : ℝ)⁻¹ * ‖flowOrbitalIntegral φ w s (φ n x) - flowOrbitalIntegral φ w s x‖
      ≤ (n : ℝ)⁻¹ * (‖flowOrbitalIntegral φ w s (φ n x)‖ + ‖flowOrbitalIntegral φ w s x‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (n : ℝ)⁻¹ * (s * M + s * M) := by gcongr <;> apply hbound_s
    _ = (2 * s * M) / (n : ℝ) := by ring

/-- **Semiflow-invariant measurable modification**: on a finite measure space with a jointly
measurable $\mu$-preserving family $\phi$ satisfying $\phi_{s + t}(x) = \phi_t(\phi_s(x))$
($s, t \ge 0$), if $L \in L^1(\mu; E)$ satisfies $L \circ \phi_s = L$ $\mu$-a.e. for all $s \ge 0$,
there exists a strongly $\mathcal{I}_\phi$-measurable $\widetilde{L} : \Omega \to E$ with
$\widetilde{L}(\phi_s(x)) = \widetilde{L}(x)$ for all $x$, $s \ge 0$, and $\widetilde{L} = L$
$\mu$-a.e. -/
theorem exists_stronglyMeasurable_semiflowInvariants_eq_ae [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → Ω → Ω} (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {L : Ω → E} (hL : Integrable L μ) (hL_inv : ∀ ⦃s : ℝ⦄, 0 ≤ s → (fun x ↦ L (φ s x)) =ᵐ[μ] L) :
    ∃ L_tilde : Ω → E, StronglyMeasurable[semiflowInvariants φ] L_tilde ∧
      (∀ x : Ω, ∀ ⦃s : ℝ⦄, 0 ≤ s → L_tilde (φ s x) = L_tilde x) ∧ L_tilde =ᵐ[μ] L := by
  let L₀ : Ω → E := hL.aestronglyMeasurable.mk L
  have hL₀_sm : StronglyMeasurable L₀ := hL.aestronglyMeasurable.stronglyMeasurable_mk
  have hL₀_eq : L₀ =ᵐ[μ] L := hL.aestronglyMeasurable.ae_eq_mk.symm
  have hL₀_inv : ∀ ⦃s : ℝ⦄, 0 ≤ s → (fun x ↦ L₀ (φ s x)) =ᵐ[μ] L₀ := fun s hs ↦
    ((hφ_mp hs).quasiMeasurePreserving.ae_eq_comp hL₀_eq).trans ((hL_inv hs).trans hL₀_eq.symm)
  let w : ℕ → Ω → E := fun M ↦ {y : Ω | ‖L₀ y‖ ≤ (M + 1 : ℝ)}.indicator L₀
  have hw_sm : ∀ M : ℕ, StronglyMeasurable (w M) := fun M ↦
    hL₀_sm.indicator (hL₀_sm.norm.measurable measurableSet_Iic)
  have hw_le : ∀ (M : ℕ) (y : Ω), ‖w M y‖ ≤ (M + 1 : ℝ) := fun M y ↦ by
    dsimp only [w]
    by_cases hy : ‖L₀ y‖ ≤ (M + 1 : ℝ)
    · rw [indicator_of_mem hy]; exact hy
    · rw [indicator_of_notMem hy, norm_zero]; positivity
  have hw_inv : ∀ (M : ℕ) ⦃s : ℝ⦄, 0 ≤ s → (fun x ↦ w M (φ s x)) =ᵐ[μ] w M := fun M s hs ↦ by
    filter_upwards [hL₀_inv hs] with x hx
    dsimp only [w]
    by_cases hnorm : ‖L₀ x‖ ≤ (M + 1 : ℝ)
    · rw [indicator_of_mem (by rwa [hx] : ‖L₀ (φ s x)‖ ≤ (M + 1 : ℝ)), indicator_of_mem hnorm, hx]
    · rw [indicator_of_notMem (by rwa [hx] : ¬ ‖L₀ (φ s x)‖ ≤ (M + 1 : ℝ)),
        indicator_of_notMem hnorm]
  let u : ℕ → ℕ → Ω → E := fun M n x ↦ flowBirkhoffAverage φ (w M) ((n + 1 : ℕ) : ℝ) x
  have hu_sm : ∀ M n : ℕ, StronglyMeasurable (u M n) := fun M n ↦ by
    set N : ℝ := ((n + 1 : ℕ) : ℝ)
    have heq : u M n = fun x : Ω ↦ N⁻¹ • ∫ t in Ioc (0 : ℝ) N, w M (φ t x) := by
      ext x; change flowBirkhoffAverage φ (w M) N x = N⁻¹ • ∫ t in Ioc (0 : ℝ) N, w M (φ t x)
      rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def,
        intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
    rw [heq]
    have hjoint : StronglyMeasurable (Function.uncurry fun t x ↦ w M (φ t x)) :=
      (hw_sm M).comp_measurable hφ_meas
    exact (hjoint.integral_prod_left (μ := volume.restrict (Ioc (0 : ℝ) N))).const_smul _
  let g : ℕ → Ω → E := fun M ↦ cauchyLimitOrZero (u M)
  have hg_inv : ∀ (M : ℕ) (x : Ω) ⦃s : ℝ⦄, 0 ≤ s → g M (φ s x) = g M x := fun M x s hs ↦ by
    refine cauchyLimitOrZero_eq_of_sub_tendsto_zero (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((tendsto_const_nhds (x := 2 * s * (M + 1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    rw [sub_zero]
    exact norm_flowBirkhoffAverage_comp_sub_le hadd hφ_meas (hw_sm M) (hw_le M) hs x (n + 1)
  have hu_ae : ∀ M n : ℕ, u M n =ᵐ[μ] w M := fun M n ↦ by
    set N : ℝ := ((n + 1 : ℕ) : ℝ)
    have hN_pos : 0 < N := by positivity
    let _ : Fact (volume (Ioc 0 N) < ∞) := ⟨measure_Ioc_lt_top⟩
    have hswap_eq : (fun p : Ω × ℝ ↦ w M (φ p.2 p.1)) =ᵐ[μ.prod (volume.restrict (Ioc 0 N))]
        fun p : Ω × ℝ ↦ w M p.1 := by
      have hdiff_meas : MeasurableSet {p : Ω × ℝ | w M (φ p.2 p.1) ≠ w M p.1} := by
        have heq_set : {p : Ω × ℝ | w M (φ p.2 p.1) ≠ w M p.1} =
            {p : Ω × ℝ | 0 < ‖w M (φ p.2 p.1) - w M p.1‖} := by ext p; simp [sub_eq_zero]
        rw [heq_set]
        exact (((hw_sm M).comp_measurable (hφ_meas.comp measurable_swap)).sub
          ((hw_sm M).comp_measurable measurable_fst)).norm.measurable measurableSet_Ioi
      refine ae_iff.mpr ((Measure.prod_apply_symm hdiff_meas).trans
        ((lintegral_eq_zero_iff (measurable_measure_prodMk_right hdiff_meas)).mpr ?_))
      exact (ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun t ht ↦ ae_iff.mp (hw_inv M ht.1.le))
    filter_upwards [Measure.ae_ae_of_ae_prod hswap_eq] with x hx
    change N⁻¹ • flowOrbitalIntegral φ (w M) N x = w M x
    rw [flowOrbitalIntegral_def, intervalIntegral.integral_of_le hN_pos.le, integral_congr_ae hx,
      setIntegral_const, Real.volume_real_Ioc_of_le hN_pos.le, sub_zero, smul_smul,
      inv_mul_cancel₀ hN_pos.ne', one_smul]
  have hg_ae : ∀ M : ℕ, g M =ᵐ[μ] w M := fun M ↦ by
    filter_upwards [ae_all_iff.mpr (hu_ae M)] with x hx
    exact cauchyLimitOrZero_apply_of_tendsto (by simpa only [hx] using tendsto_const_nhds)
  let L_tilde : Ω → E := cauchyLimitOrZero g
  have hLt_inv : ∀ x : Ω, ∀ ⦃s : ℝ⦄, 0 ≤ s → L_tilde (φ s x) = L_tilde x := fun x s hs ↦
    cauchyLimitOrZero_eq_of_sub_tendsto_zero
      (by simpa only [hg_inv _ x hs, sub_self] using (tendsto_const_nhds (x := (0 : E))))
  have hw_tendsto : ∀ x : Ω, Tendsto (fun M : ℕ ↦ w M x) atTop (𝓝 (L₀ x)) := fun x ↦ by
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖L₀ x‖
    exact tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦
      indicator_of_mem (hM₀.trans ((Nat.cast_le.mpr hM).trans (by linarith))) L₀
  have hLt_ae_L₀ : L_tilde =ᵐ[μ] L₀ := by
    filter_upwards [ae_all_iff.mpr hg_ae] with x hx
    exact cauchyLimitOrZero_apply_of_tendsto (by simpa only [hx] using hw_tendsto x)
  exact ⟨L_tilde, stronglyMeasurable_semiflowInvariants_of_invariant
    (stronglyMeasurable_cauchyLimitOrZero fun M ↦ stronglyMeasurable_cauchyLimitOrZero (hu_sm M))
    hLt_inv, hLt_inv, hLt_ae_L₀.trans hL₀_eq⟩

/-- **Almost-everywhere strong $\mathcal{I}_\phi$-measurability from $\mu$-a.e. invariance**: on a
finite measure space with a jointly measurable $\mu$-preserving family $\phi$ satisfying
$\phi_{s + t}(x) = \phi_t(\phi_s(x))$ ($s, t \ge 0$), any $L \in L^1(\mu; E)$ satisfying
$L \circ \phi_s = L$ $\mu$-a.e. for all $s \ge 0$ is $\mathcal{I}_\phi$-a.e. strongly measurable. -/
theorem aestronglyMeasurable_semiflowInvariants_of_ae_eq [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → Ω → Ω} (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {L : Ω → E} (hL : Integrable L μ) (hL_inv : ∀ ⦃s : ℝ⦄, 0 ≤ s → (fun x ↦ L (φ s x)) =ᵐ[μ] L) :
    AEStronglyMeasurable[semiflowInvariants φ] L μ := by
  obtain ⟨L_tilde, hLt_sm, _, hLt_eq⟩ :=
    exists_stronglyMeasurable_semiflowInvariants_eq_ae hadd hφ_meas hφ_mp hL hL_inv
  exact hLt_sm.aestronglyMeasurable.congr hLt_eq

end SemiflowInvariantModification

section FlowErgodicTheorem

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
private lemma integral_comp_measurePreserving_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {g : Ω → F}
    (hg : AEStronglyMeasurable g μ) : ∫ x, g (T x) ∂μ = ∫ y, g y ∂μ := by
  have hmap : Measure.map T μ = μ := hT.map_eq
  rw [← integral_map hT.measurable.aemeasurable (by rwa [hmap]), hmap]

omit [IsFiniteMeasure μ] [NormedSpace ℝ E] [CompleteSpace E] in
private lemma tendsto_integral_norm_sub_add_atTop {u v w : ℝ → Ω → E}
    (hu : ∀ᶠ T in atTop, Integrable (u T) μ) (hv : ∀ᶠ T in atTop, Integrable (v T) μ)
    (hw : ∀ᶠ T in atTop, Integrable (w T) μ)
    (huv : Tendsto (fun T ↦ ∫ x, ‖u T x - v T x‖ ∂μ) atTop (𝓝 0))
    (hvw : Tendsto (fun T ↦ ∫ x, ‖v T x - w T x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun T ↦ ∫ x, ‖u T x - w T x‖ ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    ?_ (by simpa only [add_zero] using huv.add hvw)
  filter_upwards [hu, hv, hw] with T hTu hTv hTw
  have h1 : Integrable (fun x ↦ ‖u T x - v T x‖) μ := (hTu.sub hTv).norm
  have h2 : Integrable (fun x ↦ ‖v T x - w T x‖) μ := (hTv.sub hTw).norm
  rw [← integral_add h1 h2]
  exact integral_mono (hTu.sub hTw).norm (h1.add h2) fun x ↦
    norm_sub_le_norm_sub_add_norm_sub (u T x) (v T x) (w T x)

omit [CompleteSpace E] in
private lemma integrable_flowBirkhoffAverage_of_nonneg {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {f : Ω → E} (hf : Integrable f μ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun x : Ω ↦ flowBirkhoffAverage φ f T x) μ :=
  (integrable_flowOrbitalIntegral_of_nonneg hφ_meas hφ_mp hf hT).smul T⁻¹

omit [CompleteSpace E] in
private lemma ae_flowBirkhoffAverage_eq_discretization {φ : ℝ → Ω → Ω} (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ∀ ⦃T : ℝ⦄, 1 ≤ T → flowBirkhoffAverage φ f T x =
      ((⌊T⌋₊ : ℝ) / T) • birkhoffAverage ℝ (φ 1) (fun y ↦ flowOrbitalIntegral φ f 1 y) ⌊T⌋₊ x +
        T⁻¹ • ∫ t in (⌊T⌋₊ : ℝ)..T, f (φ t x) := by
  filter_upwards [ae_locallyIntegrableOn_semiflow hφ_meas hφ_mp hf] with x hloc T hT1
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have hn_pos : (0 : ℝ) < ⌊T⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hT1)
  rw [flowBirkhoffAverage_def, flowOrbitalIntegral_eq_birkhoffSum_add_rem h0 hadd f hT0 x hloc,
    smul_add, birkhoffAverage, smul_smul]
  congr 2; field_simp [hn_pos.ne', (zero_lt_one.trans_le hT1).ne']

private lemma ae_tendsto_flowBirkhoffAverage_condExp_one {φ : ℝ → Ω → Ω} (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φ f T x) atTop
      (𝓝 (μ[fun y ↦ flowOrbitalIntegral φ f 1 y | MeasurableSpace.invariants (φ 1)] x)) := by
  set F₁ : Ω → E := fun y ↦ flowOrbitalIntegral φ f 1 y
  filter_upwards [ae_flowBirkhoffAverage_eq_discretization h0 hadd hφ_meas hφ_mp hf,
    (hφ_mp zero_le_one).ae_tendsto_bochner_birkhoffAverage_condExp
      (integrable_flowOrbitalIntegral_one hφ_meas hφ_mp hf),
    ae_tendsto_inv_mul_norm_rem_semiflow h0 hadd hφ_meas hφ_mp hf] with x hdisc hba hrem
  have hba_floor : Tendsto (fun T : ℝ ↦ birkhoffAverage ℝ (φ 1) F₁ ⌊T⌋₊ x) atTop
      (𝓝 (μ[F₁ | MeasurableSpace.invariants (φ 1)] x)) := hba.comp tendsto_nat_floor_atTop
  have hmain : Tendsto (fun T : ℝ ↦ ((⌊T⌋₊ : ℝ) / T) • birkhoffAverage ℝ (φ 1) F₁ ⌊T⌋₊ x) atTop
      (𝓝 (μ[F₁ | MeasurableSpace.invariants (φ 1)] x)) := by
    simpa only [one_smul] using (tendsto_nat_floor_div_atTop (R := ℝ)).smul hba_floor
  have hrem_vec : Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (⌊T⌋₊ : ℝ)..T, f (φ t x)) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| hrem.congr' <|
      (eventually_ge_atTop (1 : ℝ)).mono fun _ hT1 ↦ by
        dsimp only; rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  have hsum : Tendsto (fun T : ℝ ↦ ((⌊T⌋₊ : ℝ) / T) • birkhoffAverage ℝ (φ 1) F₁ ⌊T⌋₊ x +
      T⁻¹ • ∫ t in (⌊T⌋₊ : ℝ)..T, f (φ t x)) atTop
      (𝓝 (μ[F₁ | MeasurableSpace.invariants (φ 1)] x)) := by
    simpa only [add_zero] using hmain.add hrem_vec
  exact hsum.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun _ hT1 ↦ (hdisc hT1).symm)

private lemma tendsto_integral_norm_flowBirkhoffAverage_sub_condExp_one {φ : ℝ → Ω → Ω}
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    Tendsto (fun T : ℝ ↦ ∫ x, ‖flowBirkhoffAverage φ f T x -
        μ[fun y ↦ flowOrbitalIntegral φ f 1 y | MeasurableSpace.invariants (φ 1)] x‖ ∂μ)
      atTop (𝓝 0) := by
  set F₁ : Ω → E := fun y ↦ flowOrbitalIntegral φ f 1 y
  set L₁ : Ω → E := μ[F₁ | MeasurableSpace.invariants (φ 1)]
  have hF₁ : Integrable F₁ μ := integrable_flowOrbitalIntegral_one hφ_meas hφ_mp hf
  have hL₁ : Integrable L₁ μ := integrable_condExp
  have hG₁ := integrable_flowNormIntegral_one hφ_meas hφ_mp hf
  have hint_ba_nat : ∀ m : ℕ, Integrable (birkhoffAverage ℝ (φ 1) F₁ m) μ := fun m ↦ by
    have hsum : ∀ k : ℕ, Integrable (birkhoffSum (φ 1) F₁ k) μ := fun k ↦ by
      induction k with
      | zero => rw [birkhoffSum_zero]; exact integrable_zero Ω E μ
      | succ k ih =>
        rw [birkhoffSum_succ]
        exact ih.add (((hφ_mp zero_le_one).iterate k).integrable_comp_of_integrable hF₁)
    exact (hsum m).smul _
  have h1 : Tendsto (fun T : ℝ ↦ ∫ x, ‖flowBirkhoffAverage φ f T x -
      ((⌊T⌋₊ : ℝ) / T) • birkhoffAverage ℝ (φ 1) F₁ ⌊T⌋₊ x‖ ∂μ) atTop (𝓝 0) := by
    have hrem_lim : Tendsto
        (fun T : ℝ ↦ T⁻¹ * ∫ x, (∫ u in (0 : ℝ)..1, ‖f (φ u x)‖) ∂μ) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        tendsto_inv_atTop_zero.mul
          (tendsto_const_nhds (x := ∫ x, (∫ u in (0 : ℝ)..1, ‖f (φ u x)‖) ∂μ))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (1 : ℝ)).mono fun T hT1 ↦ ?_) hrem_lim
    have hT0 : 0 ≤ T := zero_le_one.trans hT1
    have hpt : ∀ᵐ x ∂μ, ‖flowBirkhoffAverage φ f T x -
        ((⌊T⌋₊ : ℝ) / T) • birkhoffAverage ℝ (φ 1) F₁ ⌊T⌋₊ x‖ ≤
        T⁻¹ * ∫ u in (0 : ℝ)..1, ‖f (φ u ((φ 1)^[⌊T⌋₊] x))‖ := by
      filter_upwards [ae_flowBirkhoffAverage_eq_discretization h0 hadd hφ_meas hφ_mp hf,
        ae_locallyIntegrableOn_semiflow hφ_meas hφ_mp hf] with x hdisc hloc
      rw [hdisc hT1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT0)]
      gcongr; exact norm_rem_le_flowNormIntegral_one_iterate h0 hadd hloc hT0
    refine (integral_mono_ae
      ((integrable_flowBirkhoffAverage_of_nonneg hφ_meas hφ_mp hf hT0).sub
        ((hint_ba_nat ⌊T⌋₊).smul _)).norm
      ((((hφ_mp zero_le_one).iterate ⌊T⌋₊).integrable_comp_of_integrable hG₁).const_mul _)
      hpt).trans_eq ?_
    rw [integral_const_mul]
    congr 1
    exact integral_comp_measurePreserving_eq ((hφ_mp zero_le_one).iterate ⌊T⌋₊)
      hG₁.aestronglyMeasurable
  have h2 : Tendsto (fun T : ℝ ↦ ∫ x, ‖((⌊T⌋₊ : ℝ) / T) • birkhoffAverage ℝ (φ 1) F₁ ⌊T⌋₊ x -
      ((⌊T⌋₊ : ℝ) / T) • L₁ x‖ ∂μ) atTop (𝓝 0) := by
    have hba_L1 : Tendsto (fun T : ℝ ↦ ∫ x, ‖birkhoffAverage ℝ (φ 1) F₁ ⌊T⌋₊ x - L₁ x‖ ∂μ)
        atTop (𝓝 0) :=
      ((hφ_mp zero_le_one).tendsto_integral_norm_birkhoffAverage_sub_condExp hF₁).comp
        tendsto_nat_floor_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (1 : ℝ)).mono fun T hT1 ↦ ?_) hba_L1
    have hT0 : 0 ≤ T := zero_le_one.trans hT1
    exact integral_mono (((hint_ba_nat ⌊T⌋₊).smul _).sub (hL₁.smul _)).norm
      ((hint_ba_nat ⌊T⌋₊).sub hL₁).norm fun x ↦ by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hT0)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          ((div_le_one (zero_lt_one.trans_le hT1)).mpr (Nat.floor_le hT0))
  have h3 : Tendsto (fun T : ℝ ↦ ∫ x, ‖((⌊T⌋₊ : ℝ) / T) • L₁ x - L₁ x‖ ∂μ) atTop (𝓝 0) := by
    have heq : (fun T : ℝ ↦ ∫ x, ‖((⌊T⌋₊ : ℝ) / T) • L₁ x - L₁ x‖ ∂μ) =
        fun T ↦ |(⌊T⌋₊ : ℝ) / T - 1| * ∫ x, ‖L₁ x‖ ∂μ := by
      ext T; rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [show ((⌊T⌋₊ : ℝ) / T) • L₁ x - L₁ x = ((⌊T⌋₊ : ℝ) / T - 1) • L₁ x by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    rw [heq]
    simpa only [sub_self, abs_zero, zero_mul] using
      (((tendsto_nat_floor_div_atTop (R := ℝ)).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).mul
        (tendsto_const_nhds (x := ∫ x, ‖L₁ x‖ ∂μ))
  have hAT_int : ∀ᶠ T : ℝ in atTop, Integrable (flowBirkhoffAverage φ f T) μ :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hT0 ↦
      integrable_flowBirkhoffAverage_of_nonneg hφ_meas hφ_mp hf hT0
  exact tendsto_integral_norm_sub_add_atTop hAT_int
    (Eventually.of_forall fun T ↦ (hint_ba_nat ⌊T⌋₊).smul ((⌊T⌋₊ : ℝ) / T))
    (Eventually.of_forall fun _ ↦ hL₁) h1
    (tendsto_integral_norm_sub_add_atTop
      (Eventually.of_forall fun T ↦ (hint_ba_nat ⌊T⌋₊).smul ((⌊T⌋₊ : ℝ) / T))
      (Eventually.of_forall fun T ↦ hL₁.smul ((⌊T⌋₊ : ℝ) / T))
      (Eventually.of_forall fun _ ↦ hL₁) h2 h3)

private lemma condExp_one_ae_eq_condExp_semiflowInvariants {φ : ℝ → Ω → Ω}
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    μ[fun y ↦ flowOrbitalIntegral φ f 1 y | MeasurableSpace.invariants (φ 1)] =ᵐ[μ]
      μ[f | semiflowInvariants φ] := by
  set F₁ : Ω → E := fun y ↦ flowOrbitalIntegral φ f 1 y
  set L₁ : Ω → E := μ[F₁ | MeasurableSpace.invariants (φ 1)]
  have hF₁ : Integrable F₁ μ := integrable_flowOrbitalIntegral_one hφ_meas hφ_mp hf
  have hL₁ : Integrable L₁ μ := integrable_condExp
  have hL₁_conv :=
    tendsto_integral_norm_flowBirkhoffAverage_sub_condExp_one h0 hadd hφ_meas hφ_mp hf
  have hAT_int : ∀ᶠ T : ℝ in atTop, Integrable (flowBirkhoffAverage φ f T) μ :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hT0 ↦
      integrable_flowBirkhoffAverage_of_nonneg hφ_meas hφ_mp hf hT0
  have hL₁_inv : ∀ ⦃s : ℝ⦄, 0 ≤ s → (fun x ↦ L₁ (φ s x)) =ᵐ[μ] L₁ := fun s hs ↦ by
    have hL₁s : Integrable (fun x ↦ L₁ (φ s x)) μ := (hφ_mp hs).integrable_comp_of_integrable hL₁
    have hshift_symm : Tendsto (fun T : ℝ ↦
        ∫ x, ‖L₁ (φ s x) - flowBirkhoffAverage φ f T (φ s x)‖ ∂μ) atTop (𝓝 0) :=
      hL₁_conv.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun T hT1 ↦ by
        have hint_AT := integrable_flowBirkhoffAverage_of_nonneg hφ_meas hφ_mp hf (by linarith)
        exact (integral_comp_measurePreserving_eq (hφ_mp hs)
          (hint_AT.sub hL₁).norm.aestronglyMeasurable).symm.trans
          (integral_congr_ae (Eventually.of_forall fun _ ↦ norm_sub_rev _ _)))
    have hcocycle_conv : Tendsto (fun T : ℝ ↦
        ∫ x, ‖flowBirkhoffAverage φ f T (φ s x) - flowBirkhoffAverage φ f T x‖ ∂μ) atTop (𝓝 0) := by
      have hbound_lim : Tendsto (fun T : ℝ ↦ T⁻¹ * (2 * s * ∫ x, ‖f x‖ ∂μ)) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          tendsto_inv_atTop_zero.mul (tendsto_const_nhds (x := 2 * s * ∫ x, ‖f x‖ ∂μ))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (1 : ℝ)).mono fun T hT1 ↦ ?_) hbound_lim
      have hT0 : 0 ≤ T := zero_le_one.trans hT1
      have hint_AT := integrable_flowBirkhoffAverage_of_nonneg hφ_meas hφ_mp hf hT0
      have hFs := integrable_flowOrbitalIntegral_of_nonneg hφ_meas hφ_mp hf hs
      have hFsT : Integrable (fun x : Ω ↦ flowOrbitalIntegral φ f s (φ T x)) μ :=
        (hφ_mp hT0).integrable_comp_of_integrable hFs
      have hpt : ∀ᵐ x ∂μ, ‖flowBirkhoffAverage φ f T (φ s x) - flowBirkhoffAverage φ f T x‖ ≤
          T⁻¹ * (‖flowOrbitalIntegral φ f s (φ T x)‖ + ‖flowOrbitalIntegral φ f s x‖) := by
        filter_upwards [ae_intervalIntegrable_semiflow hφ_meas hφ_mp hf] with x hint_x
        rw [flowBirkhoffAverage_def, flowBirkhoffAverage_def, ← smul_sub,
          flowOrbitalIntegral_comm_sub hadd f hs hT0 x (hint_x (s + T) (add_nonneg hs hT0)),
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT0)]
        gcongr; exact norm_sub_le _ _
      calc ∫ x, ‖flowBirkhoffAverage φ f T (φ s x) - flowBirkhoffAverage φ f T x‖ ∂μ
          ≤ ∫ x, T⁻¹ * (‖flowOrbitalIntegral φ f s (φ T x)‖ + ‖flowOrbitalIntegral φ f s x‖) ∂μ :=
            integral_mono_ae (((hφ_mp hs).integrable_comp_of_integrable hint_AT).sub hint_AT).norm
              ((hFsT.norm.add hFs.norm).const_mul _) hpt
        _ = T⁻¹ * (∫ x, ‖flowOrbitalIntegral φ f s x‖ ∂μ +
              ∫ x, ‖flowOrbitalIntegral φ f s x‖ ∂μ) := by
            rw [integral_const_mul, integral_add hFsT.norm hFs.norm]; congr 2
            exact integral_comp_measurePreserving_eq (hφ_mp hT0) hFs.norm.aestronglyMeasurable
        _ ≤ T⁻¹ * (s * ∫ x, ‖f x‖ ∂μ + s * ∫ x, ‖f x‖ ∂μ) := by
            gcongr <;> exact integral_norm_flowOrbitalIntegral_le_of_nonneg hφ_meas hφ_mp hf hs
        _ = T⁻¹ * (2 * s * ∫ x, ‖f x‖ ∂μ) := by ring
    have hconst_lim : Tendsto (fun _ : ℝ ↦ ∫ x, ‖L₁ (φ s x) - L₁ x‖ ∂μ) atTop (𝓝 0) :=
      tendsto_integral_norm_sub_add_atTop (Eventually.of_forall fun _ ↦ hL₁s)
        (hAT_int.mono fun _ hT ↦ (hφ_mp hs).integrable_comp_of_integrable hT)
        (Eventually.of_forall fun _ ↦ hL₁) hshift_symm
        (tendsto_integral_norm_sub_add_atTop
          (hAT_int.mono fun _ hT ↦ (hφ_mp hs).integrable_comp_of_integrable hT)
          hAT_int (Eventually.of_forall fun _ ↦ hL₁) hcocycle_conv hL₁_conv)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hL₁s.sub hL₁).norm).mp (tendsto_nhds_unique tendsto_const_nhds hconst_lim)] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp hx)
  refine ae_eq_condExp_of_forall_setIntegral_eq (semiflowInvariants_le φ) hf
    (fun _ _ _ ↦ hL₁.integrableOn) (fun A hA _ ↦ ?_)
    (aestronglyMeasurable_semiflowInvariants_of_ae_eq hadd hφ_meas hφ_mp hL₁ hL₁_inv)
  exact (setIntegral_condExp (MeasurableSpace.invariants_le _) hF₁
    (semiflowInvariants_le_invariants zero_le_one A hA)).trans
    (setIntegral_flowOrbitalIntegral_one_eq hφ_meas hφ_mp hf hA)

/-- **Continuous-Time Bochner–Birkhoff Pointwise Ergodic Theorem**: on a finite measure space with
a jointly measurable $\mu$-preserving semiflow $\phi$, for every $f \in L^1(\mu; E)$,
$\lim_{T \to +\infty} A_T^\phi f(x) = \mu[f \mid \mathcal{I}_\phi](x)$ $\mu$-a.e. -/
theorem ae_tendsto_flowBirkhoffAverage_condExp {φ : ℝ → Ω → Ω} (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φ f T x) atTop
      (𝓝 (μ[f | semiflowInvariants φ] x)) := by
  filter_upwards [ae_tendsto_flowBirkhoffAverage_condExp_one h0 hadd hφ_meas hφ_mp hf,
    condExp_one_ae_eq_condExp_semiflowInvariants h0 hadd hφ_meas hφ_mp hf] with x hx hce
  rwa [hce] at hx

/-- **Continuous-Time Bochner–Birkhoff $L^1$ Mean Ergodic Theorem**: on a finite measure space with
a jointly measurable $\mu$-preserving semiflow $\phi$, for every $f \in L^1(\mu; E)$,
$\lim_{T \to +\infty} \int_\Omega \|A_T^\phi f(x) -
\mu[f \mid \mathcal{I}_\phi](x)\|\,\mathrm{d}\mu(x) = 0$. -/
theorem tendsto_integral_norm_flowBirkhoffAverage_sub_condExp {φ : ℝ → Ω → Ω}
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    Tendsto (fun T : ℝ ↦ ∫ x, ‖flowBirkhoffAverage φ f T x -
        μ[f | semiflowInvariants φ] x‖ ∂μ) atTop (𝓝 0) := by
  have hce := condExp_one_ae_eq_condExp_semiflowInvariants h0 hadd hφ_meas hφ_mp hf
  refine (tendsto_integral_norm_flowBirkhoffAverage_sub_condExp_one h0 hadd hφ_meas hφ_mp hf).congr
    fun _ ↦ integral_congr_ae ?_
  filter_upwards [hce] with _ hx; rw [hx]

/-- **Continuous-Time Bochner–Birkhoff `eLpNorm` $L^1$ Mean Ergodic Theorem**: on a finite measure
space with a jointly measurable $\mu$-preserving semiflow $\phi$, for every $f \in L^1(\mu; E)$,
$\lim_{T \to +\infty} \|A_T^\phi f - \mu[f \mid \mathcal{I}_\phi]\|_{L^1(\mu; E)} = 0$. -/
theorem tendsto_eLpNorm_one_flowBirkhoffAverage_sub_condExp {φ : ℝ → Ω → Ω}
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    Tendsto (fun T : ℝ ↦ eLpNorm (flowBirkhoffAverage φ f T - μ[f | semiflowInvariants φ]) 1 μ)
      atTop (𝓝 0) := by
  have heq : (fun T : ℝ ↦ eLpNorm (flowBirkhoffAverage φ f T - μ[f | semiflowInvariants φ]) 1 μ)
      =ᶠ[atTop] fun T : ℝ ↦ ENNReal.ofReal
        (∫ x, ‖flowBirkhoffAverage φ f T x - μ[f | semiflowInvariants φ] x‖ ∂μ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT0
    have hint : Integrable (flowBirkhoffAverage φ f T - μ[f | semiflowInvariants φ]) μ :=
      (integrable_flowBirkhoffAverage_of_nonneg hφ_meas hφ_mp hf hT0).sub integrable_condExp
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]; rfl
  rw [tendsto_congr' heq, ← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal
    (tendsto_integral_norm_flowBirkhoffAverage_sub_condExp h0 hadd hφ_meas hφ_mp hf)

/-- **Ergodic Collapse of Semiflow Conditional Expectation**: on a finite measure space, if $\phi$
is ergodic with respect to $\mu$, $\mu[f \mid \mathcal{I}_\phi] = \fint_\Omega f\,\mathrm{d}\mu$
$\mu$-a.e. for every $f \in L^1(\mu; E)$. -/
theorem IsErgodicSemiflow.condExp_ae_eq_average {φ : ℝ → Ω → Ω}
    (herg : IsErgodicSemiflow φ μ) {f : Ω → E} (hf : Integrable f μ) :
    μ[f | semiflowInvariants φ] =ᵐ[μ] Function.const Ω (⨍ y, f y ∂μ) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (semiflowInvariants_le φ) hf
    (fun _ _ _ ↦ (integrable_const _).integrableOn) (fun A hA _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rcases herg hA with hA0 | hAc0
  · rw [Measure.restrict_eq_zero.mpr hA0, integral_zero_measure, integral_zero_measure]
  · rcases eq_zero_or_neZero μ with rfl | hμ
    · simp
    · rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hAc0)]
      change ∫ _x : Ω, (⨍ y, f y ∂μ) ∂μ = ∫ x, f x ∂μ
      rw [integral_const, average_eq, smul_smul, mul_inv_cancel₀, one_smul]
      rw [Ne, measureReal_def, ENNReal.toReal_eq_zero_iff, not_or]
      exact ⟨NeZero.ne _, measure_ne_top μ univ⟩

/-- **Continuous-Time Bochner–Birkhoff Pointwise Ergodic Theorem (Ergodic Semiflow Form)**: on a
finite measure space with an ergodic jointly measurable $\mu$-preserving semiflow $\phi$ and
$f \in L^1(\mu; E)$, $\lim_{T \to +\infty} A_T^\phi f(x) = \fint_\Omega f\,\mathrm{d}\mu$
$\mu$-a.e. -/
theorem IsErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_average {φ : ℝ → Ω → Ω}
    (herg : IsErgodicSemiflow φ μ) (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φ f T x) atTop (𝓝 (⨍ y, f y ∂μ)) := by
  filter_upwards [ae_tendsto_flowBirkhoffAverage_condExp h0 hadd hφ_meas hφ_mp hf,
    herg.condExp_ae_eq_average hf] with x hx hce
  rwa [hce, Function.const_apply] at hx

/-- **Continuous-Time Bochner–Birkhoff $L^1$ Mean Ergodic Theorem (Ergodic Semiflow Form)**: on a
finite measure space with an ergodic jointly measurable $\mu$-preserving semiflow $\phi$ and
$f \in L^1(\mu; E)$,
$\lim_{T \to +\infty} \int_\Omega \|A_T^\phi f(x) -
\fint_\Omega f\,\mathrm{d}\mu\|\,\mathrm{d}\mu(x) = 0$. -/
theorem IsErgodicSemiflow.tendsto_integral_norm_flowBirkhoffAverage_sub_average {φ : ℝ → Ω → Ω}
    (herg : IsErgodicSemiflow φ μ) (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    Tendsto (fun T : ℝ ↦ ∫ x, ‖flowBirkhoffAverage φ f T x - ⨍ y, f y ∂μ‖ ∂μ) atTop (𝓝 0) := by
  refine (tendsto_integral_norm_flowBirkhoffAverage_sub_condExp h0 hadd hφ_meas hφ_mp hf).congr
    fun _ ↦ integral_congr_ae ?_
  filter_upwards [herg.condExp_ae_eq_average hf] with _ hce; rw [hce, Function.const_apply]

end FlowErgodicTheorem

section FlowErgodicProbability

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Continuous-Time Bochner–Birkhoff Pointwise Ergodic Theorem (Probability-Space Form)**: for an
ergodic jointly measurable probability-preserving semiflow $\phi$ and $f \in L^1(\mu; E)$,
$\lim_{T \to +\infty} A_T^\phi f(x) = \int_\Omega f\,\mathrm{d}\mu$ $\mu$-a.e. -/
theorem IsErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_integral {φ : ℝ → Ω → Ω}
    (herg : IsErgodicSemiflow φ μ) (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φ f T x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  simpa only [average_eq_integral] using
    herg.ae_tendsto_flowBirkhoffAverage_average h0 hadd hφ_meas hφ_mp hf

/-- **Continuous-Time Bochner–Birkhoff $L^1$ Mean Ergodic Theorem (Probability-Space Form)**: for an
ergodic jointly measurable probability-preserving semiflow $\phi$ and $f \in L^1(\mu; E)$,
$\lim_{T \to +\infty} \int_\Omega \|A_T^\phi f(x) -
\int_\Omega f\,\mathrm{d}\mu\|\,\mathrm{d}\mu(x) = 0$. -/
theorem IsErgodicSemiflow.tendsto_integral_norm_flowBirkhoffAverage_sub_integral {φ : ℝ → Ω → Ω}
    (herg : IsErgodicSemiflow φ μ) (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    Tendsto (fun T : ℝ ↦ ∫ x, ‖flowBirkhoffAverage φ f T x - ∫ y, f y ∂μ‖ ∂μ) atTop (𝓝 0) := by
  simpa only [average_eq_integral] using
    herg.tendsto_integral_norm_flowBirkhoffAverage_sub_average h0 hadd hφ_meas hφ_mp hf

end FlowErgodicProbability

section CircleWitnesses

/-- Local positivity fact for the unit circle period `1 : ℝ`. -/
local instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Local probability-measure instance for normalized Haar measure on `AddCircle (1 : ℝ)`. -/
local instance instIsProbabilityMeasureVolumeUnitAddCircle :
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) where
  measure_univ := UnitAddCircle.measure_univ

/-- The **unit-speed circle translation flow** $\phi_t(x) = x + t \pmod 1$ on
`AddCircle (1 : ℝ)`. -/
noncomputable def circleTranslationFlow (t : ℝ) (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  x + (t : AddCircle (1 : ℝ))

/-- Pointwise evaluation of `MeasureTheory.circleTranslationFlow`. -/
@[simp, grind =]
lemma circleTranslationFlow_apply (t : ℝ) (x : AddCircle (1 : ℝ)) :
    circleTranslationFlow t x = x + (t : AddCircle (1 : ℝ)) := rfl

/-- Time-zero evaluation of `circleTranslationFlow`. -/
lemma circleTranslationFlow_zero (x : AddCircle (1 : ℝ)) : circleTranslationFlow 0 x = x := by simp

/-- Flow additivity $\phi_{s + t}(x) = \phi_t(\phi_s(x))$ for `circleTranslationFlow`. -/
lemma circleTranslationFlow_add (s t : ℝ) (x : AddCircle (1 : ℝ)) :
    circleTranslationFlow (s + t) x = circleTranslationFlow t (circleTranslationFlow s x) := by
  simp [QuotientAddGroup.mk_add, add_assoc]

/-- The time-one map of `circleTranslationFlow` on `AddCircle (1 : ℝ)` is the identity map. -/
@[simp, grind =]
theorem circleTranslationFlow_one :
    circleTranslationFlow 1 = (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) := by ext x; simp

/-- The time-one map `circleTranslationFlow 1` is **not** ergodic with respect to `volume`. -/
theorem not_ergodic_circleTranslationFlow_one : ¬ Ergodic (circleTranslationFlow 1) volume := by
  have heq : circleTranslationFlow 1 = (· + (0 : AddCircle (1 : ℝ))) := by ext x; simp
  rw [heq, AddCircle.ergodic_add_right]; simp

private lemma measurable_uncurry_circleTranslationFlow :
    Measurable (Function.uncurry circleTranslationFlow) :=
  (show Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ p.2 + (p.1 : AddCircle (1 : ℝ))) by
    fun_prop).measurable

/-- The continuous-time flow `circleTranslationFlow` on `AddCircle (1 : ℝ)` is **ergodic** with
respect to normalized Haar measure `volume`, despite its time-one map being non-ergodic. -/
theorem isErgodicSemiflow_circleTranslationFlow :
    IsErgodicSemiflow circleTranslationFlow volume := by
  rw [isErgodicSemiflow_iff]
  intro A _ hinv
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Or.inl measure_empty
  · refine Or.inr ?_
    have hA_univ : A = univ := eq_univ_of_forall fun y ↦ by
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x₀ - y)
      have hcoe : ((Int.fract r : ℝ) : AddCircle (1 : ℝ)) = x₀ - y := by
        have hsub : (r : AddCircle (1 : ℝ)) - ((Int.fract r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rw [← QuotientAddGroup.mk_sub, Int.self_sub_fract r]
          exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨⌊r⌋, by simp⟩
        rw [← hr, sub_eq_zero.mp hsub]
      have hmem : y ∈ circleTranslationFlow (Int.fract r) ⁻¹' A := by simpa [hcoe] using hx₀
      rwa [hinv (Int.fract r) (Int.fract_nonneg r)] at hmem
    rw [hA_univ, compl_univ, measure_empty]

/-- For every $f \in L^1(\mathrm{AddCircle}\,1; E)$, the continuous-time Birkhoff averages of $f$
along `circleTranslationFlow` converge `volume`-a.e. to $\int f\,\mathrm{d}\mathrm{volume}$. -/
theorem ae_tendsto_flowBirkhoffAverage_circleTranslationFlow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : AddCircle (1 : ℝ) → E} (hf : Integrable f volume) :
    ∀ᵐ x ∂(volume : Measure (AddCircle (1 : ℝ))),
      Tendsto (fun T : ℝ ↦ flowBirkhoffAverage circleTranslationFlow f T x) atTop
        (𝓝 (∫ y, f y ∂volume)) :=
  isErgodicSemiflow_circleTranslationFlow.ae_tendsto_flowBirkhoffAverage_integral
    circleTranslationFlow_zero (fun _ _ _ _ x ↦ circleTranslationFlow_add _ _ x)
    measurable_uncurry_circleTranslationFlow
    (fun t _ ↦ measurePreserving_add_right volume (t : AddCircle (1 : ℝ))) hf

/-- For every $f \in L^1(\mathrm{AddCircle}\,1; E)$, the continuous-time Birkhoff averages of $f$
along `circleTranslationFlow` converge in $L^1(\mathrm{volume}; E)$ to
$\int f\,\mathrm{d}\mathrm{volume}$. -/
theorem tendsto_integral_norm_flowBirkhoffAverage_circleTranslationFlow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : AddCircle (1 : ℝ) → E} (hf : Integrable f volume) :
    Tendsto (fun T : ℝ ↦ ∫ x : AddCircle (1 : ℝ),
        ‖flowBirkhoffAverage circleTranslationFlow f T x - ∫ y, f y ∂volume‖ ∂volume)
      atTop (𝓝 0) :=
  isErgodicSemiflow_circleTranslationFlow.tendsto_integral_norm_flowBirkhoffAverage_sub_integral
    circleTranslationFlow_zero (fun _ _ _ _ x ↦ circleTranslationFlow_add _ _ x)
    measurable_uncurry_circleTranslationFlow
    (fun t _ ↦ measurePreserving_add_right volume (t : AddCircle (1 : ℝ))) hf

/-- The stationary flow $(t, x) \mapsto x$ on `AddCircle (1 : ℝ)` is **not** an ergodic semiflow
with respect to `volume`. -/
theorem not_isErgodicSemiflow_stationary_addCircle :
    ¬ IsErgodicSemiflow (fun _ (x : AddCircle (1 : ℝ)) ↦ x) volume := by
  intro herg
  let A : Set (AddCircle (1 : ℝ)) := Metric.closedBall 0 (1 / 4)
  have hA_inv : MeasurableSet[semiflowInvariants (fun _ (x : AddCircle (1 : ℝ)) ↦ x)] A :=
    measurableSet_semiflowInvariants_iff.mpr ⟨measurableSet_closedBall, fun _ _ ↦ rfl⟩
  rcases herg hA_inv with hA0 | hAc0
  · rw [AddCircle.volume_closedBall] at hA0; norm_num at hA0
  · rw [measure_compl measurableSet_closedBall (measure_ne_top volume A),
      UnitAddCircle.measure_univ, AddCircle.volume_closedBall] at hAc0
    have hlt : ENNReal.ofReal (min 1 (2 * (1 / 4 : ℝ))) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact (tsub_pos_of_lt hlt).ne' hAc0

end CircleWitnesses

end MeasureTheory
