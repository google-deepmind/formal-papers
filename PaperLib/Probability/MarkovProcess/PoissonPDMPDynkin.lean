module

public import PaperLib.Probability.MarkovProcess.PoissonDrivenPDMP
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compensator, Dynkin's Formula, and Differential Equations for Poisson-Driven PDMPs

Building on `PaperLib.Probability.MarkovProcess.PoissonDrivenPDMP`, this module proves the
exponential-wait compensator identity, independent mark integration, Dynkin's integral formula,
almost-sure sample-path continuity, continuity of expected observables, Dynkin's differential
equation (both in full generality and in a topology-free pure-jump specialization), and two
closed-form worked examples. All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.integral_indicator_poissonPDMPJumpTime_le_eq`,
  `ProbabilityTheory.integral_indicator_poissonPDMPJump_eq`: exponential-wait compensator identity
  and independent mark integration at each jump index $k$.
- `ProbabilityTheory.integral_poissonPDMPTrajectory_eq`,
  `ProbabilityTheory.integral_poissonPDMPTrajectory_eq_pureJump`: Dynkin's integral formula for
  bounded observables and its pure-jump specialization.
- `ProbabilityTheory.ae_continuousWithinAt_poissonPDMPTrajectory_zero`,
  `ProbabilityTheory.ae_continuousAt_poissonPDMPTrajectory`,
  `ProbabilityTheory.continuousOn_integral_poissonPDMPTrajectory_of_continuousOn`,
  `ProbabilityTheory.continuousOn_integral_poissonPDMPTrajectory`,
  `ProbabilityTheory.continuousOn_integral_poissonPDMPTrajectory_pureJump`: sample-path continuity
  and continuity of expected observables on $[0, \infty)$.
- `ProbabilityTheory.hasDerivWithinAt_integral_poissonPDMPTrajectory`,
  `ProbabilityTheory.hasDerivAt_integral_poissonPDMPTrajectory`,
  `ProbabilityTheory.hasDerivWithinAt_integral_poissonPDMPTrajectory_pureJump`,
  `ProbabilityTheory.hasDerivAt_integral_poissonPDMPTrajectory_pureJump`: Dynkin's differential
  equation on $[0, \infty)$ and $(0, \infty)$ in the general and pure-jump settings.
- `ProbabilityTheory.integral_poissonPDMPTrajectory_reset_to_one`,
  `ProbabilityTheory.integral_poissonPDMPTrajectory_linearDrift_reset_zero`: closed-form worked
  examples solving the pure-jump reset process and the linear-drift reset process.

## References

* Renato Vizuete, Paolo Frasca, Elena Panteley, *SIS epidemics on open networks: A
  replacement-based approximation*, arXiv:2403.16727 (2024) (source licensed under CC BY 4.0).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

public section

namespace ProbabilityTheory

universe u v

section CompensatorAndDynkin

variable {E : Type u} {M : Type v} [MeasurableSpace E] [MeasurableSpace M]

omit [MeasurableSpace E] in
private lemma norm_indicator_le_max {S : Set E} {f : E → ℝ} {C : ℝ}
    (hf : ∀ x ∈ S, ‖f x‖ ≤ C) (x : E) : ‖S.indicator f x‖ ≤ max C 0 := by
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx]; exact (hf x hx).trans (le_max_left C 0)
  · simp [indicator_of_notMem hx]

private lemma measurableSet_jumpInterval (k : ℕ) (s : ℝ) :
    MeasurableSet {ω : PoissonPDMPSample E M |
      poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1)} :=
  (measurableSet_le (measurable_poissonPDMPJumpTime k) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_poissonPDMPJumpTime (k + 1)))

private lemma measurableSet_jumpInterval_uncurry (k : ℕ) :
    MeasurableSet {p : ℝ × PoissonPDMPSample E M |
      poissonPDMPJumpTime p.2 k ≤ p.1 ∧ p.1 < poissonPDMPJumpTime p.2 (k + 1)} :=
  (measurableSet_le ((measurable_poissonPDMPJumpTime k).comp measurable_snd) measurable_fst).inter
    (measurableSet_lt measurable_fst ((measurable_poissonPDMPJumpTime (k + 1)).comp measurable_snd))

private lemma measurable_prefix_preJump {Φ : ℝ → E → E} {ψ : E → M → E}
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (k : ℕ) : Measurable (fun q : (E × (Fin k → ℝ≥0 × M)) × (ℝ≥0 × M) ↦
      Φ (q.2.1 : ℝ) (poissonPDMPPrefixPostJump Φ ψ k q.1)) :=
  hΦ_meas.comp ((measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_poissonPDMPPrefixPostJump hΦ_meas hψ_meas k).comp measurable_fst))

private lemma measurableSet_prefix_jumpTime_le (k : ℕ) (t : ℝ) :
    MeasurableSet {q : (E × (Fin k → ℝ≥0 × M)) × (ℝ≥0 × M) |
      poissonPDMPPrefixJumpTime k q.1 + (q.2.1 : ℝ) ≤ t} :=
  measurableSet_le (((measurable_poissonPDMPPrefixJumpTime k).comp measurable_fst).add
    (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd))) measurable_const

private lemma jumpGen_indicator_props (ν : Measure M) [IsProbabilityMeasure ν]
    {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hψ_meas : Measurable (Function.uncurry ψ)) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    {f : E → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bound : ∀ x ∈ S, ‖f x‖ ≤ Mf) :
    let hS_fn : E → ℝ := fun x ↦ ∫ m, (S.indicator f (ψ x m) - S.indicator f x) ∂ν
    Measurable hS_fn ∧ (∀ x ∈ S, hS_fn x = ∫ m, (f (ψ x m) - f x) ∂ν) ∧
      (∀ x, ‖hS_fn x‖ ≤ 2 * max Mf 0) := by
  intro hS_fn
  have hm : Measurable (fun q : E × M ↦ S.indicator f (ψ q.1 q.2) - S.indicator f q.1) :=
    ((hf_meas.indicator hS).comp hψ_meas).sub ((hf_meas.indicator hS).comp measurable_fst)
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable, fun x hx ↦ integral_congr_ae
    ((hψ x hx).mono fun m hm ↦ by simp [indicator_of_mem hx, indicator_of_mem hm]), fun x ↦ ?_⟩
  calc ‖hS_fn x‖ ≤ ∫ m, ‖S.indicator f (ψ x m) - S.indicator f x‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _, (2 * max Mf 0) ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const _) (ae_of_all _ fun m ↦ (norm_sub_le _ _).trans (by
          linarith [norm_indicator_le_max hf_bound (ψ x m), norm_indicator_le_max hf_bound x]))
    _ = 2 * max Mf 0 := by simp

private lemma integral_exp_indicator_add_le {μ : ℝ} (hμ : 0 < μ) {a t : ℝ} (ha : 0 ≤ a)
    {g : ℝ → ℝ} (hg_meas : Measurable g) :
    ∫ τ, (if a + (τ : ℝ) ≤ t then g (τ : ℝ) else 0) ∂TauCeti.Probability.nnrealExpMeasure μ =
      μ * ∫ s in Ioc (0 : ℝ) t,
        if a ≤ s then Real.exp (-(μ * (s - a))) * g (s - a) else 0 := by
  have hcoe_meas : Measurable (fun x : ℝ ↦ if a + x ≤ t then g x else 0) :=
    Measurable.ite (measurableSet_le (measurable_const.add measurable_id) measurable_const)
      hg_meas measurable_const
  rw [show ∫ τ, (if a + (τ : ℝ) ≤ t then g (τ : ℝ) else 0)
        ∂TauCeti.Probability.nnrealExpMeasure μ = ∫ x, (if a + x ≤ t then g x else 0) ∂expMeasure μ
        by rw [← map_nnrealExpMeasure_coe hμ,
          integral_map measurable_coe_nnreal_real.aemeasurable hcoe_meas.aestronglyMeasurable],
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hμ]
  rw [show ∫ x in Ioi (0 : ℝ), (μ * Real.exp (-(μ * x))) • (if a + x ≤ t then g x else 0) =
      μ * ∫ x in Ioi (0 : ℝ), if a + x ≤ t then Real.exp (-(μ * x)) * g x else 0 by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        simp only [smul_eq_mul]; split_ifs <;> ring]
  congr 1; by_cases hat : a ≤ t
  · have hleft : ∫ x in Ioi (0 : ℝ), (if a + x ≤ t then Real.exp (-(μ * x)) * g x else 0) =
        ∫ x in Ioc (0 : ℝ) (t - a), Real.exp (-(μ * x)) * g x := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx0 : 0 < x
      · by_cases hle : a + x ≤ t
        · simp [hx0, hle, show x ∈ Ioc (0 : ℝ) (t - a) from ⟨hx0, by linarith⟩]
        · simp [hx0, hle, show x ∉ Ioc (0 : ℝ) (t - a) from fun h ↦ hle (by linarith [h.2])]
      · simp [hx0, show x ∉ Ioc (0 : ℝ) (t - a) from fun h ↦ hx0 h.1]
    have hright : ∫ s in Ioc (0 : ℝ) t,
        (if a ≤ s then Real.exp (-(μ * (s - a))) * g (s - a) else 0) =
        ∫ s in Ioc a t, Real.exp (-(μ * (s - a))) * g (s - a) := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ((ae_iff.mpr (by simp) : ∀ᵐ s : ℝ ∂volume, s ≠ a).mono fun s hs ↦ ?_)
      by_cases hs0 : 0 < s ∧ s ≤ t
      · by_cases has : a ≤ s
        · simp [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t from hs0), indicator_of_mem
            (show s ∈ Ioc a t from ⟨lt_of_le_of_ne has hs.symm, hs0.2⟩), has]
        · simp [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t from hs0),
            indicator_of_notMem (show s ∉ Ioc a t from fun h ↦ has h.1.le), has]
      · simp [indicator_of_notMem (show s ∉ Ioc (0 : ℝ) t from hs0),
          indicator_of_notMem (show s ∉ Ioc a t from fun h ↦ hs0 ⟨ha.trans_lt h.1, h.2⟩)]
    rw [hleft, hright, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hat),
      ← intervalIntegral.integral_of_le hat,
      intervalIntegral.integral_comp_sub_right (fun x ↦ Real.exp (-(μ * x)) * g x) a, sub_self]
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (by linarith [mem_Ioi.mp hx]) hat,
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h.trans (mem_Ioc.mp hs).2) hat]

private lemma integral_indicator_poissonPDMPJumpTime_le_eq_global
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E}
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    {h : E → ℝ} (hh_meas : Measurable h) {C : ℝ} (hC : 0 ≤ C) (hh_bound : ∀ x, ‖h x‖ ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then
        h (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) else 0) ∂poissonPDMPMeasure ρ₀ μ ν =
      μ * ∫ s in (0 : ℝ)..t, ∫ ω, (if poissonPDMPJumpTime ω k ≤ s ∧
        s < poissonPDMPJumpTime ω (k + 1) then h (poissonPDMPTrajectory Φ ψ s ω) else 0)
        ∂poissonPDMPMeasure ρ₀ μ ν := by
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hμ
  let P := poissonPDMPMeasure ρ₀ μ ν; let Pk := P.map (poissonPDMPPrefix k)
  let G : (E × (Fin k → ℝ≥0 × M)) → ℝ≥0 × M → ℝ := fun p z ↦
    if poissonPDMPPrefixJumpTime k p + (z.1 : ℝ) ≤ t then
      h (Φ (z.1 : ℝ) (poissonPDMPPrefixPostJump Φ ψ k p)) else 0
  have hG_meas : Measurable (Function.uncurry G) := Measurable.ite
    (measurableSet_prefix_jumpTime_le k t) (hh_meas.comp (measurable_prefix_preJump hΦ_meas hψ_meas
      k)) measurable_const
  let F : (E × (Fin k → ℝ≥0 × M)) → ℝ → ℝ := fun p s ↦
    if poissonPDMPPrefixJumpTime k p ≤ s then Real.exp (-(μ * (s - poissonPDMPPrefixJumpTime k p)))
      * h (Φ (s - poissonPDMPPrefixJumpTime k p) (poissonPDMPPrefixPostJump Φ ψ k p)) else 0
  have hLHS : ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then
        h (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) else 0) ∂P =
      μ * ∫ p, (∫ s in Ioc (0 : ℝ) t, F p s) ∂Pk := by
    rw [show ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then
          h (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) else 0) ∂P =
        ∫ ω, G (poissonPDMPPrefix k ω) (ω.2 k) ∂P from integral_congr_ae (ae_of_all _ fun ω ↦ by
          simp [G, poissonPDMPJumpTime_succ, poissonPDMPPrefixJumpTime_poissonPDMPPrefix,
            poissonPDMPPrefixPostJump_poissonPDMPPrefix]),
      integral_poissonPDMPPrefix_step ρ₀ hμ ν k hG_meas (fun p z ↦ by
        dsimp only [G]; split_ifs
        · exact hh_bound _
        · simpa using hC), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [G, F, integral_const, probReal_univ, one_smul]
    exact integral_exp_indicator_add_le hμ (poissonPDMPPrefixJumpTime_nonneg k p)
      (hh_meas.comp (hΦ_meas.comp (measurable_id.prodMk measurable_const)))
  rw [hLHS, intervalIntegral.integral_of_le ht]; congr 1
  have hdiff : Measurable (fun q : (E × (Fin k → ℝ≥0 × M)) × ℝ ↦
      q.2 - poissonPDMPPrefixJumpTime k q.1) :=
    measurable_snd.sub ((measurable_poissonPDMPPrefixJumpTime k).comp measurable_fst)
  have hF_meas : Measurable (Function.uncurry F) := Measurable.ite
    (measurableSet_le ((measurable_poissonPDMPPrefixJumpTime k).comp measurable_fst) measurable_snd)
    ((Real.measurable_exp.comp ((measurable_const.mul hdiff).neg)).mul (hh_meas.comp (hΦ_meas.comp
      (hdiff.prodMk ((measurable_poissonPDMPPrefixPostJump hΦ_meas hψ_meas k).comp
        measurable_fst))))) measurable_const
  have hF_int : Integrable (Function.uncurry F) (Pk.prod (volume.restrict (Ioc (0 : ℝ) t))) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable C (ae_of_all _ fun ⟨p, s⟩ ↦ by
      dsimp only [Function.uncurry, F]; split_ifs with hle
      · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp : Real.exp (-(μ * (s - poissonPDMPPrefixJumpTime k p))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hμ.le (sub_nonneg.mpr hle)))
        exact (mul_le_mul hexp (hh_bound _) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
      · simpa using hC)
  rw [integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  let Gs : (E × (Fin k → ℝ≥0 × M)) → ℝ≥0 × M → ℝ := fun p z ↦
    if poissonPDMPPrefixJumpTime k p ≤ s ∧ s < poissonPDMPPrefixJumpTime k p + (z.1 : ℝ) then
      h (Φ (s - poissonPDMPPrefixJumpTime k p) (poissonPDMPPrefixPostJump Φ ψ k p)) else 0
  have hGs_meas : Measurable (Function.uncurry Gs) := Measurable.ite
    ((measurableSet_le ((measurable_poissonPDMPPrefixJumpTime k).comp measurable_fst)
        measurable_const).inter
      (measurableSet_lt measurable_const (((measurable_poissonPDMPPrefixJumpTime k).comp
        measurable_fst).add
          (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)))))
    (hh_meas.comp (hΦ_meas.comp ((measurable_const.sub ((measurable_poissonPDMPPrefixJumpTime
      k).comp measurable_fst)).prodMk ((measurable_poissonPDMPPrefixPostJump hΦ_meas hψ_meas
        k).comp measurable_fst)))) measurable_const
  have hR : ∫ ω, (if poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1) then
        h (poissonPDMPTrajectory Φ ψ s ω) else 0) ∂P = ∫ ω, Gs (poissonPDMPPrefix k ω) (ω.2 k) ∂P :=
    integral_congr_ae ((ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ ν).mono
      fun ω ⟨_, htend⟩ ↦ by
        simp only [Gs, poissonPDMPJumpTime_succ, poissonPDMPPrefixJumpTime_poissonPDMPPrefix,
          poissonPDMPPrefixPostJump_poissonPDMPPrefix]
        split_ifs with hcond
        · exact congrArg h (poissonPDMPTrajectory_of_mem_Ico Φ ψ htend hcond.1 (by
            rw [poissonPDMPJumpTime_succ]; exact hcond.2))
        · rfl)
  rw [hR, integral_poissonPDMPPrefix_step ρ₀ hμ ν k hGs_meas (fun p z ↦ by
    dsimp only [Gs]; split_ifs
    · exact hh_bound _
    · simpa using hC)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [F]; split_ifs with hle
  · have h_ind : (fun τ : ℝ≥0 ↦ ∫ _m, Gs p (τ, _m) ∂ν) =
        (NNReal.toReal ⁻¹' Ioi (s - poissonPDMPPrefixJumpTime k p)).indicator
          (fun _ ↦ h (Φ (s - poissonPDMPPrefixJumpTime k p)
            (poissonPDMPPrefixPostJump Φ ψ k p))) := by
      funext τ; simp only [Gs, integral_const, probReal_univ, one_smul, hle, true_and, indicator,
        mem_preimage, mem_Ioi]
      split_ifs with h1 h2
      · rfl
      · exact (h2 (by linarith)).elim
      · exact (h1 (by linarith)).elim
      · rfl
    rw [h_ind, integral_indicator_const _ (measurableSet_Ioi.preimage measurable_coe_nnreal_real),
      smul_eq_mul, Measure.real, ← Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioi,
      map_nnrealExpMeasure_coe hμ]
    change _ = (expMeasure μ).real (Ioi (s - poissonPDMPPrefixJumpTime k p)) * _
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hμ,
      ite_eq_left_iff.mpr fun h ↦ (h (sub_nonneg.mpr hle)).elim]
  · simp [Gs, hle]

/-- **Exponential-Wait Compensator Identity**: for $\mu > 0$, an invariant measurable set
$S \subseteq E$, a measurable observable $h \colon E \to \mathbb{R}$ bounded on $S$, any $t \ge 0$,
and any jump index $k \in \mathbb{N}$,
$$\mathbb{E}\bigl[\mathbf{1}_{\{T_{k+1} \le t\}}\, h(\Phi(\tau_k, Y_k))\bigr]
  = \mu \int_0^t \mathbb{E}\bigl[\mathbf{1}_{\{T_k \le s < T_{k+1}\}}\, h(X_s)\bigr]\, ds.$$ -/
theorem integral_indicator_poissonPDMPJumpTime_le_eq
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    {h : E → ℝ} (hh_meas : Measurable h) {C : ℝ} (hh_bound : ∀ x ∈ S, ‖h x‖ ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then
        h (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) else 0) ∂poissonPDMPMeasure ρ₀ μ ν =
      μ * ∫ s in (0 : ℝ)..t, ∫ ω, (if poissonPDMPJumpTime ω k ≤ s ∧
        s < poissonPDMPJumpTime ω (k + 1) then h (poissonPDMPTrajectory Φ ψ s ω) else 0)
        ∂poissonPDMPMeasure ρ₀ μ ν := by
  have hglob := integral_indicator_poissonPDMPJumpTime_le_eq_global ρ₀ hμ ν hΦ_meas hψ_meas
    (hh_meas.indicator hS) (le_max_right C 0) (norm_indicator_le_max hh_bound) ht k
  have hae_Y := ae_poissonPDMPPostJump_mem ρ₀ μ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ
  have hae_X := ae_poissonPDMPTrajectory_mem ρ₀ μ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ
  have hL : ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then
        h (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) else 0) ∂poissonPDMPMeasure ρ₀ μ ν =
      ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then
        S.indicator h (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) else 0)
        ∂poissonPDMPMeasure ρ₀ μ ν :=
    integral_congr_ae (hae_Y.mono fun ω hω ↦ by
      dsimp only; split_ifs
      · exact (indicator_of_mem (hΦ _ (hω k) _ (NNReal.coe_nonneg _)) h).symm
      · rfl)
  rw [hL, hglob]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ integral_congr_ae
    (hae_X.mono fun ω hω ↦ ?_)
  rw [uIcc_of_le ht] at hs; dsimp only; split_ifs
  · exact indicator_of_mem (hω s hs.1) h
  · rfl

/-- Integrating out the independent jump mark $m_k \sim \nu$ at jump index $k$:
$$\mathbb{E}\bigl[\mathbf{1}_{\{T_{k+1} \le t\}} \bigl(f(Y_{k+1}) - f(\Phi(\tau_k, Y_k))\bigr)\bigr]
  = \mathbb{E}\bigl[\mathbf{1}_{\{T_{k+1} \le t\}} \int_M \bigl(f(\psi(\Phi(\tau_k, Y_k), m)) -
    f(\Phi(\tau_k, Y_k))\bigr)\, d\nu(m)\bigr].$$ -/
theorem integral_indicator_poissonPDMPJump_eq
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    {f : E → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bound : ∀ x ∈ S, ‖f x‖ ≤ Mf)
    {t : ℝ} (k : ℕ) :
    ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then f (poissonPDMPPostJump Φ ψ ω (k + 1)) -
        f (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) else 0) ∂poissonPDMPMeasure ρ₀ μ ν =
      ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then
        ∫ m, (f (ψ (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) m) -
          f (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k))) ∂ν else 0)
        ∂poissonPDMPMeasure ρ₀ μ ν := by
  let fS : E → ℝ := S.indicator f; have hM : 0 ≤ max Mf 0 := le_max_right _ _
  obtain ⟨hhS_meas, hhS_eq, hhS_bound⟩ := jumpGen_indicator_props ν hS hψ_meas hψ hf_meas hf_bound
  let hS_fn : E → ℝ := fun x ↦ ∫ m, (fS (ψ x m) - fS x) ∂ν
  have hae_Y := ae_poissonPDMPPostJump_mem ρ₀ μ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ
  let G₁ : (E × (Fin k → ℝ≥0 × M)) → ℝ≥0 × M → ℝ := fun p z ↦
    if poissonPDMPPrefixJumpTime k p + (z.1 : ℝ) ≤ t then
      fS (ψ (Φ (z.1 : ℝ) (poissonPDMPPrefixPostJump Φ ψ k p)) z.2) -
        fS (Φ (z.1 : ℝ) (poissonPDMPPrefixPostJump Φ ψ k p)) else 0
  let G₂ : (E × (Fin k → ℝ≥0 × M)) → ℝ≥0 × M → ℝ := fun p z ↦
    if poissonPDMPPrefixJumpTime k p + (z.1 : ℝ) ≤ t then
      hS_fn (Φ (z.1 : ℝ) (poissonPDMPPrefixPostJump Φ ψ k p)) else 0
  have hpre := measurable_prefix_preJump hΦ_meas hψ_meas k
  have hG₁_meas : Measurable (Function.uncurry G₁) := Measurable.ite
    (measurableSet_prefix_jumpTime_le k t)
    (((hf_meas.indicator hS).comp (hψ_meas.comp (hpre.prodMk (measurable_snd.comp measurable_snd))))
      |>.sub ((hf_meas.indicator hS).comp hpre)) measurable_const
  have hG₂_meas : Measurable (Function.uncurry G₂) :=
    Measurable.ite (measurableSet_prefix_jumpTime_le k t) (hhS_meas.comp hpre) measurable_const
  have hL : ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then f (poissonPDMPPostJump Φ ψ ω (k + 1)) -
        f (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) else 0) ∂poissonPDMPMeasure ρ₀ μ ν =
      ∫ ω, G₁ (poissonPDMPPrefix k ω) (ω.2 k) ∂poissonPDMPMeasure ρ₀ μ ν :=
    integral_congr_ae (hae_Y.mono fun ω hω ↦ by
      have hk1 : ψ (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) (ω.2 k).2 ∈ S := by
        simpa only [poissonPDMPPostJump_succ] using hω (k + 1)
      simp only [G₁, poissonPDMPJumpTime_succ, poissonPDMPPrefixJumpTime_poissonPDMPPrefix,
        poissonPDMPPrefixPostJump_poissonPDMPPrefix, poissonPDMPPostJump_succ]
      split_ifs
      · simp [fS, indicator_of_mem (hΦ _ (hω k) _ (NNReal.coe_nonneg _)), indicator_of_mem hk1]
      · rfl)
  have hR : ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then
        ∫ m, (f (ψ (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) m) -
          f (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k))) ∂ν else 0)
        ∂poissonPDMPMeasure ρ₀ μ ν =
      ∫ ω, G₂ (poissonPDMPPrefix k ω) (ω.2 k) ∂poissonPDMPMeasure ρ₀ μ ν :=
    integral_congr_ae (hae_Y.mono fun ω hω ↦ by
      simp only [G₂, poissonPDMPJumpTime_succ, poissonPDMPPrefixJumpTime_poissonPDMPPrefix,
        poissonPDMPPrefixPostJump_poissonPDMPPrefix]
      split_ifs
      · exact (hhS_eq _ (hΦ _ (hω k) _ (NNReal.coe_nonneg _))).symm
      · rfl)
  rw [hL, hR, integral_poissonPDMPPrefix_step ρ₀ hμ ν k hG₁_meas (C := 2 * max Mf 0) (fun p z ↦ by
      dsimp only [G₁]; split_ifs
      · exact (norm_sub_le _ _).trans (by
          linarith [norm_indicator_le_max hf_bound (ψ (Φ (z.1 : ℝ)
            (poissonPDMPPrefixPostJump Φ ψ k p)) z.2),
            norm_indicator_le_max hf_bound (Φ (z.1 : ℝ) (poissonPDMPPrefixPostJump Φ ψ k p))])
      · simp only [norm_zero]; linarith),
    integral_poissonPDMPPrefix_step ρ₀ hμ ν k hG₂_meas (C := 2 * max Mf 0) (fun p z ↦ by
      dsimp only [G₂]; split_ifs
      · exact hhS_bound _
      · simp only [norm_zero]; linarith)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ integral_congr_ae (ae_of_all _ fun τ ↦ ?_))
  simp only [G₁, G₂, hS_fn]; split_ifs <;> simp

private lemma tsum_measure_poissonPDMPInterval (ρ₀ : Measure E) (μ : ℝ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 ≤ s) :
    (∑' k : ℕ, poissonPDMPMeasure ρ₀ μ ν
        {ω | poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1)}) = 1 := by
  let P := poissonPDMPMeasure ρ₀ μ ν
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ {ω : PoissonPDMPSample E M |
      poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1)}) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := monotone_poissonPDMPJumpTime ω (Nat.succ_le_of_lt hlt); linarith [hi.2, hj.1]
    · have := monotone_poissonPDMPJumpTime ω (Nat.succ_le_of_lt hgt); linarith [hj.2, hi.1]
  rw [← measure_iUnion hdisj fun k ↦ measurableSet_jumpInterval k s]
  have hcongr : (⋃ k : ℕ, {ω : PoissonPDMPSample E M | poissonPDMPJumpTime ω k ≤ s ∧
      s < poissonPDMPJumpTime ω (k + 1)}) =ᵐ[P] univ := ae_eq_univ.mpr <|
    (ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ ν).mono fun ω ⟨_, htend⟩ ↦
      mem_iUnion.mpr ⟨poissonPDMPCount ω s, poissonPDMPCount_spec htend hs⟩
  rw [measure_congr hcongr, measure_univ]

private lemma tsum_integral_jumpInterval_eq (ρ₀ : Measure E) (μ : ℝ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν] {Φ : ℝ → E → E} {ψ : E → M → E}
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    {h : E → ℝ} (hh_meas : Measurable h) {C : ℝ} (hh_bound : ∀ x, ‖h x‖ ≤ C)
    {s : ℝ} (hs : 0 ≤ s) :
    (∑' k : ℕ, ∫ ω, (if poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1) then
        h (poissonPDMPTrajectory Φ ψ s ω) else 0) ∂poissonPDMPMeasure ρ₀ μ ν) =
      ∫ ω, h (poissonPDMPTrajectory Φ ψ s ω) ∂poissonPDMPMeasure ρ₀ μ ν := by
  let P := poissonPDMPMeasure ρ₀ μ ν
  let ψs : ℕ → PoissonPDMPSample E M → ℝ := fun k ω ↦
    if poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1) then
      h (poissonPDMPTrajectory Φ ψ s ω) else 0
  have hψs_meas : ∀ k, Measurable (ψs k) := fun k ↦ Measurable.ite (measurableSet_jumpInterval k s)
    (hh_meas.comp (measurable_poissonPDMPTrajectory hΦ_meas hψ_meas s)) measurable_const
  have hψs_ne_top : (∑' k : ℕ, ∫⁻ ω, ‖ψs k ω‖ₑ ∂P) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| calc (∑' k : ℕ, ∫⁻ ω, ‖ψs k ω‖ₑ ∂P)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal C *
            P {ω | poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1)} :=
          tsum_le_tsum fun k ↦ (lintegral_mono (g := {ω | poissonPDMPJumpTime ω k ≤ s ∧
            s < poissonPDMPJumpTime ω (k + 1)}.indicator (fun _ ↦ ENNReal.ofReal C)) fun ω ↦ by
            dsimp only [ψs]; split_ifs with hc
            · rw [indicator_of_mem (show ω ∈ {ω | poissonPDMPJumpTime ω k ≤ s ∧
                s < poissonPDMPJumpTime ω (k + 1)} from hc), ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hh_bound _)
            · simp).trans_eq
              (lintegral_indicator_const (measurableSet_jumpInterval k s) (ENNReal.ofReal C))
      _ = ENNReal.ofReal C := by
          rw [ENNReal.tsum_mul_left, tsum_measure_poissonPDMPInterval ρ₀ μ ν hs, mul_one]
  rw [← MeasureTheory.integral_tsum (fun k ↦ (hψs_meas k).aestronglyMeasurable) hψs_ne_top]
  refine integral_congr_ae ((ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ ν).mono
    fun ω ⟨_, htend⟩ ↦ ?_)
  dsimp only; rw [tsum_eq_single (poissonPDMPCount ω s)]
  · exact ite_eq_left_iff.mpr fun hc ↦ (hc (poissonPDMPCount_spec htend hs)).elim
  · intro k hk
    exact ite_eq_right_iff.mpr fun hc ↦
      (hk (poissonPDMPCount_eq_of_mem_Ico htend hc.1 hc.2).symm).elim

/-- **Dynkin's Integral Formula** for constant-rate Poisson-driven PDMPs: for $\mu > 0$, a
measurable forward-invariant set $S \subseteq E$, bounded measurable observables $f, Df \colon E
\to \mathbb{R}$ on $S$ such that $s \mapsto f(\Phi(s, x))$ has derivative $Df(\Phi(s, x))$ along
$[0, \infty)$ for every $x \in S$, and every $t \ge 0$,
$$\mathbb{E}[f(X_t)] = \mathbb{E}[f(X_0)] + \int_0^t \left(\mathbb{E}[Df(X_s)] +
  \mu\,\mathbb{E}\!\left[\int_M \bigl(f(\psi(X_s, m)) - f(X_s)\bigr)\, d\nu(m)\right]\right)
  ds.$$ -/
theorem integral_poissonPDMPTrajectory_eq
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    (hΦ0 : ∀ x ∈ S, Φ 0 x = x)
    {f Df : E → ℝ} (hf_meas : Measurable f) (hDf_meas : Measurable Df)
    {Mf MDf : ℝ} (hf_bound : ∀ x ∈ S, ‖f x‖ ≤ Mf) (hDf_bound : ∀ x ∈ S, ‖Df x‖ ≤ MDf)
    (hderiv : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ f (Φ u x)) (Df (Φ s x)) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, f (poissonPDMPTrajectory Φ ψ t ω) ∂poissonPDMPMeasure ρ₀ μ ν =
      ∫ ω, f (poissonPDMPTrajectory Φ ψ 0 ω) ∂poissonPDMPMeasure ρ₀ μ ν +
        ∫ s in (0 : ℝ)..t,
          ((∫ ω, Df (poissonPDMPTrajectory Φ ψ s ω) ∂poissonPDMPMeasure ρ₀ μ ν) +
            μ * ∫ ω, (∫ m, (f (ψ (poissonPDMPTrajectory Φ ψ s ω) m) -
              f (poissonPDMPTrajectory Φ ψ s ω)) ∂ν) ∂poissonPDMPMeasure ρ₀ μ ν) := by
  let P := poissonPDMPMeasure ρ₀ μ ν; have hMf : 0 ≤ max Mf 0 := le_max_right _ _
  have hae_clock := ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ ν
  have hae_Y := ae_poissonPDMPPostJump_mem ρ₀ μ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ
  have hae_X := ae_poissonPDMPTrajectory_mem ρ₀ μ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ
  have hint_flow : ∀ x ∈ S, ∀ τ : ℝ, 0 ≤ τ →
      IntervalIntegrable (fun u ↦ Df (Φ u x)) volume 0 τ := fun x hx τ hτ ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mpr <| Integrable.of_bound
      (hDf_meas.comp (hΦ_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (max MDf 0) ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
        (hDf_bound _ (hΦ x hx u hu.1.le)).trans (le_max_left MDf 0))
  have hint_f : ∀ r : ℝ, 0 ≤ r → Integrable (fun ω ↦ f (poissonPDMPTrajectory Φ ψ r ω)) P :=
    fun r hr ↦ Integrable.of_bound
      (hf_meas.comp (measurable_poissonPDMPTrajectory hΦ_meas hψ_meas r)).aestronglyMeasurable
      (max Mf 0) (hae_X.mono fun ω hω ↦ (hf_bound _ (hω r hr)).trans (le_max_left Mf 0))
  have hDf_prod_int : Integrable (fun p : ℝ × PoissonPDMPSample E M ↦
      Df (poissonPDMPTrajectory Φ ψ p.1 p.2)) ((volume.restrict (Ioc (0 : ℝ) t)).prod P) := by
    refine Integrable.of_bound (hDf_meas.comp (measurable_poissonPDMPTrajectory_uncurry hΦ_meas
      hψ_meas)).aestronglyMeasurable (max MDf 0) ?_
    have hS_prod : MeasurableSet {p : ℝ × PoissonPDMPSample E M |
        0 ≤ p.1 ∧ poissonPDMPTrajectory Φ ψ p.1 p.2 ∈ S} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (hS.preimage (measurable_poissonPDMPTrajectory_uncurry hΦ_meas hψ_meas))
    filter_upwards [(Measure.ae_prod_iff_ae_ae hS_prod).mpr
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        hae_X.mono fun ω hω ↦ ⟨hs.1.le, hω s hs.1.le⟩)] with ⟨s, ω⟩ ⟨_, hmem⟩
    exact (hDf_bound _ hmem).trans (le_max_left MDf 0)
  have hdrift_int : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t, Df (poissonPDMPTrajectory Φ ψ s ω)) P :=
    by simpa only [intervalIntegral.integral_of_le ht] using hDf_prod_int.integral_prod_right
  have hdrift_swap : ∫ ω, (∫ s in (0 : ℝ)..t, Df (poissonPDMPTrajectory Φ ψ s ω)) ∂P =
      ∫ s in (0 : ℝ)..t, ∫ ω, Df (poissonPDMPTrajectory Φ ψ s ω) ∂P := by
    simp only [intervalIntegral.integral_of_le ht]; exact (integral_integral_swap hDf_prod_int).symm
  let jumpStep : ℕ → PoissonPDMPSample E M → ℝ := fun k ω ↦
    f (poissonPDMPPostJump Φ ψ ω (k + 1)) - f (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k))
  have hstep_meas : ∀ k, Measurable (jumpStep k) := fun k ↦
    (hf_meas.comp (measurable_poissonPDMPPostJump hΦ_meas hψ_meas (k + 1))).sub
      (hf_meas.comp (hΦ_meas.comp ((measurable_coe_nnreal_real.comp (measurable_fst.comp
        ((measurable_pi_apply k).comp measurable_snd))).prodMk
        (measurable_poissonPDMPPostJump hΦ_meas hψ_meas k))))
  have hstep_bd : ∀ ω, (∀ k, poissonPDMPPostJump Φ ψ ω k ∈ S) →
      ∀ k, ‖jumpStep k ω‖ ≤ 2 * max Mf 0 := fun ω hω k ↦ (norm_sub_le _ _).trans (by
    have h1 := (hf_bound _ (hω (k + 1))).trans (le_max_left Mf 0)
    have h2 := (hf_bound _ (hΦ _ (hω k) ((ω.2 k).1 : ℝ) (NNReal.coe_nonneg _))).trans
      (le_max_left Mf 0)
    linarith)
  let g : ℕ → PoissonPDMPSample E M → ℝ := fun k ω ↦
    if poissonPDMPJumpTime ω (k + 1) ≤ t then jumpStep k ω else 0
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ Measurable.ite
    (measurableSet_le (measurable_poissonPDMPJumpTime (k + 1)) measurable_const)
    (hstep_meas k) measurable_const
  have hcnt_lt_top :
      ENNReal.ofReal (2 * max Mf 0) * ∫⁻ ω, (poissonPDMPCount ω t : ℝ≥0∞) ∂P < ⊤ := by
    rw [lintegral_poissonPDMPCount ρ₀ hμ ν ht]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hg_tsum_ne_top : (∑' k : ℕ, ∫⁻ ω, ‖g k ω‖ₑ ∂P) ≠ ⊤ := by
    have hm_ind : ∀ k, Measurable (fun ω : PoissonPDMPSample E M ↦
        if poissonPDMPJumpTime ω (k + 1) ≤ t then (1 : ℝ≥0∞) else 0) := fun k ↦ Measurable.ite
      (measurableSet_le (measurable_poissonPDMPJumpTime (k + 1)) measurable_const) measurable_const
      measurable_const
    refine ne_top_of_le_ne_top hcnt_lt_top.ne <| calc (∑' k : ℕ, ∫⁻ ω, ‖g k ω‖ₑ ∂P)
      _ ≤ ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (2 * max Mf 0) *
            (if poissonPDMPJumpTime ω (k + 1) ≤ t then (1 : ℝ≥0∞) else 0) ∂P :=
          tsum_le_tsum fun k ↦ lintegral_mono_ae (hae_Y.mono fun ω hω ↦ by
            dsimp only [g]; split_ifs
            · rw [mul_one, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hstep_bd ω hω k)
            · simp)
      _ = ENNReal.ofReal (2 * max Mf 0) *
            ∫⁻ ω, (∑' k : ℕ, if poissonPDMPJumpTime ω (k + 1) ≤ t then (1 : ℝ≥0∞) else 0) ∂P := by
          simp_rw [lintegral_const_mul _ (hm_ind _)]
          rw [ENNReal.tsum_mul_left, lintegral_tsum fun k ↦ (hm_ind k).aemeasurable]
      _ = ENNReal.ofReal (2 * max Mf 0) * ∫⁻ ω, (poissonPDMPCount ω t : ℝ≥0∞) ∂P := by
          congr 1; refine lintegral_congr_ae (hae_clock.mono fun ω ⟨hmono, htend⟩ ↦ ?_)
          dsimp only; rw [tsum_eq_sum (s := Finset.range (poissonPDMPCount ω t))]
          · have h1 : ∑ k ∈ Finset.range (poissonPDMPCount ω t),
                (if poissonPDMPJumpTime ω (k + 1) ≤ t then (1 : ℝ≥0∞) else 0) =
                ∑ _k ∈ Finset.range (poissonPDMPCount ω t), (1 : ℝ≥0∞) := Finset.sum_congr rfl
              fun k hk ↦ ite_eq_left_iff.mpr fun h ↦
                (h ((lt_poissonPDMPCount_iff hmono htend ht k).mp (Finset.mem_range.mp hk))).elim
            simp [h1]
          · intro k hk; exact ite_eq_right_iff.mpr fun hle ↦ (hk (Finset.mem_range.mpr
              ((lt_poissonPDMPCount_iff hmono htend ht k).mpr hle))).elim
  let Sfin : ℕ → PoissonPDMPSample E M → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, jumpStep k ω
  have hjump_meas : Measurable (fun ω : PoissonPDMPSample E M ↦ Sfin (poissonPDMPCount ω t) ω) :=
    (measurable_from_prod_countable_right (f := fun q : ℕ × PoissonPDMPSample E M ↦ Sfin q.1 q.2)
      fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hstep_meas k).comp
        ((measurable_poissonPDMPCount t).prodMk measurable_id)
  have hjump_int : Integrable (fun ω ↦ Sfin (poissonPDMPCount ω t) ω) P := by
    refine ⟨hjump_meas.aestronglyMeasurable, lt_of_le_of_lt ?_ hcnt_lt_top⟩
    have hm_cnt : Measurable (fun ω : PoissonPDMPSample E M ↦ (poissonPDMPCount ω t : ℝ≥0∞)) :=
      measurable_from_top.comp (measurable_poissonPDMPCount t)
    rw [← lintegral_const_mul _ hm_cnt]
    refine lintegral_mono_ae (hae_Y.mono fun ω hω ↦ ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal <| (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ hstep_bd ω hω k).trans_eq (by simp [mul_comm])
  obtain ⟨hhS_meas, hhS_eq, hhS_bound⟩ := jumpGen_indicator_props ν hS hψ_meas hψ hf_meas hf_bound
  let hS_fn : E → ℝ := fun x ↦ ∫ m, (S.indicator f (ψ x m) - S.indicator f x) ∂ν
  let φ : ℕ → ℝ → ℝ := fun k s ↦ ∫ ω, (if poissonPDMPJumpTime ω k ≤ s ∧
    s < poissonPDMPJumpTime ω (k + 1) then hS_fn (poissonPDMPTrajectory Φ ψ s ω) else 0) ∂P
  have hφ_meas : ∀ k, Measurable (φ k) := fun k ↦
    (Measurable.ite (measurableSet_jumpInterval_uncurry k)
      (hhS_meas.comp (measurable_poissonPDMPTrajectory_uncurry hΦ_meas hψ_meas))
      measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  have hφ_tsum_ne_top : (∑' k : ℕ, ∫⁻ s in Ioc (0 : ℝ) t, ‖φ k s‖ₑ ∂volume) ≠ ⊤ := by
    have hφ_bd : ∀ k s, ‖φ k s‖ₑ ≤ ENNReal.ofReal (2 * max Mf 0) *
        P {ω | poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1)} := fun k s ↦ by
      have h1 : ‖φ k s‖ ≤ (2 * max Mf 0) * P.real {ω | poissonPDMPJumpTime ω k ≤ s ∧
          s < poissonPDMPJumpTime ω (k + 1)} := (norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ((integrable_const _).indicator
          (measurableSet_jumpInterval k s)) (ae_of_all _ fun ω ↦ by
            by_cases hc : poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1)
            · dsimp only
              rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim, indicator_of_mem (show ω ∈ {ω |
                poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1)} from hc)]
              exact hhS_bound _
            · simp [hc])).trans_eq (by
              rw [integral_indicator_const _ (measurableSet_jumpInterval k s), smul_eq_mul,
                mul_comm])
      rw [← ofReal_norm]; exact (ENNReal.ofReal_le_ofReal h1).trans_eq (by
        rw [ENNReal.ofReal_mul (by linarith), Measure.real, ENNReal.ofReal_toReal
          (measure_ne_top P _)])
    have hm_set : ∀ k, Measurable (fun s : ℝ ↦
        P {ω | poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1)}) := fun k ↦
      measurable_measure_prodMk_left (measurableSet_jumpInterval_uncurry k)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) <|
      calc (∑' k : ℕ, ∫⁻ s in Ioc (0 : ℝ) t, ‖φ k s‖ₑ ∂volume)
        _ ≤ ∑' k : ℕ, ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (2 * max Mf 0) *
              P {ω | poissonPDMPJumpTime ω k ≤ s ∧ s < poissonPDMPJumpTime ω (k + 1)} ∂volume :=
            tsum_le_tsum fun k ↦ lintegral_mono fun s ↦ hφ_bd k s
        _ = ENNReal.ofReal (2 * max Mf 0) * ∫⁻ s in Ioc (0 : ℝ) t,
              (∑' k : ℕ, P {ω | poissonPDMPJumpTime ω k ≤ s ∧
                s < poissonPDMPJumpTime ω (k + 1)}) ∂volume := by
            simp_rw [lintegral_const_mul _ (hm_set _)]
            rw [ENNReal.tsum_mul_left, lintegral_tsum fun k ↦ (hm_set k).aemeasurable]
        _ = ENNReal.ofReal (2 * max Mf 0) * volume (Ioc (0 : ℝ) t) := by
            congr 1; rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
              tsum_measure_poissonPDMPInterval ρ₀ μ ν hs.1.le), setLIntegral_one]
  have hjump_eval : ∫ ω, Sfin (poissonPDMPCount ω t) ω ∂P = μ * ∫ s in (0 : ℝ)..t, ∫ ω, (∫ m,
      (f (ψ (poissonPDMPTrajectory Φ ψ s ω) m) - f (poissonPDMPTrajectory Φ ψ s ω)) ∂ν) ∂P := by
    have hjump_ae : ∀ᵐ ω ∂P, Sfin (poissonPDMPCount ω t) ω = ∑' k : ℕ, g k ω := hae_clock.mono
      fun ω ⟨hmono, htend⟩ ↦ by
        rw [tsum_eq_sum (s := Finset.range (poissonPDMPCount ω t))]
        · exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_left_iff.mpr fun h ↦
            (h ((lt_poissonPDMPCount_iff hmono htend ht k).mp (Finset.mem_range.mp hk))).elim).symm
        · intro k hk; exact ite_eq_right_iff.mpr fun hle ↦ (hk (Finset.mem_range.mpr
            ((lt_poissonPDMPCount_iff hmono htend ht k).mpr hle))).elim
    rw [integral_congr_ae hjump_ae,
      MeasureTheory.integral_tsum (fun k ↦ (hg_meas k).aestronglyMeasurable) hg_tsum_ne_top]
    have hstep : ∀ k : ℕ, ∫ ω, g k ω ∂P = μ * ∫ s in Ioc (0 : ℝ) t, φ k s := fun k ↦ by
      have hrew : ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then
            ∫ m, (f (ψ (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) m) -
              f (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k))) ∂ν else 0) ∂P =
          ∫ ω, (if poissonPDMPJumpTime ω (k + 1) ≤ t then
            hS_fn (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) else 0) ∂P :=
        integral_congr_ae (hae_Y.mono fun ω hω ↦ by
          dsimp only; split_ifs
          · exact (hhS_eq _ (hΦ _ (hω k) _ (NNReal.coe_nonneg _))).symm
          · rfl)
      rw [integral_indicator_poissonPDMPJump_eq ρ₀ hμ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ hf_meas
        hf_bound k, hrew, integral_indicator_poissonPDMPJumpTime_le_eq ρ₀ hμ ν hS hΦ_meas hψ_meas
        hρ₀ hΦ hψ hhS_meas (fun x _ ↦ hhS_bound x) ht k, intervalIntegral.integral_of_le ht]
    simp_rw [hstep, tsum_mul_left]
    rw [← MeasureTheory.integral_tsum (fun k ↦ (hφ_meas k).aestronglyMeasurable) hφ_tsum_ne_top,
      intervalIntegral.integral_of_le ht]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [tsum_integral_jumpInterval_eq ρ₀ μ ν hΦ_meas hψ_meas hhS_meas hhS_bound hs.1.le]
    exact integral_congr_ae (hae_X.mono fun ω hω ↦ hhS_eq _ (hω s hs.1.le))
  have hpath : ∫ ω, (f (poissonPDMPTrajectory Φ ψ t ω) - f (poissonPDMPTrajectory Φ ψ 0 ω)) ∂P =
      ∫ ω, ((∫ s in (0 : ℝ)..t, Df (poissonPDMPTrajectory Φ ψ s ω)) +
        Sfin (poissonPDMPCount ω t) ω) ∂P := integral_congr_ae ((hae_clock.and hae_Y).mono
    fun ω ⟨⟨hmono, htend⟩, hY⟩ ↦ poissonPDMPTrajectory_pathwise_decomp hmono htend hΦ0 hY hderiv
      hint_flow ht)
  rw [integral_sub (hint_f t ht) (hint_f 0 le_rfl), integral_add hdrift_int hjump_int, hdrift_swap,
    hjump_eval] at hpath
  have hint_drift_s : IntervalIntegrable (fun s ↦ ∫ ω, Df (poissonPDMPTrajectory Φ ψ s ω) ∂P)
      volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hDf_prod_int.integral_prod_left
  have hint_jump_s : IntervalIntegrable (fun s ↦ μ * ∫ ω, (∫ m,
      (f (ψ (poissonPDMPTrajectory Φ ψ s ω) m) - f (poissonPDMPTrajectory Φ ψ s ω)) ∂ν) ∂P)
      volume 0 t := by
    have hInt : IntegrableOn (fun s ↦ μ * ∫ ω, hS_fn (poissonPDMPTrajectory Φ ψ s ω) ∂P)
        (Ioc 0 t) volume :=
      Integrable.of_bound ((hhS_meas.comp (measurable_poissonPDMPTrajectory_uncurry hΦ_meas
        hψ_meas)).stronglyMeasurable.integral_prod_right' (ν := P) |>.const_mul
        μ).aestronglyMeasurable (μ * (2 * max Mf 0)) (ae_of_all _ fun s ↦ by
          rw [norm_mul, Real.norm_of_nonneg hμ.le]
          exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <|
            (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun ω ↦ hhS_bound _)).trans_eq (by simp)) hμ.le)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr <| hInt.congr_fun (fun s hs ↦ by
      dsimp only; congr 1; exact integral_congr_ae (hae_X.mono fun ω hω ↦ hhS_eq _ (hω s hs.1.le)))
      measurableSet_Ioc
  rw [intervalIntegral.integral_add hint_drift_s hint_jump_s, intervalIntegral.integral_const_mul]
  linarith

/-- **Pure-Jump Specialization of Dynkin's Integral Formula** ($\Phi(s, x) = x$, $Df = 0$):
$$\mathbb{E}[f(X_t)] = \mathbb{E}[f(X_0)] + \mu \int_0^t \mathbb{E}\!\left[\int_M
  \bigl(f(\psi(X_s, m)) - f(X_s)\bigr)\, d\nu(m)\right] ds.$$ -/
theorem integral_poissonPDMPTrajectory_eq_pureJump
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    {f : E → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bound : ∀ x ∈ S, ‖f x‖ ≤ Mf)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, f (poissonPDMPTrajectory (fun _ x ↦ x) ψ t ω) ∂poissonPDMPMeasure ρ₀ μ ν =
      ∫ ω, f (poissonPDMPTrajectory (fun _ x ↦ x) ψ 0 ω) ∂poissonPDMPMeasure ρ₀ μ ν +
        μ * ∫ s in (0 : ℝ)..t, ∫ ω, (∫ m, (f (ψ (poissonPDMPTrajectory (fun _ x ↦ x) ψ s ω) m) -
          f (poissonPDMPTrajectory (fun _ x ↦ x) ψ s ω)) ∂ν) ∂poissonPDMPMeasure ρ₀ μ ν := by
  have h := integral_poissonPDMPTrajectory_eq ρ₀ hμ ν hS (Φ := fun _ x ↦ x) (Df := fun _ ↦ 0)
    measurable_snd hψ_meas hρ₀ (fun x hx _ _ ↦ hx) hψ (fun _ _ ↦ rfl) hf_meas measurable_const
    hf_bound (MDf := 0) (fun _ _ ↦ by simp) (fun x _ s _ ↦ hasDerivWithinAt_const s (Ici 0) (f x))
    ht
  simpa [intervalIntegral.integral_const_mul] using h

end CompensatorAndDynkin

section ContinuityAndDiffEq

variable {E : Type u} {M : Type v} [MeasurableSpace E] [MeasurableSpace M]

/-- Almost-sure right continuity at $t = 0$ of the PDMP trajectory when the deterministic flow
$s \mapsto \Phi(s, x)$ is continuous on $[0, \infty)$ for all $x \in S$. -/
theorem ae_continuousWithinAt_poissonPDMPTrajectory_zero [TopologicalSpace E]
    (ρ₀ : Measure E) (μ : ℝ) (ν : Measure M) [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    (hΦ_cont : ∀ x ∈ S, ContinuousOn (fun s ↦ Φ s x) (Ici 0)) :
    ∀ᵐ ω ∂poissonPDMPMeasure ρ₀ μ ν,
      ContinuousWithinAt (fun s ↦ poissonPDMPTrajectory Φ ψ s ω) (Ici 0) 0 := by
  filter_upwards [ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ ν,
    ae_poissonPDMPPostJump_mem ρ₀ μ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ] with ω ⟨hmono, htend⟩ hY
  have hT1 : 0 < poissonPDMPJumpTime ω 1 := by
    simpa [poissonPDMPJumpTime_zero] using hmono Nat.zero_lt_one
  have hev : (fun s ↦ poissonPDMPTrajectory Φ ψ s ω) =ᶠ[𝓝[Ici (0 : ℝ)] 0]
      (fun s ↦ Φ s (poissonPDMPPostJump Φ ψ ω 0)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hT1)] with s hs0 hs1
    simpa [poissonPDMPJumpTime_zero] using poissonPDMPTrajectory_of_mem_Ico Φ ψ htend
      (by simpa [poissonPDMPJumpTime_zero] using hs0) hs1
  have h0 : poissonPDMPTrajectory Φ ψ 0 ω = Φ 0 (poissonPDMPPostJump Φ ψ ω 0) := by
    simpa [poissonPDMPJumpTime_zero] using
      poissonPDMPTrajectory_of_mem_Ico Φ ψ htend (by simp) hT1
  exact (hΦ_cont _ (hY 0) 0 self_mem_Ici).congr_of_eventuallyEq hev h0

/-- Almost-sure continuity at any fixed $t > 0$ of the PDMP trajectory when $\mu > 0$ and the
deterministic flow $s \mapsto \Phi(s, x)$ is continuous on $[0, \infty)$ for all $x \in S$. -/
theorem ae_continuousAt_poissonPDMPTrajectory [TopologicalSpace E]
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    (hΦ_cont : ∀ x ∈ S, ContinuousOn (fun s ↦ Φ s x) (Ici 0)) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂poissonPDMPMeasure ρ₀ μ ν, ContinuousAt (fun s ↦ poissonPDMPTrajectory Φ ψ s ω) t := by
  filter_upwards [ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ ν,
    ae_poissonPDMPJumpTime_ne ρ₀ hμ ν ht,
    ae_poissonPDMPPostJump_mem ρ₀ μ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ] with ω ⟨_, htend⟩ hne hY
  set k := poissonPDMPCount ω t; have hspec := poissonPDMPCount_spec htend ht.le
  have hlt1 : poissonPDMPJumpTime ω k < t := lt_of_le_of_ne hspec.1 (hne k)
  have hev : (fun s ↦ poissonPDMPTrajectory Φ ψ s ω) =ᶠ[𝓝 t]
      (fun s ↦ Φ (s - poissonPDMPJumpTime ω k) (poissonPDMPPostJump Φ ψ ω k)) := by
    filter_upwards [Ioo_mem_nhds hlt1 hspec.2] with s hs
    exact poissonPDMPTrajectory_of_mem_Ico Φ ψ htend hs.1.le hs.2
  have hcont_at : ContinuousAt (fun u ↦ Φ u (poissonPDMPPostJump Φ ψ ω k))
      (t - poissonPDMPJumpTime ω k) :=
    (hΦ_cont _ (hY k)).continuousAt (Ici_mem_nhds (sub_pos.mpr hlt1))
  exact (hcont_at.comp (g := fun u ↦ Φ u (poissonPDMPPostJump Φ ψ ω k))
    (f := fun s ↦ s - poissonPDMPJumpTime ω k)
    (continuous_sub_right (poissonPDMPJumpTime ω k)).continuousAt).congr hev.symm

/-- Continuity on $[0, \infty)$ of $t \mapsto \mathbb{E}[g(X_t)]$ for any measurable observable
$g \colon E \to \mathbb{R}$ that is bounded and continuous on $S$. -/
theorem continuousOn_integral_poissonPDMPTrajectory_of_continuousOn [TopologicalSpace E]
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    (hΦ_cont : ∀ x ∈ S, ContinuousOn (fun s ↦ Φ s x) (Ici 0))
    {g : E → ℝ} (hg_meas : Measurable g) {Mg : ℝ} (hg_bound : ∀ x ∈ S, ‖g x‖ ≤ Mg)
    (hg_cont : ContinuousOn g S) :
    ContinuousOn (fun t ↦ ∫ ω, g (poissonPDMPTrajectory Φ ψ t ω) ∂poissonPDMPMeasure ρ₀ μ ν)
      (Ici 0) := by
  intro t ht
  have hae_X := ae_poissonPDMPTrajectory_mem ρ₀ μ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ max Mg 0)
    (Eventually.of_forall fun s ↦ (hg_meas.comp (measurable_poissonPDMPTrajectory hΦ_meas
      hψ_meas s)).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun s hs ↦ hae_X.mono fun ω hω ↦
      (hg_bound _ (hω s hs)).trans (le_max_left Mg 0)) (integrable_const _) ?_
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · filter_upwards [ae_continuousWithinAt_poissonPDMPTrajectory_zero ρ₀ μ ν hS hΦ_meas hψ_meas
      hρ₀ hΦ hψ hΦ_cont, hae_X] with ω hcont hω
    exact (hg_cont _ (hω 0 le_rfl)).comp (f := fun s ↦ poissonPDMPTrajectory Φ ψ s ω) hcont
      fun s hs ↦ hω s hs
  · filter_upwards [ae_continuousAt_poissonPDMPTrajectory ρ₀ hμ ν hS hΦ_meas hψ_meas
      hρ₀ hΦ hψ hΦ_cont ht_pos, hae_X] with ω hcont hω
    exact (hg_cont _ (hω t ht_pos.le)).comp (f := fun s ↦ poissonPDMPTrajectory Φ ψ s ω)
      hcont.continuousWithinAt fun s hs ↦ hω s hs

/-- Continuity on $[0, \infty)$ of $t \mapsto \mathbb{E}[f(X_t)]$ for a bounded measurable
continuous observable $f$ on $S$. -/
theorem continuousOn_integral_poissonPDMPTrajectory [TopologicalSpace E]
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    (hΦ_cont : ∀ x ∈ S, ContinuousOn (fun s ↦ Φ s x) (Ici 0))
    {f : E → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bound : ∀ x ∈ S, ‖f x‖ ≤ Mf)
    (hf_cont : ContinuousOn f S) :
    ContinuousOn (fun t ↦ ∫ ω, f (poissonPDMPTrajectory Φ ψ t ω) ∂poissonPDMPMeasure ρ₀ μ ν)
      (Ici 0) :=
  continuousOn_integral_poissonPDMPTrajectory_of_continuousOn ρ₀ hμ ν hS hΦ_meas hψ_meas hρ₀
    hΦ hψ hΦ_cont hf_meas hf_bound hf_cont

/-- Pure-jump continuity on $[0, \infty)$ of $t \mapsto \mathbb{E}[g(X_t)]$ requiring **no**
topology on the state space $E$. -/
theorem continuousOn_integral_poissonPDMPTrajectory_pureJump
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    {g : E → ℝ} (hg_meas : Measurable g) {Mg : ℝ} (hg_bound : ∀ x ∈ S, ‖g x‖ ≤ Mg) :
    ContinuousOn (fun t ↦ ∫ ω, g (poissonPDMPTrajectory (fun _ x ↦ x) ψ t ω)
      ∂poissonPDMPMeasure ρ₀ μ ν) (Ici 0) := by
  intro t ht
  have hae_X := ae_poissonPDMPTrajectory_mem ρ₀ μ ν hS (Φ := fun _ x ↦ x) measurable_snd hψ_meas
    hρ₀ (fun x hx _ _ ↦ hx) hψ
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ max Mg 0)
    (Eventually.of_forall fun s ↦ (hg_meas.comp (measurable_poissonPDMPTrajectory measurable_snd
      hψ_meas s)).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun s hs ↦ hae_X.mono fun ω hω ↦
      (hg_bound _ (hω s hs)).trans (le_max_left Mg 0)) (integrable_const _) ?_
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · filter_upwards [ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ ν] with ω ⟨hmono, htend⟩
    have hT1 : 0 < poissonPDMPJumpTime ω 1 := by
      simpa [poissonPDMPJumpTime_zero] using hmono Nat.zero_lt_one
    have hev : (fun s ↦ g (poissonPDMPTrajectory (fun _ x ↦ x) ψ s ω)) =ᶠ[𝓝[Ici (0 : ℝ)] 0]
        fun _ ↦ g (poissonPDMPTrajectory (fun _ x ↦ x) ψ 0 ω) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hT1)] with s hs0 hs1
      rw [poissonPDMPTrajectory_of_mem_Ico _ ψ htend (by simpa [poissonPDMPJumpTime_zero] using hs0)
        hs1, poissonPDMPTrajectory_of_mem_Ico _ ψ htend (by simp) hT1]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  · filter_upwards [ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ ν,
      ae_poissonPDMPJumpTime_ne ρ₀ hμ ν ht_pos] with ω ⟨_, htend⟩ hne
    set k := poissonPDMPCount ω t; have hspec := poissonPDMPCount_spec htend ht_pos.le
    have hlt1 : poissonPDMPJumpTime ω k < t := lt_of_le_of_ne hspec.1 (hne k)
    have hev : (fun s ↦ g (poissonPDMPTrajectory (fun _ x ↦ x) ψ s ω)) =ᶠ[𝓝 t]
        fun _ ↦ g (poissonPDMPTrajectory (fun _ x ↦ x) ψ t ω) := by
      filter_upwards [Ioo_mem_nhds hlt1 hspec.2] with s hs
      rw [poissonPDMPTrajectory_of_mem_Ico _ ψ htend hs.1.le hs.2,
        poissonPDMPTrajectory_of_mem_Ico _ ψ htend hspec.1 hspec.2]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

private lemma continuousOn_jumpGen_expectation [TopologicalSpace E]
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    (hΦ_cont : ∀ x ∈ S, ContinuousOn (fun s ↦ Φ s x) (Ici 0))
    (hψ_cont : ∀ᵐ m ∂ν, ContinuousOn (fun x ↦ ψ x m) S)
    {f : E → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bound : ∀ x ∈ S, ‖f x‖ ≤ Mf)
    (hf_cont : ContinuousOn f S) :
    ContinuousOn (fun t ↦ ∫ ω, (∫ m, (f (ψ (poissonPDMPTrajectory Φ ψ t ω) m) -
      f (poissonPDMPTrajectory Φ ψ t ω)) ∂ν) ∂poissonPDMPMeasure ρ₀ μ ν) (Ici 0) := by
  let P := poissonPDMPMeasure ρ₀ μ ν
  obtain ⟨hhS_meas, hhS_eq, hhS_bound⟩ := jumpGen_indicator_props ν hS hψ_meas hψ hf_meas hf_bound
  let hS_fn : E → ℝ := fun x ↦ ∫ m, (S.indicator f (ψ x m) - S.indicator f x) ∂ν
  have hae_X := ae_poissonPDMPTrajectory_mem ρ₀ μ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ
  refine ContinuousOn.congr (f := fun t ↦ ∫ ω, hS_fn (poissonPDMPTrajectory Φ ψ t ω) ∂P)
    (fun t ht ↦ ?_) (fun t ht ↦ integral_congr_ae (hae_X.mono fun ω hω ↦ (hhS_eq _ (hω t ht)).symm))
  rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]; intro u hu
  have hu_tend : Tendsto u atTop (𝓝 t) := (tendsto_nhdsWithin_iff.mp hu).1
  have hu_mem : ∀ᶠ n in atTop, 0 ≤ u n := (tendsto_nhdsWithin_iff.mp hu).2
  have hae_cont_X : ∀ᵐ ω ∂P, Tendsto (fun n ↦ poissonPDMPTrajectory Φ ψ (u n) ω) atTop
      (𝓝 (poissonPDMPTrajectory Φ ψ t ω)) := by
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · exact (ae_continuousWithinAt_poissonPDMPTrajectory_zero ρ₀ μ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ
        hΦ_cont).mono fun ω h ↦ h.tendsto.comp hu
    · exact (ae_continuousAt_poissonPDMPTrajectory ρ₀ hμ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ hΦ_cont
        ht_pos).mono fun ω h ↦ h.tendsto.comp hu_tend
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * max Mf 0)
    (fun n ↦ (hhS_meas.comp (measurable_poissonPDMPTrajectory hΦ_meas hψ_meas
      (u n))).aestronglyMeasurable) (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ hhS_bound _)
    ?_
  filter_upwards [hae_X, hae_cont_X] with ω hω hcont_ω
  have hXt_mem : poissonPDMPTrajectory Φ ψ t ω ∈ S := hω t ht
  have hX_ev : ∀ᶠ n in atTop, poissonPDMPTrajectory Φ ψ (u n) ω ∈ S :=
    hu_mem.mono fun n hn ↦ hω (u n) hn
  have hX_within : Tendsto (fun n ↦ poissonPDMPTrajectory Φ ψ (u n) ω) atTop
      (𝓝[S] (poissonPDMPTrajectory Φ ψ t ω)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont_ω hX_ev
  have hm_all : ∀ᵐ m ∂ν, (∀ n, 0 ≤ u n → ψ (poissonPDMPTrajectory Φ ψ (u n) ω) m ∈ S) ∧
      ψ (poissonPDMPTrajectory Φ ψ t ω) m ∈ S ∧ ContinuousOn (fun x ↦ ψ x m) S :=
    (ae_all_iff.mpr fun n ↦ by
      by_cases hn : 0 ≤ u n
      · exact (hψ _ (hω (u n) hn)).mono fun m hm _ ↦ hm
      · exact ae_of_all _ fun _ h ↦ (hn h).elim).and ((hψ _ hXt_mem).and hψ_cont)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * max Mf 0)
    (fun n ↦ (((hf_meas.indicator hS).comp (hψ_meas.comp (measurable_const.prodMk
      measurable_id))).sub measurable_const).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun m ↦ (norm_sub_le _ _).trans (by
      linarith [norm_indicator_le_max hf_bound (ψ (poissonPDMPTrajectory Φ ψ (u n) ω) m),
        norm_indicator_le_max hf_bound (poissonPDMPTrajectory Φ ψ (u n) ω)])) ?_
  filter_upwards [hm_all] with m ⟨hψn, hψt, hψm_cont⟩
  have hψ_ev : ∀ᶠ n in atTop, ψ (poissonPDMPTrajectory Φ ψ (u n) ω) m ∈ S :=
    hu_mem.mono fun n hn ↦ hψn n hn
  have hψ_within : Tendsto (fun n ↦ ψ (poissonPDMPTrajectory Φ ψ (u n) ω) m) atTop
      (𝓝[S] (ψ (poissonPDMPTrajectory Φ ψ t ω) m)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hψm_cont _ hXt_mem).tendsto.comp hX_within) hψ_ev
  have h1 : Tendsto (fun n ↦ S.indicator f (ψ (poissonPDMPTrajectory Φ ψ (u n) ω) m)) atTop
      (𝓝 (S.indicator f (ψ (poissonPDMPTrajectory Φ ψ t ω) m))) := by
    rw [indicator_of_mem hψt]
    exact ((hf_cont _ hψt).tendsto.comp hψ_within).congr'
      (hψ_ev.mono fun n hn ↦ (indicator_of_mem hn f).symm)
  have h2 : Tendsto (fun n ↦ S.indicator f (poissonPDMPTrajectory Φ ψ (u n) ω)) atTop
      (𝓝 (S.indicator f (poissonPDMPTrajectory Φ ψ t ω))) := by
    rw [indicator_of_mem hXt_mem]
    exact ((hf_cont _ hXt_mem).tendsto.comp hX_within).congr'
      (hX_ev.mono fun n hn ↦ (indicator_of_mem hn f).symm)
  exact h1.sub h2

private lemma hasDerivWithinAt_of_integral_eq_continuousOn {F G : ℝ → ℝ}
    (hEq : ∀ s : ℝ, 0 ≤ s → F s = F 0 + ∫ u in (0 : ℝ)..s, G u)
    (hG_cont : ContinuousOn G (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt F (G t) (Ici 0) t := by
  have hint : IntervalIntegrable G volume 0 t :=
    (hG_cont.mono fun u (hu : u ∈ Icc (0 : ℝ) t) ↦ hu.1).intervalIntegrable_of_Icc ht
  have hbase : HasDerivWithinAt (fun s ↦ F 0 + ∫ u in (0 : ℝ)..s, G u) (G t) (Ici 0) t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hmeas : StronglyMeasurableAtFilter G (𝓝[>] (0 : ℝ)) volume :=
        (hG_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas
        ((hG_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self)).const_add (F 0)
    · have hmeas := (hG_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter (μ := volume)
        isOpen_Ioi t ht_pos
      exact ((intervalIntegral.integral_hasDerivAt_right hint hmeas
        (hG_cont.continuousAt (Ici_mem_nhds ht_pos))).const_add (F 0)).hasDerivWithinAt
  exact hbase.congr (fun s hs ↦ hEq s hs) (hEq t ht)

/-- **Dynkin's Differential Equation** on $[0, \infty)$ for constant-rate Poisson-driven PDMPs:
$$\frac{d}{dt}\mathbb{E}[f(X_t)] = \mathbb{E}[Df(X_t)] + \mu\,\mathbb{E}\!\left[\int_M
  \bigl(f(\psi(X_t, m)) - f(X_t)\bigr)\, d\nu(m)\right]$$
for every $t \ge 0$. -/
theorem hasDerivWithinAt_integral_poissonPDMPTrajectory [TopologicalSpace E]
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    (hΦ0 : ∀ x ∈ S, Φ 0 x = x)
    (hΦ_cont : ∀ x ∈ S, ContinuousOn (fun s ↦ Φ s x) (Ici 0))
    (hψ_cont : ∀ᵐ m ∂ν, ContinuousOn (fun x ↦ ψ x m) S)
    {f Df : E → ℝ} (hf_meas : Measurable f) (hDf_meas : Measurable Df)
    {Mf MDf : ℝ} (hf_bound : ∀ x ∈ S, ‖f x‖ ≤ Mf) (hDf_bound : ∀ x ∈ S, ‖Df x‖ ≤ MDf)
    (hf_cont : ContinuousOn f S) (hDf_cont : ContinuousOn Df S)
    (hderiv : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ f (Φ u x)) (Df (Φ s x)) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ ω, f (poissonPDMPTrajectory Φ ψ s ω) ∂poissonPDMPMeasure ρ₀ μ ν)
      ((∫ ω, Df (poissonPDMPTrajectory Φ ψ t ω) ∂poissonPDMPMeasure ρ₀ μ ν) +
        μ * ∫ ω, (∫ m, (f (ψ (poissonPDMPTrajectory Φ ψ t ω) m) -
          f (poissonPDMPTrajectory Φ ψ t ω)) ∂ν) ∂poissonPDMPMeasure ρ₀ μ ν) (Ici 0) t :=
  hasDerivWithinAt_of_integral_eq_continuousOn
    (fun _ hs ↦ integral_poissonPDMPTrajectory_eq ρ₀ hμ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ hΦ0
      hf_meas hDf_meas hf_bound hDf_bound hderiv hs)
    ((continuousOn_integral_poissonPDMPTrajectory_of_continuousOn ρ₀ hμ ν hS hΦ_meas hψ_meas
      hρ₀ hΦ hψ hΦ_cont hDf_meas hDf_bound hDf_cont).add
      (continuousOn_const.mul (continuousOn_jumpGen_expectation ρ₀ hμ ν hS hΦ_meas hψ_meas
        hρ₀ hΦ hψ hΦ_cont hψ_cont hf_meas hf_bound hf_cont))) ht

/-- **Dynkin's Differential Equation** on $(0, \infty)$ for constant-rate Poisson-driven PDMPs. -/
theorem hasDerivAt_integral_poissonPDMPTrajectory [TopologicalSpace E]
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    (hΦ0 : ∀ x ∈ S, Φ 0 x = x)
    (hΦ_cont : ∀ x ∈ S, ContinuousOn (fun s ↦ Φ s x) (Ici 0))
    (hψ_cont : ∀ᵐ m ∂ν, ContinuousOn (fun x ↦ ψ x m) S)
    {f Df : E → ℝ} (hf_meas : Measurable f) (hDf_meas : Measurable Df)
    {Mf MDf : ℝ} (hf_bound : ∀ x ∈ S, ‖f x‖ ≤ Mf) (hDf_bound : ∀ x ∈ S, ‖Df x‖ ≤ MDf)
    (hf_cont : ContinuousOn f S) (hDf_cont : ContinuousOn Df S)
    (hderiv : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ f (Φ u x)) (Df (Φ s x)) (Ici 0) s)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ ω, f (poissonPDMPTrajectory Φ ψ s ω) ∂poissonPDMPMeasure ρ₀ μ ν)
      ((∫ ω, Df (poissonPDMPTrajectory Φ ψ t ω) ∂poissonPDMPMeasure ρ₀ μ ν) +
        μ * ∫ ω, (∫ m, (f (ψ (poissonPDMPTrajectory Φ ψ t ω) m) -
          f (poissonPDMPTrajectory Φ ψ t ω)) ∂ν) ∂poissonPDMPMeasure ρ₀ μ ν) t :=
  (hasDerivWithinAt_integral_poissonPDMPTrajectory ρ₀ hμ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ hΦ0
    hΦ_cont hψ_cont hf_meas hDf_meas hf_bound hDf_bound hf_cont hDf_cont hderiv ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- **Pure-Jump Dynkin Differential Equation** on $[0, \infty)$ ($\Phi(s, x) = x$), requiring
**no** topology on $E$ and no continuity assumptions on $\psi$ or $f$. -/
theorem hasDerivWithinAt_integral_poissonPDMPTrajectory_pureJump
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    {f : E → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bound : ∀ x ∈ S, ‖f x‖ ≤ Mf)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ ∫ ω, f (poissonPDMPTrajectory (fun _ x ↦ x) ψ s ω) ∂poissonPDMPMeasure ρ₀ μ ν)
      (μ * ∫ ω, (∫ m, (f (ψ (poissonPDMPTrajectory (fun _ x ↦ x) ψ t ω) m) -
        f (poissonPDMPTrajectory (fun _ x ↦ x) ψ t ω)) ∂ν) ∂poissonPDMPMeasure ρ₀ μ ν)
      (Ici 0) t := by
  obtain ⟨hhS_meas, hhS_eq, hhS_bound⟩ := jumpGen_indicator_props ν hS hψ_meas hψ hf_meas hf_bound
  have hae_X := ae_poissonPDMPTrajectory_mem ρ₀ μ ν hS (Φ := fun _ x ↦ x) measurable_snd hψ_meas
    hρ₀ (fun x hx _ _ ↦ hx) hψ
  refine hasDerivWithinAt_of_integral_eq_continuousOn (fun s hs ↦ by
      dsimp only [Pi.mul_apply]
      rw [integral_poissonPDMPTrajectory_eq_pureJump ρ₀ hμ ν hS hψ_meas hρ₀ hψ hf_meas hf_bound hs,
        intervalIntegral.integral_const_mul])
    (continuousOn_const.mul <| (continuousOn_integral_poissonPDMPTrajectory_pureJump ρ₀ hμ ν hS
      hψ_meas hρ₀ hψ hhS_meas (fun x _ ↦ hhS_bound x)).congr fun s hs ↦
        integral_congr_ae (hae_X.mono fun ω hω ↦ (hhS_eq _ (hω s hs)).symm)) ht

/-- **Pure-Jump Dynkin Differential Equation** on $(0, \infty)$ ($\Phi(s, x) = x$), requiring
**no** topology on $E$. -/
theorem hasDerivAt_integral_poissonPDMPTrajectory_pureJump
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {ψ : E → M → E} {S : Set E} (hS : MeasurableSet S)
    (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S) (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S)
    {f : E → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bound : ∀ x ∈ S, ‖f x‖ ≤ Mf)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ ∫ ω, f (poissonPDMPTrajectory (fun _ x ↦ x) ψ s ω) ∂poissonPDMPMeasure ρ₀ μ ν)
      (μ * ∫ ω, (∫ m, (f (ψ (poissonPDMPTrajectory (fun _ x ↦ x) ψ t ω) m) -
        f (poissonPDMPTrajectory (fun _ x ↦ x) ψ t ω)) ∂ν) ∂poissonPDMPMeasure ρ₀ μ ν) t :=
  (hasDerivWithinAt_integral_poissonPDMPTrajectory_pureJump ρ₀ hμ ν hS hψ_meas hρ₀ hψ hf_meas
    hf_bound ht.le).hasDerivAt (Ici_mem_nhds ht)

end ContinuityAndDiffEq

section WorkedExamples

private lemma integral_poissonPDMPTrajectory_zero_dirac {Φ : ℝ → ℝ → ℝ} {ψ : ℝ → Unit → ℝ}
    {x₀ μ : ℝ} (hΦ0 : Φ 0 x₀ = x₀) :
    ∫ ω, poissonPDMPTrajectory Φ ψ 0 ω ∂poissonPDMPMeasure (Measure.dirac x₀) μ (Measure.dirac ())
      = x₀ := by
  let P := poissonPDMPMeasure (Measure.dirac x₀) μ (Measure.dirac ())
  have hmp := measurePreserving_fst_poissonPDMPMeasure (Measure.dirac x₀) μ (Measure.dirac ())
  have hx₀ : ∀ᵐ ω ∂P, ω.1 = x₀ :=
    hmp.quasiMeasurePreserving.ae (by rw [ae_dirac_iff (measurableSet_singleton x₀)])
  have h1 : ∫ ω, poissonPDMPTrajectory Φ ψ 0 ω ∂P = ∫ ω, (id : ℝ → ℝ) ω.1 ∂P :=
    integral_congr_ae (((ae_strictMono_and_tendsto_poissonPDMPJumpTime (Measure.dirac x₀) μ
      (Measure.dirac ())).and hx₀).mono fun ω ⟨⟨hm, htend⟩, hω⟩ ↦
        poissonPDMPTrajectory_zero hm htend (by rw [hω, hΦ0]))
  rw [h1, ← integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable,
    hmp.map_eq, integral_dirac, id]

private lemma eq_of_hasDerivWithinAt_linear {u : ℝ → ℝ} {c d : ℝ}
    (hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (-c * (u s - d)) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) : u t - d = Real.exp (-c * t) * (u 0 - d) := by
  let w : ℝ → ℝ := fun s ↦ Real.exp (c * s) * (u s - d)
  have hw_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt w 0 (Ici 0) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * s) * c) (Ici 0) s :=
      ((by simpa using (hasDerivAt_id s).const_mul c :
        HasDerivAt (fun r ↦ c * r) c s).exp).hasDerivWithinAt
    convert hexp.mul ((hderiv s hs).sub_const d) using 1; ring
  have hw_const : w t = w 0 := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hw_deriv s hs).differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hw_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]; simp)
    ht self_mem_Ici
  have hmul : Real.exp (c * t) * (u t - d) = u 0 - d := hw_const.trans (by simp [w])
  calc u t - d = Real.exp (-c * t) * (Real.exp (c * t) * (u t - d)) := by
        rw [← mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (-c * t) * (u 0 - d) := by rw [hmul]

/-- **Closed-Form Worked Example 1 (Pure-Jump Reset to $1$)**: starting from $X_0 = 0$ with
trivial flow $\Phi(s, x) = x$ and constant jump map $\psi(x, ()) = 1$ at rate $\mu > 0$,
$$\mathbb{E}[X_t] = 1 - e^{-\mu t} \quad \text{for all } t \ge 0.$$ -/
theorem integral_poissonPDMPTrajectory_reset_to_one {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, poissonPDMPTrajectory (fun _ x ↦ x) (fun _ (_ : Unit) ↦ (1 : ℝ)) t ω
        ∂poissonPDMPMeasure (Measure.dirac (0 : ℝ)) μ (Measure.dirac ()) =
      1 - Real.exp (-μ * t) := by
  let P := poissonPDMPMeasure (Measure.dirac (0 : ℝ)) μ (Measure.dirac ())
  let u : ℝ → ℝ := fun s ↦
    ∫ ω, poissonPDMPTrajectory (fun _ x ↦ x) (fun _ (_ : Unit) ↦ (1 : ℝ)) s ω ∂P
  have hu0 : u 0 = 0 := integral_poissonPDMPTrajectory_zero_dirac rfl
  have hS : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  have hρ₀ : ∀ᵐ x₀ ∂Measure.dirac (0 : ℝ), x₀ ∈ Icc (0 : ℝ) 1 := by
    rw [ae_dirac_iff (p := fun x : ℝ ↦ x ∈ Icc (0 : ℝ) 1) hS]; exact ⟨le_rfl, zero_le_one⟩
  have hψ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ᵐ (_ : Unit) ∂Measure.dirac (), (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    fun _ _ ↦ ae_of_all _ fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hf_bound : ∀ x ∈ Icc (0 : ℝ) 1, ‖(id x : ℝ)‖ ≤ 1 := fun x hx ↦ by
    rw [id, Real.norm_of_nonneg hx.1]; exact hx.2
  have hu_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (-μ * (u s - 1)) (Ici 0) s := fun s hs ↦ by
    have hd := hasDerivWithinAt_integral_poissonPDMPTrajectory_pureJump
      (Measure.dirac (0 : ℝ)) hμ (Measure.dirac ()) hS measurable_const hρ₀ hψ
      measurable_id hf_bound hs
    have hae_X := ae_poissonPDMPTrajectory_mem (Measure.dirac (0 : ℝ)) μ (Measure.dirac ()) hS
      (Φ := fun _ x ↦ x) measurable_snd measurable_const hρ₀ (fun x hx _ _ ↦ hx) hψ
    have hint_u : Integrable (fun ω ↦ poissonPDMPTrajectory (fun _ x ↦ x)
        (fun _ (_ : Unit) ↦ (1 : ℝ)) s ω) P := Integrable.of_bound
      (measurable_poissonPDMPTrajectory measurable_snd measurable_const s).aestronglyMeasurable 1
      (hae_X.mono fun ω hω ↦ hf_bound _ (hω s hs))
    have hval : ∫ ω, (∫ _m : Unit, ((1 : ℝ) - poissonPDMPTrajectory (fun _ x ↦ x)
        (fun _ (_ : Unit) ↦ (1 : ℝ)) s ω) ∂Measure.dirac ()) ∂P = 1 - u s := by
      simp_rw [integral_dirac]
      rw [integral_sub (integrable_const _) hint_u, integral_const, probReal_univ, one_smul]
    dsimp only [id] at hd; rw [hval, show μ * (1 - u s) = -μ * (u s - 1) by ring] at hd; exact hd
  have h := eq_of_hasDerivWithinAt_linear hu_deriv ht; rw [hu0] at h; linarith

/-- **Closed-Form Worked Example 2 (Exponential Decay with Poisson Reset to $0$)**: starting from
$X_0 = 1$ with linear drift flow $\Phi(s, x) = e^{-\alpha s} x$ ($\alpha > 0$) and constant reset
$\psi(x, ()) = 0$ at rate $\mu > 0$,
$$\mathbb{E}[X_t] = e^{-(\alpha + \mu) t} \quad \text{for all } t \ge 0.$$ -/
theorem integral_poissonPDMPTrajectory_linearDrift_reset_zero
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, poissonPDMPTrajectory (fun s x ↦ Real.exp (-α * s) * x) (fun _ (_ : Unit) ↦ (0 : ℝ)) t ω
        ∂poissonPDMPMeasure (Measure.dirac (1 : ℝ)) μ (Measure.dirac ()) =
      Real.exp (-(α + μ) * t) := by
  let Φ : ℝ → ℝ → ℝ := fun s x ↦ Real.exp (-α * s) * x; let ψ : ℝ → Unit → ℝ := fun _ _ ↦ 0
  let P := poissonPDMPMeasure (Measure.dirac (1 : ℝ)) μ (Measure.dirac ())
  let u : ℝ → ℝ := fun s ↦ ∫ ω, poissonPDMPTrajectory Φ ψ s ω ∂P
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul measurable_snd
  have hu0 : u 0 = 1 := integral_poissonPDMPTrajectory_zero_dirac (by simp [Φ])
  have hS : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  have hρ₀ : ∀ᵐ x₀ ∂Measure.dirac (1 : ℝ), x₀ ∈ Icc (0 : ℝ) 1 := by
    rw [ae_dirac_iff (p := fun x : ℝ ↦ x ∈ Icc (0 : ℝ) 1) hS]; exact ⟨zero_le_one, le_rfl⟩
  have hΦ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ Icc (0 : ℝ) 1 := fun x hx s hs ↦
    ⟨mul_nonneg (Real.exp_pos _).le hx.1, by
      have hexp : Real.exp (-α * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [hx.1, hx.2, Real.exp_pos (-α * s)]⟩
  have hψ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ᵐ (_ : Unit) ∂Measure.dirac (), (0 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    fun _ _ ↦ ae_of_all _ fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hΦ_cont : ∀ x ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s ↦ Φ s x) (Ici 0) := fun x _ ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).continuousOn
  have hf_bound : ∀ x ∈ Icc (0 : ℝ) 1, ‖(id x : ℝ)‖ ≤ 1 := fun x hx ↦ by
    rw [id, Real.norm_of_nonneg hx.1]; exact hx.2
  have hDf_bound : ∀ x ∈ Icc (0 : ℝ) 1, ‖-α * x‖ ≤ α := fun x hx ↦ by
    rw [norm_mul, norm_neg, Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hx.1]; nlinarith [hx.2]
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun r ↦ id (Φ r x)) (-α * Φ s x) (Ici 0) s := fun x _ s _ ↦ by
    have h2 : HasDerivAt (fun r ↦ Real.exp (-α * r) * x) (Real.exp (-α * s) * (-α) * x) s :=
      ((by simpa using (hasDerivAt_id s).const_mul (-α) :
        HasDerivAt (fun r ↦ -α * r) (-α) s).exp).mul_const x
    rw [show Real.exp (-α * s) * (-α) * x = -α * Φ s x by simp only [Φ]; ring] at h2
    exact h2.hasDerivWithinAt
  have hu_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (-(α + μ) * (u s - 0)) (Ici 0) s :=
    fun s hs ↦ by
      have hd := hasDerivWithinAt_integral_poissonPDMPTrajectory (Measure.dirac (1 : ℝ)) hμ
        (Measure.dirac ()) hS hΦ_meas measurable_const hρ₀ hΦ hψ (fun x _ ↦ by simp [Φ]) hΦ_cont
        (ae_of_all _ fun _ ↦ continuousOn_const) (f := id) (Df := fun x ↦ -α * x) measurable_id
        (measurable_const.mul measurable_id) hf_bound hDf_bound continuousOn_id
        (continuous_const.mul continuous_id).continuousOn hderiv hs
      have hval1 : ∫ ω, (-α * poissonPDMPTrajectory Φ ψ s ω) ∂P = -α * u s :=
        integral_const_mul (-α) _
      have hval2 : ∫ ω, (∫ _m : Unit, ((0 : ℝ) - poissonPDMPTrajectory Φ ψ s ω) ∂Measure.dirac ())
          ∂P = -u s := by simp_rw [integral_dirac, zero_sub, integral_neg]; rfl
      dsimp only [id] at hd
      rw [hval1, hval2, show -α * u s + μ * -u s = -(α + μ) * (u s - 0) by ring] at hd; exact hd
  have h := eq_of_hasDerivWithinAt_linear hu_deriv ht
  rw [hu0, sub_zero, sub_zero, mul_one] at h; exact h

end WorkedExamples

end ProbabilityTheory

end
