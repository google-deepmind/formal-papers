module

public import PaperLib.Dynamics.InfiniteDimensional.RandomDynamicalSystem
public import PaperLib.Probability.BrownianMotion.TwoSidedWiener.OrnsteinUhlenbeck
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Probability.BrownianMotion.TwoSidedWiener.Ergodic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pathwise Stationary Ornstein–Uhlenbeck Flow Bridges and Pullback Energy Integrals

This module bridges the canonical two-sided Wiener and Ornstein–Uhlenbeck library
(`PaperLib.Probability.BrownianMotion.TwoSidedWiener`) to infinite-dimensional random dynamical
systems (`PaperLib.Dynamics.InfiniteDimensional.RandomDynamicalSystem`) and establishes the
differentiable Langevin identity and pullback energy integrals under standard Lean axioms:

1. **Metric dynamical system bridges**: `Dynamics.Random.IsMeasurableFlow`,
   `MeasureTheory.IsFamilyErgodic`, and `Dynamics.Random.IsMetricDynamicalSystem` instances for
   `PaperLib.ProbabilityTheory.wienerShift` on `PaperLib.ProbabilityTheory.twoSidedWienerMeasure`
   and for `PaperLib.ProbabilityTheory.temperedWienerShift` on
   `PaperLib.ProbabilityTheory.temperedWienerMeasure`, together with forward/backward shift
   cancellation identities.
2. **Langevin differentiability, path measurability, and OU temperedness**: differentiability of
   `s ↦ ouVar (temperedWienerShift s ω) - ω s` with derivative `-ouVar (temperedWienerShift t ω)`,
   the general interval Langevin identity on `[a, b]`, Borel measurability of the trajectory map
   into `C(Set.Icc a b, ℝ)`, and `Dynamics.Random.IsTemperedRVAt`/`IsTemperedRV` for `ouVar`.
3. **Pullback Ornstein–Uhlenbeck energy integral
   (`PaperLib.ProbabilityTheory.ouPullbackIntegral`)**:
   the improper pullback integral
   `∫_{-∞}^0 exp(lam * s - 2 * α * ouVar (θ_s ω) + 2 * α * ∫_s^0 ouVar (θ_r ω) dr) ds`, its
   half-line integrability, nonnegativity and strict positivity, monotone interval-integral
   convergence, Borel measurability, deterministic temperedness, pullback decay against any squared
   tempered observable, and exact/nontrivial evaluations at `0` and `negRampPath`.

## Main declarations

* `PaperLib.ProbabilityTheory.temperedWienerShift_comp_neg`,
  `PaperLib.ProbabilityTheory.temperedWienerShift_neg_comp`,
  `PaperLib.ProbabilityTheory.isMeasurableFlow_wienerShift`,
  `PaperLib.ProbabilityTheory.isFamilyErgodic_wienerShift`,
  `PaperLib.ProbabilityTheory.isMetricDynamicalSystem_wienerShift`,
  `PaperLib.ProbabilityTheory.isMeasurableFlow_temperedWienerShift`,
  `PaperLib.ProbabilityTheory.isFamilyErgodic_temperedWienerShift`,
  `PaperLib.ProbabilityTheory.isMetricDynamicalSystem_temperedWienerShift`.
* `PaperLib.ProbabilityTheory.hasDerivAt_ouVar_sub_eval`,
  `PaperLib.ProbabilityTheory.integral_ouVar_temperedWienerShift`,
  `PaperLib.ProbabilityTheory.measurable_ouVar_traj_Icc`,
  `PaperLib.ProbabilityTheory.isTemperedRVAt_abs_ouVar`,
  `PaperLib.ProbabilityTheory.isTemperedRVAt_ouVar`,
  `PaperLib.ProbabilityTheory.isTemperedRV_ouVar`.
* `PaperLib.ProbabilityTheory.ouPullbackIntegral`,
  `PaperLib.ProbabilityTheory.ouPullbackIntegral_def`,
  `PaperLib.ProbabilityTheory.ouPullbackIntegral_apply`,
  `PaperLib.ProbabilityTheory.integrableOn_ouPullbackIntegrand`,
  `PaperLib.ProbabilityTheory.ouPullbackIntegral_nonneg`,
  `PaperLib.ProbabilityTheory.ouPullbackIntegral_pos`,
  `PaperLib.ProbabilityTheory.tendsto_intervalIntegral_ouPullbackIntegral`,
  `PaperLib.ProbabilityTheory.intervalIntegral_ouPullbackIntegral_le`,
  `PaperLib.ProbabilityTheory.measurable_ouPullbackIntegral`,
  `PaperLib.ProbabilityTheory.isTemperedRVAt_ouPullbackIntegral`,
  `PaperLib.ProbabilityTheory.isTemperedRV_ouPullbackIntegral`,
  `PaperLib.ProbabilityTheory.tendsto_exp_pullback_mul_tempered_sq`,
  `PaperLib.ProbabilityTheory.ouPullbackIntegral_zero`,
  `PaperLib.ProbabilityTheory.ouPullbackIntegral_negRampPath_gt`.

## References

* Anhui Gu, Yangrong Li, Jia Li, *A random attractor for stochastic porous media equations on
  infinite lattices*, arXiv:1409.5938 (2014) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Metric Dynamical System Bridges for `TwoSidedWiener` -/

section WienerMDSBridge

/-- Forward-backward shift cancellation on `TemperedWienerPath`. -/
@[simp]
theorem temperedWienerShift_comp_neg (t : ℝ) (ω : TemperedWienerPath) :
    temperedWienerShift t (temperedWienerShift (-t) ω) = ω := by
  rw [← temperedWienerShift_add, neg_add_cancel, temperedWienerShift_zero]

/-- Backward-forward shift cancellation on `TemperedWienerPath`. -/
@[simp]
theorem temperedWienerShift_neg_comp (t : ℝ) (ω : TemperedWienerPath) :
    temperedWienerShift (-t) (temperedWienerShift t ω) = ω := by
  rw [← temperedWienerShift_add, add_neg_cancel, temperedWienerShift_zero]

/-- The two-sided Wiener shift `wienerShift` is a `Dynamics.Random.IsMeasurableFlow` on
`TwoSidedWienerPath`. -/
theorem isMeasurableFlow_wienerShift : Dynamics.Random.IsMeasurableFlow wienerShift :=
  Dynamics.Random.isMeasurableFlow_iff.mpr
    ⟨measurable_wienerShift_uncurry, wienerShift_zero, wienerShift_add⟩

/-- The two-sided Wiener shift family `{wienerShift t | t ∈ ℝ}` is jointly ergodic for
`twoSidedWienerMeasure`. -/
theorem isFamilyErgodic_wienerShift :
    MeasureTheory.IsFamilyErgodic wienerShift twoSidedWienerMeasure := by
  rw [MeasureTheory.isFamilyErgodic_iff]
  refine ⟨MeasureTheory.isFamilyMeasurePreserving_iff.mpr measurePreserving_wienerShift,
    fun s hs hinv ↦ ?_⟩
  exact (ergodic_wienerShift one_ne_zero).toPreErgodic.measure_self_or_compl_eq_zero
    hs.nullMeasurableSet (hinv 1)

/-- `(wienerShift, twoSidedWienerMeasure)` is an ergodic metric dynamical system on
`TwoSidedWienerPath`. -/
theorem isMetricDynamicalSystem_wienerShift :
    Dynamics.Random.IsMetricDynamicalSystem wienerShift twoSidedWienerMeasure :=
  Dynamics.Random.isMetricDynamicalSystem_of_isFamilyErgodic
    isMeasurableFlow_wienerShift isFamilyErgodic_wienerShift

/-- The tempered Wiener shift `temperedWienerShift` is a `Dynamics.Random.IsMeasurableFlow` on
`TemperedWienerPath`. -/
theorem isMeasurableFlow_temperedWienerShift :
    Dynamics.Random.IsMeasurableFlow temperedWienerShift :=
  Dynamics.Random.isMeasurableFlow_iff.mpr
    ⟨measurable_temperedWienerShift_uncurry, temperedWienerShift_zero, temperedWienerShift_add⟩

/-- The tempered Wiener shift family `{temperedWienerShift t | t ∈ ℝ}` is jointly ergodic for
`temperedWienerMeasure`. -/
theorem isFamilyErgodic_temperedWienerShift :
    MeasureTheory.IsFamilyErgodic temperedWienerShift temperedWienerMeasure := by
  rw [MeasureTheory.isFamilyErgodic_iff]
  refine ⟨MeasureTheory.isFamilyMeasurePreserving_iff.mpr measurePreserving_temperedWienerShift,
    fun s hs hinv ↦ ?_⟩
  exact (ergodic_temperedWienerShift one_ne_zero).toPreErgodic.measure_self_or_compl_eq_zero
    hs.nullMeasurableSet (hinv 1)

/-- `(temperedWienerShift, temperedWienerMeasure)` is an ergodic metric dynamical system on
`TemperedWienerPath`. -/
theorem isMetricDynamicalSystem_temperedWienerShift :
    Dynamics.Random.IsMetricDynamicalSystem temperedWienerShift temperedWienerMeasure :=
  Dynamics.Random.isMetricDynamicalSystem_of_isFamilyErgodic
    isMeasurableFlow_temperedWienerShift isFamilyErgodic_temperedWienerShift

end WienerMDSBridge

/-! ### 2. Langevin Derivative, Path Measurability, and OU Temperedness -/

section StationaryOUBridges

/-- Pathwise Langevin differential equation in subtracted form: for every `ω : TemperedWienerPath`
and `t : ℝ`, `s ↦ ouVar (temperedWienerShift s ω) - ω s` is differentiable at `t` with
derivative `-ouVar (temperedWienerShift t ω)`. -/
theorem hasDerivAt_ouVar_sub_eval (ω : TemperedWienerPath) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ouVar (temperedWienerShift s ω) - ω s)
      (-ouVar (temperedWienerShift t ω)) t := by
  let g : ℝ → ℝ := fun σ ↦ Real.exp σ * ω σ
  have hg_cont : Continuous g := Real.continuous_exp.mul (map_continuous ω)
  let G : ℝ → ℝ := fun s ↦ ∫ σ in Set.Iic s, g σ
  have hG_eq : ∀ s : ℝ, G s = G 0 + ∫ σ in (0 : ℝ)..s, g σ := fun s ↦ by
    have hsub := intervalIntegral.integral_Iic_sub_Iic
      (ω.integrableOn_exp_mul_Iic 0) (ω.integrableOn_exp_mul_Iic s)
    dsimp [G, g] at hsub ⊢
    linarith
  have hG_deriv : HasDerivAt G (g t) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ G 0 + ∫ σ in (0 : ℝ)..s, g σ) (g t) t := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 t)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hg_cont.continuousAt).const_add (G 0)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hG_eq)
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t :=
    (((hasDerivAt_id' t).neg).exp.neg).congr_deriv (by simp)
  have hprod := hexp_deriv.mul hG_deriv
  have hfun_eq : (fun s : ℝ ↦ ouVar (temperedWienerShift s ω) - ω s) =
      fun s : ℝ ↦ -Real.exp (-s) * G s := by
    ext s
    rw [ouVar_temperedWienerShift_eq_sub_integral_Iic s ω]
    dsimp [G, g]
    ring
  have hval_eq : Real.exp (-t) * G t + -Real.exp (-t) * g t =
      -ouVar (temperedWienerShift t ω) := by
    rw [ouVar_temperedWienerShift_eq_sub_integral_Iic t ω]
    dsimp [G, g]
    have hexp_cancel : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination -ω t * hexp_cancel
  rw [hfun_eq, ← hval_eq]
  exact hprod

/-- General interval Langevin identity for the stationary Ornstein–Uhlenbeck trajectory on `[a, b]`:
`∫ s in a..b, ouVar (temperedWienerShift s ω) =
(ω b - ω a) - (ouVar (temperedWienerShift b ω) - ouVar (temperedWienerShift a ω))`. -/
theorem integral_ouVar_temperedWienerShift (ω : TemperedWienerPath) (a b : ℝ) :
    ∫ s in a..b, ouVar (temperedWienerShift s ω) =
      (ω b - ω a) - (ouVar (temperedWienerShift b ω) - ouVar (temperedWienerShift a ω)) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ -ouVar (temperedWienerShift s ω)) volume a b :=
    (continuous_ouVar_temperedWienerShift ω).neg.intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ ouVar (temperedWienerShift s ω) - ω s)
    (f' := fun s : ℝ ↦ -ouVar (temperedWienerShift s ω))
    (fun s _ ↦ hasDerivAt_ouVar_sub_eval ω s) hint
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- For any `a b : ℝ`, the trajectory evaluation map sending `ω : TemperedWienerPath` to
`(s ↦ ouVar (temperedWienerShift s.1 ω)) ∈ C(Set.Icc a b, ℝ)` is Borel measurable. -/
theorem measurable_ouVar_traj_Icc (a b : ℝ) :
    Measurable (fun ω : TemperedWienerPath ↦
      (⟨fun s : Set.Icc a b ↦ ouVar (temperedWienerShift s.val ω),
        (continuous_ouVar_temperedWienerShift ω).comp continuous_subtypeVal⟩ :
        C(Set.Icc a b, ℝ))) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro s
  exact measurable_ouVar.comp (measurable_temperedWienerShift s.val)

/-- Deterministic temperedness of `ω' ↦ |ouVar ω'|` at every `ω : TemperedWienerPath` under
`temperedWienerShift`. -/
theorem isTemperedRVAt_abs_ouVar (ω : TemperedWienerPath) :
    Dynamics.Random.IsTemperedRVAt temperedWienerShift
      (fun ω' : TemperedWienerPath ↦ |ouVar ω'|) ω := by
  rw [Dynamics.Random.isTemperedRVAt_iff_of_nonneg (fun _ ↦ abs_nonneg _)]
  intro γ hγ
  have hlim := (tendsto_exp_mul_abs_ouVar_temperedWienerShift_atBot ω hγ).comp
    tendsto_neg_atTop_atBot
  refine hlim.congr fun t ↦ ?_
  dsimp [Function.comp_def]
  rw [mul_neg, ← neg_mul]

/-- Deterministic temperedness of `ouVar` at every `ω : TemperedWienerPath` under
`temperedWienerShift`. -/
theorem isTemperedRVAt_ouVar (ω : TemperedWienerPath) :
    Dynamics.Random.IsTemperedRVAt temperedWienerShift ouVar ω :=
  (isTemperedRVAt_abs_ouVar ω).mono fun _ ↦ by simp

/-- `ouVar` is a tempered random variable on `(TemperedWienerPath, temperedWienerMeasure)` under
`temperedWienerShift`. -/
theorem isTemperedRV_ouVar :
    Dynamics.Random.IsTemperedRV temperedWienerShift temperedWienerMeasure ouVar :=
  Dynamics.Random.isTemperedRV_iff.mpr (Filter.Eventually.of_forall isTemperedRVAt_ouVar)

end StationaryOUBridges

/-! ### 3. Pullback Ornstein–Uhlenbeck Energy Integrals -/

section PullbackEnergyIntegral

/-- Improper pullback energy integral driven by the stationary Ornstein–Uhlenbeck process:
`∫_{-∞}^0 exp(lam * s - 2 * α * ouVar (θ_s ω) + 2 * α * ∫_s^0 ouVar (θ_r ω) dr) ds`. -/
def ouPullbackIntegral (lam α : ℝ) (ω : TemperedWienerPath) : ℝ :=
  ∫ s in Set.Iic (0 : ℝ),
    Real.exp (lam * s - 2 * α * ouVar (temperedWienerShift s ω) +
      2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r ω))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ouPullbackIntegral`. -/
theorem ouPullbackIntegral_def (lam α : ℝ) :
    ouPullbackIntegral lam α = fun ω : TemperedWienerPath ↦
      ∫ s in Set.Iic (0 : ℝ),
        Real.exp (lam * s - 2 * α * ouVar (temperedWienerShift s ω) +
          2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r ω)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.ouPullbackIntegral`. -/
@[simp, grind =]
theorem ouPullbackIntegral_apply (lam α : ℝ) (ω : TemperedWienerPath) :
    ouPullbackIntegral lam α ω =
      ∫ s in Set.Iic (0 : ℝ),
        Real.exp (lam * s - 2 * α * ouVar (temperedWienerShift s ω) +
          2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r ω)) := by
  rfl

private lemma pullbackIntegrand_eq (lam α : ℝ) (ω : TemperedWienerPath) (s : ℝ) :
    Real.exp (lam * s - 2 * α * ouVar (temperedWienerShift s ω) +
        2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r ω)) =
      Real.exp (-2 * α * ouVar ω) * Real.exp (lam * s - 2 * α * ω s) := by
  have h := integral_ouVar_temperedWienerShift ω s 0
  rw [TemperedWienerPath.map_zero, temperedWienerShift_zero] at h
  rw [h, ← Real.exp_add]
  congr 1
  ring

private lemma continuous_intervalIntegral_tempered_comp_eval {Ψ : ℝ × ℝ → ℝ}
    (hΨ : Continuous Ψ) (a b : ℝ) :
    Continuous (fun ω : TemperedWienerPath ↦ ∫ s in a..b, Ψ (s, ω s)) := by
  rw [continuous_iff_continuousAt]
  intro ω₀
  let K : Set ℝ := Set.uIcc a b
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_uIcc
  let res : TemperedWienerPath → C(K, ℝ) :=
    fun ω ↦ ω.toTwoSided.toContinuousMap.restrict K
  have hres_cont : Continuous res :=
    (ContinuousMap.continuous_restrict K).comp
      (TwoSidedWienerPath.continuous_toContinuousMap.comp
        TemperedWienerPath.continuous_toTwoSided)
  let V : Set TemperedWienerPath := res ⁻¹' Metric.ball (res ω₀) 1
  have hV : V ∈ 𝓝 ω₀ := hres_cont.continuousAt (Metric.ball_mem_nhds (res ω₀) zero_lt_one)
  let R : ℝ := ‖res ω₀‖ + 1
  have hrect : IsCompact (K ×ˢ Metric.closedBall (0 : ℝ) R) :=
    isCompact_uIcc.prod (isCompact_closedBall 0 R)
  obtain ⟨M, hM⟩ := hrect.exists_bound_of_continuousOn hΨ.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · exact Filter.Eventually.of_forall fun ω ↦
      (hΨ.comp (continuous_id.prodMk (map_continuous ω))).aestronglyMeasurable
  · refine Filter.eventually_of_mem hV fun ω hω ↦ Filter.Eventually.of_forall fun s hs ↦ ?_
    have hsK : s ∈ K := Set.uIoc_subset_uIcc hs
    have hω_ball : dist (res ω) (res ω₀) < 1 := hω
    have hs_norm : |ω s| ≤ R := by
      have hd : |(res ω - res ω₀) ⟨s, hsK⟩| ≤ ‖res ω - res ω₀‖ :=
        ContinuousMap.norm_coe_le_norm (res ω - res ω₀) ⟨s, hsK⟩
      have hd' : |ω s - ω₀ s| < 1 := by
        rw [dist_eq_norm] at hω_ball
        exact hd.trans_lt hω_ball
      have h0 : |ω₀ s| ≤ ‖res ω₀‖ := ContinuousMap.norm_coe_le_norm (res ω₀) ⟨s, hsK⟩
      calc |ω s| = |(ω s - ω₀ s) + ω₀ s| := by ring_nf
        _ ≤ |ω s - ω₀ s| + |ω₀ s| := abs_add_le _ _
        _ ≤ 1 + ‖res ω₀‖ := by linarith
        _ = R := by dsimp [R]; ring
    exact hM (s, ω s) ⟨hsK, by simpa [Metric.mem_closedBall, Real.dist_eq] using hs_norm⟩
  · refine Filter.Eventually.of_forall fun s _ ↦ ?_
    have hev : Continuous (fun ω : TemperedWienerPath ↦ ω s) :=
      (TwoSidedWienerPath.continuous_eval_const s).comp TemperedWienerPath.continuous_toTwoSided
    exact (hΨ.comp (continuous_const.prodMk hev)).continuousAt

/-- For every `0 < lam`, `α : ℝ`, and `ω : TemperedWienerPath`, the integrand of
`ouPullbackIntegral lam α ω` is Bochner integrable on `(-∞, 0]`. -/
theorem integrableOn_ouPullbackIntegrand {lam : ℝ} (hlam : 0 < lam) (α : ℝ)
    (ω : TemperedWienerPath) :
    IntegrableOn
      (fun s : ℝ ↦ Real.exp (lam * s - 2 * α * ouVar (temperedWienerShift s ω) +
        2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r ω)))
      (Set.Iic (0 : ℝ)) volume := by
  have heq : (fun s : ℝ ↦ Real.exp (lam * s - 2 * α * ouVar (temperedWienerShift s ω) +
        2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r ω))) =
      fun s : ℝ ↦ Real.exp (lam * s + (-2 * α) * ouVar (temperedWienerShift s ω) +
        2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r ω)) := by
    ext s; ring_nf
  rw [heq]
  exact integrableOn_exp_add_ouVar_Iic ω hlam (-2 * α) (2 * α) 0

/-- `ouPullbackIntegral lam α ω` is nonnegative for all `lam α : ℝ` and
`ω : TemperedWienerPath`. -/
theorem ouPullbackIntegral_nonneg (lam α : ℝ) (ω : TemperedWienerPath) :
    0 ≤ ouPullbackIntegral lam α ω := by
  rw [ouPullbackIntegral_apply]
  exact setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le

/-- Strict positivity of `ouPullbackIntegral lam α ω` for `0 < lam` and
`ω : TemperedWienerPath`. -/
theorem ouPullbackIntegral_pos {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (ω : TemperedWienerPath) :
    0 < ouPullbackIntegral lam α ω := by
  rw [ouPullbackIntegral_apply]
  let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s - 2 * α * ouVar (temperedWienerShift s ω) +
    2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r ω))
  have hg_cont : Continuous g := by
    have hfun : g = fun s ↦
        Real.exp (-2 * α * ouVar ω) * Real.exp (lam * s - 2 * α * ω s) := by
      ext s; exact pullbackIntegrand_eq lam α ω s
    rw [hfun]
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub (continuous_const.mul (map_continuous ω))))
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 0)) hg_cont.continuousOn
  have hg_pos : 0 < g s₀ := Real.exp_pos _
  have hle_int : ∫ s in Set.Icc (-1 : ℝ) 0, g s ≤ ∫ s in Set.Iic (0 : ℝ), g s :=
    setIntegral_mono_set (integrableOn_ouPullbackIntegrand hlam α ω)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ hs ↦ hs.2)
  have hlow : g s₀ ≤ ∫ s in Set.Icc (-1 : ℝ) 0, g s := by
    have hconst : ∫ _ in Set.Icc (-1 : ℝ) 0, g s₀ = g s₀ := by simp
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := by simp))
      (hg_cont.continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc fun s hs ↦ hs₀ hs
  exact lt_of_lt_of_le hg_pos (hlow.trans hle_int)

/-- Truncated interval integrals `∫_{-t}^0 ... ds` converge to `ouPullbackIntegral lam α ω` as
`t → +∞` for `0 < lam` and `ω : TemperedWienerPath`. -/
theorem tendsto_intervalIntegral_ouPullbackIntegral {lam : ℝ} (hlam : 0 < lam) (α : ℝ)
    (ω : TemperedWienerPath) :
    Tendsto
      (fun t : ℝ ↦ ∫ s in (-t)..(0 : ℝ),
        Real.exp (lam * s - 2 * α * ouVar (temperedWienerShift s ω) +
          2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r ω)))
      atTop (𝓝 (ouPullbackIntegral lam α ω)) := by
  rw [ouPullbackIntegral_apply]
  exact MeasureTheory.intervalIntegral_tendsto_integral_Iic 0
    (integrableOn_ouPullbackIntegrand hlam α ω) tendsto_neg_atTop_atBot

/-- Monotonicity bound: for `0 < lam`, `ω : TemperedWienerPath`, and `0 ≤ t`, the finite-horizon
integral `∫_{-t}^0 ... ds` is bounded above by `ouPullbackIntegral lam α ω`. -/
theorem intervalIntegral_ouPullbackIntegral_le {lam : ℝ} (hlam : 0 < lam) (α : ℝ)
    (ω : TemperedWienerPath) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (-t)..(0 : ℝ),
      Real.exp (lam * s - 2 * α * ouVar (temperedWienerShift s ω) +
        2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r ω))) ≤
      ouPullbackIntegral lam α ω := by
  rw [intervalIntegral.integral_of_le (neg_nonpos.mpr ht), ouPullbackIntegral_apply]
  exact setIntegral_mono_set (integrableOn_ouPullbackIntegrand hlam α ω)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun _ hs ↦ hs.2)

/-- For every `0 < lam` and `α : ℝ`, `ouPullbackIntegral lam α` is Borel measurable on
`TemperedWienerPath`. -/
theorem measurable_ouPullbackIntegral {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    Measurable (ouPullbackIntegral lam α) := by
  let F : ℕ → TemperedWienerPath → ℝ := fun N ω ↦
    ∫ s in (-(N : ℝ))..(0 : ℝ),
      Real.exp (lam * s - 2 * α * ouVar (temperedWienerShift s ω) +
        2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r ω))
  have hF_meas (N : ℕ) : Measurable (F N) := by
    have hF_eq : F N = fun ω : TemperedWienerPath ↦
        Real.exp (-2 * α * ouVar ω) *
          ∫ s in (-(N : ℝ))..(0 : ℝ), Real.exp (lam * s - 2 * α * ω s) := by
      ext ω
      dsimp [F]
      simp_rw [pullbackIntegrand_eq lam α ω]
      exact intervalIntegral.integral_const_mul _ _
    rw [hF_eq]
    have hm1 : Measurable (fun ω : TemperedWienerPath ↦ Real.exp (-2 * α * ouVar ω)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        measurable_ouVar
    have hcont2 : Continuous (fun ω : TemperedWienerPath ↦
        ∫ s in (-(N : ℝ))..(0 : ℝ), Real.exp (lam * s - 2 * α * ω s)) :=
      continuous_intervalIntegral_tempered_comp_eval
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)))
        (-(N : ℝ)) 0
    exact hm1.mul hcont2.measurable
  have hF_lim : Tendsto F atTop (𝓝 (ouPullbackIntegral lam α)) := by
    rw [tendsto_pi_nhds]
    intro ω
    exact (tendsto_intervalIntegral_ouPullbackIntegral hlam α ω).comp
      tendsto_natCast_atTop_atTop
  exact measurable_of_tendsto_metrizable hF_meas hF_lim

/-- Deterministic temperedness of `ouPullbackIntegral lam α` at every `ω : TemperedWienerPath`
for `0 < lam` and `α : ℝ`. -/
theorem isTemperedRVAt_ouPullbackIntegral {lam : ℝ} (hlam : 0 < lam) (α : ℝ)
    (ω : TemperedWienerPath) :
    Dynamics.Random.IsTemperedRVAt temperedWienerShift (ouPullbackIntegral lam α) ω := by
  rw [Dynamics.Random.isTemperedRVAt_iff_of_nonneg (ouPullbackIntegral_nonneg lam α)]
  intro γ hγ
  have hlim := tendsto_exp_neg_mul_integral_exp_ouVar_atTop ω hγ hlam (-2 * α) (2 * α)
  refine hlim.congr fun t ↦ ?_
  rw [ouPullbackIntegral_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
  have hsh (u : ℝ) : temperedWienerShift u (temperedWienerShift (-t) ω) =
      temperedWienerShift (u - t) ω := by
    rw [← temperedWienerShift_add, add_comm (-t) u, ← sub_eq_add_neg]
  have hint_eq : (∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r (temperedWienerShift (-t) ω))) =
      ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift (r - t) ω) :=
    intervalIntegral.integral_congr fun r _ ↦ by rw [hsh r]
  rw [hsh s, hint_eq]
  ring_nf

/-- `ouPullbackIntegral lam α` is a tempered random variable on
`(TemperedWienerPath, temperedWienerMeasure)` for `0 < lam` and `α : ℝ`. -/
theorem isTemperedRV_ouPullbackIntegral {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    Dynamics.Random.IsTemperedRV temperedWienerShift temperedWienerMeasure
      (ouPullbackIntegral lam α) :=
  Dynamics.Random.isTemperedRV_iff.mpr
    (Filter.Eventually.of_forall (isTemperedRVAt_ouPullbackIntegral hlam α))

/-- Pullback exponential decay against any squared tempered random variable: for `0 < lam`,
`α : ℝ`, `ω : TemperedWienerPath`, and `r : TemperedWienerPath → ℝ` tempered at `ω`,
`exp(-lam * t + 2 * α * ∫_{-t}^0 ouVar (θ_s ω) ds) * (r (θ_{-t} ω)) ^ 2 → 0` as `t → +∞`. -/
theorem tendsto_exp_pullback_mul_tempered_sq {lam : ℝ} (hlam : 0 < lam) (α : ℝ)
    (ω : TemperedWienerPath) {r : TemperedWienerPath → ℝ}
    (hr : Dynamics.Random.IsTemperedRVAt temperedWienerShift r ω) :
    Tendsto
      (fun t : ℝ ↦
        Real.exp (-lam * t +
            2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) *
          (r (temperedWienerShift (-t) ω)) ^ 2)
      atTop (𝓝 0) := by
  have havg : Tendsto
      (fun t : ℝ ↦
        t⁻¹ * (2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)))
      atTop (𝓝 0) := by
    have hbot := (tendsto_integral_ouVar_temperedWienerShift_div_atBot ω).comp
      tendsto_neg_atTop_atBot
    have hmul : Tendsto
        (fun t : ℝ ↦
          (2 * α) * ((-t)⁻¹ * ∫ s in (0 : ℝ)..(-t), ouVar (temperedWienerShift s ω)))
        atTop (𝓝 0) := by
      have hbot' : Tendsto
          (fun t : ℝ ↦ (-t)⁻¹ * ∫ s in (0 : ℝ)..(-t), ouVar (temperedWienerShift s ω))
          atTop (𝓝 0) :=
        hbot.congr fun t ↦ by rw [Function.comp_apply, div_eq_inv_mul]
      simpa only [mul_zero] using hbot'.const_mul (2 * α)
    refine hmul.congr fun t ↦ ?_
    rw [intervalIntegral.integral_symm (-t) 0, inv_neg]
    ring
  have hev : ∀ᶠ t : ℝ in atTop,
      2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω) ≤ (lam / 2) * t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (Metric.tendsto_nhds.mp havg) (lam / 2) (half_pos hlam)] with t ht hd
    rw [Real.dist_eq, sub_zero] at hd
    have hle : t⁻¹ * (2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) ≤
        lam / 2 := (le_abs_self _).trans hd.le
    have hmul := mul_le_mul_of_nonneg_left hle ht.le
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, mul_comm t (lam / 2)] at hmul
  have hr_lim : Tendsto
      (fun t : ℝ ↦ (Real.exp (-(lam / 4) * t) * |r (temperedWienerShift (-t) ω)|) ^ 2)
      atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using
      ((Dynamics.Random.isTemperedRVAt_iff.mp hr) (lam / 4) (by positivity)).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr_lim
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
  filter_upwards [hev] with t ht_le
  have hexp_split :
      Real.exp (-lam * t +
            2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) *
          (r (temperedWienerShift (-t) ω)) ^ 2 =
        Real.exp (-(lam / 2) * t +
            2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) *
          (Real.exp (-(lam / 4) * t) * |r (temperedWienerShift (-t) ω)|) ^ 2 := by
    rw [mul_pow, sq_abs, ← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hexp_split]
  have hexp_le_one :
      Real.exp (-(lam / 2) * t +
        2 * α * ∫ s in (-t)..(0 : ℝ), ouVar (temperedWienerShift s ω)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  simpa using mul_le_mul_of_nonneg_right hexp_le_one (sq_nonneg _)

/-- Exact evaluation at the zero path: for `0 < lam` and any `α : ℝ`,
`ouPullbackIntegral lam α 0 = 1 / lam`. -/
theorem ouPullbackIntegral_zero {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    ouPullbackIntegral lam α 0 = 1 / lam := by
  rw [ouPullbackIntegral_apply]
  have hcongr : (fun s : ℝ ↦ Real.exp (lam * s - 2 * α * ouVar (temperedWienerShift s 0) +
        2 * α * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r 0))) =
      fun s : ℝ ↦ Real.exp (lam * s) := by
    ext s
    rw [pullbackIntegrand_eq lam α 0 s, ouVar_zero]
    simp [show (0 : TemperedWienerPath) s = 0 from rfl]
  rw [hcongr, integral_exp_mul_Iic hlam 0, mul_zero, Real.exp_zero, one_div]

/-- Non-triviality witness:
`ouPullbackIntegral 10 1 negRampPath > 1 / 10 = ouPullbackIntegral 10 1 0`. -/
theorem ouPullbackIntegral_negRampPath_gt :
    (1 / 10 : ℝ) < ouPullbackIntegral 10 1 negRampPath := by
  have hexp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp_neg1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hsq : Real.exp (-1) = Real.exp (-1 / 2) * Real.exp (-1 / 2) := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hou_le : Real.exp (-1) ≤ -ouVar negRampPath := by
    rw [ouVar_def, neg_neg]
    have hsub : Set.Iic (-1 : ℝ) ⊆ Set.Iic (0 : ℝ) := Set.Iic_subset_Iic.mpr (by norm_num)
    have h_le : ∫ r in Set.Iic (-1 : ℝ), Real.exp r * negRampPath r ≤
        ∫ r in Set.Iic (0 : ℝ), Real.exp r * negRampPath r := by
      refine setIntegral_mono_set (negRampPath.integrableOn_exp_mul_Iic 0) ?_
        (Eventually.of_forall fun _ h ↦ hsub h)
      exact (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun r _ ↦
        mul_nonneg (Real.exp_pos r).le (by rw [negRampPath_apply]; exact le_max_left _ _))
    have h_eq : ∫ r in Set.Iic (-1 : ℝ), Real.exp r * negRampPath r = Real.exp (-1) := by
      have hcongr : ∫ r in Set.Iic (-1 : ℝ), Real.exp r * negRampPath r =
          ∫ r in Set.Iic (-1 : ℝ), Real.exp r := by
        refine setIntegral_congr_fun measurableSet_Iic fun r (hr : r ≤ -1) ↦ ?_
        rw [negRampPath_apply, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
      rw [hcongr, integral_exp_Iic (-1)]
    exact h_eq ▸ h_le
  have hpre_ge : (3 / 2 : ℝ) ≤ Real.exp (-2 * 1 * ouVar negRampPath) := by
    have hlin : (1 / 2 : ℝ) ≤ -2 * 1 * ouVar negRampPath := by linarith
    have hexp_lin : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    exact hexp_lin.trans (Real.exp_le_exp.mpr hlin)
  let g : ℝ → ℝ := fun s ↦ Real.exp (10 * s - 2 * 1 * ouVar (temperedWienerShift s negRampPath) +
    2 * 1 * ∫ r in s..(0 : ℝ), ouVar (temperedWienerShift r negRampPath))
  have hint_pos : ∫ s in (-1 : ℝ)..(0 : ℝ), g s ≤ ouPullbackIntegral 10 1 negRampPath :=
    intervalIntegral_ouPullbackIntegral_le (by norm_num : (0 : ℝ) < 10) 1 negRampPath
      zero_le_one
  have hint_eq : ∫ s in (-1 : ℝ)..(0 : ℝ), g s =
      Real.exp (-2 * 1 * ouVar negRampPath) * ∫ s in (-1 : ℝ)..(0 : ℝ), Real.exp (12 * s) := by
    have hfun : (fun s : ℝ ↦ g s) = fun s : ℝ ↦
        Real.exp (-2 * 1 * ouVar negRampPath) * Real.exp (10 * s - 2 * 1 * negRampPath s) := by
      ext s; exact pullbackIntegrand_eq 10 1 negRampPath s
    rw [hfun, intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hs
    rw [negRampPath_apply, min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.2])]
    congr 1
    ring
  have hint_12 : (1 / 13 : ℝ) ≤ ∫ s in (-1 : ℝ)..(0 : ℝ), Real.exp (12 * s) := by
    have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (12 * u) / 12) (Real.exp (12 * s)) s :=
      fun s ↦ by
        simpa using (((hasDerivAt_id s).const_mul (12 : ℝ)).exp).div_const 12
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 0)
      (fun s _ ↦ hd s)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    rw [hftc]
    have hexp12 : (13 : ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
    have hexp_neg12 : Real.exp (-12) ≤ 1 / 13 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp12
    norm_num at hexp_neg12 ⊢
    linarith
  have hmul_le : (3 / 26 : ℝ) ≤
      Real.exp (-2 * 1 * ouVar negRampPath) * ∫ s in (-1 : ℝ)..(0 : ℝ), Real.exp (12 * s) := by
    calc (3 / 26 : ℝ) = (3 / 2) * (1 / 13) := by norm_num
      _ ≤ Real.exp (-2 * 1 * ouVar negRampPath) * ∫ s in (-1 : ℝ)..(0 : ℝ), Real.exp (12 * s) :=
        mul_le_mul hpre_ge hint_12 (by norm_num) (Real.exp_pos _).le
  have hgt : (1 / 10 : ℝ) < 3 / 26 := by norm_num
  exact hgt.trans_le (hmul_le.trans (hint_eq ▸ hint_pos))

end PullbackEnergyIntegral

end PaperLib.ProbabilityTheory

end
