module

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Brownian Bridges: Diffusive Scaling, Running-Maximum Tail, and Exponential Moments

This module develops the pathwise and distributional theory of the two-sided running maximum of a
standard Brownian bridge `bridgeRunningMaxAbs T W ω = sup_{t ∈ [0, T]} |brownianBridge T W t ω|`:

1. **Pathwise API and measurability (`ProbabilityTheory.bridgeRunningMaxAbs`)**:
   compact attainment on continuous paths, nonnegativity, upper-bound characterization,
   comparison `bridgeRunningMaxAbs T W ω ≤ 2 * incrementRunningMaxAbs W 0 T ω` when `W 0 ω = 0`,
   rational-grid representation, and Borel / `AEMeasurable` measurability.
2. **Diffusive scaling invariance**:
   for `IsPreBrownianReal W P` and `0 < T`, finite-dimensional `IdentDistrib` between
   `s ↦ brownianBridge T W (T * s)` and `s ↦ √T * brownianBridge 1 W s` on `[0, 1]`, lifting via
   rational-grid approximation to `IdentDistrib` between `bridgeRunningMaxAbs T W` and
   `√T * bridgeRunningMaxAbs 1 W` under `IsBrownianReal W P`.
3. **Sub-Gaussian tail and two-bridge union bounds**:
   `P.real {ω | r < bridgeRunningMaxAbs T W ω} ≤ 4 * exp (-r ^ 2 / (8 * T))` (and the `r ≤`
   and two-bridge union variants) for `0 < T` and `0 ≤ r`.
4. **All-rate exponential moment bounds and polynomial integrability**:
   general layer-cake sub-Gaussian exponential moment inequality
   `∫ ω, exp (lam * Z ω) ∂P ≤ 1 + A * lam * √(π * v) * exp (v * lam ^ 2 / 4)` for any
   nonnegative `AEMeasurable` `Z` with `P.real {r < Z} ≤ A * exp (-r ^ 2 / v)`, specialized to
   `bridgeRunningMaxAbs T W` with `v = 8 * T`, `A = 4`, plus `L^m` integrability for all `m : ℕ`.
5. **Domain-authentic `[Nontrivial]` Wiener-space witness**:
   `exists_gluedWiener_bridgeRunningMaxAbs_witness` on `stdWienerInfinitePi` with
   `gluedWienerProcess`.

## Main declarations

* `ProbabilityTheory.bridgeRunningMaxAbs`, `ProbabilityTheory.bridgeRunningMaxAbs_def`,
  `ProbabilityTheory.bridgeRunningMaxAbs_zero_horizon`,
  `ProbabilityTheory.exists_mem_Icc_eq_bridgeRunningMaxAbs`,
  `ProbabilityTheory.le_bridgeRunningMaxAbs_of_mem_Icc`,
  `ProbabilityTheory.bridgeRunningMaxAbs_nonneg`,
  `ProbabilityTheory.bridgeRunningMaxAbs_le_iff`,
  `ProbabilityTheory.bridgeRunningMaxAbs_le_two_mul_incrementRunningMaxAbs`,
  `ProbabilityTheory.measurable_bridgeRunningMaxAbs`,
  `ProbabilityTheory.aemeasurable_bridgeRunningMaxAbs`.
* `ProbabilityTheory.identDistrib_restrict_brownianBridge_scaling`,
  `ProbabilityTheory.identDistrib_bridgeRunningMaxAbs_scaling`.
* `ProbabilityTheory.IsPreBrownianReal.measureReal_lt_bridgeRunningMaxAbs_le`,
  `ProbabilityTheory.IsPreBrownianReal.measureReal_le_bridgeRunningMaxAbs_le`,
  `ProbabilityTheory.IsBrownianReal.measureReal_lt_bridgeRunningMaxAbs_le`,
  `ProbabilityTheory.IsBrownianReal.measureReal_le_bridgeRunningMaxAbs_le`,
  `ProbabilityTheory.IsBrownianReal.measureReal_bridgeRunningMaxAbs_union_le`,
  `ProbabilityTheory.IsBrownianReal.measureReal_bridgeRunningMaxAbs_union_le_max`.
* `ProbabilityTheory.integrable_exp_mul_of_subgaussian_tail`,
  `ProbabilityTheory.integral_exp_mul_le_of_subgaussian_tail`,
  `ProbabilityTheory.IsBrownianReal.integrable_exp_mul_bridgeRunningMaxAbs`,
  `ProbabilityTheory.IsBrownianReal.integral_exp_mul_bridgeRunningMaxAbs_le`,
  `ProbabilityTheory.IsBrownianReal.integrable_bridgeRunningMaxAbs_pow`.
* `ProbabilityTheory.exists_gluedWiener_bridgeRunningMaxAbs_witness`.

## References

* Pierre Yves Gaudreau Lamarre, Promit Ghosal, Wenxuan Li, Yuchen Liao, *Rigidity of the
  Stochastic Airy Operator*, arXiv:2112.10607 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Pathwise Running Maximum of a Brownian Bridge and Measurability -/

section BridgeRunningMaxDef

variable {Ω : Type*}

/-- **Two-sided running maximum of a standard Brownian bridge**:
`bridgeRunningMaxAbs T W ω = sSup ((fun t ↦ |brownianBridge T W t ω|) '' Icc 0 T)`. -/
def bridgeRunningMaxAbs (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  sSup ((fun t ↦ |brownianBridge T W t ω|) '' Icc 0 T)

/-- Definitional unfolding of `bridgeRunningMaxAbs`. -/
theorem bridgeRunningMaxAbs_def (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bridgeRunningMaxAbs T W ω = sSup ((fun t ↦ |brownianBridge T W t ω|) '' Icc 0 T) := rfl

/-- On the degenerate horizon `T = 0`, `bridgeRunningMaxAbs 0 W ω` vanishes. -/
@[simp, grind =]
theorem bridgeRunningMaxAbs_zero_horizon (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bridgeRunningMaxAbs 0 W ω = 0 := by
  simp [bridgeRunningMaxAbs_def]

private lemma continuous_brownianBridge_of_continuous {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (T : ℝ≥0) :
    Continuous (fun t ↦ brownianBridge T W t ω) := by
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · simp_rw [brownianBridge_zero_horizon]
    exact continuous_const
  · simp_rw [brownianBridge_eq_min hT]
    have hmin : Continuous (fun t : ℝ≥0 ↦ min t T) := continuous_id.min continuous_const
    exact (hcont.comp hmin).sub
      (((NNReal.continuous_coe.comp hmin).div_const (T : ℝ)).mul continuous_const)

/-- On a continuous sample path `W · ω`, `bridgeRunningMaxAbs T W ω` is attained at some
`t ∈ Icc 0 T`. -/
theorem exists_mem_Icc_eq_bridgeRunningMaxAbs {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (T : ℝ≥0) :
    ∃ t ∈ Icc 0 T, |brownianBridge T W t ω| = bridgeRunningMaxAbs T W ω := by
  have hK : IsCompact ((fun t ↦ |brownianBridge T W t ω|) '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn
      ((continuous_brownianBridge_of_continuous hcont T).abs).continuousOn
  have hne : ((fun t ↦ |brownianBridge T W t ω|) '' Icc 0 T).Nonempty :=
    (nonempty_Icc.mpr (zero_le (a := T))).image _
  exact hK.sSup_mem hne

/-- Pointwise bound `|brownianBridge T W t ω| ≤ bridgeRunningMaxAbs T W ω` for `t ∈ Icc 0 T` on a
continuous sample path. -/
theorem le_bridgeRunningMaxAbs_of_mem_Icc {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) {t T : ℝ≥0} (ht : t ∈ Icc 0 T) :
    |brownianBridge T W t ω| ≤ bridgeRunningMaxAbs T W ω :=
  le_csSup
    (isCompact_Icc.image_of_continuousOn
      ((continuous_brownianBridge_of_continuous hcont T).abs).continuousOn).bddAbove
    ⟨t, ht, rfl⟩

/-- Nonnegativity of `bridgeRunningMaxAbs T W ω` on a continuous sample path. -/
theorem bridgeRunningMaxAbs_nonneg {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (T : ℝ≥0) :
    0 ≤ bridgeRunningMaxAbs T W ω := by
  have hmem : (0 : ℝ≥0) ∈ Icc 0 T := ⟨le_rfl, zero_le (a := T)⟩
  exact (abs_nonneg _).trans (le_bridgeRunningMaxAbs_of_mem_Icc hcont hmem)

/-- Upper-bound characterization
`bridgeRunningMaxAbs T W ω ≤ r ↔ ∀ t ∈ Icc 0 T, |brownianBridge T W t ω| ≤ r`
on a continuous sample path. -/
theorem bridgeRunningMaxAbs_le_iff {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (T : ℝ≥0) (r : ℝ) :
    bridgeRunningMaxAbs T W ω ≤ r ↔ ∀ t ∈ Icc 0 T, |brownianBridge T W t ω| ≤ r := by
  refine ⟨fun h t ht ↦ (le_bridgeRunningMaxAbs_of_mem_Icc hcont ht).trans h, fun h ↦ ?_⟩
  obtain ⟨t, ht, heq⟩ := exists_mem_Icc_eq_bridgeRunningMaxAbs hcont T
  exact heq ▸ h t ht

/-- **Pathwise comparison to the Brownian increment running maximum**: on any continuous sample path
starting at `W 0 ω = 0`, `bridgeRunningMaxAbs T W ω ≤ 2 * incrementRunningMaxAbs W 0 T ω`. -/
theorem bridgeRunningMaxAbs_le_two_mul_incrementRunningMaxAbs {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (T : ℝ≥0) :
    bridgeRunningMaxAbs T W ω ≤ 2 * incrementRunningMaxAbs W 0 T ω := by
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · simp
  · rw [bridgeRunningMaxAbs_le_iff hcont T]
    intro t ht
    rw [brownianBridge_of_le hT ht.2]
    have htT : (t : ℝ) / (T : ℝ) ≤ 1 :=
      (div_le_one (NNReal.coe_pos.mpr hT)).mpr (NNReal.coe_le_coe.mpr ht.2)
    have hfrac_nn : 0 ≤ (t : ℝ) / (T : ℝ) := div_nonneg t.coe_nonneg T.coe_nonneg
    have hWt : |W t ω| ≤ incrementRunningMaxAbs W 0 T ω := by
      simpa [h0] using le_incrementRunningMaxAbs_of_mem_Icc hcont ht
    have hWT : |W T ω| ≤ incrementRunningMaxAbs W 0 T ω := by
      simpa [h0] using le_incrementRunningMaxAbs_of_mem_Icc hcont ⟨zero_le (a := T), le_rfl⟩
    calc |W t ω - (t : ℝ) / (T : ℝ) * W T ω|
        ≤ |W t ω| + |(t : ℝ) / (T : ℝ) * W T ω| := abs_sub _ _
      _ = |W t ω| + ((t : ℝ) / (T : ℝ)) * |W T ω| := by
          rw [abs_mul, abs_of_nonneg hfrac_nn]
      _ ≤ |W t ω| + 1 * |W T ω| := by
          gcongr
      _ ≤ incrementRunningMaxAbs W 0 T ω + incrementRunningMaxAbs W 0 T ω := by
          rw [one_mul]; exact add_le_add hWt hWT
      _ = 2 * incrementRunningMaxAbs W 0 T ω := (two_mul _).symm

private lemma exists_rat_toNNReal_mem_Ioo_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g)
    {b u : ℝ≥0} (hu : u ∈ Ioo 0 b) {r : ℝ} (hr : r < g u) :
    ∃ q : ℚ, (q : ℝ).toNNReal ∈ Ioo 0 b ∧ r < g (q : ℝ).toNNReal := by
  have hopen : IsOpen (Ioo (0 : ℝ≥0) b ∩ {x : ℝ≥0 | r < g x}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const hg)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen u ⟨hu, hr⟩
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right (u : ℝ) hε_pos)
  have hq_nn : 0 ≤ (q : ℝ) := u.coe_nonneg.trans hq_lo.le
  have hdist : dist (q : ℝ).toNNReal u < ε := by
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_nn, abs_of_pos (sub_pos.mpr hq_lo)]
    linarith
  exact ⟨q, hball (Metric.mem_ball.mpr hdist)⟩

private lemma measurable_brownianBridge_coord {mΩ : MeasurableSpace Ω} {W : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (W t)) (T t : ℝ≥0) :
    Measurable (brownianBridge T W t) := by
  by_cases ht : t < T
  · have heq : brownianBridge T W t = fun ω ↦ W t ω - (t : ℝ) / (T : ℝ) * W T ω :=
      funext (brownianBridge_of_lt ht W)
    rw [heq]
    exact (hmeas t).sub ((hmeas T).const_mul _)
  · have heq : brownianBridge T W t = 0 := funext (brownianBridge_of_ge (le_of_not_gt ht) W)
    rw [heq]
    exact measurable_const

private lemma bridgeRunningMaxAbs_le_iff_rat {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (T : ℝ≥0) (r : ℝ) :
    bridgeRunningMaxAbs T W ω ≤ r ↔
      |brownianBridge T W 0 ω| ≤ r ∧
        ∀ q : ℚ, (q : ℝ).toNNReal ≤ T → |brownianBridge T W (q : ℝ).toNNReal ω| ≤ r := by
  rw [bridgeRunningMaxAbs_le_iff hcont T r]
  refine ⟨fun h ↦ ⟨h 0 ⟨le_rfl, zero_le (a := T)⟩, fun q hqT ↦ h _ ⟨bot_le, hqT⟩⟩, ?_⟩
  rintro ⟨h0_le, hq_le⟩ t ⟨_, htT⟩
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht_pos
  · exact h0_le
  rcases htT.eq_or_lt with rfl | ht_lt
  · simpa [brownianBridge_self] using (abs_nonneg _).trans h0_le
  by_contra hgt
  obtain ⟨q, hq_mem, hq_lt⟩ := exists_rat_toNNReal_mem_Ioo_of_continuous
    (continuous_brownianBridge_of_continuous hcont T).abs ⟨ht_pos, ht_lt⟩ (not_le.mp hgt)
  exact not_lt_of_ge (hq_le q hq_mem.2.le) hq_lt

/-- Borel measurability of `bridgeRunningMaxAbs T W` when each coordinate `W t` is measurable and
every sample path `W · ω` is continuous. -/
@[fun_prop]
theorem measurable_bridgeRunningMaxAbs {mΩ : MeasurableSpace Ω} {W : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) (T : ℝ≥0) :
    Measurable (bridgeRunningMaxAbs T W) := by
  refine measurable_of_Iic fun r ↦ ?_
  have hset : bridgeRunningMaxAbs T W ⁻¹' Iic r =
      {ω | |brownianBridge T W 0 ω| ≤ r} ∩
        ⋂ (q : ℚ), ⋂ (_ : (q : ℝ).toNNReal ≤ T),
          {ω | |brownianBridge T W (q : ℝ).toNNReal ω| ≤ r} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    exact bridgeRunningMaxAbs_le_iff_rat (hcont ω) T r
  rw [hset]
  refine (measurableSet_le
    (continuous_abs.measurable.comp (measurable_brownianBridge_coord hmeas T 0))
    measurable_const).inter ?_
  refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le
    (continuous_abs.measurable.comp (measurable_brownianBridge_coord hmeas T (q : ℝ).toNNReal))
    measurable_const

private lemma isBrownianReal_exists_clean_bridge_version {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) :
    ∃ W' : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (W' · ω)) ∧ (∀ ω, W' 0 ω = 0) ∧
      (∀ t, Measurable (W' t)) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, W t ω = W' t ω := by
  classical
  let N : Set Ω := toMeasurable P {ω | ¬ (Continuous (W · ω) ∧ W 0 ω = 0)}
  have hnull : P N = 0 := by
    refine (measure_toMeasurable _).trans (ae_iff.mp ?_)
    filter_upwards [hW.cont, hW.eval_zero_ae_eq_zero] with ω hcont h0
    exact ⟨hcont, h0⟩
  let W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else W t ω
  have hgood {ω : Ω} (hω : ω ∉ N) : Continuous (W · ω) ∧ W 0 ω = 0 :=
    by_contra fun hbad ↦ hω (subset_toMeasurable P _ hbad)
  have hW'_cont (ω : Ω) : Continuous (W' · ω) := by
    by_cases hω : ω ∈ N
    · simpa only [W', ite_eq_left hω] using continuous_const
    · simpa only [W', ite_eq_right hω] using (hgood hω).1
  have hW'_zero (ω : Ω) : W' 0 ω = 0 := by
    by_cases hω : ω ∈ N
    · exact ite_eq_left hω
    · simpa only [W', ite_eq_right hω] using (hgood hω).2
  have hW'_meas (t : ℝ≥0) : Measurable (W' t) :=
    Measurable.ite (measurableSet_toMeasurable P _) measurable_const (hmeas t)
  have hae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, W t ω = W' t ω := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω (hω : ω ∉ N) t
    change W t ω = if ω ∈ N then 0 else W t ω
    rw [ite_eq_right hω]
  exact ⟨W', hW'_cont, hW'_zero, hW'_meas, hae⟩

private lemma bridgeRunningMaxAbs_eq_of_forall {W₁ W₂ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : ∀ t : ℝ≥0, W₁ t ω = W₂ t ω) (T : ℝ≥0) :
    bridgeRunningMaxAbs T W₁ ω = bridgeRunningMaxAbs T W₂ ω := by
  simp only [bridgeRunningMaxAbs_def, brownianBridge_def]
  congr 1
  ext y
  simp only [mem_image]
  constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, ht, by simp [h t, h T]⟩

/-- `AEMeasurable` property of `bridgeRunningMaxAbs T W` under `IsBrownianReal W P` and coordinate
measurability. -/
theorem aemeasurable_bridgeRunningMaxAbs {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) (T : ℝ≥0) :
    AEMeasurable (bridgeRunningMaxAbs T W) P := by
  obtain ⟨W', hW'_cont, _, hW'_meas, hae⟩ := isBrownianReal_exists_clean_bridge_version hW hmeas
  refine (measurable_bridgeRunningMaxAbs hW'_meas hW'_cont T).aemeasurable.congr ?_
  filter_upwards [hae] with ω hω
  exact (bridgeRunningMaxAbs_eq_of_forall hω T).symm

end BridgeRunningMaxDef

/-! ### 2. Diffusive Scaling Law of `brownianBridge` and `bridgeRunningMaxAbs` -/

section DiffusiveScaling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma identDistrib_restrict_of_isGaussianProcess_bridge
    {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, P[X t] = P[Y t])
    (hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P])
    (I : Finset ℝ≥0) :
    IdentDistrib (fun ω ↦ I.restrict (X · ω)) (fun ω ↦ I.restrict (Y · ω)) P P := by
  refine ⟨(hX.hasGaussianLaw I).aemeasurable, (hY.hasGaussianLaw I).aemeasurable, ?_⟩
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := (hX.hasGaussianLaw I).isGaussian_map
  have := (hY.hasGaussianLaw I).isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map, integral_map, integral_map, integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_comm, ContinuousLinearEquiv.integral_comp_comm]
      congr 1; ext i
      rw [eval_integral, eval_integral]
      · exact hmean i
      · exact fun j ↦ (hY.hasGaussianLaw_eval j).integrable
      · exact fun j ↦ (hX.hasGaussianLaw_eval j).integrable
    any_goals fun_prop
    · exact .of_eval fun _ ↦ hY.aemeasurable _
    · exact .of_eval fun _ ↦ hX.aemeasurable _
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_map, covariance_map]
      · exact hcov i j
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact .of_eval fun _ ↦ hY.aemeasurable _
      · exact .of_eval fun _ ↦ hX.aemeasurable _
    · exact fun i ↦ ((hY.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two
    · exact fun i ↦ ((hX.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

private lemma covariance_brownianBridge_scaling (hW : IsPreBrownianReal W P) {T : ℝ≥0}
    (hT : 0 < T) (s t : ℝ≥0) :
    cov[fun ω ↦ brownianBridge T W (T * s) ω,
        fun ω ↦ brownianBridge T W (T * t) ω; P] =
      cov[fun ω ↦ Real.sqrt (T : ℝ) * brownianBridge 1 W s ω,
        fun ω ↦ Real.sqrt (T : ℝ) * brownianBridge 1 W t ω; P] := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_brownianBridge hW T (T * s) (T * t),
    covariance_brownianBridge hW 1 s t,
    ite_eq_right_iff.mpr fun h ↦ absurd h hT.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  have hmin_s : min (T * s) T = T * min s 1 := by
    rw [mul_min_of_nonneg s 1 (zero_le (a := T)), mul_one]
  have hmin_t : min (T * t) T = T * min t 1 := by
    rw [mul_min_of_nonneg t 1 (zero_le (a := T)), mul_one]
  rw [hmin_s, hmin_t]
  push_cast
  have hmin_mul : min ((T : ℝ) * min (s : ℝ) 1) ((T : ℝ) * min (t : ℝ) 1) =
      (T : ℝ) * min (min (s : ℝ) 1) (min (t : ℝ) 1) :=
    (mul_min_of_nonneg _ _ hT_pos.le).symm
  have hsqrt_sq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
    Real.mul_self_sqrt hT_pos.le
  rw [hmin_mul]
  calc (T : ℝ) * min (min (s : ℝ) 1) (min (t : ℝ) 1) -
        (T : ℝ) * min (s : ℝ) 1 * ((T : ℝ) * min (t : ℝ) 1) / (T : ℝ)
      = (T : ℝ) * (min (min (s : ℝ) 1) (min (t : ℝ) 1) -
          min (s : ℝ) 1 * min (t : ℝ) 1 / 1) := by
          field_simp [hT_ne]
    _ = Real.sqrt (T : ℝ) * (Real.sqrt (T : ℝ) *
          (min (min (s : ℝ) 1) (min (t : ℝ) 1) - min (s : ℝ) 1 * min (t : ℝ) 1 / 1)) := by
          rw [← mul_assoc, hsqrt_sq]

/-- **Diffusive scaling of finite-dimensional bridge marginals**: under `IsPreBrownianReal W P`
and `0 < T`, for every finite subset `I : Finset ℝ≥0`, the rescaled process
`s ↦ brownianBridge T W (T * s)` has the same finite-dimensional distribution as
`s ↦ √T * brownianBridge 1 W s`. -/
theorem identDistrib_restrict_brownianBridge_scaling (hW : IsPreBrownianReal W P) {T : ℝ≥0}
    (hT : 0 < T) (I : Finset ℝ≥0) :
    IdentDistrib (fun ω (s : I) ↦ brownianBridge T W (T * s) ω)
      (fun ω (s : I) ↦ Real.sqrt (T : ℝ) * brownianBridge 1 W s ω) P P := by
  let X : ℝ≥0 → Ω → ℝ := fun s ω ↦ brownianBridge T W (T * s) ω
  let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.sqrt (T : ℝ) * brownianBridge 1 W s ω
  have hX : IsGaussianProcess X P := (isGaussianProcess_brownianBridge hW T).comp_right (T * ·)
  have hY : IsGaussianProcess Y P := by
    have hsm : Y = fun s ω ↦ Real.sqrt (T : ℝ) • brownianBridge 1 W s ω := rfl
    rw [hsm]
    exact (isGaussianProcess_brownianBridge hW 1).smul _
  refine identDistrib_restrict_of_isGaussianProcess_bridge hX hY (fun s ↦ ?_)
    (covariance_brownianBridge_scaling hW hT) I
  change P[brownianBridge T W (T * s)] = P[fun ω ↦ Real.sqrt (T : ℝ) * brownianBridge 1 W s ω]
  rw [integral_brownianBridge hW T (T * s), integral_const_mul,
    integral_brownianBridge hW 1 s, mul_zero]

private lemma bridgeRunningMaxAbs_le_iff_unit_rat {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) {T : ℝ≥0} (hT : 0 < T) (r : ℝ) :
    bridgeRunningMaxAbs T W ω ≤ r ↔
      ∀ q : ℚ, (q : ℝ).toNNReal ≤ 1 → |brownianBridge T W (T * (q : ℝ).toNNReal) ω| ≤ r := by
  rw [bridgeRunningMaxAbs_le_iff hcont T r]
  refine ⟨fun h q hq1 ↦ h (T * (q : ℝ).toNNReal)
    ⟨bot_le, by simpa using mul_le_mul_of_nonneg_left hq1 (zero_le (a := T))⟩, ?_⟩
  intro hq t ⟨_, htT⟩
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht_pos
  · simpa using hq 0 (by simp)
  rcases htT.eq_or_lt with rfl | ht_lt
  · simpa [brownianBridge_self] using (abs_nonneg _).trans (hq 0 (by simp))
  have hcont_abs : Continuous (fun u : ℝ≥0 ↦ |brownianBridge T W (T * u) ω|) :=
    ((continuous_brownianBridge_of_continuous hcont T).comp
      (continuous_const.mul continuous_id)).abs
  let s : ℝ≥0 := ⟨(t : ℝ) / (T : ℝ), div_nonneg t.coe_nonneg T.coe_nonneg⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hs_pos : 0 < s := by
    rw [← NNReal.coe_pos]; exact div_pos (NNReal.coe_pos.mpr ht_pos) hT_pos
  have hs_lt : s < 1 := by
    rw [← NNReal.coe_lt_coe]; exact (div_lt_one hT_pos).mpr (NNReal.coe_lt_coe.mpr ht_lt)
  have hTs : T * s = t := by
    apply NNReal.coe_injective
    simp only [s]
    exact mul_div_cancel₀ _ hT_pos.ne'
  rw [← hTs]
  by_contra hgt
  obtain ⟨q, hq_mem, hq_lt⟩ :=
    exists_rat_toNNReal_mem_Ioo_of_continuous hcont_abs ⟨hs_pos, hs_lt⟩ (not_le.mp hgt)
  exact not_lt_of_ge (hq q hq_mem.2.le) hq_lt

/-- **Diffusive scaling law for the Brownian bridge running maximum**: under `IsBrownianReal W P`
with measurable coordinates and `0 < T`, `bridgeRunningMaxAbs T W` has the same distribution as
`ω ↦ √T * bridgeRunningMaxAbs 1 W ω`. -/
theorem identDistrib_bridgeRunningMaxAbs_scaling (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) {T : ℝ≥0} (hT : 0 < T) :
    IdentDistrib (bridgeRunningMaxAbs T W)
      (fun ω ↦ Real.sqrt (T : ℝ) * bridgeRunningMaxAbs 1 W ω) P P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W', hW'_cont, _, hW'_meas, hae⟩ := isBrownianReal_exists_clean_bridge_version hW hmeas
  have hW'_pre : IsPreBrownianReal W' P :=
    hW.toIsPreBrownianReal.congr fun t ↦ hae.mono fun _ h ↦ h t
  have hm_T : AEMeasurable (bridgeRunningMaxAbs T W) P :=
    aemeasurable_bridgeRunningMaxAbs hW hmeas T
  have hm_1 : AEMeasurable (fun ω ↦ Real.sqrt (T : ℝ) * bridgeRunningMaxAbs 1 W ω) P :=
    measurable_const.aemeasurable.mul (aemeasurable_bridgeRunningMaxAbs hW hmeas 1)
  refine ⟨hm_T, hm_1, ?_⟩
  have hae_T : bridgeRunningMaxAbs T W =ᵐ[P] bridgeRunningMaxAbs T W' :=
    hae.mono fun _ h ↦ bridgeRunningMaxAbs_eq_of_forall h T
  have hae_1 : (fun ω ↦ Real.sqrt (T : ℝ) * bridgeRunningMaxAbs 1 W ω) =ᵐ[P]
      fun ω ↦ Real.sqrt (T : ℝ) * bridgeRunningMaxAbs 1 W' ω :=
    hae.mono fun ω h ↦ by
      dsimp only
      rw [bridgeRunningMaxAbs_eq_of_forall h 1]
  rw [Measure.map_congr hae_T, Measure.map_congr hae_1]
  have hm_T' : Measurable (bridgeRunningMaxAbs T W') :=
    measurable_bridgeRunningMaxAbs hW'_meas hW'_cont T
  have hm_1' : Measurable (fun ω ↦ Real.sqrt (T : ℝ) * bridgeRunningMaxAbs 1 W' ω) :=
    measurable_const.mul (measurable_bridgeRunningMaxAbs hW'_meas hW'_cont 1)
  let Φ_L : Ω → (ℚ → ℝ) := fun ω q ↦ brownianBridge T W' (T * (q : ℝ).toNNReal) ω
  let Φ_R : Ω → (ℚ → ℝ) :=
    fun ω q ↦ Real.sqrt (T : ℝ) * brownianBridge 1 W' (q : ℝ).toNNReal ω
  have hΦ_L_meas : Measurable Φ_L := measurable_pi_iff.mpr fun q ↦
    measurable_brownianBridge_coord hW'_meas T (T * (q : ℝ).toNNReal)
  have hΦ_R_meas : Measurable Φ_R := measurable_pi_iff.mpr fun q ↦
    measurable_const.mul (measurable_brownianBridge_coord hW'_meas 1 (q : ℝ).toNNReal)
  have hΦ_eq : P.map Φ_L = P.map Φ_R := by
    let Q : ∀ I : Finset ℚ, Measure (∀ i : I, ℝ) := fun I ↦ (P.map Φ_L).map I.restrict
    have hQ_fin : ∀ I : Finset ℚ, IsFiniteMeasure (Q I) := fun I ↦ by
      dsimp [Q]; infer_instance
    have hlim_L : IsProjectiveLimit (P.map Φ_L) Q := fun _ ↦ rfl
    have hlim_R : IsProjectiveLimit (P.map Φ_R) Q := by
      intro I
      dsimp [Q]
      have hrest_meas : Measurable (I.restrict : (ℚ → ℝ) → (I → ℝ)) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
      rw [Measure.map_map hrest_meas hΦ_R_meas, Measure.map_map hrest_meas hΦ_L_meas]
      classical
      let J : Finset ℝ≥0 := I.image fun q : ℚ ↦ (q : ℝ).toNNReal
      let pull : (J → ℝ) → (I → ℝ) :=
        fun y i ↦ y ⟨(i.val : ℝ).toNNReal, Finset.mem_image_of_mem _ i.property⟩
      have hpull_meas : Measurable pull :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      have hcomp_L : I.restrict ∘ Φ_L =
          pull ∘ (fun ω (s : J) ↦ brownianBridge T W' (T * s) ω) := by
        ext ω i; rfl
      have hcomp_R : I.restrict ∘ Φ_R =
          pull ∘ (fun ω (s : J) ↦ Real.sqrt (T : ℝ) * brownianBridge 1 W' s ω) := by
        ext ω i; rfl
      have hid := identDistrib_restrict_brownianBridge_scaling hW'_pre hT J
      rw [hcomp_L, hcomp_R,
        ← AEMeasurable.map_map_of_aemeasurable hpull_meas.aemeasurable hid.aemeasurable_fst,
        ← AEMeasurable.map_map_of_aemeasurable hpull_meas.aemeasurable hid.aemeasurable_snd,
        hid.map_eq]
    exact hlim_L.unique hlim_R
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  refine Measure.ext_of_Iic (P.map (bridgeRunningMaxAbs T W'))
    (P.map (fun ω ↦ Real.sqrt (T : ℝ) * bridgeRunningMaxAbs 1 W' ω)) fun r ↦ ?_
  rw [Measure.map_apply hm_T' measurableSet_Iic, Measure.map_apply hm_1' measurableSet_Iic]
  let S : Set (ℚ → ℝ) :=
    ⋂ (q : ℚ), ⋂ (_ : (q : ℝ).toNNReal ≤ 1), {f : ℚ → ℝ | |f q| ≤ r}
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply q)) measurable_const
  have hpre_L : bridgeRunningMaxAbs T W' ⁻¹' Iic r = Φ_L ⁻¹' S := by
    ext ω
    simp only [mem_preimage, mem_Iic, S, mem_iInter, mem_ofPred_eq, Φ_L]
    exact bridgeRunningMaxAbs_le_iff_unit_rat (hW'_cont ω) hT r
  have hpre_R : (fun ω ↦ Real.sqrt (T : ℝ) * bridgeRunningMaxAbs 1 W' ω) ⁻¹' Iic r = Φ_R ⁻¹' S := by
    ext ω
    simp only [mem_preimage, mem_Iic, S, mem_iInter, mem_ofPred_eq, Φ_R]
    rw [← le_div_iff₀' hsqrt_pos, bridgeRunningMaxAbs_le_iff_unit_rat (hW'_cont ω) one_pos]
    refine forall_congr' fun q ↦ imp_congr_right fun _ ↦ ?_
    rw [one_mul, abs_mul, abs_of_pos hsqrt_pos, le_div_iff₀' hsqrt_pos]
  rw [hpre_L, hpre_R, ← Measure.map_apply hΦ_L_meas hS_meas, ← Measure.map_apply hΦ_R_meas hS_meas,
    hΦ_eq]

end DiffusiveScaling

/-! ### 3. Sub-Gaussian Tail Bounds for `bridgeRunningMaxAbs` -/

section BridgeTail

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Sub-Gaussian tail bound for `bridgeRunningMaxAbs` (pre-Brownian, strict inequality)**:
for `IsPreBrownianReal W P` with strongly measurable coordinates, everywhere-continuous paths,
`W 0 = 0`, `0 < T`, and `0 ≤ r`,
`P.real {ω | r < bridgeRunningMaxAbs T W ω} ≤ 4 * exp (-r ^ 2 / (8 * T))`. -/
theorem IsPreBrownianReal.measureReal_lt_bridgeRunningMaxAbs_le (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t)) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {T : ℝ≥0} (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < bridgeRunningMaxAbs T W ω} ≤
      4 * Real.exp (-r ^ 2 / (8 * (T : ℝ))) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hsub : {ω | r < bridgeRunningMaxAbs T W ω} ⊆
      {ω | r / 2 < incrementRunningMaxAbs W 0 T ω} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω ⊢
    have hcomp := bridgeRunningMaxAbs_le_two_mul_incrementRunningMaxAbs (hcont ω) (h0 ω) T
    linarith
  have htail := hW.measureReal_lt_incrementRunningMaxAbs_le hmeas hcont hT (r := r / 2)
    (by linarith)
  have halg : -(r / 2) ^ 2 / (2 * ((T : ℝ) - ((0 : ℝ≥0) : ℝ))) = -r ^ 2 / (8 * (T : ℝ)) := by
    simp; ring
  rw [halg] at htail
  exact (measureReal_mono hsub).trans htail

/-- **Sub-Gaussian tail bound for `bridgeRunningMaxAbs` (pre-Brownian, non-strict inequality)**. -/
theorem IsPreBrownianReal.measureReal_le_bridgeRunningMaxAbs_le (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t)) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {T : ℝ≥0} (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ bridgeRunningMaxAbs T W ω} ≤
      4 * Real.exp (-r ^ 2 / (8 * (T : ℝ))) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hsub : {ω | r ≤ bridgeRunningMaxAbs T W ω} ⊆
      {ω | r / 2 ≤ incrementRunningMaxAbs W 0 T ω} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω ⊢
    have hcomp := bridgeRunningMaxAbs_le_two_mul_incrementRunningMaxAbs (hcont ω) (h0 ω) T
    linarith
  have htail := hW.measureReal_le_incrementRunningMaxAbs_le hmeas hcont hT (r := r / 2)
    (by linarith)
  have halg : -(r / 2) ^ 2 / (2 * ((T : ℝ) - ((0 : ℝ≥0) : ℝ))) = -r ^ 2 / (8 * (T : ℝ)) := by
    simp; ring
  rw [halg] at htail
  exact (measureReal_mono hsub).trans htail

private lemma measureReal_bridgeRunningMaxAbs_set_le {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) (T : ℝ≥0)
    (S : Set ℝ) (r : ℝ)
    (hS : ∀ (W' : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W' P → (∀ t, StronglyMeasurable (W' t)) →
      (∀ ω, Continuous (W' · ω)) → (∀ ω, W' 0 ω = 0) →
      P.real {ω | bridgeRunningMaxAbs T W' ω ∈ S} ≤ 4 * Real.exp (-r ^ 2 / (8 * (T : ℝ)))) :
    P.real {ω | bridgeRunningMaxAbs T W ω ∈ S} ≤ 4 * Real.exp (-r ^ 2 / (8 * (T : ℝ))) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W', hW'_cont, hW'_zero, hW'_meas, hae⟩ :=
    isBrownianReal_exists_clean_bridge_version hW hmeas
  have hW'_pre : IsPreBrownianReal W' P :=
    hW.toIsPreBrownianReal.congr fun t ↦ hae.mono fun _ h ↦ h t
  have hset_ae : {ω | bridgeRunningMaxAbs T W ω ∈ S} =ᵐ[P]
      {ω | bridgeRunningMaxAbs T W' ω ∈ S} :=
    hae.mono fun ω hω ↦ by simp [bridgeRunningMaxAbs_eq_of_forall hω T]
  rw [measureReal_congr hset_ae]
  exact hS W' hW'_pre (fun t ↦ (hW'_meas t).stronglyMeasurable) hW'_cont hW'_zero

/-- **Sub-Gaussian tail bound for `bridgeRunningMaxAbs` (Brownian, strict inequality)**:
for `IsBrownianReal W P` with measurable coordinates, `0 < T`, and `0 ≤ r`,
`P.real {ω | r < bridgeRunningMaxAbs T W ω} ≤ 4 * exp (-r ^ 2 / (8 * T))`. -/
theorem IsBrownianReal.measureReal_lt_bridgeRunningMaxAbs_le (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) {T : ℝ≥0} (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < bridgeRunningMaxAbs T W ω} ≤
      4 * Real.exp (-r ^ 2 / (8 * (T : ℝ))) :=
  measureReal_bridgeRunningMaxAbs_set_le hW hmeas T (Ioi r) r
    fun _ hW' hm' hc' h0' ↦ hW'.measureReal_lt_bridgeRunningMaxAbs_le hm' hc' h0' hT hr

/-- **Sub-Gaussian tail bound for `bridgeRunningMaxAbs` (Brownian, non-strict inequality)**. -/
theorem IsBrownianReal.measureReal_le_bridgeRunningMaxAbs_le (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) {T : ℝ≥0} (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ bridgeRunningMaxAbs T W ω} ≤
      4 * Real.exp (-r ^ 2 / (8 * (T : ℝ))) :=
  measureReal_bridgeRunningMaxAbs_set_le hW hmeas T (Ici r) r
    fun _ hW' hm' hc' h0' ↦ hW'.measureReal_le_bridgeRunningMaxAbs_le hm' hc' h0' hT hr

/-- **Two-bridge union tail bound**: for two Brownian motions `W₁, W₂` under `P` with measurable
coordinates and horizons `t, u > 0`, for all `r ≥ 0`,
`P.real {ω | r ≤ bridgeRunningMaxAbs t W₁ ω ∨ r ≤ bridgeRunningMaxAbs u W₂ ω} ≤
  4 * exp (-r ^ 2 / (8 * t)) + 4 * exp (-r ^ 2 / (8 * u))`. -/
theorem IsBrownianReal.measureReal_bridgeRunningMaxAbs_union_le
    {W₁ W₂ : ℝ≥0 → Ω → ℝ} (hW₁ : IsBrownianReal W₁ P) (hW₂ : IsBrownianReal W₂ P)
    (hmeas₁ : ∀ s, Measurable (W₁ s)) (hmeas₂ : ∀ s, Measurable (W₂ s))
    {t u : ℝ≥0} (ht : 0 < t) (hu : 0 < u) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ bridgeRunningMaxAbs t W₁ ω ∨ r ≤ bridgeRunningMaxAbs u W₂ ω} ≤
      4 * Real.exp (-r ^ 2 / (8 * (t : ℝ))) + 4 * Real.exp (-r ^ 2 / (8 * (u : ℝ))) := by
  have := hW₁.isGaussianProcess.isProbabilityMeasure
  have hunion : {ω | r ≤ bridgeRunningMaxAbs t W₁ ω ∨ r ≤ bridgeRunningMaxAbs u W₂ ω} =
      {ω | r ≤ bridgeRunningMaxAbs t W₁ ω} ∪ {ω | r ≤ bridgeRunningMaxAbs u W₂ ω} := rfl
  rw [hunion]
  exact (measureReal_union_le _ _).trans (add_le_add
    (hW₁.measureReal_le_bridgeRunningMaxAbs_le hmeas₁ ht hr)
    (hW₂.measureReal_le_bridgeRunningMaxAbs_le hmeas₂ hu hr))

/-- **Two-bridge union tail bound in terms of `max t u`**. -/
theorem IsBrownianReal.measureReal_bridgeRunningMaxAbs_union_le_max
    {W₁ W₂ : ℝ≥0 → Ω → ℝ} (hW₁ : IsBrownianReal W₁ P) (hW₂ : IsBrownianReal W₂ P)
    (hmeas₁ : ∀ s, Measurable (W₁ s)) (hmeas₂ : ∀ s, Measurable (W₂ s))
    {t u : ℝ≥0} (ht : 0 < t) (hu : 0 < u) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ bridgeRunningMaxAbs t W₁ ω ∨ r ≤ bridgeRunningMaxAbs u W₂ ω} ≤
      8 * Real.exp (-r ^ 2 / (8 * max (t : ℝ) (u : ℝ))) := by
  have h1 := hW₁.measureReal_bridgeRunningMaxAbs_union_le hW₂ hmeas₁ hmeas₂ ht hu hr
  have hexp_le : ∀ {a : ℝ≥0}, 0 < a → a ≤ max t u →
      Real.exp (-r ^ 2 / (8 * (a : ℝ))) ≤ Real.exp (-r ^ 2 / (8 * max (t : ℝ) (u : ℝ))) := by
    intro a ha hle
    have ha_pos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr ha
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num))
  have hexp_t := hexp_le ht (le_max_left t u)
  have hexp_u := hexp_le hu (le_max_right t u)
  linarith

end BridgeTail

/-! ### 4. All-Rate Exponential Moment Bound and Polynomial Integrability -/

section ExponentialMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma lintegral_exp_mul_le_of_subgaussian_tail [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_nn : 0 ≤ᵐ[P] Z) (hZ_meas : AEMeasurable Z P)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 < v)
    (htail : ∀ r : ℝ, 0 ≤ r → P.real {ω | r < Z ω} ≤ A * Real.exp (-r ^ 2 / v))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ∂P ≤
      ENNReal.ofReal (1 + A * lam * Real.sqrt (Real.pi * v) * Real.exp (v * lam ^ 2 / 4)) := by
  have h1 : ∀ᵐ ω ∂P,
      Real.exp (lam * Z ω) = 1 + ∫ r in (0 : ℝ)..(Z ω), lam * Real.exp (lam * r) := by
    filter_upwards [hZ_nn] with ω hω
    have hprim : ∀ r ∈ uIcc (0 : ℝ) (Z ω),
        HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x)) (lam * Real.exp (lam * r)) r := by
      intro r _
      simpa [mul_comm] using (hasDerivAt_id r |>.const_mul lam).exp
    have hcont : ContinuousOn (fun r : ℝ ↦ lam * Real.exp (lam * r)) (uIcc 0 (Z ω)) :=
      (continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hcont.intervalIntegrable
    simp only [mul_zero, Real.exp_zero] at hftc
    linarith
  have h_eq_lint : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ∂P =
      1 + ∫⁻ ω, ENNReal.ofReal (∫ r in (0 : ℝ)..(Z ω), lam * Real.exp (lam * r)) ∂P := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ∂P
        = ∫⁻ ω, ENNReal.ofReal (1 + ∫ r in (0 : ℝ)..(Z ω), lam * Real.exp (lam * r)) ∂P :=
            lintegral_congr_ae (h1.mono fun ω h ↦ by dsimp only; rw [h])
      _ = ∫⁻ ω, (1 + ENNReal.ofReal (∫ r in (0 : ℝ)..(Z ω), lam * Real.exp (lam * r))) ∂P := by
            refine lintegral_congr_ae (hZ_nn.mono fun ω hω ↦ ?_)
            dsimp only
            have hω0 : (0 : ℝ) ≤ Z ω := hω
            rw [ENNReal.ofReal_add zero_le_one (intervalIntegral.integral_nonneg hω0
              fun r _ ↦ mul_nonneg hlam (Real.exp_pos _).le), ENNReal.ofReal_one]
      _ = (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) +
            ∫⁻ ω, ENNReal.ofReal (∫ r in (0 : ℝ)..(Z ω), lam * Real.exp (lam * r)) ∂P :=
            lintegral_add_left measurable_const _
      _ = 1 + ∫⁻ ω, ENNReal.ofReal (∫ r in (0 : ℝ)..(Z ω), lam * Real.exp (lam * r)) ∂P := by
            simp
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul P hZ_nn hZ_meas
    (g := fun r : ℝ ↦ lam * Real.exp (lam * r))
    (fun t _ ↦ (continuous_const.mul
      (continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    (Eventually.of_forall fun r ↦ mul_nonneg hlam (Real.exp_pos _).le)
  have htail_lint :
      ∫⁻ r in Ioi (0 : ℝ), P {ω | r < Z ω} * ENNReal.ofReal (lam * Real.exp (lam * r)) ∂volume ≤
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (A * lam * Real.exp (lam * r - r ^ 2 / v)) ∂volume := by
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun r hr ↦ ?_)
    have hr0 : 0 ≤ r := le_of_lt hr
    have hP : P {ω | r < Z ω} = ENNReal.ofReal (P.real {ω | r < Z ω}) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [hP, ← ENNReal.ofReal_mul measureReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := mul_le_mul_of_nonneg_right (htail r hr0)
      (mul_nonneg hlam (Real.exp_pos (lam * r)).le)
    refine hm.trans_eq ?_
    rw [show lam * r - r ^ 2 / v = (-r ^ 2 / v) + lam * r by ring, Real.exp_add]
    ring
  have hsq : (fun r : ℝ ↦ A * lam * Real.exp (lam * r - r ^ 2 / v)) =
      fun r : ℝ ↦ (A * lam * Real.exp (v * lam ^ 2 / 4)) *
        Real.exp (-(1 / v) * (r - v * lam / 2) ^ 2) := by
    ext r
    rw [mul_assoc (A * lam), ← Real.exp_add]
    congr 2
    field_simp [hv.ne']
    ring
  have hgauss_int :
      IntegrableOn (fun r : ℝ ↦ A * lam * Real.exp (lam * r - r ^ 2 / v)) (Ioi 0) volume := by
    rw [hsq]
    exact (((integrable_exp_neg_mul_sq (one_div_pos.mpr hv)).comp_sub_right
      (v * lam / 2)).const_mul (A * lam * Real.exp (v * lam ^ 2 / 4))).integrableOn
  have hgauss_val : ∫ r in Ioi (0 : ℝ), A * lam * Real.exp (lam * r - r ^ 2 / v) ≤
      A * lam * Real.sqrt (Real.pi * v) * Real.exp (v * lam ^ 2 / 4) := by
    rw [hsq, integral_const_mul]
    have hcomp : ∫ r in Ioi (0 : ℝ), Real.exp (-(1 / v) * (r - v * lam / 2) ^ 2) =
        ∫ u in Ioi (-(v * lam / 2)), Real.exp (-(1 / v) * u ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have hsub : (Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-(1 / v) * (r - v * lam / 2) ^ 2)) =
          fun r ↦ (Ioi (-(v * lam / 2))).indicator (fun u ↦ Real.exp (-(1 / v) * u ^ 2))
            (r - v * lam / 2) := by
        ext r; simp only [Set.indicator, mem_Ioi]; split_ifs <;> first | rfl | linarith
      rw [hsub, MeasureTheory.integral_sub_right_eq_self _ (v * lam / 2)]
    have hle_full : ∫ u in Ioi (-(v * lam / 2)), Real.exp (-(1 / v) * u ^ 2) ≤
        ∫ u : ℝ, Real.exp (-(1 / v) * u ^ 2) :=
      setIntegral_le_integral (integrable_exp_neg_mul_sq (one_div_pos.mpr hv))
        (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
    rw [hcomp]
    calc (A * lam * Real.exp (v * lam ^ 2 / 4)) *
            ∫ u in Ioi (-(v * lam / 2)), Real.exp (-(1 / v) * u ^ 2)
        ≤ (A * lam * Real.exp (v * lam ^ 2 / 4)) * ∫ u : ℝ, Real.exp (-(1 / v) * u ^ 2) :=
            mul_le_mul_of_nonneg_left hle_full (by positivity)
      _ = (A * lam * Real.exp (v * lam ^ 2 / 4)) * Real.sqrt (Real.pi / (1 / v)) := by
            rw [integral_gaussian (1 / v)]
      _ = A * lam * Real.sqrt (Real.pi * v) * Real.exp (v * lam ^ 2 / 4) := by
            rw [one_div, div_inv_eq_mul]; ring
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ∂P
      = 1 + ∫⁻ ω, ENNReal.ofReal (∫ r in (0 : ℝ)..(Z ω), lam * Real.exp (lam * r)) ∂P := h_eq_lint
    _ = 1 + ∫⁻ r in Ioi (0 : ℝ),
          P {ω | r < Z ω} * ENNReal.ofReal (lam * Real.exp (lam * r)) ∂volume := by
          rw [hlayer]
    _ ≤ 1 + ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (A * lam * Real.exp (lam * r - r ^ 2 / v)) ∂volume :=
          add_le_add_right htail_lint 1
    _ = 1 + ENNReal.ofReal (∫ r in Ioi (0 : ℝ), A * lam * Real.exp (lam * r - r ^ 2 / v)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hgauss_int
            (Eventually.of_forall fun _ ↦ by positivity)]
    _ ≤ 1 + ENNReal.ofReal (A * lam * Real.sqrt (Real.pi * v) * Real.exp (v * lam ^ 2 / 4)) :=
          add_le_add_right (ENNReal.ofReal_le_ofReal hgauss_val) 1
    _ = ENNReal.ofReal (1 + A * lam * Real.sqrt (Real.pi * v) * Real.exp (v * lam ^ 2 / 4)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]

/-- **All-rate exponential integrability from a sub-Gaussian tail**: if `Z : Ω → ℝ` is a.e.
nonnegative and `AEMeasurable` on a probability space `P`, and satisfies
`P.real {ω | r < Z ω} ≤ A * exp (-r ^ 2 / v)` for all `r ≥ 0` (`A ≥ 0`, `v > 0`), then
`exp (lam * Z)` is `P`-integrable for every `lam : ℝ`. -/
theorem integrable_exp_mul_of_subgaussian_tail [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_nn : 0 ≤ᵐ[P] Z) (hZ_meas : AEMeasurable Z P)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 < v)
    (htail : ∀ r : ℝ, 0 ≤ r → P.real {ω | r < Z ω} ≤ A * Real.exp (-r ^ 2 / v)) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * Z ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * Z ω)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
      hZ_meas |>.aestronglyMeasurable
  rcases le_or_gt 0 lam with hlam | hlam
  · refine ⟨hmeas, ?_⟩
    have hlint := lintegral_exp_mul_le_of_subgaussian_tail hZ_nn hZ_meas hA hv htail hlam
    have hfin : (∫⁻ ω, ‖Real.exp (lam * Z ω)‖ₑ ∂P) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ∂P := by
      refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    rw [hasFiniteIntegral_def, hfin]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  · refine Integrable.of_bound hmeas 1 ?_
    filter_upwards [hZ_nn] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hlam.le hω

/-- **All-rate layer-cake exponential moment bound from a sub-Gaussian tail**: for `Z : Ω → ℝ`
a.e. nonnegative and `AEMeasurable` on a probability space `P` with
`P.real {ω | r < Z ω} ≤ A * exp (-r ^ 2 / v)` (`A ≥ 0`, `v > 0`), and every `lam ≥ 0`,
`∫ ω, exp (lam * Z ω) ∂P ≤ 1 + A * lam * √(π * v) * exp (v * lam ^ 2 / 4)`. -/
theorem integral_exp_mul_le_of_subgaussian_tail [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_nn : 0 ≤ᵐ[P] Z) (hZ_meas : AEMeasurable Z P)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 < v)
    (htail : ∀ r : ℝ, 0 ≤ r → P.real {ω | r < Z ω} ≤ A * Real.exp (-r ^ 2 / v))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (lam * Z ω) ∂P ≤
      1 + A * lam * Real.sqrt (Real.pi * v) * Real.exp (v * lam ^ 2 / 4) := by
  have hint := integrable_exp_mul_of_subgaussian_tail hZ_nn hZ_meas hA hv htail lam
  have hlint := lintegral_exp_mul_le_of_subgaussian_tail hZ_nn hZ_meas hA hv htail hlam
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

/-- **Exponential integrability of `bridgeRunningMaxAbs T W`** for all rates `lam : ℝ` under
`IsBrownianReal W P` with measurable coordinates. -/
theorem IsBrownianReal.integrable_exp_mul_bridgeRunningMaxAbs {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) (T : ℝ≥0) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * bridgeRunningMaxAbs T W ω)) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · simp [bridgeRunningMaxAbs_zero_horizon]
  · have hZ_nn : 0 ≤ᵐ[P] bridgeRunningMaxAbs T W :=
      hW.cont.mono fun _ hcont ↦ bridgeRunningMaxAbs_nonneg hcont T
    exact integrable_exp_mul_of_subgaussian_tail hZ_nn (aemeasurable_bridgeRunningMaxAbs hW hmeas T)
      (by norm_num) (by positivity : 0 < 8 * (T : ℝ))
      (fun r hr ↦ hW.measureReal_lt_bridgeRunningMaxAbs_le hmeas hT hr) lam

/-- **All-rate exponential moment bound for `bridgeRunningMaxAbs T W`**: under
`IsBrownianReal W P` with measurable coordinates, for every `T : ℝ≥0` and `lam ≥ 0`,
`∫ ω, exp (lam * bridgeRunningMaxAbs T W ω) ∂P ≤
  1 + 4 * lam * √(8 * π * T) * exp (2 * T * lam ^ 2)`. -/
theorem IsBrownianReal.integral_exp_mul_bridgeRunningMaxAbs_le {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) (T : ℝ≥0) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (lam * bridgeRunningMaxAbs T W ω) ∂P ≤
      1 + 4 * lam * Real.sqrt (8 * Real.pi * (T : ℝ)) * Real.exp (2 * (T : ℝ) * lam ^ 2) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · simp [bridgeRunningMaxAbs_zero_horizon]
  · have hZ_nn : 0 ≤ᵐ[P] bridgeRunningMaxAbs T W :=
      hW.cont.mono fun _ hcont ↦ bridgeRunningMaxAbs_nonneg hcont T
    have hbd := integral_exp_mul_le_of_subgaussian_tail hZ_nn
      (aemeasurable_bridgeRunningMaxAbs hW hmeas T) (by norm_num)
      (by positivity : 0 < 8 * (T : ℝ))
      (fun r hr ↦ hW.measureReal_lt_bridgeRunningMaxAbs_le hmeas hT hr) hlam
    refine hbd.trans_eq ?_
    have h1 : Real.pi * (8 * (T : ℝ)) = 8 * Real.pi * (T : ℝ) := by ring
    have h2 : 8 * (T : ℝ) * lam ^ 2 / 4 = 2 * (T : ℝ) * lam ^ 2 := by ring
    rw [h1, h2]

/-- **Polynomial integrability of `bridgeRunningMaxAbs T W`** of every order `m : ℕ` under
`IsBrownianReal W P` with measurable coordinates. -/
theorem IsBrownianReal.integrable_bridgeRunningMaxAbs_pow {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) (T : ℝ≥0) (m : ℕ) :
    Integrable (fun ω ↦ bridgeRunningMaxAbs T W ω ^ m) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hexp := hW.integrable_exp_mul_bridgeRunningMaxAbs hmeas T 1
  have hmeas_pow : AEStronglyMeasurable (fun ω ↦ bridgeRunningMaxAbs T W ω ^ m) P :=
    ((aemeasurable_bridgeRunningMaxAbs hW hmeas T).pow_const m).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂P, ‖bridgeRunningMaxAbs T W ω ^ m‖ ≤
      ‖(m.factorial : ℝ) * Real.exp (1 * bridgeRunningMaxAbs T W ω)‖ := by
    filter_upwards [hW.cont] with ω hcont
    have hnn : 0 ≤ bridgeRunningMaxAbs T W ω := bridgeRunningMaxAbs_nonneg hcont T
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn m),
      Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
    have hpow := Real.pow_div_factorial_le_exp (bridgeRunningMaxAbs T W ω) hnn m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    exact (div_le_iff₀' hfac).mp hpow
  exact (hexp.const_mul (m.factorial : ℝ)).mono hmeas_pow hbound

end ExponentialMoments

/-! ### 5. Domain-Authentic `[Nontrivial]` Wiener-Space Witness -/

section Witnesses

/-- **Domain-authentic `[Nontrivial]` witness for Brownian bridge scaling, sub-Gaussian tail,
exponential moment bound, and nondegeneracy** on `stdWienerInfinitePi` with `gluedWienerProcess`:
exhibits diffusive scaling `IdentDistrib` at `T = 4`, the sub-Gaussian tail bound at `r = 1`,
the exponential moment bound at `lam = 1`, and strict positivity
`0 < stdWienerInfinitePi.real {ω | 0 < bridgeRunningMaxAbs 1 gluedWienerProcess ω}`. -/
theorem exists_gluedWiener_bridgeRunningMaxAbs_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IdentDistrib (bridgeRunningMaxAbs 4 gluedWienerProcess)
        (fun ω ↦ 2 * bridgeRunningMaxAbs 1 gluedWienerProcess ω)
        stdWienerInfinitePi stdWienerInfinitePi ∧
      stdWienerInfinitePi.real {ω | 1 < bridgeRunningMaxAbs 4 gluedWienerProcess ω} ≤
        4 * Real.exp (-1 / 32) ∧
      (∫ ω, Real.exp (bridgeRunningMaxAbs 1 gluedWienerProcess ω) ∂stdWienerInfinitePi) ≤
        1 + 4 * Real.sqrt (8 * Real.pi) * Real.exp 2 ∧
      0 < stdWienerInfinitePi.real {ω | 0 < bridgeRunningMaxAbs 1 gluedWienerProcess ω} := by
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  have hmeas : ∀ t, Measurable (gluedWienerProcess t) := measurable_gluedWienerProcess
  have h4 : (0 : ℝ≥0) < 4 := by norm_num
  have h1 : (0 : ℝ≥0) < 1 := by norm_num
  have hscale := identDistrib_bridgeRunningMaxAbs_scaling hB hmeas h4
  have hsqrt4 : Real.sqrt ((4 : ℝ≥0) : ℝ) = 2 := by
    rw [NNReal.coe_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  rw [hsqrt4] at hscale
  have htail := hB.measureReal_lt_bridgeRunningMaxAbs_le hmeas h4 (r := 1) zero_le_one
  rw [show (4 : ℝ) * Real.exp (-(1 : ℝ) ^ 2 / (8 * ((4 : ℝ≥0) : ℝ))) = 4 * Real.exp (-1 / 32) by
    congr 2; norm_num] at htail
  have hexp := hB.integral_exp_mul_bridgeRunningMaxAbs_le hmeas 1 (lam := 1) zero_le_one
  simp only [one_mul, NNReal.coe_one, mul_one, one_pow] at hexp
  have hpos :
      0 < stdWienerInfinitePi.real {ω | 0 < bridgeRunningMaxAbs 1 gluedWienerProcess ω} := by
    have hlaw := hasLaw_brownianBridge_of_le hB.toIsPreBrownianReal (T := 1) (t := 1 / 2) h1
      (by norm_num)
    let v : ℝ≥0 :=
      ⟨((1 / 2 : ℝ≥0) : ℝ) * (1 - ((1 / 2 : ℝ≥0) : ℝ) / ((1 : ℝ≥0) : ℝ)), by
        push_cast; norm_num⟩
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hv_real : (v : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hv0
      change ((1 / 2 : ℝ≥0) : ℝ) * (1 - ((1 / 2 : ℝ≥0) : ℝ) / ((1 : ℝ≥0) : ℝ)) = 0 at hv_real
      norm_num at hv_real
    have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv_ne
    have hzero_null :
        stdWienerInfinitePi {ω | brownianBridge 1 gluedWienerProcess (1 / 2) ω = 0} = 0 := by
      change stdWienerInfinitePi (brownianBridge 1 gluedWienerProcess (1 / 2) ⁻¹' {0}) = 0
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
        hlaw.map_eq, measure_singleton]
    have hcomp_null :
        stdWienerInfinitePi {ω | ¬ (0 < bridgeRunningMaxAbs 1 gluedWienerProcess ω)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) hzero_null
      have hle := le_bridgeRunningMaxAbs_of_mem_Icc (continuous_gluedWienerProcess ω)
        (t := 1 / 2) (T := 1) ⟨by norm_num, by norm_num⟩
      exact abs_nonpos_iff.mp (hle.trans (not_lt.mp hω))
    have hae : {ω | 0 < bridgeRunningMaxAbs 1 gluedWienerProcess ω} =ᵐ[stdWienerInfinitePi]
        univ := ae_eq_univ.mpr hcomp_null
    rw [measureReal_congr hae, probReal_univ]
    exact zero_lt_one
  exact ⟨inferInstance, hscale, htail, hexp, hpos⟩

end Witnesses

end ProbabilityTheory
