module

public import PaperLib.Probability.LevyProcess.OrnsteinUhlenbeckFlow
public import PaperLib.Probability.LevyProcess.OrnsteinUhlenbeckKernel

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Pathwise Lévy-Driven Ornstein–Uhlenbeck Laws and Markov Bridge

Bridges the pathwise càdlàg Ornstein–Uhlenbeck flow (`OrnsteinUhlenbeckFlow`) and the analytical
Markov transition kernels (`OrnsteinUhlenbeckKernel`) for any `IsLevyProcess` on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`):

1. **Infinite divisibility and exponential characteristic-function representation of
   `IsLevyProcess` marginals** (`IsLevyProcess.isInfinitelyDivisible_map`,
   `IsLevyProcess.charFun_map_eq_exp`).
2. **Pathwise Lévy-process innovation law, independence, and Markov transition bridge**
   (`IsLevyProcess.measurable_levyOUInnovation`, `IsLevyProcess.measurable_levyOUProcess`,
   `hasLaw_levyOUInnovation`, `indepFun_levyOUProcess_innovation`,
   `map_levyOUProcess_add_eq_bind`).

## Main declarations

* `ProbabilityTheory.IsLevyProcess.isInfinitelyDivisible_map`,
  `ProbabilityTheory.IsLevyProcess.charFun_map_eq_exp`: infinite divisibility and
  $\widehat{\mathbb{P} \circ L_t^{-1}}(z) = \exp(t \psi(z))$ for all $t \ge 0$.
* `ProbabilityTheory.IsLevyProcess.measurable_levyOUInnovation`,
  `ProbabilityTheory.IsLevyProcess.measurable_levyOUProcess`: measurability of pathwise
  innovations and OU trajectories.
* `ProbabilityTheory.hasLaw_levyOUInnovation`: exact distributional identification of the pathwise
  innovation $W_{s, t}$ with `levyOUInnovationMeasure`.
* `ProbabilityTheory.indepFun_levyOUProcess_innovation`: independence of $Y_s$ and $W_{s, t}$.
* `ProbabilityTheory.map_levyOUProcess_add_eq_bind`: Markov transition law
  $\mathbb{P} \circ Y_{s+t}^{-1} = (\mathbb{P} \circ Y_s^{-1}) \kappa_{\lambda, \mu_1, t}$.

## References

* Michael Grabchak, Piergiacomo Sabino, *Efficient Simulation of $p$-Tempered $\alpha$-Stable OU
  Processes*, arXiv:2203.00635 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace WithLp
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section PathwiseGridHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma ae_ne_singleton (c : ℝ) : ∀ᵐ u : ℝ ∂volume, u ≠ c :=
  ae_iff.mpr (by simp)

private lemma isCadlag_norm_bound {f : ℝ → E} (hf : IsCadlag (fun r : ℝ≥0 ↦ f r))
    {T : ℝ} (hT : 0 ≤ T) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc 0 T, ‖f u‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) ⟨T, hT⟩))).subset_closedBall 0
  refine ⟨max C 0, le_max_right _ _, fun u hu ↦ (le_max_left C 0).trans' ?_⟩
  have hmem : f u ∈ (fun r : ℝ≥0 ↦ f r) '' Icc 0 ⟨T, hT⟩ :=
    ⟨⟨u, hu.1⟩, ⟨NNReal.coe_le_coe.mp hu.1, NNReal.coe_le_coe.mp hu.2⟩, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hC hmem

private lemma tendsto_cadlag_right_step {f : ℝ → E} (hf : IsCadlag (fun r : ℝ≥0 ↦ f r))
    {s T u : ℝ} (hs : 0 ≤ s) (hTp : 0 < T) (hu0 : 0 ≤ u) :
    Tendsto (fun n : ℕ ↦ f (s + (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1))))
      atTop (𝓝 (f (s + u))) := by
  let r0 : ℝ≥0 := ⟨s + u, add_nonneg hs hu0⟩
  let r (n : ℕ) : ℝ≥0 := ⟨s + (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1)), by positivity⟩
  have hr_gt : ∀ n, r0 < r n := fun n ↦ by
    change s + u < s + (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1))
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hlt : u < (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1)) := by
      rw [lt_div_iff₀ hpos]
      simpa [Nat.cast_add, Nat.cast_one] using
        (div_lt_iff₀ hTp).mp (Nat.lt_floor_add_one (u * (n + 1) / T))
    linarith
  have hr_tend : Tendsto r atTop (𝓝[>] r0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨NNReal.tendsto_coe.mp ?_, Eventually.of_forall hr_gt⟩
    have h1 : Tendsto (fun n : ℕ ↦ (s + u) + T / (n + 1 : ℝ)) atTop (𝓝 ((s + u) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n ↦ (hr_gt n).le) fun n ↦ ?_
    change s + (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1)) ≤ (s + u) + T / (n + 1)
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hfl : (⌊u * (n + 1) / T⌋₊ : ℝ) * T ≤ u * (n + 1) :=
      (le_div_iff₀ hTp).mp (Nat.floor_le (by positivity))
    have hdiv : (((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T / (n + 1)) ≤ u + T / (n + 1) := by
      rw [div_le_iff₀ hpos]
      calc ((⌊u * (n + 1) / T⌋₊ + 1 : ℕ) : ℝ) * T
          = (⌊u * (n + 1) / T⌋₊ : ℝ) * T + T := by push_cast; ring
        _ ≤ u * (n + 1) + T := by linarith
        _ = (u + T / (n + 1)) * (n + 1) := by field_simp
    linarith
  exact (hf.isRightContinuous r0).tendsto.comp hr_tend

private lemma grid_step_eq_floor {α : Type*} [AddCommMonoid α] (g : ℕ → α) {T u : ℝ}
    (hTp : 0 < T) (hu0 : 0 ≤ u) (huT : u < T) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (Ico ((k : ℝ) * T / (n + 1)) (((k + 1 : ℕ) : ℝ) * T / (n + 1))).indicator
        (fun _ ↦ g k) u) = g ⌊u * (n + 1) / T⌋₊ := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  set k₀ := ⌊u * (n + 1) / T⌋₊
  have hk₀_lt : k₀ < n + 1 := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ hTp]; push_cast; nlinarith
  have hk₀_mem : u ∈ Ico ((k₀ : ℝ) * T / (n + 1)) (((k₀ + 1 : ℕ) : ℝ) * T / (n + 1)) := by
    refine ⟨(div_le_iff₀ hpos).mpr ((le_div_iff₀ hTp).mp (Nat.floor_le (by positivity))),
      (lt_div_iff₀ hpos).mpr ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using
      (div_lt_iff₀ hTp).mp (Nat.lt_floor_add_one (u * (n + 1) / T))
  rw [Finset.sum_eq_single k₀]
  · exact Set.indicator_of_mem hk₀_mem _
  · intro k _ hne
    refine Set.indicator_of_notMem (fun hku ↦ hne ?_) _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((k + 1 : ℕ) : ℝ) * T / (n + 1) ≤ (k₀ : ℝ) * T / (n + 1) := by
        gcongr; exact_mod_cast hlt
      linarith [hku.2, hk₀_mem.1]
    · have : ((k₀ + 1 : ℕ) : ℝ) * T / (n + 1) ≤ (k : ℝ) * T / (n + 1) := by
        gcongr; exact_mod_cast hgt
      linarith [hk₀_mem.2, hku.1]
  · intro hk₀; exact absurd (Finset.mem_range.mpr hk₀_lt) hk₀

private lemma integral_lam_exp_sub (lam a b t : ℝ) :
    ∫ u in a..b, lam * Real.exp (-lam * (t - u)) =
      Real.exp (-lam * (t - b)) - Real.exp (-lam * (t - a)) := by
  have hd : ∀ u ∈ uIcc a b,
      HasDerivAt (fun u ↦ Real.exp (-lam * (t - u))) (lam * Real.exp (-lam * (t - u))) u :=
    fun u _ ↦ by
      simpa [mul_comm] using (((hasDerivAt_const u t).sub (hasDerivAt_id u)).const_mul (-lam)).exp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable a b)

end PathwiseGridHelpers

/-! ### Infinite divisibility of `IsLevyProcess` marginals -/

section LevyMarginalInfDiv

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
  {L : ℝ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma convolutionPower_map_levyProcess (h : IsLevyProcess P L) {δ : ℝ} (hδ : 0 ≤ δ)
    (k : ℕ) : (P.map (L δ)).convolutionPower k = P.map (L ((k : ℝ) * δ)) := by
  have := h.isProbabilityMeasure
  have hmδ : Measurable (L δ) := h.measurable_eval hδ
  have : IsProbabilityMeasure (P.map (L δ)) :=
    (Measure.isProbabilityMeasure_map_iff hmδ.aemeasurable).mpr inferInstance
  induction k with
  | zero =>
    rw [Measure.convolutionPower_zero, Nat.cast_zero, zero_mul,
      show L 0 = fun _ ↦ 0 from funext h.zero_apply, Measure.map_const, measure_univ, one_smul]
  | succ k ih =>
    have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ
    have hk1δ : 0 ≤ ((k + 1 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
    have hmk := h.measurable_eval hkδ
    have hmk1 := h.measurable_eval hk1δ
    have : IsProbabilityMeasure (P.map (L ((k : ℝ) * δ))) :=
      (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map (L (((k + 1 : ℕ) : ℝ) * δ))) :=
      (Measure.isProbabilityMeasure_map_iff hmk1.aemeasurable).mpr inferInstance
    rw [Measure.convolutionPower_succ, ih]
    refine Measure.ext_of_charFun <| funext fun z ↦ ?_
    set a : ℝ≥0 := ⟨(k : ℝ) * δ, hkδ⟩
    set b : ℝ≥0 := ⟨((k + 1 : ℕ) : ℝ) * δ, hk1δ⟩
    have hab_r : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
    have hind : IndepFun (L ((k : ℝ) * δ))
        (fun ω ↦ L (((k + 1 : ℕ) : ℝ) * δ) ω - L ((k : ℝ) * δ) ω) P :=
      h.hasIndepIncrements.indepFun_eval_sub (r := (0 : ℝ≥0)) (s := a) (t := b)
        (NNReal.zero_le_coe) hab_r h.isLevyProcessInProb.ae_zero
    have hsum : L (((k + 1 : ℕ) : ℝ) * δ) =
        fun ω ↦ L ((k : ℝ) * δ) ω + (L (((k + 1 : ℕ) : ℝ) * δ) - L ((k : ℝ) * δ)) ω := by
      funext ω; simp
    have hstat : P.map (fun ω ↦ L (((k + 1 : ℕ) : ℝ) * δ) ω - L ((k : ℝ) * δ) ω) =
        P.map (L δ) := by
      rw [h.map_sub_eq hkδ hab_r]; congr 2; push_cast; ring
    have hchar := congrFun (hind.charFun_map_fun_add_eq_mul hmk.aemeasurable
      (hmk1.sub hmk).aemeasurable) z
    simp only [Pi.mul_apply] at hchar
    rw [charFun_conv, hsum, hchar]
    congr 1
    exact (congrFun (congrArg charFun hstat) z).symm

/-- Every marginal `P.map (L t)` (`t ≥ 0`) of a càdlàg Lévy process on $\mathbb{R}^d$ is
infinitely divisible. -/
theorem IsLevyProcess.isInfinitelyDivisible_map (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) :
    IsInfinitelyDivisible (P.map (L t)) := by
  have := h.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff (h.measurable_eval ht).aemeasurable).mpr
    inferInstance, fun n hn ↦ ?_⟩
  have htn : 0 ≤ t / (n : ℝ) := div_nonneg ht (Nat.cast_nonneg n)
  refine ⟨P.map (L (t / (n : ℝ))),
    (Measure.isProbabilityMeasure_map_iff (h.measurable_eval htn).aemeasurable).mpr inferInstance,
    ?_⟩
  rw [convolutionPower_map_levyProcess h htn n, mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn.ne')]

private lemma norm_cexp_mul_I_sub_one_le_four (θ : ℝ) (hθ : |θ| ≤ 1) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 4 * |θ| := by
  have hnorm : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hθ
  have h1 := Complex.norm_exp_sub_one_sub_id_le hnorm
  have h2 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤
      ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ + ‖(θ : ℂ) * Complex.I‖ := by
    simpa using norm_add_le (Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I)
      ((θ : ℂ) * Complex.I)
  have h3 : ‖(θ : ℂ) * Complex.I‖ = |θ| := by simp [Complex.norm_real, Real.norm_eq_abs]
  rw [h3] at h1 h2; nlinarith [abs_nonneg θ]

/-- Exponential representation of the characteristic function of a Lévy process marginal:
$\widehat{P \circ L_t^{-1}}(z) = \exp(t \psi(z))$, where $\psi$ is the canonical continuous
logarithm of $\widehat{P \circ L_1^{-1}}$. -/
theorem IsLevyProcess.charFun_map_eq_exp (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map (L t)) z =
      Complex.exp ((t : ℂ) * (h.isInfinitelyDivisible_map zero_le_one).logCharFun z) := by
  have := h.isProbabilityMeasure
  set h1 := h.isInfinitelyDivisible_map zero_le_one
  have hrat : ∀ m n : ℕ, charFun (P.map (L ((m : ℝ) / (n + 1 : ℝ)))) z =
      Complex.exp ((((m : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ) * h1.logCharFun z) := fun m n ↦ by
    have hδ : 0 ≤ 1 / (n + 1 : ℝ) := by positivity
    have : IsProbabilityMeasure (P.map (L (1 / (n + 1 : ℝ)))) :=
      (Measure.isProbabilityMeasure_map_iff (h.measurable_eval hδ).aemeasurable).mpr inferInstance
    have hroot : (P.map (L (1 / (n + 1 : ℝ)))).convolutionPower (n + 1) = P.map (L 1) := by
      rw [convolutionPower_map_levyProcess h hδ (n + 1)]; congr 2; push_cast; field_simp
    have hpow_m : (P.map (L (1 / (n + 1 : ℝ)))).convolutionPower m =
        P.map (L ((m : ℝ) / (n + 1 : ℝ))) := by
      rw [convolutionPower_map_levyProcess h hδ m]; congr 2; ring
    rw [← hpow_m, Measure.charFun_convolutionPower,
      h1.charFun_root_eq_exp_div (Nat.succ_pos n) hroot z, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have hcont_t : Tendsto (fun s : ℝ ↦ charFun (P.map (L s)) z) (𝓝[Ici 0] t)
      (𝓝 (charFun (P.map (L t)) z)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    set δ : ℝ := min 1 (ε / 8) / (‖z‖ + 1)
    have hδ_pos : 0 < δ := by positivity
    have htend_real : Tendsto (fun s : ℝ ↦ (P {ω | δ < ‖L s ω - L t ω‖}).toReal)
        (𝓝[Ici 0] t) (𝓝 0) := by
      change Tendsto (ENNReal.toReal ∘ fun s : ℝ ↦ P {ω | δ < ‖L s ω - L t ω‖})
        (𝓝[Ici 0] t) (𝓝 (0 : ℝ≥0∞).toReal)
      exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (h.tendsto_measure_norm_sub_gt ht hδ_pos)
    filter_upwards [self_mem_nhdsWithin,
      (Metric.tendsto_nhds.mp htend_real) (ε / 4) (by positivity)] with s hs hPs
    rw [Real.dist_0_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at hPs
    have hms := h.measurable_eval hs; have hmt := h.measurable_eval ht
    have hexp_int : ∀ {X : Ω → Euc d}, Measurable X →
        Integrable (fun ω ↦ Complex.exp ((⟪X ω, z⟫ : ℂ) * Complex.I)) P := fun hX ↦
      Integrable.of_bound (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp ((continuous_id.inner
          continuous_const).measurable.comp hX)).mul_const Complex.I)).aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by simp [Complex.norm_exp_ofReal_mul_I])
    rw [dist_eq_norm, charFun_apply, charFun_apply, integral_map hms.aemeasurable (by fun_prop),
      integral_map hmt.aemeasurable (by fun_prop), ← integral_sub (hexp_int hms) (hexp_int hmt)]
    have hpos : (0 : ℝ) < ‖z‖ + 1 := by positivity
    have hδz_le1 : δ * ‖z‖ ≤ 1 := by
      calc min 1 (ε / 8) / (‖z‖ + 1) * ‖z‖
          ≤ 1 / (‖z‖ + 1) * (‖z‖ + 1) := mul_le_mul
            (div_le_div_of_nonneg_right (min_le_left _ _) hpos.le) (by linarith)
            (norm_nonneg z) (by positivity)
        _ = 1 := one_div_mul_cancel hpos.ne'
    have hpt : ∀ ω, ‖Complex.exp ((⟪L s ω, z⟫ : ℂ) * Complex.I) -
        Complex.exp ((⟪L t ω, z⟫ : ℂ) * Complex.I)‖ ≤
        4 * (δ * ‖z‖) + 2 * ({ω | δ < ‖L s ω - L t ω‖}.indicator (1 : Ω → ℝ) ω) := fun ω ↦ by
      by_cases hω : δ < ‖L s ω - L t ω‖
      · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
        have hle2 : ‖Complex.exp ((⟪L s ω, z⟫ : ℂ) * Complex.I) -
            Complex.exp ((⟪L t ω, z⟫ : ℂ) * Complex.I)‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by simp [Complex.norm_exp_ofReal_mul_I]; norm_num)
        linarith [mul_nonneg hδ_pos.le (norm_nonneg z)]
      · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
        have hfactor : Complex.exp ((⟪L s ω, z⟫ : ℂ) * Complex.I) -
            Complex.exp ((⟪L t ω, z⟫ : ℂ) * Complex.I) =
            Complex.exp ((⟪L t ω, z⟫ : ℂ) * Complex.I) *
              (Complex.exp ((⟪L s ω - L t ω, z⟫ : ℂ) * Complex.I) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_left]; congr 2; push_cast; ring
        have habs : |⟪L s ω - L t ω, z⟫| ≤ δ * ‖z‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (not_lt.mp hω) (norm_nonneg z))
        rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact (norm_cexp_mul_I_sub_one_le_four _ (habs.trans hδz_le1)).trans (by linarith)
    have hmeas_set : MeasurableSet {ω | δ < ‖L s ω - L t ω‖} :=
      measurableSet_lt measurable_const (hms.sub hmt).norm
    have hi_ind : Integrable
        (fun ω ↦ 2 * ({ω | δ < ‖L s ω - L t ω‖}.indicator (1 : Ω → ℝ) ω)) P :=
      ((integrable_const (1 : ℝ)).indicator hmeas_set).const_mul 2
    have hnorm_le : ‖∫ ω, (Complex.exp ((⟪L s ω, z⟫ : ℂ) * Complex.I) -
        Complex.exp ((⟪L t ω, z⟫ : ℂ) * Complex.I)) ∂P‖ ≤
        4 * (δ * ‖z‖) + 2 * (P {ω | δ < ‖L s ω - L t ω‖}).toReal := by
      calc _ ≤ ∫ ω, ‖Complex.exp ((⟪L s ω, z⟫ : ℂ) * Complex.I) -
            Complex.exp ((⟪L t ω, z⟫ : ℂ) * Complex.I)‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (4 * (δ * ‖z‖) +
              2 * ({ω | δ < ‖L s ω - L t ω‖}.indicator (1 : Ω → ℝ) ω)) ∂P :=
            integral_mono ((hexp_int hms).sub (hexp_int hmt)).norm
              ((integrable_const _).add hi_ind) hpt
        _ = 4 * (δ * ‖z‖) + 2 * (P {ω | δ < ‖L s ω - L t ω‖}).toReal := by
            rw [integral_add (integrable_const _) hi_ind, integral_const, probReal_univ,
              one_smul, integral_const_mul, integral_indicator_one hmeas_set, Measure.real]
    have hlt : min 1 (ε / 8) / (‖z‖ + 1) * ‖z‖ < ε / 8 := by
      calc min 1 (ε / 8) / (‖z‖ + 1) * ‖z‖
          ≤ (ε / 8) / (‖z‖ + 1) * ‖z‖ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (min_le_right _ _) hpos.le) (norm_nonneg z)
        _ < (ε / 8) / (‖z‖ + 1) * (‖z‖ + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 8 := div_mul_cancel₀ _ hpos.ne'
    linarith
  let q (n : ℕ) : ℝ := (⌊t * (n + 1 : ℝ)⌋₊ : ℝ) / (n + 1 : ℝ)
  have hq_tend : Tendsto q atTop (𝓝[Ici 0] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ mem_Ici.mpr (by positivity)⟩
    have hlow : Tendsto (fun n : ℕ ↦ t - 1 / (n + 1 : ℝ)) atTop (𝓝 (t - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_)
      (fun n ↦ ?_)
    · have hpos : (0 : ℝ) < n + 1 := by positivity
      rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
      linarith [Nat.lt_floor_add_one (t * (n + 1 : ℝ))]
    · exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (Nat.floor_le (by positivity))
  have hlhs : Tendsto (fun n ↦ Complex.exp (((q n : ℝ) : ℂ) * h1.logCharFun z)) atTop
      (𝓝 (charFun (P.map (L t)) z)) :=
    (hcont_t.comp hq_tend).congr fun n ↦ hrat ⌊t * (n + 1 : ℝ)⌋₊ n
  have hrhs : Tendsto (fun n ↦ Complex.exp (((q n : ℝ) : ℂ) * h1.logCharFun z)) atTop
      (𝓝 (Complex.exp ((t : ℂ) * h1.logCharFun z))) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto t
      ).comp (tendsto_nhds_of_tendsto_nhdsWithin hq_tend)
  exact tendsto_nhds_unique hlhs hrhs

end LevyMarginalInfDiv

/-! ### Pathwise Lévy-process law and Markov transition bridge -/

section PathwiseLawBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
  {L : ℝ → Ω → EuclideanSpace ℝ (Fin d)}

private def levyOUGridSum (lam : ℝ) (L : ℝ → Ω → Euc d) (s t : ℝ) (m : ℕ) (ω : Ω) : Euc d :=
  ∑ k : Fin (m + 1),
    Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))) •
      (L (s + (((k : ℕ) + 1 : ℕ) : ℝ) * t / (m + 1 : ℝ)) ω -
        L (s + (k : ℝ) * t / (m + 1 : ℝ)) ω)

private lemma abel_sum_increments {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → ℝ) (X : ℕ → E) (hX0 : X 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, (a k • (X (k + 1) - X k) + (a (k + 1) - a k) • X (k + 1)) =
      a n • X n := by
  induction n with
  | zero => simp [hX0]
  | succ n ih => rw [Finset.sum_range_succ, ih]; module

private lemma integral_grid_step_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (w : ℝ → ℝ) (hw : Continuous w) (g : ℕ → E) {T : ℝ} (hTp : 0 < T)
    (m : ℕ) :
    (∫ u in (0 : ℝ)..T, w u •
      ∑ k ∈ Finset.range (m + 1),
        (Ico ((k : ℝ) * T / (m + 1)) (((k + 1 : ℕ) : ℝ) * T / (m + 1))).indicator
          (fun _ ↦ g k) u) =
      ∑ k ∈ Finset.range (m + 1),
        (∫ u in ((k : ℝ) * T / (m + 1))..(((k + 1 : ℕ) : ℝ) * T / (m + 1)), w u) • g k := by
  let step : ℝ → E := fun u ↦ ∑ k ∈ Finset.range (m + 1),
    (Ico ((k : ℝ) * T / (m + 1)) (((k + 1 : ℕ) : ℝ) * T / (m + 1))).indicator (fun _ ↦ g k) u
  have hsm : StronglyMeasurable step :=
    Finset.stronglyMeasurable_fun_sum (Finset.range (m + 1)) fun k _ ↦
      stronglyMeasurable_const.indicator (measurableSet_Ico : MeasurableSet (Ico (_ : ℝ) _))
  have hstep_int : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ w u • step u) volume a b := fun a b ↦ by
    obtain ⟨K, hK⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
      hw.continuousOn
    have hion : IntegrableOn (fun u ↦ w u • step u) (uIcc a b) volume :=
      (integrableOn_const (μ := (volume : Measure ℝ)) (s := uIcc a b)
        (C := max K 0 * ∑ k ∈ Finset.range (m + 1), ‖g k‖) (by simp)).mono'
        (hw.aestronglyMeasurable.smul hsm.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_uIcc).mpr (Eventually.of_forall fun u hu ↦ by
          rw [norm_smul]
          exact mul_le_mul ((hK u hu).trans (le_max_left K 0))
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_indicator_le_norm_self _ _))
            (norm_nonneg _) (le_max_right K 0)))
    exact hion.intervalIntegrable
  have hrec : ∀ j ≤ m + 1,
      (∫ u in (0 : ℝ)..((j : ℝ) * T / (m + 1)), w u • step u) =
        ∑ k ∈ Finset.range j,
          (∫ u in ((k : ℝ) * T / (m + 1))..(((k + 1 : ℕ) : ℝ) * T / (m + 1)), w u) • g k := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hstep_int 0 ((j : ℝ) * T / (m + 1)))
        (hstep_int ((j : ℝ) * T / (m + 1)) (((j + 1 : ℕ) : ℝ) * T / (m + 1))),
        ih (Nat.le_of_succ_le hj), Finset.sum_range_succ, add_right_inj,
        ← intervalIntegral.integral_smul_const]
      set a := (j : ℝ) * T / (m + 1)
      set b := ((j + 1 : ℕ) : ℝ) * T / (m + 1)
      have hab : a < b := by
        dsimp [a, b]; refine div_lt_div_of_pos_right ?_ (by positivity); push_cast; nlinarith
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hab.le]
      filter_upwards [ae_ne_singleton b] with u hub hu
      have hub_lt : u < b := lt_of_le_of_ne hu.2 hub
      have huT : u < T := by
        refine hub_lt.trans_le ?_; dsimp [b]; rw [div_le_iff₀ (by positivity)]
        have : ((j + 1 : ℕ) : ℝ) ≤ m + 1 := by exact_mod_cast hj
        nlinarith
      have hu0 : 0 ≤ u := (by positivity : 0 ≤ a).trans hu.1.le
      have hfl : ⌊u * (m + 1) / T⌋₊ = j := by
        refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
        · have := (div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)).mp hu.1.le
          exact (le_div_iff₀ hTp).mpr (by linarith)
        · have := (lt_div_iff₀ (by positivity : (0 : ℝ) < m + 1)).mp hub_lt
          exact (div_lt_iff₀ hTp).mpr (by push_cast at this ⊢; linarith)
      rw [show step u = g ⌊u * (m + 1) / T⌋₊ from grid_step_eq_floor g hTp hu0 huT m, hfl]
  have htop := hrec (m + 1) le_rfl
  rwa [show ((m + 1 : ℕ) : ℝ) * T / (m + 1) = T by push_cast; field_simp] at htop

omit [MeasurableSpace Ω] in
private lemma tendsto_levyOUGridSum (lam : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {ω : Ω}
    (hL : IsCadlag (fun r : ℝ≥0 ↦ L r ω)) :
    Tendsto (fun m ↦ levyOUGridSum lam L s t m ω) atTop (𝓝 (levyOUInnovation lam L s t ω)) := by
  rcases ht.eq_or_lt with rfl | htp
  · simp [levyOUGridSum]
  · have hrew : ∀ m : ℕ, levyOUGridSum lam L s t m ω =
        (L (s + t) ω - L s ω) -
          lam • ∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u)) •
            ∑ k ∈ Finset.range (m + 1),
              (Ico ((k : ℝ) * t / (m + 1)) (((k + 1 : ℕ) : ℝ) * t / (m + 1))).indicator
                (fun _ ↦ L (s + (((k + 1 : ℕ) : ℝ) * t / (m + 1))) ω - L s ω) u := fun m ↦ by
      let a (k : ℕ) : ℝ := Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ)))
      let X (k : ℕ) : Euc d := L (s + (k : ℝ) * t / (m + 1 : ℝ)) ω - L s ω
      have habel := abel_sum_increments a X (by simp [X]) (m + 1)
      have hm_eq : ((m + 1 : ℕ) : ℝ) * t / (m + 1 : ℝ) = t := by push_cast; field_simp
      have haN : a (m + 1) = 1 := by dsimp [a]; rw [hm_eq, sub_self, mul_zero, Real.exp_zero]
      have hXN : X (m + 1) = L (s + t) ω - L s ω := by dsimp [X]; rw [hm_eq]
      rw [haN, one_smul, hXN, Finset.sum_add_distrib] at habel
      have hgrid : levyOUGridSum lam L s t m ω =
          ∑ k ∈ Finset.range (m + 1), a k • (X (k + 1) - X k) := by
        rw [levyOUGridSum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [a, X]; rw [sub_sub_sub_cancel_right]
      rw [integral_grid_step_sum (fun u ↦ Real.exp (-lam * (t - u))) (by fun_prop) _ htp m,
        Finset.smul_sum]
      have hparts : (∑ k ∈ Finset.range (m + 1),
          lam • (∫ u in ((k : ℝ) * t / (m + 1))..(((k + 1 : ℕ) : ℝ) * t / (m + 1)),
            Real.exp (-lam * (t - u))) • (L (s + (((k + 1 : ℕ) : ℝ) * t / (m + 1))) ω - L s ω)) =
          ∑ k ∈ Finset.range (m + 1), (a (k + 1) - a k) • X (k + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, ← intervalIntegral.integral_const_mul, integral_lam_exp_sub]
      rw [hgrid, hparts]; exact eq_sub_of_add_eq habel
    simp_rw [hrew, levyOUInnovation_apply]
    refine tendsto_const_nhds.sub (Tendsto.const_smul ?_ lam)
    obtain ⟨M, hM0, hM⟩ := isCadlag_norm_bound (f := fun r ↦ L r ω) hL (add_nonneg hs ht)
    let F (m : ℕ) (u : ℝ) : Euc d :=
      Real.exp (-lam * (t - u)) •
        ∑ k ∈ Finset.range (m + 1),
          (Ico ((k : ℝ) * t / (m + 1)) (((k + 1 : ℕ) : ℝ) * t / (m + 1))).indicator
            (fun _ ↦ L (s + (((k + 1 : ℕ) : ℝ) * t / (m + 1))) ω - L s ω) u
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.exp (|lam| * t) * (2 * M)) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun m ↦ ?_
      have hstep_sm : StronglyMeasurable (fun u : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
          (Ico ((k : ℝ) * t / (m + 1)) (((k + 1 : ℕ) : ℝ) * t / (m + 1))).indicator
            (fun _ ↦ L (s + (((k + 1 : ℕ) : ℝ) * t / (m + 1))) ω - L s ω) u) :=
        Finset.stronglyMeasurable_fun_sum (Finset.range (m + 1)) fun k _ ↦
          stronglyMeasurable_const.indicator (measurableSet_Ico : MeasurableSet (Ico (_ : ℝ) _))
      exact ((by fun_prop : Continuous fun u ↦ Real.exp (-lam * (t - u))).stronglyMeasurable.smul
        hstep_sm).aestronglyMeasurable
    · refine Eventually.of_forall fun m ↦ ?_
      rw [uIoc_of_le htp.le]
      filter_upwards [ae_ne_singleton t] with u hut hu
      have hu_lt : u < t := lt_of_le_of_ne hu.2 hut
      change ‖Real.exp (-lam * (t - u)) • ∑ k ∈ Finset.range (m + 1),
          (Ico ((k : ℝ) * t / (m + 1)) (((k + 1 : ℕ) : ℝ) * t / (m + 1))).indicator
            (fun _ ↦ L (s + (((k + 1 : ℕ) : ℝ) * t / (m + 1))) ω - L s ω) u‖ ≤ _
      rw [grid_step_eq_floor (fun k ↦ L (s + (((k + 1 : ℕ) : ℝ) * t / (m + 1))) ω - L s ω)
        htp hu.1.le hu_lt m, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-lam * (t - u)) ≤ Real.exp (|lam| * t) :=
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_abs lam)
          (sub_nonneg.mpr hu.2)).trans (mul_le_mul_of_nonneg_left (by linarith [hu.1])
            (abs_nonneg lam)))
      set r_m := ((⌊u * (m + 1) / t⌋₊ + 1 : ℕ) : ℝ) * t / (m + 1)
      have hr_le : r_m ≤ t := by
        dsimp [r_m]; rw [div_le_iff₀ (by positivity)]
        have hk : ⌊u * (m + 1) / t⌋₊ + 1 ≤ m + 1 :=
          Nat.succ_le_of_lt ((Nat.floor_lt (div_nonneg (mul_nonneg hu.1.le (by positivity))
            htp.le)).mpr ((div_lt_iff₀ htp).mpr (by push_cast; nlinarith)))
        have hkr : ((⌊u * (m + 1) / t⌋₊ + 1 : ℕ) : ℝ) ≤ m + 1 := by exact_mod_cast hk
        nlinarith
      have hr0 : 0 ≤ r_m := by dsimp [r_m]; positivity
      have hnorm : ‖L (s + r_m) ω - L s ω‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by
          have h1 := hM (s + r_m) ⟨add_nonneg hs hr0, by linarith⟩
          have h2 := hM s ⟨hs, by linarith⟩
          linarith)
      exact mul_le_mul hexp hnorm (norm_nonneg _) (Real.exp_pos _).le
    · rw [uIoc_of_le htp.le]
      filter_upwards [ae_ne_singleton t] with u hut hu
      have hu_lt : u < t := lt_of_le_of_ne hu.2 hut
      have heq : ∀ m, F m u = Real.exp (-lam * (t - u)) •
          (L (s + (((⌊u * (m + 1) / t⌋₊ + 1 : ℕ) : ℝ) * t / (m + 1))) ω - L s ω) := fun m ↦
        congrArg (Real.exp (-lam * (t - u)) • ·)
          (grid_step_eq_floor (fun k ↦ L (s + (((k + 1 : ℕ) : ℝ) * t / (m + 1))) ω - L s ω)
            htp hu.1.le hu_lt m)
      rw [show (fun m : ℕ ↦ F m u) = fun m : ℕ ↦ Real.exp (-lam * (t - u)) •
          (L (s + (((⌊u * (m + 1) / t⌋₊ + 1 : ℕ) : ℝ) * t / (m + 1))) ω - L s ω) from
        funext heq]
      exact ((tendsto_cadlag_right_step (f := fun r ↦ L r ω) hL hs htp hu.1.le).sub
        tendsto_const_nhds).const_smul _

private lemma measurable_levyOUGridSum (hL : IsLevyProcess P L) (lam : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (m : ℕ) : Measurable (levyOUGridSum lam L s t m) := by
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have h1 : 0 ≤ s + (((k : ℕ) + 1 : ℕ) : ℝ) * t / (m + 1 : ℝ) := by positivity
  have h2 : 0 ≤ s + (k : ℝ) * t / (m + 1 : ℝ) := by positivity
  exact ((hL.measurable_eval h1).sub (hL.measurable_eval h2)).const_smul
    (Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))))

/-- Measurability of `levyOUInnovation lam L s t` for any càdlàg Lévy process `L` (`0 ≤ s`,
`0 ≤ t`). -/
theorem IsLevyProcess.measurable_levyOUInnovation (hL : IsLevyProcess P L) (lam : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Measurable (levyOUInnovation lam L s t) :=
  measurable_of_tendsto_metrizable (measurable_levyOUGridSum hL lam hs ht)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_levyOUGridSum lam hs ht (hL.isCadlag ω))

/-- Measurability of `levyOUProcess lam Y₀ L t` for measurable `Y₀` and càdlàg Lévy process `L`
(`0 ≤ t`). -/
theorem IsLevyProcess.measurable_levyOUProcess (hL : IsLevyProcess P L) (lam : ℝ)
    {Y₀ : Ω → EuclideanSpace ℝ (Fin d)} (hY₀ : Measurable Y₀) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (levyOUProcess lam Y₀ L t) := by
  rw [levyOUProcess_def]
  exact (hY₀.const_smul (Real.exp (-lam * t))).add (hL.measurable_levyOUInnovation lam le_rfl ht)

/-- Law of the pathwise Ornstein–Uhlenbeck innovation `levyOUInnovation lam L s t` driven by a
càdlàg Lévy process `L` (`0 < lam`, `0 ≤ s`, `0 ≤ t`; Sato Lemma 17.1). -/
theorem hasLaw_levyOUInnovation (hL : IsLevyProcess P L) {lam : ℝ} (hlam : 0 < lam)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasLaw (levyOUInnovation lam L s t) (levyOUInnovationMeasure lam (P.map (L 1)) t) P := by
  have := hL.isProbabilityMeasure
  set h1 := hL.isInfinitelyDivisible_map zero_le_one
  have hm_inn := hL.measurable_levyOUInnovation lam hs ht
  refine ⟨hm_inn.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (P.map (levyOUInnovation lam L s t)) :=
    (Measure.isProbabilityMeasure_map_iff hm_inn.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun <| funext fun z ↦ ?_
  rcases ht.eq_or_lt with rfl | htp
  · rw [levyOUInnovation_zero, show (0 : Ω → Euc d) = fun _ ↦ 0 from rfl,
      Measure.map_const, measure_univ, one_smul, charFun_dirac, inner_zero_left,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      charFun_levyOUInnovationMeasure hlam h1 le_rfl]; simp
  · have hchar_grid : ∀ m : ℕ, charFun (P.map (levyOUGridSum lam L s t m)) z =
        Complex.exp (∑ k : Fin (m + 1),
          (((t / (m + 1 : ℝ)) : ℝ) : ℂ) *
            h1.logCharFun (Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))) • z)) := fun m ↦ by
      let grid (i : Fin (m + 1 + 1)) : ℝ≥0 := ⟨s + (i : ℝ) * t / (m + 1 : ℝ), by positivity⟩
      have hmono : Monotone grid := fun i j hij ↦ by
        change s + (i : ℝ) * t / (m + 1 : ℝ) ≤ s + (j : ℝ) * t / (m + 1 : ℝ)
        have hij_r : (i : ℝ) ≤ j := by exact_mod_cast hij
        have hmul : (i : ℝ) * t / (m + 1 : ℝ) ≤ (j : ℝ) * t / (m + 1 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hij_r htp.le) (by positivity)
        linarith
      let X (k : Fin (m + 1)) (ω : Ω) : Euc d :=
        Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))) •
          (L (grid k.succ) ω - L (grid k.castSucc) ω)
      have hX_ind : iIndepFun X P :=
        (hL.hasIndepIncrements (m + 1) grid hmono).comp
          (fun k y ↦ Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))) • y) (fun _ ↦ by fun_prop)
      have hX_meas : ∀ k, AEMeasurable (X k) P := fun k ↦
        (((hL.measurable_eval (grid k.succ).val_nonneg).sub
          (hL.measurable_eval (grid k.castSucc).val_nonneg)).const_smul
            (Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))))).aemeasurable
      have hsum_eq : levyOUGridSum lam L s t m = fun ω ↦ ∑ k : Fin (m + 1), X k ω := by
        funext ω; dsimp [levyOUGridSum, X, grid]
        refine Finset.sum_congr rfl fun k _ ↦ congr_arg _ ?_
        simp only [Nat.cast_add, Nat.cast_one]; rfl
      rw [hsum_eq, congrFun (hX_ind.charFun_map_fun_sum_eq_prod hX_meas) z, Finset.prod_apply]
      have hprod_exp : (∏ c : Fin (m + 1), charFun (P.map (X c)) z) =
          ∏ k : Fin (m + 1), Complex.exp ((((t / (m + 1 : ℝ)) : ℝ) : ℂ) *
            h1.logCharFun (Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))) • z)) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hinc_meas : Measurable (fun ω ↦ L (grid k.succ) ω - L (grid k.castSucc) ω) :=
          (hL.measurable_eval (grid k.succ).val_nonneg).sub (hL.measurable_eval
              (grid k.castSucc).val_nonneg)
        have hmap_X : P.map (X k) = (P.map (L (t / (m + 1 : ℝ)))).map
            (Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))) • ·) := by
          have hcomp_eq : X k = (Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))) • ·) ∘
              (fun ω ↦ L (grid k.succ) ω - L (grid k.castSucc) ω) := rfl
          rw [hcomp_eq, ← Measure.map_map (by fun_prop) hinc_meas]
          congr 1
          have hsub_t : ((grid k.succ : ℝ≥0) : ℝ) - ((grid k.castSucc : ℝ≥0) : ℝ) =
              t / (m + 1 : ℝ) := by
            change (s + ((k.succ : ℕ) : ℝ) * t / (m + 1 : ℝ)) -
              (s + ((k.castSucc : ℕ) : ℝ) * t / (m + 1 : ℝ)) = t / (m + 1 : ℝ)
            rw [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
          have hsub_law := hL.map_sub_eq (grid k.castSucc).val_nonneg
            (NNReal.coe_le_coe.mpr (hmono (Fin.castSucc_le_succ k)))
          rw [← hsub_t]
          exact hsub_law
        rw [hmap_X, charFun_map_smul, hL.charFun_map_eq_exp (by positivity)]
      rw [hprod_exp, ← Complex.exp_sum]
    have hlhs : Tendsto (fun m ↦ charFun (P.map (levyOUGridSum lam L s t m)) z) atTop
        (𝓝 (charFun (P.map (levyOUInnovation lam L s t)) z)) := by
      have hm_grid := measurable_levyOUGridSum hL lam hs htp.le
      simp_rw [charFun_apply]
      have hcf_cont : Continuous (fun x : Euc d ↦ Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)
      have hint_eq : ∀ m, (∫ x, Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I)
          ∂P.map (levyOUGridSum lam L s t m)) =
          ∫ ω, Complex.exp ((⟪levyOUGridSum lam L s t m ω, z⟫ : ℂ) * Complex.I) ∂P := fun m ↦
        integral_map (hm_grid m).aemeasurable hcf_cont.aestronglyMeasurable
      simp_rw [hint_eq, integral_map hm_inn.aemeasurable hcf_cont.aestronglyMeasurable]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (hcf_cont.measurable.comp (hm_grid m)).aestronglyMeasurable)
        (integrable_const 1)
        (fun _ ↦ ae_of_all _ fun _ ↦ by simp [Complex.norm_exp_ofReal_mul_I])
        (ae_of_all _ fun ω ↦ (hcf_cont.tendsto _).comp
          (tendsto_levyOUGridSum lam hs htp.le (hL.isCadlag ω)))
    let φ (u : ℝ) : ℂ := h1.logCharFun (Real.exp (-lam * (t - u)) • z)
    have hφ_cont : Continuous φ :=
      h1.continuous_logCharFun.comp
        ((by fun_prop : Continuous fun u ↦ Real.exp (-lam * (t - u))).smul continuous_const)
    have hriem : Tendsto (fun m : ℕ ↦ ∑ k : Fin (m + 1),
        (((t / (m + 1 : ℝ)) : ℝ) : ℂ) *
          h1.logCharFun (Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))) • z))
        atTop (𝓝 (∫ u in (0 : ℝ)..t, φ u)) := by
      have hsum_int : ∀ m : ℕ, (∑ k : Fin (m + 1),
          (((t / (m + 1 : ℝ)) : ℝ) : ℂ) *
            h1.logCharFun (Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))) • z)) =
          ∫ u in (0 : ℝ)..t,
            ∑ k ∈ Finset.range (m + 1),
              (Ico ((k : ℝ) * t / (m + 1)) (((k + 1 : ℕ) : ℝ) * t / (m + 1))).indicator
                (fun _ ↦ φ ((k : ℝ) * t / (m + 1 : ℝ))) u := fun m ↦ by
        have hstep := integral_grid_step_sum (fun _ ↦ (1 : ℝ)) continuous_const
          (fun k ↦ φ ((k : ℝ) * t / (m + 1 : ℝ))) htp m
        simp only [one_smul] at hstep
        rw [hstep, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const, Complex.real_smul]; congr 2; push_cast; ring
      simp_rw [hsum_int]
      obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
        hφ_cont.continuousOn
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_
        intervalIntegrable_const ?_
      · refine Eventually.of_forall fun m ↦ ?_
        exact (Finset.stronglyMeasurable_fun_sum (Finset.range (m + 1)) fun k _ ↦
          stronglyMeasurable_const.indicator
            (measurableSet_Ico : MeasurableSet (Ico (_ : ℝ) _))).aestronglyMeasurable
      · refine Eventually.of_forall fun m ↦ ?_
        rw [uIoc_of_le htp.le]
        filter_upwards [ae_ne_singleton t] with u hut hu
        have hu_lt : u < t := lt_of_le_of_ne hu.2 hut
        rw [grid_step_eq_floor (fun k ↦ φ ((k : ℝ) * t / (m + 1 : ℝ))) htp hu.1.le hu_lt m]
        refine hK _ ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) htp.le) (by positivity), ?_⟩
        have hfl : (⌊u * (m + 1 : ℝ) / t⌋₊ : ℝ) * t ≤ u * (m + 1 : ℝ) :=
          (le_div_iff₀ htp).mp (Nat.floor_le (div_nonneg (mul_nonneg hu.1.le (by positivity))
            htp.le))
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)).mpr (by nlinarith)
      · rw [uIoc_of_le htp.le]
        filter_upwards [ae_ne_singleton t] with u hut hu
        have hu_lt : u < t := lt_of_le_of_ne hu.2 hut
        have heq : ∀ m, (∑ k ∈ Finset.range (m + 1),
            (Ico ((k : ℝ) * t / (m + 1)) (((k + 1 : ℕ) : ℝ) * t / (m + 1))).indicator
              (fun _ ↦ φ ((k : ℝ) * t / (m + 1 : ℝ))) u) =
            φ ((⌊u * (m + 1) / t⌋₊ : ℝ) * t / (m + 1 : ℝ)) := fun m ↦
          grid_step_eq_floor (fun k ↦ φ ((k : ℝ) * t / (m + 1 : ℝ))) htp hu.1.le hu_lt m
        simp_rw [heq]
        refine (hφ_cont.tendsto u).comp ?_
        have hlow : Tendsto (fun m : ℕ ↦ u - t / (m + 1 : ℝ)) atTop (𝓝 (u - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [sub_zero] at hlow
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun m ↦ ?_)
          (fun m ↦ ?_)
        · have hpos : (0 : ℝ) < m + 1 := by positivity
          rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
          have := (div_lt_iff₀ htp).mp (Nat.lt_floor_add_one (u * (m + 1 : ℝ) / t))
          linarith
        · have hfl : (⌊u * (m + 1 : ℝ) / t⌋₊ : ℝ) * t ≤ u * (m + 1 : ℝ) :=
            (le_div_iff₀ htp).mp (Nat.floor_le (div_nonneg (mul_nonneg hu.1.le (by positivity))
              htp.le))
          exact (div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)).mpr hfl
    have hrhs : Tendsto (fun m ↦ charFun (P.map (levyOUGridSum lam L s t m)) z) atTop
        (𝓝 (Complex.exp (∫ u in (0 : ℝ)..t, φ u))) := by
      simp_rw [hchar_grid]; exact (Complex.continuous_exp.tendsto _).comp hriem
    have heq := tendsto_nhds_unique hlhs hrhs
    rw [heq, charFun_levyOUInnovationMeasure hlam h1 htp.le]
    congr 1
    simpa [φ] using intervalIntegral.integral_comp_sub_left
      (fun v ↦ h1.logCharFun (Real.exp (-lam * v) • z)) t (a := 0) (b := t)

private lemma tendsto_charFun_map_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [IsProbabilityMeasure P]
    {Z : ℕ → Ω → H} {Z₀ : Ω → H} (hZm : ∀ m, Measurable (Z m)) (hZ₀m : Measurable Z₀)
    (hZt : ∀ ω, Tendsto (fun m ↦ Z m ω) atTop (𝓝 (Z₀ ω))) (v : H) :
    Tendsto (fun m ↦ charFun (P.map (Z m)) v) atTop (𝓝 (charFun (P.map Z₀) v)) := by
  have hcont : Continuous (fun x : H ↦ Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
  have hrew : ∀ m, charFun (P.map (Z m)) v =
      ∫ ω, Complex.exp ((⟪Z m ω, v⟫ : ℂ) * Complex.I) ∂P := fun m ↦ by
    rw [charFun_apply, integral_map (hZm m).aemeasurable hcont.aestronglyMeasurable]
  simp_rw [hrew]; rw [charFun_apply, integral_map hZ₀m.aemeasurable hcont.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ (hcont.measurable.comp (hZm m)).aestronglyMeasurable) (integrable_const 1)
    (fun _ ↦ ae_of_all _ fun _ ↦ by simp [Complex.norm_exp_ofReal_mul_I])
    (ae_of_all _ fun ω ↦ (hcont.tendsto _).comp (hZt ω))

private lemma indepFun_of_tendsto {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {X₀ : Ω → E} {Y₀ : Ω → F}
    (hXm : ∀ m, Measurable (X m)) (hYm : ∀ m, Measurable (Y m))
    (hX₀m : Measurable X₀) (hY₀m : Measurable Y₀)
    (hXt : ∀ ω, Tendsto (fun m ↦ X m ω) atTop (𝓝 (X₀ ω)))
    (hYt : ∀ ω, Tendsto (fun m ↦ Y m ω) atTop (𝓝 (Y₀ ω)))
    (hind : ∀ m, IndepFun (X m) (Y m) P) :
    IndepFun X₀ Y₀ P := by
  rw [indepFun_iff_charFun_prod hX₀m.aemeasurable hY₀m.aemeasurable]
  intro v
  have hlhs := tendsto_charFun_map_of_tendsto (P := P)
    (Z := fun m ω ↦ toLp 2 (X m ω, Y m ω)) (Z₀ := fun ω ↦ toLp 2 (X₀ ω, Y₀ ω))
    (fun m ↦ (WithLp.prod_continuous_toLp (p := 2) (α := E) (β := F)).measurable.comp
      ((hXm m).prodMk (hYm m)))
    ((WithLp.prod_continuous_toLp (p := 2) (α := E) (β := F)).measurable.comp
      (hX₀m.prodMk hY₀m))
    (fun ω ↦ ((WithLp.prod_continuous_toLp (p := 2) (α := E) (β := F)).tendsto _).comp
      ((hXt ω).prodMk_nhds (hYt ω))) v
  have hrhs := (tendsto_charFun_map_of_tendsto (P := P) hXm hX₀m hXt v.ofLp.1).mul
    (tendsto_charFun_map_of_tendsto (P := P) hYm hY₀m hYt v.ofLp.2)
  have heq : ∀ m, charFun (P.map (fun ω ↦ toLp 2 (X m ω, Y m ω))) v =
      charFun (P.map (X m)) v.ofLp.1 * charFun (P.map (Y m)) v.ofLp.2 := fun m ↦
    (indepFun_iff_charFun_prod (hXm m).aemeasurable (hYm m).aemeasurable).mp (hind m) v
  simp_rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Independence of the current Ornstein–Uhlenbeck state `levyOUProcess lam Y₀ L s` and the
future innovation `levyOUInnovation lam L s t` when `Y₀` is independent of the driving Lévy
process `L`. -/
theorem indepFun_levyOUProcess_innovation (hL : IsLevyProcess P L) (lam : ℝ)
    {Y₀ : Ω → EuclideanSpace ℝ (Fin d)} (hY₀ : Measurable Y₀)
    (hindep : IndepFun Y₀ (fun ω (r : ℝ≥0) ↦ L r ω) P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IndepFun (levyOUProcess lam Y₀ L s) (levyOUInnovation lam L s t) P := by
  have := hL.isProbabilityMeasure
  let S1 (m : ℕ) := levyOUGridSum lam L 0 s m
  let S2 (m : ℕ) := levyOUGridSum lam L s t m
  have hS1m : ∀ m, Measurable (S1 m) := measurable_levyOUGridSum hL lam le_rfl hs
  have hS2m : ∀ m, Measurable (S2 m) := measurable_levyOUGridSum hL lam hs ht
  have hind_S1_S2 : ∀ m, IndepFun (S1 m) (S2 m) P := fun m ↦ by
    set N := m + 1
    let grid (i : Fin (2 * N + 1)) : ℝ≥0 :=
      if (i : ℕ) ≤ N then ⟨(i : ℝ) * s / (N : ℝ), by positivity⟩
      else ⟨s + (((i : ℕ) - N : ℕ) : ℝ) * t / (N : ℝ), by positivity⟩
    have hmono : Monotone grid := fun i j hij ↦ by
      change (grid i : ℝ) ≤ (grid j : ℝ)
      dsimp [grid]
      by_cases hi : (i : ℕ) ≤ N <;> by_cases hj : (j : ℕ) ≤ N
      · simp only [hi, ↓reduceIte, hj]
        have hij_r : (i : ℝ) ≤ j := by exact_mod_cast hij
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hij_r hs) (by positivity)
      · simp only [hi, ↓reduceIte, hj]
        have hi_le : (i : ℝ) * s / (N : ℝ) ≤ s := by
          rw [div_le_iff₀ (by positivity)]
          have : (i : ℝ) ≤ N := by exact_mod_cast hi
          nlinarith
        exact hi_le.trans (le_add_of_nonneg_right (by positivity))
      · exact absurd (Nat.le_trans hij hj) hi
      · simp only [hi, ↓reduceIte, hj]
        have hij_r : (((i : ℕ) - N : ℕ) : ℝ) ≤ ((j : ℕ) - N : ℕ) := by
          exact_mod_cast Nat.sub_le_sub_right hij N
        have hmul : (((i : ℕ) - N : ℕ) : ℝ) * t / (N : ℝ) ≤
            (((j : ℕ) - N : ℕ) : ℝ) * t / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hij_r ht) (by positivity)
        change s + (((i : ℕ) - N : ℕ) : ℝ) * t / (N : ℝ) ≤
          s + (((j : ℕ) - N : ℕ) : ℝ) * t / (N : ℝ)
        linarith
    let Δ (i : Fin (2 * N)) (ω : Ω) : Euc d := L (grid i.succ) ω - L (grid i.castSucc) ω
    have hΔ_meas : ∀ i, Measurable (Δ i) := fun i ↦
      (hL.measurable_eval (grid i.succ).val_nonneg).sub (hL.measurable_eval
          (grid i.castSucc).val_nonneg)
    let A : Finset (Fin (2 * N)) := Finset.univ.filter fun i ↦ (i : ℕ) < N
    let B : Finset (Fin (2 * N)) := Finset.univ.filter fun i ↦ N ≤ (i : ℕ)
    have hAB := (hL.hasIndepIncrements (2 * N) grid hmono).indepFun_finset A B
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega) hΔ_meas
    let embA (k : Fin N) : A :=
        ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩
    let embB (k : Fin N) : B :=
      ⟨⟨N + k.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt N) (by omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right N k.val⟩⟩
    let φA (x : A → Euc d) : Euc d :=
      ∑ k : Fin N, Real.exp (-lam * (s - (k : ℝ) * s / (N : ℝ))) • x (embA k)
    let φB (y : B → Euc d) : Euc d :=
      ∑ k : Fin N, Real.exp (-lam * (t - (k : ℝ) * t / (N : ℝ))) • y (embB k)
    have hφA : Measurable φA :=
      Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply (embA k)).const_smul
        (Real.exp (-lam * (s - (k : ℝ) * s / (N : ℝ))))
    have hφB : Measurable φB :=
      Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply (embB k)).const_smul
        (Real.exp (-lam * (t - (k : ℝ) * t / (N : ℝ))))
    have heqA : (φA ∘ fun ω (i : A) ↦ Δ i ω) = S1 m := by
      funext ω; dsimp [φA, S1, levyOUGridSum, Δ, embA, grid]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : (k : ℕ) + 1 ≤ N := k.isLt
      have hk0 : (k : ℕ) ≤ N := Nat.le_of_lt k.isLt
      simp only [hk1, hk0, ↓reduceIte, zero_add, N, Nat.cast_add, Nat.cast_one]; rfl
    have heqB : (φB ∘ fun ω (i : B) ↦ Δ i ω) = S2 m := by
      funext ω; dsimp [φB, S2, levyOUGridSum, Δ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1_eq : (↑(grid (embB k).val.succ) : ℝ) = s + ((k : ℝ) + 1) * t / (m + 1 : ℝ) := by
        have h1 : ¬ (N + (k : ℕ) + 1 ≤ N) := by omega
        have hs1 : N + (k : ℕ) + 1 - N = (k : ℕ) + 1 := by omega
        change (↑(if N + (k : ℕ) + 1 ≤ N then _ else
          (⟨s + ((N + (k : ℕ) + 1 - N : ℕ) : ℝ) * t / (N : ℝ), _⟩ : ℝ≥0)) : ℝ) = _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        simp only [hs1, N, Nat.cast_add, Nat.cast_one]
      have h2_eq : (↑(grid (embB k).val.castSucc) : ℝ) = s + (k : ℝ) * t / (m + 1 : ℝ) := by
        by_cases hk0 : (k : ℕ) = 0
        · have h2 : N + (k : ℕ) ≤ N := by omega
          have hNs : (N : ℝ) * s / (N : ℝ) = s := by
            have : (0 : ℝ) < N := by positivity
            field_simp
          change (↑(if N + (k : ℕ) ≤ N then
            (⟨((N + (k : ℕ) : ℕ) : ℝ) * s / (N : ℝ), _⟩ : ℝ≥0) else _) : ℝ) = _
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          simp only [hk0, hNs, Nat.cast_zero, zero_mul, zero_div, add_zero]
        · have h2 : ¬ (N + (k : ℕ) ≤ N) := by omega
          have hs2 : N + (k : ℕ) - N = (k : ℕ) := by omega
          change (↑(if N + (k : ℕ) ≤ N then _ else
            (⟨s + ((N + (k : ℕ) - N : ℕ) : ℝ) * t / (N : ℝ), _⟩ : ℝ≥0)) : ℝ) = _
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          simp only [hs2, N, Nat.cast_add, Nat.cast_one]
      rw [h1_eq, h2_eq]; simp only [N, Nat.cast_add, Nat.cast_one]
    rw [← heqA, ← heqB]; exact hAB.comp hφA hφB
  have hind_inn : IndepFun (levyOUInnovation lam L 0 s) (levyOUInnovation lam L s t) P :=
    indepFun_of_tendsto hS1m hS2m
      (hL.measurable_levyOUInnovation lam le_rfl hs)
      (hL.measurable_levyOUInnovation lam hs ht)
      (fun ω ↦ tendsto_levyOUGridSum lam le_rfl hs (hL.isCadlag ω))
      (fun ω ↦ tendsto_levyOUGridSum lam hs ht (hL.isCadlag ω)) hind_S1_S2
  let A_rv : Ω → Euc d := fun ω ↦ Real.exp (-lam * s) • Y₀ ω
  have hAm : Measurable A_rv := hY₀.const_smul (Real.exp (-lam * s))
  have htoLp := WithLp.prod_continuous_toLp (p := 2) (α := Euc d) (β := Euc d)
  have hofLp := WithLp.prod_continuous_ofLp (p := 2) (α := Euc d) (β := Euc d)
  have hind_A_pair : IndepFun A_rv
      (fun ω ↦ toLp 2 (levyOUInnovation lam L 0 s ω, levyOUInnovation lam L s t ω)) P := by
    have hind_m : ∀ m, IndepFun A_rv (fun ω ↦ toLp 2 (S1 m ω, S2 m ω)) P := fun m ↦ by
      let ψ1 (path : ℝ≥0 → Euc d) : Euc d :=
        ∑ k : Fin (m + 1), Real.exp (-lam * (s - (k : ℝ) * s / (m + 1 : ℝ))) •
          (path ⟨(((k : ℕ) + 1 : ℕ) : ℝ) * s / (m + 1 : ℝ), by positivity⟩ -
            path ⟨(k : ℝ) * s / (m + 1 : ℝ), by positivity⟩)
      let ψ2 (path : ℝ≥0 → Euc d) : Euc d :=
        ∑ k : Fin (m + 1), Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))) •
          (path ⟨s + (((k : ℕ) + 1 : ℕ) : ℝ) * t / (m + 1 : ℝ), by positivity⟩ -
            path ⟨s + (k : ℝ) * t / (m + 1 : ℝ), by positivity⟩)
      have hψ1 : Measurable ψ1 := Finset.measurable_sum _ fun k _ ↦ by
        have hm1 : Measurable (fun path : ℝ≥0 → Euc d ↦
            path ⟨(((k : ℕ) + 1 : ℕ) : ℝ) * s / (m + 1 : ℝ), by positivity⟩) :=
          measurable_pi_apply _
        have hm2 : Measurable (fun path : ℝ≥0 → Euc d ↦
            path ⟨(k : ℝ) * s / (m + 1 : ℝ), by positivity⟩) :=
          measurable_pi_apply _
        exact (hm1.sub hm2).const_smul (Real.exp (-lam * (s - (k : ℝ) * s / (m + 1 : ℝ))))
      have hψ2 : Measurable ψ2 := Finset.measurable_sum _ fun k _ ↦ by
        have hm1 : Measurable (fun path : ℝ≥0 → Euc d ↦
            path ⟨s + (((k : ℕ) + 1 : ℕ) : ℝ) * t / (m + 1 : ℝ), by positivity⟩) :=
          measurable_pi_apply _
        have hm2 : Measurable (fun path : ℝ≥0 → Euc d ↦
            path ⟨s + (k : ℝ) * t / (m + 1 : ℝ), by positivity⟩) :=
          measurable_pi_apply _
        exact (hm1.sub hm2).const_smul (Real.exp (-lam * (t - (k : ℝ) * t / (m + 1 : ℝ))))
      have hcomp := hindep.comp (measurable_const_smul (Real.exp (-lam * s)))
        (htoLp.measurable.comp (hψ1.prodMk hψ2))
      have hL1 : ((fun x : Euc d ↦ Real.exp (-lam * s) • x) ∘ Y₀) = A_rv := rfl
      have hL2 : ((toLp 2 ∘ fun a ↦ (ψ1 a, ψ2 a)) ∘ fun ω (r : ℝ≥0) ↦ L r ω) =
          fun ω ↦ toLp 2 (S1 m ω, S2 m ω) := by
        funext ω
        dsimp [ψ1, ψ2, S1, S2, levyOUGridSum]
        congr 2; refine Finset.sum_congr rfl fun k _ ↦ congr_arg _ ?_
        simp only [zero_add, Nat.cast_add, Nat.cast_one]; rfl
      rwa [hL1, hL2] at hcomp
    exact indepFun_of_tendsto (fun _ ↦ hAm)
      (fun m ↦ htoLp.measurable.comp ((hS1m m).prodMk (hS2m m))) hAm
      (htoLp.measurable.comp ((hL.measurable_levyOUInnovation lam le_rfl hs).prodMk
        (hL.measurable_levyOUInnovation lam hs ht)))
      (fun _ ↦ tendsto_const_nhds)
      (fun ω ↦ (htoLp.tendsto _).comp
        ((tendsto_levyOUGridSum lam le_rfl hs (hL.isCadlag ω)).prodMk_nhds
          (tendsto_levyOUGridSum lam hs ht (hL.isCadlag ω)))) hind_m
  have hmB := hL.measurable_levyOUInnovation lam le_rfl hs
  have hmC := hL.measurable_levyOUInnovation lam hs ht
  have hmY := hL.measurable_levyOUProcess lam hY₀ hs
  rw [indepFun_iff_charFun_prod hmY.aemeasurable hmC.aemeasurable]
  intro v; set z1 := v.ofLp.1; set z2 := v.ofLp.2
  have hind_AB : IndepFun A_rv (levyOUInnovation lam L 0 s) P :=
    hind_A_pair.comp measurable_id (measurable_fst.comp hofLp.measurable)
  let lin_add : WithLp 2 (Euc d × WithLp 2 (Euc d × Euc d)) → WithLp 2 (Euc d × Euc d) :=
    fun p ↦ toLp 2 (p.ofLp.1 + p.ofLp.2.ofLp.1, p.ofLp.2.ofLp.2)
  have hofLp_outer := WithLp.prod_continuous_ofLp (p := 2) (α := Euc d)
    (β := WithLp 2 (Euc d × Euc d))
  have htoLp_outer := WithLp.prod_continuous_toLp (p := 2) (α := Euc d)
    (β := WithLp 2 (Euc d × Euc d))
  have hlin_meas : Measurable lin_add :=
    htoLp.measurable.comp
      (((measurable_fst.comp hofLp_outer.measurable).add
        (measurable_fst.comp (hofLp.measurable.comp
          (measurable_snd.comp hofLp_outer.measurable)))).prodMk
        (measurable_snd.comp (hofLp.measurable.comp
          (measurable_snd.comp hofLp_outer.measurable))))
  have hjoint_meas : Measurable (fun ω ↦
      toLp 2 (A_rv ω, toLp 2 (levyOUInnovation lam L 0 s ω, levyOUInnovation lam L s t ω))) :=
    htoLp_outer.measurable.comp (hAm.prodMk (htoLp.measurable.comp (hmB.prodMk hmC)))
  have hchar_lhs : charFun (P.map (fun ω ↦ toLp 2 (levyOUProcess lam Y₀ L s ω,
      levyOUInnovation lam L s t ω))) v =
      charFun (P.map (fun ω ↦ toLp 2 (A_rv ω,
        toLp 2 (levyOUInnovation lam L 0 s ω, levyOUInnovation lam L s t ω))))
        (toLp 2 (z1, toLp 2 (z1, z2))) := by
    have hmap_lhs : P.map (fun ω ↦ toLp 2 (levyOUProcess lam Y₀ L s ω,
        levyOUInnovation lam L s t ω)) =
        (P.map (fun ω ↦ toLp 2 (A_rv ω,
          toLp 2 (levyOUInnovation lam L 0 s ω, levyOUInnovation lam L s t ω)))).map lin_add := by
      rw [Measure.map_map hlin_meas hjoint_meas]
      congr 1; funext ω; simp [lin_add, A_rv]
    have hcf_cont : Continuous (fun x : WithLp 2 (Euc d × Euc d) ↦
        Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)
    rw [hmap_lhs, charFun_apply, charFun_apply,
      integral_map hlin_meas.aemeasurable hcf_cont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    refine congrArg (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) ?_
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    dsimp only [lin_add]
    rw [WithLp.prod_inner_apply, inner_add_left]
    dsimp only
    simp only [z1, z2, add_assoc]
  have h12_char : charFun (P.map (fun ω ↦ toLp 2 (A_rv ω,
      toLp 2 (levyOUInnovation lam L 0 s ω, levyOUInnovation lam L s t ω))))
      (toLp 2 (z1, toLp 2 (z1, z2))) =
      charFun (P.map A_rv) z1 *
        charFun (P.map (fun ω ↦ toLp 2 (levyOUInnovation lam L 0 s ω,
          levyOUInnovation lam L s t ω))) (toLp 2 (z1, z2)) :=
    (indepFun_iff_charFun_prod hAm.aemeasurable
      (htoLp.measurable.comp (hmB.prodMk hmC)).aemeasurable).mp hind_A_pair
      (toLp 2 (z1, toLp 2 (z1, z2)))
  have hbc_char : charFun (P.map (fun ω ↦ toLp 2 (levyOUInnovation lam L 0 s ω,
      levyOUInnovation lam L s t ω))) (toLp 2 (z1, z2)) =
      charFun (P.map (levyOUInnovation lam L 0 s)) z1 *
        charFun (P.map (levyOUInnovation lam L s t)) z2 :=
    (indepFun_iff_charFun_prod hmB.aemeasurable hmC.aemeasurable).mp hind_inn
      (toLp 2 (z1, z2))
  rw [hchar_lhs, h12_char, hbc_char, ← mul_assoc]
  congr 1
  have hadd_char := congrFun (hind_AB.charFun_map_fun_add_eq_mul hAm.aemeasurable hmB.aemeasurable)
    z1
  have hY_eq : levyOUProcess lam Y₀ L s = fun ω ↦ A_rv ω + levyOUInnovation lam L 0 s ω := by
    rw [levyOUProcess_def]
  rw [hY_eq]
  exact hadd_char.symm

/-- Markov transition bridge for the pathwise Lévy-driven Ornstein–Uhlenbeck process:
when `Y₀` is measurable and independent of `L`, the law of `Y (s + t)` equals the pushforward
of the law of `Y s` along `levyOUTransitionKernel lam (P.map (L 1)) t`. -/
theorem map_levyOUProcess_add_eq_bind (hL : IsLevyProcess P L) {lam : ℝ} (hlam : 0 < lam)
    {Y₀ : Ω → EuclideanSpace ℝ (Fin d)} (hY₀ : Measurable Y₀)
    (hindep : IndepFun Y₀ (fun ω (r : ℝ≥0) ↦ L r ω) P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P.map (levyOUProcess lam Y₀ L (s + t)) =
      (P.map (levyOUProcess lam Y₀ L s)).bind (levyOUTransitionKernel lam (P.map (L 1)) t) := by
  have := hL.isProbabilityMeasure
  have hmYs := hL.measurable_levyOUProcess lam hY₀ hs
  have hmInn := hL.measurable_levyOUInnovation lam hs ht
  have : IsProbabilityMeasure (P.map (levyOUProcess lam Y₀ L s)) :=
    (Measure.isProbabilityMeasure_map_iff hmYs.aemeasurable).mpr inferInstance
  have hind : IndepFun (Real.exp (-lam * t) • levyOUProcess lam Y₀ L s)
      (levyOUInnovation lam L s t) P :=
    (indepFun_levyOUProcess_innovation hL lam hY₀ hindep hs ht).comp
      (measurable_const_smul (Real.exp (-lam * t))) measurable_id
  have hflow : levyOUProcess lam Y₀ L (s + t) =
      (Real.exp (-lam * t) • levyOUProcess lam Y₀ L s) +
        levyOUInnovation lam L s t := by
    funext ω; exact levyOUProcess_add lam Y₀ (hL.isCadlag ω) hs ht
  have hconv := hind.map_add_eq_map_conv_map₀
    (hmYs.const_smul (Real.exp (-lam * t))).aemeasurable hmInn.aemeasurable
  rw [bind_levyOUTransitionKernel, hflow, hconv,
    (hasLaw_levyOUInnovation hL hlam hs ht).map_eq,
    Measure.map_map (by fun_prop) hmYs]
  rfl

end PathwiseLawBridge

end ProbabilityTheory
