module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.FunctionalLimit.Donsker

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
import PaperLib.Probability.BrownianMotion.StrongMarkov
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.FoldedNormal.Moments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Brownian Increment Running Maximum: Independence, Exponential Tail, Symmetry, and Moments

This module develops the pathwise and distributional theory of the two-sided Brownian increment
running maximum $\sup_{u \in [s, t]} |W_u - W_s|$:

1. **Increment running maximum (`ProbabilityTheory.incrementRunningMaxAbs`)**:
   canonical definition `sSup ((fun u ↦ |W u ω - W s ω|) '' Icc s t)`, with basic API
   (`incrementRunningMaxAbs_def`, `incrementRunningMaxAbs_self`, `incrementRunningMaxAbs_nonneg`,
   `le_incrementRunningMaxAbs_of_mem_Icc`, `incrementRunningMaxAbs_le_iff`, compact attainment
   `exists_mem_Icc_eq_incrementRunningMaxAbs`), decomposition into one-sided shifted running maxima
   `incrementRunningMaxAbs_eq_max_processRunningMax`, and Borel measurability
   `measurable_incrementRunningMaxAbs`.
2. **Independence of post-`s` increments and running maxima from `ℱ s`**:
   specializing the strong Markov theorem at deterministic time `s` yields independence of the
   entire post-`s` shifted process `ω ↦ (u ↦ W (s + u) ω - W s ω)`, the pair
   `(W t - W s, incrementRunningMaxAbs W s t)`, and `incrementRunningMaxAbs W s t` from `ℱ s`,
   together with `IndepFun` and `IndepSet` corollaries for `ℱ s`-measurable random variables and
   events.
3. **Sub-Gaussian reflection tail bound**:
   for `s < t` and `0 ≤ r`,
   `P.real {ω | r < incrementRunningMaxAbs W s t ω} ≤ 4 * exp (-r ^ 2 / (2 * ((t : ℝ) - s)))`,
   together with the non-strict-horizon `s ≤ t` variant.
4. **Odd-moment symmetry on running-maximum balls**:
   for `s ≤ t`, `0 ≤ r`, and `k : ℕ`,
   `∫ ω in {ω | incrementRunningMaxAbs W s t ω ≤ r}, (W t ω - W s ω) ^ (2 * k + 1) ∂P = 0`,
   proved by countable-rational projective-limit invariance under path negation.
5. **All-order polynomial moments and integrability**:
   explicit upper bounds on `E[((W t - W s)^2)^m]` and `E[(incrementRunningMaxAbs W s t)^m]`
   for all `m : ℕ` and `s ≤ t`, together with
   `Integrable (fun ω ↦ incrementRunningMaxAbs W s t ω ^ m) P`.
6. **Domain-authentic Wiener-space witness**:
   `exists_gluedWiener_incrementRunningMaxAbs_witness` on `stdWienerInfinitePi` with
   `gluedWienerProcess`.

## Main declarations

* `ProbabilityTheory.incrementRunningMaxAbs`,
  `ProbabilityTheory.incrementRunningMaxAbs_def`,
  `ProbabilityTheory.incrementRunningMaxAbs_self`,
  `ProbabilityTheory.incrementRunningMaxAbs_nonneg`,
  `ProbabilityTheory.le_incrementRunningMaxAbs_of_mem_Icc`,
  `ProbabilityTheory.incrementRunningMaxAbs_le_iff`,
  `ProbabilityTheory.exists_mem_Icc_eq_incrementRunningMaxAbs`,
  `ProbabilityTheory.incrementRunningMaxAbs_eq_max_processRunningMax`,
  `ProbabilityTheory.measurable_incrementRunningMaxAbs`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.indep_comap_shifted_filtration`,
  `IsFilteredPreBrownianReal.indep_comap_pair_incrementRunningMaxAbs_filtration`,
  `IsFilteredPreBrownianReal.indep_comap_incrementRunningMaxAbs_filtration`,
  `IsFilteredPreBrownianReal.indepFun_pair_incrementRunningMaxAbs_of_stronglyMeasurable`,
  `IsFilteredPreBrownianReal.indepFun_incrementRunningMaxAbs_of_stronglyMeasurable`,
  `IsFilteredPreBrownianReal.indepSet_incrementRunningMaxAbs_le`.
* `ProbabilityTheory.IsPreBrownianReal.measureReal_lt_incrementRunningMaxAbs_le`,
  `ProbabilityTheory.IsPreBrownianReal.measureReal_le_incrementRunningMaxAbs_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.measureReal_lt_incrementRunningMaxAbs_le`.
* `ProbabilityTheory.IsPreBrownianReal.setIntegral_sub_pow_odd_incrementRunningMaxAbs_le_eq_zero`.
* `ProbabilityTheory.IsPreBrownianReal.integral_sub_sq_pow_le`,
  `ProbabilityTheory.IsPreBrownianReal.integrable_incrementRunningMaxAbs_pow`,
  `ProbabilityTheory.IsPreBrownianReal.integral_incrementRunningMaxAbs_pow_le`.
* `ProbabilityTheory.exists_gluedWiener_incrementRunningMaxAbs_witness`.

## References

* Viktor Antipov, Yuri Kabanov, *Ruin probabilities with investments in random environment:
  smoothness*, arXiv:2311.11023 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Increment Running Maximum Definition and Pathwise API -/

namespace ProbabilityTheory

section IncrementRunningMaxDef

variable {Ω : Type*}

/-- **Two-sided increment running maximum**
`incrementRunningMaxAbs W s t ω = sSup ((fun u ↦ |W u ω - W s ω|) '' Icc s t)` of a real
process `W` over `[s, t]`. -/
def incrementRunningMaxAbs (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun u ↦ |W u ω - W s ω|) '' Icc s t)

/-- Definitional unfolding of `incrementRunningMaxAbs`. -/
theorem incrementRunningMaxAbs_def (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :
    incrementRunningMaxAbs W s t ω = sSup ((fun u ↦ |W u ω - W s ω|) '' Icc s t) := rfl

/-- Over a degenerate interval `[s, s]`, `incrementRunningMaxAbs W s s ω` vanishes. -/
@[simp, grind =]
theorem incrementRunningMaxAbs_self (W : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    incrementRunningMaxAbs W s s ω = 0 := by
  simp [incrementRunningMaxAbs_def]

/-- On a continuous path, `incrementRunningMaxAbs W s t ω` is attained at some `u ∈ Icc s t`
whenever `s ≤ t`. -/
theorem exists_mem_Icc_eq_incrementRunningMaxAbs {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ u ∈ Icc s t, |W u ω - W s ω| = incrementRunningMaxAbs W s t ω := by
  have hK : IsCompact ((fun u ↦ |W u ω - W s ω|) '' Icc s t) :=
    isCompact_Icc.image_of_continuousOn
      ((hcont.sub continuous_const).abs).continuousOn
  have hne : ((fun u ↦ |W u ω - W s ω|) '' Icc s t).Nonempty :=
    (nonempty_Icc.mpr hst).image _
  exact hK.sSup_mem hne

/-- Pointwise bound `|W u ω - W s ω| ≤ incrementRunningMaxAbs W s t ω` for `u ∈ Icc s t` on a
continuous path. -/
theorem le_incrementRunningMaxAbs_of_mem_Icc {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) {s u t : ℝ≥0} (hu : u ∈ Icc s t) :
    |W u ω - W s ω| ≤ incrementRunningMaxAbs W s t ω :=
  le_csSup
    (isCompact_Icc.image_of_continuousOn ((hcont.sub continuous_const).abs).continuousOn).bddAbove
    ⟨u, hu, rfl⟩

/-- Nonnegativity of `incrementRunningMaxAbs W s t ω` on a continuous path for `s ≤ t`. -/
theorem incrementRunningMaxAbs_nonneg {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    0 ≤ incrementRunningMaxAbs W s t ω := by
  have h := le_incrementRunningMaxAbs_of_mem_Icc hcont (⟨le_rfl, hst⟩ : s ∈ Icc s t)
  simpa using h

/-- Upper-bound characterization
`incrementRunningMaxAbs W s t ω ≤ r ↔ ∀ u ∈ Icc s t, |W u ω - W s ω| ≤ r`
on a continuous path for `s ≤ t`. -/
theorem incrementRunningMaxAbs_le_iff {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) {s t : ℝ≥0} (hst : s ≤ t) (r : ℝ) :
    incrementRunningMaxAbs W s t ω ≤ r ↔ ∀ u ∈ Icc s t, |W u ω - W s ω| ≤ r := by
  refine ⟨fun h u hu ↦ (le_incrementRunningMaxAbs_of_mem_Icc hcont hu).trans h, fun h ↦ ?_⟩
  obtain ⟨u, hu, heq⟩ := exists_mem_Icc_eq_incrementRunningMaxAbs hcont hst
  exact heq ▸ h u hu

/-- Decomposition of `incrementRunningMaxAbs W s t ω` as the maximum of the one-sided running
maxima of the shifted process `W' v ω = W (s + v) ω - W s ω` and its negation `-W'` over
`[0, t - s]`. -/
theorem incrementRunningMaxAbs_eq_max_processRunningMax {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    incrementRunningMaxAbs W s t ω =
      max (processRunningMax (fun v ω' ↦ W (s + v) ω' - W s ω') (t - s) ω)
        (processRunningMax (-(fun v ω' ↦ W (s + v) ω' - W s ω')) (t - s) ω) := by
  let W' : ℝ≥0 → Ω → ℝ := fun v ω' ↦ W (s + v) ω' - W s ω'
  have hW'_cont : Continuous (W' · ω) :=
    (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hneg_cont : Continuous ((-W') · ω) := hW'_cont.neg
  apply le_antisymm
  · rw [incrementRunningMaxAbs_le_iff hcont hst]
    intro u hu
    have huv : s + (u - s) = u := add_tsub_cancel_of_le hu.1
    have hv_mem : u - s ∈ Icc 0 (t - s) := ⟨bot_le, tsub_le_tsub_right hu.2 s⟩
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : (-W') (u - s) ω ≤ processRunningMax (-W') (t - s) ω :=
        le_processRunningMax_of_mem_Icc hneg_cont hv_mem
      have h2 : (-W') (u - s) ω = -(W u ω - W s ω) := by simp [W', huv]
      have h3 : -(W u ω - W s ω) ≤ max (processRunningMax W' (t - s) ω)
          (processRunningMax (-W') (t - s) ω) := (h2 ▸ h1).trans (le_max_right _ _)
      linarith
    · have h1 : W' (u - s) ω ≤ processRunningMax W' (t - s) ω :=
        le_processRunningMax_of_mem_Icc hW'_cont hv_mem
      have h2 : W' (u - s) ω = W u ω - W s ω := by simp [W', huv]
      exact (h2 ▸ h1).trans (le_max_left _ _)
  · refine max_le ?_ ?_
    · rw [processRunningMax_le_iff hW'_cont]
      intro v hv
      have hmem : s + v ∈ Icc s t :=
        ⟨le_self_add, (add_le_add_right hv.2 s).trans_eq (add_tsub_cancel_of_le hst)⟩
      exact (le_abs_self _).trans (le_incrementRunningMaxAbs_of_mem_Icc hcont hmem)
    · rw [processRunningMax_le_iff hneg_cont]
      intro v hv
      have hmem : s + v ∈ Icc s t :=
        ⟨le_self_add, (add_le_add_right hv.2 s).trans_eq (add_tsub_cancel_of_le hst)⟩
      have hneg_le : (-W') v ω ≤ |W (s + v) ω - W s ω| := by
        simpa [W'] using neg_le_abs (W (s + v) ω - W s ω)
      exact hneg_le.trans (le_incrementRunningMaxAbs_of_mem_Icc hcont hmem)

/-- Borel measurability of `incrementRunningMaxAbs W s t` whenever each coordinate `W u` is
measurable and every path is continuous. -/
@[fun_prop]
theorem measurable_incrementRunningMaxAbs {mΩ : MeasurableSpace Ω} {W : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ u, Measurable (W u)) (hcont : ∀ ω, Continuous (W · ω)) (s t : ℝ≥0) :
    Measurable (incrementRunningMaxAbs W s t) := by
  by_cases hst : s ≤ t
  · let W' : ℝ≥0 → Ω → ℝ := fun v ω ↦ W (s + v) ω - W s ω
    have hW'_meas : ∀ v, Measurable (W' v) := fun v ↦ (hmeas (s + v)).sub (hmeas s)
    have hW'_cont : ∀ ω, Continuous (W' · ω) := fun ω ↦
      ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
    have heq : incrementRunningMaxAbs W s t = fun ω ↦
        max (processRunningMax W' (t - s) ω) (processRunningMax (-W') (t - s) ω) :=
      funext fun ω ↦ incrementRunningMaxAbs_eq_max_processRunningMax (hcont ω) hst
    rw [heq]
    exact (measurable_processRunningMax hW'_meas hW'_cont (t - s)).max
      (measurable_processRunningMax (fun v ↦ (hW'_meas v).neg)
        (fun ω ↦ (hW'_cont ω).neg) (t - s))
  · have hempty : Icc s t = ∅ := Icc_eq_empty hst
    have hconst : incrementRunningMaxAbs W s t = fun _ ↦ sSup (∅ : Set ℝ) := by
      ext ω
      simp [incrementRunningMaxAbs_def, hempty]
    rw [hconst]
    exact measurable_const

end IncrementRunningMaxDef

/-! ### 2. Countable Rational Supremum Representation -/

section RationalSup

variable {Ω : Type*}

/-- On a continuous path with `s ≤ t`, `incrementRunningMaxAbs W s t ω` equals the supremum of
`|W u ω - W s ω|` over `s`, `t`, and rationals `q : ℚ` lying in `[s, t]`. -/
private lemma incrementRunningMaxAbs_le_iff_rat {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) {s t : ℝ≥0} (hst : s ≤ t) (r : ℝ) :
    incrementRunningMaxAbs W s t ω ≤ r ↔
      |W t ω - W s ω| ≤ r ∧ ∀ q : ℚ, s ≤ (q : ℝ).toNNReal → (q : ℝ).toNNReal ≤ t →
        |W (q : ℝ).toNNReal ω - W s ω| ≤ r := by
  rw [incrementRunningMaxAbs_le_iff hcont hst]
  refine ⟨fun h ↦ ⟨h t ⟨hst, le_rfl⟩, fun q hsq hqt ↦ h (q : ℝ).toNNReal ⟨hsq, hqt⟩⟩, ?_⟩
  rintro ⟨ht, hq⟩ u ⟨hsu, hut⟩
  rcases hsu.eq_or_lt with rfl | hsu_lt
  · simpa using (abs_nonneg _).trans ht
  rcases hut.eq_or_lt with rfl | hut_lt
  · exact ht
  have hcont_abs : Continuous (fun v : ℝ≥0 ↦ |W v ω - W s ω|) :=
    (hcont.sub continuous_const).abs
  by_contra hgt
  push Not at hgt
  have hopen_Ioo : IsOpen (Ioo s t ∩ {v : ℝ≥0 | r < |W v ω - W s ω|}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const hcont_abs)
  have hu_mem : u ∈ Ioo s t ∩ {v : ℝ≥0 | r < |W v ω - W s ω|} := ⟨⟨hsu_lt, hut_lt⟩, hgt⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen_Ioo u hu_mem
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right (u : ℝ) hε_pos)
  have hq_nn : 0 ≤ (q : ℝ) := u.coe_nonneg.trans hq_lo.le
  have hdist : dist (q : ℝ).toNNReal u < ε := by
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_nn, abs_of_pos (sub_pos.mpr hq_lo)]
    linarith
  have hq_in := hball (Metric.mem_ball.mpr hdist)
  exact not_lt_of_ge (hq q hq_in.1.1.le hq_in.1.2.le) hq_in.2

private lemma comap_incrementRunningMaxAbs_le_comap_shifted {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (W · ω)) (s t : ℝ≥0) :
    MeasurableSpace.comap (incrementRunningMaxAbs W s t) inferInstance ≤
      MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ W (s + u) ω - W s ω) inferInstance := by
  let X : Ω → ℝ≥0 → ℝ := fun ω u ↦ W (s + u) ω - W s ω
  have hmeas_X :
      Measurable[MeasurableSpace.comap X inferInstance] (incrementRunningMaxAbs W s t) := by
    by_cases hst : s ≤ t
    · refine measurable_of_Iic fun r ↦ ?_
      have hset : incrementRunningMaxAbs W s t ⁻¹' Iic r =
          {ω | |X ω (t - s)| ≤ r} ∩
            ⋂ (q : ℚ), ⋂ (_ : s ≤ (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal ≤ t),
              {ω | |X ω ((q : ℝ).toNNReal - s)| ≤ r} := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq, mem_iInter, X]
        rw [incrementRunningMaxAbs_le_iff_rat (hcont ω) hst r, add_tsub_cancel_of_le hst]
        refine and_congr Iff.rfl ⟨fun h q hq ↦ ?_, fun h q h1 h2 ↦ ?_⟩
        · simpa [add_tsub_cancel_of_le hq.1] using h q hq.1 hq.2
        · simpa [add_tsub_cancel_of_le h1] using h q ⟨h1, h2⟩
      rw [hset]
      have hcoord : ∀ u : ℝ≥0,
          Measurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ X ω u) := fun u ↦
        (measurable_pi_apply u).comp (comap_measurable X)
      refine (measurableSet_le (continuous_abs.measurable.comp (hcoord (t - s)))
        measurable_const).inter ?_
      refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
      exact measurableSet_le (continuous_abs.measurable.comp (hcoord ((q : ℝ).toNNReal - s)))
        measurable_const
    · have hempty : Icc s t = ∅ := Icc_eq_empty hst
      have hconst : incrementRunningMaxAbs W s t = fun _ ↦ sSup (∅ : Set ℝ) := by
        ext ω
        simp [incrementRunningMaxAbs_def, hempty]
      rw [hconst]
      exact measurable_const
  exact hmeas_X.comap_le

end RationalSup

end ProbabilityTheory

/-! ### 3. Independence of Post-`s` Increments and Running Maxima from `ℱ s` -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section Independence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Independence of the entire post-`s` shifted process from `ℱ s`**: for a filtered
pre-Brownian motion with continuous sample paths, `ω ↦ (u ↦ W (s + u) ω - W s ω)` is
independent of `ℱ s`. -/
theorem indep_comap_shifted_filtration (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ W (s + u) ω - W s ω) inferInstance)
      (ℱ s) P := by
  have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ (s : WithTop ℝ≥0)) := isStoppingTime_const ℱ s
  have hfin : ∀ᵐ _ : Ω ∂P, (s : WithTop ℝ≥0) ≠ ⊤ :=
    Eventually.of_forall fun _ ↦ WithTop.coe_ne_top
  have hind := hW.indep_shiftedBrownian_stoppedMeasurableSpace hcont hτ hfin
  rw [IsStoppingTime.measurableSpace_const] at hind
  have heq : (fun ω (u : ℝ≥0) ↦ shiftedBrownian W (fun _ ↦ (s : WithTop ℝ≥0)) u ω) =
      fun ω (u : ℝ≥0) ↦ W (s + u) ω - W s ω := by
    ext ω u
    rw [shiftedBrownian_const, add_comm]
  rwa [heq] at hind

/-- **Independence of `(W t - W s, incrementRunningMaxAbs W s t)` from `ℱ s`**: for a filtered
pre-Brownian motion with continuous sample paths and `s ≤ t`, the pair consisting of the terminal
increment and the two-sided running maximum over `[s, t]` is independent of `ℱ s`. -/
theorem indep_comap_pair_incrementRunningMaxAbs_filtration
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ (W t ω - W s ω, incrementRunningMaxAbs W s t ω))
      inferInstance) (ℱ s) P := by
  let X : Ω → ℝ≥0 → ℝ := fun ω u ↦ W (s + u) ω - W s ω
  have h1 : Measurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ W t ω - W s ω) := by
    have heq : (fun ω ↦ W t ω - W s ω) = fun ω ↦ X ω (t - s) := by
      ext ω
      simp [X, add_tsub_cancel_of_le hst]
    rw [heq]
    exact (measurable_pi_apply (t - s)).comp (comap_measurable X)
  have h2 : Measurable[MeasurableSpace.comap X inferInstance] (incrementRunningMaxAbs W s t) :=
    (comap_measurable _).mono (comap_incrementRunningMaxAbs_le_comap_shifted hcont s t) le_rfl
  exact indep_of_indep_of_le_left (hW.indep_comap_shifted_filtration hcont s)
    (h1.prodMk h2).comap_le

/-- **Independence of `incrementRunningMaxAbs W s t` from `ℱ s`**. -/
theorem indep_comap_incrementRunningMaxAbs_filtration
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω)) (s t : ℝ≥0) :
    Indep (MeasurableSpace.comap (incrementRunningMaxAbs W s t) inferInstance) (ℱ s) P :=
  indep_of_indep_of_le_left (hW.indep_comap_shifted_filtration hcont s)
    (comap_incrementRunningMaxAbs_le_comap_shifted hcont s t)

/-- Any `ℱ s`-strongly-measurable random variable `Z` is independent of the pair
`(W t - W s, incrementRunningMaxAbs W s t)` for `s ≤ t`. -/
theorem indepFun_pair_incrementRunningMaxAbs_of_stronglyMeasurable
    {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → E} (hZ : StronglyMeasurable[ℱ s] Z) :
    IndepFun Z (fun ω ↦ (W t ω - W s ω, incrementRunningMaxAbs W s t ω)) P :=
  (IndepFun_iff_Indep _ _ _).mpr <|
    (indep_of_indep_of_le_right
      (hW.indep_comap_pair_incrementRunningMaxAbs_filtration hcont hst) hZ.measurable.comap_le).symm

/-- Any `ℱ s`-strongly-measurable random variable `Z` is independent of
`incrementRunningMaxAbs W s t`. -/
theorem indepFun_incrementRunningMaxAbs_of_stronglyMeasurable
    {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (s t : ℝ≥0) {Z : Ω → E} (hZ : StronglyMeasurable[ℱ s] Z) :
    IndepFun Z (incrementRunningMaxAbs W s t) P :=
  (IndepFun_iff_Indep _ _ _).mpr <|
    (indep_of_indep_of_le_right
      (hW.indep_comap_incrementRunningMaxAbs_filtration hcont s t) hZ.measurable.comap_le).symm

/-- For any event `A ∈ ℱ s` and threshold `r : ℝ`, `A` and
`{ω | incrementRunningMaxAbs W s t ω ≤ r}` are independent under `P`. -/
theorem indepSet_incrementRunningMaxAbs_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (s t : ℝ≥0) (r : ℝ) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    IndepSet A {ω | incrementRunningMaxAbs W s t ω ≤ r} P := by
  have hind := (hW.indep_comap_incrementRunningMaxAbs_filtration hcont s t).symm
  have hB : MeasurableSet[MeasurableSpace.comap (incrementRunningMaxAbs W s t) inferInstance]
      {ω | incrementRunningMaxAbs W s t ω ≤ r} :=
    ⟨Iic r, measurableSet_Iic, rfl⟩
  rw [IndepSet_iff_Indep]
  exact indep_of_indep_of_le hind
    (MeasurableSpace.generateFrom_le fun S hS ↦ by rcases hS with rfl; exact hA)
    (MeasurableSpace.generateFrom_le fun S hS ↦ by rcases hS with rfl; exact hB)

end Independence

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### 4. Sub-Gaussian Reflection Tail Bound -/

namespace ProbabilityTheory.IsPreBrownianReal

section TailBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma hasSubgaussianMGF_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    HasSubgaussianMGF X v P where
  integrable_exp_mul t :=
    hX.integrable_fun_comp (integrable_exp_mul_gaussianReal t)
  mgf_le t := by
    rw [mgf_gaussianReal hX t, zero_mul, zero_add]

private lemma measureReal_le_processRunningMax_le_two_exp
    (hW : IsPreBrownianReal W P) (hmeas : ∀ u, StronglyMeasurable (W u))
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ processRunningMax W T ω} ≤ 2 * exp (-r ^ 2 / (2 * (T : ℝ))) := by
  have hfilt := hW.isFilteredPreBrownianReal_natural hmeas
  have hrefl := hfilt.measure_le_processRunningMax_eq_two_mul hcont h0 hT hr
  have hsubg := hasSubgaussianMGF_of_hasLaw_gaussianReal (hW.hasLaw_eval T)
  have hchern := hsubg.measure_ge_le hr
  have hreal : P.real {ω | r ≤ processRunningMax W T ω} = 2 * P.real {ω | r ≤ W T ω} := by
    simp only [Measure.real, hrefl, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  rw [hreal]
  linarith

/-- **Sub-Gaussian reflection tail bound (non-strict inequality)**: for a pre-Brownian motion `W`
with strongly measurable coordinates and continuous sample paths, `s < t`, and `0 ≤ r`,
`P.real {ω | r ≤ incrementRunningMaxAbs W s t ω} ≤ 4 * exp (-r ^ 2 / (2 * ((t : ℝ) - s)))`. -/
theorem measureReal_le_incrementRunningMaxAbs_le (hW : IsPreBrownianReal W P)
    (hmeas : ∀ u, StronglyMeasurable (W u)) (hcont : ∀ ω, Continuous (W · ω))
    {s t : ℝ≥0} (hst : s < t) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ incrementRunningMaxAbs W s t ω} ≤
      4 * exp (-r ^ 2 / (2 * ((t : ℝ) - (s : ℝ)))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let W' : ℝ≥0 → Ω → ℝ := fun v ω ↦ W (s + v) ω - W s ω
  have hW' : IsPreBrownianReal W' P := hW.shift s
  have hW'_meas : ∀ v, StronglyMeasurable (W' v) := fun v ↦ (hmeas (s + v)).sub (hmeas s)
  have hW'_cont : ∀ ω, Continuous (W' · ω) := fun ω ↦
    ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hW'_zero : ∀ ω, W' 0 ω = 0 := fun ω ↦ by simp [W']
  have hnegW' : IsPreBrownianReal (-W') P := hW'.neg
  have hnegW'_meas : ∀ v, StronglyMeasurable ((-W') v) := fun v ↦ (hW'_meas v).neg
  have hnegW'_cont : ∀ ω, Continuous ((-W') · ω) := fun ω ↦ (hW'_cont ω).neg
  have hnegW'_zero : ∀ ω, (-W') 0 ω = 0 := fun ω ↦ by simp [W']
  have hT_pos : 0 < t - s := tsub_pos_of_lt hst
  have hT_coe : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst.le
  have hsub : {ω | r ≤ incrementRunningMaxAbs W s t ω} ⊆
      {ω | r ≤ processRunningMax W' (t - s) ω} ∪
        {ω | r ≤ processRunningMax (-W') (t - s) ω} := by
    intro ω hω
    rw [mem_ofPred_eq, incrementRunningMaxAbs_eq_max_processRunningMax (hcont ω) hst.le,
      le_max_iff] at hω
    exact hω
  have h1 := measureReal_le_processRunningMax_le_two_exp hW' hW'_meas hW'_cont hW'_zero hT_pos hr
  have h2 := measureReal_le_processRunningMax_le_two_exp
    hnegW' hnegW'_meas hnegW'_cont hnegW'_zero hT_pos hr
  rw [hT_coe] at h1 h2
  calc P.real {ω | r ≤ incrementRunningMaxAbs W s t ω}
      ≤ P.real ({ω | r ≤ processRunningMax W' (t - s) ω} ∪
          {ω | r ≤ processRunningMax (-W') (t - s) ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | r ≤ processRunningMax W' (t - s) ω} +
          P.real {ω | r ≤ processRunningMax (-W') (t - s) ω} := measureReal_union_le _ _
    _ ≤ 2 * exp (-r ^ 2 / (2 * ((t : ℝ) - (s : ℝ)))) +
          2 * exp (-r ^ 2 / (2 * ((t : ℝ) - (s : ℝ)))) := add_le_add h1 h2
    _ = 4 * exp (-r ^ 2 / (2 * ((t : ℝ) - (s : ℝ)))) := by ring

/-- **Sub-Gaussian reflection tail bound (strict inequality)**: for a pre-Brownian motion `W`
with strongly measurable coordinates and continuous sample paths, `s < t`, and `0 ≤ r`,
`P.real {ω | r < incrementRunningMaxAbs W s t ω} ≤ 4 * exp (-r ^ 2 / (2 * ((t : ℝ) - s)))`. -/
theorem measureReal_lt_incrementRunningMaxAbs_le (hW : IsPreBrownianReal W P)
    (hmeas : ∀ u, StronglyMeasurable (W u)) (hcont : ∀ ω, Continuous (W · ω))
    {s t : ℝ≥0} (hst : s < t) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < incrementRunningMaxAbs W s t ω} ≤
      4 * exp (-r ^ 2 / (2 * ((t : ℝ) - (s : ℝ)))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsub : {ω | r < incrementRunningMaxAbs W s t ω} ⊆
      {ω | r ≤ incrementRunningMaxAbs W s t ω} :=
    fun _ h ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp h))
  exact (measureReal_mono hsub).trans
    (hW.measureReal_le_incrementRunningMaxAbs_le hmeas hcont hst hr)

/-- **Sub-Gaussian reflection tail bound for `s ≤ t`**: works without strict `s < t` since the
left-hand side vanishes when `s = t` and `0 ≤ r`. -/
theorem measureReal_lt_incrementRunningMaxAbs_le_of_le (hW : IsPreBrownianReal W P)
    (hmeas : ∀ u, StronglyMeasurable (W u)) (hcont : ∀ ω, Continuous (W · ω))
    {s t : ℝ≥0} (hst : s ≤ t) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < incrementRunningMaxAbs W s t ω} ≤
      4 * exp (-r ^ 2 / (2 * ((t : ℝ) - (s : ℝ)))) := by
  rcases hst.eq_or_lt with rfl | hlt
  · have hempty : {ω | r < incrementRunningMaxAbs W s s ω} = ∅ := by
      ext ω
      simp [not_lt.mpr hr]
    rw [hempty, measureReal_empty]
    positivity
  · exact hW.measureReal_lt_incrementRunningMaxAbs_le hmeas hcont hlt hr

end TailBound

/-! ### 5. Odd-Moment Symmetry on Running-Maximum Balls -/

section OddMomentSymmetry

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Projective-limit symmetry on `ℚ ⊕ Unit`: for any pre-Brownian motion `B` with measurable
coordinates, the countable evaluation vector `(B q.toNNReal, B T)` has the same law as its
negation. -/
private lemma map_neg_countable_eq_self {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ u, Measurable (B u)) (T : ℝ≥0) :
    let idx : ℚ ⊕ Unit → ℝ≥0 := Sum.elim (fun q : ℚ ↦ (q : ℝ).toNNReal) (fun _ ↦ T)
    let Φ : Ω → (ℚ ⊕ Unit → ℝ) := fun ω i ↦ B (idx i) ω
    (P.map Φ).map (fun x : ℚ ⊕ Unit → ℝ ↦ -x) = P.map Φ := by
  intro idx Φ
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun i ↦ hmeas (idx i)
  have hneg_meas : Measurable (fun x : ℚ ⊕ Unit → ℝ ↦ -x) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  let Q : ∀ I : Finset (ℚ ⊕ Unit), Measure (∀ i : I, ℝ) := fun I ↦ (P.map Φ).map I.restrict
  have hQ_fin : ∀ I : Finset (ℚ ⊕ Unit), IsFiniteMeasure (Q I) := fun I ↦ by
    dsimp [Q]
    infer_instance
  have hlim₁ : IsProjectiveLimit ((P.map Φ).map (fun x : ℚ ⊕ Unit → ℝ ↦ -x)) Q := by
    intro I
    dsimp [Q]
    have hrest_meas : Measurable (I.restrict : (ℚ ⊕ Unit → ℝ) → (I → ℝ)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    rw [Measure.map_map hrest_meas hneg_meas,
      Measure.map_map (hrest_meas.comp hneg_meas) hΦ_meas,
      Measure.map_map hrest_meas hΦ_meas]
    let J : Finset ℝ≥0 := I.image idx
    let pull : (J → ℝ) → (I → ℝ) := fun y i ↦ y ⟨idx i.val, Finset.mem_image_of_mem idx i.property⟩
    have hpull_meas : Measurable pull :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hcomp_neg : ((I.restrict ∘ (fun x : ℚ ⊕ Unit → ℝ ↦ -x)) ∘ Φ) =
        pull ∘ (fun ω ↦ J.restrict ((-B) · ω)) := by
      ext ω i
      rfl
    have hcomp_pos : (I.restrict ∘ Φ) = pull ∘ (fun ω ↦ J.restrict (B · ω)) := by
      ext ω i
      rfl
    have hJ_meas : Measurable (fun ω ↦ J.restrict (B · ω)) :=
      measurable_pi_iff.mpr fun j ↦ hmeas j.val
    have hJneg_meas : Measurable (fun ω ↦ J.restrict ((-B) · ω)) :=
      measurable_pi_iff.mpr fun j ↦ (hmeas j.val).neg
    rw [hcomp_neg, hcomp_pos, ← Measure.map_map hpull_meas hJneg_meas,
      ← Measure.map_map hpull_meas hJ_meas, (hB.neg.hasLaw J).map_eq, (hB.hasLaw J).map_eq]
  have hlim₂ : IsProjectiveLimit (P.map Φ) Q := fun _ ↦ rfl
  exact hlim₁.unique hlim₂

/-- **Odd-moment symmetry on running-maximum balls**: for any pre-Brownian motion `W` with
measurable coordinates and continuous sample paths, `s ≤ t`, `r : ℝ`, and `k : ℕ`,
`∫ ω in {ω | incrementRunningMaxAbs W s t ω ≤ r}, (W t ω - W s ω) ^ (2 * k + 1) ∂P = 0`. -/
theorem setIntegral_sub_pow_odd_incrementRunningMaxAbs_le_eq_zero
    (hW : IsPreBrownianReal W P) (hmeas : ∀ u, Measurable (W u))
    (hcont : ∀ ω, Continuous (W · ω)) {s t : ℝ≥0} (hst : s ≤ t) (r : ℝ) (k : ℕ) :
    ∫ ω in {ω | incrementRunningMaxAbs W s t ω ≤ r}, (W t ω - W s ω) ^ (2 * k + 1) ∂P = 0 := by
  let T : ℝ≥0 := t - s
  let B : ℝ≥0 → Ω → ℝ := fun v ω ↦ W (s + v) ω - W s ω
  have hB : IsPreBrownianReal B P := hW.shift s
  have hB_meas : ∀ v, Measurable (B v) := fun v ↦ (hmeas (s + v)).sub (hmeas s)
  have hB_cont : ∀ ω, Continuous (B · ω) := fun ω ↦
    ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  let idx : ℚ ⊕ Unit → ℝ≥0 := Sum.elim (fun q : ℚ ↦ (q : ℝ).toNNReal) (fun _ ↦ T)
  let Φ : Ω → (ℚ ⊕ Unit → ℝ) := fun ω i ↦ B (idx i) ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun i ↦ hB_meas (idx i)
  let S : Set (ℚ ⊕ Unit → ℝ) :=
    {x | |x (Sum.inr ())| ≤ r} ∩
      ⋂ (q : ℚ), ⋂ (_ : (q : ℝ).toNNReal ≤ T), {x | |x (Sum.inl q)| ≤ r}
  have hS_meas : MeasurableSet S := by
    refine (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _))
      measurable_const).inter ?_
    refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const
  have hS_symm : ∀ x : ℚ ⊕ Unit → ℝ, -x ∈ S ↔ x ∈ S := by
    intro x
    simp [S]
  have hpre : Φ ⁻¹' S = {ω | incrementRunningMaxAbs W s t ω ≤ r} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, S, mem_inter_iff, mem_iInter, Φ, idx,
      Sum.elim_inr, Sum.elim_inl, B, T]
    rw [incrementRunningMaxAbs_le_iff (hcont ω) hst r, add_tsub_cancel_of_le hst]
    constructor
    · rintro ⟨ht_le, hq_le⟩ u ⟨hsu, hut⟩
      let v : ℝ≥0 := u - s
      have hv_eq : s + v = u := add_tsub_cancel_of_le hsu
      have hv_le : v ≤ t - s := tsub_le_tsub_right hut s
      rw [← hv_eq]
      rcases hv_le.eq_or_lt with hvt | hv_lt
      · simpa [hvt, add_tsub_cancel_of_le hst] using ht_le
      rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ v) with hv0 | hv_pos
      · have h0 := hq_le 0 (by simp)
        simpa [← hv0] using h0
      by_contra hgt
      push Not at hgt
      have hopen : IsOpen (Ioo (0 : ℝ≥0) (t - s) ∩ {y : ℝ≥0 | r < |B y ω|}) :=
        isOpen_Ioo.inter (isOpen_lt continuous_const (hB_cont ω).abs)
      have hv_mem : v ∈ Ioo (0 : ℝ≥0) (t - s) ∩ {y : ℝ≥0 | r < |B y ω|} := ⟨⟨hv_pos, hv_lt⟩, hgt⟩
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen v hv_mem
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right (v : ℝ) hε_pos)
      have hq_nn : 0 ≤ (q : ℝ) := v.coe_nonneg.trans hq_lo.le
      have hdist : dist (q : ℝ).toNNReal v < ε := by
        rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_nn, abs_of_pos (sub_pos.mpr hq_lo)]
        linarith
      have hq_in := hball (Metric.mem_ball.mpr hdist)
      exact not_lt_of_ge (hq_le q hq_in.1.2.le) hq_in.2
    · intro h
      refine ⟨h t ⟨hst, le_rfl⟩, fun q hqT ↦ ?_⟩
      exact h (s + (q : ℝ).toNNReal)
        ⟨le_self_add, (add_le_add_right hqT s).trans_eq (add_tsub_cancel_of_le hst)⟩
  let g : (ℚ ⊕ Unit → ℝ) → ℝ := fun x ↦ S.indicator (fun y ↦ y (Sum.inr ()) ^ (2 * k + 1)) x
  have hg_meas : Measurable g :=
    ((measurable_pi_apply _).pow_const (2 * k + 1)).indicator hS_meas
  have hrew : ∫ ω in {ω | incrementRunningMaxAbs W s t ω ≤ r}, (W t ω - W s ω) ^ (2 * k + 1) ∂P =
      ∫ x, g x ∂(P.map Φ) := by
    rw [integral_map hΦ_meas.aemeasurable hg_meas.aestronglyMeasurable]
    have hfn : (fun ω ↦ g (Φ ω)) =
        {ω | incrementRunningMaxAbs W s t ω ≤ r}.indicator
          (fun ω ↦ (W t ω - W s ω) ^ (2 * k + 1)) := by
      ext ω
      dsimp only [g]
      by_cases hmem : ω ∈ {ω | incrementRunningMaxAbs W s t ω ≤ r}
      · have hmem' : Φ ω ∈ S := by rwa [← mem_preimage, hpre]
        rw [indicator_of_mem hmem', indicator_of_mem hmem]
        simp [Φ, idx, B, T, add_tsub_cancel_of_le hst]
      · have hmem' : Φ ω ∉ S := by rwa [← mem_preimage, hpre]
        rw [indicator_of_notMem hmem', indicator_of_notMem hmem]
    rw [hfn, integral_indicator (measurableSet_le
      (measurable_incrementRunningMaxAbs hmeas hcont s t) measurable_const)]
  have hneg_meas : Measurable (fun x : ℚ ⊕ Unit → ℝ ↦ -x) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  have hsym := map_neg_countable_eq_self hB hB_meas T
  have hflip : ∫ x, g x ∂(P.map Φ) = -(∫ x, g x ∂(P.map Φ)) := by
    calc ∫ x, g x ∂(P.map Φ)
        = ∫ x, g x ∂((P.map Φ).map (fun x : ℚ ⊕ Unit → ℝ ↦ -x)) := by rw [hsym]
      _ = ∫ x, g (-x) ∂(P.map Φ) :=
          integral_map hneg_meas.aemeasurable hg_meas.aestronglyMeasurable
      _ = ∫ x, -g x ∂(P.map Φ) := by
          congr 1 with x
          dsimp only [g]
          by_cases hx : x ∈ S
          · rw [indicator_of_mem ((hS_symm x).mpr hx), indicator_of_mem hx, Pi.neg_apply,
              (odd_two_mul_add_one k).neg_pow]
          · rw [indicator_of_notMem (mt (hS_symm x).mp hx), indicator_of_notMem hx, neg_zero]
      _ = -(∫ x, g x ∂(P.map Φ)) := integral_neg _
  rw [hrew]
  linarith

end OddMomentSymmetry

/-! ### 6. All-Order Polynomial Moments and Integrability -/

section PolynomialMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma doubleFactorial_two_mul_sub_one_le (m : ℕ) :
    (2 * m - 1).doubleFactorial ≤ 2 ^ m * m.factorial := by
  cases m with
  | zero => simp [Nat.doubleFactorial]
  | succ k =>
    have hle : (2 * (k + 1) - 1).doubleFactorial ≤ (2 * (k + 1)).doubleFactorial := by
      have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h1, h2]
      clear h1 h2
      induction k with
      | zero => decide
      | succ j ih =>
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
          show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega,
          Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
        exact Nat.mul_le_mul (by omega) ih
    exact hle.trans_eq (Nat.doubleFactorial_two_mul (k + 1))

/-- **Polynomial moment bound for squared Brownian increments**: for any pre-Brownian motion `W`,
`s ≤ t`, and `m : ℕ`,
`∫ ω, ((W t ω - W s ω) ^ 2) ^ m ∂P ≤ 2 ^ m * m! * ((t : ℝ) - s) ^ m`. -/
theorem integral_sub_sq_pow_le (hW : IsPreBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) :
    ∫ ω, ((W t ω - W s ω) ^ 2) ^ m ∂P ≤
      (2 : ℝ) ^ m * (m.factorial : ℝ) * ((t : ℝ) - (s : ℝ)) ^ m := by
  have heq : (fun ω ↦ ((W t ω - W s ω) ^ 2) ^ m) = fun ω ↦ (W t ω - W s ω) ^ (2 * m) := by
    ext ω
    rw [← pow_mul]
  rw [heq, hW.integral_sub_pow_two_mul s t m,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
  have hdf : ((2 * m - 1).doubleFactorial : ℝ) ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) := by
    exact_mod_cast doubleFactorial_two_mul_sub_one_le m
  exact mul_le_mul_of_nonneg_right hdf (pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) m)

private lemma hasLaw_shifted_processRunningMax_foldedNormal
    (hW : IsPreBrownianReal W P) (hmeas : ∀ u, StronglyMeasurable (W u))
    (hcont : ∀ ω, Continuous (W · ω)) {s t : ℝ≥0} (hst : s < t) :
    HasLaw (processRunningMax (fun v ω ↦ W (s + v) ω - W s ω) (t - s))
      (foldedNormalMeasure 0 √((t - s : ℝ≥0) : ℝ)) P := by
  have hW'_filt := (hW.shift s).isFilteredPreBrownianReal_natural
    (fun v ↦ (hmeas (s + v)).sub (hmeas s))
  exact hW'_filt.hasLaw_processRunningMax_foldedNormalMeasure
    (fun ω ↦ ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const)
    (fun ω ↦ by simp) (tsub_pos_of_lt hst)

private lemma hasLaw_neg_shifted_processRunningMax_foldedNormal
    (hW : IsPreBrownianReal W P) (hmeas : ∀ u, StronglyMeasurable (W u))
    (hcont : ∀ ω, Continuous (W · ω)) {s t : ℝ≥0} (hst : s < t) :
    HasLaw (processRunningMax (-(fun v ω ↦ W (s + v) ω - W s ω)) (t - s))
      (foldedNormalMeasure 0 √((t - s : ℝ≥0) : ℝ)) P := by
  have hneg_filt := (hW.shift s).neg.isFilteredPreBrownianReal_natural
    (fun v ↦ ((hmeas (s + v)).sub (hmeas s)).neg)
  exact hneg_filt.hasLaw_processRunningMax_foldedNormalMeasure
    (fun ω ↦ (((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const).neg)
    (fun ω ↦ by simp) (tsub_pos_of_lt hst)

/-- **Integrability of all polynomial powers of `incrementRunningMaxAbs W s t`** for `s ≤ t`. -/
theorem integrable_incrementRunningMaxAbs_pow (hW : IsPreBrownianReal W P)
    (hmeas : ∀ u, StronglyMeasurable (W u)) (hcont : ∀ ω, Continuous (W · ω))
    {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) :
    Integrable (fun ω ↦ incrementRunningMaxAbs W s t ω ^ m) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases hst.eq_or_lt with rfl | hlt
  · simp_rw [incrementRunningMaxAbs_self]
    exact integrable_const _
  · let W' : ℝ≥0 → Ω → ℝ := fun v ω ↦ W (s + v) ω - W s ω
    have hlaw₁ := hasLaw_shifted_processRunningMax_foldedNormal hW hmeas hcont hlt
    have hlaw₂ := hasLaw_neg_shifted_processRunningMax_foldedNormal hW hmeas hcont hlt
    have hint₁ := hlaw₁.integrable_pow_foldedNormalMeasure m
    have hint₂ := hlaw₂.integrable_pow_foldedNormalMeasure m
    have hM_meas : Measurable (incrementRunningMaxAbs W s t) :=
      measurable_incrementRunningMaxAbs (fun u ↦ (hmeas u).measurable) hcont s t
    refine (hint₁.add hint₂).mono' (hM_meas.pow_const m).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnonneg : 0 ≤ incrementRunningMaxAbs W s t ω :=
      incrementRunningMaxAbs_nonneg (hcont ω) hst
    have hM₁_nn : 0 ≤ processRunningMax W' (t - s) ω := by
      have h0 : W' 0 ω = 0 := by simp [W']
      have hcont' : Continuous (W' · ω) :=
        ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
      exact h0 ▸ le_processRunningMax_of_mem_Icc hcont' ⟨le_rfl, bot_le⟩
    have hM₂_nn : 0 ≤ processRunningMax (-W') (t - s) ω := by
      have h0 : (-W') 0 ω = 0 := by simp [W']
      have hcont' : Continuous ((-W') · ω) :=
        (((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const).neg
      exact h0 ▸ le_processRunningMax_of_mem_Icc hcont' ⟨le_rfl, bot_le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnonneg m),
      incrementRunningMaxAbs_eq_max_processRunningMax (hcont ω) hst]
    rcases le_total (processRunningMax W' (t - s) ω) (processRunningMax (-W') (t - s) ω)
        with hle | hle
    · rw [max_eq_right hle]
      exact le_add_of_nonneg_left (pow_nonneg hM₁_nn m)
    · rw [max_eq_left hle]
      exact le_add_of_nonneg_right (pow_nonneg hM₂_nn m)

private lemma integral_pow_foldedNormal_zero_le (v : ℝ≥0) (hv : 0 < v) (m : ℕ) :
    ∫ x, x ^ m ∂foldedNormalMeasure 0 √(v : ℝ) ≤
      (2 : ℝ) ^ m * √(m.factorial : ℝ) * (v : ℝ) ^ ((m : ℝ) / 2) := by
  have hs : 0 < √(v : ℝ) := sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  have hsq : (√(v : ℝ) ^ 2).toNNReal = v := by
    ext
    simp [sq_sqrt v.coe_nonneg]
  have hlaw : foldedNormalMeasure 0 √(v : ℝ) = (gaussianReal 0 v).map (|·|) := by
    rw [foldedNormalMeasure_of_scale_pos hs, hsq]
  rw [hlaw, integral_map continuous_abs.measurable.aemeasurable (by fun_prop)]
  have heven_bound (k : ℕ) :
      ∫ x, |x| ^ (2 * k) ∂gaussianReal 0 v ≤
        (2 : ℝ) ^ k * (k.factorial : ℝ) * (v : ℝ) ^ k := by
    have h1 : ∫ x, |x| ^ (2 * k) ∂gaussianReal 0 v =
        (v : ℝ) ^ k * ((2 * k - 1).doubleFactorial : ℝ) := by
      have hsq_eq : (fun x : ℝ ↦ |x| ^ (2 * k)) = fun x : ℝ ↦ (x - 0) ^ (2 * k) := by
        ext x
        rw [sub_zero, pow_mul, sq_abs, ← pow_mul]
      rw [hsq_eq, integral_sub_pow_two_mul_gaussianReal]
    rw [h1, mul_comm]
    have hdf : ((2 * k - 1).doubleFactorial : ℝ) ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by
      exact_mod_cast doubleFactorial_two_mul_sub_one_le k
    exact mul_le_mul_of_nonneg_right hdf (pow_nonneg v.coe_nonneg k)
  have hint_m : Integrable (fun x : ℝ ↦ |x| ^ m) (gaussianReal 0 v) := by
    have h := (TauCeti.integrable_pow_gaussianReal 0 v m).norm
    simpa only [Real.norm_eq_abs, abs_pow] using h
  have hint_2m : Integrable (fun x : ℝ ↦ |x| ^ (2 * m)) (gaussianReal 0 v) := by
    have h := (TauCeti.integrable_pow_gaussianReal 0 v (2 * m)).norm
    simpa only [Real.norm_eq_abs, abs_pow] using h
  have hcs : ∫ x, |x| ^ m ∂gaussianReal 0 v ≤
      √(∫ x, |x| ^ (2 * m) ∂gaussianReal 0 v) := by
    let c : ℝ := ∫ x, |x| ^ m ∂gaussianReal 0 v
    have hsq_int : 0 ≤ ∫ x, (|x| ^ m - c) ^ 2 ∂gaussianReal 0 v :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hexpand : (fun x : ℝ ↦ (|x| ^ m - c) ^ 2) =
        fun x : ℝ ↦ (|x| ^ (2 * m) - 2 * c * |x| ^ m) + c ^ 2 := by
      ext x
      have hpow : (|x| ^ m) ^ 2 = |x| ^ (2 * m) := by rw [← pow_mul, mul_comm]
      linear_combination hpow
    have hsub_int : Integrable (fun x : ℝ ↦ |x| ^ (2 * m) - 2 * c * |x| ^ m) (gaussianReal 0 v) :=
      hint_2m.sub (hint_m.const_mul (2 * c))
    have hlin : ∫ x, (|x| ^ m - c) ^ 2 ∂gaussianReal 0 v =
        (∫ x, |x| ^ (2 * m) ∂gaussianReal 0 v) - 2 * c * c + c ^ 2 := by
      rw [hexpand, integral_add hsub_int (integrable_const _),
        integral_sub hint_2m (hint_m.const_mul (2 * c)), integral_const_mul, integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hlin] at hsq_int
    have hc_sq : c ^ 2 ≤ ∫ x, |x| ^ (2 * m) ∂gaussianReal 0 v := by linarith
    exact Real.le_sqrt_of_sq_le hc_sq
  calc ∫ x, |x| ^ m ∂gaussianReal 0 v
      ≤ √(∫ x, |x| ^ (2 * m) ∂gaussianReal 0 v) := hcs
    _ ≤ √((2 : ℝ) ^ m * (m.factorial : ℝ) * (v : ℝ) ^ m) := Real.sqrt_le_sqrt (heven_bound m)
    _ = √((2 : ℝ) ^ m) * √(m.factorial : ℝ) * √((v : ℝ) ^ m) := by
        rw [sqrt_mul (by positivity), sqrt_mul (by positivity)]
    _ ≤ (2 : ℝ) ^ m * √(m.factorial : ℝ) * (v : ℝ) ^ ((m : ℝ) / 2) := by
        have h2 : √((2 : ℝ) ^ m) ≤ (2 : ℝ) ^ m := by
          rw [sqrt_le_left (by positivity)]
          calc (2 : ℝ) ^ m = (2 : ℝ) ^ m * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by positivity)
            _ = ((2 : ℝ) ^ m) ^ 2 := (sq _).symm
        have hv_eq : √((v : ℝ) ^ m) = (v : ℝ) ^ ((m : ℝ) / 2) := by
          rw [sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul v.coe_nonneg]
          congr 1
          ring
        rw [hv_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _)) (by positivity)

/-- **All-order polynomial moment bound for `incrementRunningMaxAbs`**: for any pre-Brownian motion
`W` with strongly measurable coordinates and continuous sample paths, `s ≤ t`, and `m : ℕ`,
`∫ ω, incrementRunningMaxAbs W s t ω ^ m ∂P ≤ 4 ^ m * √(m!) * ((t : ℝ) - s) ^ (m / 2)`. -/
theorem integral_incrementRunningMaxAbs_pow_le (hW : IsPreBrownianReal W P)
    (hmeas : ∀ u, StronglyMeasurable (W u)) (hcont : ∀ ω, Continuous (W · ω))
    {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) :
    ∫ ω, incrementRunningMaxAbs W s t ω ^ m ∂P ≤
      (4 : ℝ) ^ m * √(m.factorial : ℝ) * ((t : ℝ) - (s : ℝ)) ^ ((m : ℝ) / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  cases m with
  | zero =>
    simp
  | succ m' =>
    rcases hst.eq_or_lt with rfl | hlt
    · simp only [incrementRunningMaxAbs_self, zero_pow (Nat.succ_ne_zero m'), integral_zero,
        sub_self]
      positivity
    · let m := m' + 1
      let W' : ℝ≥0 → Ω → ℝ := fun v ω ↦ W (s + v) ω - W s ω
      have hlaw₁ := hasLaw_shifted_processRunningMax_foldedNormal hW hmeas hcont hlt
      have hlaw₂ := hasLaw_neg_shifted_processRunningMax_foldedNormal hW hmeas hcont hlt
      have hint₁ := hlaw₁.integrable_pow_foldedNormalMeasure m
      have hint₂ := hlaw₂.integrable_pow_foldedNormalMeasure m
      have hintM := hW.integrable_incrementRunningMaxAbs_pow hmeas hcont hst m
      have hle_pt : ∀ ω, incrementRunningMaxAbs W s t ω ^ m ≤
          processRunningMax W' (t - s) ω ^ m + processRunningMax (-W') (t - s) ω ^ m := fun ω ↦ by
        have hM₁_nn : 0 ≤ processRunningMax W' (t - s) ω := by
          have h0 : W' 0 ω = 0 := by simp [W']
          have hcont' : Continuous (W' · ω) :=
            ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
          exact h0 ▸ le_processRunningMax_of_mem_Icc hcont' ⟨le_rfl, bot_le⟩
        have hM₂_nn : 0 ≤ processRunningMax (-W') (t - s) ω := by
          have h0 : (-W') 0 ω = 0 := by simp [W']
          have hcont' : Continuous ((-W') · ω) :=
            (((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const).neg
          exact h0 ▸ le_processRunningMax_of_mem_Icc hcont' ⟨le_rfl, bot_le⟩
        rw [incrementRunningMaxAbs_eq_max_processRunningMax (hcont ω) hst]
        rcases le_total (processRunningMax W' (t - s) ω) (processRunningMax (-W') (t - s) ω)
            with hle | hle
        · rw [max_eq_right hle]
          exact le_add_of_nonneg_left (pow_nonneg hM₁_nn m)
        · rw [max_eq_left hle]
          exact le_add_of_nonneg_right (pow_nonneg hM₂_nn m)
      have hmono : ∫ ω, incrementRunningMaxAbs W s t ω ^ m ∂P ≤
          ∫ ω, processRunningMax W' (t - s) ω ^ m ∂P +
            ∫ ω, processRunningMax (-W') (t - s) ω ^ m ∂P := by
        rw [← integral_add hint₁ hint₂]
        exact integral_mono hintM (hint₁.add hint₂) hle_pt
      have hcomp₁ : ∫ ω, processRunningMax W' (t - s) ω ^ m ∂P =
          ∫ x, x ^ m ∂foldedNormalMeasure 0 √((t - s : ℝ≥0) : ℝ) :=
        hlaw₁.integral_comp (f := fun x : ℝ ↦ x ^ m) (by fun_prop)
      have hcomp₂ : ∫ ω, processRunningMax (-W') (t - s) ω ^ m ∂P =
          ∫ x, x ^ m ∂foldedNormalMeasure 0 √((t - s : ℝ≥0) : ℝ) :=
        hlaw₂.integral_comp (f := fun x : ℝ ↦ x ^ m) (by fun_prop)
      have hfn_le := integral_pow_foldedNormal_zero_le (t - s) (tsub_pos_of_lt hlt) m
      have hsub_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
      have hpow_le : (2 : ℝ) * (2 : ℝ) ^ m ≤ (4 : ℝ) ^ m := by
        have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
          rw [← mul_pow]; norm_num
        have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le m'))
        rw [h4]
        exact mul_le_mul_of_nonneg_right h2m (by positivity)
      calc ∫ ω, incrementRunningMaxAbs W s t ω ^ m ∂P
          ≤ ∫ ω, processRunningMax W' (t - s) ω ^ m ∂P +
              ∫ ω, processRunningMax (-W') (t - s) ω ^ m ∂P := hmono
        _ = 2 * ∫ x, x ^ m ∂foldedNormalMeasure 0 √((t - s : ℝ≥0) : ℝ) := by
            rw [hcomp₁, hcomp₂, two_mul]
        _ ≤ 2 * ((2 : ℝ) ^ m * √(m.factorial : ℝ) * ((t - s : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hfn_le (by positivity)
        _ = (2 * (2 : ℝ) ^ m) * √(m.factorial : ℝ) * ((t : ℝ) - (s : ℝ)) ^ ((m : ℝ) / 2) := by
            rw [NNReal.coe_sub hst]; ring
        _ ≤ (4 : ℝ) ^ m * √(m.factorial : ℝ) * ((t : ℝ) - (s : ℝ)) ^ ((m : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_le (sqrt_nonneg _))
              (Real.rpow_nonneg hsub_nn _)

end PolynomialMoments

end ProbabilityTheory.IsPreBrownianReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Filtered convenience alias of `IsPreBrownianReal.measureReal_lt_incrementRunningMaxAbs_le`. -/
theorem measureReal_lt_incrementRunningMaxAbs_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {s t : ℝ≥0} (hst : s < t) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < incrementRunningMaxAbs W s t ω} ≤
      4 * exp (-r ^ 2 / (2 * ((t : ℝ) - (s : ℝ)))) :=
  hW.toIsPreBrownianReal.measureReal_lt_incrementRunningMaxAbs_le
    (fun u ↦ ((hW.adapted u).mono (ℱ.le u) le_rfl).stronglyMeasurable) hcont hst hr

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### 7. Domain-Authentic Wiener-Space Witness -/

namespace ProbabilityTheory

/-- **Domain-authentic non-vacuity witness for increment running-maximum tail, independence,
symmetry, and moments** on `stdWienerInfinitePi` with `gluedWienerProcess`: verifies
nontriviality of the Wiener sequence space, independence of `(W_2 - W_1, M_{[1,2]})` from `ℱ_1`,
the exponential reflection tail bound at `r = 2`, vanishing of the truncated third odd moment, and
the polynomial second-moment bound. -/
theorem exists_gluedWiener_incrementRunningMaxAbs_witness :
    let hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hmeas
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      Indep (MeasurableSpace.comap
        (fun ω ↦ (gluedWienerProcess 2 ω - gluedWienerProcess 1 ω,
          incrementRunningMaxAbs gluedWienerProcess 1 2 ω)) inferInstance)
        (ℱ 1) stdWienerInfinitePi ∧
      stdWienerInfinitePi.real {ω | 2 < incrementRunningMaxAbs gluedWienerProcess 1 2 ω} ≤
        4 * exp (-2) ∧
      (∫ ω in {ω | incrementRunningMaxAbs gluedWienerProcess 1 2 ω ≤ 2},
        (gluedWienerProcess 2 ω - gluedWienerProcess 1 ω) ^ 3 ∂stdWienerInfinitePi) = 0 ∧
      (∫ ω, incrementRunningMaxAbs gluedWienerProcess 1 2 ω ^ 2 ∂stdWienerInfinitePi) ≤
        16 * √2 := by
  intro hmeas ℱ
  have hpre := isPreBrownianReal_gluedWienerProcess
  have hfilt := hpre.isFilteredPreBrownianReal_natural hmeas
  have hcont := continuous_gluedWienerProcess
  have h12 : (1 : ℝ≥0) < 2 := by norm_num
  refine ⟨inferInstance,
    hfilt.indep_comap_pair_incrementRunningMaxAbs_filtration hcont h12.le, ?_, ?_, ?_⟩
  · have htail :=
      hpre.measureReal_lt_incrementRunningMaxAbs_le hmeas hcont h12 (r := 2) (by norm_num)
    have hsimp : -(2 : ℝ) ^ 2 / (2 * (((2 : ℝ≥0) : ℝ) - ((1 : ℝ≥0) : ℝ))) = -2 := by norm_num
    rwa [hsimp] at htail
  · simpa using hpre.setIntegral_sub_pow_odd_incrementRunningMaxAbs_le_eq_zero
      measurable_gluedWienerProcess hcont h12.le 2 1
  · have hmom := hpre.integral_incrementRunningMaxAbs_pow_le hmeas hcont h12.le 2
    have hsimp : (4 : ℝ) ^ 2 * √((2 : ℕ).factorial : ℝ) *
        (((2 : ℝ≥0) : ℝ) - ((1 : ℝ≥0) : ℝ)) ^ (((2 : ℕ) : ℝ) / 2) = 16 * √2 := by
      norm_num [Nat.factorial]
    rwa [hsimp] at hmom

end ProbabilityTheory

