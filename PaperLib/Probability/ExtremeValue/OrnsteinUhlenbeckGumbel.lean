module

public import PaperLib.Probability.ExtremeValue.PickandsSubexp

import PaperLib.Probability.Gaussian.BermanComparison

/-!
# Two-Sided Gumbel Extreme-Value Limit for the Stationary Ornstein--Uhlenbeck Process

Establishes law invariance, two-sided grid and Berman comparison inequalities, and the critical
Poisson--Gumbel two-sided extreme-value limit theorem for centered stationary Gaussian processes
with exponential covariance `ρ(h) = exp (-|h|)`, under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.identDistrib_sSup_abs_ornsteinUhlenbeck`: shift and process law
  invariance of `P(sup_{s ∈ [a, a + T]} |U(s)| ≤ u)` for stationary Ornstein--Uhlenbeck processes.
- `PaperLib.ProbabilityTheory.measureReal_exists_abs_ge_le_add_symm_pair`: two-sided
  inclusion--exclusion and simultaneous sign-excursion bound on any finite grid.
- `PaperLib.ProbabilityTheory.berman_comparison_exists_abs_ge_of_block_indep`: two-sided
  block-independence Berman normal comparison inequality on `I × Bool`.
- `PaperLib.ProbabilityTheory.tendsto_measureReal_abs_ornsteinUhlenbeck_ge`: two-sided
  exceedance limit `P(u_n ≤ sup_{s ∈ [0, T_n]} |U(s)|) → 1 - exp (-2 * λ)` when
  `pickandsPiterbargRHS 1 1 1 (T n) (u n) → λ > 0` and `u_n → +∞`.
- `PaperLib.ProbabilityTheory.tendsto_measureReal_abs_ornsteinUhlenbeck_le`: matching
  two-sided CDF limit `P(sup_{s ∈ [0, T_n]} |U(s)| ≤ u_n) → exp (-2 * λ)`.

## References

- J. Pickands III, *Upcrossing probabilities for stationary Gaussian processes*,
  Trans. Amer. Math. Soc. **145** (1969), 51--73.
- J. Pickands III, *Asymptotic properties of the maximum in a stationary Gaussian process*,
  Trans. Amer. Math. Soc. **145** (1969), 75--86.
- M. R. Leadbetter, G. Lindgren, and H. Rootzén, *Extremes and Related Properties of Random
  Sequences and Processes*, Springer, 1983, Chapters 8 and 12.
* Dietmar Ferger, *On the supremum and its location of the standardized uniform empirical
  process*, arXiv:2512.17674 (2025) (source licensed under CC BY 4.0).
-/

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory
public section

/-! ### Signed processes, measurability, and law invariance -/

section LawInvariance

private def signFactor (b : Bool) : ℝ := if b then 1 else -1

private lemma signFactor_sq (b : Bool) : signFactor b ^ 2 = 1 := by
  cases b <;> simp [signFactor]

private lemma abs_signFactor (b : Bool) : |signFactor b| = 1 := by
  cases b <;> simp [signFactor]

private lemma isGaussianProcess_signed {I Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : I → Ω → ℝ} (hU : IsGaussianProcess U P) :
    IsGaussianProcess (fun (p : I × Bool) ω ↦ signFactor p.2 * U p.1 ω) P := by
  have h := (hU.comp_right Prod.fst).smul (fun p : I × Bool ↦ signFactor p.2)
  simpa [Function.comp_def] using h

private lemma isCenteredStationaryGaussianProcess_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P ρ) :
    IsCenteredStationaryGaussianProcess (fun t ω ↦ -U t ω) P ρ where
  isGaussianProcess := by
    have h := hU.isGaussianProcess.smul (fun _ : ℝ ↦ (-1 : ℝ))
    simpa [Function.comp_def] using h
  integral_eval t := by
    rw [integral_neg, hU.integral_eval t, neg_zero]
  covariance_eval s t := by
    change cov[-U s, -U t; P] = ρ (s - t)
    rw [covariance_neg_left, covariance_neg_right, neg_neg, hU.covariance_eval s t]
  ae_continuous := hU.ae_continuous.mono fun ω hω ↦ hω.neg

private lemma aemeasurable_sSup_comp_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P ρ) {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) :
    AEMeasurable (fun ω ↦ sSup ((fun s ↦ f (U s ω)) '' Icc a b)) P := by
  let g : ℕ → Ω → ℝ := fun m ω ↦
    Finset.univ.sup' Finset.univ_nonempty fun j : Fin (2 ^ m + 1) ↦
      f (U (dyadicGridPoint a b m j) ω)
  have hg_meas (m : ℕ) : AEMeasurable (g m) P := by
    have hstep (s : Finset (Fin (2 ^ m + 1))) (hs : s.Nonempty) :
        AEMeasurable (fun ω ↦ s.sup' hs fun j ↦ f (U (dyadicGridPoint a b m j) ω)) P := by
      classical
      induction s using Finset.induction_on with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | insert x s hx ih =>
        by_cases hne : s.Nonempty
        · have heq : (fun ω ↦ (insert x s).sup' hs fun j ↦ f (U (dyadicGridPoint a b m j) ω)) =
              fun ω ↦ max (f (U (dyadicGridPoint a b m x) ω))
                (s.sup' hne fun j ↦ f (U (dyadicGridPoint a b m j) ω)) :=
            funext fun ω ↦ Finset.sup'_insert hne _
          rw [heq]
          exact (hf.measurable.comp_aemeasurable (hU.aemeasurable _)).sup (ih hne)
        · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne
          simpa [Function.comp_def] using
            hf.measurable.comp_aemeasurable (hU.aemeasurable (dyadicGridPoint a b m x))
    exact hstep Finset.univ Finset.univ_nonempty
  refine aemeasurable_of_tendsto_metrizable_ae' hg_meas ?_
  filter_upwards [hU.ae_continuous] with ω hω
  have hcont : Continuous fun s ↦ f (U s ω) := hf.comp hω
  have hbdd : BddAbove (range fun m ↦ g m ω) := by
    refine ⟨sSup ((fun s ↦ f (U s ω)) '' Icc a b), ?_⟩
    rintro _ ⟨m, rfl⟩
    refine Finset.sup'_le _ _ fun j _ ↦
      le_csSup (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove
        ⟨dyadicGridPoint a b m j, dyadicGridPoint_mem_Icc hab m j, rfl⟩
  have hlim := tendsto_atTop_ciSup (dyadicGridPoint_mono_sup (fun s ↦ f (U s ω))) hbdd
  rwa [← sSup_image_Icc_eq_iSup_dyadicGridPoint hab hcont.continuousOn] at hlim

private lemma tendsto_measureReal_dyadicGrid_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P ρ) {f : ℝ → ℝ} (hf : Continuous f)
    (a : ℝ) {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    Tendsto (fun m : ℕ ↦ P.real {ω | ∀ j : Fin (2 ^ m + 1),
        f (U (dyadicGridPoint a (a + T) m j) ω) ≤ u}) atTop
      (𝓝 (P.real {ω | sSup ((fun s ↦ f (U s ω)) '' Icc a (a + T)) ≤ u})) := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have ha : a ≤ a + T := by linarith
  let A : ℕ → Set Ω := fun m ↦
    {ω | ∀ j : Fin (2 ^ m + 1), f (U (dyadicGridPoint a (a + T) m j) ω) ≤ u}
  have hA_anti : Antitone A := fun m n hmn ω hω j ↦ by
    have hmono := dyadicGridPoint_mono_sup (a := a) (b := a + T) (fun s ↦ f (U s ω)) hmn
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (2 ^ n + 1) ↦ f (U (dyadicGridPoint a (a + T) n k) ω)) ≤ u :=
      Finset.sup'_le _ _ fun k _ ↦ hω k
    exact (Finset.le_sup' (fun k : Fin (2 ^ m + 1) ↦ f (U (dyadicGridPoint a (a + T) m k) ω))
      (Finset.mem_univ j)).trans (hmono.trans hsup)
  have hA_meas (m : ℕ) : NullMeasurableSet (A m) P := by
    have heq : A m = ⋂ j : Fin (2 ^ m + 1),
        {ω | f (U (dyadicGridPoint a (a + T) m j) ω) ≤ u} := by ext; simp [A]
    rw [heq]
    exact NullMeasurableSet.iInter fun j ↦
      (hf.measurable.comp_aemeasurable (hU.aemeasurable _)).nullMeasurableSet_preimage
        measurableSet_Iic
  have hA_ae : {ω | sSup ((fun s ↦ f (U s ω)) '' Icc a (a + T)) ≤ u} =ᵐ[P] ⋂ m : ℕ, A m := by
    filter_upwards [hU.ae_continuous] with ω hω
    have hcont : Continuous fun s ↦ f (U s ω) := hf.comp hω
    simp only [mem_ofPred_eq, mem_iInter, A]
    rw [sSup_image_Icc_eq_iSup_dyadicGridPoint ha hcont.continuousOn]
    have hbdd : BddAbove (range fun m : ℕ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (2 ^ m + 1) ↦ f (U (dyadicGridPoint a (a + T) m j) ω))) := by
      refine ⟨sSup ((fun s ↦ f (U s ω)) '' Icc a (a + T)), ?_⟩
      rintro _ ⟨m, rfl⟩
      exact Finset.sup'_le _ _ fun j _ ↦
        le_csSup (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove
          ⟨dyadicGridPoint a (a + T) m j, dyadicGridPoint_mem_Icc ha m j, rfl⟩
    rw [ciSup_le_iff hbdd]
    refine forall_congr' fun m ↦ ?_
    exact ⟨fun h j ↦ (Finset.le_sup' _ (Finset.mem_univ j)).trans h,
      fun h ↦ Finset.sup'_le _ _ fun j _ ↦ h j⟩
  rw [measureReal_congr hA_ae]
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩)

private lemma dyadicGridPoint_add_sub (a₁ a₂ T : ℝ) (m : ℕ) (j k : Fin (2 ^ m + 1)) :
    dyadicGridPoint a₁ (a₁ + T) m j - dyadicGridPoint a₁ (a₁ + T) m k =
      dyadicGridPoint a₂ (a₂ + T) m j - dyadicGridPoint a₂ (a₂ + T) m k := by
  simp only [dyadicGridPoint_apply, add_sub_cancel_left]
  ring

private lemma measureReal_sSup_Icc_le_eq_of_cov_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {U₁ : ℝ → Ω₁ → ℝ} {U₂ : ℝ → Ω₂ → ℝ} {ρ : ℝ → ℝ}
    (hU₁ : IsCenteredStationaryGaussianProcess U₁ P₁ ρ)
    (hU₂ : IsCenteredStationaryGaussianProcess U₂ P₂ ρ)
    (hρ0 : ρ 0 = 1) (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    P₁.real {ω | sSup ((U₁ · ω) '' Icc a₁ (a₁ + T)) ≤ u} =
      P₂.real {ω | sSup ((U₂ · ω) '' Icc a₂ (a₂ + T)) ≤ u} := by
  have hlimA := tendsto_measureReal_dyadicGrid_le hU₁ continuous_id a₁ hT u
  have hlimB := tendsto_measureReal_dyadicGrid_le hU₂ continuous_id a₂ hT u
  have hAB (m : ℕ) :
      P₁.real {ω | ∀ j : Fin (2 ^ m + 1), U₁ (dyadicGridPoint a₁ (a₁ + T) m j) ω ≤ u} =
        P₂.real {ω | ∀ j : Fin (2 ^ m + 1), U₂ (dyadicGridPoint a₂ (a₂ + T) m j) ω ≤ u} := by
    exact (berman_comparison_eq_of_cov_eq
      (hU₁.isGaussianProcess.comp_right (dyadicGridPoint a₁ (a₁ + T) m))
      (hU₂.isGaussianProcess.comp_right (dyadicGridPoint a₂ (a₂ + T) m))
      (fun _ ↦ hU₁.integral_eval _) (fun _ ↦ hU₂.integral_eval _)
      (fun j ↦ by
        change cov[U₁ (dyadicGridPoint a₁ (a₁ + T) m j),
          U₁ (dyadicGridPoint a₁ (a₁ + T) m j); P₁] = 1
        rw [hU₁.covariance_eval, sub_self, hρ0])
      (fun j k ↦ by
        change cov[U₁ (dyadicGridPoint a₁ (a₁ + T) m j),
            U₁ (dyadicGridPoint a₁ (a₁ + T) m k); P₁] =
          cov[U₂ (dyadicGridPoint a₂ (a₂ + T) m j),
            U₂ (dyadicGridPoint a₂ (a₂ + T) m k); P₂]
        rw [hU₁.covariance_eval, hU₂.covariance_eval, dyadicGridPoint_add_sub a₁ a₂ T m j k])
      u).1
  exact tendsto_nhds_unique hlimA (by simpa only [id_eq, hAB] using hlimB)

private lemma tendsto_measureReal_sSup_Icc_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P ρ) (a : ℝ) {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    Tendsto (fun k : ℕ ↦
        P.real {ω | u - 1 / ((k : ℝ) + 1) < sSup ((U · ω) '' Icc a (a + T))}) atTop
      (𝓝 (P.real {ω | u ≤ sSup ((U · ω) '' Icc a (a + T))})) := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hm := aemeasurable_sSup_comp_Icc hU continuous_id (by linarith : a ≤ a + T)
  let A : ℕ → Set Ω := fun k ↦ {ω | u - 1 / ((k : ℝ) + 1) < sSup ((U · ω) '' Icc a (a + T))}
  have hA_anti : Antitone A := fun m n hmn ω hω ↦ by
    simp only [A, mem_ofPred_eq] at hω ⊢
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hA_eq : {ω | u ≤ sSup ((U · ω) '' Icc a (a + T))} = ⋂ k : ℕ, A k := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, A]
    refine ⟨fun h k ↦ by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity], fun h ↦ ?_⟩
    by_contra hlt; push Not at hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    linarith [h k]
  rw [hA_eq]
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iInter_atTop (fun _ ↦ hm.nullMeasurableSet_preimage measurableSet_Ioi)
      hA_anti ⟨0, measure_ne_top P _⟩)

private lemma measureReal_sSup_Icc_ge_eq_of_cov_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {U₁ : ℝ → Ω₁ → ℝ} {U₂ : ℝ → Ω₂ → ℝ} {ρ : ℝ → ℝ}
    (hU₁ : IsCenteredStationaryGaussianProcess U₁ P₁ ρ)
    (hU₂ : IsCenteredStationaryGaussianProcess U₂ P₂ ρ)
    (hρ0 : ρ 0 = 1) (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    P₁.real {ω | u ≤ sSup ((U₁ · ω) '' Icc a₁ (a₁ + T))} =
      P₂.real {ω | u ≤ sSup ((U₂ · ω) '' Icc a₂ (a₂ + T))} := by
  have : IsProbabilityMeasure P₁ := hU₁.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hU₂.isProbabilityMeasure
  have hm₁ := aemeasurable_sSup_comp_Icc hU₁ continuous_id (by linarith : a₁ ≤ a₁ + T)
  have hm₂ := aemeasurable_sSup_comp_Icc hU₂ continuous_id (by linarith : a₂ ≤ a₂ + T)
  have hAB (k : ℕ) :
      P₁.real {ω | u - 1 / ((k : ℝ) + 1) < sSup ((U₁ · ω) '' Icc a₁ (a₁ + T))} =
        P₂.real {ω | u - 1 / ((k : ℝ) + 1) < sSup ((U₂ · ω) '' Icc a₂ (a₂ + T))} := by
    have hca : {ω | u - 1 / ((k : ℝ) + 1) < sSup ((U₁ · ω) '' Icc a₁ (a₁ + T))} =
        {ω | sSup ((U₁ · ω) '' Icc a₁ (a₁ + T)) ≤ u - 1 / ((k : ℝ) + 1)}ᶜ := by ext ω; simp
    have hcb : {ω | u - 1 / ((k : ℝ) + 1) < sSup ((U₂ · ω) '' Icc a₂ (a₂ + T))} =
        {ω | sSup ((U₂ · ω) '' Icc a₂ (a₂ + T)) ≤ u - 1 / ((k : ℝ) + 1)}ᶜ := by ext ω; simp
    have hnm₁ : NullMeasurableSet
        {ω | sSup ((U₁ · ω) '' Icc a₁ (a₁ + T)) ≤ u - 1 / ((k : ℝ) + 1)} P₁ :=
      hm₁.nullMeasurableSet_preimage measurableSet_Iic
    have hnm₂ : NullMeasurableSet
        {ω | sSup ((U₂ · ω) '' Icc a₂ (a₂ + T)) ≤ u - 1 / ((k : ℝ) + 1)} P₂ :=
      hm₂.nullMeasurableSet_preimage measurableSet_Iic
    rw [hca, hcb, probReal_compl_eq_one_sub₀ hnm₁, probReal_compl_eq_one_sub₀ hnm₂,
      measureReal_sSup_Icc_le_eq_of_cov_eq hU₁ hU₂ hρ0 a₁ a₂ hT]
  exact tendsto_nhds_unique (tendsto_measureReal_sSup_Icc_gt hU₁ a₁ hT u)
    (by simpa only [hAB] using tendsto_measureReal_sSup_Icc_gt hU₂ a₂ hT u)

/-- **Shift and process law invariance of the two-sided Ornstein--Uhlenbeck supremum.**
Any two centered stationary Gaussian processes `U₁` on `(Ω₁, P₁)` and `U₂` on `(Ω₂, P₂)` with
covariance function `t ↦ exp (-|t|)` have identical two-sided supremum CDFs over intervals of
the same length `T ≥ 0`. -/
theorem identDistrib_sSup_abs_ornsteinUhlenbeck
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {U₁ : ℝ → Ω₁ → ℝ} {U₂ : ℝ → Ω₂ → ℝ}
    (hU₁ : IsCenteredStationaryGaussianProcess U₁ P₁ (fun t ↦ Real.exp (-|t|)))
    (hU₂ : IsCenteredStationaryGaussianProcess U₂ P₂ (fun t ↦ Real.exp (-|t|)))
    (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    P₁.real {ω | sSup ((fun s ↦ |U₁ s ω|) '' Set.Icc a₁ (a₁ + T)) ≤ u} =
      P₂.real {ω | sSup ((fun s ↦ |U₂ s ω|) '' Set.Icc a₂ (a₂ + T)) ≤ u} := by
  have hlimA := tendsto_measureReal_dyadicGrid_le hU₁ continuous_abs a₁ hT u
  have hlimB := tendsto_measureReal_dyadicGrid_le hU₂ continuous_abs a₂ hT u
  have hAB (m : ℕ) :
      P₁.real {ω | ∀ j : Fin (2 ^ m + 1), |U₁ (dyadicGridPoint a₁ (a₁ + T) m j) ω| ≤ u} =
        P₂.real {ω | ∀ j : Fin (2 ^ m + 1), |U₂ (dyadicGridPoint a₂ (a₂ + T) m j) ω| ≤ u} := by
    let W₁ : Fin (2 ^ m + 1) × Bool → Ω₁ → ℝ :=
      fun p ω ↦ signFactor p.2 * U₁ (dyadicGridPoint a₁ (a₁ + T) m p.1) ω
    let W₂ : Fin (2 ^ m + 1) × Bool → Ω₂ → ℝ :=
      fun p ω ↦ signFactor p.2 * U₂ (dyadicGridPoint a₂ (a₂ + T) m p.1) ω
    have hA_eq :
        {ω | ∀ j : Fin (2 ^ m + 1), |U₁ (dyadicGridPoint a₁ (a₁ + T) m j) ω| ≤ u} =
        {ω | ∀ p : Fin (2 ^ m + 1) × Bool, W₁ p ω ≤ u} := by
      ext ω
      simp only [W₁, mem_ofPred_eq, Prod.forall, Bool.forall_bool, signFactor, ↓reduceIte,
        Bool.false_eq_true, one_mul, neg_one_mul, abs_le]
      exact forall_congr' fun j ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith,
        h2⟩⟩
    have hB_eq :
        {ω | ∀ j : Fin (2 ^ m + 1), |U₂ (dyadicGridPoint a₂ (a₂ + T) m j) ω| ≤ u} =
        {ω | ∀ p : Fin (2 ^ m + 1) × Bool, W₂ p ω ≤ u} := by
      ext ω
      simp only [W₂, mem_ofPred_eq, Prod.forall, Bool.forall_bool, signFactor, ↓reduceIte,
        Bool.false_eq_true, one_mul, neg_one_mul, abs_le]
      exact forall_congr' fun j ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith,
        h2⟩⟩
    rw [hA_eq, hB_eq]
    exact (berman_comparison_eq_of_cov_eq
      (isGaussianProcess_signed (hU₁.isGaussianProcess.comp_right (dyadicGridPoint a₁ (a₁ + T) m)))
      (isGaussianProcess_signed (hU₂.isGaussianProcess.comp_right (dyadicGridPoint a₂ (a₂ + T) m)))
      (fun _ ↦ by simp [integral_const_mul, hU₁.integral_eval])
      (fun _ ↦ by simp [integral_const_mul, hU₂.integral_eval])
      (fun p ↦ by
        change cov[fun ω ↦ signFactor p.2 * U₁ (dyadicGridPoint a₁ (a₁ + T) m p.1) ω,
          fun ω ↦ signFactor p.2 * U₁ (dyadicGridPoint a₁ (a₁ + T) m p.1) ω; P₁] = 1
        rw [covariance_const_mul_left, covariance_const_mul_right, hU₁.covariance_eval, sub_self,
          abs_zero, neg_zero, Real.exp_zero, mul_one, ← sq, signFactor_sq])
      (fun p q ↦ by
        change cov[fun ω ↦ signFactor p.2 * U₁ (dyadicGridPoint a₁ (a₁ + T) m p.1) ω,
            fun ω ↦ signFactor q.2 * U₁ (dyadicGridPoint a₁ (a₁ + T) m q.1) ω; P₁] =
          cov[fun ω ↦ signFactor p.2 * U₂ (dyadicGridPoint a₂ (a₂ + T) m p.1) ω,
            fun ω ↦ signFactor q.2 * U₂ (dyadicGridPoint a₂ (a₂ + T) m q.1) ω; P₂]
        rw [covariance_const_mul_left, covariance_const_mul_right,
          covariance_const_mul_left, covariance_const_mul_right,
          hU₁.covariance_eval, hU₂.covariance_eval, dyadicGridPoint_add_sub a₁ a₂ T m p.1 q.1])
      u).1
  exact tendsto_nhds_unique hlimA (by simpa only [hAB] using hlimB)

end LawInvariance

/-! ### Two-sided grid inclusion--exclusion and Berman comparison -/

section TwoSidedGrid

private lemma gaussian_centered_upper_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∫ ω, Z ω ∂P = 0)
    {v r : ℝ} (hr : 0 < r) (hvar : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
    P.real {ω | r ≤ Z ω} ≤ (1 / 2) * Real.exp (-r ^ 2 / (2 * v)) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hVar_nn : 0 ≤ Var[Z; P] := variance_nonneg Z P
  have hVar_eq : Var[Z; P] = ∫ ω, Z ω ^ 2 ∂P := by
    rw [variance_eq_sub hZ.memLp_two, hmean]; simp
  have hVar_le : Var[Z; P] ≤ v := hVar_eq.le.trans hvar
  have hmeas : P {ω | r ≤ Z ω} = (gaussianReal 0 Var[Z; P].toNNReal) (Ici r) := by
    rw [← hmean, ← hZ.map_eq_gaussianReal,
      Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ici]; rfl
  rw [Measure.real, hmeas]
  rcases eq_or_lt_of_le hVar_nn with hzero | hpos
  · rw [show Var[Z; P].toNNReal = 0 by rw [← hzero]; simp, gaussianReal_zero_var,
      Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_notMem (by simp [hr.not_ge] : (0 : ℝ) ∉ Ici r), ENNReal.toReal_zero]
    positivity
  · set v₀ : ℝ≥0 := Var[Z; P].toNNReal
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by linarith [Real.toNNReal_eq_zero.mp h]
    have hIci : gaussianReal 0 v₀ (Ici r) = gaussianReal 0 v₀ (Ioi r) := by
      have : NullSingletonClass (gaussianReal 0 v₀) := nullSingletonClass_gaussianReal hv₀_ne
      refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
      rw [show Ici r = Ioi r ∪ {r} by ext x; simp [le_iff_eq_or_lt]]
      exact (measure_union_le _ _).trans (by simp [measure_singleton r])
    rw [hIci, show (gaussianReal 0 v₀ (Ioi r)).toReal = gaussianQ (r / Real.sqrt (v₀ : ℝ)) by
        change (gaussianReal 0 v₀).real (Ioi r) = _
        rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv₀_ne r,
          gaussianQ_eq_erfc_div_two]
        congr 2; rw [sub_zero, div_div, ← Real.sqrt_mul (NNReal.coe_nonneg v₀), mul_comm]]
    refine (gaussianQ_le_half_mul_exp_neg_sq_div_two
      (div_nonneg hr.le (Real.sqrt_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [div_pow, Real.sq_sqrt (NNReal.coe_nonneg v₀), Real.coe_toNNReal _ hVar_nn,
      neg_div, neg_div, div_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg r) (by linarith) (by linarith)

/-- **Two-sided inclusion--exclusion and simultaneous sign-excursion bound on a finite grid.**
For a centered stationary Ornstein--Uhlenbeck process `U`, any finite family of times `t : I → ℝ`,
and any threshold `u > 0`, the two-sided exceedance probability `P(∃ i, u ≤ |U (t i)|)` differs
from `2 * P(∃ i, u ≤ U (t i))` by at most `(|I|^2 / 2) * exp (-u^2)`. -/
theorem measureReal_exists_abs_ge_le_add_symm_pair
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} {U : ℝ → Ω → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)))
    (t : I → ℝ) {u : ℝ} (hu : 0 < u) :
    2 * P.real {ω | ∃ i : I, u ≤ U (t i) ω} -
        ((Fintype.card I : ℝ) ^ 2 / 2) * Real.exp (-(u ^ 2)) ≤
      P.real {ω | ∃ i : I, u ≤ |U (t i) ω|} ∧
    P.real {ω | ∃ i : I, u ≤ |U (t i) ω|} ≤
      2 * P.real {ω | ∃ i : I, u ≤ U (t i) ω} := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let Apos : Set Ω := {ω | ∃ i : I, u ≤ U (t i) ω}
  let Aneg : Set Ω := {ω | ∃ i : I, u ≤ -U (t i) ω}
  have hunion : {ω | ∃ i : I, u ≤ |U (t i) ω|} = Apos ∪ Aneg := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, Apos, Aneg, le_abs]
    exact ⟨fun ⟨i, hi⟩ ↦ hi.imp (fun h ↦ ⟨i, h⟩) (fun h ↦ ⟨i, h⟩),
      fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i, Or.inl hi⟩) (fun ⟨i, hi⟩ ↦ ⟨i, Or.inr hi⟩)⟩
  have hAneg_meas : NullMeasurableSet Aneg P := by
    have heq : Aneg = ⋃ i : I, {ω | u ≤ -U (t i) ω} := by ext; simp [Aneg]
    rw [heq]
    exact NullMeasurableSet.iUnion fun i ↦
      (hU.aemeasurable (t i)).neg.nullMeasurableSet_preimage measurableSet_Ici
  have hsymm : P.real Aneg = P.real Apos := by
    have hUneg := isCenteredStationaryGaussianProcess_neg hU
    have hcmp := berman_comparison_exists_ge_of_block_indep
      (sameBlock := fun _ _ : I ↦ True) (δ := 0) le_rfl zero_lt_one
      (hUneg.isGaussianProcess.comp_right t) (hU.isGaussianProcess.comp_right t)
      (fun _ ↦ hUneg.integral_eval _) (fun _ ↦ hU.integral_eval _)
      (fun i ↦ by
        change cov[fun ω ↦ -U (t i) ω, fun ω ↦ -U (t i) ω; P] = 1
        rw [hUneg.covariance_eval]; simp)
      (fun i ↦ by
        change cov[U (t i), U (t i); P] = 1
        rw [hU.covariance_eval]; simp)
      (fun i j _ ↦ by
        change cov[fun ω ↦ -U (t i) ω, fun ω ↦ -U (t j) ω; P] = cov[U (t i), U (t j); P]
        rw [hUneg.covariance_eval, hU.covariance_eval])
      (fun _ _ h ↦ absurd trivial h) (fun _ _ h ↦ absurd trivial h) u
    simp only [mul_zero, zero_mul] at hcmp
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hcmp)
  have hub : P.real {ω | ∃ i : I, u ≤ |U (t i) ω|} ≤ 2 * P.real Apos := by
    rw [hunion]
    calc P.real (Apos ∪ Aneg) ≤ P.real Apos + P.real Aneg := measureReal_union_le Apos Aneg
      _ = 2 * P.real Apos := by rw [hsymm]; ring
  have hincl : P.real (Apos ∪ Aneg) + P.real (Apos ∩ Aneg) = P.real Apos + P.real Aneg :=
    measureReal_union_add_inter₀ hAneg_meas
  have hinter_le : P.real (Apos ∩ Aneg) ≤
      ((Fintype.card I : ℝ) ^ 2 / 2) * Real.exp (-(u ^ 2)) := by
    have hsub : Apos ∩ Aneg ⊆ ⋃ p : I × I, {ω | 2 * u ≤ U (t p.1) ω - U (t p.2) ω} := by
      rintro ω ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact mem_iUnion.mpr ⟨(i, j), show 2 * u ≤ U (t i) ω - U (t j) ω by linarith⟩
    have hpair (p : I × I) :
        P.real {ω | 2 * u ≤ U (t p.1) ω - U (t p.2) ω} ≤ (1 / 2) * Real.exp (-(u ^ 2)) := by
      have hgauss : HasGaussianLaw (fun ω ↦ U (t p.1) ω - U (t p.2) ω) P :=
        hU.isGaussianProcess.hasGaussianLaw_sub
      have hmean : ∫ ω, (U (t p.1) ω - U (t p.2) ω) ∂P = 0 := by
        rw [integral_sub (hU.integrable_eval _) (hU.integrable_eval _),
          hU.integral_eval, hU.integral_eval, sub_self]
      have hvar : ∫ ω, (U (t p.1) ω - U (t p.2) ω) ^ 2 ∂P ≤ 2 := by
        rw [hU.integral_sub_sq (t p.2) (t p.1)]
        have hexp_pos : 0 < Real.exp (-|t p.1 - t p.2|) := Real.exp_pos _
        simp only [abs_zero, neg_zero, Real.exp_zero]
        linarith
      have hbd := gaussian_centered_upper_tail_le hgauss hmean (r := 2 * u) (by linarith) hvar
      simpa [show -((2 * u) ^ 2) / (2 * 2) = -(u ^ 2) by ring] using hbd
    calc P.real (Apos ∩ Aneg)
        ≤ P.real (⋃ p : I × I, {ω | 2 * u ≤ U (t p.1) ω - U (t p.2) ω}) := measureReal_mono hsub
      _ ≤ ∑ p : I × I, P.real {ω | 2 * u ≤ U (t p.1) ω - U (t p.2) ω} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : I × I, (1 / 2) * Real.exp (-(u ^ 2)) :=
          Finset.sum_le_sum fun p _ ↦ hpair p
      _ = ((Fintype.card I : ℝ) ^ 2 / 2) * Real.exp (-(u ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
            Nat.cast_mul]
          ring
  exact ⟨by rw [hunion]; linarith, hub⟩

/-- **Two-sided block-independence Berman normal comparison inequality.**
Doubling the finite index set `I` to `I × Bool` with signs `±1` lifts the one-sided
block-independence Berman comparison bound to two-sided absolute-value exceedances
`{ω | ∃ i, u ≤ |U i ω|}`. -/
theorem berman_comparison_exists_abs_ge_of_block_indep
    {I Ω₁ Ω₂ : Type*} [Fintype I]
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω₁} {Q : Measure Ω₂} {U : I → Ω₁ → ℝ} {V : I → Ω₂ → ℝ}
    (sameBlock : I → I → Prop) {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ_lt : δ < 1)
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvarU : ∀ i : I, cov[U i, U i; P] = 1)
    (hvarV : ∀ i : I, cov[V i, V i; Q] = 1)
    (hsame : ∀ i j : I, sameBlock i j → cov[U i, U j; P] = cov[V i, V j; Q])
    (hdiffV : ∀ i j : I, ¬ sameBlock i j → cov[V i, V j; Q] = 0)
    (hdiffU : ∀ i j : I, ¬ sameBlock i j → |cov[U i, U j; P]| ≤ δ)
    (u : ℝ) :
    |P.real {ω | ∃ i : I, u ≤ |U i ω|} - Q.real {ω | ∃ i : I, u ≤ |V i ω|}| ≤
      (1 / Real.pi) * ((Fintype.card I : ℝ) ^ 2) *
        δ * (Real.sqrt (1 - δ ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 + δ)) := by
  let U' : I × Bool → Ω₁ → ℝ := fun p ω ↦ signFactor p.2 * U p.1 ω
  let V' : I × Bool → Ω₂ → ℝ := fun p ω ↦ signFactor p.2 * V p.1 ω
  have hU_ev : {ω | ∃ p : I × Bool, u ≤ U' p ω} = {ω | ∃ i : I, u ≤ |U i ω|} := by
    ext ω
    simp only [U', mem_ofPred_eq, Prod.exists, Bool.exists_bool, signFactor, ↓reduceIte,
      Bool.false_eq_true, one_mul, neg_one_mul, le_abs]
    exact exists_congr fun _ ↦ or_comm
  have hV_ev : {ω | ∃ p : I × Bool, u ≤ V' p ω} = {ω | ∃ i : I, u ≤ |V i ω|} := by
    ext ω
    simp only [V', mem_ofPred_eq, Prod.exists, Bool.exists_bool, signFactor, ↓reduceIte,
      Bool.false_eq_true, one_mul, neg_one_mul, le_abs]
    exact exists_congr fun _ ↦ or_comm
  have hcmp := berman_comparison_exists_ge_of_block_indep
    (sameBlock := fun p q : I × Bool ↦ sameBlock p.1 q.1) hδ_nonneg hδ_lt
    (isGaussianProcess_signed hU) (isGaussianProcess_signed hV)
    (fun _ ↦ by simp [integral_const_mul, hU_mean])
    (fun _ ↦ by simp [integral_const_mul, hV_mean])
    (fun p ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, hvarU, mul_one, ← sq,
        signFactor_sq])
    (fun p ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, hvarV, mul_one, ← sq,
        signFactor_sq])
    (fun p q h ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right, hsame p.1 q.1 h])
    (fun p q h ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, hdiffV p.1 q.1 h, mul_zero,
        mul_zero])
    (fun p q h ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, abs_mul, abs_mul,
        abs_signFactor, abs_signFactor, one_mul, one_mul]
      exact hdiffU p.1 q.1 h)
    u
  rw [hU_ev, hV_ev] at hcmp
  refine hcmp.trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  ring

end TwoSidedGrid

/-! ### Two-sided Poisson--Gumbel limit theorem -/

section PoissonGumbel

private lemma pickandsPiterbargRHS_ou_eq (t u : ℝ) :
    pickandsPiterbargRHS 1 1 1 t u =
      (Real.sqrt (2 * Real.pi))⁻¹ * t * u * Real.exp (-(u ^ 2) / 2) := by
  rw [pickandsPiterbargRHS_apply, pickandsConst_one, Real.one_rpow, one_mul, div_one, one_pow,
    mul_one, show (2 : ℝ) / 1 - 1 = 1 by norm_num, Real.rpow_one, one_div]

private lemma exp_neg_sub_sq_le_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-p - p ^ 2) ≤ 1 - p := by
  have hx : 0 ≤ p + p ^ 2 := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hpoly : 1 ≤ (1 - p) * (1 + (p + p ^ 2) + (p + p ^ 2) ^ 2 / 2) := by
    have hdiff : (1 - p) * (1 + (p + p ^ 2) + (p + p ^ 2) ^ 2 / 2) - 1 =
        p ^ 2 * (1 - p - p ^ 2 - p ^ 3) / 2 := by ring
    have hp2 : p ^ 2 ≤ 1 / 4 := by nlinarith only [hp0, hp1]
    have hp3 : p ^ 3 ≤ 1 / 8 := by nlinarith only [hp0, hp1, hp2]
    have hnn : 0 ≤ p ^ 2 * (1 - p - p ^ 2 - p ^ 3) / 2 := by
      have : 0 ≤ 1 - p - p ^ 2 - p ^ 3 := by linarith
      positivity
    linarith
  have hmul : 1 ≤ (1 - p) * Real.exp (p + p ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hq (by linarith))
  have hstep := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-p - p ^ 2)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, show p + p ^ 2 + (-p - p ^ 2) = 0 by ring,
    Real.exp_zero, mul_one] at hstep
  exact hstep

private lemma tendsto_pow_mul_exp_neg_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-(c * u ^ 2))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ ↦ (c * u ^ 2) ^ k * Real.exp (-(c * u ^ 2))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hc)
  have hdom : Tendsto (fun u : ℝ ↦ c⁻¹ ^ k * ((c * u ^ 2) ^ k * Real.exp (-(c * u ^ 2))))
      atTop (𝓝 0) := by
    simpa using hlim.const_mul (c⁻¹ ^ k)
  refine squeeze_zero'
    (eventually_atTop.mpr ⟨1, fun u hu ↦ by positivity⟩)
    (eventually_atTop.mpr ⟨1, fun u hu ↦ ?_⟩) hdom
  have hpow : u ^ k ≤ (u ^ 2) ^ k :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) k
  have hrew : c⁻¹ ^ k * ((c * u ^ 2) ^ k * Real.exp (-(c * u ^ 2))) =
      (u ^ 2) ^ k * Real.exp (-(c * u ^ 2)) := by
    rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)

private lemma measureReal_mono_ae_ou {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) :
    P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

private lemma measureReal_exists_abs_ge_shift_eq {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    {P : Measure Ω} {U : ℝ → Ω → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)))
    (pt : I → ℝ) (h u : ℝ) :
    P.real {ω | ∃ i : I, u ≤ |U (h + pt i) ω|} = P.real {ω | ∃ i : I, u ≤ |U (pt i) ω|} := by
  have := Fintype.ofFinite I
  have hcmp := berman_comparison_exists_abs_ge_of_block_indep
    (sameBlock := fun _ _ : I ↦ True) (δ := 0) le_rfl zero_lt_one
    (hU.isGaussianProcess.comp_right (fun i ↦ h + pt i)) (hU.isGaussianProcess.comp_right pt)
    (fun _ ↦ hU.integral_eval _) (fun _ ↦ hU.integral_eval _)
    (fun i ↦ by change cov[U (h + pt i), U (h + pt i); P] = 1; rw [hU.covariance_eval]; simp)
    (fun i ↦ by change cov[U (pt i), U (pt i); P] = 1; rw [hU.covariance_eval]; simp)
    (fun i j _ ↦ by
      change cov[U (h + pt i), U (h + pt j); P] = cov[U (pt i), U (pt j); P]
      rw [hU.covariance_eval, hU.covariance_eval]; congr 2; ring)
    (fun _ _ h ↦ absurd trivial h) (fun _ _ h ↦ absurd trivial h) u
  simp only [mul_zero, zero_mul] at hcmp
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hcmp)

private lemma measureReal_exists_ge_shift_eq_of_cov_eq {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    {P : Measure Ω} {U₁ U₂ : ℝ → Ω → ℝ}
    (hU₁ : IsCenteredStationaryGaussianProcess U₁ P (fun t ↦ Real.exp (-|t|)))
    (hU₂ : IsCenteredStationaryGaussianProcess U₂ P (fun t ↦ Real.exp (-|t|)))
    (pt : I → ℝ) (h u : ℝ) :
    P.real {ω | ∃ i : I, u ≤ U₁ (h + pt i) ω} = P.real {ω | ∃ i : I, u ≤ U₂ (pt i) ω} := by
  have := Fintype.ofFinite I
  have hcmp := berman_comparison_exists_ge_of_block_indep
    (sameBlock := fun _ _ : I ↦ True) (δ := 0) le_rfl zero_lt_one
    (hU₁.isGaussianProcess.comp_right (fun i ↦ h + pt i)) (hU₂.isGaussianProcess.comp_right pt)
    (fun _ ↦ hU₁.integral_eval _) (fun _ ↦ hU₂.integral_eval _)
    (fun i ↦ by change cov[U₁ (h + pt i), U₁ (h + pt i); P] = 1; rw [hU₁.covariance_eval]; simp)
    (fun i ↦ by change cov[U₂ (pt i), U₂ (pt i); P] = 1; rw [hU₂.covariance_eval]; simp)
    (fun i j _ ↦ by
      change cov[U₁ (h + pt i), U₁ (h + pt j); P] = cov[U₂ (pt i), U₂ (pt j); P]
      rw [hU₁.covariance_eval, hU₂.covariance_eval]; congr 2; ring)
    (fun _ _ h ↦ absurd trivial h) (fun _ _ h ↦ absurd trivial h) u
  simp only [mul_zero, zero_mul] at hcmp
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hcmp)

private lemma measureReal_exists_abs_ge_indepBlockProcess {Ω J : Type*} [MeasurableSpace Ω]
    [Finite J] {P : Measure Ω} {U : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P ρ) {N : ℕ} {B : Fin N → Set ℝ}
    (hB : Pairwise (Disjoint on B)) {pt : Fin N → J → ℝ} (hpt : ∀ a j, pt a j ∈ B a)
    {u p_L : ℝ} (hpL : ∀ a : Fin N, P.real {ω | ∃ j : J, u ≤ |U (pt a j) ω|} = p_L) :
    (Measure.pi fun _ : Fin N ↦ P).real
        {ω | ∃ q : Fin N × J, u ≤ |indepBlockProcess B U (pt q.1 q.2) ω|} =
      1 - (1 - p_L) ^ N := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let Q : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ P
  have hQ_gp := isGaussianProcess_indepBlockProcess (L := B) hU.isGaussianProcess
  have hnm_Q : NullMeasurableSet
      {ω : Fin N → Ω | ∀ q : Fin N × J, |indepBlockProcess B U (pt q.1 q.2) ω| < u} Q := by
    rw [show {ω : Fin N → Ω | ∀ q : Fin N × J, |indepBlockProcess B U (pt q.1 q.2) ω| < u} =
        ⋂ q : Fin N × J, {ω | |indepBlockProcess B U (pt q.1 q.2) ω| < u} by ext; simp]
    exact NullMeasurableSet.iInter fun q ↦
      (continuous_abs.measurable.comp_aemeasurable
        (hQ_gp.aemeasurable _)).nullMeasurableSet_preimage measurableSet_Iio
  have hpi_eq : {ω : Fin N → Ω | ∀ q : Fin N × J, |indepBlockProcess B U (pt q.1 q.2) ω| < u} =
      Set.univ.pi fun a : Fin N ↦ {x : Ω | ∀ j : J, |U (pt a j) x| < u} := by
    ext ω; simp only [mem_ofPred_eq, mem_univ_pi, Prod.forall]
    refine forall_congr' fun a ↦ forall_congr' fun j ↦ ?_
    rw [indepBlockProcess_apply_of_mem hB U (hpt a j) ω]
  have hfactor (a : Fin N) : P.real {x : Ω | ∀ j : J, |U (pt a j) x| < u} = 1 - p_L := by
    have hnm_a : NullMeasurableSet {x : Ω | ∃ j : J, u ≤ |U (pt a j) x|} P := by
      rw [show {x : Ω | ∃ j : J, u ≤ |U (pt a j) x|} =
          ⋃ j : J, {x : Ω | u ≤ |U (pt a j) x|} by ext; simp]
      exact NullMeasurableSet.iUnion fun j ↦
        (continuous_abs.measurable.comp_aemeasurable
          (hU.aemeasurable _)).nullMeasurableSet_preimage measurableSet_Ici
    rw [show {x : Ω | ∀ j : J, |U (pt a j) x| < u} =
        {x : Ω | ∃ j : J, u ≤ |U (pt a j) x|}ᶜ by ext x; simp [not_exists],
      probReal_compl_eq_one_sub₀ hnm_a, hpL a]
  rw [show {ω : Fin N → Ω | ∃ q : Fin N × J, u ≤ |indepBlockProcess B U (pt q.1 q.2) ω|} =
      {ω : Fin N → Ω | ∀ q : Fin N × J, |indepBlockProcess B U (pt q.1 q.2) ω| < u}ᶜ by
      ext ω; simp [not_forall],
    probReal_compl_eq_one_sub₀ hnm_Q]
  simp only [Measure.real, hpi_eq, Q, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← Measure.real_def, hfactor]
  simp

private lemma ou_block_disc_union_le {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
    {P : Measure Ω} {V U : ℝ → Ω → ℝ}
    (hV : IsCenteredStationaryGaussianProcess V P (fun t ↦ Real.exp (-|t|)))
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)))
    {N : ℕ} {L g u η : ℝ} (hL : 0 < L)
    {pt₀ : J → ℝ} (hpt₀ : ∀ j, pt₀ j ∈ Icc 0 L)
    (hupp_L : P.real {ω | u ≤ sSup ((U · ω) '' Icc 0 L)} ≤
      (1 + η) * pickandsPiterbargRHS 1 1 1 L u)
    (hlow_L : (1 - η) * pickandsPiterbargRHS 1 1 1 L u ≤
      P.real {ω | ∃ j : J, u ≤ U (pt₀ j) ω}) :
    P.real (⋃ a : Fin N,
      ({ω | u ≤ sSup ((V · ω) '' Icc ((a : ℝ) * (L + g)) ((a : ℝ) * (L + g) + L))} \
        {ω | ∃ j : J, u ≤ V ((a : ℝ) * (L + g) + pt₀ j) ω})) ≤
      (N : ℝ) * (2 * η * pickandsPiterbargRHS 1 1 1 L u) := by
  have : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have hρ0 : (fun t : ℝ ↦ Real.exp (-|t|)) 0 = 1 := by simp
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (g := fun _ : Fin N ↦ 2 * η * pickandsPiterbargRHS 1 1 1 L u)
      fun a _ ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
  let A := {ω | u ≤ sSup ((V · ω) '' Icc ((a : ℝ) * (L + g)) ((a : ℝ) * (L + g) + L))}
  let C := {ω | ∃ j : J, u ≤ V ((a : ℝ) * (L + g) + pt₀ j) ω}
  have hC_meas : NullMeasurableSet C P := by
    rw [show C = ⋃ j : J, {ω | u ≤ V ((a : ℝ) * (L + g) + pt₀ j) ω} by ext; simp [C]]
    exact NullMeasurableSet.iUnion fun j ↦
      (hV.aemeasurable _).nullMeasurableSet_preimage measurableSet_Ici
  have hCA : A ∩ C =ᵐ[P] C := by
    filter_upwards [hV.ae_continuous] with ω hω
    refine ⟨fun h ↦ h.2, fun ⟨j, hj⟩ ↦ ⟨hj.trans
      (le_csSup (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
        ⟨_, ⟨by linarith [(hpt₀ j).1], by linarith [(hpt₀ j).2]⟩, rfl⟩), ⟨j, hj⟩⟩⟩
  have hsum := measureReal_inter_add_sdiff₀ (s := A) hC_meas
  rw [measureReal_congr hCA] at hsum
  have hA_eq : P.real A = P.real {ω | u ≤ sSup ((U · ω) '' Icc 0 L)} := by
    simpa only [A, zero_add] using
      measureReal_sSup_Icc_ge_eq_of_cov_eq hV hU hρ0 ((a : ℝ) * (L + g)) 0 hL.le u
  have hC_eq : P.real C = P.real {ω | ∃ j : J, u ≤ U (pt₀ j) ω} :=
    measureReal_exists_ge_shift_eq_of_cov_eq hV hU pt₀ ((a : ℝ) * (L + g)) u
  linarith [hupp_L, hlow_L]

private lemma ou_gap_union_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V U : ℝ → Ω → ℝ}
    (hV : IsCenteredStationaryGaussianProcess V P (fun t ↦ Real.exp (-|t|)))
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)))
    (N : ℕ) {L g u η : ℝ} (hg : 0 < g)
    (hupp_g : P.real {ω | u ≤ sSup ((U · ω) '' Icc 0 g)} ≤
      (1 + η) * pickandsPiterbargRHS 1 1 1 g u) :
    P.real (⋃ a : Fin N,
      {ω | u ≤ sSup ((V · ω) '' Icc ((a : ℝ) * (L + g) + L) ((a : ℝ) * (L + g) + L + g))}) ≤
      (N : ℝ) * ((1 + η) * pickandsPiterbargRHS 1 1 1 g u) := by
  have : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have hρ0 : (fun t : ℝ ↦ Real.exp (-|t|)) 0 = 1 := by simp
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (g := fun _ : Fin N ↦ (1 + η) * pickandsPiterbargRHS 1 1 1 g u)
      fun a _ ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
  have h := measureReal_sSup_Icc_ge_eq_of_cov_eq hV hU hρ0 ((a : ℝ) * (L + g) + L) 0 hg.le u
  rw [zero_add] at h; exact h.trans_le hupp_g

private lemma microGridPoint_mem_Icc {L Δ : ℝ} (hL : 0 < L) (hΔ : 0 < Δ) (m : ℕ)
    (p : Fin ⌊L / Δ⌋₊ × Fin (2 ^ m + 1)) :
    (p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2 ∈ Icc 0 L := by
  have hmem := dyadicGridPoint_mem_Icc hΔ.le m p.2
  have hk_le : ((p.1 : ℝ) + 1) * Δ ≤ L := by
    have h1 : ((p.1 : ℝ) + 1) ≤ (⌊L / Δ⌋₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt p.1.isLt
    have h2 : (⌊L / Δ⌋₊ : ℝ) * Δ ≤ L :=
      (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hL.le hΔ.le))
    nlinarith only [h1, h2, hΔ]
  exact ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ.le) hmem.1, by linarith [hmem.2]⟩

private lemma ou_grid_reduction_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℝ → Ω → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)))
    {T u L g S η : ℝ} {m : ℕ}
    (hT : 0 < T) (hu : 0 < u) (hL : 0 < L) (hg : 0 < g) (hS : 0 < S) (hη : 0 < η)
    (hupp_g : P.real {ω | u ≤ sSup ((U · ω) '' Icc 0 g)} ≤
      (1 + η) * pickandsPiterbargRHS 1 1 1 g u)
    (hupp_Lg : P.real {ω | u ≤ sSup ((U · ω) '' Icc 0 (L + g))} ≤
      (1 + η) * pickandsPiterbargRHS 1 1 1 (L + g) u)
    (hupp_L : P.real {ω | u ≤ sSup ((U · ω) '' Icc 0 L)} ≤
      (1 + η) * pickandsPiterbargRHS 1 1 1 L u)
    (hlow_L :
      let Δ := S * u ^ (-(2 : ℝ))
      let K := ⌊L / Δ⌋₊
      (1 - η) * pickandsPiterbargRHS 1 1 1 L u ≤
        P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1),
          u ≤ U ((p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2) ω}) :
    let N := ⌊T / (L + g)⌋₊
    let Δ := S * u ^ (-(2 : ℝ))
    let K := ⌊L / Δ⌋₊
    let pt : Fin N → Fin K × Fin (2 ^ m + 1) → ℝ :=
      fun a p ↦ (a : ℝ) * (L + g) + ((p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2)
    P.real {ω | ∃ q : Fin N × (Fin K × Fin (2 ^ m + 1)), u ≤ |U (pt q.1 q.2) ω|} ≤
      P.real {ω | u ≤ sSup ((fun s ↦ |U s ω|) '' Icc 0 T)} ∧
    P.real {ω | u ≤ sSup ((fun s ↦ |U s ω|) '' Icc 0 T)} -
      P.real {ω | ∃ q : Fin N × (Fin K × Fin (2 ^ m + 1)), u ≤ |U (pt q.1 q.2) ω|} ≤
      2 * (1 + η) * (g / (L + g) + (L + g) / T) * pickandsPiterbargRHS 1 1 1 T u +
        4 * η * pickandsPiterbargRHS 1 1 1 T u := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hUneg := isCenteredStationaryGaussianProcess_neg hU
  have hρ0 : (fun t : ℝ ↦ Real.exp (-|t|)) 0 = 1 := by simp
  have hLg_pos : 0 < L + g := add_pos hL hg
  set N : ℕ := ⌊T / (L + g)⌋₊
  set Δ : ℝ := S * u ^ (-(2 : ℝ))
  have hΔ_pos : 0 < Δ := mul_pos hS (Real.rpow_pos_of_pos hu _)
  set K : ℕ := ⌊L / Δ⌋₊
  let pt₀ : Fin K × Fin (2 ^ m + 1) → ℝ := fun p ↦ (p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2
  let pt : Fin N → Fin K × Fin (2 ^ m + 1) → ℝ := fun a p ↦ (a : ℝ) * (L + g) + pt₀ p
  let B : Fin N → Set ℝ := fun a ↦ Icc ((a : ℝ) * (L + g)) ((a : ℝ) * (L + g) + L)
  let G : Fin N → Set ℝ := fun a ↦ Icc ((a : ℝ) * (L + g) + L) ((a : ℝ) * (L + g) + L + g)
  let R : Set ℝ := Icc ((N : ℝ) * (L + g)) ((N : ℝ) * (L + g) + (L + g))
  have hNLg_le_T : (N : ℝ) * (L + g) ≤ T :=
    (le_div_iff₀ hLg_pos).mp (Nat.floor_le (div_nonneg hT.le hLg_pos.le))
  have hT_lt_N1 : T < ((N : ℝ) + 1) * (L + g) :=
    (div_lt_iff₀ hLg_pos).mp (by exact_mod_cast Nat.lt_floor_add_one (T / (L + g)))
  have hpt₀_mem := microGridPoint_mem_Icc hL hΔ_pos m
  have hpt_mem_T (a : Fin N) (p : Fin K × Fin (2 ^ m + 1)) : pt a p ∈ Icc 0 T := by
    have hp := hpt₀_mem p
    have ha1 : ((a : ℝ) + 1) * (L + g) ≤ T := by
      have h1 : ((a : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt a.isLt
      nlinarith only [h1, hNLg_le_T, hLg_pos]
    exact ⟨by nlinarith only [Nat.cast_nonneg (α := ℝ) a, hLg_pos, hp.1], by linarith [hp.2]⟩
  let Efull : Set Ω := {ω | u ≤ sSup ((fun s ↦ |U s ω|) '' Icc 0 T)}
  let Egrid : Set Ω := {ω | ∃ q : Fin N × (Fin K × Fin (2 ^ m + 1)), u ≤ |U (pt q.1 q.2) ω|}
  have hlb : P.real Egrid ≤ P.real Efull := by
    refine measureReal_mono_ae_ou (hU.ae_continuous.mono fun ω hω ⟨q, hge⟩ ↦ ?_)
    exact hge.trans (le_csSup (isCompact_Icc.image_of_continuousOn hω.abs.continuousOn).bddAbove
      ⟨pt q.1 q.2, hpt_mem_T q.1 q.2, rfl⟩)
  let EgapPos : Set Ω := ⋃ a : Fin N, {ω | u ≤ sSup ((U · ω) '' G a)}
  let EgapNeg : Set Ω := ⋃ a : Fin N, {ω | u ≤ sSup ((fun s ↦ -U s ω) '' G a)}
  let EtailPos : Set Ω := {ω | u ≤ sSup ((U · ω) '' R)}
  let EtailNeg : Set Ω := {ω | u ≤ sSup ((fun s ↦ -U s ω) '' R)}
  let EdiscPos : Set Ω := ⋃ a : Fin N,
    ({ω | u ≤ sSup ((U · ω) '' B a)} \ {ω | ∃ p, u ≤ U (pt a p) ω})
  let EdiscNeg : Set Ω := ⋃ a : Fin N,
    ({ω | u ≤ sSup ((fun s ↦ -U s ω) '' B a)} \ {ω | ∃ p, u ≤ -U (pt a p) ω})
  have hcover : ∀ᵐ ω ∂P, ω ∈ Efull \ Egrid →
      ω ∈ EgapPos ∪ EgapNeg ∪ EtailPos ∪ EtailNeg ∪ EdiscPos ∪ EdiscNeg := by
    filter_upwards [hU.ae_continuous] with ω hω ⟨hfull, hnotgrid⟩
    have hne : (Icc 0 T).Nonempty := ⟨0, left_mem_Icc.mpr hT.le⟩
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hω.abs.continuousOn
    have hs₀_ge : u ≤ |U s₀ ω| :=
      hfull.trans (csSup_le (hne.image _) fun _ ⟨s, hs, h⟩ ↦ h ▸ hmax hs)
    set k : ℕ := ⌊s₀ / (L + g)⌋₊
    have hk_le : (k : ℝ) * (L + g) ≤ s₀ :=
      (le_div_iff₀ hLg_pos).mp (Nat.floor_le (div_nonneg hs₀.1 hLg_pos.le))
    have hk_lt : s₀ < ((k : ℝ) + 1) * (L + g) :=
      (div_lt_iff₀ hLg_pos).mp (by exact_mod_cast Nat.lt_floor_add_one (s₀ / (L + g)))
    by_cases hkN : k < N
    · let a : Fin N := ⟨k, hkN⟩
      by_cases hsB : s₀ ≤ (a : ℝ) * (L + g) + L
      · have hs_mem_B : s₀ ∈ B a := ⟨hk_le, hsB⟩
        rcases le_abs.mp hs₀_ge with hpos | hneg
        · refine Or.inl (Or.inr (mem_iUnion.mpr ⟨a, ?_,
            fun ⟨p, hp⟩ ↦ hnotgrid ⟨(a, p), hp.trans (le_abs_self _)⟩⟩))
          exact hpos.trans (le_csSup (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
            ⟨s₀, hs_mem_B, rfl⟩)
        · refine Or.inr (mem_iUnion.mpr ⟨a, ?_,
            fun ⟨p, hp⟩ ↦ hnotgrid ⟨(a, p), hp.trans (neg_le_abs _)⟩⟩)
          exact hneg.trans
            (le_csSup (isCompact_Icc.image_of_continuousOn hω.neg.continuousOn).bddAbove
              ⟨s₀, hs_mem_B, rfl⟩)
      · have hs_mem_G : s₀ ∈ G a := ⟨by linarith, by linarith⟩
        rcases le_abs.mp hs₀_ge with hpos | hneg
        · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨a, ?_⟩)))))
          exact hpos.trans (le_csSup (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
            ⟨s₀, hs_mem_G, rfl⟩)
        · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨a, ?_⟩)))))
          exact hneg.trans
            (le_csSup (isCompact_Icc.image_of_continuousOn hω.neg.continuousOn).bddAbove
              ⟨s₀, hs_mem_G, rfl⟩)
    · have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_lt hkN
      have hs_mem_R : s₀ ∈ R := ⟨by nlinarith only [hNk, hk_le, hLg_pos], by linarith [hs₀.2]⟩
      rcases le_abs.mp hs₀_ge with hpos | hneg
      · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
        exact hpos.trans (le_csSup (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
          ⟨s₀, hs_mem_R, rfl⟩)
      · refine Or.inl (Or.inl (Or.inr ?_))
        exact hneg.trans
          (le_csSup (isCompact_Icc.image_of_continuousOn hω.neg.continuousOn).bddAbove
            ⟨s₀, hs_mem_R, rfl⟩)
  have hEgapPos := ou_gap_union_le hU hU N hg hupp_g (L := L)
  have hEgapNeg := ou_gap_union_le hUneg hU N hg hupp_g (L := L)
  have hEtailPos : P.real EtailPos ≤ (1 + η) * pickandsPiterbargRHS 1 1 1 (L + g) u := by
    have h := measureReal_sSup_Icc_ge_eq_of_cov_eq hU hU hρ0 ((N : ℝ) * (L + g)) 0 hLg_pos.le u
    rw [zero_add] at h; exact h.trans_le hupp_Lg
  have hEtailNeg : P.real EtailNeg ≤ (1 + η) * pickandsPiterbargRHS 1 1 1 (L + g) u := by
    have h := measureReal_sSup_Icc_ge_eq_of_cov_eq hUneg hU hρ0 ((N : ℝ) * (L + g)) 0 hLg_pos.le u
    rw [zero_add] at h; exact h.trans_le hupp_Lg
  have hEdiscPos := ou_block_disc_union_le hU hU (N := N) (g := g) hL hpt₀_mem hupp_L hlow_L
  have hEdiscNeg := ou_block_disc_union_le hUneg hU (N := N) (g := g) hL hpt₀_mem hupp_L hlow_L
  have hsub_le : P.real Efull - P.real Egrid ≤ P.real (Efull \ Egrid) := by
    have h1 : P.real Efull ≤ P.real Egrid + P.real (Efull \ Egrid) :=
      (measureReal_mono (by intro ω hω; by_cases h : ω ∈ Egrid <;> simp [h, hω])).trans
        (measureReal_union_le Egrid (Efull \ Egrid))
    linarith
  have hdiff_le : P.real (Efull \ Egrid) ≤
      P.real EgapPos + P.real EgapNeg + P.real EtailPos + P.real EtailNeg +
        P.real EdiscPos + P.real EdiscNeg := by
    refine (measureReal_mono_ae_ou hcover).trans ?_
    have h1 := measureReal_union_le (μ := P)
      (EgapPos ∪ EgapNeg ∪ EtailPos ∪ EtailNeg ∪ EdiscPos) EdiscNeg
    have h2 := measureReal_union_le (μ := P) (EgapPos ∪ EgapNeg ∪ EtailPos ∪ EtailNeg) EdiscPos
    have h3 := measureReal_union_le (μ := P) (EgapPos ∪ EgapNeg ∪ EtailPos) EtailNeg
    have h4 := measureReal_union_le (μ := P) (EgapPos ∪ EgapNeg) EtailPos
    have h5 := measureReal_union_le (μ := P) EgapPos EgapNeg
    linarith
  have hNg : (N : ℝ) * pickandsPiterbargRHS 1 1 1 g u ≤
      (g / (L + g)) * pickandsPiterbargRHS 1 1 1 T u := by
    have h1 : (N : ℝ) * g ≤ (g / (L + g)) * T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLg_pos]; nlinarith only [hNLg_le_T, hg]
    rw [← pickandsPiterbargRHS_mul_time 1 1 1 (N : ℝ) g u,
      ← pickandsPiterbargRHS_mul_time 1 1 1 (g / (L + g)) T u,
      pickandsPiterbargRHS_ou_eq, pickandsPiterbargRHS_ou_eq]
    have hfac : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hfac2 : 0 ≤ u * Real.exp (-(u ^ 2) / 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hfac, hfac2]
  have hLg_rhs : pickandsPiterbargRHS 1 1 1 (L + g) u =
      ((L + g) / T) * pickandsPiterbargRHS 1 1 1 T u := by
    rw [← pickandsPiterbargRHS_mul_time 1 1 1 ((L + g) / T) T u, div_mul_cancel₀ _ hT.ne']
  have hNL_rhs : (N : ℝ) * pickandsPiterbargRHS 1 1 1 L u ≤ pickandsPiterbargRHS 1 1 1 T u := by
    have h1 : (N : ℝ) * L ≤ T := by nlinarith only [hNLg_le_T, Nat.cast_nonneg (α := ℝ) N, hg]
    rw [← pickandsPiterbargRHS_mul_time 1 1 1 (N : ℝ) L u,
      pickandsPiterbargRHS_ou_eq, pickandsPiterbargRHS_ou_eq]
    have hfac : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hfac2 : 0 ≤ u * Real.exp (-(u ^ 2) / 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hfac, hfac2]
  refine ⟨hlb, hsub_le.trans (hdiff_le.trans ?_)⟩
  have h1 : 2 * ((N : ℝ) * ((1 + η) * pickandsPiterbargRHS 1 1 1 g u)) ≤
      2 * (1 + η) * (g / (L + g)) * pickandsPiterbargRHS 1 1 1 T u := by
    have := mul_le_mul_of_nonneg_left hNg (by linarith : 0 ≤ 2 * (1 + η)); linarith
  have h2 : 2 * ((N : ℝ) * (2 * η * pickandsPiterbargRHS 1 1 1 L u)) ≤
      4 * η * pickandsPiterbargRHS 1 1 1 T u := by
    have := mul_le_mul_of_nonneg_left hNL_rhs (by linarith : 0 ≤ 4 * η); linarith
  rw [hLg_rhs] at hEtailPos hEtailNeg
  linarith

private lemma ou_berman_decoupling_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℝ → Ω → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)))
    {T u S : ℝ} {m : ℕ} (hT : 0 < T) (hu96 : 96 ≤ u) (hS : 0 < S) :
    let L := Real.exp (u ^ 2 / 24)
    let g := Real.exp (u ^ 2 / 48)
    let N := ⌊T / (L + g)⌋₊
    let Δ := S * u ^ (-(2 : ℝ))
    let K := ⌊L / Δ⌋₊
    let pt₀ : Fin K × Fin (2 ^ m + 1) → ℝ := fun p ↦ (p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2
    let pt : Fin N → Fin K × Fin (2 ^ m + 1) → ℝ := fun a p ↦ (a : ℝ) * (L + g) + pt₀ p
    let p_L := P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1), u ≤ |U (pt₀ p) ω|}
    let C_grid : ℝ := ((2 ^ m + 1 : ℕ) : ℝ) / S
    |P.real {ω | ∃ q : Fin N × (Fin K × Fin (2 ^ m + 1)), u ≤ |U (pt q.1 q.2) ω|} -
        (1 - (1 - p_L) ^ N)| ≤
      4 * C_grid ^ 2 * (pickandsPiterbargRHS 1 1 1 T u) ^ 2 * (u ^ 2 * Real.exp (-(u ^ 2))) := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hu : 0 < u := by linarith
  set L : ℝ := Real.exp (u ^ 2 / 24)
  set g : ℝ := Real.exp (u ^ 2 / 48)
  have hL_pos : 0 < L := Real.exp_pos _
  have hg_pos : 0 < g := Real.exp_pos _
  have hLg_pos : 0 < L + g := add_pos hL_pos hg_pos
  set N : ℕ := ⌊T / (L + g)⌋₊
  set Δ : ℝ := S * u ^ (-(2 : ℝ))
  have hΔ_pos : 0 < Δ := mul_pos hS (Real.rpow_pos_of_pos hu _)
  set K : ℕ := ⌊L / Δ⌋₊
  let pt₀ : Fin K × Fin (2 ^ m + 1) → ℝ := fun p ↦ (p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2
  let pt : Fin N → Fin K × Fin (2 ^ m + 1) → ℝ := fun a p ↦ (a : ℝ) * (L + g) + pt₀ p
  let B : Fin N → Set ℝ := fun a ↦ Icc ((a : ℝ) * (L + g)) ((a : ℝ) * (L + g) + L)
  have hpt_mem_B (a : Fin N) (p : Fin K × Fin (2 ^ m + 1)) : pt a p ∈ B a := by
    have hp := microGridPoint_mem_Icc hL_pos hΔ_pos m p
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hsep_B {a b : Fin N} (hab : a ≠ b) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ B a) (hs₂ : s₂ ∈ B b) :
      g ≤ |s₁ - s₂| := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hdiff : g ≤ s₂ - s₁ := by nlinarith only [h1, hs₁.2, hs₂.1, hLg_pos]
      rw [abs_sub_comm]; exact hdiff.trans (le_abs_self _)
    · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hdiff : g ≤ s₁ - s₂ := by nlinarith only [h1, hs₁.1, hs₂.2, hLg_pos]
      exact hdiff.trans (le_abs_self _)
  have hB_disj : Pairwise (Disjoint on B) := fun a b hab ↦ Set.disjoint_left.mpr fun s hsa hsb ↦
    by linarith [hsep_B hab hsa hsb, show |s - s| = 0 by simp]
  set δ_cov : ℝ := Real.exp (-(2 * u ^ 2))
  have hδ_nn : 0 ≤ δ_cov := Real.exp_nonneg _
  have hδ_le_half : δ_cov ≤ 1 / 2 := by
    have hexp_ge : (2 : ℝ) ≤ Real.exp (2 * u ^ 2) := by
      have h1 := Real.add_one_le_exp (2 * u ^ 2); nlinarith only [h1, hu96]
    have hprod : Real.exp (2 * u ^ 2) * δ_cov = 1 := by
      dsimp only [δ_cov]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith only [hexp_ge, hprod, Real.exp_pos (-(2 * u ^ 2))]
  have hδ_lt1 : δ_cov < 1 := by linarith
  have hg_ge : 2 * u ^ 2 ≤ g := by
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ u ^ 2 / 48)
    have hsq : 2 * u ^ 2 ≤ (u ^ 2 / 48) ^ 2 / 2 := by
      have hu2 : 9216 ≤ u ^ 2 := by nlinarith only [hu96]
      nlinarith only [hu2]
    dsimp only [g]; linarith [show 0 ≤ u ^ 2 / 48 by positivity]
  let I := Fin N × (Fin K × Fin (2 ^ m + 1))
  let W : I → Ω → ℝ := fun q ω ↦ U (pt q.1 q.2) ω
  let Q_pi : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ P
  let V : I → (Fin N → Ω) → ℝ := fun q ω ↦ indepBlockProcess B U (pt q.1 q.2) ω
  have hW_gp : IsGaussianProcess W P := hU.isGaussianProcess.comp_right (fun q : I ↦ pt q.1 q.2)
  have hV_gp : IsGaussianProcess V Q_pi :=
    (isGaussianProcess_indepBlockProcess (L := B) hU.isGaussianProcess).comp_right
      (fun q : I ↦ pt q.1 q.2)
  have hberman := berman_comparison_exists_abs_ge_of_block_indep
    (sameBlock := fun q₁ q₂ : I ↦ q₁.1 = q₂.1) hδ_nn hδ_lt1 hW_gp hV_gp
    (fun _ ↦ hU.integral_eval _)
    (fun _ ↦ integral_indepBlockProcess (L := B) hU.isGaussianProcess hU.integral_eval _)
    (fun q ↦ by
      change cov[U (pt q.1 q.2), U (pt q.1 q.2); P] = 1
      rw [hU.covariance_eval]; simp)
    (fun q ↦ by
      change cov[indepBlockProcess B U (pt q.1 q.2), indepBlockProcess B U (pt q.1 q.2); Q_pi] = 1
      rw [covariance_indepBlockProcess_same hU.isGaussianProcess hB_disj
        (hpt_mem_B q.1 q.2) (hpt_mem_B q.1 q.2), hU.covariance_eval]; simp)
    (fun q₁ q₂ hsame ↦ by
      change cov[U (pt q₁.1 q₁.2), U (pt q₂.1 q₂.2); P] =
        cov[indepBlockProcess B U (pt q₁.1 q₁.2), indepBlockProcess B U (pt q₂.1 q₂.2); Q_pi]
      rw [covariance_indepBlockProcess_same hU.isGaussianProcess hB_disj
        (hpt_mem_B q₁.1 q₁.2) (hsame ▸ hpt_mem_B q₂.1 q₂.2)])
    (fun q₁ q₂ hdiff ↦ by
      change cov[indepBlockProcess B U (pt q₁.1 q₁.2), indepBlockProcess B U (pt q₂.1 q₂.2);
        Q_pi] = 0
      exact covariance_indepBlockProcess_ne hU.isGaussianProcess hB_disj hdiff
        (hpt_mem_B q₁.1 q₁.2) (hpt_mem_B q₂.1 q₂.2))
    (fun q₁ q₂ hdiff ↦ by
      change |cov[U (pt q₁.1 q₁.2), U (pt q₂.1 q₂.2); P]| ≤ δ_cov
      rw [hU.covariance_eval, abs_of_pos (Real.exp_pos _)]
      have hsep := hsep_B hdiff (hpt_mem_B q₁.1 q₁.2) (hpt_mem_B q₂.1 q₂.2)
      exact Real.exp_le_exp.mpr (by linarith))
    u
  have hV_prob : Q_pi.real {ω | ∃ q : I, u ≤ |V q ω|} =
      1 - (1 - P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1), u ≤ |U (pt₀ p) ω|}) ^ N :=
    measureReal_exists_abs_ge_indepBlockProcess hU hB_disj hpt_mem_B
      (fun a ↦ measureReal_exists_abs_ge_shift_eq hU pt₀ ((a : ℝ) * (L + g)) u)
  rw [hV_prob] at hberman
  refine hberman.trans ?_
  set C_grid : ℝ := ((2 ^ m + 1 : ℕ) : ℝ) / S
  have hcard_le : (Fintype.card I : ℝ) ≤ C_grid * (T * u ^ 2) := by
    have hNL_le_T : (N : ℝ) * L ≤ T := by
      have h1 : (N : ℝ) * (L + g) ≤ T :=
        (le_div_iff₀ hLg_pos).mp (Nat.floor_le (div_nonneg hT.le hLg_pos.le))
      nlinarith only [h1, Nat.cast_nonneg (α := ℝ) N, hg_pos]
    have hNK : (N : ℝ) * (K : ℝ) ≤ T * u ^ 2 / S := by
      have hKΔ : (K : ℝ) * Δ ≤ L :=
        (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg hL_pos.le hΔ_pos.le))
      have h1 : (N : ℝ) * (K : ℝ) ≤ T / Δ := (le_div_iff₀ hΔ_pos).mpr
        (by nlinarith only [hKΔ, hNL_le_T, Nat.cast_nonneg (α := ℝ) N])
      have h2 : T / Δ = T * u ^ 2 / S := by
        dsimp only [Δ]; rw [Real.rpow_neg hu.le, show u ^ (2 : ℝ) = u ^ 2 by norm_cast]
        field_simp [hS.ne', hu.ne']
      rwa [h2] at h1
    have hcard : (Fintype.card I : ℝ) = (N : ℝ) * (K : ℝ) * ((2 ^ m + 1 : ℕ) : ℝ) := by
      simp [I, Fintype.card_prod]; ring
    rw [hcard]; dsimp only [C_grid]
    exact (mul_le_mul_of_nonneg_right hNK (Nat.cast_nonneg _)).trans_eq (by ring)
  have hsqrt_inv : (Real.sqrt (1 - δ_cov ^ 2))⁻¹ ≤ 2 := by
    have h2 : (1 / 2 : ℝ) ≤ Real.sqrt (1 - δ_cov ^ 2) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith only [hδ_nn, hδ_le_half])
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hexp_le1 : Real.exp (-u ^ 2 / (1 + δ_cov)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u])
      (by linarith))
  have hcard_sq : (Fintype.card I : ℝ) ^ 2 ≤ (C_grid * (T * u ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
  have hstep :
      (1 / Real.pi) * ((Fintype.card I : ℝ) ^ 2) * δ_cov *
          (Real.sqrt (1 - δ_cov ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 + δ_cov)) ≤
        (1 / Real.pi) * (C_grid * (T * u ^ 2)) ^ 2 * δ_cov * 2 * 1 := by gcongr
  refine hstep.trans_eq ?_
  rw [pickandsPiterbargRHS_ou_eq]
  have hsq2pi : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hexp2 : (Real.exp (-(u ^ 2) / 2)) ^ 2 = Real.exp (-(u ^ 2)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hδ_eq : δ_cov = Real.exp (-(u ^ 2)) * Real.exp (-(u ^ 2)) := by
    dsimp only [δ_cov]; rw [← Real.exp_add]; congr 1; ring
  have hpow : ((Real.sqrt (2 * Real.pi))⁻¹ * T * u * Real.exp (-(u ^ 2) / 2)) ^ 2 =
      (2 * Real.pi)⁻¹ * T ^ 2 * u ^ 2 * Real.exp (-(u ^ 2)) := by
    rw [mul_pow, mul_pow, mul_pow, inv_pow, hsq2pi, hexp2]
  rw [hpow, hδ_eq]; field_simp [Real.pi_pos.ne']; ring

private lemma ou_indep_block_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℝ → Ω → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)))
    {T u S η lam : ℝ} {m : ℕ}
    (hu : 0 < u) (hS : 0 < S) (hη_pos : 0 < η) (hlam : 0 < lam)
    (hupp_L : P.real {ω | u ≤ sSup ((U · ω) '' Icc 0 (Real.exp (u ^ 2 / 24)))} ≤
      (1 + η) * pickandsPiterbargRHS 1 1 1 (Real.exp (u ^ 2 / 24)) u)
    (hlow_L :
      let L := Real.exp (u ^ 2 / 24)
      let Δ := S * u ^ (-(2 : ℝ))
      let K := ⌊L / Δ⌋₊
      (1 - η) * pickandsPiterbargRHS 1 1 1 L u ≤
        P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1),
          u ≤ U ((p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2) ω})
    (hpair_bd : ((((2 ^ m + 1 : ℕ) : ℝ) / S) ^ 2 / 2) * Real.sqrt (2 * Real.pi) *
      (u ^ 3 * Real.exp (-((11 / 24 : ℝ) * u ^ 2))) ≤ 2 * η)
    (hpL_half : 2 * (1 + η) * pickandsPiterbargRHS 1 1 1 (Real.exp (u ^ 2 / 24)) u ≤ 1 / 2)
    (hNlb_bd : (1 - 3 * η) * lam ≤ (1 - 2 * η) *
      ((⌊T / (Real.exp (u ^ 2 / 24) + Real.exp (u ^ 2 / 48))⌋₊ : ℝ) *
        pickandsPiterbargRHS 1 1 1 (Real.exp (u ^ 2 / 24)) u))
    (hNub_bd : (1 + η) *
      ((⌊T / (Real.exp (u ^ 2 / 24) + Real.exp (u ^ 2 / 48))⌋₊ : ℝ) *
        pickandsPiterbargRHS 1 1 1 (Real.exp (u ^ 2 / 24)) u) ≤ (1 + 3 * η) * lam)
    (hNp2_bd : 2 * (1 + 3 * η) * lam *
      (2 * (1 + η) * pickandsPiterbargRHS 1 1 1 (Real.exp (u ^ 2 / 24)) u) ≤ 2 * η * lam) :
    let L := Real.exp (u ^ 2 / 24)
    let g := Real.exp (u ^ 2 / 48)
    let N := ⌊T / (L + g)⌋₊
    let Δ := S * u ^ (-(2 : ℝ))
    let K := ⌊L / Δ⌋₊
    let pt₀ : Fin K × Fin (2 ^ m + 1) → ℝ := fun p ↦ (p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2
    let p_L := P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1), u ≤ |U (pt₀ p) ω|}
    |(1 - (1 - p_L) ^ N) - (1 - Real.exp (-2 * lam))| ≤
      |Real.exp (-2 * lam * (1 - 4 * η)) - Real.exp (-2 * lam)| +
      |Real.exp (-2 * lam * (1 + 4 * η)) - Real.exp (-2 * lam)| := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  set L : ℝ := Real.exp (u ^ 2 / 24)
  set g : ℝ := Real.exp (u ^ 2 / 48)
  have hL_pos : 0 < L := Real.exp_pos _
  set N : ℕ := ⌊T / (L + g)⌋₊
  set Δ : ℝ := S * u ^ (-(2 : ℝ))
  have hΔ_pos : 0 < Δ := mul_pos hS (Real.rpow_pos_of_pos hu _)
  set K : ℕ := ⌊L / Δ⌋₊
  set C_grid : ℝ := ((2 ^ m + 1 : ℕ) : ℝ) / S
  let pt₀ : Fin K × Fin (2 ^ m + 1) → ℝ := fun p ↦ (p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2
  set p_L : ℝ := P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1), u ≤ |U (pt₀ p) ω|}
  have hpair := measureReal_exists_abs_ge_le_add_symm_pair hU pt₀ hu
  have hApos_ub : P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1), u ≤ U (pt₀ p) ω} ≤
      (1 + η) * pickandsPiterbargRHS 1 1 1 L u := by
    have h1 : P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1), u ≤ U (pt₀ p) ω} ≤
        P.real {ω | u ≤ sSup ((U · ω) '' Icc 0 L)} :=
      measureReal_mono_ae_ou (hU.ae_continuous.mono fun ω hω ⟨p, hp⟩ ↦
        hp.trans (le_csSup (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
          ⟨pt₀ p, microGridPoint_mem_Icc hL_pos hΔ_pos m p, rfl⟩))
    exact h1.trans hupp_L
  have hcard_J : (Fintype.card (Fin K × Fin (2 ^ m + 1)) : ℝ) ≤ C_grid * (L * u ^ 2) := by
    have hK_le : (K : ℝ) ≤ L * u ^ 2 / S := by
      have h1 : (K : ℝ) ≤ L / Δ := Nat.floor_le (div_nonneg hL_pos.le hΔ_pos.le)
      have h2 : L / Δ = L * u ^ 2 / S := by
        dsimp only [Δ]; rw [Real.rpow_neg hu.le, show u ^ (2 : ℝ) = u ^ 2 by norm_cast]
        field_simp [hS.ne', hu.ne']
      rwa [h2] at h1
    rw [show (Fintype.card (Fin K × Fin (2 ^ m + 1)) : ℝ) = (K : ℝ) * ((2 ^ m + 1 : ℕ) : ℝ) by
      simp]
    dsimp only [C_grid]
    exact (mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg _)).trans_eq (by ring)
  have hpair_err :
      ((Fintype.card (Fin K × Fin (2 ^ m + 1)) : ℝ) ^ 2 / 2) * Real.exp (-(u ^ 2)) ≤
        2 * η * pickandsPiterbargRHS 1 1 1 L u := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_J 2
    have h1 : ((Fintype.card (Fin K × Fin (2 ^ m + 1)) : ℝ) ^ 2 / 2) * Real.exp (-(u ^ 2)) ≤
        ((C_grid * (L * u ^ 2)) ^ 2 / 2) * Real.exp (-(u ^ 2)) := by gcongr
    have hrew : ((C_grid * (L * u ^ 2)) ^ 2 / 2) * Real.exp (-(u ^ 2)) =
        ((C_grid ^ 2 / 2) * Real.sqrt (2 * Real.pi) *
          (u ^ 3 * Real.exp (-((11 / 24 : ℝ) * u ^ 2)))) *
          pickandsPiterbargRHS 1 1 1 L u := by
      rw [pickandsPiterbargRHS_ou_eq]
      have hsq2pi : Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
      have hexp : Real.exp (-((11 / 24 : ℝ) * u ^ 2)) * Real.exp (-(u ^ 2) / 2) =
          L * Real.exp (-(u ^ 2)) := by
        dsimp only [L]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc ((C_grid * (L * u ^ 2)) ^ 2 / 2) * Real.exp (-(u ^ 2))
          = (C_grid ^ 2 / 2) * (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
              (L * u ^ 4 * (L * Real.exp (-(u ^ 2)))) := by rw [hsq2pi, mul_one]; ring
        _ = (C_grid ^ 2 / 2) * (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
              (L * u ^ 4 *
                (Real.exp (-((11 / 24 : ℝ) * u ^ 2)) * Real.exp (-(u ^ 2) / 2))) := by rw [hexp]
        _ = _ := by ring
    rw [hrew] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hpair_bd
      (pickandsPiterbargRHS_pos zero_lt_one zero_lt_one zero_lt_one (by norm_num) hL_pos hu).le)
  have hpL_nn : 0 ≤ p_L := measureReal_nonneg
  have hpL_ub : p_L ≤ 2 * (1 + η) * pickandsPiterbargRHS 1 1 1 L u := by
    linarith [hpair.2, hApos_ub]
  have hpL_lb : 2 * (1 - 2 * η) * pickandsPiterbargRHS 1 1 1 L u ≤ p_L := by
    linarith [hpair.1, hlow_L, hpair_err]
  have hNpL_lb : 2 * (1 - 3 * η) * lam ≤ (N : ℝ) * p_L := by
    have := mul_le_mul_of_nonneg_left hpL_lb (Nat.cast_nonneg N); linarith
  have hNpL_ub : (N : ℝ) * p_L ≤ 2 * (1 + 3 * η) * lam := by
    have := mul_le_mul_of_nonneg_left hpL_ub (Nat.cast_nonneg N); linarith
  have hNpL2_ub : (N : ℝ) * p_L ^ 2 ≤ 2 * η * lam := by
    rw [show (N : ℝ) * p_L ^ 2 = ((N : ℝ) * p_L) * p_L by ring]
    exact (mul_le_mul hNpL_ub hpL_ub hpL_nn (by positivity)).trans hNp2_bd
  have hpow_ub : (1 - p_L) ^ N ≤ Real.exp (-2 * lam * (1 - 4 * η)) := by
    have h2 : (1 - p_L) ^ N ≤ Real.exp (-p_L) ^ N :=
      pow_le_pow_left₀ (by linarith [hpL_ub.trans hpL_half])
        (by linarith [Real.add_one_le_exp (-p_L)]) N
    rw [← exp_natCast_mul] at h2
    exact h2.trans (Real.exp_le_exp.mpr (by nlinarith only [hNpL_lb, hη_pos, hlam]))
  have hpow_lb : Real.exp (-2 * lam * (1 + 4 * η)) ≤ (1 - p_L) ^ N := by
    have h2 : Real.exp (-p_L - p_L ^ 2) ^ N ≤ (1 - p_L) ^ N :=
      pow_le_pow_left₀ (Real.exp_nonneg _)
        (exp_neg_sub_sq_le_one_sub hpL_nn (hpL_ub.trans hpL_half)) N
    rw [← exp_natCast_mul] at h2
    refine (Real.exp_le_exp.mpr ?_).trans h2
    rw [show (N : ℝ) * (-p_L - p_L ^ 2) = -((N : ℝ) * p_L) - (N : ℝ) * p_L ^ 2 by ring]; linarith
  dsimp only
  rw [show (1 - (1 - p_L) ^ N) - (1 - Real.exp (-2 * lam)) =
    -((1 - p_L) ^ N - Real.exp (-2 * lam)) by ring, abs_neg, abs_le]
  have hlo_abs := neg_le_abs (Real.exp (-2 * lam * (1 + 4 * η)) - Real.exp (-2 * lam))
  have hhi_abs := le_abs_self (Real.exp (-2 * lam * (1 - 4 * η)) - Real.exp (-2 * lam))
  exact ⟨by linarith [abs_nonneg (Real.exp (-2 * lam * (1 - 4 * η)) - Real.exp (-2 * lam))],
    by linarith [abs_nonneg (Real.exp (-2 * lam * (1 + 4 * η)) - Real.exp (-2 * lam))]⟩

/-- **Two-sided exceedance limit theorem for the stationary Ornstein--Uhlenbeck process.**
Whenever `T_n > 0` eventually, `u_n → +∞`, and `pickandsPiterbargRHS 1 1 1 (T n) (u n) → λ > 0`,
the two-sided exceedance probability `P(u_n ≤ sup_{s ∈ [0, T_n]} |U(s)|)` converges to
`1 - exp (-2 * λ)`. -/
theorem tendsto_measureReal_abs_ornsteinUhlenbeck_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℝ → Ω → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)))
    {T u : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n) (hu : Tendsto u atTop atTop)
    {lam : ℝ} (hlam : 0 < lam)
    (hΨ : Tendsto (fun n ↦ pickandsPiterbargRHS 1 1 1 (T n) (u n)) atTop (𝓝 lam)) :
    Tendsto (fun n ↦ P.real {ω | u n ≤ sSup ((fun s ↦ |U s ω|) '' Set.Icc 0 (T n))})
      atTop (𝓝 (1 - Real.exp (-2 * lam))) := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  rw [Metric.tendsto_atTop]
  intro ε hε
  let errFn : ℝ → ℝ := fun x ↦
    8 * x * (lam + 1) +
      |Real.exp (-2 * lam * (1 - 4 * x)) - Real.exp (-2 * lam)| +
      |Real.exp (-2 * lam * (1 + 4 * x)) - Real.exp (-2 * lam)|
  have herr_cont : Continuous errFn := by fun_prop
  have herr_zero : errFn 0 = 0 := by simp [errFn]
  have hnhds : Tendsto errFn (𝓝 0) (𝓝 0) := by
    simpa only [herr_zero] using herr_cont.continuousAt.tendsto (x := (0 : ℝ))
  obtain ⟨δ_η, hδ_η_pos, hδ_η⟩ := Metric.tendsto_nhds_nhds.mp hnhds ε hε
  set η : ℝ := min (δ_η / 2) (1 / 8)
  have hη_pos : 0 < η := lt_min (half_pos hδ_η_pos) (by norm_num)
  have herr_lt : errFn η < ε := by
    have hdist : dist η 0 < δ_η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_η_pos)
    have hlt := hδ_η hdist
    rw [Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans_lt hlt
  have hρ0 : (fun t : ℝ ↦ Real.exp (-|t|)) 0 = 1 := by simp
  have hloc : (fun t : ℝ ↦ Real.exp (-|t|) - (1 - |t| ^ (1 : ℝ))) =o[𝓝 0]
      (fun t : ℝ ↦ |t| ^ (1 : ℝ)) := by
    simpa only [Real.rpow_one] using ornsteinUhlenbeck_local_cov
  have hρ_far : ∀ t ≥ Real.log 2, Real.exp (-|t|) ≤ 1 / 2 := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.log_pos (by norm_num)) ht
    rw [abs_of_pos ht_pos]
    calc Real.exp (-t) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  obtain ⟨M_up, _, u_up, _, hupp⟩ :=
    pickands_piterbarg_upper_unit hU hρ0 zero_lt_one (by norm_num) hloc η hη_pos
  obtain ⟨S, hS, m, M_grid, _, u_grid, _, hlow⟩ :=
    pickands_piterbarg_grid_lower_subexp_unit hU hρ0 zero_lt_one (by norm_num) hloc
      (r := 1 / 2) (δ := Real.log 2) (γ := 1 / 12) (by norm_num) (by norm_num)
      (Real.log_pos (by norm_num)) hρ_far (by norm_num) η hη_pos
  set M : ℝ := max M_up M_grid
  set u₀ : ℝ := max (max u_up u_grid) 96
  set C_grid : ℝ := ((2 ^ m + 1 : ℕ) : ℝ) / S
  let L : ℕ → ℝ := fun n ↦ Real.exp ((u n) ^ 2 / 24)
  let g : ℕ → ℝ := fun n ↦ Real.exp ((u n) ^ 2 / 48)
  have hlim_gL : Tendsto (fun n ↦ g n / L n) atTop (𝓝 0) := by
    refine ((tendsto_pow_mul_exp_neg_sq 0 (by norm_num : (0 : ℝ) < 1 / 48)).comp hu).congr
      fun n ↦ ?_
    dsimp only [Function.comp_apply, g, L]
    rw [pow_zero, one_mul, ← Real.exp_sub]; congr 1; ring
  have hlim_ΨL : Tendsto (fun n ↦ pickandsPiterbargRHS 1 1 1 (L n) (u n)) atTop (𝓝 0) := by
    have h1 := ((tendsto_pow_mul_exp_neg_sq 1 (by norm_num : (0 : ℝ) < 11 / 24)).comp hu).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, L]
    rw [pickandsPiterbargRHS_ou_eq, pow_one, mul_assoc, mul_assoc]
    congr 1; rw [mul_comm (Real.exp ((u n) ^ 2 / 24)), mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hlim_LT : Tendsto (fun n ↦ L n / T n) atTop (𝓝 0) := by
    have h1 := hlim_ΨL.div hΨ hlam.ne'
    rw [zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [hT, hu.eventually (eventually_gt_atTop 0)] with n hTn hun
    dsimp only [Pi.div_apply]
    rw [pickandsPiterbargRHS_ou_eq, pickandsPiterbargRHS_ou_eq]
    field_simp [hTn.ne', hun.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.exp_pos _).ne']
  have hlim_LgT : Tendsto (fun n ↦ (L n + g n) / T n) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ)).add hlim_gL).mul hlim_LT
    simp only [add_zero, mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    have hLn : L n ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hLn]
  have hlim_gLg : Tendsto (fun n ↦ g n / (L n + g n)) atTop (𝓝 0) := by
    have h1 := hlim_gL.div (tendsto_const_nhds (x := (1 : ℝ)).add hlim_gL) (by norm_num)
    simp only [add_zero, zero_div] at h1
    refine h1.congr fun n ↦ ?_
    dsimp only [Pi.div_apply]
    have hLn : L n ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hLn]
  have hlim_NLT : Tendsto (fun n ↦ (⌊T n / (L n + g n)⌋₊ : ℝ) * L n / T n) atTop (𝓝 1) := by
    have hlo := ((tendsto_const_nhds (x := (1 : ℝ)).add hlim_gL).inv₀ (by norm_num)).sub hlim_LT
    simp only [add_zero, inv_one, sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hT] with n hTn
      have hLn : 0 < L n := Real.exp_pos _
      have hLgn : 0 < L n + g n := add_pos hLn (Real.exp_pos _)
      have hmul : (T n / (L n + g n) - 1) * L n / T n ≤
          (⌊T n / (L n + g n)⌋₊ : ℝ) * L n / T n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor _).le hLn.le) hTn.le
      have hrew : (T n / (L n + g n) - 1) * L n / T n = (1 + g n / L n)⁻¹ - L n / T n := by
        field_simp [hTn.ne', hLn.ne', hLgn.ne']
      exact hrew ▸ hmul
    · filter_upwards [hT] with n hTn
      have hLgn : 0 < L n + g n := add_pos (Real.exp_pos _) (Real.exp_pos _)
      have hfl : (⌊T n / (L n + g n)⌋₊ : ℝ) * (L n + g n) ≤ T n :=
        (le_div_iff₀ hLgn).mp (Nat.floor_le (div_nonneg hTn.le hLgn.le))
      rw [div_le_one hTn]
      nlinarith only [hfl, Nat.cast_nonneg (α :=
        ℝ) ⌊T n / (L n + g n)⌋₊, Real.exp_pos ((u n) ^ 2 / 48)]
  have hlim_NΨL : Tendsto (fun n ↦ (⌊T n / (L n + g n)⌋₊ : ℝ) *
      pickandsPiterbargRHS 1 1 1 (L n) (u n)) atTop (𝓝 lam) := by
    have h1 := hlim_NLT.mul hΨ
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hT] with n hTn
    rw [← pickandsPiterbargRHS_mul_time 1 1 1 _ (T n) (u n),
      div_mul_cancel₀ _ hTn.ne', pickandsPiterbargRHS_mul_time]
  have hlim_berman_err : Tendsto (fun n ↦ 4 * C_grid ^ 2 *
      (pickandsPiterbargRHS 1 1 1 (T n) (u n)) ^ 2 *
      ((u n) ^ 2 * Real.exp (-((u n) ^ 2)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (u n) ^ 2 * Real.exp (-((u n) ^ 2))) atTop (𝓝 0) :=
      ((tendsto_pow_mul_exp_neg_sq 2 zero_lt_one).comp hu).congr fun n ↦ by
        simp only [Function.comp_apply, one_mul]
    simpa only [mul_zero] using ((hΨ.pow 2).const_mul (4 * C_grid ^ 2)).mul h1
  have hlim_pair_ratio : Tendsto (fun n ↦ (C_grid ^ 2 / 2) * Real.sqrt (2 * Real.pi) *
      ((u n) ^ 3 * Real.exp (-((11 / 24 : ℝ) * (u n) ^ 2)))) atTop (𝓝 0) := by
    have h1 := ((tendsto_pow_mul_exp_neg_sq 3 (by norm_num : (0 : ℝ) < 11 / 24)).comp hu).const_mul
      ((C_grid ^ 2 / 2) * Real.sqrt (2 * Real.pi))
    rw [mul_zero] at h1; exact h1.congr fun _ ↦ rfl
  have hlim_gap : Tendsto (fun n ↦ 2 * (1 + η) * (g n / (L n + g n) + (L n + g n) / T n) *
      pickandsPiterbargRHS 1 1 1 (T n) (u n)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_mul] using
      (((hlim_gLg.add hlim_LgT).const_mul (2 * (1 + η))).mul hΨ)
  have hev_gu2 : ∀ᶠ n in atTop, M ≤ g n * (u n) ^ 2 := by
    have hsq : Tendsto (fun n ↦ (u n) ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hu
    have hdiv : Tendsto (fun n ↦ (u n) ^ 2 / 48) atTop atTop :=
      (hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 48)).congr fun n ↦ by ring
    exact ((Real.tendsto_exp_atTop.comp hdiv).atTop_mul_atTop₀ hsq).eventually
      (eventually_ge_atTop M)
  refine eventually_atTop.mp ?_
  filter_upwards [hT, hu.eventually (eventually_ge_atTop u₀), hev_gu2,
    (hΨ.eventually (gt_mem_nhds (by linarith : lam < lam + 1))),
    (hlim_gap.eventually (gt_mem_nhds (by positivity : 0 < η * (lam + 1)))),
    (hlim_berman_err.eventually (gt_mem_nhds (by positivity : 0 < η * (lam + 1)))),
    (hlim_pair_ratio.eventually (gt_mem_nhds (by positivity : 0 < 2 * η))),
    ((hlim_ΨL.const_mul (2 * (1 + η))).eventually
      (gt_mem_nhds (by rw [mul_zero]; norm_num : 2 * (1 + η) * 0 < 1 / 2))),
    ((hlim_NΨL.const_mul (1 - 2 * η)).eventually
      (lt_mem_nhds (by nlinarith only [hη_pos, hlam] : (1 - 3 * η) * lam < (1 - 2 * η) * lam))),
    ((hlim_NΨL.const_mul (1 + η)).eventually
      (gt_mem_nhds (by nlinarith only [hη_pos, hlam] : (1 + η) * lam < (1 + 3 * η) * lam))),
    ((hlim_ΨL.const_mul (2 * (1 + 3 * η) * lam * (2 * (1 + η)))).eventually
      (gt_mem_nhds (by rw [mul_zero]; positivity :
        2 * (1 + 3 * η) * lam * (2 * (1 + η)) * 0 < 2 * η * lam)))] with
    n hTn hu_ge hM_g hΨ_ub hgap_bd hber_bd hpair_bd hpL_half hNlb_bd hNub_bd hNp2_bd
  have hu_up_le : u_up ≤ u n := ((le_max_left _ _).trans (le_max_left _ _)).trans hu_ge
  have hu_grid_le : u_grid ≤ u n := ((le_max_right _ _).trans (le_max_left _ _)).trans hu_ge
  have hu96 : 96 ≤ u n := (le_max_right _ _).trans hu_ge
  have hun : 0 < u n := by linarith
  have hLn_pos : 0 < L n := Real.exp_pos _
  have hgn_pos : 0 < g n := Real.exp_pos _
  have hg_le_L : g n ≤ L n := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u n)])
  have hL_le_subexp : L n ≤ Real.exp ((1 / 12 : ℝ) * (u n) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u n)])
  have hM_up_g : M_up ≤ g n * (u n) ^ (2 / (1 : ℝ)) := by
    rw [show (2 : ℝ) / 1 = 2 by norm_num, show (u n) ^ (2 : ℝ) = (u n) ^ 2 by norm_cast]
    exact (le_max_left _ _).trans hM_g
  have hM_up_L : M_up ≤ L n * (u n) ^ (2 / (1 : ℝ)) :=
    hM_up_g.trans (mul_le_mul_of_nonneg_right hg_le_L (Real.rpow_nonneg hun.le _))
  have hM_grid_L : M_grid ≤ L n * (u n) ^ (2 / (1 : ℝ)) := by
    rw [show (2 : ℝ) / 1 = 2 by norm_num, show (u n) ^ (2 : ℝ) = (u n) ^ 2 by norm_cast]
    exact ((le_max_right _ _).trans hM_g).trans (mul_le_mul_of_nonneg_right hg_le_L (sq_nonneg _))
  have hupp_L := hupp (L n) (u n) hLn_pos hu_up_le hM_up_L
  have hlow_L :
      let Δ := S * (u n) ^ (-(2 : ℝ))
      let K := ⌊L n / Δ⌋₊
      (1 - η) * pickandsPiterbargRHS 1 1 1 (L n) (u n) ≤
        P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1),
          u n ≤ U ((p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2) ω} := by
    have h := hlow (L n) (u n) hLn_pos hu_grid_le hM_grid_L hL_le_subexp
    generalize ha : (2 : ℝ) / 1 = a at h
    obtain rfl : a = 2 := by linarith
    dsimp only at h ⊢; exact h
  have hstep1 := ou_grid_reduction_step hU hTn hun hLn_pos hgn_pos hS hη_pos
    (hupp (g n) (u n) hgn_pos hu_up_le hM_up_g)
    (hupp (L n + g n) (u n) (add_pos hLn_pos hgn_pos) hu_up_le
      (hM_up_L.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hun.le _))))
    hupp_L hlow_L
  have hstep2 := ou_berman_decoupling_step hU (m := m) hTn hu96 hS
  have hstep3 := ou_indep_block_step hU (T := T n) hun hS hη_pos hlam hupp_L hlow_L
    hpair_bd.le hpL_half.le hNlb_bd.le hNub_bd.le (by linarith [hNp2_bd])
  set N : ℕ := ⌊T n / (L n + g n)⌋₊
  set Δ : ℝ := S * (u n) ^ (-(2 : ℝ))
  set K : ℕ := ⌊L n / Δ⌋₊
  let pt₀ : Fin K × Fin (2 ^ m + 1) → ℝ := fun p ↦ (p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2
  let p_L := P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1), u n ≤ |U (pt₀ p) ω|}
  let p_full := P.real {ω | u n ≤ sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n))}
  let p_grid := P.real {ω | ∃ q : Fin N × (Fin K × Fin (2 ^ m + 1)),
    u n ≤ |U ((q.1 : ℝ) * (L n + g n) + pt₀ q.2) ω|}
  have h1_abs : |p_full - p_grid| ≤ 5 * η * (lam + 1) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hstep1.1)]
    linarith [hstep1.2, hgap_bd,
      mul_le_mul_of_nonneg_left hΨ_ub.le (by positivity : 0 ≤ 4 * η)]
  have h2_abs : |p_grid - (1 - (1 - p_L) ^ N)| ≤ η * (lam + 1) := hstep2.trans hber_bd.le
  rw [Real.dist_eq]
  have htri1 := abs_sub_le p_full p_grid (1 - Real.exp (-2 * lam))
  have htri2 := abs_sub_le p_grid (1 - (1 - p_L) ^ N) (1 - Real.exp (-2 * lam))
  dsimp only [errFn] at herr_lt
  linarith [show 0 ≤ 2 * η * (lam + 1) by positivity]

/-- **Two-sided CDF limit theorem for the stationary Ornstein--Uhlenbeck process.**
Under the hypotheses of `tendsto_measureReal_abs_ornsteinUhlenbeck_ge`, the two-sided
cumulative distribution function `P(sup_{s ∈ [0, T_n]} |U(s)| ≤ u_n)` converges to
`exp (-2 * λ)`. -/
theorem tendsto_measureReal_abs_ornsteinUhlenbeck_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℝ → Ω → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)))
    {T u : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n) (hu : Tendsto u atTop atTop)
    {lam : ℝ} (hlam : 0 < lam)
    (hΨ : Tendsto (fun n ↦ pickandsPiterbargRHS 1 1 1 (T n) (u n)) atTop (𝓝 lam)) :
    Tendsto (fun n ↦ P.real {ω | sSup ((fun s ↦ |U s ω|) '' Set.Icc 0 (T n)) ≤ u n})
      atTop (𝓝 (Real.exp (-2 * lam))) := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_d : Tendsto (fun d : ℝ ↦ Real.exp (-2 * lam * Real.exp (-d)))
      (𝓝 0) (𝓝 (Real.exp (-2 * lam))) := by
    simpa using (by fun_prop : Continuous fun d : ℝ ↦
      Real.exp (-2 * lam * Real.exp (-d))).continuousAt.tendsto (x := (0 : ℝ))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhds_nhds.mp hlim_d (ε / 2) (half_pos hε)
  set δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_close : Real.exp (-2 * lam * Real.exp (-δ)) - Real.exp (-2 * lam) < ε / 2 := by
    have hlt := hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hδ₀_pos)
    rw [Real.dist_eq] at hlt; exact (le_abs_self _).trans_lt hlt
  let u_plus : ℕ → ℝ := fun n ↦ u n + δ / u n
  have hu_plus : Tendsto u_plus atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hun
      dsimp only [u_plus]; linarith [div_pos hδ_pos hun]) hu
  have hΨ_plus : Tendsto (fun n ↦ pickandsPiterbargRHS 1 1 1 (T n) (u_plus n))
      atTop (𝓝 (lam * Real.exp (-δ))) := by
    have hu_sq_inv : Tendsto (fun n ↦ ((u n) ^ 2)⁻¹) atTop (𝓝 0) := by
      have h1 := (tendsto_inv_atTop_zero.comp hu).pow 2
      rw [zero_pow two_ne_zero] at h1
      exact h1.congr fun n ↦ by simp only [Function.comp_apply, inv_pow]
    have hfac1 : Tendsto (fun n ↦ 1 + δ * ((u n) ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hu_sq_inv.const_mul δ)
    have hfac2 : Tendsto (fun n ↦ Real.exp (-δ - δ ^ 2 / 2 * ((u n) ^ 2)⁻¹))
        atTop (𝓝 (Real.exp (-δ))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (by
        simpa using tendsto_const_nhds.sub (hu_sq_inv.const_mul (δ ^ 2 / 2)))
    have hprod := (hΨ.mul hfac1).mul hfac2
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hun
    rw [pickandsPiterbargRHS_ou_eq, pickandsPiterbargRHS_ou_eq]
    have h1 : u_plus n = u n * (1 + δ * ((u n) ^ 2)⁻¹) := by
      dsimp only [u_plus]; field_simp [hun.ne']
    have h2 : Real.exp (-(u_plus n ^ 2) / 2) =
        Real.exp (-(u n ^ 2) / 2) * Real.exp (-δ - δ ^ 2 / 2 * ((u n) ^ 2)⁻¹) := by
      rw [← Real.exp_add]; congr 1; dsimp only [u_plus]; field_simp [hun.ne']; ring
    rw [h2, h1]; ring
  have hlow_lim : Tendsto (fun n ↦ 1 - P.real {ω | u n ≤ sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n))})
      atTop (𝓝 (Real.exp (-2 * lam))) := by
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_measureReal_abs_ornsteinUhlenbeck_ge hU hT hu hlam hΨ)
  have hupp_lim : Tendsto
      (fun n ↦ 1 - P.real {ω | u_plus n ≤ sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n))})
      atTop (𝓝 (Real.exp (-2 * lam * Real.exp (-δ)))) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_measureReal_abs_ornsteinUhlenbeck_ge hU hT hu_plus
        (mul_pos hlam (Real.exp_pos _)) hΨ_plus)
    simpa only [sub_sub_cancel, neg_mul, mul_assoc] using h
  refine eventually_atTop.mp ?_
  filter_upwards [hT, hu.eventually (eventually_gt_atTop 0),
    hlow_lim.eventually (lt_mem_nhds (by linarith : Real.exp (-2 * lam) - ε < Real.exp (-2 * lam))),
    hupp_lim.eventually (gt_mem_nhds (by linarith :
      Real.exp (-2 * lam * Real.exp (-δ)) < Real.exp (-2 * lam * Real.exp (-δ)) + ε / 2))] with
    n hTn hun hlo hhi
  have hnm : NullMeasurableSet {ω | u n < sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n))} P :=
    (aemeasurable_sSup_comp_Icc hU continuous_abs hTn.le).nullMeasurableSet_preimage
      measurableSet_Ioi
  have heq : P.real {ω | sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n)) ≤ u n} =
      1 - P.real {ω | u n < sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n))} := by
    rw [show {ω | sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n)) ≤ u n} =
      {ω | u n < sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n))}ᶜ by ext ω; simp,
      probReal_compl_eq_one_sub₀ hnm]
  have hle1 := measureReal_mono (μ := P)
    (show {ω | u n < sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n))} ⊆
      {ω | u n ≤ sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n))} from fun _ (h : u n < _) ↦ le_of_lt h)
  have hle2 := measureReal_mono (μ := P)
    (show {ω | u_plus n ≤ sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n))} ⊆
      {ω | u n < sSup ((fun s ↦ |U s ω|) '' Icc 0 (T n))} from
      fun _ (h : u_plus n ≤ _) ↦ lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos hδ_pos hun)) h)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end PoissonGumbel

end
end PaperLib.ProbabilityTheory
