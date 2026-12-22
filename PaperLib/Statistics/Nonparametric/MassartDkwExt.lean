module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Topology.UnitInterval

import PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitz

/-!
# Massart's Tight Dvoretzky–Kiefer–Wolfowitz Inequality

This module exposes Massart's (1990) tight finite-sample one-sided and two-sided
Dvoretzky–Kiefer–Wolfowitz inequalities for empirical cumulative distribution functions and
Kolmogorov–Smirnov uniform distances of mutually independent real random variables with common
Borel probability law $Q$ on $\mathbb{R}$, together with the uniform $[0, 1]$ empirical process
reduction, exact $n = 1$ Kolmogorov–Smirnov law, and sharpness witnesses. All core DKW–Massart
theorems delegate directly to `PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitz`.

## Main declarations

- `ProbabilityTheory.exists_dkw_saddle_multiplier`: uniform Cramér–Chernoff multiplier bound.
- `ProbabilityTheory.sSup_cdf_sub_eq_sSup_rat`,
  `ProbabilityTheory.kolmogorovSmirnovDist_eq_max_sSup`,
  `ProbabilityTheory.measurable_sSup_empiricalCdfOfFintype_sub_cdf`,
  `ProbabilityTheory.measurable_sSup_cdf_sub_empiricalCdfOfFintype`: signed CDF supremum API.
- `ProbabilityTheory.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_le`,
  `ProbabilityTheory.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_ge_le`,
  `ProbabilityTheory.measureReal_sSup_cdf_sub_empiricalCdfOfFintype_gt_le`,
  `ProbabilityTheory.measureReal_sSup_cdf_sub_empiricalCdfOfFintype_ge_le`: tight one-sided DKW.
- `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le_tight`,
  `ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_gt_le_tight`,
  `ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_ge_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasure_gt_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasure_ge_le`: tight two-sided DKW.
- `ProbabilityTheory.kolmogorovSmirnovDist_volume_restrict_Icc_eq_sSup_unitInterval`,
  `ProbabilityTheory.measureReal_sSup_abs_empiricalCdfOfFintype_sub_unitInterval_gt_le`,
  `ProbabilityTheory.measureReal_sSup_abs_empiricalCdfOfFintype_sub_unitInterval_ge_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_dirac_volume_restrict_Icc`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_fin_one_uniform_eq`,
  `ProbabilityTheory.exists_kolmogorovSmirnovDist_gt_prefactor_one_lt`,
  `ProbabilityTheory.exists_identical_copies_kolmogorovSmirnovDist_ge_gt_dkw`: uniform $[0, 1]$
  empirical process, exact $n = 1$ law, and sharpness witnesses.

## References

* José A. Adell, J. T. Alcalá, C. Sangüesa, *Random positive linear operators and their
  applications to nonparametric statistics*, arXiv:2508.13931 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section SaddleMultiplier

/-- **One-dimensional saddle-point multiplier for Massart's DKW inequality.**
For every $\delta \in (0, 1)$, there exists $\lambda > 0$ such that
$(x + \delta) \log(1 + \lambda / x) - \log(1 + \lambda) \ge 2 \delta^2$ for all
$x \in (0, 1 - \delta]$. -/
theorem exists_dkw_saddle_multiplier {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ Set.Ioc (0 : ℝ) (1 - δ),
      2 * δ ^ 2 ≤ (x + δ) * Real.log (1 + lam / x) - Real.log (1 + lam) :=
  PaperLib.ProbabilityTheory.exists_dkw_martingale_tilt hδ0 hδ1

end SaddleMultiplier

section MassartDkw

/-- Countable rational supremum representation for one-sided CDF differences:
$\sup_{t \in \mathbb{R}} (F_\mu(t) - F_\nu(t)) = \sup_{q \in \mathbb{Q}} (F_\mu(q) - F_\nu(q))$. -/
theorem sSup_cdf_sub_eq_sSup_rat (μ ν : Measure ℝ) :
    sSup (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t) =
      sSup (Set.range fun q : ℚ ↦ cdf μ q - cdf ν q) :=
  PaperLib.ProbabilityTheory.sSup_cdf_sub_eq_sSup_rat μ ν

/-- Decomposition of the Kolmogorov–Smirnov distance into the maximum of the upper and lower
one-sided cumulative distribution function suprema. -/
theorem kolmogorovSmirnovDist_eq_max_sSup (μ ν : Measure ℝ) :
    kolmogorovSmirnovDist μ ν =
      max (sSup (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t))
        (sSup (Set.range fun t : ℝ ↦ cdf ν t - cdf μ t)) :=
  PaperLib.ProbabilityTheory.kolmogorovSmirnovDist_eq_max_sSup μ ν

/-- Measurability of the upper one-sided empirical distribution function supremum
$x \mapsto \sup_{t \in \mathbb{R}} (\hat{F}_x(t) - F_\nu(t))$ on $\mathbb{R}^\kappa$. -/
theorem measurable_sSup_empiricalCdfOfFintype_sub_cdf
    {κ : Type*} [Fintype κ] [Nonempty κ] (ν : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf ν t)) :=
  PaperLib.ProbabilityTheory.measurable_sSup_empiricalCdfOfFintype_sub_cdf ν

/-- Measurability of the lower one-sided empirical distribution function supremum
$x \mapsto \sup_{t \in \mathbb{R}} (F_\nu(t) - \hat{F}_x(t))$ on $\mathbb{R}^\kappa$. -/
theorem measurable_sSup_cdf_sub_empiricalCdfOfFintype
    {κ : Type*} [Fintype κ] [Nonempty κ] (ν : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ cdf ν t - empiricalCdfOfFintype x t)) :=
  PaperLib.ProbabilityTheory.measurable_sSup_cdf_sub_empiricalCdfOfFintype ν

section GeneralSample

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Measure ℝ} [IsProbabilityMeasure Q]
  {κ : Type*} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}

/-- **Massart's One-Sided Tight Dvoretzky–Kiefer–Wolfowitz Inequality (strict upper tail).**
For mutually independent measurable random variables $(X_i)_{i \in \kappa}$ with marginal law $Q$
and $\delta \ge 0$, $\mu\bigl(\sup_{t \in \mathbb{R}} (\hat{F}_X(t) - F_Q(t)) > \delta\bigr) \le
\exp(-2 |\kappa| \delta^2)$. -/
theorem measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_le
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < sSup (Set.range fun t : ℝ ↦
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_le
    (fun i ↦ (h_meas i).aemeasurable) h_indep h_law hδ

/-- **Massart's One-Sided Tight Dvoretzky–Kiefer–Wolfowitz Inequality (closed upper tail).** -/
theorem measureReal_sSup_empiricalCdfOfFintype_sub_cdf_ge_le
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ sSup (Set.range fun t : ℝ ↦
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_ge_le
    (fun i ↦ (h_meas i).aemeasurable) h_indep h_law hδ

/-- **Massart's One-Sided Tight Dvoretzky–Kiefer–Wolfowitz Inequality (strict lower tail).** -/
theorem measureReal_sSup_cdf_sub_empiricalCdfOfFintype_gt_le
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < sSup (Set.range fun t : ℝ ↦
      cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_sSup_cdf_sub_empiricalCdfOfFintype_gt_le
    (fun i ↦ (h_meas i).aemeasurable) h_indep h_law hδ

/-- **Massart's One-Sided Tight Dvoretzky–Kiefer–Wolfowitz Inequality (closed lower tail).** -/
theorem measureReal_sSup_cdf_sub_empiricalCdfOfFintype_ge_le
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ sSup (Set.range fun t : ℝ ↦
      cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_sSup_cdf_sub_empiricalCdfOfFintype_ge_le
    (fun i ↦ (h_meas i).aemeasurable) h_indep h_law hδ

/-- **Massart's Tight Two-Sided Dvoretzky–Kiefer–Wolfowitz Inequality (strict tail).**
For mutually independent measurable random variables $(X_i)_{i \in \kappa}$ with marginal law $Q$
and $\delta \ge 0$, $\mu\bigl(D_{\mathrm{KS}}(\hat{P}_X, Q) > \delta\bigr) \le
2 \exp(-2 |\kappa| \delta^2)$. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_kolmogorovSmirnovDist_gt_le
    (fun i ↦ (h_meas i).aemeasurable) h_indep h_law hδ

/-- **Massart's Tight Two-Sided Dvoretzky–Kiefer–Wolfowitz Inequality (closed tail).**
For mutually independent measurable random variables $(X_i)_{i \in \kappa}$ with marginal law $Q$
and $\delta \ge 0$, $\mu\bigl(D_{\mathrm{KS}}(\hat{P}_X, Q) \ge \delta\bigr) \le
2 \exp(-2 |\kappa| \delta^2)$. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le_tight
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_kolmogorovSmirnovDist_ge_le
    (fun i ↦ (h_meas i).aemeasurable) h_indep h_law hδ

end GeneralSample

/-- Product-measure specialization of Massart's strict two-sided DKW inequality on $Q^{\otimes
\kappa}$. -/
theorem measureReal_pi_kolmogorovSmirnovDist_gt_le_tight
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | δ < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_gt_le Q hδ

/-- Product-measure specialization of Massart's closed two-sided DKW inequality on $Q^{\otimes
\kappa}$. -/
theorem measureReal_pi_kolmogorovSmirnovDist_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | δ ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_ge_le Q hδ

private lemma empiricalMeasure_toMeasure_eq_fintype (x : ℕ → ℝ) (n : ℕ) :
    (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) : Measure ℝ) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

/-- Sequence-prefix specialization of Massart's strict two-sided DKW inequality for the
$(n + 1)$-sample empirical measure `TauCeti.Probability.empiricalMeasure`. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasure_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * δ ^ 2) := by
  simp_rw [empiricalMeasure_toMeasure_eq_fintype]
  simpa only [Fintype.card_fin] using
    measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le
      (X := fun i : Fin (n + 1) ↦ X i)
      (h_indep.precomp Fin.val_injective) (fun i ↦ h_meas i) (fun i ↦ h_law i) hδ

/-- Sequence-prefix specialization of Massart's closed two-sided DKW inequality for the
$(n + 1)$-sample empirical measure `TauCeti.Probability.empiricalMeasure`. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasure_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * δ ^ 2) := by
  simp_rw [empiricalMeasure_toMeasure_eq_fintype]
  simpa only [Fintype.card_fin] using
    measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le_tight
      (X := fun i : Fin (n + 1) ↦ X i)
      (h_indep.precomp Fin.val_injective) (fun i ↦ h_meas i) (fun i ↦ h_law i) hδ

end MassartDkw

section UniformAndSharpness

private lemma isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

private lemma cdf_volume_restrict_Icc (t : ℝ) :
    cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) t = min (max t 0) 1 := by
  have := isProbabilityMeasure_volume_restrict_Icc
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic,
    show Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min t 1) from by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩,
    Real.volume_Icc, sub_zero]
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [ENNReal.ofReal_of_nonpos (min_le_of_left_le ht0.le), ENNReal.toReal_zero,
      max_eq_right ht0.le, min_eq_left zero_le_one]
  · rw [ENNReal.toReal_ofReal (le_min ht0 zero_le_one), max_eq_left ht0]

/-- For every Borel measure $P$ on $\mathbb{R}$, the Kolmogorov–Smirnov distance from $P$ to
$\mathrm{Unif}[0, 1]$ coincides with $\sup_{x \in [0, 1]} |F_P(x) - x|$. -/
theorem kolmogorovSmirnovDist_volume_restrict_Icc_eq_sSup_unitInterval (P : Measure ℝ) :
    kolmogorovSmirnovDist P (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      sSup (Set.range fun x : unitInterval ↦ |cdf P x - (x : ℝ)|) := by
  have hbdd : BddAbove (Set.range fun x : unitInterval ↦ |cdf P x - (x : ℝ)|) :=
    ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ abs_sub_le_iff.mpr
      ⟨by linarith [cdf_le_one P x, x.property.1], by linarith [cdf_nonneg P x, x.property.2]⟩⟩
  apply le_antisymm
  · rw [kolmogorovSmirnovDist_le_iff]; intro t; rw [cdf_volume_restrict_Icc]
    rcases lt_or_ge t 0 with ht0 | ht0
    · rw [max_eq_right ht0.le, min_eq_left zero_le_one, sub_zero, abs_of_nonneg (cdf_nonneg P t)]
      exact (by simpa [abs_of_nonneg (cdf_nonneg P 0)] using monotone_cdf P ht0.le :
        cdf P t ≤ |cdf P (0 : unitInterval) - ((0 : unitInterval) : ℝ)|).trans
          (le_csSup hbdd ⟨0, rfl⟩)
    · rcases le_or_gt t 1 with ht1 | ht1
      · rw [max_eq_left ht0, min_eq_left ht1]; exact le_csSup hbdd ⟨⟨t, ht0, ht1⟩, rfl⟩
      · rw [max_eq_left ht0, min_eq_right ht1.le]
        have h1 : |cdf P t - 1| ≤ |cdf P (1 : unitInterval) - ((1 : unitInterval) : ℝ)| := by
          change |cdf P t - 1| ≤ |cdf P 1 - 1|
          rw [abs_of_nonpos (by linarith [cdf_le_one P t]),
            abs_of_nonpos (by linarith [cdf_le_one P 1])]
          linarith [monotone_cdf P ht1.le]
        exact h1.trans (le_csSup hbdd ⟨1, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩; dsimp only
    rw [show |cdf P x - (x : ℝ)| = |cdf P x - cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) x| from by
      rw [cdf_volume_restrict_Icc, max_eq_left x.property.1, min_eq_left x.property.2]]
    exact abs_cdf_sub_le_kolmogorovSmirnovDist P _ x

/-- Uniform $[0, 1]$ empirical process specialization of Massart's strict DKW inequality. -/
theorem measureReal_sSup_abs_empiricalCdfOfFintype_sub_unitInterval_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < sSup (Set.range fun x : unitInterval ↦
      |empiricalCdfOfFintype (fun i ↦ X i ω) x - (x : ℝ)|)} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  have := isProbabilityMeasure_volume_restrict_Icc
  simp_rw [empiricalCdfOfFintype_def,
    ← kolmogorovSmirnovDist_volume_restrict_Icc_eq_sSup_unitInterval]
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le h_indep h_meas h_law hδ

/-- Uniform $[0, 1]$ empirical process specialization of Massart's closed DKW inequality. -/
theorem measureReal_sSup_abs_empiricalCdfOfFintype_sub_unitInterval_ge_le
    {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ sSup (Set.range fun x : unitInterval ↦
      |empiricalCdfOfFintype (fun i ↦ X i ω) x - (x : ℝ)|)} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  have := isProbabilityMeasure_volume_restrict_Icc
  simp_rw [empiricalCdfOfFintype_def,
    ← kolmogorovSmirnovDist_volume_restrict_Icc_eq_sSup_unitInterval]
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le_tight
    h_indep h_meas h_law hδ

/-- Exact Kolmogorov–Smirnov distance between a Dirac point mass at $u \in [0, 1]$ and
$\mathrm{Unif}[0, 1]$: $D_{\mathrm{KS}}(\delta_u, \mathrm{Unif}[0, 1]) = \max(u, 1 - u)$. -/
theorem kolmogorovSmirnovDist_dirac_volume_restrict_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    kolmogorovSmirnovDist (Measure.dirac u) (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      max u (1 - u) := by
  have hcdf_dirac : ∀ t : ℝ, cdf (Measure.dirac u) t = if u ≤ t then 1 else 0 := fun t ↦ by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases hut : u ≤ t <;> simp [hut]
  rw [kolmogorovSmirnovDist_volume_restrict_Icc_eq_sSup_unitInterval]
  set D : ℝ := sSup (Set.range fun x : unitInterval ↦ |cdf (Measure.dirac u) x - (x : ℝ)|)
  have hpt : ∀ x : unitInterval, |cdf (Measure.dirac u) x - (x : ℝ)| ≤ max u (1 - u) := fun x ↦ by
    rw [hcdf_dirac x]
    by_cases hux : u ≤ (x : ℝ)
    · simp only [hux, ↓reduceIte]; rw [abs_of_nonneg (by linarith [x.property.2])]
      exact (by linarith : 1 - (x : ℝ) ≤ 1 - u).trans (le_max_right _ _)
    · simp only [hux, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg x.property.1]
      exact (le_of_not_ge hux).trans (le_max_left _ _)
  have hbdd : BddAbove (Set.range fun x : unitInterval ↦ |cdf (Measure.dirac u) x - (x : ℝ)|) :=
    ⟨max u (1 - u), by rintro _ ⟨x, rfl⟩; exact hpt x⟩
  have hD_nn : 0 ≤ D := (abs_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  apply le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ hpt x)
  refine max_le ?_ ?_
  · rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · exact hD_nn
    · by_contra hlt; push Not at hlt
      let x₀ : unitInterval := ⟨(u + D) / 2, by linarith, by linarith [hu.2]⟩
      have hx₀_lt : ¬ u ≤ (x₀ : ℝ) := not_le.mpr (by dsimp [x₀]; linarith)
      have hle : |cdf (Measure.dirac u) x₀ - (x₀ : ℝ)| ≤ D := le_csSup hbdd ⟨x₀, rfl⟩
      have hval : |cdf (Measure.dirac u) x₀ - (x₀ : ℝ)| = (u + D) / 2 := by
        rw [hcdf_dirac x₀]; simp only [hx₀_lt, ↓reduceIte, zero_sub, abs_neg]
        exact abs_of_nonneg x₀.property.1
      linarith
  · let u₀ : unitInterval := ⟨u, hu⟩
    have hle : |cdf (Measure.dirac u) u₀ - (u₀ : ℝ)| ≤ D := le_csSup hbdd ⟨u₀, rfl⟩
    have hu_le : u ≤ (u₀ : ℝ) := le_rfl
    have hval : |cdf (Measure.dirac u) u₀ - (u₀ : ℝ)| = 1 - u := by
      rw [hcdf_dirac u₀]; simp only [hu_le, ↓reduceIte]
      change |1 - u| = 1 - u; exact abs_of_nonneg (sub_nonneg.mpr hu.2)
    linarith

private lemma empiricalMeasureOfFintype_const_fin_succ (n : ℕ) (ω : ℝ) :
    (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin (n + 1) ↦ ω) : Measure ℝ) =
      Measure.dirac ω :=
  Measure.ext fun B hB ↦ by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hB, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Measure.dirac_apply' ω hB]
    exact ENNReal.inv_mul_cancel_left (by positivity) (ENNReal.natCast_ne_top (n + 1))

/-- **Exact single-sample uniform Kolmogorov–Smirnov tail probability.**
For sample size $n = 1$ (`Fin 1`), $Q = \mathrm{Unif}[0, 1]$, and $\delta \in [1 / 2, 1]$, the
exact tail probability is $2(1 - \delta)$. -/
theorem measureReal_kolmogorovSmirnovDist_fin_one_uniform_eq
    {δ : ℝ} (hδ1 : 1 / 2 ≤ δ) (hδ2 : δ ≤ 1) :
    (Measure.pi fun _ : Fin 1 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {x : Fin 1 → ℝ | δ ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
        (volume.restrict (Set.Icc (0 : ℝ) 1))} = 2 * (1 - δ) := by
  set U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have := isProbabilityMeasure_volume_restrict_Icc
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ U) 0
  have hemp_one : ∀ x : Fin 1 → ℝ,
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) = Measure.dirac (x 0) :=
    fun x ↦ (congrArg (fun f : Fin 1 → ℝ ↦
      (TauCeti.Probability.empiricalMeasureOfFintype f : Measure ℝ))
      (funext fun i ↦ congrArg x (Subsingleton.elim i 0))).trans
      (empiricalMeasureOfFintype_const_fin_succ 0 (x 0))
  have hpre : {x : Fin 1 → ℝ | δ ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) U} =
      (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' {u : ℝ | δ ≤ kolmogorovSmirnovDist (Measure.dirac u) U} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hemp_one x]
  have hmS : MeasurableSet {u : ℝ | δ ≤ kolmogorovSmirnovDist (Measure.dirac u) U} := by
    have hfn : (fun u : ℝ ↦ kolmogorovSmirnovDist (Measure.dirac u) U) =
        fun u ↦ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin 1 ↦ u) : Measure ℝ) U :=
      funext fun u ↦ by rw [empiricalMeasureOfFintype_const_fin_succ 0 u]
    change MeasurableSet {u : ℝ | δ ≤ (fun u ↦ kolmogorovSmirnovDist (Measure.dirac u) U) u}
    rw [hfn]
    exact measurableSet_le measurable_const
      ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype U).comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_id))
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) hmS, hmp.map_eq,
    measureReal_def, Measure.restrict_apply hmS]
  have hinter : {u : ℝ | δ ≤ kolmogorovSmirnovDist (Measure.dirac u) U} ∩ Set.Icc (0 : ℝ) 1 =
      Set.Icc 0 (1 - δ) ∪ Set.Icc δ 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨hks, hu⟩
      rw [kolmogorovSmirnovDist_dirac_volume_restrict_Icc hu, le_max_iff] at hks
      rcases hks with h1 | h2 <;> [exact Or.inr ⟨h1, hu.2⟩; exact Or.inl ⟨hu.1, by linarith⟩]
    · rintro (⟨hu0, hu1⟩ | ⟨hu0, hu1⟩)
      · have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0, by linarith⟩
        exact ⟨(by linarith : δ ≤ 1 - u).trans ((le_max_right _ _).trans_eq
          (kolmogorovSmirnovDist_dirac_volume_restrict_Icc hu).symm), hu⟩
      · have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hu1⟩
        exact ⟨hu0.trans ((le_max_left _ _).trans_eq
          (kolmogorovSmirnovDist_dirac_volume_restrict_Icc hu).symm), hu⟩
  rw [hinter]
  rcases eq_or_lt_of_le hδ1 with rfl | hδ_gt
  · rw [show Set.Icc (0 : ℝ) (1 - 1 / 2) ∪ Set.Icc (1 / 2) 1 = Set.Icc (0 : ℝ) 1 from by
        ext u; simp only [Set.mem_union, Set.mem_Icc]
        refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        · rcases le_total u (1 / 2) with h | h <;>
            [exact Or.inl ⟨h1, by linarith⟩; exact Or.inr ⟨h, h2⟩],
      Real.volume_Icc]; norm_num
  · have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 - δ)) (Set.Icc δ 1) :=
      Set.disjoint_iff.mpr fun u ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ by linarith
    rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc, sub_zero,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith)]
    ring

/-- **Sharpness of Massart's leading constant $2$ (prefactor $1$ fails).**
At sample size $n = 1$ (`Fin 1`) and $\delta = 3 / 5$, $Q^{\otimes 1}(D_{\mathrm{KS}}(\hat{P}_x, Q)
\ge 3 / 5) = 4 / 5 > \exp(-2 \cdot 1 \cdot (3/5)^2)$ for $Q = \mathrm{Unif}[0, 1]$. -/
theorem exists_kolmogorovSmirnovDist_gt_prefactor_one_lt :
    ∃ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (δ : ℝ), 0 < δ ∧
      Real.exp (-2 * (Fintype.card (Fin 1) : ℝ) * δ ^ 2) <
        (Measure.pi fun _ : Fin 1 ↦ Q).real
          {x : Fin 1 → ℝ | δ ≤ kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} := by
  refine ⟨volume.restrict (Set.Icc (0 : ℝ) 1), isProbabilityMeasure_volume_restrict_Icc,
    3 / 5, by norm_num, ?_⟩
  rw [measureReal_kolmogorovSmirnovDist_fin_one_uniform_eq (by norm_num) (by norm_num),
    Fintype.card_fin,
    show Real.exp (-2 * ((1 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 2) = (Real.exp (18 / 25 : ℝ))⁻¹ from by
      rw [← Real.exp_neg]; congr 1; norm_num,
    inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (18 / 25 : ℝ)]

/-- **Necessity of independence in Massart's DKW inequality.**
For every $n \ge 2$ (sample size $n + 1 \ge 3$), identical uniform $[0, 1]$ copies $X_i(\omega) =
\omega$ satisfy $\mu(D_{\mathrm{KS}}(\hat{P}_X, Q) \ge 1 / 2) = 1 >
2 \exp(-2 (n + 1) (1 / 2)^2)$. -/
theorem exists_identical_copies_kolmogorovSmirnovDist_ge_gt_dkw {n : ℕ} (hn : 2 ≤ n) :
    ∃ (μ Q : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure Q)
      (X : Fin (n + 1) → ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, μ.map (X i) = Q) ∧
        2 * Real.exp (-2 * (Fintype.card (Fin (n + 1)) : ℝ) * (1 / 2 : ℝ) ^ 2) <
          μ.real {ω | (1 / 2 : ℝ) ≤ kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} := by
  set U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hU : IsProbabilityMeasure U := isProbabilityMeasure_volume_restrict_Icc
  refine ⟨U, U, hU, hU, (fun _ ω ↦ ω), (fun _ ↦ measurable_id), (fun _ ↦ Measure.map_id), ?_⟩
  have hae_one : ∀ᵐ ω ∂U, (1 / 2 : ℝ) ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin (n + 1) ↦ ω) : Measure ℝ) U := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    rw [empiricalMeasureOfFintype_const_fin_succ n ω,
      kolmogorovSmirnovDist_dirac_volume_restrict_Icc hω, le_max_iff]
    rcases le_total (1 / 2) ω with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)]
  have huniv : U {ω | (1 / 2 : ℝ) ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin (n + 1) ↦ ω) : Measure ℝ) U} =
      U Set.univ := measure_congr (ae_eq_univ.mpr hae_one)
  rw [measureReal_def, huniv, measure_univ, ENNReal.toReal_one, Fintype.card_fin]
  have hn3 : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  have hexp_le : Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) ≤ Real.exp (-3 / 2 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hinv : Real.exp (-3 / 2 : ℝ) < 1 / 2 := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) from by ring, Real.exp_neg,
      inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (3 / 2 : ℝ)]
  linarith

end UniformAndSharpness

end ProbabilityTheory
