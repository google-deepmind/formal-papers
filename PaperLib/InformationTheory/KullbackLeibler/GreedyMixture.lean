module

public import PaperLib.Probability.Kernel.Mixture
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Greedy Mixture Log-Likelihood Approximation and Li–Barron Relative-Entropy Rates

Bounded density classes, continuous and finite convex mixture hulls, the density-level
Kullback–Leibler divergence bridge and observable Pinsker inequality, an elementary proof under
standard Lean axioms
of the Li–Barron $O(1/k)$ greedy log-likelihood and relative-entropy approximation theorem for
arbitrary probability measures, population and empirical specializations, the excess
relative-entropy decomposition, and finite witnesses.

## Main declarations

- `InformationTheory.IsBoundedDensityClass`, `InformationTheory.isBoundedDensityClass_iff`,
  `InformationTheory.isBoundedDensityClass_iff_isProbabilityMeasure`,
  `InformationTheory.IsBoundedDensityClass.isFiniteMeasure_of_nonempty`,
  `InformationTheory.IsBoundedDensityClass.isProbabilityMeasure_withDensity`,
  `InformationTheory.finiteMixtureDensities_eq_convexHull`,
  `InformationTheory.IsBoundedDensityClass.convexHull`, `InformationTheory.contMixtureDensity`,
  `InformationTheory.contMixtureClass`, `InformationTheory.contMixtureDensity_mem_bounds`.
- `InformationTheory.densityKLDiv`, `InformationTheory.classKLDiv`,
  `InformationTheory.klDiv_withDensity_ne_top`,
  `InformationTheory.toReal_klDiv_withDensity_eq_densityKLDiv`,
  `InformationTheory.densityKLDiv_nonneg`,
  `InformationTheory.abs_integral_mul_sub_le_sqrt_two_mul_densityKLDiv`.
- `InformationTheory.liBarronGamma`, `InformationTheory.liBarronGamma_eq`,
  `InformationTheory.liBarronGamma_pos`, `InformationTheory.liBarronRatio`,
  `InformationTheory.liBarronRatioMoment`, `InformationTheory.one_le_liBarronRatio`,
  `InformationTheory.liBarronRatio_le_div`, `InformationTheory.one_le_liBarronRatioMoment`,
  `InformationTheory.liBarronRatioMoment_le_div`, `InformationTheory.neg_log_le_quadratic_majorant`,
  `InformationTheory.liBarron_one_step_expectation_bound`.
- `InformationTheory.liBarron_telescoping`, `InformationTheory.greedy_mem_kMixtureDensities`,
  `InformationTheory.liBarron_greedy_logLikelihood_bound`,
  `InformationTheory.liBarron_greedy_logLikelihood_bound_exact`,
  `InformationTheory.liBarron_population_klDiv_bound`,
  `InformationTheory.liBarron_empirical_logLikelihood_bound`,
  `InformationTheory.integral_empirical_liBarronRatio_eq`,
  `InformationTheory.integral_empirical_logLikelihood_bound`.
- `InformationTheory.densityKLDiv_sub_eq_empirical_process_add`,
  `InformationTheory.densityKLDiv_sub_le_two_mul_sSup_add_empirical`.
- `InformationTheory.exists_isBoundedDensityClass_bool`,
  `InformationTheory.not_isBoundedDensityClass_indicator_bool`,
  `InformationTheory.exists_empirical_liBarronRatio_gt_population_bool`,
  `InformationTheory.exists_samplewise_population_liBarron_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace InformationTheory

section Helpers

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] : Nonempty α := by
  by_contra h; have h1 : P univ = 1 := IsProbabilityMeasure.measure_univ
  rw [univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] at h1; exact zero_ne_one h1

private lemma abs_log_le_max {a b y : ℝ} (ha : 0 < a) (hy : a ≤ y ∧ y ≤ b) :
    |Real.log y| ≤ max |Real.log a| |Real.log b| :=
  abs_le.mpr ⟨by linarith [Real.log_le_log ha hy.1, neg_abs_le (Real.log a),
      le_max_left |Real.log a| |Real.log b|],
    by linarith [Real.log_le_log (ha.trans_le hy.1) hy.2, le_abs_self (Real.log b),
      le_max_right |Real.log a| |Real.log b|]⟩

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : α → ℝ} {C : ℝ} (hu : Measurable u)
    (h0 : ∀ x, 0 ≤ u x) (hC : ∀ x, u x ≤ C) : Integrable u μ :=
  Integrable.of_bound hu.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (h0 x)]; exact hC x)

private lemma integrable_log_of_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : α → ℝ} {a b : ℝ} (ha : 0 < a) (hu : Measurable u)
    (hb : ∀ x, a ≤ u x ∧ u x ≤ b) : Integrable (fun x ↦ Real.log (u x)) μ :=
  Integrable.of_bound (Real.measurable_log.comp hu).aestronglyMeasurable
    (max |Real.log a| |Real.log b|)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_log_le_max ha (hb x))

private lemma integrable_mul_log_of_bounds {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f u : α → ℝ} {a b : ℝ} (ha : 0 < a) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f ν) (hu : Measurable u) (hb : ∀ x, a ≤ u x ∧ u x ≤ b) :
    Integrable (fun x ↦ f x * Real.log (u x)) ν :=
  (hf_int.const_mul (max |Real.log a| |Real.log b|)).mono'
    (hf.mul (Real.measurable_log.comp hu)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 x), mul_comm (f x)]
      exact mul_le_mul_of_nonneg_right (abs_log_le_max ha (hb x)) (hf0 x))

end Helpers

section BoundedDensityClass

variable {E Θ : Type*}

/-- The continuous mixture density `g_P(x) = ∫ θ, ϕ θ x ∂P`. -/
noncomputable def contMixtureDensity [MeasurableSpace Θ] (P : Measure Θ) (ϕ : Θ → E → ℝ) (x : E) :
    ℝ := ∫ θ, ϕ θ x ∂P

theorem contMixtureDensity_def [MeasurableSpace Θ] (P : Measure Θ) (ϕ : Θ → E → ℝ) :
    contMixtureDensity P ϕ = fun x ↦ ∫ θ, ϕ θ x ∂P := by rfl

@[simp, grind =]
theorem contMixtureDensity_apply [MeasurableSpace Θ] (P : Measure Θ) (ϕ : Θ → E → ℝ) (x : E) :
    contMixtureDensity P ϕ x = ∫ θ, ϕ θ x ∂P := by rfl

/-- The continuous mixture class of a parametrized family `ϕ : Θ → E → ℝ`. -/
def contMixtureClass [MeasurableSpace Θ] (ϕ : Θ → E → ℝ) : Set (E → ℝ) :=
  {g | ∃ P : Measure Θ, IsProbabilityMeasure P ∧ (∀ x, Integrable (fun θ ↦ ϕ θ x) P) ∧
    g = contMixtureDensity P ϕ}

theorem contMixtureClass_def [MeasurableSpace Θ] (ϕ : Θ → E → ℝ) :
    contMixtureClass ϕ = {g | ∃ P : Measure Θ, IsProbabilityMeasure P ∧
      (∀ x, Integrable (fun θ ↦ ϕ θ x) P) ∧ g = contMixtureDensity P ϕ} := by rfl

@[simp, grind =]
theorem mem_contMixtureClass_iff [MeasurableSpace Θ] {ϕ : Θ → E → ℝ} {g : E → ℝ} :
    g ∈ contMixtureClass ϕ ↔ ∃ P : Measure Θ, IsProbabilityMeasure P ∧
      (∀ x, Integrable (fun θ ↦ ϕ θ x) P) ∧ g = contMixtureDensity P ϕ := by rfl

/-- Pointwise bounds on `contMixtureDensity P ϕ x` inherited from uniform bounds on `ϕ`. -/
theorem contMixtureDensity_mem_bounds [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ} {a b : ℝ} {x : E}
    (hint : Integrable (fun θ ↦ ϕ θ x) P) (hbnd : ∀ θ, a ≤ ϕ θ x ∧ ϕ θ x ≤ b) :
    a ≤ contMixtureDensity P ϕ x ∧ contMixtureDensity P ϕ x ≤ b := by
  rw [contMixtureDensity_apply]
  exact ⟨(by simp : a = ∫ _ : Θ, a ∂P).trans_le
      (integral_mono (integrable_const a) hint fun θ ↦ (hbnd θ).1),
    (integral_mono hint (integrable_const b) fun θ ↦ (hbnd θ).2).trans_eq (by simp)⟩

/-- `ProbabilityTheory.finiteMixtureDensities H` coincides with `convexHull ℝ H`. -/
theorem finiteMixtureDensities_eq_convexHull (H : Set (E → ℝ)) :
    ProbabilityTheory.finiteMixtureDensities H = convexHull ℝ H := by
  ext g; constructor
  · intro hg; obtain ⟨k, hk⟩ := ProbabilityTheory.mem_finiteMixtureDensities_iff.mp hg
    obtain ⟨w, p, ⟨hw0, hw1⟩, hp, rfl⟩ := ProbabilityTheory.mem_kMixtureDensities_iff_weights.mp hk
    rw [show ProbabilityTheory.mixtureDensity w p = ∑ i : Fin k, w i • p i by
      ext x; simp [ProbabilityTheory.mixtureDensity_apply, Finset.sum_apply, smul_eq_mul]]
    exact (convex_convexHull ℝ H).sum_mem (fun i _ ↦ hw0 i) hw1
      (fun i _ ↦ subset_convexHull ℝ H (hp i))
  · intro hg; rw [convexHull_eq] at hg; obtain ⟨ι, s, w, z, hw0, hw1, hz, rfl⟩ := hg
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    refine ProbabilityTheory.mem_finiteMixtureDensities_iff.mpr
      ⟨s.card, ProbabilityTheory.mem_kMixtureDensities_iff_weights.mpr
        ⟨fun i ↦ w (e i), fun i ↦ z (e i), ⟨fun i ↦ hw0 _ (e i).property, ?_⟩,
          fun i ↦ hz _ (e i).property, ?_⟩⟩
    · change ∑ i : Fin s.card, w (e i) = 1
      rw [Equiv.sum_comp e (fun x : s ↦ w x), Finset.sum_coe_sort s w, hw1]
    · ext x; rw [ProbabilityTheory.mixtureDensity_apply, s.centerMass_eq_of_sum_1 z hw1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_coe_sort s]
      exact (Equiv.sum_comp e (fun a : s ↦ w a * z a x)).symm

variable [MeasurableSpace E]

/-- A family `H` of functions `E → ℝ` is an `(a, b)`-bounded density class with respect to `ν`
when `0 < a ≤ b` and every `h ∈ H` is measurable, takes values in `[a, b]`, with `∫ h ∂ν = 1`. -/
def IsBoundedDensityClass (ν : Measure E) (H : Set (E → ℝ)) (a b : ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ ∀ h ∈ H, Measurable h ∧ (∀ x, a ≤ h x ∧ h x ≤ b) ∧ ∫ x, h x ∂ν = 1

@[simp, grind =]
theorem isBoundedDensityClass_iff {ν : Measure E} {H : Set (E → ℝ)} {a b : ℝ} :
    IsBoundedDensityClass ν H a b ↔
      0 < a ∧ a ≤ b ∧ ∀ h ∈ H, Measurable h ∧ (∀ x, a ≤ h x ∧ h x ≤ b) ∧ ∫ x, h x ∂ν = 1 := by
  rfl

private lemma integrable_of_isProbabilityMeasure_withDensity {ν : Measure E} {f : E → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    [hprob : IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Integrable f ν := by
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).mpr ?_⟩
  have h1 := hprob.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [h1]; exact ENNReal.one_lt_top

/-- Any reference measure `ν` admitting a nonempty `(a, b)`-bounded density class is finite. -/
theorem IsBoundedDensityClass.isFiniteMeasure_of_nonempty {ν : Measure E} {H : Set (E → ℝ)}
    {a b : ℝ} (hH : IsBoundedDensityClass ν H a b) (hne : H.Nonempty) : IsFiniteMeasure ν := by
  obtain ⟨ha, -, hmem⟩ := hH; obtain ⟨h, hh⟩ := hne; obtain ⟨-, hbnd, hint1⟩ := hmem h hh
  have hle : ENNReal.ofReal a * ν univ ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂ν := by
    rw [← lintegral_const]; exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hbnd x).1
  have hlt : ∫⁻ x, ENNReal.ofReal (h x) ∂ν < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hint1)
      (ae_of_all _ fun x ↦ ha.le.trans (hbnd x).1), hint1]; exact ENNReal.ofReal_lt_top
  refine ⟨?_⟩; by_contra htop
  rw [not_lt_top_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at hle
  exact (not_le_of_gt hlt) hle

/-- Every member `h` of an `(a, b)`-bounded density class defines a probability measure. -/
theorem IsBoundedDensityClass.isProbabilityMeasure_withDensity {ν : Measure E} {H : Set (E → ℝ)}
    {a b : ℝ} (hH : IsBoundedDensityClass ν H a b) {h : E → ℝ} (hh : h ∈ H) :
    IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (h x)) := by
  obtain ⟨ha, -, hmem⟩ := hH; obtain ⟨-, hbnd, hint1⟩ := hmem h hh; refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hint1)
      (ae_of_all _ fun x ↦ ha.le.trans (hbnd x).1), hint1, ENNReal.ofReal_one]

/-- Equivalence between unit Bochner integral and `IsProbabilityMeasure` in
`IsBoundedDensityClass`. -/
theorem isBoundedDensityClass_iff_isProbabilityMeasure {ν : Measure E} {H : Set (E → ℝ)}
    {a b : ℝ} : IsBoundedDensityClass ν H a b ↔ 0 < a ∧ a ≤ b ∧ ∀ h ∈ H, Measurable h ∧
      (∀ x, a ≤ h x ∧ h x ≤ b) ∧
      IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (h x)) := by
  refine ⟨fun hH ↦ ⟨hH.1, hH.2.1, fun h hh ↦ ⟨(hH.2.2 h hh).1, (hH.2.2 h hh).2.1,
      hH.isProbabilityMeasure_withDensity hh⟩⟩,
    fun ⟨ha, hab, hmem⟩ ↦ ⟨ha, hab, fun h hh ↦ ?_⟩⟩
  obtain ⟨hm, hbnd, hprob⟩ := hmem h hh
  have hint := @integrable_of_isProbabilityMeasure_withDensity _ _ ν h hm
    (fun x ↦ ha.le.trans (hbnd x).1) hprob
  have hu := hprob.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ ha.le.trans (hbnd x).1)] at hu
  refine ⟨hm, hbnd, ?_⟩
  simpa [ENNReal.toReal_ofReal (integral_nonneg fun x ↦ ha.le.trans (hbnd x).1)] using
    congrArg ENNReal.toReal hu

/-- The convex hull of an `(a, b)`-bounded density class is an `(a, b)`-bounded density class. -/
theorem IsBoundedDensityClass.convexHull {ν : Measure E} {H : Set (E → ℝ)} {a b : ℝ}
    (hH : IsBoundedDensityClass ν H a b) : IsBoundedDensityClass ν (convexHull ℝ H) a b := by
  obtain ⟨ha, hab, hmem⟩ := hH; refine ⟨ha, hab, fun g hg ↦ ?_⟩
  rw [← finiteMixtureDensities_eq_convexHull,
    ProbabilityTheory.mem_finiteMixtureDensities_iff] at hg
  obtain ⟨k, hk⟩ := hg
  obtain ⟨w, p, ⟨hw0, hw1⟩, hp, rfl⟩ := ProbabilityTheory.mem_kMixtureDensities_iff_weights.mp hk
  refine ⟨?_, fun x ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [show ProbabilityTheory.mixtureDensity w p = fun x ↦ ∑ i : Fin k, w i * p i x from
      funext fun x ↦ ProbabilityTheory.mixtureDensity_apply w p x]
    exact Finset.measurable_sum _ fun i _ ↦ (hmem (p i) (hp i)).1.const_mul (w i)
  · rw [ProbabilityTheory.mixtureDensity_apply,
      show a = ∑ i : Fin k, w i * a by rw [← Finset.sum_mul, hw1, one_mul]]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((hmem _ (hp i)).2.1 x).1 (hw0 i)
  · rw [ProbabilityTheory.mixtureDensity_apply,
      show b = ∑ i : Fin k, w i * b by rw [← Finset.sum_mul, hw1, one_mul]]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((hmem _ (hp i)).2.1 x).2 (hw0 i)
  · simp_rw [ProbabilityTheory.mixtureDensity_apply]
    rw [integral_finsetSum _ fun i _ ↦
      (integrable_of_integral_eq_one (hmem _ (hp i)).2.2).const_mul (w i)]
    simp_rw [integral_const_mul, (hmem _ (hp _)).2.2, mul_one]; exact hw1

/-- The real-valued density Kullback–Leibler divergence `∫ x, f x * log (f x / g x) ∂ν`. -/
noncomputable def densityKLDiv (ν : Measure E) (f g : E → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x / g x) ∂ν

theorem densityKLDiv_def (ν : Measure E) (f g : E → ℝ) :
    densityKLDiv ν f g = ∫ x, f x * Real.log (f x / g x) ∂ν := by rfl

@[simp, grind =]
theorem densityKLDiv_self (ν : Measure E) (f : E → ℝ) : densityKLDiv ν f f = 0 := by
  rw [densityKLDiv_def, show (fun x ↦ f x * Real.log (f x / f x)) = fun _ ↦ 0 from funext fun x ↦ by
    by_cases hx : f x = 0 <;> simp [hx], integral_zero]

/-- The infimum density Kullback–Leibler divergence from `f` to a function class `C`. -/
noncomputable def classKLDiv (ν : Measure E) (f : E → ℝ) (C : Set (E → ℝ)) : ℝ :=
  sInf (densityKLDiv ν f '' C)

theorem classKLDiv_def (ν : Measure E) (f : E → ℝ) (C : Set (E → ℝ)) :
    classKLDiv ν f C = sInf (densityKLDiv ν f '' C) := by rfl

private lemma withDensity_eq_withDensity_div {ν : Measure E} {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hg0 : ∀ x, 0 < g x) :
    ν.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      (ν.withDensity fun x ↦ ENNReal.ofReal (g x)).withDensity
        fun x ↦ ENNReal.ofReal (f x / g x) := by
  have hdiv : Measurable (fun x ↦ ENNReal.ofReal (f x / g x)) := (hf.div hg).ennreal_ofReal
  rw [← withDensity_mul ν hg.ennreal_ofReal hdiv]
  congr 1; ext x; dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hg0 x).le, mul_div_cancel₀ _ (hg0 x).ne']

private lemma rnDeriv_withDensity_withDensity_ae {ν : Measure E} [SigmaFinite ν]
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g) (hg0 : ∀ x, 0 < g x) :
    (ν.withDensity fun x ↦ ENNReal.ofReal (f x)).rnDeriv
        (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) =ᵐ[ν.withDensity fun x ↦ ENNReal.ofReal (g x)]
      fun x ↦ ENNReal.ofReal (f x / g x) := by
  rw [withDensity_eq_withDensity_div hf hg hg0]
  exact Measure.rnDeriv_withDensity _ (hf.div hg).ennreal_ofReal

private lemma llr_withDensity_withDensity_ae {ν : Measure E} [SigmaFinite ν]
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 < g x) :
    llr (ν.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) =ᵐ[ν.withDensity fun x ↦ ENNReal.ofReal (f x)]
      fun x ↦ Real.log (f x / g x) := by
  have hac : (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) ≪
      (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
    rw [withDensity_eq_withDensity_div hf hg hg0]; exact withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (rnDeriv_withDensity_withDensity_ae hf hg hg0)] with x hx
  rw [llr_def]; dsimp only; rw [hx, ENNReal.toReal_ofReal (div_nonneg (hf0 x) (hg0 x).le)]

/-- Finiteness of `klDiv (f dν) (g dν)` for measurable densities `f ≥ 0` and `g > 0` with
`f * log (f / g)` integrable. -/
theorem klDiv_withDensity_ne_top {ν : Measure E} [SigmaFinite ν] {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 < g x)
    (hint : Integrable (fun x ↦ f x * Real.log (f x / g x)) ν) :
    klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) ≠ ∞ := by
  have hac : (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) ≪
      (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
    rw [withDensity_eq_withDensity_div hf hg hg0]; exact withDensity_absolutelyContinuous _ _
  refine klDiv_ne_top hac ((integrable_congr (llr_withDensity_withDensity_ae hf hg hf0 hg0)).mpr ?_)
  rw [integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact hint.congr (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hf0 x)])

/-- **Density relative-entropy bridge**: `(klDiv (f dν) (g dν)).toReal = densityKLDiv ν f g`. -/
theorem toReal_klDiv_withDensity_eq_densityKLDiv {ν : Measure E} [SigmaFinite ν] {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 < g x)
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (hint : Integrable (fun x ↦ f x * Real.log (f x / g x)) ν) :
    (klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (g x))).toReal = densityKLDiv ν f g := by
  have hac : (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) ≪
      (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
    rw [withDensity_eq_withDensity_div hf hg hg0]; exact withDensity_absolutelyContinuous _ _
  have hllr := (klDiv_ne_top_iff.mp (klDiv_withDensity_ne_top hf hg hf0 hg0 hint)).2
  rw [toReal_klDiv hac hllr, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae (llr_withDensity_withDensity_ae hf hg hf0 hg0),
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), densityKLDiv_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hf0 x)])

/-- Nonnegativity of `densityKLDiv ν f g` for probability densities `f ≥ 0` and `g > 0`. -/
theorem densityKLDiv_nonneg {ν : Measure E} [SigmaFinite ν] {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 < g x)
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (hint : Integrable (fun x ↦ f x * Real.log (f x / g x)) ν) :
    0 ≤ densityKLDiv ν f g := by
  rw [← toReal_klDiv_withDensity_eq_densityKLDiv hf hg hf0 hg0 hint]; exact ENNReal.toReal_nonneg

/-- **Observable Pinsker inequality for densities**: for probability densities `f ≥ 0` and `g > 0`
on a `σ`-finite space `(E, ν)` with `f * log (f / g)` integrable, and any measurable `h : E → ℝ`
with `|h x| ≤ 1`, `|∫ h * g ∂ν - ∫ h * f ∂ν| ≤ √(2 * densityKLDiv ν f g)`. -/
theorem abs_integral_mul_sub_le_sqrt_two_mul_densityKLDiv {ν : Measure E} [SigmaFinite ν]
    {f g h : E → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 < g x) (hh1 : ∀ x, |h x| ≤ 1)
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (hint : Integrable (fun x ↦ f x * Real.log (f x / g x)) ν) :
    |∫ x, h x * g x ∂ν - ∫ x, h x * f x ∂ν| ≤ Real.sqrt (2 * densityKLDiv ν f g) := by
  set μ := ν.withDensity fun x ↦ ENNReal.ofReal (f x)
  set ρ := ν.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hf_int := integrable_of_isProbabilityMeasure_withDensity (ν := ν) hf hf0
  have hg_int := integrable_of_isProbabilityMeasure_withDensity (ν := ν) hg fun x ↦ (hg0 x).le
  have hmul_int : ∀ {u : E → ℝ}, Measurable u → (∀ x, 0 ≤ u x) → Integrable u ν →
      Integrable (fun x ↦ h x * u x) ν := fun hu hu0 hui ↦
    hui.mono' (hh.mul hu).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu0 x)]
      exact mul_le_of_le_one_left (hu0 x) (hh1 x))
  have htv_eq : tvDist μ ρ = ∫ x, |f x - g x| ∂ν := by
    have hμρ : μ ≪ ρ := by
      rw [show μ = ρ.withDensity fun x ↦ ENNReal.ofReal (f x / g x) from
        withDensity_eq_withDensity_div hf hg hg0]; exact withDensity_absolutelyContinuous _ _
    rw [tvDist_eq_integral_abs_rnDeriv_of_ac hμρ,
      integral_congr_ae ((rnDeriv_withDensity_withDensity_ae hf hg hg0).mono fun x hx ↦ by
        rw [hx, ENNReal.toReal_ofReal (div_nonneg (hf0 x) (hg0 x).le)]),
      integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [ENNReal.toReal_ofReal (hg0 x).le, smul_eq_mul, ← abs_of_pos (hg0 x), ← abs_mul,
      abs_of_pos (hg0 x), abs_sub_comm (f x) (g x)]; congr 1; field_simp [(hg0 x).ne']
  have hpinsker : tvDist μ ρ ≤ Real.sqrt (2 * densityKLDiv ν f g) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (klDiv_withDensity_ne_top hf hg hf0 hg0 hint))
      (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ρ))
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      toReal_klDiv_withDensity_eq_densityKLDiv hf hg hf0 hg0 hint] at h1
    exact Real.le_sqrt_of_sq_le h1
  have hsub_int : Integrable (fun x ↦ h x * (g x - f x)) ν :=
    ((hmul_int hg (fun x ↦ (hg0 x).le) hg_int).sub (hmul_int hf hf0 hf_int)).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [← integral_sub (hmul_int hg (fun x ↦ (hg0 x).le) hg_int) (hmul_int hf hf0 hf_int),
    show ∫ x, (h x * g x - h x * f x) ∂ν = ∫ x, h x * (g x - f x) ∂ν from
      integral_congr_ae (ae_of_all _ fun x ↦ by ring)]
  refine abs_integral_le_integral_abs.trans ((integral_mono hsub_int.abs (hf_int.sub hg_int).abs
    fun x ↦ ?_).trans (htv_eq.symm ▸ hpinsker))
  rw [abs_mul, abs_sub_comm (g x) (f x)]; exact mul_le_of_le_one_left (abs_nonneg _) (hh1 x)

end BoundedDensityClass

section LiBarronOneStep

/-- The universal Li–Barron constant `4 * log (3 * exp (1 / 2)) = 4 * (log 3 + 1 / 2)`. -/
noncomputable def liBarronGamma : ℝ := 4 * Real.log (3 * Real.exp (1 / 2))

theorem liBarronGamma_def : liBarronGamma = 4 * Real.log (3 * Real.exp (1 / 2)) := by rfl

/-- Simplified expression `liBarronGamma = 4 * (log 3 + 1 / 2)`. -/
theorem liBarronGamma_eq : liBarronGamma = 4 * (Real.log 3 + 1 / 2) := by
  rw [liBarronGamma_def, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

/-- Positivity of `liBarronGamma`. -/
theorem liBarronGamma_pos : 0 < liBarronGamma := by
  rw [liBarronGamma_eq]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]

variable {E Θ : Type*} [MeasurableSpace Θ]

/-- The pointwise Li–Barron second-moment ratio
`(∫ θ, ϕ θ x ^ 2 ∂P) / (contMixtureDensity P ϕ x) ^ 2`. -/
noncomputable def liBarronRatio (P : Measure Θ) (ϕ : Θ → E → ℝ) (x : E) : ℝ :=
  (∫ θ, ϕ θ x ^ 2 ∂P) / contMixtureDensity P ϕ x ^ 2

theorem liBarronRatio_def (P : Measure Θ) (ϕ : Θ → E → ℝ) (x : E) :
    liBarronRatio P ϕ x = (∫ θ, ϕ θ x ^ 2 ∂P) / contMixtureDensity P ϕ x ^ 2 := by rfl

private lemma sq_integral_le_integral_sq {P : Measure Θ} [IsProbabilityMeasure P] {Y : Θ → ℝ}
    (hY : Integrable Y P) (hY2 : Integrable (fun θ ↦ Y θ ^ 2) P) :
    (∫ θ, Y θ ∂P) ^ 2 ≤ ∫ θ, Y θ ^ 2 ∂P := by
  set m := ∫ θ, Y θ ∂P
  have h0 : 0 ≤ ∫ θ, (Y θ - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun θ ↦ Y θ ^ 2 - 2 * m * Y θ) P := hY2.sub (hY.const_mul (2 * m))
  rw [show (fun θ ↦ (Y θ - m) ^ 2) = fun θ ↦ (Y θ ^ 2 - 2 * m * Y θ) + m ^ 2 from
      funext fun _ ↦ by ring,
    integral_add hsub (integrable_const (m ^ 2)), integral_sub hY2 (hY.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  linarith

/-- Lower bound `1 ≤ liBarronRatio P ϕ x` by variance nonnegativity. -/
theorem one_le_liBarronRatio {P : Measure Θ} [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ} {x : E}
    (h1 : Integrable (fun θ ↦ ϕ θ x) P) (h2 : Integrable (fun θ ↦ ϕ θ x ^ 2) P)
    (hg : contMixtureDensity P ϕ x ≠ 0) : 1 ≤ liBarronRatio P ϕ x := by
  rw [liBarronRatio_def, one_le_div (sq_pos_of_ne_zero hg)]; exact sq_integral_le_integral_sq h1 h2

/-- Upper bound `liBarronRatio P ϕ x ≤ b / a` whenever `0 < a ≤ ϕ θ x ≤ b` for all `θ`. -/
theorem liBarronRatio_le_div {P : Measure Θ} [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ}
    {a b : ℝ} {x : E} (ha : 0 < a) (hmeas : Measurable (fun θ ↦ ϕ θ x))
    (hbnd : ∀ θ, a ≤ ϕ θ x ∧ ϕ θ x ≤ b) : liBarronRatio P ϕ x ≤ b / a := by
  obtain ⟨θ₀⟩ := nonempty_of_isProbabilityMeasure (P := P)
  have h1 := integrable_of_nonneg_le (μ := P) hmeas (fun θ ↦ ha.le.trans (hbnd θ).1)
    (fun θ ↦ (hbnd θ).2)
  have h2 := integrable_of_nonneg_le (μ := P) (hmeas.pow_const 2) (fun _ ↦ sq_nonneg _)
    (fun θ ↦ pow_le_pow_left₀ (ha.le.trans (hbnd θ).1) (hbnd θ).2 2)
  have hgb := contMixtureDensity_mem_bounds h1 hbnd
  have hnum : ∫ θ, ϕ θ x ^ 2 ∂P ≤ b * contMixtureDensity P ϕ x := by
    rw [contMixtureDensity_apply, ← integral_const_mul]
    exact integral_mono h2 (h1.const_mul b) fun θ ↦ by nlinarith [(hbnd θ).1, (hbnd θ).2]
  rw [liBarronRatio_def]
  exact ((div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans_eq
    (by rw [sq, mul_div_mul_right _ _ (ha.trans_le hgb.1).ne'])).trans
    (div_le_div_of_nonneg_left (ha.le.trans ((hbnd θ₀).1.trans (hbnd θ₀).2)) ha hgb.1)

variable [MeasurableSpace E]

/-- The `μ`-integrated Li–Barron ratio moment `∫ x, liBarronRatio P ϕ x ∂μ`. -/
noncomputable def liBarronRatioMoment (μ : Measure E) (P : Measure Θ) (ϕ : Θ → E → ℝ) : ℝ :=
  ∫ x, liBarronRatio P ϕ x ∂μ

theorem liBarronRatioMoment_def (μ : Measure E) (P : Measure Θ) (ϕ : Θ → E → ℝ) :
    liBarronRatioMoment μ P ϕ = ∫ x, liBarronRatio P ϕ x ∂μ := by rfl

private lemma measurable_liBarronRatio_of_bounded {P : Measure Θ} [IsProbabilityMeasure P]
    {ϕ : Θ → E → ℝ} (hϕ : Measurable (Function.uncurry ϕ)) :
    Measurable (liBarronRatio P ϕ) :=
  ((hϕ.pow_const 2).stronglyMeasurable.integral_prod_left).measurable.div
    ((hϕ.stronglyMeasurable.integral_prod_left).measurable.pow_const 2)

private lemma integrable_liBarronRatio_of_bounded {μ : Measure E} [IsFiniteMeasure μ]
    {P : Measure Θ} [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ} {a b : ℝ}
    (ha : 0 < a) (hϕ : Measurable (Function.uncurry ϕ))
    (hbnd : ∀ θ x, a ≤ ϕ θ x ∧ ϕ θ x ≤ b) : Integrable (liBarronRatio P ϕ) μ :=
  integrable_of_nonneg_le (measurable_liBarronRatio_of_bounded hϕ)
    (fun _ ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
    (fun x ↦ liBarronRatio_le_div ha (hϕ.comp (measurable_id.prodMk measurable_const))
      (fun θ ↦ hbnd θ x))

/-- Lower bound `1 ≤ liBarronRatioMoment μ P ϕ` for any probability measure `μ`. -/
theorem one_le_liBarronRatioMoment {μ : Measure E} [IsProbabilityMeasure μ]
    {P : Measure Θ} [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ} {a b : ℝ}
    (ha : 0 < a) (hϕ : Measurable (Function.uncurry ϕ))
    (hbnd : ∀ θ x, a ≤ ϕ θ x ∧ ϕ θ x ≤ b) : 1 ≤ liBarronRatioMoment μ P ϕ := by
  rw [liBarronRatioMoment_def]
  refine (by simp : (1 : ℝ) = ∫ _ : E, (1 : ℝ) ∂μ).trans_le
    (integral_mono (integrable_const 1) (integrable_liBarronRatio_of_bounded ha hϕ hbnd) fun x ↦ ?_)
  have hm : Measurable (fun θ ↦ ϕ θ x) := hϕ.comp (measurable_id.prodMk measurable_const)
  have h1 := integrable_of_nonneg_le (μ := P) hm (fun θ ↦ ha.le.trans (hbnd θ x).1)
    (fun θ ↦ (hbnd θ x).2)
  exact one_le_liBarronRatio h1 (integrable_of_nonneg_le (μ := P) (hm.pow_const 2)
    (fun _ ↦ sq_nonneg _) (fun θ ↦ pow_le_pow_left₀ (ha.le.trans (hbnd θ x).1) (hbnd θ x).2 2))
    (ha.trans_le (contMixtureDensity_mem_bounds h1 (fun θ ↦ hbnd θ x)).1).ne'

/-- Upper bound `liBarronRatioMoment μ P ϕ ≤ b / a` for any probability measure `μ`. -/
theorem liBarronRatioMoment_le_div {μ : Measure E} [IsProbabilityMeasure μ]
    {P : Measure Θ} [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ} {a b : ℝ}
    (ha : 0 < a) (hϕ : Measurable (Function.uncurry ϕ))
    (hbnd : ∀ θ x, a ≤ ϕ θ x ∧ ϕ θ x ≤ b) : liBarronRatioMoment μ P ϕ ≤ b / a := by
  rw [liBarronRatioMoment_def]
  exact (integral_mono (integrable_liBarronRatio_of_bounded ha hϕ hbnd) (integrable_const _)
    fun x ↦ liBarronRatio_le_div ha (hϕ.comp (measurable_id.prodMk measurable_const))
      (fun θ ↦ hbnd θ x)).trans_eq (by simp)

private lemma liBarron_q0_neg {w : ℝ} (hw : 0 < w) :
    2 * Real.log (1 + w) - w * (2 + w) / (1 + w) < 0 := by
  let q0 : ℝ → ℝ := fun t ↦ 2 * Real.log (1 + t) - t * (2 + t) / (1 + t)
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt q0 (-t ^ 2 / (1 + t) ^ 2) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith [mem_Ici.mp ht]
    have h1 : HasDerivAt (fun x ↦ 2 * Real.log (1 + x)) (2 * (1 / (1 + t))) t :=
      (((hasDerivAt_id t).const_add 1).log h1t).const_mul 2
    have h2 : HasDerivAt (fun x ↦ x * (2 + x) / (1 + x))
        (((1 * (2 + t) + t * 1) * (1 + t) - t * (2 + t) * 1) / (1 + t) ^ 2) t :=
      ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 2)).div
        ((hasDerivAt_id t).const_add 1) h1t
    convert h1.sub h2 using 1; field_simp [h1t]; ring
  simpa [q0] using (strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      have ht0 : 0 < t := mem_Ioi.mp (by rwa [interior_Ici] at ht)
      rw [(hd t ht0.le).deriv]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos ht0))
        (sq_pos_of_pos (by linarith))) (mem_Ici.mpr le_rfl) hw.le hw

private lemma liBarron_q1_pos {w : ℝ} (hw : 0 < w) :
    0 < 2 * Real.log (1 + w) - (2 * w + 3 * w ^ 2) / (1 + w) ^ 2 := by
  let q1 : ℝ → ℝ := fun t ↦ 2 * Real.log (1 + t) - (2 * t + 3 * t ^ 2) / (1 + t) ^ 2
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt q1 (2 * t ^ 2 / (1 + t) ^ 3) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith [mem_Ici.mp ht]
    have h1 : HasDerivAt (fun x ↦ 2 * Real.log (1 + x)) (2 * (1 / (1 + t))) t :=
      (((hasDerivAt_id t).const_add 1).log h1t).const_mul 2
    have h2 : HasDerivAt (fun x ↦ 2 * x + 3 * x ^ 2) (2 * 1 + 3 * (2 * t ^ 1)) t :=
      ((hasDerivAt_id t).const_mul 2).add ((hasDerivAt_pow 2 t).const_mul 3)
    have h3 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + t) ^ 1 * 1) t :=
      ((hasDerivAt_id t).const_add 1).fun_pow 2
    convert h1.sub (h2.div h3 (pow_ne_zero 2 h1t)) using 1; field_simp [h1t]; ring
  simpa [q1] using (strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      have ht0 : 0 < t := mem_Ioi.mp (by rwa [interior_Ici] at ht)
      rw [(hd t ht0.le).deriv]; exact div_pos (by positivity) (pow_pos (by linarith) 3))
    (mem_Ici.mpr le_rfl) hw.le hw

/-- **Two-point quadratic majorant for `-log(1 + w z)`**: for every `w > 0` and `z ≥ 0`,
`-log(1 + w z) ≤ -log(1 + w) - (w / (1 + w)) (z - 1) + (log(1 + w) - w / (1 + w)) (z - 1)^2`. -/
theorem neg_log_le_quadratic_majorant {w z : ℝ} (hw : 0 < w) (hz : 0 ≤ z) :
    -Real.log (1 + w * z) ≤
      -Real.log (1 + w) - (w / (1 + w)) * (z - 1) +
        (Real.log (1 + w) - w / (1 + w)) * (z - 1) ^ 2 := by
  set A := Real.log (1 + w) - w / (1 + w)
  have h1w : 0 < 1 + w := by linarith
  have hq0 : 2 * A - w ^ 2 / (1 + w) < 0 := by
    have : 2 * A - w ^ 2 / (1 + w) = 2 * Real.log (1 + w) - w * (2 + w) / (1 + w) := by
      dsimp [A]; field_simp [h1w.ne']; ring
    linarith [liBarron_q0_neg hw]
  have hq1 : 0 < 2 * A - w ^ 2 / (1 + w) ^ 2 := by
    have : 2 * A - w ^ 2 / (1 + w) ^ 2 =
        2 * Real.log (1 + w) - (2 * w + 3 * w ^ 2) / (1 + w) ^ 2 := by
      dsimp [A]; field_simp [h1w.ne']; ring
    linarith [liBarron_q1_pos hw]
  have hApos : 0 < A := by linarith [show 0 < w ^ 2 / (1 + w) ^ 2 by positivity]
  set z0 := (w ^ 2 / (2 * A * (1 + w)) - 1) / w
  have hwz0 : w * z0 = w ^ 2 / (2 * A * (1 + w)) - 1 := by dsimp [z0]; field_simp [hw.ne']
  have hz0_pos : 0 < z0 := div_pos (sub_pos.mpr ((one_lt_div (by positivity)).mpr
    (by linarith [(lt_div_iff₀ h1w).mp (sub_lt_zero.mp hq0)]))) hw
  have hz0_lt1 : z0 < 1 := by
    rw [show z0 = (w ^ 2 / (2 * A * (1 + w)) - 1) / w from rfl, div_lt_one hw, sub_lt_iff_lt_add,
      div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (sq_pos_of_pos h1w)).mp (sub_pos.mp hq1)]
  let H : ℝ → ℝ := fun x ↦
    Real.log (1 + w * x) - Real.log (1 + w) - (w / (1 + w)) * (x - 1) + A * (x - 1) ^ 2
  have hHd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt H ((x - 1) * (2 * A - w ^ 2 / ((1 + w) * (1 + w * x)))) x := fun x hx ↦ by
    have h1wx : 0 < 1 + w * x := by nlinarith [mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t ↦ Real.log (1 + w * t)) (w / (1 + w * x)) x :=
      (by simpa using ((hasDerivAt_id x).const_mul w).const_add 1 :
        HasDerivAt (fun t ↦ 1 + w * t) w x).log h1wx.ne'
    have h2 : HasDerivAt (fun t ↦ (w / (1 + w)) * (t - 1)) (w / (1 + w)) x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul (w / (1 + w))
    have htot := ((h1.sub_const (Real.log (1 + w))).fun_sub h2).fun_add
      ((((hasDerivAt_id x).sub_const 1).fun_pow 2).const_mul A)
    exact (show w / (1 + w * x) - w / (1 + w) + A * (2 * (x - 1) ^ 1 * 1) =
        (x - 1) * (2 * A - w ^ 2 / ((1 + w) * (1 + w * x))) by
      have := h1w.ne'; have := h1wx.ne'; field_simp; ring) ▸ htot
  have hcw : ∀ {s : Set ℝ}, s ⊆ Ici 0 → ContinuousOn H s := fun hs x hx ↦
    (hHd x (hs hx)).continuousAt.continuousWithinAt
  have hdw : ∀ {s : Set ℝ}, s ⊆ Ici 0 → DifferentiableOn ℝ H (interior s) := fun hs x hx ↦
    (hHd x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt
  have hq_le : ∀ x ∈ Icc 0 z0, 2 * A - w ^ 2 / ((1 + w) * (1 + w * x)) ≤ 0 := fun x hx ↦ by
    have h1wx : 0 < 1 + w * x := by nlinarith [hx.1]
    have hm := mul_le_mul_of_nonneg_left (show 1 + w * x ≤ w ^ 2 / (2 * A * (1 + w)) by
      nlinarith [hx.2, hwz0]) (show 0 ≤ 2 * A * (1 + w) by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at hm
    rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith
  have hq_ge : ∀ x ∈ Ici z0, 0 ≤ 2 * A - w ^ 2 / ((1 + w) * (1 + w * x)) := fun x hx ↦ by
    have h1wx : 0 < 1 + w * x := by nlinarith [hz0_pos.le.trans hx]
    have hm := mul_le_mul_of_nonneg_left (show w ^ 2 / (2 * A * (1 + w)) ≤ 1 + w * x by
      nlinarith [mem_Ici.mp hx, hwz0]) (show 0 ≤ 2 * A * (1 + w) by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at hm
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
  have hH_nonneg : 0 ≤ H z := by
    rcases le_total z z0 with hzz0 | hz0z
    · rw [← (by dsimp [H, A]; simp : H 0 = 0)]
      exact (monotoneOn_of_deriv_nonneg (convex_Icc 0 z0) (hcw fun _ hx ↦ hx.1)
        (hdw fun _ hx ↦ hx.1) fun x hx ↦ by
          have hx' := interior_subset hx; rw [(hHd x hx'.1).deriv]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx'.2]) (hq_le x hx'))
        ⟨le_rfl, hz0_pos.le⟩ ⟨hz, hzz0⟩ hz
    · rw [← (by dsimp [H]; simp : H 1 = 0)]
      rcases le_total z 1 with hz1 | h1z
      · exact (antitoneOn_of_deriv_nonpos (convex_Icc z0 1)
          (hcw fun _ hx ↦ hz0_pos.le.trans hx.1) (hdw fun _ hx ↦ hz0_pos.le.trans hx.1)
          fun x hx ↦ by
            have hx' := interior_subset hx; rw [(hHd x (hz0_pos.le.trans hx'.1)).deriv]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx'.2]) (hq_ge x hx'.1))
          ⟨hz0z, hz1⟩ ⟨hz0_lt1.le, le_rfl⟩ hz1
      · exact (monotoneOn_of_deriv_nonneg (convex_Ici 1) (hcw fun _ hx ↦ zero_le_one.trans hx)
          (hdw fun _ hx ↦ zero_le_one.trans hx) fun x hx ↦ by
            have hx' := interior_subset hx; rw [(hHd x (zero_le_one.trans hx')).deriv]
            exact mul_nonneg (by linarith [mem_Ici.mp hx']) (hq_ge x (hz0_lt1.le.trans hx')))
          (mem_Ici.mpr le_rfl) h1z h1z
  dsimp [H, A] at hH_nonneg; linarith

private lemma one_le_log_three_add_half : (1 : ℝ) ≤ Real.log 3 + 1 / 2 := by
  have hexp : Real.exp (1 / 2) < 3 :=
    (Real.exp_lt_exp.mpr (by norm_num : (1 / 2 : ℝ) < 1)).trans (by linarith [Real.exp_one_lt_d9])
  linarith [show (1 / 2 : ℝ) < Real.log 3 by
    rw [← Real.log_exp (1 / 2)]; exact Real.log_lt_log (Real.exp_pos _) hexp]

private lemma liBarron_two_point_scalar_bound {α M r c : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 2 / 3) (hM : 0 ≤ M) (hr : Real.exp (-M) ≤ r) (hc : 1 ≤ c) :
    (1 - α) * Real.log r - (1 - 1 / c) * Real.log ((1 - α) * r) -
        (1 / c) * Real.log ((1 - α) * r + α * c) ≤
      (Real.log 3 + 1 / 2 + M) * α ^ 2 * c := by
  have h1α : 0 < 1 - α := by linarith
  have hrpos : 0 < r := (Real.exp_pos (-M)).trans_le hr
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  rw [show (1 - α) * Real.log r - (1 - 1 / c) * Real.log ((1 - α) * r) -
      (1 / c) * Real.log ((1 - α) * r + α * c) =
      (1 / c - α) * Real.log r - (1 - 1 / c) * Real.log (1 - α) -
        (1 / c) * Real.log ((1 - α) * r + α * c) by rw [Real.log_mul h1α.ne' hrpos.ne']; ring]
  by_cases hac : α * c < 1
  · set rstar := (1 - α * c) / (1 - α)
    have hrstar_pos : 0 < rstar := div_pos (by linarith) h1α
    have hcc := strictConcaveOn_log_Ioi.concaveOn.2
      (mem_Ioi.mpr (div_pos hrpos hrstar_pos)) (mem_Ioi.mpr zero_lt_one)
      (show 0 ≤ 1 - α * c by linarith) (by positivity : 0 ≤ α * c) (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, show
      (1 - α * c) * (r / rstar) + α * c * 1 = (1 - α) * r + α * c by
        dsimp [rstar]; field_simp [h1α.ne', (show 1 - α * c ≠ 0 by linarith)]] at hcc
    have hdiv_conc : (1 / c - α) * (Real.log r - Real.log rstar) ≤
        (1 / c) * Real.log ((1 - α) * r + α * c) := by
      rw [← Real.log_div hrpos.ne' hrstar_pos.ne']
      have h := div_le_div_of_nonneg_right hcc hcpos.le
      linarith [show (1 - α * c) * Real.log (r / rstar) / c =
          (1 / c - α) * Real.log (r / rstar) by field_simp [hcpos.ne'],
        show Real.log ((1 - α) * r + α * c) / c = (1 / c) * Real.log ((1 - α) * r + α * c) by ring]
    have halg : (1 / c - α) * Real.log rstar - (1 - 1 / c) * Real.log (1 - α) =
        (1 / c) * ((1 - α * c) * Real.log (1 - α * c) + α * c) -
          ((1 - α) * Real.log (1 - α) + α) := by
      rw [show Real.log rstar = Real.log (1 - α * c) - Real.log (1 - α) from
        Real.log_div (by linarith) h1α.ne']; field_simp [hcpos.ne']; ring
    have h1a : (1 - α * c) * Real.log (1 - α * c) + α * c ≤ (α * c) ^ 2 := by
      nlinarith [Real.log_le_sub_one_of_pos (show 0 < 1 - α * c by linarith),
        show 0 ≤ 1 - α * c by linarith]
    have h1 : (1 / c) * ((1 - α * c) * Real.log (1 - α * c) + α * c) ≤ α ^ 2 * c :=
      (mul_le_mul_of_nonneg_left h1a (by positivity)).trans_eq (by field_simp [hcpos.ne'])
    have h2 : 0 ≤ (1 - α) * Real.log (1 - α) + α := by
      have hm := mul_le_mul_of_nonneg_left (Real.log_inv (1 - α) ▸
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1α)) h1α.le
      rw [mul_sub, mul_inv_cancel₀ h1α.ne', mul_one] at hm; linarith
    nlinarith [one_le_log_three_add_half, show 0 ≤ α ^ 2 * c by positivity]
  · push Not at hac
    have hlog_r : -M ≤ Real.log r := by
      rw [← Real.log_exp (-M)]; exact Real.log_le_log (Real.exp_pos _) hr
    have h1ca : 1 / c - α ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hcpos).mpr (by linarith))
    have hterm1 : (1 / c - α) * Real.log r ≤ M * α ^ 2 * c := by
      nlinarith [show α - 1 / c ≤ α ^ 2 * c by nlinarith [show 0 < 1 / c by positivity]]
    have hterm3 : 0 ≤ (1 / c) * Real.log ((1 - α) * r + α * c) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
    have hlog_nn : 0 ≤ -Real.log (1 - α) := neg_nonneg.mpr (Real.log_nonpos h1α.le (by linarith))
    have hterm2 : -(1 - 1 / c) * Real.log (1 - α) ≤ (Real.log 3 + 1 / 2) * α ^ 2 * c := by
      rcases le_total α (1 / 2) with hα_half | hα_half
      · have hlog_neg : -Real.log (1 - α) ≤ α / (1 - α) := by
          have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1α); rw [Real.log_inv] at h
          linarith [show (1 - α)⁻¹ - 1 = α / (1 - α) by field_simp [h1α.ne']; ring]
        have hcoeff : 1 - 1 / c ≤ (1 - α) * (α * c) := by
          have hd : (1 - α) * (α * c) - (1 - 1 / c) =
              (α * c - 1) * ((1 - α) * (α * c) - α) / (α * c) := by
            field_simp [hα0.ne', hcpos.ne']; ring
          linarith [show 0 ≤ (α * c - 1) * ((1 - α) * (α * c) - α) / (α * c) from
            div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)]
        have hp : -(1 - 1 / c) * Real.log (1 - α) ≤ α ^ 2 * c :=
          (by ring : -(1 - 1 / c) * Real.log (1 - α) = (1 - 1 / c) * (-Real.log (1 - α))).trans_le
            ((mul_le_mul hcoeff hlog_neg hlog_nn (by positivity)).trans_eq
              (by field_simp [h1α.ne']))
        nlinarith [one_le_log_three_add_half, show 0 ≤ α ^ 2 * c by positivity]
      · have h1c_le : 1 - 1 / c ≤ α ^ 2 * c := by
          have : c / 4 - (1 - 1 / c) = (c - 2) ^ 2 / (4 * c) := by field_simp [hcpos.ne']; ring
          nlinarith [show 0 ≤ (c - 2) ^ 2 / (4 * c) by positivity]
        have hlog3 : -Real.log (1 - α) ≤ Real.log 3 := by
          have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 3) (by linarith : 1 / 3 ≤ 1 - α)
          rw [one_div, Real.log_inv] at h; linarith
        exact ((by ring : -(1 - 1 / c) * Real.log (1 - α) =
          (1 - 1 / c) * (-Real.log (1 - α))).trans_le
            (mul_le_mul h1c_le hlog3 hlog_nn (by positivity))).trans
            (by nlinarith [show 0 ≤ α ^ 2 * c by positivity])
    linarith

/-- **One-step Li–Barron expectation inequality**: for any probability space `(Θ, P)`,
step size `α ∈ [0, 2/3]`, `M ≥ 0`, `r ≥ exp (-M)`, and nonnegative random variable `Y` with
`Y, Y^2 ∈ L¹(P)` and `∫ Y ∂P = 1`,
`(1 - α) log r - ∫ log ((1 - α) r + α Y) ∂P ≤ (log 3 + 1/2 + M) α^2 ∫ Y^2 ∂P`. -/
theorem liBarron_one_step_expectation_bound {P : Measure Θ} [IsProbabilityMeasure P]
    {α M r : ℝ} {Y : Θ → ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 2 / 3) (hM : 0 ≤ M)
    (hr : Real.exp (-M) ≤ r) (hY0 : ∀ θ, 0 ≤ Y θ)
    (hY1 : Integrable Y P) (hY2 : Integrable (fun θ ↦ Y θ ^ 2) P) (hmean : ∫ θ, Y θ ∂P = 1) :
    (1 - α) * Real.log r - ∫ θ, Real.log ((1 - α) * r + α * Y θ) ∂P ≤
      (Real.log 3 + 1 / 2 + M) * α ^ 2 * ∫ θ, Y θ ^ 2 ∂P := by
  rcases hα0.eq_or_lt with rfl | hαpos; · simp
  set c := ∫ θ, Y θ ^ 2 ∂P
  have hc : 1 ≤ c := by have := sq_integral_le_integral_sq hY1 hY2; rwa [hmean, one_pow] at this
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  set u := (1 - α) * r
  have hupos : 0 < u := mul_pos (by linarith) ((Real.exp_pos (-M)).trans_le hr)
  set w := α * c / u
  have hwpos : 0 < w := div_pos (mul_pos hαpos hcpos) hupos
  set A := Real.log (1 + w) - w / (1 + w)
  have hlog_int : Integrable (fun θ ↦ Real.log (u + α * Y θ)) P :=
    ((integrable_const (|Real.log u| + u)).add (hY1.const_mul α)).mono'
      (Real.measurable_log.comp_aemeasurable
        ((aemeasurable_const (b := u)).add (hY1.aemeasurable.const_mul α))).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]
        have hpos : 0 < u + α * Y θ := by nlinarith [hY0 θ]
        exact ⟨by nlinarith [Real.log_le_log hupos (show u ≤ u + α * Y θ by nlinarith [hY0 θ]),
            neg_abs_le (Real.log u), hY0 θ],
          by linarith [Real.log_le_sub_one_of_pos hpos, abs_nonneg (Real.log u)]⟩)
  have hYc_int : Integrable (fun θ ↦ Y θ - c) P := hY1.sub (integrable_const c)
  have hYc2_int : Integrable (fun θ ↦ (Y θ - c) ^ 2) P := by
    rw [show (fun θ ↦ (Y θ - c) ^ 2) = fun θ ↦ (Y θ ^ 2 - 2 * c * Y θ) + c ^ 2 from
      funext fun _ ↦ by ring]
    exact (hY2.sub (hY1.const_mul (2 * c))).add (integrable_const (c ^ 2))
  let Q : Θ → ℝ := fun θ ↦
    (-Real.log (u + α * c) - (α / (u + α * c)) * (Y θ - c)) + (A / c ^ 2) * (Y θ - c) ^ 2
  have hQ_sub : Integrable (fun θ ↦ -Real.log (u + α * c) - (α / (u + α * c)) * (Y θ - c)) P :=
    (integrable_const _).sub (hYc_int.const_mul _)
  have h1w : u + α * c = u * (1 + w) := by dsimp [w]; field_simp [hupos.ne']
  have hpt : ∀ θ, -Real.log (u + α * Y θ) ≤ Q θ := fun θ ↦ by
    have hmaj := neg_log_le_quadratic_majorant hwpos (div_nonneg (hY0 θ) hcpos.le)
    have hpos1 : 0 < 1 + w * (Y θ / c) := by have := hY0 θ; positivity
    have hlog1 : Real.log (u + α * Y θ) = Real.log u + Real.log (1 + w * (Y θ / c)) := by
      rw [show u + α * Y θ = u * (1 + w * (Y θ / c)) by
        dsimp [w]; field_simp [hupos.ne', hcpos.ne'], Real.log_mul hupos.ne' hpos1.ne']
    have hlog2 : Real.log (u + α * c) = Real.log u + Real.log (1 + w) := by
      rw [h1w, Real.log_mul hupos.ne' (by positivity)]
    have hc1 : (w / (1 + w)) * (Y θ / c - 1) = (α / (u + α * c)) * (Y θ - c) := by
      rw [h1w]; dsimp [w]; field_simp [hupos.ne', hcpos.ne', (show 1 + α * c / u ≠ 0 by positivity)]
    have hc2 : A * (Y θ / c - 1) ^ 2 = (A / c ^ 2) * (Y θ - c) ^ 2 := by field_simp [hcpos.ne']
    dsimp [Q]; linarith
  have hQ_mean : ∫ θ, Q θ ∂P = -(1 - 1 / c) * Real.log u - (1 / c) * Real.log (u + α * c) := by
    have hlin_int : ∫ θ, (Y θ - c) ∂P = 1 - c := by
      rw [integral_sub hY1 (integrable_const c), hmean, integral_const, probReal_univ, one_smul]
    have hsq_int : ∫ θ, (Y θ - c) ^ 2 ∂P = c * (c - 1) := by
      have hsub : Integrable (fun θ ↦ Y θ ^ 2 - 2 * c * Y θ) P := hY2.sub (hY1.const_mul (2 * c))
      rw [show (fun θ ↦ (Y θ - c) ^ 2) = fun θ ↦ (Y θ ^ 2 - 2 * c * Y θ) + c ^ 2 from
          funext fun _ ↦ by ring,
        integral_add hsub (integrable_const (c ^ 2)), integral_sub hY2 (hY1.const_mul (2 * c)),
        integral_const_mul, integral_const, probReal_univ, one_smul, hmean]; dsimp [c]; ring
    dsimp [Q]
    rw [integral_add hQ_sub (hYc2_int.const_mul _),
      integral_sub (integrable_const _) (hYc_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      hlin_int, hsq_int, show A = Real.log (u + α * c) - Real.log u - α * c / (u + α * c) by
        have hlog1w : Real.log (1 + w) = Real.log (u + α * c) - Real.log u := by
          rw [h1w, Real.log_mul hupos.ne' (by positivity)]; ring
        dsimp [A]; rw [hlog1w, h1w]; dsimp [w]
        field_simp [hupos.ne', (show u + α * c ≠ 0 by positivity),
          (show 1 + α * c / u ≠ 0 by positivity)]]
    field_simp [hcpos.ne', (show u + α * c ≠ 0 by positivity)]; ring
  have hint_le : -∫ θ, Real.log (u + α * Y θ) ∂P ≤
      -(1 - 1 / c) * Real.log u - (1 / c) * Real.log (u + α * c) := by
    rw [← integral_neg, ← hQ_mean]
    exact integral_mono hlog_int.neg (hQ_sub.add (hYc2_int.const_mul _)) hpt
  linarith [liBarron_two_point_scalar_bound hαpos hα hM hr hc]

end LiBarronOneStep

section GreedyApproximation

/-- **Algebraic telescoping for Li–Barron recurrences**. -/
theorem liBarron_telescoping {δ ε : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h1 : δ 1 ≤ 2 * C)
    (hstep : ∀ j : ℕ, 2 ≤ j →
      δ j ≤ ((j - 1 : ℝ) / (j + 1 : ℝ)) * δ (j - 1) + C * (2 / ((j : ℝ) + 1)) ^ 2 + ε j) :
    ∀ k : ℕ, 1 ≤ k → δ k ≤ 4 * C / k +
      (∑ j ∈ Finset.Icc 2 k, (j : ℝ) * (j + 1) * ε j) / ((k : ℝ) * (k + 1)) := by
  have hmain : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) * (k + 1) * δ k ≤ 4 * C * k + ∑ j ∈ Finset.Icc 2 k, (j : ℝ) * (j + 1) * ε j := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      simp only [Nat.cast_one, show Finset.Icc 2 1 = ∅ from rfl, Finset.sum_empty, add_zero]
      linarith
    | succ m hm ih =>
      have hm2 : 2 ≤ m + 1 := by omega
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (hstep (m + 1) hm2) (mul_pos hm1_pos hm2_pos).le
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, Nat.add_sub_cancel] at hmul
      have ht1 : ((m : ℝ) + 1) * ((m : ℝ) + 2) *
          ((((m : ℝ) + 1 - 1) / ((m : ℝ) + 1 + 1)) * δ m) = (m : ℝ) * (m + 1) * δ m := by
        field_simp [hm2_pos.ne']; ring
      have ht2 : ((m : ℝ) + 1) * ((m : ℝ) + 2) * (C * (2 / ((m : ℝ) + 1 + 1)) ^ 2) ≤ 4 * C := by
        rw [show ((m : ℝ) + 1) * ((m : ℝ) + 2) * (C * (2 / ((m : ℝ) + 1 + 1)) ^ 2) =
            4 * C * (((m : ℝ) + 1) / ((m : ℝ) + 2)) by field_simp [hm2_pos.ne']; ring]
        nlinarith [(div_le_one hm2_pos).mpr (show (m : ℝ) + 1 ≤ (m : ℝ) + 2 by linarith)]
      rw [hcast, Finset.sum_Icc_succ_top hm2]; push_cast; nlinarith
  intro k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiv := div_le_div_of_nonneg_right (hmain k hk) (mul_pos hk_pos hk1_pos).le
  rw [mul_div_cancel_left₀ _ (mul_pos hk_pos hk1_pos).ne', add_div] at hdiv
  have h4C : 4 * C * k / ((k : ℝ) * (k + 1)) ≤ 4 * C / k := by
    rw [show 4 * C * (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = 4 * C / ((k : ℝ) + 1) by
      field_simp [hk_pos.ne', hk1_pos.ne']]
    exact div_le_div_of_nonneg_left (by positivity) hk_pos (by linarith)
  linarith

/-- Any greedy sequence initialized in `H` and updated by convex combinations with members of `H`
using weights `α_j = 2 / (j + 1)` lies in `kMixtureDensities H k` for every `k ≥ 1`. -/
theorem greedy_mem_kMixtureDensities {E : Type*} {H : Set (E → ℝ)} {g : ℕ → E → ℝ}
    (hg1 : g 1 ∈ H)
    (hstep : ∀ j : ℕ, 2 ≤ j → ∃ h ∈ H,
      ∀ x, g j x = (1 - 2 / ((j : ℝ) + 1)) * g (j - 1) x + (2 / ((j : ℝ) + 1)) * h x) :
    ∀ k : ℕ, 1 ≤ k → g k ∈ ProbabilityTheory.kMixtureDensities H k := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => rw [ProbabilityTheory.kMixtureDensities_one]; exact hg1
  | succ m hm ih =>
    obtain ⟨h, hh, hgj⟩ := hstep (m + 1) (by omega)
    have hα0 : 0 ≤ 1 - 2 / (((m + 1 : ℕ) : ℝ) + 1) :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by push_cast; linarith))
    have hα_pos : 0 ≤ 2 / (((m + 1 : ℕ) : ℝ) + 1) := by positivity
    rw [show g (m + 1) =
        ProbabilityTheory.binaryMixtureDensity (1 - 2 / (((m + 1 : ℕ) : ℝ) + 1)) (g m) h by
      ext x; rw [ProbabilityTheory.binaryMixtureDensity_apply, hgj x, Nat.add_sub_cancel]; ring]
    exact ProbabilityTheory.binaryMixtureDensity_mem_kMixtureDensities_succ hα0 (by linarith) ih hh

variable {E Θ : Type*} [MeasurableSpace E] [MeasurableSpace Θ]

private lemma greedy_bounds_and_measurable {a b : ℝ} {g : ℕ → E → ℝ}
    (hg1_m : Measurable (g 1)) (hg1_b : ∀ x, a ≤ g 1 x ∧ g 1 x ≤ b)
    (hstep : ∀ j : ℕ, 2 ≤ j → ∃ h : E → ℝ, Measurable h ∧ (∀ x, a ≤ h x ∧ h x ≤ b) ∧
      ∀ x, g j x = (1 - 2 / ((j : ℝ) + 1)) * g (j - 1) x + (2 / ((j : ℝ) + 1)) * h x) :
    ∀ k : ℕ, 1 ≤ k → Measurable (g k) ∧ ∀ x, a ≤ g k x ∧ g k x ≤ b := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => exact ⟨hg1_m, hg1_b⟩
  | succ m hm ih =>
    obtain ⟨h, hm_h, hb_h, hgj⟩ := hstep (m + 1) (by omega)
    have hα0 : 0 ≤ 2 / (((m + 1 : ℕ) : ℝ) + 1) := by positivity
    have h1α : 0 ≤ 1 - 2 / (((m + 1 : ℕ) : ℝ) + 1) :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by push_cast; linarith))
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [show g (m + 1) = fun x ↦
          (1 - 2 / (((m + 1 : ℕ) : ℝ) + 1)) * g m x + (2 / (((m + 1 : ℕ) : ℝ) + 1)) * h x from
        funext fun x ↦ by simpa [Nat.add_sub_cancel] using hgj x]
      exact (ih.1.const_mul _).add (hm_h.const_mul _)
    · rw [hgj x, Nat.add_sub_cancel]
      exact ⟨by nlinarith [(ih.2 x).1, (hb_h x).1], by nlinarith [(ih.2 x).2, (hb_h x).2]⟩

/-- **General-measure Li–Barron greedy log-likelihood approximation theorem** (with per-step
suboptimality tolerances `ε j`). -/
theorem liBarron_greedy_logLikelihood_bound {μ : Measure E} [IsProbabilityMeasure μ]
    {P : Measure Θ} [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hϕ : Measurable (Function.uncurry ϕ))
    (hϕ_bnd : ∀ θ x, a ≤ ϕ θ x ∧ ϕ θ x ≤ b) {g : ℕ → E → ℝ} {ε : ℕ → ℝ}
    (hg1_m : Measurable (g 1)) (hg1_b : ∀ x, a ≤ g 1 x ∧ g 1 x ≤ b)
    (hstep : ∀ j : ℕ, 2 ≤ j → ∃ h : E → ℝ, Measurable h ∧ (∀ x, a ≤ h x ∧ h x ≤ b) ∧
      ∀ x, g j x = (1 - 2 / ((j : ℝ) + 1)) * g (j - 1) x + (2 / ((j : ℝ) + 1)) * h x)
    (hgreedy : ∀ j : ℕ, 2 ≤ j → ∀ θ : Θ,
      ∫ x, Real.log ((1 - 2 / ((j : ℝ) + 1)) * g (j - 1) x +
          (2 / ((j : ℝ) + 1)) * ϕ θ x) ∂μ ≤ ∫ x, Real.log (g j x) ∂μ + ε j) :
    ∀ k : ℕ, 1 ≤ k → ∫ x, Real.log (contMixtureDensity P ϕ x / g k x) ∂μ ≤
      (liBarronGamma + 4 * Real.log (b / a)) * liBarronRatioMoment μ P ϕ / k +
        (∑ j ∈ Finset.Icc 2 k, (j : ℝ) * (j + 1) * ε j) / ((k : ℝ) * (k + 1)) := by
  have hg_props := greedy_bounds_and_measurable hg1_m hg1_b hstep
  set gP := contMixtureDensity P ϕ
  have hgP_m : Measurable gP := (hϕ.stronglyMeasurable.integral_prod_left).measurable
  have hslice_m : ∀ x, Measurable (fun θ ↦ ϕ θ x) := fun x ↦
    hϕ.comp (measurable_id.prodMk measurable_const)
  have hgP_b : ∀ x, a ≤ gP x ∧ gP x ≤ b := fun x ↦ contMixtureDensity_mem_bounds
    (integrable_of_nonneg_le (hslice_m x) (fun θ ↦ ha.le.trans (hϕ_bnd θ x).1)
      (fun θ ↦ (hϕ_bnd θ x).2)) (fun θ ↦ hϕ_bnd θ x)
  set M := Real.log (b / a)
  have hM : 0 ≤ M := Real.log_nonneg ((one_le_div ha).mpr hab)
  set cμ := liBarronRatioMoment μ P ϕ
  have hcμ1 : 1 ≤ cμ := one_le_liBarronRatioMoment ha hϕ hϕ_bnd
  set C := (Real.log 3 + 1 / 2 + M) * cμ
  have hC : 0 ≤ C :=
    mul_nonneg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]) (by linarith)
  let δ : ℕ → ℝ := fun j ↦ ∫ x, Real.log (gP x / g j x) ∂μ
  have hδ_eq : ∀ j : ℕ, 1 ≤ j → δ j = ∫ x, Real.log (gP x) ∂μ - ∫ x, Real.log (g j x) ∂μ := by
    intro j hj; dsimp [δ]
    rw [← integral_sub (integrable_log_of_bounds ha hgP_m hgP_b)
      (integrable_log_of_bounds ha (hg_props j hj).1 (hg_props j hj).2)]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      Real.log_div (ha.trans_le (hgP_b x).1).ne' (ha.trans_le ((hg_props j hj).2 x).1).ne')
  have hδ1 : δ 1 ≤ 2 * C := by
    have hle : δ 1 ≤ M := by
      dsimp [δ]
      have hint1 : Integrable (fun x ↦ Real.log (gP x / g 1 x)) μ := by
        rw [show (fun x ↦ Real.log (gP x / g 1 x)) = fun x ↦ Real.log (gP x) - Real.log (g 1 x) from
          funext fun x ↦ Real.log_div (ha.trans_le (hgP_b x).1).ne' (ha.trans_le (hg1_b x).1).ne']
        exact (integrable_log_of_bounds ha hgP_m hgP_b).sub
          (integrable_log_of_bounds ha hg1_m hg1_b)
      exact (integral_mono hint1 (integrable_const M) fun x ↦
        Real.log_le_log (div_pos (ha.trans_le (hgP_b x).1) (ha.trans_le (hg1_b x).1))
          (div_le_div₀ (ha.le.trans hab) (hgP_b x).2 ha (hg1_b x).1)).trans_eq (by simp)
    dsimp [C]; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hδstep : ∀ j : ℕ, 2 ≤ j →
      δ j ≤ ((j - 1 : ℝ) / (j + 1 : ℝ)) * δ (j - 1) + C * (2 / ((j : ℝ) + 1)) ^ 2 + ε j := by
    intro j hj; set α := 2 / ((j : ℝ) + 1); have hj1 : 1 ≤ j - 1 := by omega
    have hα0 : 0 ≤ α := by positivity
    have hα_le : α ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by exact_mod_cast (show 3 ≤ j + 1 by omega))
    have h1α_eq : 1 - α = ((j : ℝ) - 1) / ((j : ℝ) + 1) := by
      dsimp [α]; field_simp [(show (j : ℝ) + 1 ≠ 0 by positivity)]; ring
    let F : Θ × E → ℝ := fun p ↦ Real.log ((1 - α) * g (j - 1) p.2 + α * ϕ p.1 p.2)
    have hF_bnd : ∀ p : Θ × E, a ≤ (1 - α) * g (j - 1) p.2 + α * ϕ p.1 p.2 ∧
        (1 - α) * g (j - 1) p.2 + α * ϕ p.1 p.2 ≤ b := fun p ↦
      ⟨by nlinarith [((hg_props (j - 1) hj1).2 p.2).1, (hϕ_bnd p.1 p.2).1],
       by nlinarith [((hg_props (j - 1) hj1).2 p.2).2, (hϕ_bnd p.1 p.2).2]⟩
    have hF_int : Integrable F (P.prod μ) := integrable_log_of_bounds ha
      ((((hg_props (j - 1) hj1).1.comp measurable_snd).const_mul (1 - α)).add (hϕ.const_mul α))
      hF_bnd
    have hfub : ∫ x, (∫ θ, Real.log ((1 - α) * g (j - 1) x + α * ϕ θ x) ∂P) ∂μ ≤
        ∫ x, Real.log (g j x) ∂μ + ε j := by
      rw [← integral_integral_swap hF_int]
      exact (integral_mono hF_int.integral_prod_left (integrable_const _)
        (hgreedy j hj)).trans_eq (by simp)
    have hpt_x : ∀ x,
        Real.log (gP x) - ∫ θ, Real.log ((1 - α) * g (j - 1) x + α * ϕ θ x) ∂P ≤
          (1 - α) * (Real.log (gP x) - Real.log (g (j - 1) x)) +
            (Real.log 3 + 1 / 2 + M) * α ^ 2 * liBarronRatio P ϕ x := fun x ↦ by
      set r := g (j - 1) x / gP x; let Y : Θ → ℝ := fun θ ↦ ϕ θ x / gP x
      have hgPx : 0 < gP x := ha.trans_le (hgP_b x).1
      have hgx : 0 < g (j - 1) x := ha.trans_le ((hg_props (j - 1) hj1).2 x).1
      have hr_ge : Real.exp (-M) ≤ r := by
        rw [show M = Real.log (b / a) from rfl, Real.exp_neg,
          Real.exp_log (div_pos (ha.trans_le hab) ha), inv_div]
        exact div_le_div₀ hgx.le ((hg_props (j - 1) hj1).2 x).1 hgPx (hgP_b x).2
      have hϕ1 := integrable_of_nonneg_le (μ := P) (hslice_m x)
        (fun θ ↦ ha.le.trans (hϕ_bnd θ x).1) (fun θ ↦ (hϕ_bnd θ x).2)
      have hϕ2 := integrable_of_nonneg_le (μ := P) ((hslice_m x).pow_const 2) (fun _ ↦ sq_nonneg _)
        (fun θ ↦ pow_le_pow_left₀ (ha.le.trans (hϕ_bnd θ x).1) (hϕ_bnd θ x).2 2)
      have hY2 : Integrable (fun θ ↦ Y θ ^ 2) P := by
        rw [show (fun θ ↦ Y θ ^ 2) = fun θ ↦ ϕ θ x ^ 2 / gP x ^ 2 from funext fun _ ↦ div_pow _ _ 2]
        exact hϕ2.div_const _
      have hstep1 := liBarron_one_step_expectation_bound hα0 hα_le hM hr_ge
        (fun θ ↦ div_nonneg (ha.le.trans (hϕ_bnd θ x).1) hgPx.le) (hϕ1.div_const (gP x)) hY2
        (by change ∫ θ, ϕ θ x / gP x ∂P = 1; rw [integral_div]; exact div_self hgPx.ne')
      rw [show ∫ θ, Y θ ^ 2 ∂P = liBarronRatio P ϕ x by
        rw [show (fun θ ↦ Y θ ^ 2) = fun θ ↦ ϕ θ x ^ 2 / gP x ^ 2 from funext fun _ ↦ div_pow _ _ 2,
          integral_div, liBarronRatio_def]] at hstep1
      have harg_eq : ∀ θ, Real.log ((1 - α) * g (j - 1) x + α * ϕ θ x) =
          Real.log (gP x) + Real.log ((1 - α) * r + α * Y θ) := fun θ ↦ by
        have hp : 0 < (1 - α) * r + α * Y θ := by
          have : 0 < r := div_pos hgx hgPx; have : 0 < 1 - α := by linarith
          nlinarith [div_nonneg (ha.le.trans (hϕ_bnd θ x).1) hgPx.le]
        rw [show (1 - α) * g (j - 1) x + α * ϕ θ x = gP x * ((1 - α) * r + α * Y θ) by
          dsimp [r, Y]; field_simp [hgPx.ne'], Real.log_mul hgPx.ne' hp.ne']
      have hlog_eq : ∫ θ, Real.log ((1 - α) * g (j - 1) x + α * ϕ θ x) ∂P =
          Real.log (gP x) + ∫ θ, Real.log ((1 - α) * r + α * Y θ) ∂P := by
        have h1 := integrable_log_of_bounds (μ := P)
          (u := fun θ ↦ (1 - α) * g (j - 1) x + α * ϕ θ x) ha
          (measurable_const.add ((hslice_m x).const_mul α)) (fun θ ↦ hF_bnd (θ, x))
        have h2 : Integrable (fun θ ↦ Real.log ((1 - α) * r + α * Y θ)) P := by
          rw [show (fun θ ↦ Real.log ((1 - α) * r + α * Y θ)) =
              fun θ ↦ Real.log ((1 - α) * g (j - 1) x + α * ϕ θ x) - Real.log (gP x) from
            funext fun θ ↦ by linarith [harg_eq θ]]
          exact h1.sub (integrable_const _)
        simp_rw [harg_eq]
        rw [integral_add (integrable_const _) h2, integral_const, probReal_univ, one_smul]
      have hlin : (1 - α) * Real.log r =
          -(1 - α) * (Real.log (gP x) - Real.log (g (j - 1) x)) := by
        rw [Real.log_div hgx.ne' hgPx.ne']; ring
      linarith
    have hgP_li := integrable_log_of_bounds (μ := μ) ha hgP_m hgP_b
    have hgm_li := integrable_log_of_bounds (μ := μ) ha
      (hg_props (j - 1) hj1).1 (hg_props (j - 1) hj1).2
    have hF_right : Integrable (fun x ↦ ∫ θ, F (θ, x) ∂P) μ := hF_int.integral_prod_right
    have hr_i := integrable_liBarronRatio_of_bounded (μ := μ) (P := P) ha hϕ hϕ_bnd
    have hsub1 : Integrable (fun x ↦ Real.log (gP x) - Real.log (g (j - 1) x)) μ :=
      hgP_li.sub hgm_li
    have hint_pt : ∫ x, (Real.log (gP x) - ∫ θ, F (θ, x) ∂P) ∂μ ≤
        ∫ x, ((1 - α) * (Real.log (gP x) - Real.log (g (j - 1) x)) +
          (Real.log 3 + 1 / 2 + M) * α ^ 2 * liBarronRatio P ϕ x) ∂μ :=
      integral_mono (hgP_li.sub hF_right) ((hsub1.const_mul (1 - α)).add (hr_i.const_mul _)) hpt_x
    rw [integral_sub hgP_li hF_right, integral_add (hsub1.const_mul (1 - α))
      (hr_i.const_mul _), integral_const_mul, integral_sub hgP_li hgm_li,
      integral_const_mul] at hint_pt
    rw [hδ_eq j (by omega), hδ_eq (j - 1) hj1, ← h1α_eq]
    have hC_eq : (Real.log 3 + 1 / 2 + M) * α ^ 2 * ∫ x, liBarronRatio P ϕ x ∂μ = C * α ^ 2 := by
      dsimp [C, cμ, liBarronRatioMoment]; ring
    dsimp only [F] at hint_pt; linarith
  intro k hk
  have htel := liBarron_telescoping hC hδ1 hδstep k hk
  rwa [show 4 * C = (liBarronGamma + 4 * Real.log (b / a)) * cμ by
    dsimp [C, M]; rw [liBarronGamma_eq]; ring] at htel

/-- **Exact-greedy Li–Barron log-likelihood approximation theorem** (`ε = 0`). -/
theorem liBarron_greedy_logLikelihood_bound_exact {μ : Measure E} [IsProbabilityMeasure μ]
    {P : Measure Θ} [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hϕ : Measurable (Function.uncurry ϕ))
    (hϕ_bnd : ∀ θ x, a ≤ ϕ θ x ∧ ϕ θ x ≤ b) {g : ℕ → E → ℝ}
    (hg1_m : Measurable (g 1)) (hg1_b : ∀ x, a ≤ g 1 x ∧ g 1 x ≤ b)
    (hstep : ∀ j : ℕ, 2 ≤ j → ∃ h : E → ℝ, Measurable h ∧ (∀ x, a ≤ h x ∧ h x ≤ b) ∧
      ∀ x, g j x = (1 - 2 / ((j : ℝ) + 1)) * g (j - 1) x + (2 / ((j : ℝ) + 1)) * h x)
    (hgreedy : ∀ j : ℕ, 2 ≤ j → ∀ θ : Θ,
      ∫ x, Real.log ((1 - 2 / ((j : ℝ) + 1)) * g (j - 1) x +
          (2 / ((j : ℝ) + 1)) * ϕ θ x) ∂μ ≤ ∫ x, Real.log (g j x) ∂μ) :
    ∀ k : ℕ, 1 ≤ k → ∫ x, Real.log (contMixtureDensity P ϕ x / g k x) ∂μ ≤
      (liBarronGamma + 4 * Real.log (b / a)) * liBarronRatioMoment μ P ϕ / k := fun k hk ↦ by
  simpa using liBarron_greedy_logLikelihood_bound (ε := fun _ ↦ 0) ha hab hϕ hϕ_bnd hg1_m hg1_b
    hstep (fun j hj θ ↦ by simpa using hgreedy j hj θ) k hk

private lemma densityKLDiv_sub_eq_integral_log_div {ν : Measure E} {f g₁ g₂ : E → ℝ}
    {a b : ℝ} (ha : 0 < a) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f ν) (hflog : Integrable (fun x ↦ f x * Real.log (f x)) ν)
    (hg₁ : Measurable g₁) (hg₁_b : ∀ x, a ≤ g₁ x ∧ g₁ x ≤ b)
    (hg₂ : Measurable g₂) (hg₂_b : ∀ x, a ≤ g₂ x ∧ g₂ x ≤ b) :
    densityKLDiv ν f g₁ - densityKLDiv ν f g₂ = ∫ x, f x * Real.log (g₂ x / g₁ x) ∂ν := by
  have hsplit : ∀ {u : E → ℝ}, Measurable u → (∀ x, a ≤ u x ∧ u x ≤ b) →
      densityKLDiv ν f u = ∫ x, f x * Real.log (f x) ∂ν - ∫ x, f x * Real.log (u x) ∂ν := by
    intro u hu hub
    rw [densityKLDiv_def,
      ← integral_sub hflog (integrable_mul_log_of_bounds ha hf hf0 hf_int hu hub)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rcases (hf0 x).eq_or_lt with hfx | hfx; · simp [← hfx]
    rw [Real.log_div hfx.ne' (ha.trans_le (hub x).1).ne']; ring
  rw [hsplit hg₁ hg₁_b, hsplit hg₂ hg₂_b, sub_sub_sub_cancel_left,
    ← integral_sub (integrable_mul_log_of_bounds ha hf hf0 hf_int hg₂ hg₂_b)
      (integrable_mul_log_of_bounds ha hf hf0 hf_int hg₁ hg₁_b)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [Real.log_div (ha.trans_le (hg₂_b x).1).ne' (ha.trans_le (hg₁_b x).1).ne']; ring)

/-- **Population Li–Barron relative-entropy approximation theorem**. -/
theorem liBarron_population_klDiv_bound {ν : Measure E} {f : E → ℝ}
    {P : Measure Θ} [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f x))]
    (hflog : Integrable (fun x ↦ f x * Real.log (f x)) ν)
    (hϕ : Measurable (Function.uncurry ϕ)) (hϕ_bnd : ∀ θ x, a ≤ ϕ θ x ∧ ϕ θ x ≤ b)
    {g : ℕ → E → ℝ} (hg1_m : Measurable (g 1)) (hg1_b : ∀ x, a ≤ g 1 x ∧ g 1 x ≤ b)
    (hstep : ∀ j : ℕ, 2 ≤ j → ∃ h : E → ℝ, Measurable h ∧ (∀ x, a ≤ h x ∧ h x ≤ b) ∧
      ∀ x, g j x = (1 - 2 / ((j : ℝ) + 1)) * g (j - 1) x + (2 / ((j : ℝ) + 1)) * h x)
    (hgreedy : ∀ j : ℕ, 2 ≤ j → ∀ θ : Θ,
      ∫ x, Real.log ((1 - 2 / ((j : ℝ) + 1)) * g (j - 1) x +
          (2 / ((j : ℝ) + 1)) * ϕ θ x) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f x)) ≤
        ∫ x, Real.log (g j x) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f x))) :
    ∀ k : ℕ, 1 ≤ k →
      densityKLDiv ν f (g k) - densityKLDiv ν f (contMixtureDensity P ϕ) ≤
        (liBarronGamma + 4 * Real.log (b / a)) *
          liBarronRatioMoment (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) P ϕ / k := by
  intro k hk
  have hg_props := greedy_bounds_and_measurable hg1_m hg1_b hstep k hk
  have hgP_m : Measurable (contMixtureDensity P ϕ) :=
    (hϕ.stronglyMeasurable.integral_prod_left).measurable
  have hgP_b : ∀ x, a ≤ contMixtureDensity P ϕ x ∧ contMixtureDensity P ϕ x ≤ b := fun x ↦
    contMixtureDensity_mem_bounds (integrable_of_nonneg_le
      (hϕ.comp (measurable_id.prodMk measurable_const)) (fun θ ↦ ha.le.trans (hϕ_bnd θ x).1)
      (fun θ ↦ (hϕ_bnd θ x).2)) (fun θ ↦ hϕ_bnd θ x)
  rw [densityKLDiv_sub_eq_integral_log_div ha hf hf0
    (integrable_of_isProbabilityMeasure_withDensity (ν := ν) hf hf0)
    hflog hg_props.1 hg_props.2 hgP_m hgP_b,
    show ∫ x, f x * Real.log (contMixtureDensity P ϕ x / g k x) ∂ν =
      ∫ x, Real.log (contMixtureDensity P ϕ x / g k x)
        ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f x)) by
      rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hf0 x)])]
  exact liBarron_greedy_logLikelihood_bound_exact ha hab hϕ hϕ_bnd hg1_m hg1_b hstep hgreedy k hk

/-- **Empirical Li–Barron log-likelihood approximation theorem**: pointwise on any deterministic
sample `x : Fin N → E` (`0 < N`). -/
theorem liBarron_empirical_logLikelihood_bound {N : ℕ} [NeZero N] (x : Fin N → E)
    {P : Measure Θ} [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hϕ : Measurable (Function.uncurry ϕ))
    (hϕ_bnd : ∀ θ y, a ≤ ϕ θ y ∧ ϕ θ y ≤ b) {g : ℕ → E → ℝ}
    (hg1_m : Measurable (g 1)) (hg1_b : ∀ y, a ≤ g 1 y ∧ g 1 y ≤ b)
    (hstep : ∀ j : ℕ, 2 ≤ j → ∃ h : E → ℝ, Measurable h ∧ (∀ y, a ≤ h y ∧ h y ≤ b) ∧
      ∀ y, g j y = (1 - 2 / ((j : ℝ) + 1)) * g (j - 1) y + (2 / ((j : ℝ) + 1)) * h y)
    (hgreedy : ∀ j : ℕ, 2 ≤ j → ∀ θ : Θ,
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log ((1 - 2 / ((j : ℝ) + 1)) * g (j - 1) (x i) +
          (2 / ((j : ℝ) + 1)) * ϕ θ (x i)) ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (g j (x i))) :
    ∀ k : ℕ, 1 ≤ k →
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (contMixtureDensity P ϕ (x i) / g k (x i)) ≤
        (liBarronGamma + 4 * Real.log (b / a)) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, liBarronRatio P ϕ (x i)) / k := by
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  let μemp : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
  have hg_props := greedy_bounds_and_measurable hg1_m hg1_b hstep
  have hgP_m : Measurable (contMixtureDensity P ϕ) :=
    (hϕ.stronglyMeasurable.integral_prod_left).measurable
  have hgreedy_emp : ∀ j : ℕ, 2 ≤ j → ∀ θ : Θ,
      ∫ y, Real.log ((1 - 2 / ((j : ℝ) + 1)) * g (j - 1) y +
          (2 / ((j : ℝ) + 1)) * ϕ θ y) ∂μemp ≤ ∫ y, Real.log (g j y) ∂μemp := fun j hj θ ↦ by
    have hm1 : Measurable (fun y ↦ Real.log ((1 - 2 / ((j : ℝ) + 1)) * g (j - 1) y +
        (2 / ((j : ℝ) + 1)) * ϕ θ y)) :=
      Real.measurable_log.comp (((hg_props (j - 1) (by omega)).1.const_mul _).add
        ((hϕ.comp (measurable_const.prodMk measurable_id)).const_mul _))
    have hm2 : Measurable (fun y ↦ Real.log (g j y)) :=
      Real.measurable_log.comp (hg_props j (by omega)).1
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hm1.stronglyMeasurable,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hm2.stronglyMeasurable]
    simpa [Fintype.card_fin, smul_eq_mul] using hgreedy j hj θ
  intro k hk
  have hbound := liBarron_greedy_logLikelihood_bound_exact (μ := μemp) (P := P) ha hab hϕ hϕ_bnd
    hg1_m hg1_b hstep hgreedy_emp k hk
  have hmlhs : Measurable (fun y ↦ Real.log (contMixtureDensity P ϕ y / g k y)) :=
    Real.measurable_log.comp (hgP_m.div (hg_props k hk).1)
  rw [liBarronRatioMoment_def,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hmlhs.stronglyMeasurable,
    TauCeti.Probability.integral_empiricalMeasureOfFintype
      (measurable_liBarronRatio_of_bounded (P := P) hϕ).stronglyMeasurable] at hbound
  simpa only [Fintype.card_fin, smul_eq_mul] using hbound

/-- For i.i.d. draws under `F^⊗N`, the expectation of the empirical Li–Barron ratio average equals
the population ratio moment `liBarronRatioMoment F P ϕ`. -/
theorem integral_empirical_liBarronRatio_eq {N : ℕ} [NeZero N] {F : Measure E}
    [IsProbabilityMeasure F] {P : Measure Θ} [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ} {a b : ℝ}
    (ha : 0 < a) (hϕ : Measurable (Function.uncurry ϕ))
    (hϕ_bnd : ∀ θ y, a ≤ ϕ θ y ∧ ϕ θ y ≤ b) :
    ∫ x : Fin N → E, ((N : ℝ)⁻¹ * ∑ i : Fin N, liBarronRatio P ϕ (x i))
        ∂(Measure.pi fun _ : Fin N ↦ F) = liBarronRatioMoment F P ϕ := by
  have hr_m := measurable_liBarronRatio_of_bounded (P := P) hϕ
  have hterm_int : ∀ i : Fin N,
      Integrable (fun x : Fin N → E ↦ liBarronRatio P ϕ (x i)) (Measure.pi fun _ : Fin N ↦ F) :=
    fun i ↦ integrable_of_nonneg_le (hr_m.comp (measurable_pi_apply i))
      (fun _ ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
      (fun x ↦ liBarronRatio_le_div ha (hϕ.comp (measurable_id.prodMk measurable_const))
        (fun θ ↦ hϕ_bnd θ (x i)))
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
  have heach : ∀ i : Fin N,
      ∫ x : Fin N → E, liBarronRatio P ϕ (x i) ∂(Measure.pi fun _ : Fin N ↦ F) =
        liBarronRatioMoment F P ϕ := fun i ↦ by
    have hmap := (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ F) i).map_eq
    have hi := integral_map (μ := Measure.pi fun _ : Fin N ↦ F)
      (measurable_pi_apply i).aemeasurable hr_m.aestronglyMeasurable
    rw [hmap] at hi; rw [liBarronRatioMoment_def, ← hi]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]

/-- Expected empirical log-likelihood excess bound over i.i.d. draws `x ~ F^⊗N`. -/
theorem integral_empirical_logLikelihood_bound {N k : ℕ} [NeZero N] {F : Measure E}
    [IsProbabilityMeasure F] {P : Measure Θ} [IsProbabilityMeasure P] {ϕ : Θ → E → ℝ} {a b : ℝ}
    (ha : 0 < a) (hϕ : Measurable (Function.uncurry ϕ))
    (hϕ_bnd : ∀ θ y, a ≤ ϕ θ y ∧ ϕ θ y ≤ b) {ghat : (Fin N → E) → E → ℝ}
    (hghat_int : Integrable (fun x : Fin N → E ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (contMixtureDensity P ϕ (x i) / ghat x (x i)))
      (Measure.pi fun _ : Fin N ↦ F))
    (hemp : ∀ x : Fin N → E,
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (contMixtureDensity P ϕ (x i) / ghat x (x i)) ≤
        (liBarronGamma + 4 * Real.log (b / a)) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, liBarronRatio P ϕ (x i)) / k) :
    ∫ x : Fin N → E,
        ((N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (contMixtureDensity P ϕ (x i) / ghat x (x i)))
        ∂(Measure.pi fun _ : Fin N ↦ F) ≤
      (liBarronGamma + 4 * Real.log (b / a)) * liBarronRatioMoment F P ϕ / k := by
  have hr_m := measurable_liBarronRatio_of_bounded (P := P) hϕ
  have havg_int : Integrable (fun x : Fin N → E ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, liBarronRatio P ϕ (x i)) (Measure.pi fun _ : Fin N ↦ F) :=
    (integrable_finsetSum _ fun i _ ↦ integrable_of_nonneg_le (hr_m.comp (measurable_pi_apply i))
      (fun _ ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
      (fun x ↦ liBarronRatio_le_div ha (hϕ.comp (measurable_id.prodMk measurable_const))
        (fun θ ↦ hϕ_bnd θ (x i)))).const_mul _
  exact (integral_mono hghat_int ((havg_int.const_mul _).div_const _) hemp).trans_eq
    (by rw [integral_div, integral_const_mul, integral_empirical_liBarronRatio_eq ha hϕ hϕ_bnd])

end GreedyApproximation

section ExcessDecomposition

variable {E : Type*} [MeasurableSpace E]

/-- **Exact excess relative-entropy decomposition**: splits
`densityKLDiv ν f ghat - densityKLDiv ν f gP` into two empirical log-likelihood fluctuation terms
plus the empirical log-likelihood ratio. -/
theorem densityKLDiv_sub_eq_empirical_process_add {N : ℕ} {ν : Measure E} {f gP ghat : E → ℝ}
    {a b : ℝ} (ha : 0 < a) (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hf_int : Integrable f ν) (hflog : Integrable (fun y ↦ f y * Real.log (f y)) ν)
    (hgP : Measurable gP) (hgP_b : ∀ y, a ≤ gP y ∧ gP y ≤ b)
    (hghat : Measurable ghat) (hghat_b : ∀ y, a ≤ ghat y ∧ ghat y ≤ b) (x : Fin N → E) :
    densityKLDiv ν f ghat - densityKLDiv ν f gP =
      ((∫ y, f y * Real.log (gP y) ∂ν - (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (gP (x i))) +
        ((N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (ghat (x i)) - ∫ y, f y * Real.log (ghat y) ∂ν)) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (gP (x i) / ghat (x i)) := by
  rw [densityKLDiv_sub_eq_integral_log_div ha hf hf0 hf_int hflog hghat hghat_b hgP hgP_b,
    show ∫ y, f y * Real.log (gP y / ghat y) ∂ν =
      ∫ y, f y * Real.log (gP y) ∂ν - ∫ y, f y * Real.log (ghat y) ∂ν by
      rw [← integral_sub (integrable_mul_log_of_bounds ha hf hf0 hf_int hgP hgP_b)
        (integrable_mul_log_of_bounds ha hf hf0 hf_int hghat hghat_b)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only
        rw [Real.log_div (ha.trans_le (hgP_b y).1).ne' (ha.trans_le (hghat_b y).1).ne']; ring),
    show ∑ i : Fin N, Real.log (gP (x i) / ghat (x i)) =
      ∑ i : Fin N, Real.log (gP (x i)) - ∑ i : Fin N, Real.log (ghat (x i)) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦
        Real.log_div (ha.trans_le (hgP_b (x i)).1).ne' (ha.trans_le (hghat_b (x i)).1).ne']
  ring

/-- **Uniform empirical-process upper bound for excess KL divergence**. -/
theorem densityKLDiv_sub_le_two_mul_sSup_add_empirical {N : ℕ} {ν : Measure E} {f gP ghat : E → ℝ}
    {C : Set (E → ℝ)} {a b : ℝ} (ha : 0 < a) (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hf_int : Integrable f ν) (hflog : Integrable (fun y ↦ f y * Real.log (f y)) ν)
    (hC : ∀ g ∈ C, Measurable g ∧ ∀ y, a ≤ g y ∧ g y ≤ b)
    (hgP_mem : gP ∈ C) (hghat_mem : ghat ∈ C) (x : Fin N → E) :
    densityKLDiv ν f ghat - densityKLDiv ν f gP ≤
      2 * sSup ((fun g : E → ℝ ↦
        |∫ y, f y * Real.log (g y) ∂ν - (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (g (x i))|) '' C) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (gP (x i) / ghat (x i)) := by
  let Φ : (E → ℝ) → ℝ := fun g ↦
    |∫ y, f y * Real.log (g y) ∂ν - (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (g (x i))|
  set L := max |Real.log a| |Real.log b|
  have hL : 0 ≤ L := le_trans (abs_nonneg _) (le_max_left _ _)
  have hbdd : BddAbove (Φ '' C) := by
    refine ⟨L * (∫ y, f y ∂ν) + L, ?_⟩; rintro _ ⟨g, hg, rfl⟩
    have h1 : |∫ y, f y * Real.log (g y) ∂ν| ≤ L * ∫ y, f y ∂ν :=
      abs_integral_le_integral_abs.trans ((integral_mono
        (integrable_mul_log_of_bounds ha hf hf0 hf_int (hC g hg).1 (hC g hg).2).abs
        (hf_int.const_mul L) fun y ↦ by
          rw [abs_mul, abs_of_nonneg (hf0 y), mul_comm (f y)]
          exact mul_le_mul_of_nonneg_right (abs_log_le_max ha ((hC g hg).2 y)) (hf0 y)).trans_eq
        (integral_const_mul L f))
    have h2 : |(N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (g (x i))| ≤ L := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      rcases eq_or_ne N 0 with rfl | hN; · simpa using hL
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ abs_log_le_max ha ((hC g hg).2 (x i))))
        (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN)])
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  rw [densityKLDiv_sub_eq_empirical_process_add ha hf hf0 hf_int hflog
    (hC gP hgP_mem).1 (hC gP hgP_mem).2 (hC ghat hghat_mem).1 (hC ghat hghat_mem).2 x]
  have hle1 := (le_abs_self _).trans (le_csSup hbdd ⟨gP, hgP_mem, rfl⟩)
  have hle2 : (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (ghat (x i)) - ∫ y, f y * Real.log (ghat y) ∂ν ≤
      sSup (Φ '' C) :=
    (show (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (ghat (x i)) - ∫ y, f y * Real.log (ghat y) ∂ν ≤
        Φ ghat by dsimp [Φ]; rw [abs_sub_comm]; exact le_abs_self _).trans
      (le_csSup hbdd ⟨ghat, hghat_mem, rfl⟩)
  linarith

end ExcessDecomposition

section Witnesses

private lemma integral_count_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure α) = ∑ x : α, f x := by
  rw [integral_fintype Integrable.of_finite]; simp [Measure.real]

/-- Positive witness for `IsBoundedDensityClass` on `Bool` under counting measure. -/
theorem exists_isBoundedDensityClass_bool :
    IsBoundedDensityClass (Measure.count : Measure Bool)
      {fun b : Bool ↦ if b then (3 / 4 : ℝ) else 1 / 4,
       fun b : Bool ↦ if b then (1 / 4 : ℝ) else 3 / 4} (1 / 4) (3 / 4) := by
  refine ⟨by norm_num, by norm_num, fun h hh ↦ ?_⟩
  rcases hh with rfl | rfl <;>
    refine ⟨measurable_of_countable _, fun b ↦ by cases b <;> norm_num, ?_⟩ <;>
    (rw [integral_count_fintype, Fintype.sum_bool]; norm_num)

/-- Negative witness for `IsBoundedDensityClass` on `Bool`: a density vanishing at `false` fails
`IsBoundedDensityClass` for every `a > 0`. -/
theorem not_isBoundedDensityClass_indicator_bool (a b : ℝ) :
    ¬ IsBoundedDensityClass (Measure.count : Measure Bool)
        {fun b : Bool ↦ if b then (1 : ℝ) else 0} a b := by
  rintro ⟨ha, -, hmem⟩
  have h0 := ((hmem _ rfl).2.1 false).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h0; linarith

/-- Concrete separation on `Bool` between the empirical pointwise Li–Barron ratio at `false`
(`25/9`) and the population ratio moment under `Measure.dirac true` (`1825/1681`). -/
theorem exists_empirical_liBarronRatio_gt_population_bool :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (ϕ : Bool → Bool → ℝ),
      IsBoundedDensityClass (Measure.count : Measure Bool) (Set.range ϕ) (1 / 10) (9 / 10) ∧
        liBarronRatio P ϕ false = 25 / 9 ∧
        liBarronRatioMoment (Measure.dirac true) P ϕ = 1825 / 1681 ∧
        liBarronRatioMoment (Measure.dirac true) P ϕ < liBarronRatio P ϕ false := by
  let P : Measure Bool :=
    (9 / 10 : ℝ≥0) • Measure.dirac false + (1 / 10 : ℝ≥0) • Measure.dirac true
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply]
    rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.coe_add, show (9 / 10 : ℝ≥0) + 1 / 10 = 1 by ext; norm_num, ENNReal.coe_one]⟩
  let ϕ : Bool → Bool → ℝ := fun θ x ↦ if θ = x then (1 / 10 : ℝ) else 9 / 10
  have hintP : ∀ f : Bool → ℝ, ∫ θ, f θ ∂P = (9 / 10 : ℝ) * f false + (1 / 10 : ℝ) * f true := by
    intro f; simp only [P]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]; norm_num
  have hrf : liBarronRatio P ϕ false = 25 / 9 := by
    rw [liBarronRatio_def, contMixtureDensity_apply, hintP, hintP]; norm_num [ϕ]
  have hmom : liBarronRatioMoment (Measure.dirac true) P ϕ = 1825 / 1681 := by
    rw [liBarronRatioMoment_def, integral_dirac, liBarronRatio_def, contMixtureDensity_apply,
      hintP, hintP]; norm_num [ϕ]
  refine ⟨P, hP, ϕ, ⟨by norm_num, by norm_num, ?_⟩, hrf, hmom, by linarith⟩; rintro _ ⟨θ, rfl⟩
  refine ⟨measurable_of_countable _, fun x ↦ by cases θ <;> cases x <;> norm_num [ϕ], ?_⟩
  rw [integral_count_fintype, Fintype.sum_bool]; cases θ <;> norm_num [ϕ]

private lemma samplewise_counterexample_aux {m k : ℕ} (hm : m = 200) (hk : k = 20) :
    ∃ (P : Measure (Fin m)) (_ : IsProbabilityMeasure P) (ϕ : Fin m → Fin (m + 1) → ℝ),
      let a : ℝ := 1 / (2 * (m : ℝ) ^ 2)
      let b : ℝ := 1 / 2
      IsBoundedDensityClass (Measure.count : Measure (Fin (m + 1))) (Set.range ϕ) a b ∧
        liBarronRatioMoment (Measure.dirac (Fin.last m)) P ϕ = 1 ∧
        ∀ g ∈ ProbabilityTheory.kMixtureDensities (Set.range ϕ) k,
          (liBarronGamma + 4 * Real.log (b / a)) *
              liBarronRatioMoment (Measure.dirac (Fin.last m)) P ϕ / k <
            (m : ℝ)⁻¹ * ∑ i : Fin m,
              Real.log (contMixtureDensity P ϕ (Fin.castSucc i) / g (Fin.castSucc i)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let a : ℝ := 1 / (2 * (m : ℝ) ^ 2); let b : ℝ := 1 / 2
  have ha : 0 < a := by dsimp [a]; rw [hm]; norm_num
  have hba : (m : ℝ) * a ≤ b := by dsimp [a, b]; rw [hm]; norm_num
  let P : Measure (Fin m) :=
    (TauCeti.Probability.empiricalMeasureOfFintype (id : Fin m → Fin m) : Measure (Fin m))
  let ϕ : Fin m → Fin (m + 1) → ℝ := fun j x ↦
    if x = Fin.last m then b else if x = Fin.castSucc j then b - ((m : ℝ) - 1) * a else a
  have hϕ_bnd : ∀ j x, a ≤ ϕ j x ∧ ϕ j x ≤ b := fun j x ↦ by
    dsimp [ϕ]; split_ifs
    · exact ⟨by dsimp [a, b]; rw [hm]; norm_num, le_rfl⟩
    · exact ⟨by linarith, by dsimp [a]; rw [hm]; linarith⟩
    · exact ⟨le_rfl, by dsimp [a, b]; rw [hm]; norm_num⟩
  have hϕ_cast : ∀ j i : Fin m,
      ϕ j (Fin.castSucc i) = a + (if i = j then b - (m : ℝ) * a else 0) := fun j i ↦ by
    change (if Fin.castSucc i = Fin.last m then b
        else if Fin.castSucc i = Fin.castSucc j then b - ((m : ℝ) - 1) * a else a) = _
    rw [ite_eq_right_iff.mpr fun h ↦ (Fin.castSucc_ne_last i h).elim]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp only [Fin.castSucc_inj, hij, ↓reduceIte, add_zero]
  have hcls : IsBoundedDensityClass (Measure.count : Measure (Fin (m + 1))) (Set.range ϕ) a b := by
    refine ⟨ha, by dsimp [a, b]; rw [hm]; norm_num, ?_⟩; rintro _ ⟨j, rfl⟩
    refine ⟨measurable_of_countable _, hϕ_bnd j, ?_⟩
    rw [integral_count_fintype, Fin.sum_univ_castSucc]
    simp_rw [hϕ_cast j, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show ϕ j (Fin.last m) = b by simp [ϕ]]; dsimp [b]; ring
  have hintP : ∀ f : Fin m → ℝ, ∫ j, f j ∂P = (m : ℝ)⁻¹ * ∑ j : Fin m, f j := fun f ↦ by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
      (measurable_of_countable f).stronglyMeasurable]; simp [Fintype.card_fin, smul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := by rw [hm]; norm_num
  have hmom : liBarronRatioMoment (Measure.dirac (Fin.last m)) P ϕ = 1 := by
    have hlast : ∀ j : Fin m, ϕ j (Fin.last m) = b := fun _ ↦ by simp [ϕ]
    rw [liBarronRatioMoment_def, integral_dirac, liBarronRatio_def, contMixtureDensity_apply,
      hintP, hintP]
    simp_rw [hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hm_ne]
    exact div_self (by dsimp [b]; norm_num)
  have hgP_cast : ∀ i : Fin m, contMixtureDensity P ϕ (Fin.castSucc i) = b / m := fun i ↦ by
    rw [contMixtureDensity_apply, hintP]
    have hsw : ∀ j : Fin m, ϕ j (Fin.castSucc i) = a + (if j = i then b - (m : ℝ) * a else 0) :=
      fun j ↦ by rw [hϕ_cast j i]; by_cases h : i = j <;> simp [h, eq_comm]
    simp_rw [hsw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp [hm_ne]; ring
  refine ⟨P, inferInstance, ϕ, hcls, hmom, fun g hg ↦ ?_⟩
  have hg_b := (hcls.convexHull.2.2 g (finiteMixtureDensities_eq_convexHull _ ▸
    ProbabilityTheory.mem_finiteMixtureDensities_iff.mpr ⟨k, hg⟩)).2.1
  obtain ⟨w, p, ⟨hw0, hw1⟩, hp, rfl⟩ := ProbabilityTheory.mem_kMixtureDensities_iff_weights.mp hg
  choose idx hidx using hp
  let S : Finset (Fin m) := Finset.univ.image idx
  have hScard : S.card ≤ k := Finset.card_image_le.trans (by simp)
  have hg_unhit : ∀ i : Fin m, i ∉ S →
      ProbabilityTheory.mixtureDensity w p (Fin.castSucc i) = a := fun i hi ↦ by
    rw [ProbabilityTheory.mixtureDensity_apply]
    have hpi : ∀ r : Fin k, p r (Fin.castSucc i) = a := fun r ↦ by
      rw [← hidx r, hϕ_cast, ite_eq_right_iff.mpr fun heq ↦
        (hi (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq.symm⟩)).elim, add_zero]
    simp_rw [hpi, ← Finset.sum_mul, hw1, one_mul]
  have hsum_lb : ((m : ℝ) - 2 * S.card) * Real.log m ≤
      ∑ i : Fin m, Real.log (contMixtureDensity P ϕ (Fin.castSucc i) /
        ProbabilityTheory.mixtureDensity w p (Fin.castSucc i)) := by
    rw [← Finset.sum_add_sum_compl S]
    have h1 : (S.card : ℝ) * (-Real.log m) ≤
        ∑ i ∈ S, Real.log (contMixtureDensity P ϕ (Fin.castSucc i) /
          ProbabilityTheory.mixtureDensity w p (Fin.castSucc i)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hgP_cast i]
      have hm_posR : (0 : ℝ) < m := by rw [hm]; norm_num
      have hb_pos : 0 < b := by dsimp [b]; norm_num
      have hlog := Real.log_le_log (by positivity) (show (m : ℝ)⁻¹ ≤
          (b / m) / ProbabilityTheory.mixtureDensity w p (Fin.castSucc i) by
        rw [show (m : ℝ)⁻¹ = (b / m) / b by field_simp [hb_pos.ne', hm_posR.ne']]
        exact div_le_div_of_nonneg_left (by positivity)
          (ha.trans_le (hg_b (Fin.castSucc i)).1) (hg_b (Fin.castSucc i)).2)
      rwa [Real.log_inv] at hlog
    have h2 : ∑ i ∈ Sᶜ, Real.log (contMixtureDensity P ϕ (Fin.castSucc i) /
        ProbabilityTheory.mixtureDensity w p (Fin.castSucc i)) =
        ((m : ℝ) - S.card) * Real.log m := by
      have ht : ∀ i ∈ Sᶜ, Real.log (contMixtureDensity P ϕ (Fin.castSucc i) /
          ProbabilityTheory.mixtureDensity w p (Fin.castSucc i)) = Real.log m := fun i hi ↦ by
        rw [hgP_cast i, hg_unhit i (Finset.mem_compl.mp hi)]
        congr 1; dsimp [a, b]; rw [hm]; norm_num
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
        Fintype.card_fin, Nat.cast_sub (S.card_le_univ.trans (by simp))]
    linarith
  have hlog_ba : Real.log (b / a) = 2 * Real.log 200 := by
    rw [show b / a = (200 : ℝ) ^ 2 by dsimp [a, b]; rw [hm]; norm_num, Real.log_pow]; norm_num
  have hlog3_lt : Real.log 3 < Real.log 200 := Real.log_lt_log (by norm_num) (by norm_num)
  have hhalf_lt : (1 / 2 : ℝ) < Real.log 200 :=
    ((by norm_num : (1 / 2 : ℝ) < 1).trans (by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))).trans hlog3_lt
  have hScardR : (S.card : ℝ) ≤ 20 := by exact_mod_cast (hk ▸ hScard)
  have hmR : (m : ℝ) = 200 := by exact_mod_cast hm
  have hkR : (k : ℝ) = 20 := by exact_mod_cast hk
  rw [hmom, mul_one, liBarronGamma_eq, hlog_ba, hmR, hkR]
  rw [hmR] at hsum_lb; norm_num at hsum_lb ⊢; nlinarith

/-- **Counterexample refuting a deterministic samplewise population-ratio Li–Barron bound**: on
`Fin 201` with `k = 20`, there exists an `(a, b)`-bounded density class `Set.range ϕ`, uniform
mixing measure `P` on `Fin 200`, and population measure `F = Measure.dirac (Fin.last 200)` with
`liBarronRatioMoment F P ϕ = 1`, such that for every `20`-component convex mixture
`g ∈ kMixtureDensities (Set.range ϕ) 20`, the empirical log-likelihood excess strictly exceeds
`(liBarronGamma + 4 * log (b / a)) * liBarronRatioMoment F P ϕ / 20`. -/
theorem exists_samplewise_population_liBarron_counterexample :
    ∃ (P : Measure (Fin 200)) (_ : IsProbabilityMeasure P) (ϕ : Fin 200 → Fin 201 → ℝ),
      let a : ℝ := 1 / 80000
      let b : ℝ := 1 / 2
      IsBoundedDensityClass (Measure.count : Measure (Fin 201)) (Set.range ϕ) a b ∧
        liBarronRatioMoment (Measure.dirac (Fin.last 200)) P ϕ = 1 ∧
        ∀ g ∈ ProbabilityTheory.kMixtureDensities (Set.range ϕ) 20,
          (liBarronGamma + 4 * Real.log (b / a)) *
              liBarronRatioMoment (Measure.dirac (Fin.last 200)) P ϕ / 20 <
            (200 : ℝ)⁻¹ * ∑ i : Fin 200,
              Real.log (contMixtureDensity P ϕ (Fin.castSucc i) / g (Fin.castSucc i)) := by
  obtain ⟨P, hP, ϕ, hcls, hmom, hgt⟩ := samplewise_counterexample_aux rfl rfl
  have ha_eq : (1 / (2 * ((200 : ℕ) : ℝ) ^ 2) : ℝ) = 1 / 80000 := by norm_num
  refine ⟨P, hP, ϕ, ha_eq ▸ hcls, hmom, fun g hg ↦ ?_⟩
  have h := hgt g hg; rw [ha_eq] at h; simpa using h

end Witnesses

end InformationTheory
