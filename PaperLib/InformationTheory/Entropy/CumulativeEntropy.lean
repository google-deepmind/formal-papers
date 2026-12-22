module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Extropy.OrderStatistics
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import PaperLib.Statistics.Nonparametric.SequenceOrderStatistic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.StrongLaw

/-!
# Kerridge Inaccuracy, Cumulative Past Inaccuracy, and Cumulative Entropy

This module develops Kerridge's inaccuracy functional, cumulative past inaccuracy, and cumulative
entropy for real-valued densities and cumulative distribution functions supported on `(0, ∞)`,
together with order-statistic spacing representations and strong consistency of the empirical
cumulative entropy under standard Lean axioms:

1. **Kerridge inaccuracy and differential entropy bridge**: `kerridgeInaccuracy f g` over `(0, ∞)`
   and its exact identification `kerridgeInaccuracy_self_eq_toReal_diffEntropy` with Lebesgue
   differential entropy `(diffEntropy μ).toReal` for absolutely continuous measures supported on
   `(0, ∞)`.
2. **Cumulative past inaccuracy, cumulative entropy, and sample-maximum bounds**:
   `cumulativePastInaccuracy F G`, `cumulativeEntropyFun F`, pointwise unit-interval bounds
   `0 ≤ -(u * log u) ≤ 1 - u`, nonnegativity `0 ≤ cumulativeEntropyFun F`, the squared-distribution
   identity `cumulativeEntropyFun (F ^ 2) = -2 * ∫_{0}^{∞} F(x)^2 log F(x) dx`, the sharp factor-two
   inequality `cumulativeEntropyFun (F ^ 2) ≤ 2 * cumulativeEntropyFun F` and its two-sample maximum
   specialization `cumulativeEntropyFun_maxOrderStatMeasure_two`, and exact evaluations on the
   standard uniform distribution (`1 / 4` and `2 / 9`).
3. **Empirical cumulative entropy and exact order-statistic spacing formulas**:
   `empiricalCumulativeEntropy x n`, plateau evaluations of `empiricalCdf x (n - 1)` between
   consecutive `TauCeti.orderStatistic` values, the general step-function integral formula
   `integral_Ioi_comp_empiricalCdf` (indexed both over `Fin (n - 1)` and over `Finset.Ico 1 n` via
   `PaperLib.ProbabilityTheory.seqOrderStatistic`), exact spacing expansions for empirical
   cumulative entropy and its squared counterpart, and the empirical tail identity
   `∫_{0}^{∞} (1 - F_n(y)) dy = n⁻¹ ∑_{k < n} x_k`.
4. **Tail-expectation identity, generalized dominated convergence, and strong consistency**:
   Cavalieri's tail-integral formula `∫_{0}^{∞} (1 - F_Q(y)) dy = ∫ y dQ(y)` for nonnegative
   integrable laws `Q`, generalized dominated convergence (`tendsto_integral_of_dominated_tendsto`)
   under `L¹`-convergent nonnegative majorants, and almost-sure convergence
   `tendsto_empiricalCumulativeEntropy_ae` and `tendsto_empiricalCumulativeEntropy_sq_ae` for
   pairwise independent identically distributed nonnegative integrable sequences.

## Main declarations

- `InformationTheory.kerridgeInaccuracy`,
  `InformationTheory.diffEntropy_eq_coe_kerridgeInaccuracy_self`,
  `InformationTheory.kerridgeInaccuracy_self_eq_toReal_diffEntropy`: Kerridge inaccuracy on
  `(0, ∞)` and agreement with differential entropy on `(0, ∞)`-supported densities.
- `InformationTheory.cumulativePastInaccuracy`, `InformationTheory.cumulativeEntropyFun`,
  `InformationTheory.neg_mul_log_nonneg_of_mem_Icc`, `InformationTheory.neg_mul_log_le_one_sub`,
  `InformationTheory.cumulativeEntropyFun_nonneg`, `InformationTheory.cumulativeEntropyFun_sq_eq`,
  `InformationTheory.cumulativeEntropyFun_sq_le_two_mul`,
  `InformationTheory.cumulativeEntropyFun_maxOrderStatMeasure_two`,
  `InformationTheory.cumulativeEntropyFun_clampUnit`: cumulative past inaccuracy, cumulative
  entropy, squared-CDF bounds, two-component parallel-system identity, and uniform closed forms.
- `InformationTheory.empiricalCumulativeEntropy`,
  `InformationTheory.integral_Ioi_comp_empiricalCdf`,
  `InformationTheory.integral_Ioi_comp_empiricalCdf_eq_sum_Ico`,
  `InformationTheory.empiricalCumulativeEntropy_eq_sum_spacings`,
  `InformationTheory.empiricalCumulativeEntropy_sq_eq_sum_spacings`,
  `InformationTheory.integral_Ioi_one_sub_empiricalCdf`: empirical cumulative entropy and exact
  order-statistic spacing representations.
- `InformationTheory.integral_Ioi_one_sub_cdf_eq_integral`,
  `InformationTheory.tendsto_integral_of_dominated_tendsto`,
  `InformationTheory.tendsto_empiricalCumulativeEntropy_ae`,
  `InformationTheory.tendsto_empiricalCumulativeEntropy_sq_ae`: tail-integral expectation, Pratt's
  dominated convergence theorem, and strong consistency of empirical cumulative entropy.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-! ### 1. Kerridge Inaccuracy and Differential Entropy Bridge -/

/-- The *Kerridge inaccuracy* `I(f : g) = -∫_{0}^{∞} f(x) log g(x) dx` between two real-valued
functions `f, g : ℝ → ℝ` over the positive half-line `(0, ∞)`. -/
noncomputable def kerridgeInaccuracy (f g : ℝ → ℝ) : ℝ :=
  -∫ x in Set.Ioi (0 : ℝ), f x * Real.log (g x)

/-- Definitional unfolding of `kerridgeInaccuracy`. -/
theorem kerridgeInaccuracy_def (f g : ℝ → ℝ) :
    kerridgeInaccuracy f g = -∫ x in Set.Ioi (0 : ℝ), f x * Real.log (g x) :=
  (rfl)

@[simp, grind =]
theorem kerridgeInaccuracy_zero_left (g : ℝ → ℝ) : kerridgeInaccuracy 0 g = 0 := by
  simp [kerridgeInaccuracy_def]

@[simp, grind =]
theorem kerridgeInaccuracy_zero_right (f : ℝ → ℝ) : kerridgeInaccuracy f 0 = 0 := by
  simp [kerridgeInaccuracy_def]

@[simp, grind =]
theorem kerridgeInaccuracy_one_right (f : ℝ → ℝ) : kerridgeInaccuracy f 1 = 0 := by
  simp [kerridgeInaccuracy_def]

/-- Congruence of `kerridgeInaccuracy` under pointwise equality on `(0, ∞)`. -/
theorem kerridgeInaccuracy_congr_Ioi {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : Set.EqOn f₁ f₂ (Set.Ioi (0 : ℝ))) (hg : Set.EqOn g₁ g₂ (Set.Ioi (0 : ℝ))) :
    kerridgeInaccuracy f₁ g₁ = kerridgeInaccuracy f₂ g₂ := by
  rw [kerridgeInaccuracy_def, kerridgeInaccuracy_def]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hf hx, hg hx]

/-- For a measure `μ` on `ℝ` with a.e.-nonnegative Lebesgue density `f` vanishing in `μ`-measure on
`(-∞, 0]` and `f log f` integrable on `(0, ∞)`, the extended-real Lebesgue differential entropy
`diffEntropy μ` equals `(kerridgeInaccuracy f f : EReal)`. -/
theorem diffEntropy_eq_coe_kerridgeInaccuracy_self {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f volume) (hf0 : 0 ≤ᵐ[volume] f) (hsupp : μ (Set.Iic 0) = 0)
    (hint : IntegrableOn (fun x ↦ f x * Real.log (f x)) (Set.Ioi 0) volume) :
    diffEntropy μ = (kerridgeInaccuracy f f : EReal) := by
  have hac : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous volume _
  have hrn : (fun x ↦ (μ.rnDeriv volume x).toReal) =ᵐ[volume] f := by
    have hmk : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (hfm.mk f x) :=
      hfm.ae_eq_mk.fun_comp ENNReal.ofReal
    have hμ_mk : μ = volume.withDensity fun x ↦ ENNReal.ofReal (hfm.mk f x) :=
      hμ.trans (withDensity_congr_ae hmk)
    have hwd : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (hfm.mk f x) := by
      rw [hμ_mk]
      exact Measure.rnDeriv_withDensity volume hfm.measurable_mk.ennreal_ofReal
    filter_upwards [hwd, hmk.symm, hf0] with x hx1 hx2 hx0
    rw [hx1, hx2, ENNReal.toReal_ofReal hx0]
  have hf_Iic : ∀ᵐ x ∂volume.restrict (Set.Iic (0 : ℝ)), f x = 0 := by
    have hl : ∫⁻ x in Set.Iic (0 : ℝ), ENNReal.ofReal (f x) = 0 := by
      rw [← withDensity_apply _ measurableSet_Iic, ← hμ]
      exact hsupp
    have hzero := (lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict).mp hl
    filter_upwards [hzero, ae_restrict_of_ae hf0] with x hx hx0
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) hx0
  have hint_Iic : IntegrableOn (fun x ↦ f x * Real.log (f x)) (Set.Iic 0) volume := by
    refine (integrableOn_zero (s := Set.Iic (0 : ℝ)) (μ := volume)).congr_fun_ae ?_
    filter_upwards [hf_Iic] with x hx
    simp [hx]
  have hunion : Set.Ioi (0 : ℝ) ∪ Set.Iic (0 : ℝ) = Set.univ := by
    rw [← Set.compl_Iic, Set.compl_union_self]
  have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iic (0 : ℝ)) := by
    rw [← Set.compl_Iic]
    exact disjoint_compl_left
  have hint_univ : Integrable (fun x ↦ f x * Real.log (f x)) volume := by
    rw [← integrableOn_univ, ← hunion]
    exact hint.union hint_Iic
  have hint_rn :
      Integrable (fun x ↦ (μ.rnDeriv volume x).toReal *
        Real.log (μ.rnDeriv volume x).toReal) volume := by
    refine hint_univ.congr ?_
    filter_upwards [hrn] with x hx
    rw [hx]
  have hint_eq_Iic : ∫ x in Set.Iic (0 : ℝ), f x * Real.log (f x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hf_Iic] with x hx
    simp [hx]
  have hint_split :
      ∫ x, f x * Real.log (f x) = ∫ x in Set.Ioi (0 : ℝ), f x * Real.log (f x) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj measurableSet_Iic hint hint_Iic, hint_eq_Iic, add_zero]
  rw [diffEntropy_def, relDiffEntropy_of_integrable hac hint_rn, kerridgeInaccuracy_def]
  congr 2
  have hcongr :
      ∫ x, (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal =
        ∫ x, f x * Real.log (f x) := by
    refine integral_congr_ae ?_
    filter_upwards [hrn] with x hx
    rw [hx]
  rw [hcongr, hint_split]

/-- Self-inaccuracy `kerridgeInaccuracy f f` equals `(diffEntropy μ).toReal` whenever `μ` has
a.e.-nonnegative Lebesgue density `f` supported on `(0, ∞)` and `f log f` is integrable on
`(0, ∞)`. -/
theorem kerridgeInaccuracy_self_eq_toReal_diffEntropy {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f volume) (hf0 : 0 ≤ᵐ[volume] f) (hsupp : μ (Set.Iic 0) = 0)
    (hint : IntegrableOn (fun x ↦ f x * Real.log (f x)) (Set.Ioi 0) volume) :
    kerridgeInaccuracy f f = (diffEntropy μ).toReal := by
  rw [diffEntropy_eq_coe_kerridgeInaccuracy_self hμ hfm hf0 hsupp hint, EReal.toReal_coe]

/-- Variant of `kerridgeInaccuracy_self_eq_toReal_diffEntropy` when `f` vanishes pointwise on
`(-∞, 0]`. -/
theorem kerridgeInaccuracy_self_eq_toReal_diffEntropy_of_eq_zero_on_Iic {μ : Measure ℝ}
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f volume) (hf0 : 0 ≤ᵐ[volume] f) (hzero : ∀ x ≤ 0, f x = 0)
    (hint : IntegrableOn (fun x ↦ f x * Real.log (f x)) (Set.Ioi 0) volume) :
    kerridgeInaccuracy f f = (diffEntropy μ).toReal := by
  refine kerridgeInaccuracy_self_eq_toReal_diffEntropy hμ hfm hf0 ?_ hint
  rw [hμ, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iic
      (fun x hx ↦ by simp [hzero x hx])]
  simp

/-! ### 2. Cumulative Past Inaccuracy, Cumulative Entropy, and Squared-CDF Bounds -/

/-- The *cumulative past inaccuracy* `CPI(F, G) = -∫_{0}^{∞} F(x) log G(x) dx` between two
cumulative distribution functions `F, G : ℝ → ℝ` on `(0, ∞)`. -/
noncomputable def cumulativePastInaccuracy (F G : ℝ → ℝ) : ℝ :=
  -∫ x in Set.Ioi (0 : ℝ), F x * Real.log (G x)

/-- Definitional unfolding of `cumulativePastInaccuracy`. -/
theorem cumulativePastInaccuracy_def (F G : ℝ → ℝ) :
    cumulativePastInaccuracy F G = -∫ x in Set.Ioi (0 : ℝ), F x * Real.log (G x) :=
  (rfl)

/-- Agreement of `cumulativePastInaccuracy` with `kerridgeInaccuracy` applied to distribution
functions. -/
theorem cumulativePastInaccuracy_eq_kerridgeInaccuracy (F G : ℝ → ℝ) :
    cumulativePastInaccuracy F G = kerridgeInaccuracy F G :=
  (rfl)

@[simp, grind =]
theorem cumulativePastInaccuracy_zero_left (G : ℝ → ℝ) : cumulativePastInaccuracy 0 G = 0 := by
  simp [cumulativePastInaccuracy_def]

@[simp, grind =]
theorem cumulativePastInaccuracy_zero_right (F : ℝ → ℝ) : cumulativePastInaccuracy F 0 = 0 := by
  simp [cumulativePastInaccuracy_def]

@[simp, grind =]
theorem cumulativePastInaccuracy_one_right (F : ℝ → ℝ) : cumulativePastInaccuracy F 1 = 0 := by
  simp [cumulativePastInaccuracy_def]

/-- The *cumulative entropy* `CE(F) = -∫_{0}^{∞} F(x) log F(x) dx` of a function `F : ℝ → ℝ` over
`(0, ∞)`. -/
noncomputable def cumulativeEntropyFun (F : ℝ → ℝ) : ℝ :=
  cumulativePastInaccuracy F F

/-- Definitional unfolding of `cumulativeEntropyFun` as `-∫_{0}^{∞} F(x) log F(x) dx`. -/
theorem cumulativeEntropyFun_def (F : ℝ → ℝ) :
    cumulativeEntropyFun F = -∫ x in Set.Ioi (0 : ℝ), F x * Real.log (F x) :=
  (rfl)

/-- `cumulativeEntropyFun F` is the diagonal specialization `cumulativePastInaccuracy F F`. -/
theorem cumulativeEntropyFun_eq_cumulativePastInaccuracy (F : ℝ → ℝ) :
    cumulativeEntropyFun F = cumulativePastInaccuracy F F :=
  (rfl)

@[simp, grind =]
theorem cumulativeEntropyFun_zero : cumulativeEntropyFun 0 = 0 := by
  simp [cumulativeEntropyFun_def]

@[simp, grind =]
theorem cumulativeEntropyFun_one : cumulativeEntropyFun 1 = 0 := by
  simp [cumulativeEntropyFun_def]

/-- Congruence of `cumulativeEntropyFun` under pointwise equality on `(0, ∞)`. -/
theorem cumulativeEntropyFun_congr_Ioi {F G : ℝ → ℝ} (h : Set.EqOn F G (Set.Ioi (0 : ℝ))) :
    cumulativeEntropyFun F = cumulativeEntropyFun G :=
  kerridgeInaccuracy_congr_Ioi h h

/-- For every `u ∈ [0, 1]`, the entropy kernel satisfies `0 ≤ -(u * log u)`. -/
theorem neg_mul_log_nonneg_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ -(u * Real.log u) :=
  neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hu.1 (Real.log_nonpos hu.1 hu.2))

/-- For every `u ∈ [0, 1]`, `-(u * log u) ≤ 1 - u`. -/
theorem neg_mul_log_le_one_sub {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    -(u * Real.log u) ≤ 1 - u := by
  linarith [Real.self_sub_one_le_mul_log hu.1]

/-- Cumulative entropy is nonnegative whenever `F` takes values in `[0, 1]` on `(0, ∞)`. -/
theorem cumulativeEntropyFun_nonneg {F : ℝ → ℝ}
    (hF : ∀ x ∈ Set.Ioi (0 : ℝ), F x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cumulativeEntropyFun F := by
  rw [cumulativeEntropyFun_def, ← integral_neg]
  exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦ neg_mul_log_nonneg_of_mem_Icc (hF x hx)

/-- The cumulative entropy of any Borel measure's cumulative distribution function is
nonnegative. -/
theorem cumulativeEntropyFun_cdf_nonneg (μ : Measure ℝ) :
    0 ≤ cumulativeEntropyFun (ProbabilityTheory.cdf μ) :=
  cumulativeEntropyFun_nonneg fun x _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ x,
    ProbabilityTheory.cdf_le_one μ x⟩

/-- For any function `F` that is nonnegative on `(0, ∞)`, the cumulative entropy of `F ^ 2`
satisfies `cumulativeEntropyFun (F ^ 2) = -2 * ∫_{0}^{∞} F(x)^2 log F(x) dx`. -/
theorem cumulativeEntropyFun_sq_eq {F : ℝ → ℝ} (hF : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ F x) :
    cumulativeEntropyFun (fun x ↦ F x ^ 2) =
      -2 * ∫ x in Set.Ioi (0 : ℝ), F x ^ 2 * Real.log (F x) := by
  rw [cumulativeEntropyFun_def]
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), F x ^ 2 * Real.log (F x ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), 2 * (F x ^ 2 * Real.log (F x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rcases eq_or_lt_of_le (hF x hx) with h0 | hpos
    · simp [← h0]
    · rw [sq, Real.log_mul hpos.ne' hpos.ne']
      ring
  rw [hcongr, integral_const_mul]
  ring

/-- If `F` is a.e.-measurable on `(0, ∞)`, takes values in `[0, 1]` on `(0, ∞)`, and `F log F` is
integrable on `(0, ∞)`, then `F^2 log(F^2)` is also integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_sq_mul_log_of_mem_Icc {F : ℝ → ℝ}
    (hFm : AEMeasurable F (volume.restrict (Set.Ioi (0 : ℝ))))
    (hF : ∀ x ∈ Set.Ioi (0 : ℝ), F x ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun x ↦ F x * Real.log (F x)) (Set.Ioi 0) volume) :
    IntegrableOn (fun x ↦ F x ^ 2 * Real.log (F x ^ 2)) (Set.Ioi 0) volume := by
  have hmeas :
      AEStronglyMeasurable (fun x ↦ F x ^ 2 * Real.log (F x ^ 2))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((Real.continuous_mul_log.comp (continuous_pow 2)).measurable.comp_aemeasurable
      hFm).aestronglyMeasurable
  refine (hint.neg.const_mul 2).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  obtain ⟨hx0, hx1⟩ := hF x hx
  have h1 : 0 ≤ -(F x * Real.log (F x)) := neg_mul_log_nonneg_of_mem_Icc ⟨hx0, hx1⟩
  have h2 : 0 ≤ -(F x ^ 2 * Real.log (F x ^ 2)) :=
    neg_mul_log_nonneg_of_mem_Icc ⟨sq_nonneg _, pow_le_one₀ hx0 hx1⟩
  rw [Real.norm_eq_abs, abs_of_nonpos (neg_nonneg.mp h2), Real.log_pow, Nat.cast_ofNat,
    Pi.neg_apply]
  nlinarith

/-- If `F` takes values in `[0, 1]` on `(0, ∞)` and `F log F` is integrable on `(0, ∞)`, then
`cumulativeEntropyFun (F ^ 2) ≤ 2 * cumulativeEntropyFun F`. -/
theorem cumulativeEntropyFun_sq_le_two_mul {F : ℝ → ℝ}
    (hF : ∀ x ∈ Set.Ioi (0 : ℝ), F x ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun x ↦ F x * Real.log (F x)) (Set.Ioi 0) volume) :
    cumulativeEntropyFun (fun x ↦ F x ^ 2) ≤ 2 * cumulativeEntropyFun F := by
  by_cases hsq : IntegrableOn (fun x ↦ F x ^ 2 * Real.log (F x)) (Set.Ioi 0) volume
  · rw [cumulativeEntropyFun_sq_eq fun x hx ↦ (hF x hx).1, cumulativeEntropyFun_def]
    have hle :
        ∫ x in Set.Ioi (0 : ℝ), -(F x ^ 2 * Real.log (F x)) ≤
          ∫ x in Set.Ioi (0 : ℝ), -(F x * Real.log (F x)) := by
      refine setIntegral_mono_on hsq.neg hint.neg measurableSet_Ioi fun x hx ↦ ?_
      obtain ⟨hx0, hx1⟩ := hF x hx
      have hnn : 0 ≤ -(F x * Real.log (F x)) := neg_mul_log_nonneg_of_mem_Icc ⟨hx0, hx1⟩
      nlinarith
    rw [integral_neg, integral_neg] at hle
    linarith
  · rw [cumulativeEntropyFun_sq_eq fun x hx ↦ (hF x hx).1, integral_undef hsq, mul_zero]
    linarith [cumulativeEntropyFun_nonneg hF]

/-- For a probability measure `μ` on `ℝ`, the cumulative entropy of the two-sample maximum law
`PaperLib.InformationTheory.maxOrderStatMeasure 2 μ` equals
`cumulativeEntropyFun (fun x ↦ cdf μ x ^ 2)`. -/
theorem cumulativeEntropyFun_maxOrderStatMeasure_two {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    cumulativeEntropyFun
        (ProbabilityTheory.cdf (PaperLib.InformationTheory.maxOrderStatMeasure 2 μ)) =
      cumulativeEntropyFun (fun x ↦ ProbabilityTheory.cdf μ x ^ 2) := by
  congr 1
  ext x
  exact PaperLib.InformationTheory.cdf_maxOrderStatMeasure (by omega) μ x

/-- Upper bound `CE(X_{2:2}) ≤ 2 CE(X)` for the maximum of two independent draws from a probability
measure `μ` whose cumulative entropy integrand is integrable on `(0, ∞)`. -/
theorem cumulativeEntropyFun_maxOrderStatMeasure_two_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : IntegrableOn
      (fun x ↦ ProbabilityTheory.cdf μ x * Real.log (ProbabilityTheory.cdf μ x))
      (Set.Ioi 0) volume) :
    cumulativeEntropyFun
        (ProbabilityTheory.cdf (PaperLib.InformationTheory.maxOrderStatMeasure 2 μ)) ≤
      2 * cumulativeEntropyFun (ProbabilityTheory.cdf μ) := by
  rw [cumulativeEntropyFun_maxOrderStatMeasure_two]
  exact cumulativeEntropyFun_sq_le_two_mul
    (fun x _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩) hint

private lemma intervalIntegral_pow_mul_log_zero_one (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (k + 1) * Real.log x = -1 / ((k + 2 : ℝ) ^ 2) := by
  let c : ℝ := (k + 2 : ℝ)
  have hc : c ≠ 0 := by positivity
  let G : ℝ → ℝ := fun x ↦ x ^ (k + 1) * (x * Real.log x) / c - x ^ (k + 2) / c ^ 2
  have hG_cont : Continuous G := by
    fun_prop
  have hG_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (x ^ (k + 1) * Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have heq : Set.EqOn (fun y ↦ y ^ (k + 2) / c * Real.log y - y ^ (k + 2) / c ^ 2) G
        (Set.Ioi (0 : ℝ)) := by
      intro y _
      dsimp [G]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx.1) heq.symm)
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ (k + 2) / c) (x ^ (k + 1)) x := by
      have hp := (hasDerivAt_pow (k + 2) x).div_const c
      convert hp using 1
      dsimp [c]
      push_cast
      field_simp [hc]
    have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ (k + 2) / c ^ 2) (x ^ (k + 1) / c) x := by
      have hp := (hasDerivAt_pow (k + 2) x).div_const (c ^ 2)
      convert hp using 1
      dsimp [c]
      push_cast
      field_simp [hc]
    convert (hd1.mul (Real.hasDerivAt_log hx0)).sub hd2 using 1
    field_simp [hx0, hc]
    ring
  have hf_cont : Continuous fun x : ℝ ↦ x ^ (k + 1) * Real.log x := by
    have hfun : (fun x : ℝ ↦ x ^ (k + 1) * Real.log x) = fun x ↦ x ^ k * (x * Real.log x) := by
      ext x
      ring
    rw [hfun]
    exact (continuous_pow k).mul Real.continuous_mul_log
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont.continuousOn
    hG_deriv (hf_cont.intervalIntegrable 0 1)]
  simp only [G, c, one_pow, Real.log_one, mul_zero, zero_div, zero_sub,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  ring

private lemma setIntegral_Ioi_clampUnit_pow_mul_log (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ^ (k + 1) *
        Real.log (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) =
      -1 / ((k + 2 : ℝ) ^ 2) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hIoc_eq :
      Set.EqOn
        (fun x ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ^ (k + 1) *
          Real.log (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ))
        (fun x ↦ x ^ (k + 1) * Real.log x) (Set.Ioc (0 : ℝ) 1) := by
    intro x hx
    dsimp only
    rw [Set.coe_projIcc, min_eq_right hx.2, max_eq_right hx.1.le]
  have hIoi_eq :
      Set.EqOn
        (fun x ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ^ (k + 1) *
          Real.log (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ))
        (fun _ ↦ (0 : ℝ)) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    dsimp only
    rw [Set.coe_projIcc, min_eq_left hx.le, max_eq_right zero_le_one, Real.log_one, mul_zero]
  have hcont : Continuous fun x : ℝ ↦ x ^ (k + 1) * Real.log x := by
    have hfun : (fun x : ℝ ↦ x ^ (k + 1) * Real.log x) = fun x ↦ x ^ k * (x * Real.log x) := by
      ext x
      ring
    rw [hfun]
    exact (continuous_pow k).mul Real.continuous_mul_log
  have hint1 :
      IntegrableOn
        (fun x ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ^ (k + 1) *
          Real.log (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ))
        (Set.Ioc (0 : ℝ) 1) volume :=
    hcont.integrableOn_Ioc.congr_fun hIoc_eq.symm measurableSet_Ioc
  have hint2 :
      IntegrableOn
        (fun x ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ^ (k + 1) *
          Real.log (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ))
        (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_zero (s := Set.Ioi (1 : ℝ)) (μ := volume)).congr_fun hIoi_eq.symm
      measurableSet_Ioi
  rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2,
    setIntegral_congr_fun measurableSet_Ioc hIoc_eq,
    setIntegral_congr_fun measurableSet_Ioi hIoi_eq, integral_zero, add_zero,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral_pow_mul_log_zero_one k

/-- Closed-form cumulative entropy `1 / 4` of the standard uniform distribution function
`fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)` (`Set.projIcc (0 : ℝ) 1 zero_le_one`)
on `[0, 1]`. -/
theorem cumulativeEntropyFun_clampUnit :
    cumulativeEntropyFun (fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) = 1 / 4 := by
  rw [cumulativeEntropyFun_def]
  have h := setIntegral_Ioi_clampUnit_pow_mul_log 0
  simp only [zero_add, pow_one] at h
  rw [h]
  norm_num

/-- Closed-form cumulative entropy `2 / 9` of the squared standard uniform distribution function
`fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ^ 2` (`Set.projIcc (0 : ℝ) 1 zero_le_one`,
strictly below `2 * (1 / 4) = 1 / 2`). -/
theorem cumulativeEntropyFun_clampUnit_sq :
    cumulativeEntropyFun (fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ^ 2) =
      2 / 9 := by
  rw [cumulativeEntropyFun_sq_eq fun x _ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x).property.1]
  have h := setIntegral_Ioi_clampUnit_pow_mul_log 1
  norm_num at h ⊢
  linarith

/-! ### 3. Empirical Cumulative Entropy and Exact Order-Statistic Spacing Formulas -/

/-- The `(n + 1)`-sample *empirical cumulative entropy* of a sequence `x : ℕ → ℝ`, defined as the
cumulative entropy of `ProbabilityTheory.empiricalCdf x n`. -/
noncomputable def empiricalCumulativeEntropy (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  cumulativeEntropyFun (ProbabilityTheory.empiricalCdf x n)

/-- Definitional unfolding of `empiricalCumulativeEntropy`. -/
theorem empiricalCumulativeEntropy_def (x : ℕ → ℝ) (n : ℕ) :
    empiricalCumulativeEntropy x n = cumulativeEntropyFun (ProbabilityTheory.empiricalCdf x n) :=
  (rfl)

/-- Nonnegativity of the empirical cumulative entropy for every sequence `x` and index `n`. -/
theorem empiricalCumulativeEntropy_nonneg (x : ℕ → ℝ) (n : ℕ) :
    0 ≤ empiricalCumulativeEntropy x n := by
  rw [empiricalCumulativeEntropy_def, ProbabilityTheory.empiricalCdf_def]
  exact cumulativeEntropyFun_cdf_nonneg _

private lemma empiricalCdf_sub_one_eq_card_div {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    ProbabilityTheory.empiricalCdf x (n - 1) y =
      (((Finset.univ.filter fun k : Fin n ↦ x k ≤ y).card : ℕ) : ℝ) / (n : ℝ) := by
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [ProbabilityTheory.empiricalCdf_apply, hn1,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) (x i)) n,
    div_eq_inv_mul]
  congr 1
  simp [Set.indicator_apply]

/-- Below the minimum sample order statistic `X_{(1:n)}`, the `n`-sample empirical distribution
function `empiricalCdf x (n - 1)` vanishes identically. -/
theorem empiricalCdf_eq_zero_of_lt_orderStatistic_zero {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {y : ℝ} (hy : y < TauCeti.orderStatistic ⟨0, by omega⟩ (fun k : Fin n ↦ x k)) :
    ProbabilityTheory.empiricalCdf x (n - 1) y = 0 := by
  rw [empiricalCdf_sub_one_eq_card_div hn]
  have hle : ¬ TauCeti.orderStatistic ⟨0, by omega⟩ (fun k : Fin n ↦ x k) ≤ y := not_le.mpr hy
  rw [TauCeti.orderStatistic_le_iff] at hle
  dsimp only at hle
  have hc : (Finset.univ.filter fun k : Fin n ↦ x k ≤ y).card = 0 := by omega
  simp [hc]

/-- At or above the maximum sample order statistic `X_{(n:n)}`, the `n`-sample empirical
distribution function `empiricalCdf x (n - 1)` equals `1`. -/
theorem empiricalCdf_eq_one_of_orderStatistic_last_le {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {y : ℝ} (hy : TauCeti.orderStatistic ⟨n - 1, by omega⟩ (fun k : Fin n ↦ x k) ≤ y) :
    ProbabilityTheory.empiricalCdf x (n - 1) y = 1 := by
  rw [empiricalCdf_sub_one_eq_card_div hn]
  rw [TauCeti.orderStatistic_le_iff] at hy
  dsimp only at hy
  have hle : (Finset.univ.filter fun k : Fin n ↦ x k ≤ y).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun k : Fin n ↦ x k ≤ y)
  have hc : (Finset.univ.filter fun k : Fin n ↦ x k ≤ y).card = n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp [hc, hn0]

/-- On each half-open spacing interval `[X_{(j:n)}, X_{(j+1:n)})` (`1 ≤ j < n`), the `n`-sample
empirical distribution function `empiricalCdf x (n - 1)` takes the constant value `j / n`. -/
theorem empiricalCdf_eq_div_of_mem_Ico_orderStatistic {x : ℕ → ℝ} {n j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j < n) {y : ℝ}
    (hy : y ∈ Set.Ico
      (TauCeti.orderStatistic ⟨j - 1, by omega⟩ (fun k : Fin n ↦ x k))
      (TauCeti.orderStatistic ⟨j, hjn⟩ (fun k : Fin n ↦ x k))) :
    ProbabilityTheory.empiricalCdf x (n - 1) y = (j : ℝ) / (n : ℝ) := by
  have hn : 1 ≤ n := by omega
  rw [empiricalCdf_sub_one_eq_card_div hn]
  have h1 : j - 1 < (Finset.univ.filter fun k : Fin n ↦ x k ≤ y).card := by
    have h := (TauCeti.orderStatistic_le_iff ⟨j - 1, by omega⟩ (fun k : Fin n ↦ x k) y).mp hy.1
    simpa using h
  have h2 : ¬ j < (Finset.univ.filter fun k : Fin n ↦ x k ≤ y).card := by
    have h := (TauCeti.orderStatistic_le_iff ⟨j, hjn⟩ (fun k : Fin n ↦ x k) y).not.mp
      (not_le.mpr hy.2)
    simpa using h
  have hc : (Finset.univ.filter fun k : Fin n ↦ x k ≤ y).card = j := by omega
  simp [hc]

private lemma comp_empiricalCdf_eq_sum_indicator {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ → ℝ} (h0 : φ 0 = 0) (h1 : φ 1 = 0) (y : ℝ) :
    φ (ProbabilityTheory.empiricalCdf x (n - 1) y) =
      ∑ j : Fin (n - 1),
        (Set.Ico
          (TauCeti.orderStatistic ⟨j.val, by omega⟩ (fun k : Fin n ↦ x k))
          (TauCeti.orderStatistic ⟨j.val + 1, by omega⟩ (fun k : Fin n ↦ x k))).indicator
          (fun _ ↦ φ (((j.val + 1 : ℕ) : ℝ) / (n : ℝ))) y := by
  set v : Fin n → ℝ := fun k ↦ x k
  set c : ℕ := (Finset.univ.filter fun k : Fin n ↦ v k ≤ y).card
  have hc_le : c ≤ n := by
    simpa [c] using Finset.card_le_univ (Finset.univ.filter fun k : Fin n ↦ v k ≤ y)
  have hmem : ∀ j : Fin (n - 1),
      y ∈ Set.Ico (TauCeti.orderStatistic ⟨j.val, by omega⟩ v)
        (TauCeti.orderStatistic ⟨j.val + 1, by omega⟩ v) ↔ j.val + 1 = c := by
    intro j
    rw [Set.mem_Ico, ← not_le (b := y), TauCeti.orderStatistic_le_iff,
      TauCeti.orderStatistic_le_iff]
    change j.val < c ∧ ¬ (j.val + 1 < c) ↔ j.val + 1 = c
    omega
  rw [empiricalCdf_sub_one_eq_card_div hn]
  change φ ((c : ℝ) / (n : ℝ)) = _
  rcases eq_or_ne c 0 with hc0 | hc0
  · rw [hc0, Nat.cast_zero, zero_div, h0]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem ?_ _
    rw [hmem, hc0]
    omega
  · rcases eq_or_lt_of_le hc_le with hcn | hcn
    · have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [hcn, div_self hn0, h1]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem ?_ _
      rw [hmem, hcn]
      omega
    · let j₀ : Fin (n - 1) := ⟨c - 1, by omega⟩
      symm
      rw [Finset.sum_eq_single j₀]
      · have hj₀ : y ∈ Set.Ico (TauCeti.orderStatistic ⟨j₀.val, by omega⟩ v)
            (TauCeti.orderStatistic ⟨j₀.val + 1, by omega⟩ v) := by
          rw [hmem]
          dsimp [j₀]
          omega
        rw [Set.indicator_of_mem hj₀]
        have hcj₀ : j₀.val + 1 = c := by dsimp [j₀]; omega
        rw [hcj₀]
      · intro j _ hne
        refine Set.indicator_of_notMem ?_ _
        rw [hmem]
        intro hjc
        apply hne
        ext
        dsimp [j₀]
        omega
      · intro hj₀
        exact False.elim (hj₀ (Finset.mem_univ j₀))

private lemma setIntegral_Ioi_indicator_Ico_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (C : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), (Set.Ico a b).indicator (fun _ ↦ C) y = (b - a) * C := by
  rw [integral_indicator measurableSet_Ico, integral_const,
    Measure.restrict_restrict measurableSet_Ico, smul_eq_mul]
  congr 1
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hinter : Set.Ico (0 : ℝ) b ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) b := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
    rw [hinter, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le hab, sub_zero]
  · have hinter : Set.Ico a b ∩ Set.Ioi (0 : ℝ) = Set.Ico a b := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_lt_of_le ha_pos h.1⟩⟩
    rw [hinter, measureReal_restrict_apply_univ, Real.volume_real_Ico_of_le hab]

/-- **General order-statistic spacing integral formula**: for `n ≥ 1`, nonnegative sample entries
`0 ≤ x k` (`k < n`), and any function `φ : ℝ → ℝ` with `φ 0 = 0` and `φ 1 = 0`, the integral of
`φ (empiricalCdf x (n - 1) y)` over `(0, ∞)` equals the weighted spacing sum over `Fin (n - 1)`. -/
theorem integral_Ioi_comp_empiricalCdf {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx : ∀ k < n, 0 ≤ x k) {φ : ℝ → ℝ} (h0 : φ 0 = 0) (h1 : φ 1 = 0) :
    ∫ y in Set.Ioi (0 : ℝ), φ (ProbabilityTheory.empiricalCdf x (n - 1) y) =
      ∑ j : Fin (n - 1),
        (TauCeti.orderStatistic ⟨j.val + 1, by omega⟩ (fun k : Fin n ↦ x k) -
         TauCeti.orderStatistic ⟨j.val, by omega⟩ (fun k : Fin n ↦ x k)) *
          φ (((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  set v : Fin n → ℝ := fun k ↦ x k
  have hv_nn : ∀ i : Fin n, 0 ≤ TauCeti.orderStatistic i v := by
    intro i
    rw [TauCeti.orderStatistic_def]
    exact hx _ (Tuple.sort v i).isLt
  have hv_mono : Monotone fun i : Fin n ↦ TauCeti.orderStatistic i v := by
    simpa only [PaperLib.ProbabilityTheory.sortTuple_def] using
      PaperLib.ProbabilityTheory.monotone_sortTuple n v
  simp_rw [comp_empiricalCdf_eq_sum_indicator hn h0 h1]
  rw [integral_finset_sum_fun Finset.univ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact setIntegral_Ioi_indicator_Ico_of_nonneg (hv_nn ⟨j.val, by omega⟩)
      (hv_mono (Fin.mk_le_mk.mpr (Nat.le_succ j.val))) _
  · intro j _
    rw [integrable_indicator_iff measurableSet_Ico]
    refine integrableOn_const (hs := ?_)
    rw [Measure.restrict_apply measurableSet_Ico]
    exact (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      (measure_Ico_lt_top (μ := volume))).ne

/-- Equivalent formulation of `integral_Ioi_comp_empiricalCdf` summing over `j ∈ Finset.Ico 1 n`
using `1`-indexed sequence order statistics `PaperLib.ProbabilityTheory.seqOrderStatistic`. -/
theorem integral_Ioi_comp_empiricalCdf_eq_sum_Ico {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx : ∀ k < n, 0 ≤ x k) {φ : ℝ → ℝ} (h0 : φ 0 = 0) (h1 : φ 1 = 0) :
    ∫ y in Set.Ioi (0 : ℝ), φ (ProbabilityTheory.empiricalCdf x (n - 1) y) =
      ∑ j ∈ Finset.Ico 1 n,
        (PaperLib.ProbabilityTheory.seqOrderStatistic x n (j + 1) -
         PaperLib.ProbabilityTheory.seqOrderStatistic x n j) *
          φ ((j : ℝ) / (n : ℝ)) := by
  rw [integral_Ioi_comp_empiricalCdf hn hx h0 h1]
  refine Finset.sum_bij (fun (j : Fin (n - 1)) _ ↦ j.val + 1) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_Ico]
    exact ⟨by omega, by omega⟩
  · intro i _ j _ hij
    ext
    omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro j _
    rw [PaperLib.ProbabilityTheory.seqOrderStatistic_of_mem x ⟨by omega, by omega⟩,
      PaperLib.ProbabilityTheory.seqOrderStatistic_of_mem x ⟨by omega, by omega⟩]
    simp

/-- **Exact order-statistic spacing formula for empirical cumulative entropy**: for `n ≥ 1` and
nonnegative observations `0 ≤ x k` (`k < n`), `empiricalCumulativeEntropy x (n - 1)` equals the
weighted sum of consecutive order-statistic spacings `(X_{(j+2:n)} - X_{(j+1:n)})` over
`j : Fin (n - 1)`. -/
theorem empiricalCumulativeEntropy_eq_sum_spacings {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx : ∀ k < n, 0 ≤ x k) :
    empiricalCumulativeEntropy x (n - 1) =
      -∑ j : Fin (n - 1),
        (TauCeti.orderStatistic ⟨j.val + 1, by omega⟩ (fun k : Fin n ↦ x k) -
         TauCeti.orderStatistic ⟨j.val, by omega⟩ (fun k : Fin n ↦ x k)) *
          ((((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log (((j.val + 1 : ℕ) : ℝ) / (n : ℝ))) := by
  rw [empiricalCumulativeEntropy_def, cumulativeEntropyFun_def]
  congr 1
  exact integral_Ioi_comp_empiricalCdf hn hx (φ := fun u ↦ u * Real.log u) (by simp) (by simp)

/-- `Finset.Ico 1 n` formulation of `empiricalCumulativeEntropy_eq_sum_spacings` via
`PaperLib.ProbabilityTheory.seqOrderStatistic`. -/
theorem empiricalCumulativeEntropy_eq_sum_Ico_spacings {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx : ∀ k < n, 0 ≤ x k) :
    empiricalCumulativeEntropy x (n - 1) =
      -∑ j ∈ Finset.Ico 1 n,
        (PaperLib.ProbabilityTheory.seqOrderStatistic x n (j + 1) -
         PaperLib.ProbabilityTheory.seqOrderStatistic x n j) *
          (((j : ℝ) / (n : ℝ)) * Real.log ((j : ℝ) / (n : ℝ))) := by
  rw [empiricalCumulativeEntropy_def, cumulativeEntropyFun_def]
  congr 1
  exact integral_Ioi_comp_empiricalCdf_eq_sum_Ico hn hx (φ := fun u ↦ u * Real.log u)
    (by simp) (by simp)

/-- **Exact order-statistic spacing formula for squared empirical cumulative entropy**: for
`n ≥ 1` and `0 ≤ x k` (`k < n`), `cumulativeEntropyFun (fun y ↦ empiricalCdf x (n - 1) y ^ 2)`
evaluates to a finite spacing sum over `Fin (n - 1)`. -/
theorem empiricalCumulativeEntropy_sq_eq_sum_spacings {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx : ∀ k < n, 0 ≤ x k) :
    cumulativeEntropyFun (fun y ↦ ProbabilityTheory.empiricalCdf x (n - 1) y ^ 2) =
      -∑ j : Fin (n - 1),
        (TauCeti.orderStatistic ⟨j.val + 1, by omega⟩ (fun k : Fin n ↦ x k) -
         TauCeti.orderStatistic ⟨j.val, by omega⟩ (fun k : Fin n ↦ x k)) *
          ((((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 *
            Real.log ((((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2)) := by
  rw [cumulativeEntropyFun_def]
  congr 1
  exact integral_Ioi_comp_empiricalCdf hn hx (φ := fun u ↦ u ^ 2 * Real.log (u ^ 2))
    (by simp) (by simp)

/-- `Finset.Ico 1 n` formulation of `empiricalCumulativeEntropy_sq_eq_sum_spacings` via
`PaperLib.ProbabilityTheory.seqOrderStatistic`. -/
theorem empiricalCumulativeEntropy_sq_eq_sum_Ico_spacings {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx : ∀ k < n, 0 ≤ x k) :
    cumulativeEntropyFun (fun y ↦ ProbabilityTheory.empiricalCdf x (n - 1) y ^ 2) =
      -∑ j ∈ Finset.Ico 1 n,
        (PaperLib.ProbabilityTheory.seqOrderStatistic x n (j + 1) -
         PaperLib.ProbabilityTheory.seqOrderStatistic x n j) *
          (((j : ℝ) / (n : ℝ)) ^ 2 * Real.log (((j : ℝ) / (n : ℝ)) ^ 2)) := by
  rw [cumulativeEntropyFun_def]
  congr 1
  exact integral_Ioi_comp_empiricalCdf_eq_sum_Ico hn hx (φ := fun u ↦ u ^ 2 * Real.log (u ^ 2))
    (by simp) (by simp)

private lemma one_sub_empiricalCdf_eq_sum_indicator_Iio {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (y : ℝ) :
    1 - ProbabilityTheory.empiricalCdf x (n - 1) y =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (Set.Iio (x k)).indicator (1 : ℝ → ℝ) y := by
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [ProbabilityTheory.empiricalCdf_apply, hn1]
  have h1 : (1 : ℝ) = (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, (1 : ℝ) := by
    simp [hn0]
  conv_lhs => rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hxy : x k ≤ y
  · have hxy' : x k ∈ Set.Iic y := hxy
    have hyx' : y ∉ Set.Iio (x k) := not_lt.mpr hxy
    rw [Set.indicator_of_mem hxy', Set.indicator_of_notMem hyx', Pi.one_apply, sub_self]
  · have hxy' : x k ∉ Set.Iic y := hxy
    have hyx' : y ∈ Set.Iio (x k) := lt_of_not_ge hxy
    rw [Set.indicator_of_notMem hxy', Set.indicator_of_mem hyx', Pi.one_apply, sub_zero]

/-- For every `n ≥ 1` and sequence `x : ℕ → ℝ`, the empirical survival function
`1 - empiricalCdf x (n - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_one_sub_empiricalCdf (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun y ↦ 1 - ProbabilityTheory.empiricalCdf x (n - 1) y) (Set.Ioi 0) volume := by
  simp_rw [one_sub_empiricalCdf_eq_sum_indicator_Iio hn]
  refine Integrable.const_mul (integrable_finset_sum_fun _ fun k _ ↦ ?_) _
  rw [integrable_indicator_iff measurableSet_Iio]
  refine integrableOn_const (hs := ?_)
  rw [Measure.restrict_apply measurableSet_Iio]
  have hsub : Set.Iio (x k) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (x k) := by
    ext y
    simp [and_comm]
  rw [hsub]
  exact (measure_Ioo_lt_top (μ := volume)).ne

/-- For `n ≥ 1` and nonnegative entries `0 ≤ x k` (`k < n`), the tail integral of the empirical
survival function over `(0, ∞)` equals the sample mean `n⁻¹ ∑_{k < n} x_k`. -/
theorem integral_Ioi_one_sub_empiricalCdf {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx : ∀ k < n, 0 ≤ x k) :
    ∫ y in Set.Ioi (0 : ℝ), (1 - ProbabilityTheory.empiricalCdf x (n - 1) y) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k := by
  simp_rw [one_sub_empiricalCdf_eq_sum_indicator_Iio hn]
  rw [integral_const_mul, integral_finset_sum_fun]
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [integral_indicator measurableSet_Iio, Pi.one_def, integral_const,
      Measure.restrict_restrict measurableSet_Iio, smul_eq_mul, mul_one]
    have hsub : Set.Iio (x k) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (x k) := by
      ext y
      simp [and_comm]
    rw [hsub, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le (hx k hk), sub_zero]
  · intro k _
    rw [integrable_indicator_iff measurableSet_Iio]
    refine integrableOn_const (hs := ?_)
    rw [Measure.restrict_apply measurableSet_Iio]
    have hsub : Set.Iio (x k) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (x k) := by
      ext y
      simp [and_comm]
    rw [hsub]
    exact (measure_Ioo_lt_top (μ := volume)).ne

/-! ### 4. Tail-Expectation Formula, Pratt's Lemma, and Strong Consistency -/

private lemma one_sub_cdf_eq_measureReal_Ioi (Q : Measure ℝ) [IsProbabilityMeasure Q] (y : ℝ) :
    1 - ProbabilityTheory.cdf Q y = Q.real (Set.Ioi y) := by
  rw [ProbabilityTheory.cdf_eq_real]
  have hcompl : (Set.Iic y)ᶜ = Set.Ioi y := Set.compl_Iic
  rw [← hcompl, measureReal_compl measurableSet_Iic]
  simp

/-- For a probability measure `Q` on `ℝ` supported on `[0, ∞)` with integrable identity, the
survival function `y ↦ 1 - cdf Q y` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_one_sub_cdf {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h0 : Q (Set.Iio 0) = 0) (hint : Integrable id Q) :
    IntegrableOn (fun y ↦ 1 - ProbabilityTheory.cdf Q y) (Set.Ioi 0) volume := by
  have hnn : 0 ≤ᵐ[Q] (id : ℝ → ℝ) := by
    change ∀ᵐ y ∂Q, 0 ≤ y
    rw [ae_iff]
    have hset : {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 := by ext y; simp
    rw [hset]
    exact h0
  have hmeas : Measurable fun y : ℝ ↦ 1 - ProbabilityTheory.cdf Q y :=
    measurable_const.sub (ProbabilityTheory.monotone_cdf Q).measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq :
      ∫⁻ y in Set.Ioi (0 : ℝ), ‖1 - ProbabilityTheory.cdf Q y‖ₑ =
        ∫⁻ y in Set.Ioi (0 : ℝ), Q {a : ℝ | y < a} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [Real.eNorm_eq_ofReal (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one Q y)),
      one_sub_cdf_eq_measureReal_Ioi, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top Q _)]
    rfl
  have hlc := MeasureTheory.lintegral_eq_lintegral_meas_lt Q hnn aemeasurable_id
  simp only [id_eq] at hlc
  rw [heq, ← hlc]
  exact hint.lintegral_lt_top

/-- **Tail-integral expectation formula**: for a probability measure `Q` on `ℝ` with
`Q ((-∞, 0)) = 0` and integrable identity, `∫_{0}^{∞} (1 - cdf Q y) dy = ∫ y dQ(y)`. -/
theorem integral_Ioi_one_sub_cdf_eq_integral {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h0 : Q (Set.Iio 0) = 0) (hint : Integrable id Q) :
    ∫ y in Set.Ioi (0 : ℝ), (1 - ProbabilityTheory.cdf Q y) = ∫ y, y ∂Q := by
  have hnn : 0 ≤ᵐ[Q] (id : ℝ → ℝ) := by
    change ∀ᵐ y ∂Q, 0 ≤ y
    rw [ae_iff]
    have hset : {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 := by ext y; simp
    rw [hset]
    exact h0
  have hlc := hint.integral_eq_integral_meas_lt hnn
  simp only [id_eq] at hlc
  rw [hlc]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [one_sub_cdf_eq_measureReal_Ioi]
  rfl

/-- For a probability measure `Q` on `ℝ` supported on `[0, ∞)` with finite first moment, the
cumulative entropy integrand `cdf Q * log (cdf Q)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_cdf_mul_log {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h0 : Q (Set.Iio 0) = 0) (hint : Integrable id Q) :
    IntegrableOn (fun y ↦ ProbabilityTheory.cdf Q y * Real.log (ProbabilityTheory.cdf Q y))
      (Set.Ioi 0) volume := by
  have hmeas :
      AEStronglyMeasurable
        (fun y ↦ ProbabilityTheory.cdf Q y * Real.log (ProbabilityTheory.cdf Q y))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Real.continuous_mul_log.measurable.comp
      (ProbabilityTheory.monotone_cdf Q).measurable).aestronglyMeasurable
  refine (integrableOn_Ioi_one_sub_cdf h0 hint).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
  have hyIcc : ProbabilityTheory.cdf Q y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ProbabilityTheory.cdf_nonneg Q y, ProbabilityTheory.cdf_le_one Q y⟩
  rw [Real.norm_eq_abs, abs_of_nonpos (neg_nonneg.mp (neg_mul_log_nonneg_of_mem_Icc hyIcc))]
  exact neg_mul_log_le_one_sub hyIcc

/-- For a probability measure `Q` on `ℝ` supported on `[0, ∞)` with finite mean, its cumulative
entropy is bounded above by its expectation: `cumulativeEntropyFun (cdf Q) ≤ ∫ y, y ∂Q`. -/
theorem cumulativeEntropyFun_cdf_le_integral {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h0 : Q (Set.Iio 0) = 0) (hint : Integrable id Q) :
    cumulativeEntropyFun (ProbabilityTheory.cdf Q) ≤ ∫ y, y ∂Q := by
  rw [cumulativeEntropyFun_def, ← integral_neg, ← integral_Ioi_one_sub_cdf_eq_integral h0 hint]
  refine setIntegral_mono_on (integrableOn_Ioi_cdf_mul_log h0 hint).neg
    (integrableOn_Ioi_one_sub_cdf h0 hint) measurableSet_Ioi fun y _ ↦ ?_
  exact neg_mul_log_le_one_sub ⟨ProbabilityTheory.cdf_nonneg Q y,
    ProbabilityTheory.cdf_le_one Q y⟩

/-- **Pratt's lemma (generalized dominated convergence)**: if `0 ≤ f n ≤ g n` almost everywhere,
`f n → f₀` and `g n → g₀` almost everywhere, `g n` and `g₀` are integrable, and `∫ g n → ∫ g₀`,
then `∫ f n → ∫ f₀`. -/
theorem tendsto_integral_of_dominated_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : ℕ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg_int : ∀ n, Integrable (g n) μ)
    (hg₀_int : Integrable g₀ μ)
    (h0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hle : ∀ n, ∀ᵐ x ∂μ, f n x ≤ g n x)
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)))
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x)))
    (hg_int_lim : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) := by
  have h_ae : ∀ᵐ x ∂μ, (∀ n, 0 ≤ f n x ∧ f n x ≤ g n x) ∧
      0 ≤ f₀ x ∧ f₀ x ≤ g₀ x ∧
      Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)) ∧
      Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x)) := by
    filter_upwards [ae_all_iff.mpr h0, ae_all_iff.mpr hle, hf_lim, hg_lim] with x hx0 hxle hfx hgx
    refine ⟨fun n ↦ ⟨hx0 n, hxle n⟩, ?_, ?_, hfx, hgx⟩
    · exact ge_of_tendsto' hfx hx0
    · exact le_of_tendsto_of_tendsto hfx hgx (Eventually.of_forall hxle)
  have hf_int : ∀ n, Integrable (f n) μ := by
    intro n
    refine (hg_int n).mono' (hf_meas n) ?_
    filter_upwards [h0 n, hle n] with x hx0 hxle
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hxle
  let w : ℕ → α → ℝ := fun n x ↦ max (g₀ x - g n x) 0
  have hw_meas : ∀ n, AEStronglyMeasurable (w n) μ := fun n ↦
    (hg₀_int.aestronglyMeasurable.sub (hg_int n).aestronglyMeasurable).sup
      aestronglyMeasurable_const
  have hw_bound : ∀ n, ∀ᵐ x ∂μ, ‖w n x‖ ≤ g₀ x := by
    intro n
    filter_upwards [h_ae] with x hx
    have hgn : 0 ≤ g n x := (hx.1 n).1.trans (hx.1 n).2
    have hg0 : 0 ≤ g₀ x := hx.2.1.trans hx.2.2.1
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) hg0
  have hw_int : ∀ n, Integrable (w n) μ := fun n ↦ hg₀_int.mono' (hw_meas n) (hw_bound n)
  have hw_tendsto : Tendsto (fun n ↦ ∫ x, w n x ∂μ) atTop (𝓝 0) := by
    have h0_int : (0 : ℝ) = ∫ _x : α, (0 : ℝ) ∂μ := by simp
    rw [h0_int]
    refine tendsto_integral_of_dominated_convergence g₀ hw_meas hg₀_int hw_bound ?_
    filter_upwards [h_ae] with x hx
    have hlim : Tendsto (fun n ↦ max (g₀ x - g n x) 0) atTop (𝓝 (max (g₀ x - g₀ x) 0)) :=
      (tendsto_const_nhds.sub hx.2.2.2.2).max tendsto_const_nhds
    simpa [w] using hlim
  let u : ℕ → α → ℝ := fun n x ↦ max (g n x - g₀ x) 0
  have hu_eq : ∀ n x, u n x = (g n x - g₀ x) + w n x := by
    intro n x
    dsimp [u, w]
    rcases le_total (g₀ x) (g n x) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), add_zero]
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have hu_int : ∀ n, Integrable (u n) μ := by
    intro n
    have hfun : u n = fun x ↦ (g n x - g₀ x) + w n x := funext (hu_eq n)
    rw [hfun]
    exact ((hg_int n).sub hg₀_int).add (hw_int n)
  have hu_tendsto : Tendsto (fun n ↦ ∫ x, u n x ∂μ) atTop (𝓝 0) := by
    have hfun : (fun n ↦ ∫ x, u n x ∂μ) =
        fun n ↦ (∫ x, g n x ∂μ - ∫ x, g₀ x ∂μ) + ∫ x, w n x ∂μ := by
      ext n
      simp_rw [hu_eq n]
      rw [integral_add (f := fun x ↦ g n x - g₀ x) (g := w n) ((hg_int n).sub hg₀_int) (hw_int n),
        integral_sub (hg_int n) hg₀_int]
    rw [hfun, show (0 : ℝ) = (∫ x, g₀ x ∂μ - ∫ x, g₀ x ∂μ) + 0 by ring]
    exact (hg_int_lim.sub tendsto_const_nhds).add hw_tendsto
  let z : ℕ → α → ℝ := fun n x ↦ min (f n x) (g₀ x)
  have hz_meas : ∀ n, AEStronglyMeasurable (z n) μ := fun n ↦
    (hf_meas n).inf hg₀_int.aestronglyMeasurable
  have hz_bound : ∀ n, ∀ᵐ x ∂μ, ‖z n x‖ ≤ g₀ x := by
    intro n
    filter_upwards [h_ae] with x hx
    have hg0 : 0 ≤ g₀ x := hx.2.1.trans hx.2.2.1
    have hzn : 0 ≤ z n x := le_min (hx.1 n).1 hg0
    rw [Real.norm_eq_abs, abs_of_nonneg hzn]
    exact min_le_right _ _
  have hz_int : ∀ n, Integrable (z n) μ := fun n ↦ hg₀_int.mono' (hz_meas n) (hz_bound n)
  have hz_tendsto : Tendsto (fun n ↦ ∫ x, z n x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g₀ hz_meas hg₀_int hz_bound ?_
    filter_upwards [h_ae] with x hx
    have hlim : Tendsto (fun n ↦ min (f n x) (g₀ x)) atTop (𝓝 (min (f₀ x) (g₀ x))) :=
      hx.2.2.2.1.min tendsto_const_nhds
    simpa [z, min_eq_left hx.2.2.1] using hlim
  have hrem_tendsto : Tendsto (fun n ↦ ∫ x, (f n x - z n x) ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_tendsto
      (fun n ↦ ?_) (fun n ↦ ?_)
    · refine integral_nonneg_of_ae ?_
      filter_upwards [h_ae] with x _
      dsimp [z]
      linarith [min_le_left (f n x) (g₀ x)]
    · refine integral_mono_ae ((hf_int n).sub (hz_int n)) (hu_int n) ?_
      filter_upwards [h_ae] with x hx
      dsimp [z, u]
      have hfg : f n x ≤ g n x := (hx.1 n).2
      rcases le_total (f n x) (g₀ x) with h | h
      · rw [min_eq_left h, sub_self]
        exact le_max_right _ _
      · rw [min_eq_right h]
        exact le_trans (by linarith) (le_max_left _ _)
  have hdecomp : (fun n ↦ ∫ x, f n x ∂μ) =
      fun n ↦ ∫ x, z n x ∂μ + ∫ x, (f n x - z n x) ∂μ := by
    ext n
    rw [← integral_add (f := z n) (g := fun x ↦ f n x - z n x) (hz_int n)
      ((hf_int n).sub (hz_int n))]
    congr 1
    ext x
    ring
  rw [hdecomp, ← add_zero (∫ x, f₀ x ∂μ)]
  exact hz_tendsto.add hrem_tendsto

private lemma tendsto_empiricalCdf_pointwise_of_sSup {x : ℕ → ℝ} {Q : Measure ℝ}
    (hks : Tendsto
      (fun n : ℕ ↦ sSup (Set.range fun t : ℝ ↦
        |ProbabilityTheory.empiricalCdf x n t - ProbabilityTheory.cdf Q t|))
      atTop (𝓝 0))
    (y : ℝ) :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.empiricalCdf x n y) atTop
      (𝓝 (ProbabilityTheory.cdf Q y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hks
    (fun n ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  refine le_csSup ⟨1, ?_⟩ (Set.mem_range_self y)
  rintro _ ⟨t, rfl⟩
  have h1 : 0 ≤ ProbabilityTheory.empiricalCdf x n t := by
    rw [ProbabilityTheory.empiricalCdf_def]
    exact ProbabilityTheory.cdf_nonneg _ t
  have h2 : ProbabilityTheory.empiricalCdf x n t ≤ 1 := by
    rw [ProbabilityTheory.empiricalCdf_def]
    exact ProbabilityTheory.cdf_le_one _ t
  have h3 : 0 ≤ ProbabilityTheory.cdf Q t := ProbabilityTheory.cdf_nonneg Q t
  have h4 : ProbabilityTheory.cdf Q t ≤ 1 := ProbabilityTheory.cdf_le_one Q t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_integral_Ioi_comp_empiricalCdf_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (h0 : Q (Set.Iio 0) = 0)
    (hint : Integrable (X 0) P) {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {C : ℝ}
    (hφ_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ u)
    (hφ_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, φ u ≤ C * (1 - u)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ∫ y in Set.Ioi (0 : ℝ), φ (ProbabilityTheory.empiricalCdf (fun i ↦ X i ω) n y))
      atTop (𝓝 (∫ y in Set.Ioi (0 : ℝ), φ (ProbabilityTheory.cdf Q y))) := by
  have hQ_int : Integrable id Q := by
    rw [← hmap 0, integrable_map_measure aestronglyMeasurable_id (hX 0).aemeasurable]
    exact hint
  have hQ_mean : ∫ y, y ∂Q = ∫ ω, X 0 ω ∂P := by
    rw [← hmap 0]
    simpa using integral_map (hX 0).aemeasurable aestronglyMeasurable_id
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have hae_nn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    have hpre : {ω : Ω | ¬ 0 ≤ X i ω} = X i ⁻¹' Set.Iio 0 := by
      ext ω
      simp [not_le]
    rw [hpre, ← Measure.map_apply (hX i) measurableSet_Iio, hmap i]
    exact h0
  have hgc := ProbabilityTheory.tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hX hmap hindep
  have hslln := ProbabilityTheory.strong_law_ae_real X hint hindep hident
  filter_upwards [hae_nn, hgc, hslln] with ω hω_nn hω_gc hω_slln
  let x : ℕ → ℝ := fun i ↦ X i ω
  have hpt : ∀ y : ℝ, Tendsto (fun n ↦ ProbabilityTheory.empiricalCdf x n y) atTop
      (𝓝 (ProbabilityTheory.cdf Q y)) :=
    tendsto_empiricalCdf_pointwise_of_sSup hω_gc
  have hIcc : ∀ n y, ProbabilityTheory.empiricalCdf x n y ∈ Set.Icc (0 : ℝ) 1 := by
    intro n y
    rw [ProbabilityTheory.empiricalCdf_def]
    exact ⟨ProbabilityTheory.cdf_nonneg _ y, ProbabilityTheory.cdf_le_one _ y⟩
  refine tendsto_integral_of_dominated_tendsto
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun n y ↦ φ (ProbabilityTheory.empiricalCdf x n y))
    (g := fun n y ↦ C * (1 - ProbabilityTheory.empiricalCdf x n y))
    (f₀ := fun y ↦ φ (ProbabilityTheory.cdf Q y))
    (g₀ := fun y ↦ C * (1 - ProbabilityTheory.cdf Q y))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (hφ_cont.measurable.comp
      (ProbabilityTheory.empiricalCdf x n).mono.measurable).aestronglyMeasurable
  · intro n
    exact (integrableOn_Ioi_one_sub_empiricalCdf x (Nat.le_add_left 1 n)).const_mul C
  · exact (integrableOn_Ioi_one_sub_cdf h0 hQ_int).const_mul C
  · exact fun n ↦ Eventually.of_forall fun y ↦ hφ_nn _ (hIcc n y)
  · exact fun n ↦ Eventually.of_forall fun y ↦ hφ_le _ (hIcc n y)
  · exact Eventually.of_forall fun y ↦ (hφ_cont.tendsto _).comp (hpt y)
  · exact Eventually.of_forall fun y ↦ tendsto_const_nhds.mul (tendsto_const_nhds.sub (hpt y))
  · simp_rw [integral_const_mul]
    rw [integral_Ioi_one_sub_cdf_eq_integral h0 hQ_int, hQ_mean]
    refine tendsto_const_nhds.mul ?_
    have htail : (fun n : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), (1 - ProbabilityTheory.empiricalCdf x n y)) =
        fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1), X i ω) / ((n + 1 : ℕ) : ℝ) := by
      ext n
      have h := integral_Ioi_one_sub_empiricalCdf (x := x) (n := n + 1) (Nat.le_add_left 1 n)
        (fun k _ ↦ hω_nn k)
      simpa [div_eq_inv_mul] using h
    rw [htail]
    exact hω_slln.comp (tendsto_add_atTop_nat 1)

/-- **Strong consistency of empirical cumulative entropy**: for a pairwise independent sequence
`X : ℕ → Ω → ℝ` of measurable random variables with common marginal law `Q` supported on `[0, ∞)`
(`Q ((-∞, 0)) = 0`) and `X 0` integrable, `empiricalCumulativeEntropy (fun i ↦ X i ω) n` converges
almost surely to `cumulativeEntropyFun (cdf Q)` as `n → ∞`. -/
theorem tendsto_empiricalCumulativeEntropy_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (h0 : Q (Set.Iio 0) = 0)
    (hint : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalCumulativeEntropy (fun i ↦ X i ω) n)
      atTop (𝓝 (cumulativeEntropyFun (ProbabilityTheory.cdf Q))) := by
  have h := tendsto_integral_Ioi_comp_empiricalCdf_ae hX hmap hindep h0 hint
    (φ := fun u ↦ -(u * Real.log u)) Real.continuous_mul_log.neg (C := 1)
    (fun _ hu ↦ neg_mul_log_nonneg_of_mem_Icc hu)
    (fun _ hu ↦ by simpa only [one_mul] using neg_mul_log_le_one_sub hu)
  filter_upwards [h] with ω hω
  simpa only [empiricalCumulativeEntropy_def, cumulativeEntropyFun_def, integral_neg] using hω

/-- Pointwise-nonnegative specialization of `tendsto_empiricalCumulativeEntropy_ae` when
`0 ≤ X i ω` holds for every `i` and `ω`. -/
theorem tendsto_empiricalCumulativeEntropy_ae_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (hnn : ∀ i ω, 0 ≤ X i ω)
    (hint : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalCumulativeEntropy (fun i ↦ X i ω) n)
      atTop (𝓝 (cumulativeEntropyFun (ProbabilityTheory.cdf Q))) := by
  refine tendsto_empiricalCumulativeEntropy_ae hX hmap hindep ?_ hint
  rw [← hmap 0, Measure.map_apply (hX 0) measurableSet_Iio]
  have hempty : X 0 ⁻¹' Set.Iio (0 : ℝ) = ∅ := by
    ext ω
    simp [not_lt_of_ge (hnn 0 ω)]
  simp [hempty]

/-- Canonical countable-product specialization of `tendsto_empiricalCumulativeEntropy_ae` on
`Measure.infinitePi (fun _ : ℕ ↦ Q)` for any probability law `Q` on `[0, ∞)` with finite mean. -/
theorem tendsto_empiricalCumulativeEntropy_infinitePi_ae (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (h0 : Q (Set.Iio 0) = 0) (hint : Integrable id Q) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun n ↦ empiricalCumulativeEntropy x n)
        atTop (𝓝 (cumulativeEntropyFun (ProbabilityTheory.cdf Q))) := by
  have hmap : ∀ i : ℕ, (Measure.infinitePi fun _ : ℕ ↦ Q).map (fun x : ℕ → ℝ ↦ x i) = Q :=
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).map_eq
  have hint0 : Integrable (fun x : ℕ → ℝ ↦ x 0) (Measure.infinitePi fun _ : ℕ ↦ Q) := by
    have hi : Integrable id ((Measure.infinitePi fun _ : ℕ ↦ Q).map (fun x : ℕ → ℝ ↦ x 0)) := by
      rw [hmap 0]; exact hint
    exact (integrable_map_measure aestronglyMeasurable_id
      (measurable_pi_apply 0).aemeasurable).mp hi
  exact tendsto_empiricalCumulativeEntropy_ae (fun i ↦ measurable_pi_apply i) hmap
    (fun _ _ hij ↦ (ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ Q) (X := fun _ (u : ℝ) ↦ u) (fun _ ↦ measurable_id)).indepFun hij)
    h0 hint0

/-- **Strong consistency of squared empirical cumulative entropy**: under the hypotheses of
`tendsto_empiricalCumulativeEntropy_ae`,
`cumulativeEntropyFun (fun y ↦ empiricalCdf (X · ω) n y ^ 2)` converges almost surely to
`cumulativeEntropyFun (fun y ↦ cdf Q y ^ 2)` as `n → ∞`. -/
theorem tendsto_empiricalCumulativeEntropy_sq_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (h0 : Q (Set.Iio 0) = 0)
    (hint : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ cumulativeEntropyFun
        (fun y ↦ ProbabilityTheory.empiricalCdf (fun i ↦ X i ω) n y ^ 2))
      atTop (𝓝 (cumulativeEntropyFun (fun y ↦ ProbabilityTheory.cdf Q y ^ 2))) := by
  have h := tendsto_integral_Ioi_comp_empiricalCdf_ae hX hmap hindep h0 hint
    (φ := fun u ↦ -(u ^ 2 * Real.log (u ^ 2)))
    (Real.continuous_mul_log.comp (continuous_pow 2)).neg (C := 2)
    (fun u hu ↦ neg_mul_log_nonneg_of_mem_Icc ⟨sq_nonneg _, pow_le_one₀ hu.1 hu.2⟩)
    (fun u hu ↦ by
      have hb := neg_mul_log_le_one_sub (u := u ^ 2) ⟨sq_nonneg _, pow_le_one₀ hu.1 hu.2⟩
      nlinarith [hu.1, hu.2])
  filter_upwards [h] with ω hω
  simpa only [cumulativeEntropyFun_def, integral_neg] using hω

/-- Pointwise-nonnegative specialization of `tendsto_empiricalCumulativeEntropy_sq_ae` when
`0 ≤ X i ω` holds for every `i` and `ω`. -/
theorem tendsto_empiricalCumulativeEntropy_sq_ae_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (hnn : ∀ i ω, 0 ≤ X i ω)
    (hint : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ cumulativeEntropyFun
        (fun y ↦ ProbabilityTheory.empiricalCdf (fun i ↦ X i ω) n y ^ 2))
      atTop (𝓝 (cumulativeEntropyFun (fun y ↦ ProbabilityTheory.cdf Q y ^ 2))) := by
  refine tendsto_empiricalCumulativeEntropy_sq_ae hX hmap hindep ?_ hint
  rw [← hmap 0, Measure.map_apply (hX 0) measurableSet_Iio]
  have hempty : X 0 ⁻¹' Set.Iio (0 : ℝ) = ∅ := by
    ext ω
    simp [not_lt_of_ge (hnn 0 ω)]
  simp [hempty]

/-- Canonical countable-product specialization of `tendsto_empiricalCumulativeEntropy_sq_ae` on
`Measure.infinitePi (fun _ : ℕ ↦ Q)` for any probability law `Q` on `[0, ∞)` with finite mean. -/
theorem tendsto_empiricalCumulativeEntropy_sq_infinitePi_ae
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (h0 : Q (Set.Iio 0) = 0) (hint : Integrable id Q) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun n ↦ cumulativeEntropyFun (fun y ↦ ProbabilityTheory.empiricalCdf x n y ^ 2))
        atTop (𝓝 (cumulativeEntropyFun (fun y ↦ ProbabilityTheory.cdf Q y ^ 2))) := by
  have hmap : ∀ i : ℕ, (Measure.infinitePi fun _ : ℕ ↦ Q).map (fun x : ℕ → ℝ ↦ x i) = Q :=
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).map_eq
  have hint0 : Integrable (fun x : ℕ → ℝ ↦ x 0) (Measure.infinitePi fun _ : ℕ ↦ Q) := by
    have hi : Integrable id ((Measure.infinitePi fun _ : ℕ ↦ Q).map (fun x : ℕ → ℝ ↦ x 0)) := by
      rw [hmap 0]; exact hint
    exact (integrable_map_measure aestronglyMeasurable_id
      (measurable_pi_apply 0).aemeasurable).mp hi
  exact tendsto_empiricalCumulativeEntropy_sq_ae (fun i ↦ measurable_pi_apply i) hmap
    (fun _ _ hij ↦ (ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ Q) (X := fun _ (u : ℝ) ↦ u) (fun _ ↦ measurable_id)).indepFun hij)
    h0 hint0

end InformationTheory
