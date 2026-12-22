module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.ReferenceTriangle
public import PaperLib.InformationTheory.KullbackLeibler.SecondMomentRatio
public import PaperLib.Statistics.Bayesian.CredibleConfidence
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Cover
public import TauCeti.Probability.Moments.Pi

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Finite-Space Bayesian Posterior Contraction via Le Cam Hellinger Tests

Non-asymptotic and sequential Bayesian posterior contraction on finite discrete sample spaces over
general parameter spaces `Θ` and priors `π`: `InformationTheory.hellingerMetric` inequalities,
`ProbabilityTheory.klVariation`, `klBall`, `klDiv_ne_top_iff_of_finite`, `iidProductMeasure`,
`iidProductKernel`, Le Cam tests (`leCamFactor`, `leCamProductTest`, `IsHellingerCover`,
`leCamUnionTest`), contraction and tail bounds, sequential asymptotic contraction, and two
Bernoulli witnesses on `Bool`.

## References

* Sunrit Chakraborty, Rayleigh Lei, XuanLong Nguyen, *Learning topic hierarchies by
  tree-directed latent variable models*, arXiv:2408.14327 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Statistical Hellinger metric (`InformationTheory`) -/
namespace InformationTheory
section HellingerMetric
variable {α : Type*} [MeasurableSpace α]

theorem hellingerMetric_sq (μ ν : Measure α) : hellingerMetric μ ν ^ 2 = hellingerSq μ ν / 2 := by
  linarith [two_mul_sq_hellingerMetric μ ν]

theorem hellingerMetric_sq_le_half_tvDist (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : hellingerMetric μ ν ^ 2 ≤ tvDist μ ν / 2 :=
  hellingerMetric_sq μ ν ▸ div_le_div_of_nonneg_right (hellingerSq_le_tvDist μ ν) zero_le_two

/-- Le Cam lower bound `tvDist μ ν / 2 ≤ √2 * hellingerMetric μ ν` on probability measures. -/
theorem statTV_le_sqrt_two_mul_hellingerMetric (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : tvDist μ ν / 2 ≤ √2 * hellingerMetric μ ν := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 2) (hellingerMetric_nonneg μ ν))
  rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, hellingerMetric_sq]
  nlinarith [tvDist_sq_le_hellingerSq_mul_four_sub μ ν, hellingerSq_nonneg μ ν]

/-- For finite measures, `ENNReal.ofReal (hellingerMetric μ ν ^ 2) ≤ klDiv μ ν / 2`. -/
theorem hellingerMetric_sq_le_half_klDiv (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : ENNReal.ofReal (hellingerMetric μ ν ^ 2) ≤ klDiv μ ν / 2 := by
  rw [hellingerMetric_sq, ENNReal.ofReal_div_of_pos zero_lt_two,
    show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
  exact ENNReal.div_le_div_right (ofReal_hellingerSq_le_klDiv μ ν) 2

theorem hellingerMetric_sq_le_half_toReal_klDiv {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    hellingerMetric μ ν ^ 2 ≤ (klDiv μ ν).toReal / 2 := by
  have h := ENNReal.toReal_mono (ENNReal.div_ne_top hfin two_ne_zero)
    (hellingerMetric_sq_le_half_klDiv μ ν)
  rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_div, ENNReal.toReal_ofNat] at h
end HellingerMetric
end InformationTheory

/-! ### KL variation, KL balls, and finite-space characterizations (`ProbabilityTheory`) -/
namespace ProbabilityTheory
section KLVariationAndBall
variable {α : Type*} [MeasurableSpace α]

/-- KL variation $V(\mu \parallel \nu) = \mathrm{Var}_\mu(\log(\mathrm{d}\mu/\mathrm{d}\nu))$. -/
@[expose] noncomputable def klVariation (μ ν : Measure α) : ℝ := variance (llr μ ν) μ

theorem klVariation_def (μ ν : Measure α) : klVariation μ ν = variance (llr μ ν) μ := rfl

theorem klVariation_nonneg (μ ν : Measure α) : 0 ≤ klVariation μ ν := variance_nonneg _ _

@[simp, grind =] theorem klVariation_self (μ : Measure α) [SigmaFinite μ] :
    klVariation μ μ = 0 := by rw [klVariation_def, variance_congr (llr_self μ), variance_zero]

/-- Integral formula for `klVariation μ ν` on probability measures with `klDiv μ ν ≠ ∞`. -/
theorem klVariation_eq_integral {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞) : klVariation μ ν = ∫ x, (llr μ ν x - (klDiv μ ν).toReal) ^ 2 ∂μ := by
  rw [klVariation_def, variance_eq_integral (measurable_llr μ ν).aemeasurable,
    toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.mp hfin).1 (by simp)]

theorem klVariation_le_integral_sq (μ ν : Measure α) [IsProbabilityMeasure μ] :
    klVariation μ ν ≤ ∫ x, llr μ ν x ^ 2 ∂μ :=
  variance_le_expectation_sq (measurable_llr μ ν).aestronglyMeasurable

/-- The $L^2$-guarded Kullback--Leibler neighborhood around `μ` of radius `ε`. -/
@[expose] def klBall (μ : Measure α) (ε : ℝ) : Set (Measure α) :=
  {ν | IsProbabilityMeasure ν ∧ klDiv μ ν ≠ ∞ ∧ MemLp (llr μ ν) 2 μ ∧
    (klDiv μ ν).toReal ≤ ε ^ 2 ∧ klVariation μ ν ≤ ε ^ 2}

theorem klBall_def (μ : Measure α) (ε : ℝ) :
    klBall μ ε = {ν | IsProbabilityMeasure ν ∧ klDiv μ ν ≠ ∞ ∧ MemLp (llr μ ν) 2 μ ∧
      (klDiv μ ν).toReal ≤ ε ^ 2 ∧ klVariation μ ν ≤ ε ^ 2} := rfl

@[simp, grind =] theorem mem_klBall_iff {μ ν : Measure α} {ε : ℝ} :
    ν ∈ klBall μ ε ↔ IsProbabilityMeasure ν ∧ klDiv μ ν ≠ ∞ ∧ MemLp (llr μ ν) 2 μ ∧
      (klDiv μ ν).toReal ≤ ε ^ 2 ∧ klVariation μ ν ≤ ε ^ 2 := Iff.rfl

theorem klBall_self (μ : Measure α) [IsProbabilityMeasure μ] (ε : ℝ) : μ ∈ klBall μ ε := by
  refine ⟨inferInstance, by simp, MemLp.zero.ae_eq (llr_self μ).symm, ?_, ?_⟩ <;> simp [sq_nonneg]

theorem klBall_mono (μ : Measure α) {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) :
    klBall μ ε₁ ⊆ klBall μ ε₂ := fun _ ⟨hp, hf, hm, hkl, hvar⟩ ↦
  ⟨hp, hf, hm, hkl.trans (by nlinarith), hvar.trans (by nlinarith)⟩

/-- Every measure in `klBall μ ε` satisfies `hellingerSq μ ν ≤ ε ^ 2`. -/
theorem klBall_subset_hellingerSq {μ ν : Measure α} [IsProbabilityMeasure μ] {ε : ℝ}
    (hν : ν ∈ klBall μ ε) : hellingerSq μ ν ≤ ε ^ 2 := by
  rcases hν with ⟨_, hfin, _, hkl, _⟩
  have h := ENNReal.toReal_mono hfin (ofReal_hellingerSq_le_klDiv μ ν)
  rw [ENNReal.toReal_ofReal (hellingerSq_nonneg μ ν)] at h; exact h.trans hkl

theorem klBall_subset_hellingerMetric {μ ν : Measure α} [IsProbabilityMeasure μ] {ε : ℝ}
    (hν : ν ∈ klBall μ ε) : hellingerMetric μ ν ^ 2 ≤ ε ^ 2 / 2 :=
  hellingerMetric_sq μ ν ▸ div_le_div_of_nonneg_right (klBall_subset_hellingerSq hν) zero_le_two
end KLVariationAndBall

section FiniteKLHelpers
variable {𝒳 : Type*} [MeasurableSpace 𝒳]
private lemma integral_fintype_mul [Fintype 𝒳] [DiscreteMeasurableSpace 𝒳] (μ : Measure 𝒳)
    [IsFiniteMeasure μ] (f : 𝒳 → ℝ) : ∫ x, f x ∂μ = ∑ x, μ.real {x} * f x := by
  rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]

private lemma sum_measureReal_indicator {ι α : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (μ : Measure ι) [IsFiniteMeasure μ] (S : ι → Set α) (a : α) :
    ∑ x : ι, μ.real {x} * (S x).indicator (1 : α → ℝ) a = μ.real {x | a ∈ S x} := by
  have h := integral_fintype_mul μ ({x : ι | a ∈ S x}.indicator (1 : ι → ℝ))
  rw [integral_indicator_one MeasurableSet.of_discrete] at h
  exact h.symm ▸ Finset.sum_congr rfl fun x _ ↦ by by_cases hx : a ∈ S x <;> simp [hx]

private lemma finite_ac_iff_singleton [Finite 𝒳] [MeasurableSingletonClass 𝒳] {μ ν : Measure 𝒳} :
    μ ≪ ν ↔ ∀ x : 𝒳, μ {x} ≠ 0 → ν {x} ≠ 0 := by
  refine ⟨fun h x hμ hν ↦ hμ (h hν), fun h ↦ Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_⟩
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
  exact Finset.sum_eq_zero fun x hx ↦ by_contra fun hμx ↦ h x hμx (measure_mono_null
    (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs)

private lemma hellingerSq_eq_sum_singleton_of_finite [Fintype 𝒳] [DiscreteMeasurableSpace 𝒳]
    (μ ν : Measure 𝒳) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerSq μ ν = ∑ x : 𝒳, (√(μ.real {x}) - √(ν.real {x})) ^ 2 := by
  have hc (η : Measure 𝒳) : η ≪ Measure.count :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun _ ↦ by simp
  rw [hellingerSq_eq_integral_of_ac (hc μ) (hc ν), integral_count]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.rnDeriv_eq_measure_singleton_div (μ := μ) (ν := Measure.count) (by simp) (by simp),
    Measure.rnDeriv_eq_measure_singleton_div (μ := ν) (ν := Measure.count) (by simp) (by simp),
    Measure.count_singleton, div_one, div_one]; rfl

/-- On a finite discrete space, `klDiv μ ν ≠ ∞` iff `ν` charges every atom charged by `μ`. -/
theorem klDiv_ne_top_iff_of_finite [Finite 𝒳] [DiscreteMeasurableSpace 𝒳] (μ ν : Measure 𝒳)
    [IsFiniteMeasure μ] : klDiv μ ν ≠ ∞ ↔ ∀ x : 𝒳, μ {x} ≠ 0 → ν {x} ≠ 0 := by
  rw [klDiv_ne_top_iff, finite_ac_iff_singleton]; exact ⟨(·.1), fun h ↦ ⟨h, Integrable.of_finite⟩⟩

theorem toReal_klDiv_eq_sum_singleton_of_finite [Fintype 𝒳] [DiscreteMeasurableSpace 𝒳]
    {μ ν : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    (klDiv μ ν).toReal = ∑ x : 𝒳, μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := by
  have hμν := (klDiv_ne_top_iff.mp hfin).1
  rw [toReal_klDiv_of_measure_eq hμν (by simp), integral_fintype_mul]
  exact Finset.sum_congr rfl fun x _ ↦ if hx : μ {x} = 0 then by simp [Measure.real, hx] else by
    rw [Measure.llr_eq_log_real_div_real_singleton μ ν x (finite_ac_iff_singleton.mp hμν x hx)
      (measure_ne_top ν _)]

theorem klVariation_eq_sum_singleton_of_finite [Fintype 𝒳] [DiscreteMeasurableSpace 𝒳]
    {μ ν : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    klVariation μ ν = ∑ x : 𝒳, μ.real {x} *
      ((if μ {x} = 0 then 0 else Real.log (μ.real {x} / ν.real {x})) -
        (klDiv μ ν).toReal) ^ 2 := by
  have hμν := (klDiv_ne_top_iff.mp hfin).1; rw [klVariation_eq_integral hfin, integral_fintype_mul]
  exact Finset.sum_congr rfl fun x _ ↦ if hx : μ {x} = 0 then by simp [Measure.real, hx] else by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, Measure.llr_eq_log_real_div_real_singleton μ ν x
      (finite_ac_iff_singleton.mp hμν x hx) (measure_ne_top ν _)]

/-- Finite-space characterization of `klBall μ ε`. -/
theorem mem_klBall_iff_of_finite [Finite 𝒳] [DiscreteMeasurableSpace 𝒳] {μ ν : Measure 𝒳}
    [IsProbabilityMeasure μ] (ε : ℝ) : ν ∈ klBall μ ε ↔ IsProbabilityMeasure ν ∧
      (∀ x : 𝒳, μ {x} ≠ 0 → ν {x} ≠ 0) ∧ (klDiv μ ν).toReal ≤ ε ^ 2 ∧ klVariation μ ν ≤ ε ^ 2 := by
  rw [mem_klBall_iff]; refine ⟨fun ⟨hp, hf, _, h⟩ ↦ ⟨hp, (klDiv_ne_top_iff_of_finite μ ν).mp hf,
    h⟩, fun ⟨hp, hd, h⟩ ↦ ⟨hp, (klDiv_ne_top_iff_of_finite μ ν).mpr hd,
      (memLp_two_iff_integrable_sq (measurable_llr μ ν).aestronglyMeasurable).mpr
        Integrable.of_finite, h⟩⟩
end FiniteKLHelpers

/-! ### I.i.d. product measures and kernels (`ProbabilityTheory`) -/
section IidProduct
variable {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]

/-- The $m$-fold i.i.d. product measure $\mu^{\otimes m}$ on `Fin m → 𝒳`. -/
@[expose] noncomputable def iidProductMeasure (m : ℕ) (μ : Measure 𝒳) : Measure (Fin m → 𝒳) :=
  Measure.pi (fun _ : Fin m ↦ μ)

theorem iidProductMeasure_def (m : ℕ) (μ : Measure 𝒳) :
    iidProductMeasure m μ = Measure.pi (fun _ : Fin m ↦ μ) := rfl

/-- `iidProductMeasure m μ` is finite whenever `μ` is finite. -/
instance instIsFiniteMeasureIidProductMeasure (m : ℕ) (μ : Measure 𝒳) [IsFiniteMeasure μ] :
    IsFiniteMeasure (iidProductMeasure m μ) := by rw [iidProductMeasure_def]; infer_instance

/-- `iidProductMeasure m μ` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureIidProductMeasure (m : ℕ) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (iidProductMeasure m μ) := by
  rw [iidProductMeasure_def]; infer_instance

@[simp, grind =] theorem iidProductMeasure_singleton
    (m : ℕ) (μ : Measure 𝒳) [SigmaFinite μ] (x : Fin m → 𝒳) :
    iidProductMeasure m μ {x} = ∏ j : Fin m, μ {x j} := Measure.pi_singleton _ x

theorem iidProductMeasure_real_singleton (m : ℕ) (μ : Measure 𝒳)
    [IsFiniteMeasure μ] (x : Fin m → 𝒳) :
    (iidProductMeasure m μ).real {x} = ∏ j : Fin m, μ.real {x j} := by
  simp only [Measure.real, iidProductMeasure_singleton, ENNReal.toReal_prod]

theorem iidProductMeasure_apply_pi (m : ℕ) (μ : Measure 𝒳) [SigmaFinite μ] (s : Fin m → Set 𝒳) :
    iidProductMeasure m μ (Set.univ.pi s) = ∏ j : Fin m, μ (s j) := Measure.pi_pi _ s

theorem integral_iidProductMeasure_prod (m : ℕ) (μ : Measure 𝒳) [SigmaFinite μ] (f : 𝒳 → ℝ) :
    ∫ x : Fin m → 𝒳, (∏ j : Fin m, f (x j)) ∂(iidProductMeasure m μ) = (∫ x, f x ∂μ) ^ m := by
  rw [iidProductMeasure_def, integral_fintype_prod_eq_pow, Fintype.card_fin]

/-- The $m$-fold i.i.d. product Markov kernel $\theta \mapsto \kappa(\theta)^{\otimes m}$. -/
@[expose] noncomputable def iidProductKernel (m : ℕ) (κ : Kernel Θ 𝒳) [IsMarkovKernel κ] :
    Kernel Θ (Fin m → 𝒳) := ⟨fun θ ↦ iidProductMeasure m (κ θ), by
  induction m with
  | zero =>
    rw [show (fun θ ↦ iidProductMeasure 0 (κ θ)) = fun _ : Θ ↦ Measure.dirac isEmptyElim from
      funext fun θ ↦ by rw [iidProductMeasure_def, Measure.pi_of_empty _ isEmptyElim]]
    exact measurable_const
  | succ m ih =>
    let η : Kernel Θ (Fin m → 𝒳) := ⟨fun θ ↦ iidProductMeasure m (κ θ), ih⟩
    have _ : IsMarkovKernel η := ⟨fun θ ↦ instIsProbabilityMeasureIidProductMeasure m (κ θ)⟩
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ 𝒳) 0).symm
    rw [show (fun θ ↦ iidProductMeasure (m + 1) (κ θ)) = ⇑((κ ×ₖ η).map e) by
      ext1 θ; rw [Kernel.map_apply _ e.measurable, Kernel.prod_apply]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ κ θ) 0).symm.map_eq.symm]
    exact Kernel.measurable _⟩

theorem iidProductKernel_def (m : ℕ) (κ : Kernel Θ 𝒳) [IsMarkovKernel κ] :
    (iidProductKernel m κ : Θ → Measure (Fin m → 𝒳)) = fun θ ↦ iidProductMeasure m (κ θ) := rfl

@[simp, grind =] theorem iidProductKernel_apply (m : ℕ) (κ : Kernel Θ 𝒳) [IsMarkovKernel κ]
    (θ : Θ) : iidProductKernel m κ θ = iidProductMeasure m (κ θ) := rfl

/-- `iidProductKernel m κ` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance instIsMarkovKernelIidProductKernel (m : ℕ) (κ : Kernel Θ 𝒳) [IsMarkovKernel κ] :
    IsMarkovKernel (iidProductKernel m κ) :=
  ⟨fun θ ↦ by rw [iidProductKernel_apply]; infer_instance⟩
end IidProduct

/-! ### Le Cam Hellinger-ball tests and union tests (`ProbabilityTheory`) -/
section LeCamTests
variable {𝒳 : Type*} [MeasurableSpace 𝒳]
private lemma leCam_denom_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≠ 0) :
    0 < a + (1 / 3 : ℝ) * b := by
  rcases lt_or_eq_of_le ha with _ | rfl <;>
    [positivity; linarith [lt_of_le_of_ne hb fun hb0 ↦ h (by rw [zero_add, hb0])]]

private lemma sum_measureReal_univ [Fintype 𝒳] [DiscreteMeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] : ∑ x : 𝒳, P.real {x} = 1 := by
  simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using
    (integral_fintype_mul P fun _ ↦ (1 : ℝ)).symm

/-- Single-coordinate Le Cam likelihood-ratio factor between `P₀` and `Q₁`. -/
@[expose] noncomputable def leCamFactor (P₀ Q₁ : Measure 𝒳) (x : 𝒳) : ℝ :=
  if √(P₀.real {x}) + √(Q₁.real {x}) = 0 then 1
  else (√(Q₁.real {x}) + (1 / 3 : ℝ) * √(P₀.real {x})) /
    (√(P₀.real {x}) + (1 / 3 : ℝ) * √(Q₁.real {x}))

theorem leCamFactor_def (P₀ Q₁ : Measure 𝒳) (x : 𝒳) :
    leCamFactor P₀ Q₁ x = if √(P₀.real {x}) + √(Q₁.real {x}) = 0 then 1
      else (√(Q₁.real {x}) + (1 / 3 : ℝ) * √(P₀.real {x})) /
        (√(P₀.real {x}) + (1 / 3 : ℝ) * √(Q₁.real {x})) := rfl

theorem leCamFactor_inv (P₀ Q₁ : Measure 𝒳) (x : 𝒳) :
    (leCamFactor P₀ Q₁ x)⁻¹ = leCamFactor Q₁ P₀ x := by
  rw [leCamFactor_def, leCamFactor_def, add_comm (√(P₀.real {x}))]; split_ifs <;> simp [inv_div]

theorem one_div_three_le_leCamFactor (P₀ Q₁ : Measure 𝒳) (x : 𝒳) :
    (1 / 3 : ℝ) ≤ leCamFactor P₀ Q₁ x := by
  rw [leCamFactor_def]; split_ifs with h <;> [norm_num;
    (rw [le_div_iff₀ (leCam_denom_pos (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h)]
     linarith [Real.sqrt_nonneg (P₀.real {x}), Real.sqrt_nonneg (Q₁.real {x})])]

theorem leCamFactor_le_three (P₀ Q₁ : Measure 𝒳) (x : 𝒳) : leCamFactor P₀ Q₁ x ≤ 3 := by
  rw [leCamFactor_def]; split_ifs with h <;> [norm_num;
    (rw [div_le_iff₀ (leCam_denom_pos (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h)]
     linarith [Real.sqrt_nonneg (P₀.real {x}), Real.sqrt_nonneg (Q₁.real {x})])]

theorem leCamFactor_pos (P₀ Q₁ : Measure 𝒳) (x : 𝒳) : 0 < leCamFactor P₀ Q₁ x :=
  lt_of_lt_of_le (by norm_num) (one_div_three_le_leCamFactor P₀ Q₁ x)

private lemma pointwise_leCam_poly_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (if a + b = 0 then a ^ 2 else a ^ 2 * ((b + (1 / 3 : ℝ) * a) / (a + (1 / 3 : ℝ) * b))) ≤
      (3 / 4 : ℝ) * a ^ 2 + (1 / 4 : ℝ) * b ^ 2 - (1 / 12 : ℝ) * (a - b) ^ 2 := by
  split_ifs with h <;> [simp [show a = 0 by linarith, show b = 0 by linarith];
    (rw [mul_div_assoc', div_le_iff₀ (leCam_denom_pos ha hb h), ← sub_nonneg, show ((3 / 4 : ℝ) *
      a ^ 2 + (1 / 4 : ℝ) * b ^ 2 - (1 / 12 : ℝ) * (a - b) ^ 2) * (a + (1 / 3 : ℝ) * b) -
      a ^ 2 * (b + (1 / 3 : ℝ) * a) = (1 / 18 : ℝ) * (a - b) ^ 2 * (6 * a + b) by ring]
     positivity)]

/-- Type-I single-coordinate expectation bound for `leCamFactor P₀ Q₁` under `P₀`. -/
theorem integral_leCamFactor_le [Finite 𝒳] [DiscreteMeasurableSpace 𝒳] (P₀ Q₁ : Measure 𝒳)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₁] :
    ∫ x, leCamFactor P₀ Q₁ x ∂P₀ ≤ 1 - (1 / 12 : ℝ) * hellingerSq P₀ Q₁ := by
  let _ := Fintype.ofFinite 𝒳; rw [integral_fintype_mul, hellingerSq_eq_sum_singleton_of_finite]
  have hpt (x : 𝒳) : P₀.real {x} * leCamFactor P₀ Q₁ x ≤
      (3 / 4 : ℝ) * P₀.real {x} + (1 / 4 : ℝ) * Q₁.real {x} -
        (1 / 12 : ℝ) * (√(P₀.real {x}) - √(Q₁.real {x})) ^ 2 := by
    simpa only [leCamFactor_def, mul_ite, mul_one, Real.sq_sqrt measureReal_nonneg] using
      pointwise_leCam_poly_bound (Real.sqrt_nonneg (P₀.real {x})) (Real.sqrt_nonneg (Q₁.real {x}))
  refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans_eq (by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_measureReal_univ]; ring)

theorem integral_leCamFactor_le_exp [Finite 𝒳] [DiscreteMeasurableSpace 𝒳] (P₀ Q₁ : Measure 𝒳)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₁] :
    ∫ x, leCamFactor P₀ Q₁ x ∂P₀ ≤ Real.exp (-(1 / 12 : ℝ) * hellingerSq P₀ Q₁) := by
  linarith [integral_leCamFactor_le P₀ Q₁, Real.add_one_le_exp (-(1 / 12 : ℝ) * hellingerSq P₀ Q₁)]

private lemma leCam_inv_pt_bound (P₀ Q₁ Q : Measure 𝒳) (x : 𝒳) :
    (Q.real {x} - Q₁.real {x}) * ((leCamFactor P₀ Q₁ x)⁻¹ - 1) ≤
      2 * (√(Q.real {x}) - √(Q₁.real {x})) ^ 2 + (4 / 3 : ℝ) *
        |√(Q.real {x}) - √(Q₁.real {x})| * |√(P₀.real {x}) - √(Q₁.real {x})| := by
  set u := √(Q.real {x}); set a := √(P₀.real {x}); set b := √(Q₁.real {x})
  have ha := Real.sqrt_nonneg (P₀.real {x}); have hb := Real.sqrt_nonneg (Q₁.real {x})
  have h1 : (u - b) ^ 2 * ((leCamFactor P₀ Q₁ x)⁻¹ - 1) ≤ 2 * (u - b) ^ 2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (leCamFactor_inv P₀ Q₁ x ▸
      leCamFactor_le_three _ _ _) 1) (sq_nonneg _)).trans_eq (by ring)
  have h2 : |2 * b * (u - b) * ((leCamFactor P₀ Q₁ x)⁻¹ - 1)| ≤
      (4 / 3 : ℝ) * |u - b| * |a - b| := by
    rw [leCamFactor_inv, leCamFactor_def]; split_ifs with hsum
    · simp only [show b = 0 by linarith, mul_zero, zero_mul, abs_zero]; positivity
    · have hden := leCam_denom_pos hb ha hsum
      rw [show 2 * b * (u - b) * ((a + (1 / 3 : ℝ) * b) / (b + (1 / 3 : ℝ) * a) - 1) =
          (4 / 3 : ℝ) * (b / (b + (1 / 3 : ℝ) * a)) * ((u - b) * (a - b)) by
          rw [div_sub_one hden.ne']; ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / 3 * (b / (b + 1 / 3 * a))), abs_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
        ((div_le_one hden).mpr (by linarith))) (by positivity)).trans_eq (by ring)
  rw [show Q.real {x} - Q₁.real {x} = (u - b) ^ 2 + 2 * b * (u - b) by
    rw [← Real.sq_sqrt (measureReal_nonneg (μ := Q) (s := {x})),
      ← Real.sq_sqrt (measureReal_nonneg (μ := Q₁) (s := {x}))]; ring, add_mul]
  linarith [le_abs_self (2 * b * (u - b) * ((leCamFactor P₀ Q₁ x)⁻¹ - 1))]

/-- Type-II single-coordinate bound for `(leCamFactor P₀ Q₁)⁻¹` over a `1/32`-Hellinger ball. -/
theorem integral_inv_leCamFactor_le [Finite 𝒳] [DiscreteMeasurableSpace 𝒳]
    (P₀ Q₁ Q : Measure 𝒳) [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q] (hQ : √(hellingerSq Q Q₁) ≤ (1 / 32 : ℝ) * √(hellingerSq P₀ Q₁)) :
    ∫ x, (leCamFactor P₀ Q₁ x)⁻¹ ∂Q ≤ 1 - (1 / 30 : ℝ) * hellingerSq P₀ Q₁ := by
  let _ := Fintype.ofFinite 𝒳; have hH_nn := hellingerSq_nonneg P₀ Q₁
  have hQ₁ : ∫ x, (leCamFactor P₀ Q₁ x)⁻¹ ∂Q₁ ≤ 1 - (1 / 12 : ℝ) * hellingerSq P₀ Q₁ := by
    simp_rw [leCamFactor_inv]; rw [hellingerSq_comm P₀ Q₁]; exact integral_leCamFactor_le Q₁ P₀
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset 𝒳)
    (fun x ↦ |√(Q.real {x}) - √(Q₁.real {x})|) (fun x ↦ |√(P₀.real {x}) - √(Q₁.real {x})|)
  simp only [sq_abs, ← hellingerSq_eq_sum_singleton_of_finite] at hcs
  have hdiff_le : ∫ x, (leCamFactor P₀ Q₁ x)⁻¹ ∂Q - ∫ x, (leCamFactor P₀ Q₁ x)⁻¹ ∂Q₁ ≤
      2 * hellingerSq Q Q₁ + (4 / 3 : ℝ) * √(hellingerSq Q Q₁) * √(hellingerSq P₀ Q₁) := by
    rw [integral_fintype_mul, integral_fintype_mul, show ∑ x : 𝒳, Q.real {x} * (leCamFactor P₀ Q₁
        x)⁻¹ - ∑ x : 𝒳, Q₁.real {x} * (leCamFactor P₀ Q₁ x)⁻¹ =
        ∑ x : 𝒳, (Q.real {x} - Q₁.real {x}) * ((leCamFactor P₀ Q₁ x)⁻¹ - 1) by
      simp_rw [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib, sum_measureReal_univ,
        sub_sub_sub_cancel_right]]
    refine (Finset.sum_le_sum fun x _ ↦ leCam_inv_pt_bound P₀ Q₁ Q x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hellingerSq_eq_sum_singleton_of_finite]
    simp_rw [mul_assoc, ← Finset.mul_sum]; nlinarith [hcs]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hQ 2
  rw [Real.sq_sqrt (hellingerSq_nonneg Q Q₁), mul_pow, Real.sq_sqrt hH_nn] at hsq
  have hprod := (mul_le_mul_of_nonneg_right hQ (Real.sqrt_nonneg _)).trans_eq
    (by rw [mul_assoc, Real.mul_self_sqrt hH_nn])
  linarith

theorem integral_inv_leCamFactor_le_exp [Finite 𝒳] [DiscreteMeasurableSpace 𝒳]
    (P₀ Q₁ Q : Measure 𝒳) [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q] (hQ : √(hellingerSq Q Q₁) ≤ (1 / 32 : ℝ) * √(hellingerSq P₀ Q₁)) :
    ∫ x, (leCamFactor P₀ Q₁ x)⁻¹ ∂Q ≤ Real.exp (-(1 / 30 : ℝ) * hellingerSq P₀ Q₁) := by
  linarith [integral_inv_leCamFactor_le P₀ Q₁ Q hQ,
    Real.add_one_le_exp (-(1 / 30 : ℝ) * hellingerSq P₀ Q₁)]

/-- Product Le Cam test `min 1 (∏ j, leCamFactor P₀ Q₁ (x j))` for `m` i.i.d. samples. -/
@[expose] noncomputable def leCamProductTest (m : ℕ) (P₀ Q₁ : Measure 𝒳) (x : Fin m → 𝒳) : ℝ :=
  min 1 (∏ j : Fin m, leCamFactor P₀ Q₁ (x j))

theorem leCamProductTest_def (m : ℕ) (P₀ Q₁ : Measure 𝒳) :
    leCamProductTest m P₀ Q₁ = fun x ↦ min 1 (∏ j : Fin m, leCamFactor P₀ Q₁ (x j)) := rfl

@[simp, grind =] theorem leCamProductTest_apply (m : ℕ) (P₀ Q₁ : Measure 𝒳) (x : Fin m → 𝒳) :
    leCamProductTest m P₀ Q₁ x = min 1 (∏ j : Fin m, leCamFactor P₀ Q₁ (x j)) := rfl

theorem leCamProductTest_mem_Icc (m : ℕ) (P₀ Q₁ : Measure 𝒳) (x : Fin m → 𝒳) :
    leCamProductTest m P₀ Q₁ x ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (Finset.prod_nonneg fun j _ ↦ (leCamFactor_pos P₀ Q₁ (x j)).le),
    min_le_left _ _⟩

/-- Type-I error bound for `ProbabilityTheory.leCamProductTest`. -/
theorem integral_leCamProductTest_le_exp [Finite 𝒳] [DiscreteMeasurableSpace 𝒳]
    (m : ℕ) (P₀ Q₁ : Measure 𝒳) [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₁] :
    ∫ x, leCamProductTest m P₀ Q₁ x ∂(iidProductMeasure m P₀) ≤
      Real.exp (-((m : ℝ) / 6) * hellingerMetric P₀ Q₁ ^ 2) := by
  let _ := Fintype.ofFinite 𝒳
  refine ((integral_mono (μ := iidProductMeasure m P₀) Integrable.of_finite Integrable.of_finite
    fun x ↦ min_le_right 1 (∏ j, leCamFactor P₀ Q₁ (x j))).trans_eq
    (integral_iidProductMeasure_prod m P₀ _)).trans ((pow_le_pow_left₀ (integral_nonneg fun y ↦
      (leCamFactor_pos P₀ Q₁ y).le) (integral_leCamFactor_le_exp P₀ Q₁) m).trans_eq ?_)
  rw [← Real.exp_natCast_mul, hellingerMetric_sq]; congr 1; ring

/-- Uniform Type-II error bound for `leCamProductTest` over the `1 / 32`-Hellinger ball. -/
theorem integral_one_sub_leCamProductTest_le_exp [Finite 𝒳] [DiscreteMeasurableSpace 𝒳]
    (m : ℕ) (P₀ Q₁ Q : Measure 𝒳) [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q] (hQ : hellingerMetric Q Q₁ ≤ (1 / 32 : ℝ) * hellingerMetric P₀ Q₁) :
    ∫ x, (1 - leCamProductTest m P₀ Q₁ x) ∂(iidProductMeasure m Q) ≤
      Real.exp (-((m : ℝ) / 15) * hellingerMetric P₀ Q₁ ^ 2) := by
  let _ := Fintype.ofFinite 𝒳
  have hEq (A B : Measure 𝒳) : √2 * hellingerMetric A B = √(hellingerSq A B) := by
    rw [hellingerMetric_def, ← Real.sqrt_mul zero_le_two, ← mul_assoc]; norm_num
  have hQ_sq : √(hellingerSq Q Q₁) ≤ (1 / 32 : ℝ) * √(hellingerSq P₀ Q₁) := by
    simpa only [hEq Q Q₁, mul_left_comm, hEq P₀ Q₁] using
      mul_le_mul_of_nonneg_left hQ (Real.sqrt_nonneg 2)
  have hpt (x : Fin m → 𝒳) :
      1 - leCamProductTest m P₀ Q₁ x ≤ ∏ j : Fin m, (leCamFactor P₀ Q₁ (x j))⁻¹ := by
    set u := ∏ j : Fin m, leCamFactor P₀ Q₁ (x j)
    have hu : 0 < u := Finset.prod_pos fun j _ ↦ leCamFactor_pos P₀ Q₁ (x j)
    rw [leCamProductTest_apply, Finset.prod_inv_distrib]; rcases le_or_gt 1 u with h1u | hu1
    · rw [min_eq_left h1u, sub_self]; exact (inv_pos.mpr hu).le
    · rw [min_eq_right hu1.le]; linarith [(one_le_inv₀ hu).mpr hu1.le]
  refine ((integral_mono (μ := iidProductMeasure m Q) Integrable.of_finite Integrable.of_finite
    hpt).trans_eq (integral_iidProductMeasure_prod m Q (fun y ↦ (leCamFactor P₀ Q₁ y)⁻¹))).trans
    ((pow_le_pow_left₀ (integral_nonneg fun y ↦ (inv_pos.mpr (leCamFactor_pos P₀ Q₁ y)).le)
      (integral_inv_leCamFactor_le_exp P₀ Q₁ Q hQ_sq) m).trans_eq ?_)
  rw [← Real.exp_natCast_mul, hellingerMetric_sq]; congr 1; ring
end LeCamTests

section HellingerCoverAndUnionTest
/-- Finite `ε`-cover of `S` in `hellingerMetric`. -/
@[expose] def IsHellingerCover {𝒳 : Type*} [MeasurableSpace 𝒳] (ε : ℝ) (S : Set (Measure 𝒳))
    (C : Finset (Measure 𝒳)) : Prop := ∀ P ∈ S, ∃ Q ∈ C, hellingerMetric P Q ≤ ε

theorem isHellingerCover_def {𝒳 : Type*} [MeasurableSpace 𝒳] (ε : ℝ) (S : Set (Measure 𝒳))
    (C : Finset (Measure 𝒳)) :
    IsHellingerCover ε S C = (∀ P ∈ S, ∃ Q ∈ C, hellingerMetric P Q ≤ ε) := rfl

@[simp, grind =] theorem isHellingerCover_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {ε : ℝ}
    {S : Set (Measure 𝒳)} {C : Finset (Measure 𝒳)} :
    IsHellingerCover ε S C ↔ ∀ P ∈ S, ∃ Q ∈ C, hellingerMetric P Q ≤ ε := Iff.rfl

theorem IsHellingerCover.anti {𝒳 : Type*} [MeasurableSpace 𝒳] {ε : ℝ}
    {S₁ S₂ : Set (Measure 𝒳)} {C : Finset (Measure 𝒳)} (hsub : S₁ ⊆ S₂)
    (hcov : IsHellingerCover ε S₂ C) : IsHellingerCover ε S₁ C := fun P hP ↦ hcov P (hsub hP)

theorem IsHellingerCover.mono {𝒳 : Type*} [MeasurableSpace 𝒳] {ε₁ ε₂ : ℝ} {S : Set (Measure 𝒳)}
    {C : Finset (Measure 𝒳)} (h12 : ε₁ ≤ ε₂) (hcov : IsHellingerCover ε₁ S C) :
    IsHellingerCover ε₂ S C := fun P hP ↦ let ⟨Q, hQ, hd⟩ := hcov P hP; ⟨Q, hQ, hd.trans h12⟩

/-- Pushing a finite `Metric.IsCover` on `Θ` through a Hellinger-controlled map. -/
theorem isHellingerCover_image_of_isCover_of_dist_le {Θ 𝒳 : Type*} [PseudoMetricSpace Θ]
    [MeasurableSpace 𝒳] [DecidableEq (Measure 𝒳)] {r : ℝ≥0} {η : ℝ} {s : Set Θ} {N : Finset Θ}
    {f : Θ → Measure 𝒳} (hN : Metric.IsCover r s (N : Set Θ))
    (hf : ∀ θ₁ ∈ s, ∀ θ₂ ∈ N, dist θ₁ θ₂ ≤ r → hellingerMetric (f θ₁) (f θ₂) ≤ η) :
    IsHellingerCover η (f '' s) (N.image f) := by
  rintro _ ⟨θ₁, hθ₁, rfl⟩; obtain ⟨θ₂, hθ₂, hdist⟩ := hN hθ₁
  exact ⟨f θ₂, Finset.mem_image_of_mem f (Finset.mem_coe.mp hθ₂),
    hf θ₁ hθ₁ θ₂ (Finset.mem_coe.mp hθ₂) (dist_le_coe.mpr (edist_le_coe.mp hdist))⟩

/-- Pushing a finite `Metric.IsCover` on `Θ` through a Hellinger-Lipschitz map. -/
theorem isHellingerCover_image_of_isCover_of_lipschitz {Θ 𝒳 : Type*} [PseudoMetricSpace Θ]
    [MeasurableSpace 𝒳] [DecidableEq (Measure 𝒳)] {r : ℝ≥0} {K : ℝ} (hK : 0 ≤ K) {s : Set Θ}
    {N : Finset Θ} {f : Θ → Measure 𝒳} (hN : Metric.IsCover r s (N : Set Θ))
    (hf : ∀ θ₁ θ₂ : Θ, hellingerMetric (f θ₁) (f θ₂) ≤ K * dist θ₁ θ₂) :
    IsHellingerCover (K * r) (f '' s) (N.image f) :=
  isHellingerCover_image_of_isCover_of_dist_le hN fun θ₁ _ θ₂ _ hle ↦
    (hf θ₁ θ₂).trans (mul_le_mul_of_nonneg_left hle hK)

variable {𝒳 : Type*} [MeasurableSpace 𝒳]
/-- Union of Le Cam product tests over a finite family `C`. -/
@[expose] noncomputable def leCamUnionTest (m : ℕ) (P₀ : Measure 𝒳) (C : Finset (Measure 𝒳))
    (x : Fin m → 𝒳) : ℝ :=
  if hC : C.Nonempty then C.sup' hC (fun Q₁ ↦ leCamProductTest m P₀ Q₁ x) else 0

theorem leCamUnionTest_def (m : ℕ) (P₀ : Measure 𝒳) (C : Finset (Measure 𝒳)) (x : Fin m → 𝒳) :
    leCamUnionTest m P₀ C x =
      if hC : C.Nonempty then C.sup' hC (fun Q₁ ↦ leCamProductTest m P₀ Q₁ x) else 0 := rfl

theorem leCamUnionTest_mem_Icc (m : ℕ) (P₀ : Measure 𝒳) (C : Finset (Measure 𝒳))
    (x : Fin m → 𝒳) : leCamUnionTest m P₀ C x ∈ Set.Icc 0 1 := by
  rw [leCamUnionTest_def]; split_ifs with hC
  · exact ⟨(leCamProductTest_mem_Icc m P₀ hC.choose x).1.trans
        (Finset.le_sup' (fun Q₁ ↦ leCamProductTest m P₀ Q₁ x) hC.choose_spec),
      Finset.sup'_le _ _ fun Q _ ↦ (leCamProductTest_mem_Icc m P₀ Q x).2⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Type-I error bound for `leCamUnionTest m P₀ C`. -/
theorem integral_leCamUnionTest_le_exp [Finite 𝒳] [DiscreteMeasurableSpace 𝒳] (m : ℕ)
    (P₀ : Measure 𝒳) [IsProbabilityMeasure P₀] (C : Finset (Measure 𝒳))
    (hC_prob : ∀ Q₁ ∈ C, IsProbabilityMeasure Q₁) {r : ℝ} (hr : 0 ≤ r)
    (hC_far : ∀ Q₁ ∈ C, (32 / 33 : ℝ) * r ≤ hellingerMetric P₀ Q₁) :
    ∫ x, leCamUnionTest m P₀ C x ∂(iidProductMeasure m P₀) ≤
      (C.card : ℝ) * Real.exp (-((m : ℝ) / 16) * r ^ 2) := by
  let _ := Fintype.ofFinite 𝒳
  have hm := integral_mono (μ := iidProductMeasure m P₀)
    Integrable.of_finite Integrable.of_finite (fun x ↦ show leCamUnionTest m P₀ C x ≤
      ∑ Q₁ ∈ C, leCamProductTest m P₀ Q₁ x by
        rw [leCamUnionTest_def]; split_ifs with hC
        · exact Finset.sup'_le _ _ fun Q₁ hQ₁ ↦
            Finset.single_le_sum (fun Q _ ↦ (leCamProductTest_mem_Icc m P₀ Q x).1) hQ₁
        · rw [Finset.not_nonempty_iff_eq_empty.mp hC, Finset.sum_empty])
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite] at hm
  refine hm.trans ((Finset.sum_le_card_nsmul C _ (Real.exp (-((m : ℝ) / 16) * r ^ 2))
    fun Q₁ hQ₁ ↦ ?_).trans_eq (by simp))
  have _ := hC_prob Q₁ hQ₁; have hsq := pow_le_pow_left₀ (by positivity) (hC_far Q₁ hQ₁) 2
  have _ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact (integral_leCamProductTest_le_exp m P₀ Q₁).trans (Real.exp_le_exp.mpr (by nlinarith))

/-- Uniform Type-II error bound for `leCamUnionTest` over `S ∩ {P | r ≤ hellingerMetric P₀ P}`. -/
theorem integral_one_sub_leCamUnionTest_le_exp [Finite 𝒳] [DiscreteMeasurableSpace 𝒳] (m : ℕ)
    (P₀ : Measure 𝒳) [IsProbabilityMeasure P₀] (C : Finset (Measure 𝒳))
    (hC_prob : ∀ Q₁ ∈ C, IsProbabilityMeasure Q₁) {S : Set (Measure 𝒳)} {r : ℝ} (hr : 0 ≤ r)
    (hC_far : ∀ Q₁ ∈ C, (32 / 33 : ℝ) * r ≤ hellingerMetric P₀ Q₁)
    (hC_cov : IsHellingerCover (r / 33) (S ∩ {P | r ≤ hellingerMetric P₀ P}) C)
    {Q : Measure 𝒳} [IsProbabilityMeasure Q] (hQS : Q ∈ S) (hQr : r ≤ hellingerMetric P₀ Q) :
    ∫ x, (1 - leCamUnionTest m P₀ C x) ∂(iidProductMeasure m Q) ≤
      Real.exp (-((m : ℝ) / 16) * r ^ 2) := by
  let _ := Fintype.ofFinite 𝒳; obtain ⟨Q₁, hQ₁, hQQ₁⟩ := hC_cov Q ⟨hQS, hQr⟩
  have _ := hC_prob Q₁ hQ₁; have hQ₁_far := hC_far Q₁ hQ₁
  have hQ_ball : hellingerMetric Q Q₁ ≤ (1 / 32 : ℝ) * hellingerMetric P₀ Q₁ :=
    (show hellingerMetric Q Q₁ ≤ (1 / 32 : ℝ) * ((32 / 33 : ℝ) * r) by linarith).trans
      (mul_le_mul_of_nonneg_left hQ₁_far (by positivity))
  have hsq := pow_le_pow_left₀ (by positivity) hQ₁_far 2; have _ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ((integral_mono (μ := iidProductMeasure m Q) Integrable.of_finite Integrable.of_finite
    fun x ↦ show 1 - leCamUnionTest m P₀ C x ≤ 1 - leCamProductTest m P₀ Q₁ x by
      rw [leCamUnionTest_def]; split_ifs with hC
      · exact sub_le_sub_left (Finset.le_sup' (fun Q ↦ leCamProductTest m P₀ Q x) hQ₁) 1
      · exact absurd ⟨Q₁, hQ₁⟩ hC).trans (integral_one_sub_leCamProductTest_le_exp
    m P₀ Q₁ Q hQ_ball)).trans (Real.exp_le_exp.mpr (by nlinarith))
end HellingerCoverAndUnionTest

/-! ### Disintegration, KL-denominator bound, and posterior contraction (`ProbabilityTheory`) -/
section Contraction
section FiniteDisintegration
variable {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
private lemma lintegral_singleton_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) (f : α → ℝ≥0∞) (x₀ : α) : ∫⁻ x in {x₀}, f x ∂μ = μ {x₀} * f x₀ := by
  rw [setLIntegral_congr_fun (measurableSet_singleton x₀) (g := fun _ ↦ f x₀)
    (fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]), setLIntegral_const, mul_comm]

/-- Finite/discrete Bayes disintegration identity in `ℝ≥0∞`. -/
theorem IsBayesPosterior.lintegral_singleton_mul_posterior [MeasurableSingletonClass 𝒳]
    {π : Measure Θ} {κ : Kernel Θ 𝒳} {η : Kernel 𝒳 Θ} (hη : IsBayesPosterior π κ η)
    (x : 𝒳) {U : Set Θ} (hU : MeasurableSet U) :
    (π.bind κ) {x} * η x U = ∫⁻ θ in U, κ θ {x} ∂π := by
  have h := hη (measurableSet_singleton x) hU
  rwa [priorPredictive_def, lintegral_singleton_eq] at h

theorem IsBayesPosterior.measureReal_singleton_mul_posterior [MeasurableSingletonClass 𝒳]
    {π : Measure Θ} {κ : Kernel Θ 𝒳} {η : Kernel 𝒳 Θ} (hη : IsBayesPosterior π κ η) (x : 𝒳)
    {U : Set Θ} (hU : MeasurableSet U) :
    (π.bind κ).real {x} * (η x).real U = (∫⁻ θ in U, κ θ {x} ∂π).toReal := by
  have h := congrArg ENNReal.toReal (hη.lintegral_singleton_mul_posterior x hU)
  rwa [ENNReal.toReal_mul] at h

/-- Pointwise Bayes posterior formula on atoms of nonzero prior-predictive mass. -/
theorem IsBayesPosterior.measureReal_posterior_eq_div_of_ne_zero [MeasurableSingletonClass 𝒳]
    {π : Measure Θ} [IsFiniteMeasure π] {κ : Kernel Θ 𝒳} [IsMarkovKernel κ]
    {η : Kernel 𝒳 Θ} (hη : IsBayesPosterior π κ η) {x : 𝒳}
    (hx : (π.bind κ) {x} ≠ 0) {U : Set Θ} (hU : MeasurableSet U) :
    (η x).real U = (∫⁻ θ in U, κ θ {x} ∂π).toReal / (π.bind κ).real {x} := by
  have _ : IsFiniteMeasure (π.bind κ) :=
    show IsFiniteMeasure (priorPredictive π κ) from inferInstance
  exact eq_div_of_mul_eq (ENNReal.toReal_pos hx (measure_ne_top _ _)).ne'
    (by rw [mul_comm, hη.measureReal_singleton_mul_posterior x hU])
end FiniteDisintegration

section MeasurabilityHelpers
variable {Θ 𝒳 : Type*} [MeasurableSpace Θ] [Finite 𝒳] [MeasurableSpace 𝒳]
  [DiscreteMeasurableSpace 𝒳]
private lemma integrable_iidProductMeasure_real {π : Measure Θ} [IsFiniteMeasure π]
    (κ : Kernel Θ 𝒳) [IsMarkovKernel κ] (m : ℕ) (x : Fin m → 𝒳) :
    Integrable (fun θ ↦ (iidProductMeasure m (κ θ)).real {x}) π :=
  Integrable.of_bound ((iidProductKernel m κ).measurable_coe
    (measurableSet_singleton x)).ennreal_toReal.aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

private lemma measurable_hellingerMetric_kernel (κ : Kernel Θ 𝒳) [IsMarkovKernel κ] (θ₀ : Θ) :
    Measurable fun θ ↦ hellingerMetric (κ θ₀) (κ θ) := by
  let _ := Fintype.ofFinite 𝒳
  have hsq : Measurable fun θ ↦ hellingerSq (κ θ₀) (κ θ) := by
    simp_rw [hellingerSq_eq_sum_singleton_of_finite]
    exact Finset.measurable_sum Finset.univ fun x _ ↦ (measurable_const.sub
      (κ.measurable_coe (measurableSet_singleton x)).ennreal_toReal.sqrt).pow_const 2
  simpa only [hellingerMetric_def] using (hsq.const_mul (2⁻¹ : ℝ)).sqrt

private lemma measurableSet_klBall_kernel (κ : Kernel Θ 𝒳) [IsMarkovKernel κ] (θ₀ : Θ) (ε : ℝ) :
    MeasurableSet {θ | κ θ ∈ klBall (κ θ₀) ε} := by
  let _ := Fintype.ofFinite 𝒳; let S : Set Θ := {θ | ∀ x : 𝒳, (κ θ₀) {x} ≠ 0 → (κ θ) {x} ≠ 0}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ x : 𝒳, {θ | (κ θ₀) {x} ≠ 0 → (κ θ) {x} ≠ 0} by ext θ; simp [S]]
    refine MeasurableSet.iInter fun x ↦ ?_
    by_cases hx : (κ θ₀) {x} = 0
    · simp [hx]
    · have hc : {θ | (κ θ₀) {x} ≠ 0 → (κ θ) {x} ≠ 0} = ((fun θ ↦ (κ θ) {x}) ⁻¹' {0})ᶜ := by
        ext θ; simp [hx]
      rw [hc]
      exact ((κ.measurable_coe (measurableSet_singleton x)) (measurableSet_singleton 0)).compl
  let g (x : 𝒳) (θ : Θ) : ℝ := Real.log ((κ θ₀).real {x} / (κ θ).real {x})
  have hg (x : 𝒳) : Measurable (g x) := Real.measurable_log.comp
    (measurable_const.div (κ.measurable_coe (measurableSet_singleton x)).ennreal_toReal)
  let fKL (θ : Θ) : ℝ := ∑ x : 𝒳, (κ θ₀).real {x} * g x θ
  let fVar (θ : Θ) : ℝ :=
    ∑ x : 𝒳, (κ θ₀).real {x} * ((if (κ θ₀) {x} = 0 then 0 else g x θ) - fKL θ) ^ 2
  have hfKL : Measurable fKL := Finset.measurable_sum Finset.univ fun x _ ↦
    measurable_const.mul (hg x)
  have hterm (x : 𝒳) : Measurable fun θ ↦ if (κ θ₀) {x} = 0 then 0 else g x θ := by
    by_cases hx : (κ θ₀) {x} = 0 <;> simp [hx, measurable_const, hg x]
  have hfVar : Measurable fVar := Finset.measurable_sum Finset.univ fun x _ ↦
    measurable_const.mul (((hterm x).sub hfKL).pow_const 2)
  suffices h : {θ | κ θ ∈ klBall (κ θ₀) ε} = S ∩ {θ | fKL θ ≤ ε ^ 2} ∩ {θ | fVar θ ≤ ε ^ 2} from
    h ▸ (hS.inter (hfKL measurableSet_Iic)).inter (hfVar measurableSet_Iic)
  ext θ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_klBall_iff_of_finite, S]
  refine ⟨fun ⟨_, hd, hkl, hvar⟩ ↦ ?_, fun ⟨⟨hd, hkl⟩, hvar⟩ ↦ ?_⟩ <;>
    have hf := (klDiv_ne_top_iff_of_finite (κ θ₀) (κ θ)).mpr hd
  · simp only [toReal_klDiv_eq_sum_singleton_of_finite hf,
      klVariation_eq_sum_singleton_of_finite hf] at hkl hvar; exact ⟨⟨hd, hkl⟩, hvar⟩
  · exact ⟨inferInstance, hd, by rwa [toReal_klDiv_eq_sum_singleton_of_finite hf],
      by rwa [klVariation_eq_sum_singleton_of_finite hf,
        toReal_klDiv_eq_sum_singleton_of_finite hf]⟩
end MeasurabilityHelpers

section KLGoodEvent
variable {Θ 𝒳 : Type*} [MeasurableSpace Θ] [Finite 𝒳] [MeasurableSpace 𝒳]
  [DiscreteMeasurableSpace 𝒳]

private lemma iidProductMeasure_klBall_single_compl_le {P₀ Q : Measure 𝒳}
    [IsProbabilityMeasure P₀] {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hQ : Q ∈ klBall P₀ ε) : (iidProductMeasure m P₀).real {x : Fin m → 𝒳 |
      (iidProductMeasure m Q).real {x} < Real.exp (-2 * (m : ℝ) * ε ^ 2) *
        (iidProductMeasure m P₀).real {x}} ≤ 1 / ((m : ℝ) * ε ^ 2) := by
  let _ := Fintype.ofFinite 𝒳; have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rcases hQ with ⟨_, hfin, hmem, _, hvar⟩; have hμν := (klDiv_ne_top_iff.mp hfin).1
  set P₀m := iidProductMeasure m P₀; set Qm := iidProductMeasure m Q
  let T : Set (Fin m → 𝒳) :=
    {x | ε ^ 2 ≤ |(∑ j : Fin m, llr P₀ Q (x j)) / m - ∫ y, llr P₀ Q y ∂P₀|}
  have hsub : {x | Qm.real {x} < Real.exp (-2 * (m : ℝ) * ε ^ 2) * P₀m.real {x}} ⊆ T := by
    intro x hx; change Qm.real {x} < Real.exp (-2 * (m : ℝ) * ε ^ 2) * P₀m.real {x} at hx
    have hP₀ : 0 < P₀m.real {x} := by_contra fun h ↦ not_lt_of_ge measureReal_nonneg
      (by rwa [le_antisymm (not_lt.mp h) measureReal_nonneg, mul_zero] at hx)
    have hP₀j (j) : P₀ {x j} ≠ 0 := fun hj ↦ hP₀.ne' (iidProductMeasure_real_singleton m P₀ x ▸
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Measure.real, hj]))
    have hQj (j) : Q {x j} ≠ 0 := (finite_ac_iff_singleton.mp hμν) (x j) (hP₀j j)
    have hne (j : Fin m) : P₀.real {x j} / Q.real {x j} ≠ 0 := div_ne_zero
      (ENNReal.toReal_pos (hP₀j j) (measure_ne_top P₀ _)).ne'
      (ENNReal.toReal_pos (hQj j) (measure_ne_top Q _)).ne'
    have hsum : ∑ j : Fin m, llr P₀ Q (x j) = Real.log (P₀m.real {x} / Qm.real {x}) := by
      simp_rw [fun j ↦ Measure.llr_eq_log_real_div_real_singleton P₀ Q (x j) (hQj j)
        (measure_ne_top Q _)]
      rw [← Real.log_prod fun j _ ↦ hne j, Finset.prod_div_distrib,
        iidProductMeasure_real_singleton, iidProductMeasure_real_singleton]
    have h1 := mul_lt_mul_of_pos_left hx (Real.exp_pos (2 * (m : ℝ) * ε ^ 2))
    rw [← mul_assoc, ← Real.exp_add, show 2 * (m : ℝ) * ε ^ 2 + -2 * (m : ℝ) * ε ^ 2 = 0 by ring,
      Real.exp_zero, one_mul] at h1
    have hlt : 2 * ε ^ 2 < (∑ j : Fin m, llr P₀ Q (x j)) / m := by
      rw [lt_div_iff₀ (Nat.cast_pos.mpr hm), hsum, mul_right_comm 2,
        ← Real.log_exp (2 * (m : ℝ) * ε ^ 2)]
      exact Real.log_lt_log (Real.exp_pos _) ((lt_div_iff₀ (iidProductMeasure_real_singleton m Q x
        ▸ Finset.prod_pos fun j _ ↦ ENNReal.toReal_pos (hQj j) (measure_ne_top Q _))).mpr h1)
    change ε ^ 2 ≤ |(∑ j : Fin m, llr P₀ Q (x j)) / m - ∫ y, llr P₀ Q y ∂P₀|
    rw [← toReal_klDiv_of_measure_eq hμν (by simp)]; exact le_trans (by linarith) (le_abs_self _)
  have hT_real : P₀m.real T ≤ klVariation P₀ Q / ((m : ℝ) * (ε ^ 2) ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (klVariation_nonneg P₀ Q) (by positivity))
      (by simpa only [P₀m, iidProductMeasure_def, klVariation_def, Fintype.card_fin] using
        TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin m) hmem (sq_pos_of_pos hε))
  refine ((measureReal_mono hsub).trans hT_real).trans ((div_le_div_iff₀ (by positivity)
    (by positivity)).mpr ?_)
  rw [one_mul]; exact (mul_le_mul_of_nonneg_right hvar (by positivity)).trans_eq (by ring)

/-- **KL-ball denominator lower-bound event**: complement probability bound `≤ 2 / (m * ε ^ 2)`. -/
theorem iidProductMeasure_klBall_good_event_compl_le {π : Measure Θ} [IsProbabilityMeasure π]
    (κ : Kernel Θ 𝒳) [IsMarkovKernel κ] (θ₀ : Θ) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hB_pos : 0 < π.real {θ | κ θ ∈ klBall (κ θ₀) ε}) :
    (iidProductMeasure m (κ θ₀)).real
        {x : Fin m → 𝒳 | (1 / 2 : ℝ) * π.real {θ | κ θ ∈ klBall (κ θ₀) ε} *
            Real.exp (-2 * (m : ℝ) * ε ^ 2) * (iidProductMeasure m (κ θ₀)).real {x} ≤
          (π.bind (iidProductKernel m κ)).real {x}}ᶜ ≤ 2 / ((m : ℝ) * ε ^ 2) := by
  let _ := Fintype.ofFinite 𝒳; set B : Set Θ := {θ | κ θ ∈ klBall (κ θ₀) ε}
  have hB : MeasurableSet B := measurableSet_klBall_kernel κ θ₀ ε
  set P₀m := iidProductMeasure m (κ θ₀)
  let A (x : Fin m → 𝒳) : Set Θ :=
    {θ | Real.exp (-2 * (m : ℝ) * ε ^ 2) * P₀m.real {x} ≤ (iidProductMeasure m (κ θ)).real {x}}
  have hA (x) : MeasurableSet (A x) := ((iidProductKernel m κ).measurable_coe
    (measurableSet_singleton x)).ennreal_toReal measurableSet_Ici
  have hbind_ge (x) : Real.exp (-2 * (m : ℝ) * ε ^ 2) * P₀m.real {x} * π.real (B ∩ A x) ≤
      (π.bind (iidProductKernel m κ)).real {x} := by
    rw [← priorPredictive_def, priorPredictive_real_apply π (iidProductKernel m κ)
      (measurableSet_singleton x)]
    have hint := integrable_iidProductMeasure_real κ m x (π := π)
    have h1 := (setIntegral_mono_on integrableOn_const hint.integrableOn (hB.inter (hA x))
      fun _ h ↦ h.2).trans (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦
      measureReal_nonneg))
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  let h (x : Fin m → 𝒳) : ℝ := π.real (B ∩ (A x)ᶜ) / π.real B
  let G : Set (Fin m → 𝒳) := {x | (1 / 2 : ℝ) * π.real B * Real.exp (-2 * (m : ℝ) * ε ^ 2) *
    P₀m.real {x} ≤ (π.bind (iidProductKernel m κ)).real {x}}
  have hsub : Gᶜ ⊆ {x | (1 / 2 : ℝ) ≤ h x} := fun x hx ↦ by
    have hx_lt : (π.bind (iidProductKernel m κ)).real {x} <
        (1 / 2 : ℝ) * π.real B * Real.exp (-2 * (m : ℝ) * ε ^ 2) * P₀m.real {x} := not_le.mp hx
    have hP₀ : 0 < P₀m.real {x} := by_contra fun h0 ↦ not_lt_of_ge measureReal_nonneg
      (by rwa [le_antisymm (not_lt.mp h0) measureReal_nonneg, mul_zero] at hx_lt)
    have hBA : π.real (B ∩ A x) < (1 / 2 : ℝ) * π.real B := lt_of_mul_lt_mul_left
      (lt_of_le_of_lt (hbind_ge x) (by linarith)) (mul_pos (Real.exp_pos _) hP₀).le
    have hsp := measureReal_add_measureReal_compl (μ := π.restrict B) (hA x)
    simp only [Measure.real, Measure.restrict_apply (hA x), Measure.restrict_apply (hA x).compl,
      Measure.restrict_apply_univ, Set.inter_comm _ B] at hsp
    exact (le_div_iff₀ hB_pos).mpr (by
      change π.real (B ∩ A x) + π.real (B ∩ (A x)ᶜ) = π.real B at hsp; linarith)
  have hint_A (x : Fin m → 𝒳) :
      Integrable (fun θ ↦ P₀m.real {x} * (A x)ᶜ.indicator (1 : Θ → ℝ) θ) (π.restrict B) :=
    (((integrable_const (1 : ℝ)).indicator (hA x).compl).const_mul _).integrableOn
  have hint_bnd : ∫ x, h x ∂P₀m ≤ 1 / ((m : ℝ) * ε ^ 2) := by
    have hterm (x : Fin m → 𝒳) : P₀m.real {x} * h x = (π.real B)⁻¹ *
        ∫ θ in B, P₀m.real {x} * (A x)ᶜ.indicator (1 : Θ → ℝ) θ ∂π := by
      rw [integral_const_mul, integral_indicator_one (hA x).compl,
        measureReal_restrict_apply (hA x).compl, Set.inter_comm]; simp [h]; ring
    rw [integral_fintype_mul]; simp_rw [hterm, ← Finset.mul_sum]
    rw [← integral_finsetSum Finset.univ (f := fun x θ ↦
      P₀m.real {x} * (A x)ᶜ.indicator (1 : Θ → ℝ) θ) fun x _ ↦ hint_A x,
      setIntegral_congr_fun hB fun θ _ ↦ sum_measureReal_indicator P₀m (fun x ↦ (A x)ᶜ) θ]
    have hint_B : Integrable (fun θ ↦ P₀m.real {x | θ ∈ (A x)ᶜ}) (π.restrict B) := by
      simpa only [sum_measureReal_indicator] using integrable_finsetSum Finset.univ fun x _ ↦
        hint_A x
    have h_set (θ : Θ) : {x : Fin m → 𝒳 | θ ∈ (A x)ᶜ} = {x |
        (iidProductMeasure m (κ θ)).real {x} <
          Real.exp (-2 * (m : ℝ) * ε ^ 2) * P₀m.real {x}} := by ext x; simp [A]
    have h_le := setIntegral_mono_on hint_B (integrableOn_const (C := 1 / ((m : ℝ) * ε ^ 2)))
      hB fun θ hθ ↦ by rw [h_set θ]; exact iidProductMeasure_klBall_single_compl_le hm hε hθ
    rw [setIntegral_const, smul_eq_mul] at h_le
    exact (mul_le_mul_of_nonneg_left h_le (inv_nonneg.mpr hB_pos.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hB_pos.ne', one_mul])
  have hle : (1 / 2 : ℝ) * P₀m.real Gᶜ ≤ 1 / ((m : ℝ) * ε ^ 2) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
      ((mul_meas_ge_le_integral_of_nonneg (μ := P₀m) (f := h)
        (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg hB_pos.le)
        Integrable.of_finite (1 / 2)).trans hint_bnd)
  exact (by linarith : P₀m.real Gᶜ ≤ 2 * (1 / ((m : ℝ) * ε ^ 2))).trans_eq (by ring)

/-- **Non-asymptotic Ghosal--van der Vaart finite-space posterior contraction bound**. -/
theorem finiteBayesPosterior_contraction_of_coveringNumber {π : Measure Θ} [IsProbabilityMeasure π]
    (κ : Kernel Θ 𝒳) [IsMarkovKernel κ] {m : ℕ} (hm : 1 ≤ m) {η : Kernel (Fin m → 𝒳) Θ}
    [IsMarkovKernel η] (hη : IsBayesPosterior π (iidProductKernel m κ) η) (θ₀ : Θ) {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) {sieve : Set Θ} (hsieve : MeasurableSet sieve)
    {C : Finset (Measure 𝒳)} (hC_prob : ∀ P ∈ C, IsProbabilityMeasure P)
    (hC_cov : IsHellingerCover ((M * ε) / 33)
      ((κ '' sieve) ∩ {P | M * ε ≤ hellingerMetric (κ θ₀) P}) C)
    (hB_pos : 0 < π.real {θ | κ θ ∈ klBall (κ θ₀) ε}) :
    ∫ x, (η x).real {θ | M * ε ≤ hellingerMetric (κ θ₀) (κ θ)} ∂(iidProductMeasure m (κ θ₀)) ≤
      2 / ((m : ℝ) * ε ^ 2) + (C.card : ℝ) * Real.exp (-((m : ℝ) * M ^ 2 * ε ^ 2 / 16)) +
        (2 / π.real {θ | κ θ ∈ klBall (κ θ₀) ε}) * Real.exp (2 * (m : ℝ) * ε ^ 2) *
          (Real.exp (-((m : ℝ) * M ^ 2 * ε ^ 2 / 16)) + π.real sieveᶜ) := by
  classical
  let _ := Fintype.ofFinite 𝒳; set B : Set Θ := {θ | κ θ ∈ klBall (κ θ₀) ε}
  set U : Set Θ := {θ | M * ε ≤ hellingerMetric (κ θ₀) (κ θ)}; set P₀ := κ θ₀
  set P₀m := iidProductMeasure m P₀
  have hU : MeasurableSet U := (measurable_hellingerMetric_kernel κ θ₀) measurableSet_Ici
  let C' := C.filter fun Q₁ ↦ (32 / 33 : ℝ) * (M * ε) ≤ hellingerMetric P₀ Q₁
  have hC'_cov : IsHellingerCover ((M * ε) / 33)
      ((κ '' sieve) ∩ {P | M * ε ≤ hellingerMetric P₀ P}) C' := by
    rintro _ ⟨⟨θ, hθ, rfl⟩, hP⟩; change M * ε ≤ hellingerMetric P₀ (κ θ) at hP
    obtain ⟨Q₁, hQ₁, hPQ₁⟩ := hC_cov (κ θ) ⟨⟨θ, hθ, rfl⟩, hP⟩; have _ := hC_prob Q₁ hQ₁
    exact ⟨Q₁, Finset.mem_filter.mpr ⟨hQ₁, by
      linarith [hellingerMetric_triangle P₀ Q₁ (κ θ), hellingerMetric_comm Q₁ (κ θ)]⟩, hPQ₁⟩
  let Φ := leCamUnionTest m P₀ C'; have hΦ := leCamUnionTest_mem_Icc m P₀ C'
  have hr : 0 ≤ M * ε := mul_nonneg hM hε.le
  have h_exp : -((m : ℝ) / 16) * (M * ε) ^ 2 = -((m : ℝ) * M ^ 2 * ε ^ 2 / 16) := by ring
  let G : Set (Fin m → 𝒳) := {x | (1 / 2 : ℝ) * π.real B * Real.exp (-2 * (m : ℝ) * ε ^ 2) *
    P₀m.real {x} ≤ (π.bind (iidProductKernel m κ)).real {x}}
  have hG_compl := iidProductMeasure_klBall_good_event_compl_le κ θ₀ hm hε hB_pos
  have hΦ_typeI : ∫ x, Φ x ∂P₀m ≤ (C.card : ℝ) * Real.exp (-((m : ℝ) * M ^ 2 * ε ^ 2 / 16)) := by
    refine (integral_leCamUnionTest_le_exp m P₀ C' (fun Q hQ ↦ hC_prob Q
      (Finset.mem_filter.mp hQ).1) hr fun Q hQ ↦ (Finset.mem_filter.mp hQ).2).trans ?_
    rw [h_exp]; gcongr
    exact Finset.filter_subset (fun Q₁ ↦ (32 / 33 : ℝ) * (M * ε) ≤ hellingerMetric P₀ Q₁) C
  have hpt (x : Fin m → 𝒳) : P₀m.real {x} * (η x).real U ≤ (if x ∈ G then 0 else P₀m.real {x}) +
      P₀m.real {x} * Φ x + (if x ∈ G then P₀m.real {x} * (1 - Φ x) * (η x).real U else 0) := by
    have hη1 : (η x).real U ≤ 1 := measureReal_le_one
    have hΦ0 := (hΦ x).1; have hΦ1 := (hΦ x).2
    by_cases hx : x ∈ G <;> simp only [hx, ↓reduceIte, zero_add, add_zero]
    · exact (mul_le_mul_of_nonneg_left (show (η x).real U ≤ Φ x + (1 - Φ x) * (η x).real U by
        nlinarith) measureReal_nonneg).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_left hη1 measureReal_nonneg).trans
        (by nlinarith [measureReal_nonneg (μ := P₀m) (s := {x})])
  let c : ℝ := (2 / π.real B) * Real.exp (2 * (m : ℝ) * ε ^ 2)
  have hc : 0 < c := mul_pos (div_pos zero_lt_two hB_pos) (Real.exp_pos _)
  have hG_pt (x : Fin m → 𝒳) : (if x ∈ G then P₀m.real {x} * (1 - Φ x) * (η x).real U else 0) ≤
      c * ∫ θ in U, (1 - Φ x) * (iidProductMeasure m (κ θ)).real {x} ∂π := by
    have h1Φ : 0 ≤ 1 - Φ x := sub_nonneg.mpr (hΦ x).2; split_ifs with hx
    · have hid : c * ((1 / 2 : ℝ) * π.real B * Real.exp (-2 * (m : ℝ) * ε ^ 2) * P₀m.real {x}) =
          P₀m.real {x} := by dsimp [c]; rw [show -2 * (m : ℝ) * ε ^ 2 = -(2 * (m : ℝ) * ε ^ 2) by
        ring, Real.exp_neg]; field_simp [hB_pos.ne', Real.exp_ne_zero]
      have hdis : (π.bind (iidProductKernel m κ)).real {x} * (η x).real U =
          ∫ θ in U, (iidProductMeasure m (κ θ)).real {x} ∂π := by
        rw [hη.measureReal_singleton_mul_posterior x hU, ← integral_toReal ((iidProductKernel m
          κ).measurable_coe (measurableSet_singleton x)).aemeasurable
          (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]; rfl
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right (hid ▸ mul_le_mul_of_nonneg_left (show
        _ ≤ (π.bind (iidProductKernel m κ)).real {x} from hx) hc.le) (mul_nonneg h1Φ
        measureReal_nonneg)).trans_eq (by rw [integral_const_mul, ← hdis]; ring)
    · exact mul_nonneg hc.le (setIntegral_nonneg hU fun _ _ ↦ mul_nonneg h1Φ measureReal_nonneg)
  have hU_le : ∫ θ in U, (∫ x, (1 - Φ x) ∂(iidProductMeasure m (κ θ))) ∂π ≤
      Real.exp (-((m : ℝ) * M ^ 2 * ε ^ 2 / 16)) + π.real sieveᶜ := by
    have hg : Integrable (fun θ ↦ ∫ x, (1 - Φ x) ∂(iidProductMeasure m (κ θ))) π := by
      simp_rw [integral_fintype_mul]; exact integrable_finsetSum Finset.univ fun x _ ↦
        (integrable_iidProductMeasure_real κ m x).mul_const _
    have h1 := setIntegral_mono_on hg.integrableOn (integrableOn_const (C :=
      Real.exp (-((m : ℝ) * M ^ 2 * ε ^ 2 / 16)))) (hU.inter hsieve) fun θ ⟨hθU, hθs⟩ ↦
        (integral_one_sub_leCamUnionTest_le_exp m P₀ C' (fun Q hQ ↦ hC_prob Q
          (Finset.mem_filter.mp hQ).1) hr (fun Q hQ ↦ (Finset.mem_filter.mp hQ).2) hC'_cov
          (Q := κ θ) ⟨θ, hθs, rfl⟩ hθU).trans_eq (by rw [h_exp])
    have h2 := setIntegral_mono_on hg.integrableOn (integrableOn_const (C := (1 : ℝ)))
      (hU.diff hsieve) fun _ _ ↦ (integral_mono Integrable.of_finite (integrable_const 1)
        fun x ↦ by linarith [(hΦ x).1]).trans_eq (by simp)
    rw [setIntegral_const, smul_eq_mul] at h1 h2
    rw [← Set.inter_union_sdiff U sieve, setIntegral_union (disjoint_sdiff_self_right.mono_left
      Set.inter_subset_right) (hU.diff hsieve) hg.integrableOn hg.integrableOn]
    exact add_le_add (h1.trans (mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one))
      (h2.trans (by rw [mul_one]; exact measureReal_mono (Set.sdiff_subset_compl U sieve)))
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
  simp only [Finset.sum_add_distrib] at hsum
  have h_Gc : ∑ x, (if x ∈ G then (0 : ℝ) else P₀m.real {x}) = P₀m.real Gᶜ := by
    rw [← integral_indicator_one (μ := P₀m) (s := Gᶜ) MeasurableSet.of_discrete,
      integral_fintype_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ G <;> simp [hx]
  have hG_sum : (∑ x, if x ∈ G then P₀m.real {x} * (1 - Φ x) * (η x).real U else 0) ≤
      c * (Real.exp (-((m : ℝ) * M ^ 2 * ε ^ 2 / 16)) + π.real sieveᶜ) := by
    refine ((Finset.sum_le_sum fun x _ ↦ hG_pt x).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left hU_le hc.le)
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun x _ ↦
      ((integrable_iidProductMeasure_real κ m x).const_mul _).integrableOn]
    exact congrArg (c * ·) (setIntegral_congr_fun hU fun θ _ ↦ by
      rw [integral_fintype_mul]; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _)
  rw [← integral_fintype_mul P₀m, h_Gc, ← integral_fintype_mul P₀m] at hsum; linarith

/-- **Markov tail bound for finite-space Bayesian posterior contraction**. -/
theorem finiteBayesPosterior_tail_le_of_coveringNumber {π : Measure Θ} [IsProbabilityMeasure π]
    (κ : Kernel Θ 𝒳) [IsMarkovKernel κ] {m : ℕ} (hm : 1 ≤ m) {η : Kernel (Fin m → 𝒳) Θ}
    [IsMarkovKernel η] (hη : IsBayesPosterior π (iidProductKernel m κ) η) (θ₀ : Θ) {ε M δ : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hδ : 0 < δ) {sieve : Set Θ} (hsieve : MeasurableSet sieve)
    {C : Finset (Measure 𝒳)} (hC_prob : ∀ P ∈ C, IsProbabilityMeasure P)
    (hC_cov : IsHellingerCover ((M * ε) / 33)
      ((κ '' sieve) ∩ {P | M * ε ≤ hellingerMetric (κ θ₀) P}) C)
    (hB_pos : 0 < π.real {θ | κ θ ∈ klBall (κ θ₀) ε}) :
    (iidProductMeasure m (κ θ₀)).real
        {x | δ ≤ (η x).real {θ | M * ε ≤ hellingerMetric (κ θ₀) (κ θ)}} ≤
      δ⁻¹ * (2 / ((m : ℝ) * ε ^ 2) + (C.card : ℝ) * Real.exp (-((m : ℝ) * M ^ 2 * ε ^ 2 / 16)) +
        (2 / π.real {θ | κ θ ∈ klBall (κ θ₀) ε}) * Real.exp (2 * (m : ℝ) * ε ^ 2) *
          (Real.exp (-((m : ℝ) * M ^ 2 * ε ^ 2 / 16)) + π.real sieveᶜ)) :=
  (le_inv_mul_iff₀ hδ).mpr ((mul_meas_ge_le_integral_of_nonneg (μ := iidProductMeasure m (κ θ₀))
    (f := fun x ↦ (η x).real {θ | M * ε ≤ hellingerMetric (κ θ₀) (κ θ)})
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) Integrable.of_finite δ).trans
    (finiteBayesPosterior_contraction_of_coveringNumber κ hm hη θ₀ hε hM hsieve
      hC_prob hC_cov hB_pos))
end KLGoodEvent

section SequentialContraction
/-- **Sequential asymptotic contraction of expected posterior tail mass** along indexed sequences
of sample spaces `𝒳 k`, parameter spaces `Θ k`, priors `π k`, kernels `κ k`, and `m k`. -/
theorem finiteBayesPosterior_tendsto_integral_contraction {Θ 𝒳 : ℕ → Type*}
    [∀ k, MeasurableSpace (Θ k)] [∀ k, Finite (𝒳 k)] [∀ k, MeasurableSpace (𝒳 k)]
    [∀ k, DiscreteMeasurableSpace (𝒳 k)] {m : ℕ → ℕ} (hm : ∀ᶠ k in atTop, 1 ≤ m k)
    {π : ∀ k, Measure (Θ k)} [∀ k, IsProbabilityMeasure (π k)] (κ : ∀ k, Kernel (Θ k) (𝒳 k))
    [∀ k, IsMarkovKernel (κ k)] {η : ∀ k, Kernel (Fin (m k) → 𝒳 k) (Θ k)}
    [∀ k, IsMarkovKernel (η k)] (hη : ∀ᶠ k in atTop, IsBayesPosterior (π k)
      (iidProductKernel (m k) (κ k)) (η k)) (θ₀ : ∀ k, Θ k) {ε : ℕ → ℝ}
    (hε : ∀ᶠ k in atTop, 0 < ε k) (hmε : Tendsto (fun k ↦ (m k : ℝ) * ε k ^ 2) atTop atTop)
    {sieve : ∀ k, Set (Θ k)} (hsieve : ∀ᶠ k in atTop, MeasurableSet (sieve k))
    {C : ∀ k, Finset (Measure (𝒳 k))} (hC_prob : ∀ᶠ k in atTop, ∀ P ∈ C k, IsProbabilityMeasure P)
    {M c₁ c₂ : ℝ} (hM : 0 ≤ M) (hc₂ : 0 ≤ c₂) (hM_sq : 16 * (c₁ + c₂ + 4) ≤ M ^ 2)
    (hC_cov : ∀ᶠ k in atTop, IsHellingerCover ((M * ε k) / 33)
      ((κ k '' sieve k) ∩ {P | M * ε k ≤ hellingerMetric (κ k (θ₀ k)) P}) (C k))
    (hB_mass : ∀ᶠ k in atTop, Real.exp (-c₁ * ((m k : ℝ) * ε k ^ 2)) ≤
      (π k).real {θ | κ k θ ∈ klBall (κ k (θ₀ k)) (ε k)})
    (hC_card : ∀ᶠ k in atTop, ((C k).card : ℝ) ≤ Real.exp (c₂ * ((m k : ℝ) * ε k ^ 2)))
    (hsieve_res : ∀ᶠ k in atTop,
      (π k).real (sieve k)ᶜ ≤ Real.exp (-(c₁ + 3) * ((m k : ℝ) * ε k ^ 2))) :
    Tendsto (fun k ↦ ∫ x, (η k x).real {θ | M * ε k ≤ hellingerMetric (κ k (θ₀ k)) (κ k θ)}
      ∂(iidProductMeasure (m k) (κ k (θ₀ k)))) atTop (nhds 0) := by
  let u : ℕ → ℝ := fun k ↦ (m k : ℝ) * ε k ^ 2
  have hu_pos : ∀ᶠ k in atTop, 0 < u k := hmε.eventually_gt_atTop 0
  have hc₁ : 0 ≤ c₁ := by
    obtain ⟨k, hkp, hkm⟩ := (hu_pos.and hB_mass).exists
    exact nonneg_of_mul_nonpos_left (by
      linarith [Real.exp_le_one_iff.mp (hkm.trans measureReal_le_one)]) (neg_lt_zero.mpr hkp)
  let rhs : ℕ → ℝ :=
    fun k ↦ 2 / u k + Real.exp (-4 * u k) + 2 * Real.exp (-2 * u k) + 2 * Real.exp (-u k)
  have h_le_rhs : ∀ᶠ k in atTop, ∫ x, (η k x).real
      {θ | M * ε k ≤ hellingerMetric (κ k (θ₀ k)) (κ k θ)}
        ∂(iidProductMeasure (m k) (κ k (θ₀ k))) ≤ rhs k := by
    filter_upwards [hm, hη, hε, hu_pos, hsieve, hC_prob, hC_cov, hB_mass, hC_card, hsieve_res]
      with k hmk hηk hεk huk hsievek hCk_prob hCk_cov hBk hcardk hresk
    have hB_pos := lt_of_lt_of_le (Real.exp_pos _) hBk
    have hbase := finiteBayesPosterior_contraction_of_coveringNumber (κ k) hmk hηk (θ₀ k)
      hεk hM hsievek hCk_prob hCk_cov hB_pos
    rw [show (m k : ℝ) * ε k ^ 2 = u k from rfl, show 2 * (m k : ℝ) * ε k ^ 2 = 2 * u k by
      dsimp [u]; ring, show -((m k : ℝ) * M ^ 2 * ε k ^ 2 / 16) = -(M ^ 2 / 16) * u k by
      dsimp [u]; ring] at hbase
    have h_c : (C k).card * Real.exp (-(M ^ 2 / 16) * u k) ≤ Real.exp (-4 * u k) :=
      (mul_le_mul_of_nonneg_right hcardk (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, Real.exp_le_exp]; nlinarith)
    have h_invB : 2 / (π k).real {θ | κ k θ ∈ klBall (κ k (θ₀ k)) (ε k)} ≤
        2 * Real.exp (c₁ * u k) := (div_le_iff₀ hB_pos).mpr (by
      have hm1 := mul_le_mul_of_nonneg_left hBk (Real.exp_pos (c₁ * u k)).le
      rw [← Real.exp_add, show c₁ * u k + -c₁ * u k = 0 by ring, Real.exp_zero] at hm1; linarith)
    have h1 : 2 / (π k).real {θ | κ k θ ∈ klBall (κ k (θ₀ k)) (ε k)} * Real.exp (2 * u k) *
        (Real.exp (-(M ^ 2 / 16) * u k) + (π k).real (sieve k)ᶜ) ≤
        2 * Real.exp (-2 * u k) + 2 * Real.exp (-u k) := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_right h_invB (Real.exp_pos (2 * u k)).le)
        (add_le_add le_rfl hresk) (by positivity) (by positivity)).trans ?_
      rw [mul_add, mul_assoc (2 : ℝ) _ (Real.exp (2 * u k)), ← Real.exp_add,
        mul_assoc (2 : ℝ), ← Real.exp_add, mul_assoc (2 : ℝ), ← Real.exp_add]
      gcongr; · nlinarith
      · rw [show c₁ * u k + 2 * u k + -(c₁ + 3) * u k = -u k by ring]
    dsimp [rhs]; linarith
  have hexp (a : ℝ) (ha : a < 0) : Tendsto (fun k ↦ Real.exp (a * u k)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop ha hmε)
  have h_rhs : Tendsto rhs atTop (nhds 0) := by
    simpa [rhs] using (((tendsto_const_nhds.div_atTop hmε).add (hexp (-4) (by norm_num))).add
      ((hexp (-2) (by norm_num)).const_mul 2)).add
      (by simpa using (hexp (-1) (by norm_num)).const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg) h_le_rhs

/-- **Sequential asymptotic Bayesian posterior contraction**: posterior mass `≥ δ` outside the
`M * ε k`-Hellinger ball has frequentist probability converging to `0`. -/
theorem finiteBayesPosterior_tendsto_contraction {Θ 𝒳 : ℕ → Type*} [∀ k, MeasurableSpace (Θ k)]
    [∀ k, Finite (𝒳 k)] [∀ k, MeasurableSpace (𝒳 k)] [∀ k, DiscreteMeasurableSpace (𝒳 k)]
    {m : ℕ → ℕ} (hm : ∀ᶠ k in atTop, 1 ≤ m k) {π : ∀ k, Measure (Θ k)}
    [∀ k, IsProbabilityMeasure (π k)] (κ : ∀ k, Kernel (Θ k) (𝒳 k)) [∀ k, IsMarkovKernel (κ k)]
    {η : ∀ k, Kernel (Fin (m k) → 𝒳 k) (Θ k)} [∀ k, IsMarkovKernel (η k)]
    (hη : ∀ᶠ k in atTop, IsBayesPosterior (π k) (iidProductKernel (m k) (κ k)) (η k))
    (θ₀ : ∀ k, Θ k) {ε : ℕ → ℝ} (hε : ∀ᶠ k in atTop, 0 < ε k)
    (hmε : Tendsto (fun k ↦ (m k : ℝ) * ε k ^ 2) atTop atTop) {sieve : ∀ k, Set (Θ k)}
    (hsieve : ∀ᶠ k in atTop, MeasurableSet (sieve k)) {C : ∀ k, Finset (Measure (𝒳 k))}
    (hC_prob : ∀ᶠ k in atTop, ∀ P ∈ C k, IsProbabilityMeasure P) {M c₁ c₂ : ℝ} (hM : 0 ≤ M)
    (hc₂ : 0 ≤ c₂) (hM_sq : 16 * (c₁ + c₂ + 4) ≤ M ^ 2) (hC_cov : ∀ᶠ k in atTop,
      IsHellingerCover ((M * ε k) / 33)
        ((κ k '' sieve k) ∩ {P | M * ε k ≤ hellingerMetric (κ k (θ₀ k)) P}) (C k))
    (hB_mass : ∀ᶠ k in atTop, Real.exp (-c₁ * ((m k : ℝ) * ε k ^ 2)) ≤
      (π k).real {θ | κ k θ ∈ klBall (κ k (θ₀ k)) (ε k)})
    (hC_card : ∀ᶠ k in atTop, ((C k).card : ℝ) ≤ Real.exp (c₂ * ((m k : ℝ) * ε k ^ 2)))
    (hsieve_res : ∀ᶠ k in atTop,
      (π k).real (sieve k)ᶜ ≤ Real.exp (-(c₁ + 3) * ((m k : ℝ) * ε k ^ 2))) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k ↦ (iidProductMeasure (m k) (κ k (θ₀ k))).real
      {x | δ ≤ (η k x).real {θ | M * ε k ≤ hellingerMetric (κ k (θ₀ k)) (κ k θ)}})
      atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (finiteBayesPosterior_tendsto_integral_contraction hm κ hη θ₀ hε hmε hsieve
      hC_prob hM hc₂ hM_sq hC_cov hB_mass hC_card hsieve_res).const_mul δ⁻¹)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun k ↦
      (le_inv_mul_iff₀ hδ).mpr (mul_meas_ge_le_integral_of_nonneg
        (μ := iidProductMeasure (m k) (κ k (θ₀ k)))
        (f := fun x ↦ (η k x).real {θ | M * ε k ≤ hellingerMetric (κ k (θ₀ k)) (κ k θ)})
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) Integrable.of_finite δ))
end SequentialContraction
end Contraction

/-! ### Bernoulli non-vacuity and sharpness witnesses on `Bool` (`ProbabilityTheory`) -/

section Witnesses
private lemma bernoulli_true_real (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulli_false_real (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulli_singleton_ne_zero {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (x : Bool) : bernoulliMeasure true false q {x} ≠ 0 := by
  cases x
  · rw [bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl,
      ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]; exact sub_ne_zero.mpr hq1.ne'
  · rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
      ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]; exact hq0.ne'

private lemma one_div_ten_lt_hellingerMetric_bernoulli : (1 / 10 : ℝ) < hellingerMetric
    (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
    (bernoulliMeasure true false ⟨3 / 4, by norm_num, by norm_num⟩) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₁ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  refine lt_of_pow_lt_pow_left₀ 2 (hellingerMetric_nonneg _ _) ?_
  rw [hellingerMetric_sq, hellingerSq_eq_sum_singleton_of_finite, Fintype.sum_bool,
    bernoulli_true_real, bernoulli_true_real, bernoulli_false_real, bernoulli_false_real]
  have h7 := Real.le_sqrt_of_sq_le (show (7 / 10 : ℝ) ^ 2 ≤ 1 - (p₀ : ℝ) by norm_num [p₀])
  have h14 : √(1 - (p₁ : ℝ)) = 1 / 2 := by
    rw [show 1 - (p₁ : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num [p₁], Real.sqrt_sq (by norm_num)]
  nlinarith [sq_nonneg (√(p₀ : ℝ) - √(p₁ : ℝ))]

private lemma bernoulli_singleton_cover (P₁ : Measure Bool) (κ : Kernel Bool Bool)
    (hκ1 : κ true = P₁) : IsHellingerCover ((1 / 10 : ℝ) / 33)
      ((κ '' Set.univ) ∩ {P | (1 / 10 : ℝ) ≤ hellingerMetric (κ false) P}) {P₁} := by
  rintro P ⟨⟨θ, _, rfl⟩, hfar⟩; cases θ
  · exact absurd hfar (by change ¬ _ ≤ hellingerMetric (κ false) (κ false); simp)
  · exact ⟨P₁, Finset.mem_singleton_self P₁, by rw [hκ1, hellingerMetric_self]; positivity⟩

private lemma bernoulli_near_mem_klBall :
    bernoulliMeasure true false ⟨5 / 8, by norm_num, by norm_num⟩ ∈
      klBall (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) (1 / 2) := by
  set P₀ := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  set Q := bernoulliMeasure true false ⟨5 / 8, by norm_num, by norm_num⟩
  have hQ : ∀ x : Bool, Q {x} ≠ 0 := bernoulli_singleton_ne_zero (by norm_num) (by norm_num)
  have hr : P₀.real {true} / Q.real {true} = 4 / 5 ∧ P₀.real {false} / Q.real {false} = 4 / 3 ∧
      P₀.real {true} = 1 / 2 ∧ P₀.real {false} = 1 / 2 := by
    simp only [P₀, Q, bernoulli_true_real, bernoulli_false_real]; norm_num
  refine (mem_klBall_iff_of_finite (1 / 2)).mpr ⟨inferInstance, fun x _ ↦ hQ x, ?_, ?_⟩
  · rw [toReal_klDiv_eq_sum_singleton_of_finite ((klDiv_ne_top_iff_of_finite P₀ Q).mpr fun x _ ↦
        hQ x), Fintype.sum_bool, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, show (1 / 2 : ℝ) *
        Real.log (4 / 5) + 1 / 2 * Real.log (4 / 3) = 1 / 2 * Real.log ((4 / 5) * (4 / 3)) by
        rw [Real.log_mul (by norm_num) (by norm_num)]; ring]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5 * (4 / 3))]
  · refine (klVariation_le_integral_sq P₀ Q).trans ?_
    rw [integral_fintype_mul, Fintype.sum_bool, Measure.llr_eq_log_real_div_real_singleton P₀ Q
      true (hQ true) (measure_ne_top Q _), Measure.llr_eq_log_real_div_real_singleton P₀ Q false
      (hQ false) (measure_ne_top Q _), hr.1, hr.2.1, hr.2.2.1, hr.2.2.2,
      show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv, neg_sq]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)]

/-- **Witness 1 (non-vacuity on `Bool`)**: for Bernoulli parameters $1/2$ and $3/4$, we exhibit
strictly positive Hellinger distance (`> 1 / 10`), `Ber(5/8) ∈ klBall (Ber(1/2)) (1/2)` distinct
from `Ber(1/2)`, explicit exponential Le Cam bounds, and posterior contraction decaying to `0`. -/
theorem exists_bernoulli_klBall_and_finiteContraction_witness :
    let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let p₁ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let p_near : unitInterval := ⟨5 / 8, by norm_num, by norm_num⟩
    let P₀ : Measure Bool := bernoulliMeasure true false p₀
    let P₁ : Measure Bool := bernoulliMeasure true false p₁
    let Q : Measure Bool := bernoulliMeasure true false p_near
    let κ : Kernel Bool Bool := ⟨fun θ ↦ if θ then P₁ else P₀, Measurable.of_discrete⟩
    let η : ∀ m, Kernel (Fin m → Bool) Bool := fun m ↦ countableBayesPosteriorKernel P₀
      (@iidProductKernel Bool Bool _ _ m κ ⟨fun θ ↦ by cases θ <;> dsimp [κ] <;> infer_instance⟩)
      P₀
    IsMarkovKernel κ ∧ (1 / 10 : ℝ) < hellingerMetric P₀ P₁ ∧ (Q ∈ klBall P₀ (1 / 2) ∧ Q ≠ P₀) ∧
      (∀ m ≥ 1, ∫ x, leCamProductTest m P₀ P₁ x ∂(iidProductMeasure m P₀) ≤
          Real.exp (-((m : ℝ) / 6) * hellingerMetric P₀ P₁ ^ 2) ∧
        ∫ x, (1 - leCamProductTest m P₀ P₁ x) ∂(iidProductMeasure m P₁) ≤
          Real.exp (-((m : ℝ) / 15) * hellingerMetric P₀ P₁ ^ 2) ∧
        ∫ x, (η m x).real {θ | 1 / 10 ≤ hellingerMetric (κ false) (κ θ)}
            ∂(iidProductMeasure m (κ false)) ≤
          2 / ((m : ℝ) * (1 / 90) ^ 2) +
            Real.exp (-((m : ℝ) * (9 : ℝ) ^ 2 * (1 / 90) ^ 2 / 16)) +
            4 * Real.exp (2 * (m : ℝ) * (1 / 90) ^ 2) *
              Real.exp (-((m : ℝ) * (9 : ℝ) ^ 2 * (1 / 90) ^ 2 / 16))) ∧
      Tendsto (fun m ↦ ∫ x, (η m x).real {θ | 1 / 10 ≤ hellingerMetric (κ false) (κ θ)}
          ∂(iidProductMeasure m (κ false))) atTop (nhds 0) := by
  intro p₀ p₁ p_near P₀ P₁ Q κ η
  have hκ : IsMarkovKernel κ := ⟨fun θ ↦ by cases θ <;> dsimp [κ] <;> infer_instance⟩
  let C : Finset (Measure Bool) := {P₁}
  have hC_p : ∀ P ∈ C, IsProbabilityMeasure P := fun _ h ↦
    Finset.mem_singleton.mp h ▸ inferInstance
  have hC_cov : IsHellingerCover (((9 : ℝ) * (1 / 90)) / 33)
      ((κ '' Set.univ) ∩ {P | (9 : ℝ) * (1 / 90) ≤ hellingerMetric (κ false) P}) C := by
    rw [show (9 : ℝ) * (1 / 90) = 1 / 10 by norm_num]; exact bernoulli_singleton_cover P₁ κ rfl
  have hB : (1 / 2 : ℝ) ≤ P₀.real {θ | κ θ ∈ klBall (κ false) (1 / 90)} := by
    have hm : P₀.real {false} ≤ P₀.real {θ | κ θ ∈ klBall (κ false) (1 / 90)} :=
      measureReal_mono (Set.singleton_subset_iff.mpr (klBall_self _ _))
    rwa [bernoulli_false_real, show 1 - (p₀ : ℝ) = 1 / 2 by norm_num [p₀]] at hm
  have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]; linarith [Real.add_one_le_exp 1]
  refine ⟨hκ, one_div_ten_lt_hellingerMetric_bernoulli, ⟨bernoulli_near_mem_klBall, ?_⟩,
    fun m hm ↦ ⟨integral_leCamProductTest_le_exp m P₀ P₁,
      integral_one_sub_leCamProductTest_le_exp m P₀ P₁ P₁
        (by rw [hellingerMetric_self]; exact mul_nonneg (by norm_num) (hellingerMetric_nonneg _ _)),
      ?_⟩, ?_⟩
  · intro heq; have ht := congrArg (fun M : Measure Bool ↦ M.real {true}) heq
    rw [bernoulli_true_real, bernoulli_true_real] at ht; norm_num [p₀, p_near] at ht
  · have hc := finiteBayesPosterior_contraction_of_coveringNumber κ hm
      (isBayesPosterior_countableBayesPosteriorKernel P₀ (iidProductKernel m κ) P₀) false
      (ε := 1 / 90) (M := 9) (by norm_num) (by norm_num) MeasurableSet.univ hC_p hC_cov
      (by linarith)
    rw [show (9 : ℝ) * (1 / 90) = 1 / 10 by norm_num, show (C.card : ℝ) = 1 by simp [C], one_mul,
      show P₀.real (Set.univ : Set Bool)ᶜ = 0 by rw [Set.compl_univ, measureReal_empty], add_zero]
      at hc
    exact hc.trans (by gcongr; exact (div_le_iff₀ (by linarith)).mpr (by linarith))
  · simpa only [show (9 : ℝ) * (1 / 90) = 1 / 10 by norm_num] using
      finiteBayesPosterior_tendsto_integral_contraction (eventually_ge_atTop 1) (fun _ ↦ κ)
        (Eventually.of_forall fun m ↦ isBayesPosterior_countableBayesPosteriorKernel P₀
          (iidProductKernel m κ) P₀) (fun _ ↦ false) (ε := fun _ ↦ 1 / 90)
        (Eventually.of_forall fun _ ↦ by norm_num)
        ((tendsto_natCast_atTop_atTop).atTop_mul_const (by norm_num))
        (Eventually.of_forall fun _ ↦ MeasurableSet.univ) (Eventually.of_forall fun _ ↦ hC_p)
        (M := 9) (c₁ := 1) (c₂ := 0) (by norm_num) (by norm_num) (by norm_num)
        (Eventually.of_forall fun _ ↦ hC_cov) ((eventually_ge_atTop 8100).mono fun m hm ↦
          ((Real.exp_le_exp.mpr (by have : (8100 : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith)
            ).trans h1).trans hB)
        (Eventually.of_forall fun _ ↦ by simp [C])
        (Eventually.of_forall fun _ ↦ by rw [Set.compl_univ, measureReal_empty]; positivity)

/-- **Witness 2 (necessity of KL-ball prior mass)**: under `π = dirac true` assigning mass `0` to
the KL-ball around `κ false = Ber(1/2)`, every Bayes posterior puts mass `1` outside the Hellinger
ball for every `m`. -/
theorem exists_bernoulli_contraction_fails_without_klBall_mass_witness :
    let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let p₁ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let P₀ : Measure Bool := bernoulliMeasure true false p₀
    let P₁ : Measure Bool := bernoulliMeasure true false p₁
    let κ : Kernel Bool Bool := ⟨fun θ ↦ if θ then P₁ else P₀, Measurable.of_discrete⟩
    let π : Measure Bool := Measure.dirac true
    let C : Finset (Measure Bool) := {P₁}
    IsProbabilityMeasure π ∧ IsMarkovKernel κ ∧ IsHellingerCover ((1 / 10 : ℝ) / 33)
      ((κ '' Set.univ) ∩ {P | (1 / 10 : ℝ) ≤ hellingerMetric (κ false) P}) C ∧
      π.real (Set.univ : Set Bool)ᶜ = 0 ∧ π.real {θ | κ θ ∈ klBall (κ false) (1 / 10)} = 0 ∧
      (∀ (m : ℕ) (η : Kernel (Fin m → Bool) Bool) [IsMarkovKernel η],
        IsBayesPosterior π (@iidProductKernel Bool Bool _ _ m κ
          ⟨fun θ ↦ by cases θ <;> dsimp [κ] <;> infer_instance⟩) η →
        (∀ x : Fin m → Bool, (η x).real {θ | 1 / 10 ≤ hellingerMetric (κ false) (κ θ)} = 1) ∧
        ∫ x, (η x).real {θ | 1 / 10 ≤ hellingerMetric (κ false) (κ θ)}
            ∂(iidProductMeasure m (κ false)) = 1) := by
  intro p₀ p₁ P₀ P₁ κ π C
  have hκ : IsMarkovKernel κ := ⟨fun θ ↦ by cases θ <;> dsimp [κ] <;> infer_instance⟩
  have hH := one_div_ten_lt_hellingerMetric_bernoulli
  have hnot : true ∉ {θ | κ θ ∈ klBall (κ false) (1 / 10)} := fun hmem ↦ by
    have hle := klBall_subset_hellingerMetric (μ := κ false) hmem
    have hlt : (1 / 10 : ℝ) ^ 2 < hellingerMetric (κ false) (κ true) ^ 2 :=
      pow_lt_pow_left₀ hH (by norm_num) two_ne_zero; norm_num at hle; linarith
  have hB : π.real {θ | κ θ ∈ klBall (κ false) (1 / 10)} = 0 := le_antisymm
    ((measureReal_mono (s₂ := {false}) fun θ hθ ↦ Bool.eq_false_iff.mpr fun h ↦
      hnot (h ▸ hθ)).trans_eq (by simp [Measure.real, π])) measureReal_nonneg
  refine ⟨inferInstance, hκ, bernoulli_singleton_cover P₁ κ rfl,
    by rw [Set.compl_univ, measureReal_empty], hB, fun m η _ hη ↦ ?_⟩
  have h_pt (x : Fin m → Bool) :
      (η x).real {θ | 1 / 10 ≤ hellingerMetric (κ false) (κ θ)} = 1 := by
    have hdis := hη.lintegral_singleton_mul_posterior x (measurableSet_singleton false)
    rw [lintegral_singleton_eq, show π {false} = 0 by simp [π], zero_mul] at hdis
    have hbp : (π.bind (iidProductKernel m κ)) {x} ≠ 0 := by
      rw [Measure.bind_apply (measurableSet_singleton x) (iidProductKernel m κ).aemeasurable]
      simp only [π, lintegral_dirac, iidProductKernel_apply, iidProductMeasure_singleton]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
        bernoulli_singleton_ne_zero (by norm_num [p₁]) (by norm_num [p₁]) (x j)
    have h1 := measureReal_add_measureReal_compl (μ := η x) (measurableSet_singleton false)
    rw [show ({false} : Set Bool)ᶜ = {true} by ext b; cases b <;> simp, probReal_univ,
      show (η x).real {false} = 0 by simp [Measure.real, (mul_eq_zero.mp hdis).resolve_left hbp],
      zero_add] at h1
    exact le_antisymm measureReal_le_one
      (h1.symm.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hH.le)))
  exact ⟨h_pt, by simp_rw [h_pt]; simp⟩
end Witnesses
end ProbabilityTheory
