/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Measure Space, Lebesgue–Stieltjes Integration, and Weak* Topology on `[a, b]`

Signed-measure and Stieltjes-cumulative calculus on `[a, b] ⊆ ℝ` for measure differential
equations: setwise integration `ODE.mdeIntegral`, embedding of `L¹([a, b])` potentials via
`ODE.radonSignedMeasureOfIntegrable`, right-continuous BV primitives `ODE.stieltjesCumul`, and
the weak* bridge `ODE.toWeakDualIcc`.

## Main declarations

- **Setwise MDE integral**: `ODE.mdeIntegral`, `ODE.mdeIntegral_def`, `ODE.mdeIntegral_zero`,
  `ODE.mdeIntegral_add`, `ODE.mdeIntegral_neg`, `ODE.mdeIntegral_sub`, `ODE.mdeIntegral_smul`,
  `ODE.mdeIntegral_add_fun`, `ODE.mdeIntegral_sub_fun`, `ODE.mdeIntegral_smul_fun`,
  `ODE.mdeIntegral_union_disjoint`, `ODE.mdeIntegral_Icc_eq_mdeIntegral_Icc_add_Ioc`,
  `ODE.mdeIntegral_Icc_eq_add_Ioc`, `ODE.mdeIntegral_Ioc_eq_add_Ioc`, `ODE.mdeIntegral_ofMeasure`,
  `ODE.mdeIntegral_dirac`, `ODE.mdeIntegral_singleton`, `ODE.mdeIntegral_toContinuousMapDual`,
  `ODE.abs_mdeIntegral_le_totalVariation`, `ODE.abs_mdeIntegral_le_of_bound`,
  `ODE.mdeIntegral_nonpos_of_nonpos`.
- **Embedding of `L¹` potentials**: `ODE.radonSignedMeasureOfIntegrable`,
  `ODE.radonSignedMeasureOfIntegrable_def`, `ODE.mdeIntegral_radonSignedMeasureOfIntegrable`,
  `ODE.toContinuousMapDual_radonSignedMeasureOfIntegrable`,
  `ODE.norm_radonSignedMeasureOfIntegrable`, `ODE.radonSignedMeasureOfIntegrable_nonpos_of_ae`.
- **Normalized right-continuous cumulative function**: `ODE.stieltjesCumul`,
  `ODE.stieltjesCumul_def`, `ODE.stieltjesCumul_dirac_left`, `ODE.stieltjesCumul_dirac_of_lt`,
  `ODE.stieltjesCumul_tendsto_right_at_left`, `ODE.stieltjesCumul_tendsto_right`,
  `ODE.stieltjesCumul_radonSignedMeasureOfIntegrable`, `ODE.boundedVariationOn_stieltjesCumul`.
- **Weak* topology bridge**: `ODE.toWeakDualIcc`, `ODE.toWeakDualIcc_def`,
  `ODE.isSeqCompact_closedBall_radonSignedMeasure`, `ODE.norm_le_of_tendsto_weakDualIcc`,
  `ODE.norm_le_liminf_of_tendsto_weakDualIcc`, `ODE.le_zero_of_tendsto_weakDualIcc`,
  `ODE.continuous_toWeakDualIcc_dirac`.
- **Concrete `[0, 1]` witnesses**: `ODE.mde_measureSpace_unitInterval_witnesses`,
  `ODE.norm_dirac_sub_dirac_eq_two_and_tendsto_weakDualIcc`.

## References

* Gang Meng, Yuzhou Tian, Bing Xie, Meirong Zhang, *Characterization of Maximizers for Sums of
  the First Two Eigenvalues of Sturm-Liouville Operators*, arXiv:2603.06019 (2026) (source
  licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ODE

section Helpers

private lemma coe_Icc_meas {a b : ℝ} {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet {x : Icc a b | x.val ∈ S} := measurable_subtypeVal hS

private lemma coe_Icc_eq_meas (a b c : ℝ) : MeasurableSet {x : Icc a b | x.val = c} :=
  coe_Icc_meas (measurableSet_singleton c)

private lemma posPart_eq_zero_of_nonpos {α : Type*} [MeasurableSpace α]
    {μ : RadonSignedMeasure α} (hμ : μ ≤ 0) :
    μ.toSignedMeasure.toJordanDecomposition.posPart = 0 := by
  have hneg := RadonSignedMeasure.negPart_eq_zero_of_nonneg (neg_nonneg.mpr hμ)
  rwa [RadonSignedMeasure.toSignedMeasure_neg, SignedMeasure.toJordanDecomposition_neg] at hneg

private lemma integrable_of_continuousOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ] :
    Integrable (fun x : Icc a b ↦ f x.val) ρ :=
  Continuous.integrable_of_hasCompactSupport
    (hf.comp_continuous continuous_subtypeVal fun x ↦ x.property)
        (HasCompactSupport.of_compactSpace _)

private lemma tendsto_measureReal_Ioc_right {a b : ℝ} (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ]
    (c : ℝ) : Tendsto (fun t ↦ ρ.real {x : Icc a b | x.val ∈ Ioc c t}) (𝓝[>] c) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let A : ℕ → Set (Icc a b) := fun n ↦ {x : Icc a b | x.val ∈ Ioc c (c + 1 / (n + 1 : ℝ))}
  have hanti : Antitone A := fun _ _ h x hx ↦ ⟨hx.1, hx.2.trans (by gcongr)⟩
  have hempty : ⋂ n, A n = ∅ := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false, not_forall, A]
    by_cases hcx : c < x.val
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hcx)
      exact ⟨n, fun h ↦ by linarith [h.2]⟩
    · exact ⟨0, fun h ↦ hcx h.1⟩
  have hseq : Tendsto (fun n ↦ ρ (A n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ρ)
      (fun _ ↦ (coe_Icc_meas measurableSet_Ioc).nullMeasurableSet) hanti ⟨0, measure_ne_top ρ _⟩
    dsimp only [A] at hempty; rw [hempty, measure_empty] at h; exact h
  have hlim : Tendsto (fun n ↦ ρ.real (A n)) atTop (𝓝 0) := by
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hseq
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right c (by positivity : 0 < 1 / (N + 1 : ℝ)))]
    with t ht
  have hN0 : ρ.real (A N) < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hN N le_rfl
  have hsub : {x : Icc a b | x.val ∈ Ioc c t} ⊆ A N := fun _ hx ↦ ⟨hx.1, hx.2.trans ht.2.le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt hN0

private lemma tendsto_radonSignedMeasure_Ioc_right {a b : ℝ} (μ : RadonSignedMeasure (Icc a b))
    (c : ℝ) : Tendsto (fun t ↦ μ {x : Icc a b | x.val ∈ Ioc c t}) (𝓝[>] c) (𝓝 0) := by
  have hp := tendsto_measureReal_Ioc_right μ.toSignedMeasure.toJordanDecomposition.posPart c
  have hn := tendsto_measureReal_Ioc_right μ.toSignedMeasure.toJordanDecomposition.negPart c
  have hsub : Tendsto (fun t ↦
      μ.toSignedMeasure.toJordanDecomposition.posPart.real {x : Icc a b | x.val ∈ Ioc c t} -
      μ.toSignedMeasure.toJordanDecomposition.negPart.real {x : Icc a b | x.val ∈ Ioc c t})
      (𝓝[>] c) (𝓝 0) := by simpa using hp.sub hn
  refine hsub.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [← RadonSignedMeasure.coe_toSignedMeasure,
    μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real (coe_Icc_meas measurableSet_Ioc)]

end Helpers

/-! ### 1. Setwise Lebesgue–Stieltjes integral `ODE.mdeIntegral` -/

section MdeIntegral
variable {a b : ℝ}

/-- Setwise Lebesgue–Stieltjes integral `∫_{Icc a b ∩ S} f(x) dμ(x)` against `μ`. -/
def mdeIntegral (μ : RadonSignedMeasure (Icc a b)) (f : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  ∫ x in {x : Icc a b | x.val ∈ S}, f x.val ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
    ∫ x in {x : Icc a b | x.val ∈ S}, f x.val ∂μ.toSignedMeasure.toJordanDecomposition.negPart

/-- Definitional unfolding of `ODE.mdeIntegral`. -/
theorem mdeIntegral_def (μ : RadonSignedMeasure (Icc a b)) (f : ℝ → ℝ) (S : Set ℝ) :
    mdeIntegral μ f S =
      ∫ x in {x : Icc a b | x.val ∈ S}, f x.val ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x in {x : Icc a b | x.val ∈ S}, f x.val
          ∂μ.toSignedMeasure.toJordanDecomposition.negPart :=
  rfl

private theorem mdeIntegral_eq_vectorMeasure (μ : RadonSignedMeasure (Icc a b))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) {S : Set ℝ} (hS : MeasurableSet S) :
    mdeIntegral μ f S = ∫ᵛ x, ({x : Icc a b | x.val ∈ S}.indicator fun x ↦ f x.val) x
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  have hE := coe_Icc_meas (a := a) (b := b) hS
  rw [mdeIntegral_def, ← integral_indicator hE, ← integral_indicator hE,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _
      ((integrable_of_continuousOn_Icc hf μ.toSignedMeasure.variation).indicator hE)]

@[simp, grind =] theorem mdeIntegral_empty (μ : RadonSignedMeasure (Icc a b)) (f : ℝ → ℝ) :
    mdeIntegral μ f ∅ = 0 := by simp [mdeIntegral_def]

@[simp, grind =] theorem mdeIntegral_inter_Icc (μ : RadonSignedMeasure (Icc a b)) (f : ℝ → ℝ)
    (S : Set ℝ) : mdeIntegral μ f (Icc a b ∩ S) = mdeIntegral μ f S := by
  have hset : {x : Icc a b | x.val ∈ Icc a b ∩ S} = {x : Icc a b | x.val ∈ S} := by ext x; simp
  rw [mdeIntegral_def, mdeIntegral_def, hset]

theorem mdeIntegral_congr_Icc (μ : RadonSignedMeasure (Icc a b)) {f g : ℝ → ℝ}
    (h : EqOn f g (Icc a b)) (S : Set ℝ) : mdeIntegral μ f S = mdeIntegral μ g S := by
  rw [mdeIntegral_def, mdeIntegral_def,
    show (fun x : Icc a b ↦ f x.val) = fun x : Icc a b ↦ g x.val from funext fun x ↦ h x.property]

theorem mdeIntegral_congr_fun (μ : RadonSignedMeasure (Icc a b)) {f g : ℝ → ℝ}
    {S : Set ℝ} (hS : MeasurableSet S) (h : EqOn f g (Icc a b ∩ S)) :
    mdeIntegral μ f S = mdeIntegral μ g S := by
  have hE := coe_Icc_meas (a := a) (b := b) hS
  rw [mdeIntegral_def, mdeIntegral_def, setIntegral_congr_fun hE fun x hx ↦ h ⟨x.property, hx⟩,
    setIntegral_congr_fun hE fun x hx ↦ h ⟨x.property, hx⟩]

@[simp, grind =] theorem mdeIntegral_zero (f : ℝ → ℝ) (S : Set ℝ) :
    mdeIntegral (0 : RadonSignedMeasure (Icc a b)) f S = 0 := by
  simp [mdeIntegral_def, SignedMeasure.toJordanDecomposition_zero]

@[simp, grind =] theorem mdeIntegral_neg (μ : RadonSignedMeasure (Icc a b)) (f : ℝ → ℝ)
    (S : Set ℝ) : mdeIntegral (-μ) f S = -mdeIntegral μ f S := by
  simp [mdeIntegral_def, SignedMeasure.toJordanDecomposition_neg]

private lemma mdeIntegral_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (μ : RadonSignedMeasure (Icc a b))
    (f : ℝ → ℝ) (S : Set ℝ) : mdeIntegral (c • μ) f S = c * mdeIntegral μ f S := by
  have hp : (c • μ).toSignedMeasure.toJordanDecomposition.posPart =
      c.toNNReal • μ.toSignedMeasure.toJordanDecomposition.posPart := by
    rw [RadonSignedMeasure.toSignedMeasure_smul, SignedMeasure.toJordanDecomposition_smul_real,
      JordanDecomposition.real_smul_posPart_nonneg _ _ hc]
  have hn : (c • μ).toSignedMeasure.toJordanDecomposition.negPart =
      c.toNNReal • μ.toSignedMeasure.toJordanDecomposition.negPart := by
    rw [RadonSignedMeasure.toSignedMeasure_smul, SignedMeasure.toJordanDecomposition_smul_real,
      JordanDecomposition.real_smul_negPart_nonneg _ _ hc]
  rw [mdeIntegral_def, hp, hn, Measure.restrict_smul, Measure.restrict_smul,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
    smul_eq_mul, smul_eq_mul, Real.coe_toNNReal c hc, mdeIntegral_def]; ring

@[simp, grind =] theorem mdeIntegral_smul (c : ℝ) (μ : RadonSignedMeasure (Icc a b)) (f : ℝ → ℝ)
    (S : Set ℝ) : mdeIntegral (c • μ) f S = c * mdeIntegral μ f S := by
  by_cases hc : 0 ≤ c
  · exact mdeIntegral_smul_nonneg hc μ f S
  · rw [show c • μ = -((-c) • μ) by rw [neg_smul, neg_neg], mdeIntegral_neg,
      mdeIntegral_smul_nonneg (neg_nonneg.mpr (le_of_not_ge hc))]; ring

/-- Additivity of `ODE.mdeIntegral` in `μ` for continuous integrands on `[a, b]`. -/
@[simp, grind =] theorem mdeIntegral_add (μ ν : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {S : Set ℝ} (hS : MeasurableSet S) :
    mdeIntegral (μ + ν) f S = mdeIntegral μ f S + mdeIntegral ν f S := by
  have hE := coe_Icc_meas (a := a) (b := b) hS
  rw [mdeIntegral_eq_vectorMeasure (μ + ν) hf hS, mdeIntegral_eq_vectorMeasure μ hf hS,
    mdeIntegral_eq_vectorMeasure ν hf hS, RadonSignedMeasure.toSignedMeasure_add,
    VectorMeasure.integral_add_vectorMeasure
      ((integrable_of_continuousOn_Icc hf μ.toSignedMeasure.variation).indicator hE)
      ((integrable_of_continuousOn_Icc hf ν.toSignedMeasure.variation).indicator hE)]

@[simp, grind =] theorem mdeIntegral_sub (μ ν : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {S : Set ℝ} (hS : MeasurableSet S) :
    mdeIntegral (μ - ν) f S = mdeIntegral μ f S - mdeIntegral ν f S := by
  rw [sub_eq_add_neg, mdeIntegral_add μ (-ν) hf hS, mdeIntegral_neg, sub_eq_add_neg]

@[simp, grind =] theorem mdeIntegral_zero_fun (μ : RadonSignedMeasure (Icc a b)) (S : Set ℝ) :
    mdeIntegral μ 0 S = 0 := by simp [mdeIntegral_def]

@[simp, grind =] theorem mdeIntegral_neg_fun (μ : RadonSignedMeasure (Icc a b)) (f : ℝ → ℝ)
    (S : Set ℝ) : mdeIntegral μ (-f) S = -mdeIntegral μ f S := by
  simp [mdeIntegral_def, integral_neg]; ring

@[simp, grind =] theorem mdeIntegral_smul_fun (μ : RadonSignedMeasure (Icc a b)) (c : ℝ)
    (f : ℝ → ℝ) (S : Set ℝ) : mdeIntegral μ (c • f) S = c * mdeIntegral μ f S := by
  simp only [mdeIntegral_def, Pi.smul_apply, smul_eq_mul, integral_const_mul]; ring

/-- Additivity of `ODE.mdeIntegral` in the integrand for continuous functions on `[a, b]`. -/
theorem mdeIntegral_add_fun (μ : RadonSignedMeasure (Icc a b)) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (S : Set ℝ) :
    mdeIntegral μ (f + g) S = mdeIntegral μ f S + mdeIntegral μ g S := by
  rw [mdeIntegral_def, mdeIntegral_def, mdeIntegral_def]; simp only [Pi.add_apply]
  rw [integral_add (integrable_of_continuousOn_Icc hf _).integrableOn
      (integrable_of_continuousOn_Icc hg _).integrableOn,
    integral_add (integrable_of_continuousOn_Icc hf _).integrableOn
      (integrable_of_continuousOn_Icc hg _).integrableOn]; ring

/-- Subtraction linearity of `ODE.mdeIntegral` in the integrand. -/
theorem mdeIntegral_sub_fun (μ : RadonSignedMeasure (Icc a b)) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (S : Set ℝ) :
    mdeIntegral μ (f - g) S = mdeIntegral μ f S - mdeIntegral μ g S := by
  rw [sub_eq_add_neg, mdeIntegral_add_fun μ hf hg.neg S, mdeIntegral_neg_fun, sub_eq_add_neg]

/-- Disjoint-union additivity of `ODE.mdeIntegral` when the second set is measurable. -/
theorem mdeIntegral_union_disjoint (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (S : Set ℝ) {T : Set ℝ} (hT : MeasurableSet T)
    (hd : Disjoint S T) : mdeIntegral μ f (S ∪ T) = mdeIntegral μ f S + mdeIntegral μ f T := by
  have hE2 := coe_Icc_meas (a := a) (b := b) hT
  have hEd : Disjoint {x : Icc a b | x.val ∈ S} {x : Icc a b | x.val ∈ T} := hd.preimage Subtype.val
  rw [mdeIntegral_def, mdeIntegral_def, mdeIntegral_def,
    show {x : Icc a b | x.val ∈ S ∪ T} =
        {x : Icc a b | x.val ∈ S} ∪ {x : Icc a b | x.val ∈ T} from rfl,
    setIntegral_union hEd hE2 (integrable_of_continuousOn_Icc hf _).integrableOn
      (integrable_of_continuousOn_Icc hf _).integrableOn,
    setIntegral_union hEd hE2 (integrable_of_continuousOn_Icc hf _).integrableOn
      (integrable_of_continuousOn_Icc hf _).integrableOn]; ring

/-- Splitting `∫_{[c, e]}` into `∫_{[c, d]} + ∫_{(d, e]}` for `c ≤ d ≤ e`. -/
theorem mdeIntegral_Icc_eq_mdeIntegral_Icc_add_Ioc {c d e : ℝ}
    (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hcd : c ≤ d) (hde : d ≤ e) :
    mdeIntegral μ f (Icc c e) = mdeIntegral μ f (Icc c d) + mdeIntegral μ f (Ioc d e) := by
  rw [← Icc_union_Ioc_eq_Icc hcd hde]
  exact mdeIntegral_union_disjoint μ hf (Icc c d) measurableSet_Ioc
    (disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1)

/-- Splitting `∫_{[c, d]}` into `∫_{\{c\}} + ∫_{(c, d]}` for `c ≤ d`. -/
theorem mdeIntegral_Icc_eq_add_Ioc {c d : ℝ} (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hcd : c ≤ d) :
    mdeIntegral μ f (Icc c d) = mdeIntegral μ f {c} + mdeIntegral μ f (Ioc c d) := by
  rw [← Icc_self c, mdeIntegral_Icc_eq_mdeIntegral_Icc_add_Ioc μ hf le_rfl hcd, Icc_self]

/-- Splitting `∫_{(c, e]}` into `∫_{(c, d]} + ∫_{(d, e]}` for `c ≤ d ≤ e`. -/
theorem mdeIntegral_Ioc_eq_add_Ioc {c d e : ℝ} (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hcd : c ≤ d) (hde : d ≤ e) :
    mdeIntegral μ f (Ioc c e) = mdeIntegral μ f (Ioc c d) + mdeIntegral μ f (Ioc d e) := by
  rw [← Ioc_union_Ioc_eq_Ioc hcd hde]
  exact mdeIntegral_union_disjoint μ hf (Ioc c d) measurableSet_Ioc
    (disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1)

@[simp] theorem mdeIntegral_ofMeasure (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ]
    (f : ℝ → ℝ) (S : Set ℝ) : mdeIntegral (RadonSignedMeasure.ofMeasure ρ) f S =
      ∫ x in {x : Icc a b | x.val ∈ S}, f x.val ∂ρ := by
  have hjd : ρ.toSignedMeasure.toJordanDecomposition =
      ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  rw [mdeIntegral_def, RadonSignedMeasure.ofMeasure_def,
    RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hjd]; simp

@[simp] theorem mdeIntegral_dirac (p : Icc a b) (f : ℝ → ℝ) (S : Set ℝ) :
    mdeIntegral (RadonSignedMeasure.dirac p) f S = S.indicator f p.val := by
  classical
  rw [RadonSignedMeasure.dirac_def, mdeIntegral_ofMeasure, setIntegral_dirac]
  by_cases hp : p.val ∈ S <;> simp [hp]

theorem mdeIntegral_dirac_of_mem (p : Icc a b) (f : ℝ → ℝ) {S : Set ℝ} (hp : p.val ∈ S) :
    mdeIntegral (RadonSignedMeasure.dirac p) f S = f p.val := by simp [hp]

theorem mdeIntegral_dirac_of_notMem (p : Icc a b) (f : ℝ → ℝ) {S : Set ℝ} (hp : p.val ∉ S) :
    mdeIntegral (RadonSignedMeasure.dirac p) f S = 0 := by simp [hp]

/-- Evaluation of `ODE.mdeIntegral` on any singleton `{c}`: `f c * μ {x | x.1 = c}`. -/
@[simp] theorem mdeIntegral_singleton (μ : RadonSignedMeasure (Icc a b)) (f : ℝ → ℝ) (c : ℝ) :
    mdeIntegral μ f {c} = f c * μ {x : Icc a b | x.val = c} := by
  by_cases hc : c ∈ Icc a b
  · have hset : {x : Icc a b | x.val ∈ ({c} : Set ℝ)} = {⟨c, hc⟩} := by
      ext x; simp [Subtype.ext_iff]
    have hset' : {x : Icc a b | x.val = c} = {⟨c, hc⟩} := hset
    rw [mdeIntegral_def, hset, hset', Measure.restrict_singleton, Measure.restrict_singleton,
      integral_smul_measure, integral_smul_measure, integral_dirac, smul_eq_mul, smul_eq_mul,
      ← measureReal_def, ← measureReal_def, ← RadonSignedMeasure.coe_toSignedMeasure,
      μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton _)]; ring
  · have hset' : {x : Icc a b | x.val = c} = ∅ := by
      ext x; exact ⟨fun h ↦ hc (h ▸ x.property), False.elim⟩
    simp [mdeIntegral_def, ← RadonSignedMeasure.coe_toSignedMeasure, hset']

/-- Equivalence between `ODE.mdeIntegral` over `Icc a b` and
`RadonSignedMeasure.toContinuousMapDual`. -/
theorem mdeIntegral_toContinuousMapDual (μ : RadonSignedMeasure (Icc a b)) (g : C(Icc a b, ℝ))
    {f : ℝ → ℝ} (hfg : ∀ x : Icc a b, f x.val = g x) :
    mdeIntegral μ f (Icc a b) = μ.toContinuousMapDual g := by
  have huniv : {x : Icc a b | x.val ∈ Icc a b} = Set.univ := by ext x; simp
  rw [mdeIntegral_def, huniv, Measure.restrict_univ, Measure.restrict_univ, funext hfg,
    RadonSignedMeasure.toContinuousMapDual_apply]

/-- Equivalence between `ODE.mdeIntegral` over `univ` and `toContinuousMapDual`. -/
theorem mdeIntegral_univ_toContinuousMapDual (μ : RadonSignedMeasure (Icc a b)) (g : C(Icc a b, ℝ))
    {f : ℝ → ℝ} (hfg : ∀ x : Icc a b, f x.val = g x) :
    mdeIntegral μ f univ = μ.toContinuousMapDual g := by
  rw [← mdeIntegral_inter_Icc, inter_univ, mdeIntegral_toContinuousMapDual μ g hfg]

/-- Total-variation bound on `ODE.mdeIntegral` over a measurable set `S`. -/
theorem abs_mdeIntegral_le_totalVariation (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ}
    {S : Set ℝ} (hS : MeasurableSet S) {C : ℝ} (hf : ∀ t ∈ Icc a b ∩ S, |f t| ≤ C) :
    |mdeIntegral μ f S| ≤ C * μ.toSignedMeasure.totalVariation.real {x : Icc a b | x.val ∈ S} := by
  have hE := coe_Icc_meas (a := a) (b := b) hS
  have hbd (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ] :
      ‖∫ x in {x : Icc a b | x.val ∈ S}, f x.val ∂ρ‖ ≤ C * ρ.real {x : Icc a b | x.val ∈ S} := by
    have hae : ∀ᵐ x ∂ρ.restrict {x : Icc a b | x.val ∈ S}, ‖f x.val‖ ≤ C := by
      filter_upwards [ae_restrict_mem hE] with x hx; simpa [Real.norm_eq_abs] using hf x.val
          ⟨x.property, hx⟩
    simpa [measureReal_restrict_apply_univ] using norm_integral_le_of_norm_le_const hae
  rw [← Real.norm_eq_abs, mdeIntegral_def]
  calc ‖∫ x in {x : Icc a b | x.val ∈ S}, f x.val ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x in {x : Icc a b | x.val ∈ S}, f x.val ∂μ.toSignedMeasure.toJordanDecomposition.negPart‖
      ≤ ‖∫ x in {x : Icc a b | x.val ∈ S}, f x.val
          ∂μ.toSignedMeasure.toJordanDecomposition.posPart‖ +
          ‖∫ x in {x : Icc a b | x.val ∈ S}, f x.val
            ∂μ.toSignedMeasure.toJordanDecomposition.negPart‖ := norm_sub_le _ _
    _ ≤ C * μ.toSignedMeasure.toJordanDecomposition.posPart.real {x : Icc a b | x.val ∈ S} +
          C * μ.toSignedMeasure.toJordanDecomposition.negPart.real {x : Icc a b | x.val ∈ S} :=
        add_le_add (hbd _) (hbd _)
    _ = C * μ.toSignedMeasure.totalVariation.real {x : Icc a b | x.val ∈ S} := by
        rw [← mul_add, SignedMeasure.totalVariation, measureReal_add_apply]

/-- Norm bound `|mdeIntegral μ f S| ≤ C * ‖μ‖` when `|f| ≤ C` on `Icc a b ∩ S` and `0 ≤ C`. -/
theorem abs_mdeIntegral_le_of_bound (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ t ∈ Icc a b ∩ S, |f t| ≤ C) :
    |mdeIntegral μ f S| ≤ C * ‖μ‖ :=
  (abs_mdeIntegral_le_totalVariation μ hS hf).trans <| mul_le_mul_of_nonneg_left
    ((measureReal_mono (subset_univ _)).trans_eq
      (by rw [RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def])) hC

/-- Sign preservation: a nonpositive measure integrated against a nonnegative function yields a
nonpositive value. -/
theorem mdeIntegral_nonpos_of_nonpos {μ : RadonSignedMeasure (Icc a b)} (hμ : μ ≤ 0) {f : ℝ → ℝ}
    {S : Set ℝ} (hS : MeasurableSet S) (hf : ∀ t ∈ Icc a b ∩ S, 0 ≤ f t) :
    mdeIntegral μ f S ≤ 0 := by
  simp only [mdeIntegral_def, posPart_eq_zero_of_nonpos hμ, Measure.restrict_zero,
    integral_zero_measure, zero_sub, neg_nonpos]
  exact setIntegral_nonneg (coe_Icc_meas hS) fun x hx ↦ hf x.val ⟨x.property, hx⟩

end MdeIntegral

/-! ### 2. Embedding `L¹([a, b])` into `RadonSignedMeasure (Icc a b)` -/

section RadonOfIntegrable
variable {a b : ℝ}

/-- Canonical embedding of `q ∈ L¹([a, b])` into `RadonSignedMeasure (Icc a b)`. -/
def radonSignedMeasureOfIntegrable {q : ℝ → ℝ} (hq : IntegrableOn q (Icc a b)) :
    RadonSignedMeasure (Icc a b) :=
  RadonSignedMeasure.ofSignedMeasure
    (measureIotaLp (Measure.comap Subtype.val volume)
      (((integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hq).toL1 _))

private lemma integrable_comap_of_integrableOn {q : ℝ → ℝ} (hq : IntegrableOn q (Icc a b)) :
    Integrable (fun x : Icc a b ↦ q x.val) (Measure.comap Subtype.val volume) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hq

/-- Definitional bridge expressing `ODE.radonSignedMeasureOfIntegrable` via `measureIota`. -/
theorem radonSignedMeasureOfIntegrable_def {q : ℝ → ℝ} (hq : IntegrableOn q (Icc a b)) :
    radonSignedMeasureOfIntegrable hq =
      RadonSignedMeasure.ofSignedMeasure
        (measureIota (Measure.comap Subtype.val volume) fun x : Icc a b ↦ q x.val) := by
  rw [radonSignedMeasureOfIntegrable, measureIotaLp_apply, measureIota_def, measureIota_def]
  exact congrArg RadonSignedMeasure.ofSignedMeasure
    (WithDensityᵥEq.congr_ae (Integrable.coeFn_toL1 (integrable_comap_of_integrableOn hq)))

@[simp] theorem radonSignedMeasureOfIntegrable_apply {q : ℝ → ℝ} (hq : IntegrableOn q (Icc a b))
    {s : Set (Icc a b)} (hs : MeasurableSet s) :
    radonSignedMeasureOfIntegrable hq s = ∫ t in Subtype.val '' s, q t := by
  have himg := (MeasurableEmbedding.subtypeVal measurableSet_Icc).measurableSet_image.mpr hs
  rw [radonSignedMeasureOfIntegrable_def, RadonSignedMeasure.ofSignedMeasure_apply,
    measureIota_apply (integrable_comap_of_integrableOn hq) hs, ← integral_indicator hs]
  have hfun : s.indicator (fun x : Icc a b ↦ q x.val) =
      fun x : Icc a b ↦ (Subtype.val '' s).indicator q x.val := by
    ext x; by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem (mem_image_of_mem _ hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem
        (by simpa [Subtype.val_injective.mem_set_image] using hx)]
  rw [hfun, integral_subtype_comap measurableSet_Icc ((Subtype.val '' s).indicator q),
    setIntegral_indicator himg, inter_eq_right.mpr (Subtype.coe_image_subset (Icc a b) s)]

@[simp] theorem radonSignedMeasureOfIntegrable_zero :
    radonSignedMeasureOfIntegrable (integrableOn_zero : IntegrableOn (0 : ℝ → ℝ) (Icc a b)) =
      0 := by ext s hs; simp [RadonSignedMeasure.coe_toSignedMeasure, hs]

@[simp] theorem radonSignedMeasureOfIntegrable_neg {q : ℝ → ℝ} (hq : IntegrableOn q (Icc a b)) :
    radonSignedMeasureOfIntegrable hq.neg = -radonSignedMeasureOfIntegrable hq := by
  ext s hs; simp [RadonSignedMeasure.coe_toSignedMeasure, hs, integral_neg]

theorem radonSignedMeasureOfIntegrable_add {q₁ q₂ : ℝ → ℝ} (hq₁ : IntegrableOn q₁ (Icc a b))
    (hq₂ : IntegrableOn q₂ (Icc a b)) :
    radonSignedMeasureOfIntegrable (hq₁.add hq₂) =
      radonSignedMeasureOfIntegrable hq₁ + radonSignedMeasureOfIntegrable hq₂ := by
  ext s hs; have hsub := Subtype.coe_image_subset (Icc a b) s
  simp only [RadonSignedMeasure.coe_toSignedMeasure, RadonSignedMeasure.toSignedMeasure_add,
    add_apply, radonSignedMeasureOfIntegrable_apply _ hs]
  exact integral_add (hq₁.mono_set hsub) (hq₂.mono_set hsub)

theorem radonSignedMeasureOfIntegrable_smul (c : ℝ) {q : ℝ → ℝ}
    (hq : IntegrableOn q (Icc a b)) (hqc : IntegrableOn (fun t ↦ c * q t) (Icc a b)) :
    radonSignedMeasureOfIntegrable hqc = c • radonSignedMeasureOfIntegrable hq := by
  ext s hs
  rw [RadonSignedMeasure.coe_toSignedMeasure, RadonSignedMeasure.coe_toSignedMeasure,
    RadonSignedMeasure.smul_apply, radonSignedMeasureOfIntegrable_apply hqc hs,
    radonSignedMeasureOfIntegrable_apply hq hs, integral_const_mul]

/-- Evaluating `ODE.mdeIntegral` against `radonSignedMeasureOfIntegrable hq` reduces to
`∫ t in Icc a b ∩ S, q t * f t`. -/
theorem mdeIntegral_radonSignedMeasureOfIntegrable {q : ℝ → ℝ} (hq : IntegrableOn q (Icc a b))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) {S : Set ℝ} (hS : MeasurableSet S) :
    mdeIntegral (radonSignedMeasureOfIntegrable hq) f S = ∫ t in Icc a b ∩ S, q t * f t := by
  rw [mdeIntegral_eq_vectorMeasure _ hf hS, radonSignedMeasureOfIntegrable_def,
    RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, measureIota_def,
    VectorMeasure.integral_mul_withDensityᵥ (integrable_comap_of_integrableOn hq)]
  have hfun : (fun x : Icc a b ↦
      ({x : Icc a b | x.val ∈ S}.indicator (fun x ↦ f x.val) x) * q x.val) =
      fun x : Icc a b ↦ (Icc a b ∩ S).indicator (fun t ↦ q t * f t) x.val := by
    ext x; by_cases hx : x.val ∈ S <;> simp [hx, x.property, mul_comm]
  rw [hfun, integral_subtype_comap measurableSet_Icc ((Icc a b ∩ S).indicator fun t ↦ q t * f t),
    setIntegral_indicator (measurableSet_Icc.inter hS), inter_eq_right.mpr inter_subset_left]

/-- Evaluating `toContinuousMapDual` on `radonSignedMeasureOfIntegrable hq` against an extension
`f : ℝ → ℝ` of `g : C(Icc a b, ℝ)`. -/
theorem toContinuousMapDual_radonSignedMeasureOfIntegrable {q : ℝ → ℝ}
    (hq : IntegrableOn q (Icc a b)) (g : C(Icc a b, ℝ)) {f : ℝ → ℝ}
    (hfg : ∀ x : Icc a b, f x.val = g x) :
    (radonSignedMeasureOfIntegrable hq).toContinuousMapDual g = ∫ t in Icc a b, q t * f t := by
  have hfc : ContinuousOn f (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (by funext x; exact hfg x : (Icc a b).domRestrict f = g) ▸ g.continuous
  rw [← mdeIntegral_toContinuousMapDual _ g hfg,
    mdeIntegral_radonSignedMeasureOfIntegrable hq hfc measurableSet_Icc, inter_self]

/-- Evaluating `toContinuousMapDual` on `radonSignedMeasureOfIntegrable hq` via `Set.projIcc`. -/
theorem toContinuousMapDual_radonSignedMeasureOfIntegrable_proj (hab : a ≤ b) {q : ℝ → ℝ}
    (hq : IntegrableOn q (Icc a b)) (g : C(Icc a b, ℝ)) :
    (radonSignedMeasureOfIntegrable hq).toContinuousMapDual g =
      ∫ t in Icc a b, q t * g (Set.projIcc a b hab t) :=
  toContinuousMapDual_radonSignedMeasureOfIntegrable hq g fun x ↦ by
    rw [Set.projIcc_of_mem hab x.property]

/-- Total-variation norm of `radonSignedMeasureOfIntegrable hq` equals `‖q‖_{L¹([a, b])}`. -/
theorem norm_radonSignedMeasureOfIntegrable {q : ℝ → ℝ} (hq : IntegrableOn q (Icc a b)) :
    ‖radonSignedMeasureOfIntegrable hq‖ = ∫ t in Icc a b, |q t| := by
  rw [radonSignedMeasureOfIntegrable_def, RadonSignedMeasure.norm_ofSignedMeasure,
    radonNorm_measureIota_eq_integral_abs (integrable_comap_of_integrableOn hq),
    integral_subtype_comap measurableSet_Icc (fun t ↦ |q t|)]

/-- An `L¹([a, b])` density that is nonpositive a.e. defines a nonpositive signed measure. -/
theorem radonSignedMeasureOfIntegrable_nonpos_of_ae {q : ℝ → ℝ} (hq : IntegrableOn q (Icc a b))
    (hq0 : ∀ᵐ t ∂volume.restrict (Icc a b), q t ≤ 0) : radonSignedMeasureOfIntegrable hq ≤ 0 :=
  RadonSignedMeasure.le_iff.mpr fun s hs ↦ by
    rw [radonSignedMeasureOfIntegrable_apply hq hs]
    exact integral_nonpos_of_ae
      (ae_restrict_of_ae_restrict_of_subset (Subtype.coe_image_subset (Icc a b) s) hq0)

end RadonOfIntegrable

/-! ### 3. Normalized right-continuous cumulative function `ODE.stieltjesCumul` -/

section StieltjesCumul

/-- Normalized cumulative BV function associated to `μ : RadonSignedMeasure (Icc a b)`:
`-μ {x | x.1 = a}` for `t ≤ a` and `μ {x | x.1 ∈ Ioc a t}` for `a < t`. -/
def stieltjesCumul (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) (t : ℝ) : ℝ :=
  if t ≤ a then -μ {x : Icc a b | x.val = a} else μ {x : Icc a b | x.val ∈ Ioc a t}

/-- Definitional unfolding of `ODE.stieltjesCumul`. -/
theorem stieltjesCumul_def (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) (t : ℝ) :
    stieltjesCumul a b μ t =
      if t ≤ a then -μ {x : Icc a b | x.val = a} else μ {x : Icc a b | x.val ∈ Ioc a t} := rfl

theorem stieltjesCumul_of_le (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) {t : ℝ} (ht : t ≤ a) :
    stieltjesCumul a b μ t = -μ {x : Icc a b | x.val = a} := by simp [stieltjesCumul_def, ht]

theorem stieltjesCumul_of_lt (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) {t : ℝ} (ht : a < t) :
    stieltjesCumul a b μ t = μ {x : Icc a b | x.val ∈ Ioc a t} := by
  simp [stieltjesCumul_def, not_le.mpr ht]

@[simp, grind =] theorem stieltjesCumul_zero (a b t : ℝ) :
    stieltjesCumul a b (0 : RadonSignedMeasure (Icc a b)) t = 0 := by simp [stieltjesCumul_def]

@[simp] theorem stieltjesCumul_add (a b : ℝ) (μ ν : RadonSignedMeasure (Icc a b)) (t : ℝ) :
    stieltjesCumul a b (μ + ν) t = stieltjesCumul a b μ t + stieltjesCumul a b ν t := by
  by_cases ht : t ≤ a <;> simp [stieltjesCumul_def, ht]; ring

@[simp] theorem stieltjesCumul_neg (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) (t : ℝ) :
    stieltjesCumul a b (-μ) t = -stieltjesCumul a b μ t := by
  by_cases ht : t ≤ a <;> simp [stieltjesCumul_def, ht]

@[simp] theorem stieltjesCumul_sub_measure (a b : ℝ) (μ ν : RadonSignedMeasure (Icc a b))
    (t : ℝ) : stieltjesCumul a b (μ - ν) t = stieltjesCumul a b μ t - stieltjesCumul a b ν t := by
  by_cases ht : t ≤ a <;> simp [stieltjesCumul_def, ht]; ring

@[simp] theorem stieltjesCumul_smul (a b c : ℝ) (μ : RadonSignedMeasure (Icc a b)) (t : ℝ) :
    stieltjesCumul a b (c • μ) t = c * stieltjesCumul a b μ t := by
  by_cases ht : t ≤ a <;> simp [stieltjesCumul_def, ht]

/-- Increment of `ODE.stieltjesCumul` over `(s, t]` for `a < s ≤ t`. -/
theorem stieltjesCumul_sub {a b : ℝ} (μ : RadonSignedMeasure (Icc a b)) {s t : ℝ} (hs : a < s)
    (hst : s ≤ t) : stieltjesCumul a b μ t - stieltjesCumul a b μ s =
      μ {x : Icc a b | x.val ∈ Ioc s t} := by
  rw [stieltjesCumul_of_lt a b μ (hs.trans_le hst), stieltjesCumul_of_lt a b μ hs]
  have hdisj : Disjoint {x : Icc a b | x.val ∈ Ioc a s} {x : Icc a b | x.val ∈ Ioc s t} :=
    disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  have huni : {x : Icc a b | x.val ∈ Ioc a t} =
      {x : Icc a b | x.val ∈ Ioc a s} ∪ {x : Icc a b | x.val ∈ Ioc s t} := by
    ext x; simp only [mem_ofPred_eq, mem_union]; rw [← mem_union, Ioc_union_Ioc_eq_Ioc hs.le hst]
  rw [← RadonSignedMeasure.coe_toSignedMeasure, ← RadonSignedMeasure.coe_toSignedMeasure,
    ← RadonSignedMeasure.coe_toSignedMeasure, huni,
    VectorMeasure.of_union hdisj (coe_Icc_meas measurableSet_Ioc) (coe_Icc_meas measurableSet_Ioc),
    add_sub_cancel_left]

/-- Pointwise bound `|stieltjesCumul a b μ t| ≤ ‖μ‖`. -/
theorem abs_stieltjesCumul_le_norm (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) (t : ℝ) :
    |stieltjesCumul a b μ t| ≤ ‖μ‖ := by
  by_cases ht : t ≤ a
  · rw [stieltjesCumul_of_le a b μ ht, abs_neg]; exact μ.abs_apply_le_norm _
  · rw [stieltjesCumul_of_lt a b μ (lt_of_not_ge ht)]; exact μ.abs_apply_le_norm _

/-- Cumulative function of `dirac a`: `-1` for `t ≤ a` and `0` for `a < t`. -/
theorem stieltjesCumul_dirac_left {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    stieltjesCumul a b (RadonSignedMeasure.dirac ⟨a, left_mem_Icc.mpr hab⟩) t =
      if t ≤ a then -1 else 0 := by
  by_cases ht : t ≤ a
  · have hmem : (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) ∈ {x : Icc a b | x.val = a} := rfl
    rw [stieltjesCumul_of_le a b _ ht, ite_eq_left ht,
      RadonSignedMeasure.dirac_apply _ (coe_Icc_eq_meas a b a), indicator_of_mem hmem, Pi.one_apply]
  · have hnot : (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) ∉ {x : Icc a b | x.val ∈ Ioc a t} := by simp
    rw [stieltjesCumul_of_lt a b _ (lt_of_not_ge ht), ite_eq_right ht,
      RadonSignedMeasure.dirac_apply _ (coe_Icc_meas measurableSet_Ioc), indicator_of_notMem hnot]

/-- Cumulative function of `dirac p` (`a < p.1`): `0` on `(-∞, p)` and `1` on `[p, ∞)`. -/
theorem stieltjesCumul_dirac_of_lt {a b : ℝ} {p : Icc a b} (hp : a < p.val) (t : ℝ) :
    stieltjesCumul a b (RadonSignedMeasure.dirac p) t = if t < p.val then 0 else 1 := by
  by_cases htp : t < p.val
  · rw [ite_eq_left htp]
    by_cases hta : t ≤ a
    · have hnot : p ∉ {x : Icc a b | x.val = a} := hp.ne'
      rw [stieltjesCumul_of_le a b _ hta, RadonSignedMeasure.dirac_apply _ (coe_Icc_eq_meas a b a),
        indicator_of_notMem hnot, neg_zero]
    · have hnot : p ∉ {x : Icc a b | x.val ∈ Ioc a t} := fun h ↦ htp.not_ge h.2
      rw [stieltjesCumul_of_lt a b _ (lt_of_not_ge hta),
        RadonSignedMeasure.dirac_apply _ (coe_Icc_meas measurableSet_Ioc), indicator_of_notMem hnot]
  · have hmem : p ∈ {x : Icc a b | x.val ∈ Ioc a t} := ⟨hp, not_lt.mp htp⟩
    rw [ite_eq_right htp, stieltjesCumul_of_lt a b _ (hp.trans_le (not_lt.mp htp)),
      RadonSignedMeasure.dirac_apply _ (coe_Icc_meas measurableSet_Ioc),
      indicator_of_mem hmem, Pi.one_apply]

/-- Right-hand limit at the left endpoint: `stieltjesCumul a b μ (a+) = 0`. -/
theorem stieltjesCumul_tendsto_right_at_left (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) :
    Tendsto (stieltjesCumul a b μ) (𝓝[>] a) (𝓝 0) := by
  refine (tendsto_radonSignedMeasure_Ioc_right μ a).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : a < t)
  exact (stieltjesCumul_of_lt a b μ ht).symm

/-- Right-continuity of `ODE.stieltjesCumul` at every point `t > a`. -/
theorem stieltjesCumul_tendsto_right {a b : ℝ} (μ : RadonSignedMeasure (Icc a b)) {t : ℝ}
    (ht : a < t) : Tendsto (stieltjesCumul a b μ) (𝓝[>] t) (𝓝 (stieltjesCumul a b μ t)) := by
  have hadd := (tendsto_radonSignedMeasure_Ioc_right μ t).const_add (stieltjesCumul a b μ t)
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  linarith [stieltjesCumul_sub μ ht hs.le]

/-- Cumulative function of `q ∈ L¹([a, b])` at `t ≤ a` is `0`. -/
theorem stieltjesCumul_radonSignedMeasureOfIntegrable_left {a b : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn q (Icc a b)) {t : ℝ} (ht : t ≤ a) :
    stieltjesCumul a b (radonSignedMeasureOfIntegrable hq) t = 0 := by
  rw [stieltjesCumul_of_le a b _ ht,
    radonSignedMeasureOfIntegrable_apply hq (coe_Icc_eq_meas a b a)]
  have hsub : Subtype.val '' {x : Icc a b | x.val = a} ⊆ {a} := by rintro _ ⟨x, hx, rfl⟩; exact hx
  rw [setIntegral_measure_zero _ (measure_mono_null hsub Real.volume_singleton), neg_zero]

/-- Cumulative function of `q ∈ L¹([a, b])` on `[a, b]` equals `∫ s in a..t, q s`. -/
theorem stieltjesCumul_radonSignedMeasureOfIntegrable {a b : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn q (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    stieltjesCumul a b (radonSignedMeasureOfIntegrable hq) t = ∫ s in a..t, q s := by
  rcases ht.1.eq_or_lt with rfl | hat
  · rw [stieltjesCumul_radonSignedMeasureOfIntegrable_left hq le_rfl,
      intervalIntegral.integral_same]
  · rw [stieltjesCumul_of_lt a b _ hat,
      radonSignedMeasureOfIntegrable_apply hq (coe_Icc_meas measurableSet_Ioc)]
    have himg : Subtype.val '' {x : Icc a b | x.val ∈ Ioc a t} = Ioc a t :=
      Subset.antisymm (by rintro _ ⟨_, h, rfl⟩; exact h)
        (fun s hs ↦ ⟨⟨s, hs.1.le, hs.2.trans ht.2⟩, hs, rfl⟩)
    rw [himg, intervalIntegral.integral_of_le hat.le]

private def stieltjesPart {a b : ℝ} (ρ : Measure (Icc a b)) (t : ℝ) : ℝ :=
  if t ≤ a then -ρ.real {x : Icc a b | x.val = a} else ρ.real {x : Icc a b | x.val ∈ Ioc a t}

private lemma stieltjesPart_mono {a b : ℝ} (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ] :
    Monotone (stieltjesPart (a := a) (b := b) ρ) := fun s t hst ↦ by
  by_cases hs : s ≤ a
  · by_cases ht : t ≤ a <;> simp only [stieltjesPart, hs, ht, ↓reduceIte, le_rfl]
    exact (neg_nonpos.mpr measureReal_nonneg).trans measureReal_nonneg
  · have ht : ¬t ≤ a := fun h ↦ hs (hst.trans h)
    simp only [stieltjesPart, hs, ht, ↓reduceIte]
    exact measureReal_mono fun x hx ↦ ⟨hx.1, hx.2.trans hst⟩

private lemma stieltjesPart_sub_le {a b : ℝ} (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ]
    (s t : ℝ) : stieltjesPart (a := a) (b := b) ρ t - stieltjesPart (a := a) (b := b) ρ s ≤
      ρ.real univ := by
  have hup (x : ℝ) : stieltjesPart (a := a) (b := b) ρ x ≤ ρ.real {x : Icc a b | a < x.val} := by
    by_cases hx : x ≤ a <;> simp only [stieltjesPart, hx, ↓reduceIte]
    · exact (neg_nonpos.mpr measureReal_nonneg).trans measureReal_nonneg
    · exact measureReal_mono fun y hy ↦ hy.1
  have hlo (x : ℝ) : -ρ.real {x : Icc a b | x.val = a} ≤ stieltjesPart (a := a) (b := b) ρ x := by
    by_cases hx : x ≤ a <;> simp only [stieltjesPart, hx, ↓reduceIte, le_rfl]
    exact (neg_nonpos.mpr measureReal_nonneg).trans measureReal_nonneg
  have hdisj : Disjoint {x : Icc a b | a < x.val} {x : Icc a b | x.val = a} :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.ne' hx2
  calc stieltjesPart (a := a) (b := b) ρ t - stieltjesPart (a := a) (b := b) ρ s
      ≤ ρ.real {x : Icc a b | a < x.val} + ρ.real {x : Icc a b | x.val = a} := by
          linarith [hup t, hlo s]
    _ = ρ.real ({x : Icc a b | a < x.val} ∪ {x : Icc a b | x.val = a}) :=
        (measureReal_union hdisj (coe_Icc_eq_meas a b a)).symm
    _ ≤ ρ.real univ := measureReal_mono (subset_univ _)

/-- Sharp total-variation bound on `ODE.stieltjesCumul`: `eVariationOn ≤ ENNReal.ofReal ‖μ‖`. -/
theorem eVariationOn_stieltjesCumul_le (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) :
    eVariationOn (stieltjesCumul a b μ) (Icc a b) ≤ ENNReal.ofReal ‖μ‖ := by
  let p := μ.toSignedMeasure.toJordanDecomposition.posPart
  let q := μ.toSignedMeasure.toJordanDecomposition.negPart
  have hsplit (t : ℝ) : stieltjesCumul a b μ t = stieltjesPart p t - stieltjesPart q t := by
    by_cases ht : t ≤ a
    · rw [stieltjesCumul_of_le a b μ ht, ← RadonSignedMeasure.coe_toSignedMeasure,
        μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real (coe_Icc_eq_meas a b a)]
      simp only [stieltjesPart, ht, ↓reduceIte]; ring
    · rw [stieltjesCumul_of_lt a b μ (lt_of_not_ge ht), ← RadonSignedMeasure.coe_toSignedMeasure,
        μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real (coe_Icc_meas measurableSet_Ioc)]
      simp only [stieltjesPart, ht, ↓reduceIte]; rfl
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  have hp_nn (i : ℕ) : 0 ≤ stieltjesPart p (u (i + 1)) - stieltjesPart p (u i) :=
    sub_nonneg.mpr (stieltjesPart_mono p (hu (Nat.le_succ i)))
  have hq_nn (i : ℕ) : 0 ≤ stieltjesPart q (u (i + 1)) - stieltjesPart q (u i) :=
    sub_nonneg.mpr (stieltjesPart_mono q (hu (Nat.le_succ i)))
  calc ∑ i ∈ Finset.range n, edist (stieltjesCumul a b μ (u (i + 1))) (stieltjesCumul a b μ (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal ((stieltjesPart p (u (i + 1)) -
          stieltjesPart p (u i)) + (stieltjesPart q (u (i + 1)) - stieltjesPart q (u i))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [edist_dist, Real.dist_eq, hsplit (u (i + 1)), hsplit (u i),
          show stieltjesPart p (u (i + 1)) - stieltjesPart q (u (i + 1)) -
            (stieltjesPart p (u i) - stieltjesPart q (u i)) =
            (stieltjesPart p (u (i + 1)) - stieltjesPart p (u i)) -
            (stieltjesPart q (u (i + 1)) - stieltjesPart q (u i)) by ring]
        exact ENNReal.ofReal_le_ofReal
          ((abs_sub _ _).trans (by rw [abs_of_nonneg (hp_nn i), abs_of_nonneg (hq_nn i)]))
    _ = ENNReal.ofReal ((stieltjesPart p (u n) - stieltjesPart p (u 0)) +
          (stieltjesPart q (u n) - stieltjesPart q (u 0))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ add_nonneg (hp_nn i) (hq_nn i),
          Finset.sum_add_distrib, Finset.sum_range_sub (fun i ↦ stieltjesPart p (u i)) n,
          Finset.sum_range_sub (fun i ↦ stieltjesPart q (u i)) n]
    _ ≤ ENNReal.ofReal ‖μ‖ := ENNReal.ofReal_le_ofReal <| calc
        (stieltjesPart p (u n) - stieltjesPart p (u 0)) +
          (stieltjesPart q (u n) - stieltjesPart q (u 0)) ≤ p.real univ + q.real univ :=
          add_le_add (stieltjesPart_sub_le p _ _) (stieltjesPart_sub_le q _ _)
        _ = ‖μ‖ := by
          rw [RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def,
            SignedMeasure.totalVariation, measureReal_add_apply]

/-- Every cumulative function `ODE.stieltjesCumul a b μ` has bounded variation on `Icc a b`. -/
theorem boundedVariationOn_stieltjesCumul (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) :
    BoundedVariationOn (stieltjesCumul a b μ) (Icc a b) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_stieltjesCumul_le a b μ)

end StieltjesCumul

/-! ### 4. Weak* topology bridge `ODE.toWeakDualIcc` -/

section WeakDualBridge
variable {a b : ℝ}

/-- Canonical embedding of `RadonSignedMeasure (Icc a b)` into `WeakDual ℝ C(Icc a b, ℝ)`. -/
def toWeakDualIcc (μ : RadonSignedMeasure (Icc a b)) : WeakDual ℝ C(Icc a b, ℝ) :=
  StrongDual.toWeakDual (signedRieszMarkovEquiv.symm μ)

/-- Definitional unfolding of `ODE.toWeakDualIcc`. -/
theorem toWeakDualIcc_def (μ : RadonSignedMeasure (Icc a b)) :
    toWeakDualIcc μ = StrongDual.toWeakDual (signedRieszMarkovEquiv.symm μ) := rfl

@[simp, grind =] theorem toWeakDualIcc_apply (μ : RadonSignedMeasure (Icc a b))
    (g : C(Icc a b, ℝ)) : toWeakDualIcc μ g = signedRieszMarkovEquiv.symm μ g := rfl

theorem toWeakDualIcc_injective (a b : ℝ) :
    Function.Injective (toWeakDualIcc (a := a) (b := b)) := fun _ _ h ↦
  (signedRieszMarkovEquiv (K := Icc a b)).symm.injective
    ((StrongDual.toWeakDual (𝕜 := ℝ) (E := C(Icc a b, ℝ))).injective h)

@[simp] theorem toWeakDualIcc_zero (a b : ℝ) :
    toWeakDualIcc (0 : RadonSignedMeasure (Icc a b)) = 0 := by rw [toWeakDualIcc_def]; simp

@[simp] theorem toWeakDualIcc_add (μ ν : RadonSignedMeasure (Icc a b)) :
    toWeakDualIcc (μ + ν) = toWeakDualIcc μ + toWeakDualIcc ν := by
  rw [toWeakDualIcc_def, toWeakDualIcc_def, toWeakDualIcc_def]; simp

@[simp] theorem toWeakDualIcc_neg (μ : RadonSignedMeasure (Icc a b)) :
    toWeakDualIcc (-μ) = -toWeakDualIcc μ := by rw [toWeakDualIcc_def, toWeakDualIcc_def]; simp

@[simp] theorem toWeakDualIcc_sub (μ ν : RadonSignedMeasure (Icc a b)) :
    toWeakDualIcc (μ - ν) = toWeakDualIcc μ - toWeakDualIcc ν := by
  rw [toWeakDualIcc_def, toWeakDualIcc_def, toWeakDualIcc_def]; simp

@[simp] theorem toWeakDualIcc_smul (c : ℝ) (μ : RadonSignedMeasure (Icc a b)) :
    toWeakDualIcc (c • μ) = c • toWeakDualIcc μ := by
  rw [toWeakDualIcc_def, toWeakDualIcc_def]; simp

theorem tendsto_toWeakDualIcc_iff {ι : Type*} {l : Filter ι}
    {μ : ι → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)} :
    Tendsto (fun i ↦ toWeakDualIcc (μ i)) l (𝓝 (toWeakDualIcc μ₀)) ↔
      ∀ g : C(Icc a b, ℝ), Tendsto (fun i ↦ signedRieszMarkovEquiv.symm (μ i) g) l
        (𝓝 (signedRieszMarkovEquiv.symm μ₀ g)) :=
  WeakDual.tendsto_iff_forall_eval_tendsto

/-- Image of a norm-closed ball in `WeakDual ℝ C(Icc a b, ℝ)` is sequentially compact. -/
theorem isSeqCompact_image_toWeakDualIcc_closedBall (a b r : ℝ) :
    IsSeqCompact (toWeakDualIcc '' {μ : RadonSignedMeasure (Icc a b) | ‖μ‖ ≤ r}) := by
  have himg : toWeakDualIcc '' {μ : RadonSignedMeasure (Icc a b) | ‖μ‖ ≤ r} =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(Icc a b, ℝ)) r := by
    ext φ
    simp only [mem_image, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine ⟨by rintro ⟨μ, hμ, rfl⟩; simpa [toWeakDualIcc_def] using hμ, fun hφ ↦
      ⟨signedRieszMarkovEquiv (WeakDual.toStrongDual φ), by simpa using hφ, by
        simp [toWeakDualIcc_def]⟩⟩
  rw [himg]; exact WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := C(Icc a b, ℝ)) 0 r

/-- **Sequential Banach–Alaoglu compactness** on `RadonSignedMeasure (Icc a b)`. -/
theorem isSeqCompact_closedBall_radonSignedMeasure {r : ℝ}
    {μ : ℕ → RadonSignedMeasure (Icc a b)} (hμ : ∀ n, ‖μ n‖ ≤ r) :
    ∃ μ₀ : RadonSignedMeasure (Icc a b), ‖μ₀‖ ≤ r ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakDualIcc (μ (φ n))) atTop (𝓝 (toWeakDualIcc μ₀)) := by
  obtain ⟨_, ⟨μ₀, hμ₀, rfl⟩, φ, hφ_mono, hφ_lim⟩ :=
    (isSeqCompact_image_toWeakDualIcc_closedBall a b r) (fun n ↦ ⟨μ n, hμ n, rfl⟩)
  exact ⟨μ₀, hμ₀, φ, hφ_mono, hφ_lim⟩

/-- **Banach–Steinhaus uniform norm bound**: any weak* convergent sequence in
`RadonSignedMeasure (Icc a b)` is uniformly bounded in total variation norm. -/
theorem norm_le_of_tendsto_weakDualIcc {μ : ℕ → RadonSignedMeasure (Icc a b)}
    {μ₀ : RadonSignedMeasure (Icc a b)}
    (htend : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀))) :
    ∃ M : ℝ, ∀ n, ‖μ n‖ ≤ M := by
  have hpt : ∀ g : C(Icc a b, ℝ), ∃ C : ℝ, ∀ n, ‖signedRieszMarkovEquiv.symm (μ n) g‖ ≤ C := by
    intro g
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_toWeakDualIcc_iff.mp htend g) 1 zero_lt_one
    let C₀ : ℝ := (Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
      fun k ↦ ‖signedRieszMarkovEquiv.symm (μ k) g‖
    refine ⟨max (‖signedRieszMarkovEquiv.symm μ₀ g‖ + 1) C₀, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have hd := hN n hn; rw [Real.dist_eq] at hd
      have htri : ‖signedRieszMarkovEquiv.symm (μ n) g‖ ≤
          ‖signedRieszMarkovEquiv.symm μ₀ g‖ + 1 := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [(abs_sub_abs_le_abs_sub _ _).trans hd.le]
      exact htri.trans (le_max_left _ _)
    · exact (Finset.le_sup' (f := fun k ↦ ‖signedRieszMarkovEquiv.symm (μ k) g‖)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := banach_steinhaus hpt; exact ⟨M, fun n ↦ by simpa using hM n⟩

private theorem norm_le_of_tendsto_weakDualIcc_frequently_le {r : ℝ}
    {μ : ℕ → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)}
    (htend : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    (hfreq : ∃ᶠ n in atTop, ‖μ n‖ ≤ r) : ‖μ₀‖ ≤ r := by
  have hfreq' : ∃ᶠ n in atTop, toWeakDualIcc (μ n) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(Icc a b, ℝ)) r :=
    hfreq.mono fun n hn ↦ by simpa [toWeakDualIcc_def] using hn
  have hcl := WeakDual.isClosed_closedBall (0 : StrongDual ℝ C(Icc a b, ℝ)) r
  simpa [toWeakDualIcc_def] using hcl.mem_of_frequently_of_tendsto hfreq' htend

/-- Weak* lower semicontinuity of total variation norm on closed balls. -/
theorem norm_le_of_tendsto_weakDualIcc_of_le {r : ℝ} {μ : ℕ → RadonSignedMeasure (Icc a b)}
    {μ₀ : RadonSignedMeasure (Icc a b)}
    (htend : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    (hbd : ∀ n, ‖μ n‖ ≤ r) : ‖μ₀‖ ≤ r :=
  norm_le_of_tendsto_weakDualIcc_frequently_le htend (Eventually.of_forall hbd).frequently

/-- Weak* lower semicontinuity of total variation norm (`liminf` form). -/
theorem norm_le_liminf_of_tendsto_weakDualIcc {μ : ℕ → RadonSignedMeasure (Icc a b)}
    {μ₀ : RadonSignedMeasure (Icc a b)}
    (htend : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀))) :
    ‖μ₀‖ ≤ Filter.liminf (fun n ↦ ‖μ n‖) atTop := by
  obtain ⟨M, hM⟩ := norm_le_of_tendsto_weakDualIcc htend
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖μ n‖) :=
    Filter.isCoboundedUnder_ge_of_le atTop hM
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  exact norm_le_of_tendsto_weakDualIcc_frequently_le htend
    ((frequently_lt_of_liminf_lt (f := atTop) hcob hr).mono fun _ h ↦ h.le)

/-- Weak* closedness of the nonnegativity cone in `RadonSignedMeasure (Icc a b)`. -/
theorem nonneg_of_tendsto_weakDualIcc {μ : ℕ → RadonSignedMeasure (Icc a b)}
    {μ₀ : RadonSignedMeasure (Icc a b)}
    (htend : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    (hnn : ∀ n, 0 ≤ μ n) : 0 ≤ μ₀ := by
  have hclosed : IsClosed {φ : WeakDual ℝ C(Icc a b, ℝ) | ∀ g, 0 ≤ g → 0 ≤ φ g} :=
    WeakDual.isClosed_setOf_map_nonneg
  have hmem : ∀ n, toWeakDualIcc (μ n) ∈
      {φ : WeakDual ℝ C(Icc a b, ℝ) | ∀ g, 0 ≤ g → 0 ≤ φ g} :=
    fun n g hg ↦ (signedRieszMarkovEquiv_symm_nonneg_iff (μ n)).mp (hnn n) g hg
  exact (signedRieszMarkovEquiv_symm_nonneg_iff μ₀).mpr
    (hclosed.mem_of_tendsto htend (Eventually.of_forall hmem))

/-- Weak* closedness of the nonpositivity cone `{μ | μ ≤ 0}` in
`RadonSignedMeasure (Icc a b)`. -/
theorem le_zero_of_tendsto_weakDualIcc {μ : ℕ → RadonSignedMeasure (Icc a b)}
    {μ₀ : RadonSignedMeasure (Icc a b)}
    (htend : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    (hnp : ∀ n, μ n ≤ 0) : μ₀ ≤ 0 := by
  have hneg : Tendsto (fun n ↦ toWeakDualIcc (-μ n)) atTop (𝓝 (toWeakDualIcc (-μ₀))) := by
    simpa only [toWeakDualIcc_neg] using htend.neg
  exact neg_nonneg.mp (nonneg_of_tendsto_weakDualIcc hneg fun n ↦ neg_nonneg.mpr (hnp n))

/-- Continuity of the Dirac embedding `p ↦ toWeakDualIcc (RadonSignedMeasure.dirac p)`. -/
theorem continuous_toWeakDualIcc_dirac (a b : ℝ) :
    Continuous (fun p : Icc a b ↦ toWeakDualIcc (RadonSignedMeasure.dirac p)) :=
  WeakDual.continuous_of_continuous_eval fun g ↦ by
    simpa only [toWeakDualIcc_apply, signedRieszMarkovEquiv_symm_dirac] using g.continuous

end WeakDualBridge

/-! ### 5. Non-vacuity and sharpness witnesses on `[0, 1]` -/

section Witnesses

/-- Exact total-variation distance between two distinct Dirac point masses. -/
theorem norm_dirac_sub_of_ne {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {x y : α} (hxy : x ≠ y) : ‖RadonSignedMeasure.dirac x - RadonSignedMeasure.dirac y‖ = 2 := by
  have hw (z : α) : SignedMeasure.weightedDirac 1 z = (Measure.dirac z).toSignedMeasure := by
    ext s hs; rw [SignedMeasure.weightedDirac_apply 1 z hs,
      Measure.toSignedMeasure_apply_measurable hs, measureReal_def, Measure.dirac_apply' z hs]
    by_cases hz : z ∈ s <;> simp [hz]
  rw [RadonSignedMeasure.norm_def, RadonSignedMeasure.toSignedMeasure_sub,
    RadonSignedMeasure.dirac_def, RadonSignedMeasure.dirac_def,
    RadonSignedMeasure.ofMeasure_def, RadonSignedMeasure.ofMeasure_def,
    RadonSignedMeasure.toSignedMeasure_ofSignedMeasure,
    RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, ← hw x, ← hw y,
    SignedMeasure.radonNorm_weightedDirac_sub_of_ne 1 1 hxy]; norm_num

/-- Non-vacuity witnesses on `[0, 1]` for `dirac 0`, `dirac (1 / 2)`, and density `-1`. -/
theorem mde_measureSpace_unitInterval_witnesses :
    let p₀ : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let p₁₂ : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let hq : IntegrableOn (fun _ : ℝ ↦ (-1 : ℝ)) (Icc (0 : ℝ) 1) :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    ‖RadonSignedMeasure.dirac p₀‖ = 1 ∧
      stieltjesCumul 0 1 (RadonSignedMeasure.dirac p₀) 0 = -1 ∧
      stieltjesCumul 0 1 (RadonSignedMeasure.dirac p₀) (1 / 2) = 0 ∧
      mdeIntegral (RadonSignedMeasure.dirac p₁₂) (fun t ↦ t ^ 2) (Icc 0 1) = 1 / 4 ∧
      stieltjesCumul 0 1 (RadonSignedMeasure.dirac p₁₂) (1 / 4) = 0 ∧
      stieltjesCumul 0 1 (RadonSignedMeasure.dirac p₁₂) (1 / 2) = 1 ∧
      radonSignedMeasureOfIntegrable hq ≤ 0 ∧ ‖radonSignedMeasureOfIntegrable hq‖ = 1 ∧
      stieltjesCumul 0 1 (radonSignedMeasureOfIntegrable hq) (1 / 2) = -(1 / 2) ∧
      mdeIntegral (radonSignedMeasureOfIntegrable hq) (fun t ↦ t) (Icc 0 1) = -(1 / 2) := by
  intro p₀ p₁₂ hq
  refine ⟨RadonSignedMeasure.norm_dirac p₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p₀] using stieltjesCumul_dirac_left (a := (0 : ℝ)) (b := 1) zero_le_one 0
  · rw [stieltjesCumul_dirac_left zero_le_one (1 / 2)]; norm_num
  · rw [mdeIntegral_dirac_of_mem p₁₂ _ (by norm_num [p₁₂])]; norm_num [p₁₂]
  · rw [stieltjesCumul_dirac_of_lt (p := p₁₂) (by norm_num [p₁₂]) (1 / 4)]; norm_num [p₁₂]
  · rw [stieltjesCumul_dirac_of_lt (p := p₁₂) (by norm_num [p₁₂]) (1 / 2)]; norm_num [p₁₂]
  · exact radonSignedMeasureOfIntegrable_nonpos_of_ae hq (ae_of_all _ fun _ ↦ by norm_num)
  · rw [norm_radonSignedMeasureOfIntegrable hq, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc]; norm_num
  · rw [stieltjesCumul_radonSignedMeasureOfIntegrable hq (by norm_num),
      intervalIntegral.integral_const, smul_eq_mul]; norm_num
  · have hid : ContinuousOn (fun t : ℝ ↦ t) (Icc 0 1) := continuousOn_id
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 := continuousOn_id.intervalIntegrable
    have hsym : ∫ x in (0 : ℝ)..1, (1 - x) = ∫ x in (0 : ℝ)..1, x := by
      simpa using intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) 1 (a := 0) (b := 1)
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul] at hsym
    rw [mdeIntegral_radonSignedMeasureOfIntegrable hq hid measurableSet_Icc, inter_self,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [neg_mul, one_mul]; rw [intervalIntegral.integral_neg]; linarith

/-- Sharpness witness separating the total-variation norm topology from the weak* topology on
`[0, 1]`. -/
theorem norm_dirac_sub_dirac_eq_two_and_tendsto_weakDualIcc :
    let p₀ : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let p₁₂ : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let pSeq : ℕ → Icc (0 : ℝ) 1 := fun n ↦ ⟨1 / 2 + 1 / (n + 3 : ℝ), by
      have hpos : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
      have hle : (1 : ℝ) / (n + 3 : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact ⟨by linarith, by linarith⟩⟩
    ‖RadonSignedMeasure.dirac p₀ - RadonSignedMeasure.dirac p₁₂‖ = 2 ∧
      (∀ n, ‖RadonSignedMeasure.dirac (pSeq n) - RadonSignedMeasure.dirac p₁₂‖ = 2) ∧
      Tendsto (fun n ↦ toWeakDualIcc (RadonSignedMeasure.dirac (pSeq n))) atTop
        (𝓝 (toWeakDualIcc (RadonSignedMeasure.dirac p₁₂))) := by
  intro p₀ p₁₂ pSeq
  have h0_ne : p₀ ≠ p₁₂ := fun h ↦ by
    have hv := congrArg Subtype.val h; norm_num [p₀, p₁₂] at hv
  have hn_ne (n : ℕ) : pSeq n ≠ p₁₂ := fun h ↦ by
    have hv := congrArg Subtype.val h
    have hpos : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
    dsimp [pSeq, p₁₂] at hv; linarith
  have hp_lim : Tendsto pSeq atTop (𝓝 p₁₂) := by
    rw [tendsto_subtype_rng]
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [pSeq, p₁₂] using tendsto_const_nhds.add hinv
  exact ⟨norm_dirac_sub_of_ne h0_ne, fun n ↦ norm_dirac_sub_of_ne (hn_ne n),
    (continuous_toWeakDualIcc_dirac 0 1).continuousAt.tendsto.comp hp_lim⟩

end Witnesses

end ODE

end
