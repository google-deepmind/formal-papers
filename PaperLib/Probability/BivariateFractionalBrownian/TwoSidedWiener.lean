module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.BrownianMotion.Integral.Wiener
import TauCeti.Probability.BrownianMotion.ProjectiveLimit
import TauCeti.Probability.Process.TimeMeasure

/-!
# Two-Sided Wiener Integrals on $L^2(\mathbb{R})$

Given two independent standard pre-Brownian motions `Bpos Bneg : ℝ≥0 → Ω → ℝ` on a probability
space `(Ω, P)`, we construct the two-sided Wiener stochastic integral as a real linear isometry
`twoSidedWienerIntegral : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P` by splitting each
`φ : Lp ℝ 2 (volume : Measure ℝ)` into its positive-half restriction `u ↦ φ u` and reflected
negative-half restriction `u ↦ φ (-u)` on finite horizons `[0, n]`, integrating against `Bpos`
and `Bneg` via `IsPreBrownianReal.wienerIntegral`, and taking the `L²(P)` limit as `n → ∞`.

We further show that two-sided Wiener integrals are centered Gaussian random variables with
covariance equal to the `L²(ℝ)` inner product, form a Gaussian stochastic process indexed by
`Lp ℝ 2 (volume : Measure ℝ)`, have zero covariance when driven by independent pairs of
pre-Brownian motions, and exist on the 4-fold product of
`TauCeti.Probability.brownianProjectiveLimit`.

## Main declarations

* `ProbabilityTheory.twoSidedWienerIntegral`: real linear isometry from
  `Lp ℝ 2 (volume : Measure ℝ)` into `Lp ℝ 2 P` driven by two independent pre-Brownian motions.
* `ProbabilityTheory.twoSidedWienerIntegral_integral_eq_zero`: vanishing expectation of every
  two-sided Wiener integral.
* `ProbabilityTheory.twoSidedWienerIntegral_covariance_eq`: covariance isometry
  `cov[I φ, I ψ; P] = ∫ x : ℝ, φ x * ψ x`.
* `ProbabilityTheory.twoSidedWienerIntegral_isGaussianProcess`: Gaussianity of the process
  `φ ↦ twoSidedWienerIntegral hpos hneg hind φ` on `Lp ℝ 2 (volume : Measure ℝ)`.
* `ProbabilityTheory.twoSidedWienerIntegral_covariance_indep_eq_zero`: orthogonality of two-sided
  Wiener integrals driven by independent pairs of pre-Brownian motions.
* `ProbabilityTheory.exists_two_indep_twoSidedWienerIntegrals`: unconditional existence of two
  independent pairs of independent pre-Brownian motions on the 4-fold canonical Wiener space.

## References

* Hubert Woszczek, Agnieszka Wylomanska, *Cyclic fractional Gaussian noise: time and frequency
  domain properties*, arXiv:2604.22813 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Measure-preserving half-line embeddings and horizon truncation -/

section HalfLineDecomposition

private lemma measurePreserving_coe_timeMeasure (T : ℝ≥0) :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure T) (volume.restrict (Ioc (0 : ℝ) T)) := by
  refine ⟨NNReal.continuous_coe.measurable, ?_⟩
  have hsub : Ioc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun u hu ↦ mem_Ici.mpr hu.1.le
  rw [timeMeasure_def, ← Measure.comap_coe_nnreal_restrict_Ioc, NNReal.coe_zero,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub]

private lemma measurePreserving_neg_coe_timeMeasure (T : ℝ≥0) :
    MeasurePreserving (fun u : ℝ≥0 ↦ -(u : ℝ)) (timeMeasure T)
      (volume.restrict (Ico (-(T : ℝ)) 0)) := by
  refine ⟨NNReal.continuous_coe.neg.measurable, ?_⟩
  have hcomp : (fun u : ℝ≥0 ↦ -(u : ℝ)) = Neg.neg ∘ ((↑) : ℝ≥0 → ℝ) := rfl
  have hpre : Ioc (0 : ℝ) T = Neg.neg ⁻¹' Ico (-(T : ℝ)) 0 := by
    ext x
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hcomp, ← Measure.map_map measurable_neg NNReal.continuous_coe.measurable,
    (measurePreserving_coe_timeMeasure T).map_eq, hpre,
    ← measurableEmbedding_neg.restrict_map, Measure.map_neg_eq_self]

private noncomputable def posPart (T : ℝ≥0) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp ℝ 2 (timeMeasure T) :=
  Lp.compMeasurePreserving ((↑) : ℝ≥0 → ℝ) (measurePreserving_coe_timeMeasure T)
    (((Lp.memLp φ).restrict (Ioc (0 : ℝ) T)).toLp φ)

private noncomputable def negPart (T : ℝ≥0) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp ℝ 2 (timeMeasure T) :=
  Lp.compMeasurePreserving (fun u : ℝ≥0 ↦ -(u : ℝ)) (measurePreserving_neg_coe_timeMeasure T)
    (((Lp.memLp φ).restrict (Ico (-(T : ℝ)) 0)).toLp φ)

private lemma coeFn_posPart (T : ℝ≥0) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(posPart T φ) =ᵐ[timeMeasure T] fun u : ℝ≥0 ↦ φ (u : ℝ) := by
  have h1 : ⇑(((Lp.memLp φ).restrict (Ioc (0 : ℝ) T)).toLp φ) =ᵐ[volume.restrict (Ioc (0 : ℝ) T)]
      ⇑φ :=
    MemLp.coeFn_toLp _
  have h2 : (fun u : ℝ≥0 ↦ (((Lp.memLp φ).restrict (Ioc (0 : ℝ) T)).toLp φ) (u : ℝ)) =ᵐ[
      timeMeasure T] fun u : ℝ≥0 ↦ φ (u : ℝ) :=
    (measurePreserving_coe_timeMeasure T).quasiMeasurePreserving.ae h1
  exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_coe_timeMeasure T)).trans h2

private lemma coeFn_negPart (T : ℝ≥0) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(negPart T φ) =ᵐ[timeMeasure T] fun u : ℝ≥0 ↦ φ (-(u : ℝ)) := by
  have h1 : ⇑(((Lp.memLp φ).restrict (Ico (-(T : ℝ)) 0)).toLp φ) =ᵐ[
      volume.restrict (Ico (-(T : ℝ)) 0)] ⇑φ :=
    MemLp.coeFn_toLp _
  have h2 : (fun u : ℝ≥0 ↦ (((Lp.memLp φ).restrict (Ico (-(T : ℝ)) 0)).toLp φ) (-(u : ℝ))) =ᵐ[
      timeMeasure T] fun u : ℝ≥0 ↦ φ (-(u : ℝ)) :=
    (measurePreserving_neg_coe_timeMeasure T).quasiMeasurePreserving.ae h1
  exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_neg_coe_timeMeasure T)).trans h2

private lemma posPart_add (T : ℝ≥0) (φ ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    posPart T (φ + ψ) = posPart T φ + posPart T ψ := by
  apply Lp.ext
  have hadd : (fun u : ℝ≥0 ↦ (φ + ψ) (u : ℝ)) =ᵐ[timeMeasure T]
      fun u : ℝ≥0 ↦ φ (u : ℝ) + ψ (u : ℝ) :=
    (measurePreserving_coe_timeMeasure T).quasiMeasurePreserving.ae
      (ae_restrict_of_ae (Lp.coeFn_add φ ψ))
  filter_upwards [coeFn_posPart T (φ + ψ), hadd,
    Lp.coeFn_add (posPart T φ) (posPart T ψ), coeFn_posPart T φ, coeFn_posPart T ψ]
    with u h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.add_apply, h4, h5]

private lemma posPart_smul (T : ℝ≥0) (c : ℝ) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    posPart T (c • φ) = c • posPart T φ := by
  apply Lp.ext
  have hsmul : (fun u : ℝ≥0 ↦ (c • φ) (u : ℝ)) =ᵐ[timeMeasure T]
      fun u : ℝ≥0 ↦ c • φ (u : ℝ) :=
    (measurePreserving_coe_timeMeasure T).quasiMeasurePreserving.ae
      (ae_restrict_of_ae (Lp.coeFn_smul c φ))
  filter_upwards [coeFn_posPart T (c • φ), hsmul,
    Lp.coeFn_smul c (posPart T φ), coeFn_posPart T φ] with u h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, h4]

private lemma negPart_add (T : ℝ≥0) (φ ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    negPart T (φ + ψ) = negPart T φ + negPart T ψ := by
  apply Lp.ext
  have hadd : (fun u : ℝ≥0 ↦ (φ + ψ) (-(u : ℝ))) =ᵐ[timeMeasure T]
      fun u : ℝ≥0 ↦ φ (-(u : ℝ)) + ψ (-(u : ℝ)) :=
    (measurePreserving_neg_coe_timeMeasure T).quasiMeasurePreserving.ae
      (ae_restrict_of_ae (Lp.coeFn_add φ ψ))
  filter_upwards [coeFn_negPart T (φ + ψ), hadd,
    Lp.coeFn_add (negPart T φ) (negPart T ψ), coeFn_negPart T φ, coeFn_negPart T ψ]
    with u h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.add_apply, h4, h5]

private lemma negPart_smul (T : ℝ≥0) (c : ℝ) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    negPart T (c • φ) = c • negPart T φ := by
  apply Lp.ext
  have hsmul : (fun u : ℝ≥0 ↦ (c • φ) (-(u : ℝ))) =ᵐ[timeMeasure T]
      fun u : ℝ≥0 ↦ c • φ (-(u : ℝ)) :=
    (measurePreserving_neg_coe_timeMeasure T).quasiMeasurePreserving.ae
      (ae_restrict_of_ae (Lp.coeFn_smul c φ))
  filter_upwards [coeFn_negPart T (c • φ), hsmul,
    Lp.coeFn_smul c (negPart T φ), coeFn_negPart T φ] with u h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, h4]

private lemma norm_sq_eq_integral_sq_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ 2 μ) : ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [sq]

private lemma norm_posPart_sq (T : ℝ≥0) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖posPart T φ‖ ^ 2 = ∫ x in Ioc (0 : ℝ) T, (φ x) ^ 2 := by
  rw [norm_sq_eq_integral_sq_lp]
  have hae : (fun u : ℝ≥0 ↦ (posPart T φ u) ^ 2) =ᵐ[timeMeasure T]
      fun u : ℝ≥0 ↦ (φ (u : ℝ)) ^ 2 := by
    filter_upwards [coeFn_posPart T φ] with u hu
    rw [hu]
  rw [integral_congr_ae hae, (measurePreserving_coe_timeMeasure T).integral_comp
    NNReal.isClosedEmbedding_coe.measurableEmbedding fun x : ℝ ↦ (φ x) ^ 2]

private lemma norm_negPart_sq (T : ℝ≥0) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖negPart T φ‖ ^ 2 = ∫ x in Ico (-(T : ℝ)) 0, (φ x) ^ 2 := by
  rw [norm_sq_eq_integral_sq_lp]
  have hae : (fun u : ℝ≥0 ↦ (negPart T φ u) ^ 2) =ᵐ[timeMeasure T]
      fun u : ℝ≥0 ↦ (φ (-(u : ℝ))) ^ 2 := by
    filter_upwards [coeFn_negPart T φ] with u hu
    rw [hu]
  rw [integral_congr_ae hae, (measurePreserving_neg_coe_timeMeasure T).integral_comp
    (measurableEmbedding_neg.comp NNReal.isClosedEmbedding_coe.measurableEmbedding)
    fun x : ℝ ↦ (φ x) ^ 2]

private lemma ae_of_measure_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ = ν) {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂ν, p x :=
  h ▸ hp

private lemma norm_posPart_sub_extend_sq {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂)
    (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖posPart T₂ φ - timeMeasureExtendLp ℝ hT (posPart T₁ φ)‖ ^ 2 =
      ∫ x in Ioc (T₁ : ℝ) T₂, (φ x) ^ 2 := by
  rw [norm_sq_eq_integral_sq_lp]
  have hae_mem : ∀ᵐ u ∂timeMeasure T₂, u ∈ Ioc 0 T₂ := by
    rw [timeMeasure_def]
    exact ae_restrict_mem measurableSet_Ioc
  have hae_pos1 : ∀ᵐ u ∂timeMeasure T₂, u ∈ Ioc 0 T₁ → posPart T₁ φ u = φ (u : ℝ) := by
    have hres : (timeMeasure T₂).restrict (Ioc 0 T₁) = timeMeasure T₁ := by
      rw [timeMeasure_restrict, min_eq_left hT]
    exact (ae_restrict_iff' measurableSet_Ioc).mp
      (ae_of_measure_eq hres.symm (coeFn_posPart T₁ φ))
  have hae : (fun u : ℝ≥0 ↦ ((posPart T₂ φ - timeMeasureExtendLp ℝ hT (posPart T₁ φ)) u) ^ 2) =ᵐ[
      timeMeasure T₂] fun u : ℝ≥0 ↦ (Ioc (T₁ : ℝ) T₂).indicator (fun x ↦ (φ x) ^ 2) (u : ℝ) := by
    filter_upwards [Lp.coeFn_sub (posPart T₂ φ) (timeMeasureExtendLp ℝ hT (posPart T₁ φ)),
      coeFn_posPart T₂ φ, coeFn_timeMeasureExtendLp (𝕜 := ℝ) hT (posPart T₁ φ),
      hae_mem, hae_pos1] with u hsub hpos2 hext hu2 hpos1
    rw [hsub, Pi.sub_apply, hpos2, hext]
    by_cases hu1 : u ∈ Ioc 0 T₁
    · have hnot : (u : ℝ) ∉ Ioc (T₁ : ℝ) T₂ := fun h ↦ hu1.2.not_gt (NNReal.coe_lt_coe.mp h.1)
      rw [indicator_of_mem hu1, hpos1 hu1, sub_self, sq, mul_zero, indicator_of_notMem hnot]
    · have hgt : T₁ < u := by
        by_contra hle
        exact hu1 ⟨hu2.1, le_of_not_gt hle⟩
      have hmem : (u : ℝ) ∈ Ioc (T₁ : ℝ) T₂ :=
        ⟨NNReal.coe_lt_coe.mpr hgt, NNReal.coe_le_coe.mpr hu2.2⟩
      rw [indicator_of_notMem hu1, sub_zero, indicator_of_mem hmem]
  rw [integral_congr_ae hae, (measurePreserving_coe_timeMeasure T₂).integral_comp
    NNReal.isClosedEmbedding_coe.measurableEmbedding,
    setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc, sup_eq_right.mpr T₁.coe_nonneg, inf_idem]

private lemma norm_negPart_sub_extend_sq {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂)
    (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖negPart T₂ φ - timeMeasureExtendLp ℝ hT (negPart T₁ φ)‖ ^ 2 =
      ∫ x in Ico (-(T₂ : ℝ)) (-(T₁ : ℝ)), (φ x) ^ 2 := by
  rw [norm_sq_eq_integral_sq_lp]
  have hae_mem : ∀ᵐ u ∂timeMeasure T₂, u ∈ Ioc 0 T₂ := by
    rw [timeMeasure_def]
    exact ae_restrict_mem measurableSet_Ioc
  have hae_neg1 : ∀ᵐ u ∂timeMeasure T₂, u ∈ Ioc 0 T₁ → negPart T₁ φ u = φ (-(u : ℝ)) := by
    have hres : (timeMeasure T₂).restrict (Ioc 0 T₁) = timeMeasure T₁ := by
      rw [timeMeasure_restrict, min_eq_left hT]
    exact (ae_restrict_iff' measurableSet_Ioc).mp
      (ae_of_measure_eq hres.symm (coeFn_negPart T₁ φ))
  have hae : (fun u : ℝ≥0 ↦ ((negPart T₂ φ - timeMeasureExtendLp ℝ hT (negPart T₁ φ)) u) ^ 2) =ᵐ[
      timeMeasure T₂] fun u : ℝ≥0 ↦
        (Ico (-(T₂ : ℝ)) (-(T₁ : ℝ))).indicator (fun x ↦ (φ x) ^ 2) (-(u : ℝ)) := by
    filter_upwards [Lp.coeFn_sub (negPart T₂ φ) (timeMeasureExtendLp ℝ hT (negPart T₁ φ)),
      coeFn_negPart T₂ φ, coeFn_timeMeasureExtendLp (𝕜 := ℝ) hT (negPart T₁ φ),
      hae_mem, hae_neg1] with u hsub hneg2 hext hu2 hneg1
    rw [hsub, Pi.sub_apply, hneg2, hext]
    by_cases hu1 : u ∈ Ioc 0 T₁
    · have hnot : -(u : ℝ) ∉ Ico (-(T₂ : ℝ)) (-(T₁ : ℝ)) := fun h ↦
        hu1.2.not_gt (NNReal.coe_lt_coe.mp (by linarith [h.2]))
      rw [indicator_of_mem hu1, hneg1 hu1, sub_self, sq, mul_zero, indicator_of_notMem hnot]
    · have hgt : T₁ < u := by
        by_contra hle
        exact hu1 ⟨hu2.1, le_of_not_gt hle⟩
      have hmem : -(u : ℝ) ∈ Ico (-(T₂ : ℝ)) (-(T₁ : ℝ)) :=
        ⟨neg_le_neg (NNReal.coe_le_coe.mpr hu2.2), neg_lt_neg (NNReal.coe_lt_coe.mpr hgt)⟩
      rw [indicator_of_notMem hu1, sub_zero, indicator_of_mem hmem]
  rw [integral_congr_ae hae, (measurePreserving_neg_coe_timeMeasure T₂).integral_comp
    (measurableEmbedding_neg.comp NNReal.isClosedEmbedding_coe.measurableEmbedding),
    setIntegral_indicator measurableSet_Ico,
    Ico_inter_Ico, sup_idem, inf_eq_right.mpr (neg_nonpos.mpr T₁.coe_nonneg)]

end HalfLineDecomposition

/-! ### Step-function density and orthogonality under independent pre-Brownian motions -/

section StepApproximation

private noncomputable def stepToLp (T : ℝ≥0) :
    ((ℝ≥0 × ℝ≥0) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (timeMeasure T) :=
  Finsupp.linearCombination ℝ fun p : ℝ≥0 × ℝ≥0 ↦
    indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
      measurableSet_Ioc (measure_ne_top _ _) 1

private lemma denseRange_stepToLp (T : ℝ≥0) : DenseRange (stepToLp T) := by
  let S : Set (Set ℝ≥0) := insert {0} {s | ∃ a b : ℝ≥0, s = Ioc a b}
  have hgen : NNReal.measurableSpace = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioc_le ℝ≥0]
      apply MeasurableSpace.generateFrom_le
      rintro s ⟨a, b, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, b, rfl⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro s (rfl | ⟨a, b, rfl⟩)
      · exact measurableSet_singleton 0
      · exact measurableSet_Ioc
  have hpi : IsPiSystem S := by
    rintro u (rfl | ⟨a, b, rfl⟩) v (rfl | ⟨c, d, rfl⟩) hne
    · exact Or.inl (inter_self {0})
    · obtain ⟨x, hx0, hx⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · obtain ⟨x, hx, hx0⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · exact Or.inr ⟨max a c, min b d, Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S := by
    refine ⟨fun n ↦ match n with | 0 => {0} | m + 1 => Ioc 0 (m + 1), ?_, ?_⟩
    · rintro (_ | m)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, m + 1, rfl⟩
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hx : x = 0
      · exact ⟨0, hx⟩
      · obtain ⟨m, hm⟩ := exists_nat_ge x
        refine ⟨m + 1, pos_iff_ne_zero.mpr hx, hm.trans ?_⟩
        exact_mod_cast Nat.le_succ m
  have hfin : ∀ s ∈ S, timeMeasure T s ≠ ∞ := fun s _ ↦ measure_ne_top _ _
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen hpi hcover hfin
  have hspan : (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
      g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) 1}).topologicalClosure = ⊤ := by
    apply top_unique
    rw [← hd]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro g ⟨s, hs, rfl⟩
    rcases hs with rfl | ⟨a, b, rfl⟩
    · have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := {0})
          (measurableSet_singleton 0) (hfin {0} (Or.inl rfl)) (1 : ℝ) = 0 := by
        apply norm_eq_zero.mp
        simp [norm_indicatorConstLp, measureReal_def]
      rw [hz]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨a, b, rfl⟩
  change Dense (Set.range (stepToLp T))
  have hset : Set.range (fun p : ℝ≥0 × ℝ≥0 ↦
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) =
      {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1} := by
    ext g
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨a, b, rfl⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨(a, b), rfl⟩
  have hrange : Set.range (stepToLp T) =
      (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1} :
        Set (Lp ℝ 2 (timeMeasure T))) := by
    rw [← LinearMap.coe_range, stepToLp, Finsupp.range_linearCombination, hset]
  rw [hrange, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hspan, Submodule.top_coe]

private noncomputable def stepEval (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) (path : ℝ≥0 → ℝ) : ℝ :=
  v.sum fun p c ↦ if p.1 ≤ p.2 then c * (path (min p.2 T) - path (min p.1 T)) else 0

private lemma measurable_stepEval (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    Measurable (stepEval T v) := by
  classical
  have heq : stepEval T v = fun path : ℝ≥0 → ℝ ↦
      ∑ p ∈ v.support, if p.1 ≤ p.2 then v p * (path (min p.2 T) - path (min p.1 T)) else 0 := rfl
  rw [heq]
  fun_prop

private lemma coeFn_wienerIntegral_stepToLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    ⇑(hB.wienerIntegral T (stepToLp T v)) =ᵐ[P]
      fun ω ↦ stepEval T v (fun t ↦ B t ω) := by
  have hlin : hB.wienerIntegral T (stepToLp T v) =
      v.sum fun p c ↦
        if p.1 ≤ p.2 then c • (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)) else 0 := by
    rw [stepToLp, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 ≤ p.2
    · simp only [hp, ↓reduceIte]
      rw [map_smul, hB.wienerIntegral_indicatorConstLp_Ioc T hp 1, one_smul]
    · simp only [hp, ↓reduceIte]
      have hemp : Ioc p.1 p.2 = ∅ := Ioc_eq_empty_of_le (le_of_not_ge hp)
      have hzero : indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
          measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) = 0 := by
        simp [hemp]
      rw [hzero, smul_zero, map_zero]
  rw [hlin, Finsupp.sum]
  have hcoe_sum := Lp.coeFn_finsetSum (s := v.support)
    (fun p ↦ if p.1 ≤ p.2 then v p • (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)) else 0)
  have hcoe_terms : ∀ᶠ ω in ae P, ∀ p ∈ v.support,
      (if p.1 ≤ p.2 then v p • (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)) else (0 : Lp ℝ 2 P))
        ω =
      if p.1 ≤ p.2 then v p * (B (min p.2 T) ω - B (min p.1 T) ω) else 0 := by
    refine eventually_all_finset v.support |>.mpr fun p _ ↦ ?_
    by_cases hp : p.1 ≤ p.2
    · simp only [hp, ↓reduceIte]
      filter_upwards [Lp.coeFn_smul (v p) (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)),
        Lp.coeFn_sub (hB.toL2 (min p.2 T)) (hB.toL2 (min p.1 T)),
        hB.coeFn_toL2 (min p.2 T), hB.coeFn_toL2 (min p.1 T)] with ω h1 h2 h3 h4
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4]
    · simp only [hp, ↓reduceIte]
      exact Lp.coeFn_zero ℝ 2 P
  filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
  rw [hsum, Finset.sum_apply, Finset.sum_congr rfl hterms]
  rfl

private lemma indepFun_wienerIntegral_stepToLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hind : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (T₁ T₂ : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) (w : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    IndepFun ⇑(hB₁.wienerIntegral T₁ (stepToLp T₁ v))
      ⇑(hB₂.wienerIntegral T₂ (stepToLp T₂ w)) P :=
  (hind.comp (measurable_stepEval T₁ v) (measurable_stepEval T₂ w)).congr
    (coeFn_wienerIntegral_stepToLp hB₁ T₁ v).symm
    (coeFn_wienerIntegral_stepToLp hB₂ T₂ w).symm

private lemma inner_wienerIntegral_eq_zero_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hind : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (T₁ T₂ : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T₁)) (g : Lp ℝ 2 (timeMeasure T₂)) :
    ⟪hB₁.wienerIntegral T₁ f, hB₂.wienerIntegral T₂ g⟫_ℝ = 0 := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have hstep : ∀ (v w : (ℝ≥0 × ℝ≥0) →₀ ℝ),
      ⟪hB₁.wienerIntegral T₁ (stepToLp T₁ v),
        hB₂.wienerIntegral T₂ (stepToLp T₂ w)⟫_ℝ = 0 := by
    intro v w
    let X : Lp ℝ 2 P := hB₁.wienerIntegral T₁ (stepToLp T₁ v)
    let Y : Lp ℝ 2 P := hB₂.wienerIntegral T₂ (stepToLp T₂ w)
    have hcov : cov[X, Y; P] = 0 :=
      (indepFun_wienerIntegral_stepToLp hB₁ hB₂ hind T₁ T₂ v w).covariance_eq_zero
        (Lp.memLp X) (Lp.memLp Y)
    rw [covariance_eq_sub (Lp.memLp X) (Lp.memLp Y),
      hB₁.integral_wienerIntegral, hB₂.integral_wienerIntegral,
      mul_zero, sub_zero] at hcov
    rw [L2.inner_def]
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans hcov
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    rfl
  have hleft : ∀ (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) (g' : Lp ℝ 2 (timeMeasure T₂)),
      ⟪hB₁.wienerIntegral T₁ (stepToLp T₁ v), hB₂.wienerIntegral T₂ g'⟫_ℝ = 0 := by
    intro v
    refine (denseRange_stepToLp T₂).induction ?_ (isClosed_eq (by fun_prop) continuous_const)
    rintro _ ⟨w, rfl⟩
    exact hstep v w
  refine (denseRange_stepToLp T₁).induction ?_ (isClosed_eq (by fun_prop) continuous_const) f
  rintro _ ⟨v, rfl⟩
  exact hleft v g

end StepApproximation

/-! ### Construction of the two-sided Wiener integral on `L²(ℝ)` -/

section TwoSidedConstruction

private lemma norm_add_sq_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hyx : ⟪y, x⟫_ℝ = 0 := real_inner_comm x y ▸ h
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    h, hyx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

private noncomputable def twoSidedApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Bpos Bneg : ℝ≥0 → Ω → ℝ} (hpos : IsPreBrownianReal Bpos P)
    (hneg : IsPreBrownianReal Bneg P) (n : ℕ) (φ : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 P :=
  hpos.wienerIntegral n (posPart n φ) + hneg.wienerIntegral n (negPart n φ)

private lemma twoSidedApprox_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Bpos Bneg : ℝ≥0 → Ω → ℝ} (hpos : IsPreBrownianReal Bpos P)
    (hneg : IsPreBrownianReal Bneg P) (n : ℕ) (φ ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    twoSidedApprox hpos hneg n (φ + ψ) =
      twoSidedApprox hpos hneg n φ + twoSidedApprox hpos hneg n ψ := by
  simp only [twoSidedApprox, posPart_add, negPart_add, map_add]
  abel

private lemma twoSidedApprox_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Bpos Bneg : ℝ≥0 → Ω → ℝ} (hpos : IsPreBrownianReal Bpos P)
    (hneg : IsPreBrownianReal Bneg P) (n : ℕ) (c : ℝ) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    twoSidedApprox hpos hneg n (c • φ) = c • twoSidedApprox hpos hneg n φ := by
  simp only [twoSidedApprox, posPart_smul, negPart_smul, map_smul, smul_add]

private lemma norm_twoSidedApprox_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Bpos Bneg : ℝ≥0 → Ω → ℝ} (hpos : IsPreBrownianReal Bpos P)
    (hneg : IsPreBrownianReal Bneg P)
    (hind : IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P)
    (n : ℕ) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖twoSidedApprox hpos hneg n φ‖ ^ 2 =
      (∫ x in Ioc (0 : ℝ) n, (φ x) ^ 2) + (∫ x in Ico (-(n : ℝ)) 0, (φ x) ^ 2) := by
  have horth : ⟪hpos.wienerIntegral n (posPart n φ),
      hneg.wienerIntegral n (negPart n φ)⟫_ℝ = 0 :=
    inner_wienerIntegral_eq_zero_of_indep hpos hneg hind n n (posPart n φ) (negPart n φ)
  rw [twoSidedApprox, norm_add_sq_of_inner_eq_zero horth,
    (hpos.wienerIntegral n).norm_map, (hneg.wienerIntegral n).norm_map,
    norm_posPart_sq, norm_negPart_sq]
  simp only [NNReal.coe_natCast]

private lemma norm_twoSidedApprox_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Bpos Bneg : ℝ≥0 → Ω → ℝ} (hpos : IsPreBrownianReal Bpos P)
    (hneg : IsPreBrownianReal Bneg P)
    (hind : IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P)
    {n m : ℕ} (hnm : n ≤ m) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖twoSidedApprox hpos hneg m φ - twoSidedApprox hpos hneg n φ‖ ^ 2 =
      ‖twoSidedApprox hpos hneg m φ‖ ^ 2 - ‖twoSidedApprox hpos hneg n φ‖ ^ 2 := by
  have hn : (n : ℝ≥0) ≤ (m : ℝ≥0) := Nat.cast_le.mpr hnm
  have hpos_eq : hpos.wienerIntegral m (posPart m φ) - hpos.wienerIntegral n (posPart n φ) =
      hpos.wienerIntegral m (posPart m φ - timeMeasureExtendLp ℝ hn (posPart n φ)) := by
    rw [← hpos.wienerIntegral_timeMeasureExtendLp hn (posPart n φ), ← map_sub]
  have hneg_eq : hneg.wienerIntegral m (negPart m φ) - hneg.wienerIntegral n (negPart n φ) =
      hneg.wienerIntegral m (negPart m φ - timeMeasureExtendLp ℝ hn (negPart n φ)) := by
    rw [← hneg.wienerIntegral_timeMeasureExtendLp hn (negPart n φ), ← map_sub]
  have hsub : twoSidedApprox hpos hneg m φ - twoSidedApprox hpos hneg n φ =
      hpos.wienerIntegral m (posPart m φ - timeMeasureExtendLp ℝ hn (posPart n φ)) +
      hneg.wienerIntegral m (negPart m φ - timeMeasureExtendLp ℝ hn (negPart n φ)) := by
    rw [← hpos_eq, ← hneg_eq]
    simp only [twoSidedApprox]
    abel
  have horth : ⟪hpos.wienerIntegral m (posPart m φ - timeMeasureExtendLp ℝ hn (posPart n φ)),
      hneg.wienerIntegral m (negPart m φ - timeMeasureExtendLp ℝ hn (negPart n φ))⟫_ℝ = 0 :=
    inner_wienerIntegral_eq_zero_of_indep hpos hneg hind m m _ _
  rw [hsub, norm_add_sq_of_inner_eq_zero horth,
    (hpos.wienerIntegral m).norm_map, (hneg.wienerIntegral m).norm_map,
    norm_posPart_sub_extend_sq hn φ, norm_negPart_sub_extend_sq hn φ,
    norm_twoSidedApprox_sq hpos hneg hind m φ, norm_twoSidedApprox_sq hpos hneg hind n φ]
  simp only [NNReal.coe_natCast]
  have hint : Integrable (fun x : ℝ ↦ (φ x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp φ).integrable_sq
  have hdisj_pos : Disjoint (Ioc (0 : ℝ) n) (Ioc (n : ℝ) m) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ h1.2.not_gt h2.1
  have hpos_union : (∫ x in Ioc (0 : ℝ) n, (φ x) ^ 2) + (∫ x in Ioc (n : ℝ) m, (φ x) ^ 2) =
      ∫ x in Ioc (0 : ℝ) m, (φ x) ^ 2 := by
    rw [← setIntegral_union hdisj_pos measurableSet_Ioc hint.integrableOn
      hint.integrableOn, Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg n) (Nat.cast_le.mpr hnm)]
  have hdisj_neg : Disjoint (Ico (-(m : ℝ)) (-(n : ℝ))) (Ico (-(n : ℝ)) 0) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ h1.2.not_ge h2.1
  have hneg_union : (∫ x in Ico (-(m : ℝ)) (-(n : ℝ)), (φ x) ^ 2) +
      (∫ x in Ico (-(n : ℝ)) 0, (φ x) ^ 2) = ∫ x in Ico (-(m : ℝ)) 0, (φ x) ^ 2 := by
    rw [← setIntegral_union hdisj_neg measurableSet_Ico hint.integrableOn
      hint.integrableOn, Ico_union_Ico_eq_Ico (neg_le_neg (Nat.cast_le.mpr hnm))
      (neg_nonpos.mpr (Nat.cast_nonneg n))]
  linarith

private lemma tendsto_norm_twoSidedApprox_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Bpos Bneg : ℝ≥0 → Ω → ℝ} (hpos : IsPreBrownianReal Bpos P)
    (hneg : IsPreBrownianReal Bneg P)
    (hind : IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P)
    (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto (fun n : ℕ ↦ ‖twoSidedApprox hpos hneg n φ‖ ^ 2) atTop (𝓝 (‖φ‖ ^ 2)) := by
  have hint : Integrable (fun x : ℝ ↦ (φ x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp φ).integrable_sq
  have heq : (fun n : ℕ ↦ ‖twoSidedApprox hpos hneg n φ‖ ^ 2) =
      fun n : ℕ ↦ ∫ x : ℝ, (Ico (-(n : ℝ)) 0 ∪ Ioc (0 : ℝ) n).indicator
        (fun y ↦ (φ y) ^ 2) x := by
    ext n
    rw [norm_twoSidedApprox_sq hpos hneg hind n φ, add_comm]
    have hdisj : Disjoint (Ico (-(n : ℝ)) 0) (Ioc (0 : ℝ) n) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ h1.2.not_gt h2.1
    rw [← setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn,
      ← integral_indicator (measurableSet_Ico.union measurableSet_Ioc)]
  rw [heq, norm_sq_eq_integral_sq_lp φ]
  refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ (φ x) ^ 2)
    (fun n ↦ hint.aestronglyMeasurable.indicator (measurableSet_Ico.union measurableSet_Ioc))
    hint (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
    by_cases hx : x ∈ Ico (-(n : ℝ)) 0 ∪ Ioc (0 : ℝ) n <;> simp [hx, sq_nonneg]
  · have hae0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hae0] with x hx0
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hxn : |x| ≤ n := hN.trans (Nat.cast_le.mpr hn)
    have hmem : x ∈ Ico (-(n : ℝ)) 0 ∪ Ioc (0 : ℝ) n := by
      rcases lt_or_gt_of_ne hx0 with hx | hx
      · exact Or.inl ⟨by linarith [neg_abs_le x], hx⟩
      · exact Or.inr ⟨hx, (le_abs_self x).trans hxn⟩
    rw [indicator_of_mem hmem]

private lemma cauchySeq_twoSidedApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Bpos Bneg : ℝ≥0 → Ω → ℝ} (hpos : IsPreBrownianReal Bpos P)
    (hneg : IsPreBrownianReal Bneg P)
    (hind : IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P)
    (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    CauchySeq (fun n : ℕ ↦ twoSidedApprox hpos hneg n φ) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hcauchy : CauchySeq (fun n : ℕ ↦ ‖twoSidedApprox hpos hneg n φ‖ ^ 2) :=
    (tendsto_norm_twoSidedApprox_sq hpos hneg hind φ).cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖twoSidedApprox hpos hneg m φ - twoSidedApprox hpos hneg n φ‖ ^ 2 < ε ^ 2 := by
    rcases le_total n m with hnm | hmn
    · rw [norm_twoSidedApprox_sub_sq hpos hneg hind hnm φ]
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN m hm n hn)
    · rw [norm_sub_rev, norm_twoSidedApprox_sub_sq hpos hneg hind hmn φ]
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn m hm)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- **Two-sided Wiener stochastic integral** on `L²(ℝ)`: given two independent standard
pre-Brownian motions `Bpos Bneg : ℝ≥0 → Ω → ℝ` under `P`, `twoSidedWienerIntegral hpos hneg hind`
is the unique real linear isometry `Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P` sending
`φ` to `∫₀^∞ φ(u) dBpos_u + ∫₀^∞ φ(-u) dBneg_u` in `L²(P)`. -/
noncomputable def twoSidedWienerIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Bpos Bneg : ℝ≥0 → Ω → ℝ} (hpos : IsPreBrownianReal Bpos P)
    (hneg : IsPreBrownianReal Bneg P)
    (hind : IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P where
  toFun φ :=
    Classical.choose (cauchySeq_tendsto_of_complete (u := fun n : ℕ ↦
      hpos.wienerIntegral n
        (Lp.compMeasurePreserving ((↑) : ℝ≥0 → ℝ)
          (by exact measurePreserving_coe_timeMeasure n)
          (((Lp.memLp φ).restrict (Ioc (0 : ℝ) n)).toLp φ)) +
      hneg.wienerIntegral n
        (Lp.compMeasurePreserving (fun u : ℝ≥0 ↦ -(u : ℝ))
          (by exact measurePreserving_neg_coe_timeMeasure n)
          (((Lp.memLp φ).restrict (Ico (-(n : ℝ)) 0)).toLp φ)))
      (by exact cauchySeq_twoSidedApprox hpos hneg hind φ))
  map_add' φ ψ := by
    have h1 := Classical.choose_spec
      (cauchySeq_tendsto_of_complete (cauchySeq_twoSidedApprox hpos hneg hind φ))
    have h2 := Classical.choose_spec
      (cauchySeq_tendsto_of_complete (cauchySeq_twoSidedApprox hpos hneg hind ψ))
    have h12 := Classical.choose_spec
      (cauchySeq_tendsto_of_complete (cauchySeq_twoSidedApprox hpos hneg hind (φ + ψ)))
    have hsum : Tendsto (fun n : ℕ ↦ twoSidedApprox hpos hneg n (φ + ψ)) atTop
        (𝓝 (Classical.choose (cauchySeq_tendsto_of_complete
            (cauchySeq_twoSidedApprox hpos hneg hind φ)) +
          Classical.choose (cauchySeq_tendsto_of_complete
            (cauchySeq_twoSidedApprox hpos hneg hind ψ)))) := by
      simpa only [twoSidedApprox_add] using h1.add h2
    exact tendsto_nhds_unique h12 hsum
  map_smul' c φ := by
    have h1 := Classical.choose_spec
      (cauchySeq_tendsto_of_complete (cauchySeq_twoSidedApprox hpos hneg hind φ))
    have h2 := Classical.choose_spec
      (cauchySeq_tendsto_of_complete (cauchySeq_twoSidedApprox hpos hneg hind (c • φ)))
    have hsmul : Tendsto (fun n : ℕ ↦ twoSidedApprox hpos hneg n (c • φ)) atTop
        (𝓝 (c • Classical.choose (cauchySeq_tendsto_of_complete
            (cauchySeq_twoSidedApprox hpos hneg hind φ)))) := by
      simpa only [twoSidedApprox_smul] using h1.const_smul c
    exact tendsto_nhds_unique h2 hsmul
  norm_map' φ := by
    have hlim := Classical.choose_spec
      (cauchySeq_tendsto_of_complete (cauchySeq_twoSidedApprox hpos hneg hind φ))
    have hnorm1 : Tendsto (fun n : ℕ ↦ ‖twoSidedApprox hpos hneg n φ‖ ^ 2) atTop
        (𝓝 (‖Classical.choose (cauchySeq_tendsto_of_complete
          (cauchySeq_twoSidedApprox hpos hneg hind φ))‖ ^ 2)) :=
      ((continuous_norm.continuousAt.tendsto).comp hlim).pow 2
    have hnorm2 := tendsto_norm_twoSidedApprox_sq hpos hneg hind φ
    have hsq : ‖Classical.choose (cauchySeq_tendsto_of_complete
        (cauchySeq_twoSidedApprox hpos hneg hind φ))‖ ^ 2 = ‖φ‖ ^ 2 :=
      tendsto_nhds_unique hnorm1 hnorm2
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private lemma tendsto_twoSidedApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Bpos Bneg : ℝ≥0 → Ω → ℝ} (hpos : IsPreBrownianReal Bpos P)
    (hneg : IsPreBrownianReal Bneg P)
    (hind : IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P)
    (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto (fun n : ℕ ↦ twoSidedApprox hpos hneg n φ) atTop
      (𝓝 (twoSidedWienerIntegral hpos hneg hind φ)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_twoSidedApprox hpos hneg hind φ))

end TwoSidedConstruction

/-! ### Expectation, covariance, Gaussian process property, and independent pairs -/

section Properties

/-- Every two-sided Wiener stochastic integral has expectation zero under `P`. -/
theorem twoSidedWienerIntegral_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Bpos Bneg : ℝ≥0 → Ω → ℝ}
    (hpos : IsPreBrownianReal Bpos P) (hneg : IsPreBrownianReal Bneg P)
    (hind : IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P)
    (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ ω, twoSidedWienerIntegral hpos hneg hind φ ω ∂P = 0 := by
  have := hpos.isGaussianProcess.isProbabilityMeasure
  let oneP : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  let Φ : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ oneP
  have hΦ_eq (Y : Lp ℝ 2 P) : Φ Y = ∫ ω, Y ω ∂P := by
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
    rw [h1]
    simp [RCLike.inner_apply]
  have h_approx (n : ℕ) : Φ (twoSidedApprox hpos hneg n φ) = 0 := by
    rw [hΦ_eq, twoSidedApprox]
    have hadd : ∫ ω, (hpos.wienerIntegral n (posPart n φ) +
        hneg.wienerIntegral n (negPart n φ)) ω ∂P =
        ∫ ω, hpos.wienerIntegral n (posPart n φ) ω ∂P +
        ∫ ω, hneg.wienerIntegral n (negPart n φ) ω ∂P := by
      rw [integral_congr_ae (Lp.coeFn_add _ _)]
      exact integral_add ((Lp.memLp _).integrable (by norm_num))
        ((Lp.memLp _).integrable (by norm_num))
    rw [hadd, hpos.integral_wienerIntegral, hneg.integral_wienerIntegral, add_zero]
  have htend : Tendsto (fun n : ℕ ↦ Φ (twoSidedApprox hpos hneg n φ)) atTop
      (𝓝 (Φ (twoSidedWienerIntegral hpos hneg hind φ))) :=
    (Φ.continuous.tendsto _).comp (tendsto_twoSidedApprox hpos hneg hind φ)
  have hconst : (fun n : ℕ ↦ Φ (twoSidedApprox hpos hneg n φ)) = fun _ ↦ 0 :=
    funext h_approx
  rw [hconst] at htend
  rw [← hΦ_eq]
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- The covariance of two two-sided Wiener integrals equals the `L²(ℝ)` inner product
`∫ x : ℝ, φ x * ψ x`. -/
theorem twoSidedWienerIntegral_covariance_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Bpos Bneg : ℝ≥0 → Ω → ℝ}
    (hpos : IsPreBrownianReal Bpos P) (hneg : IsPreBrownianReal Bneg P)
    (hind : IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P)
    (φ ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    cov[twoSidedWienerIntegral hpos hneg hind φ, twoSidedWienerIntegral hpos hneg hind ψ; P] =
      ∫ x : ℝ, φ x * ψ x := by
  have := hpos.isGaussianProcess.isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),
    twoSidedWienerIntegral_integral_eq_zero, twoSidedWienerIntegral_integral_eq_zero,
    mul_zero, sub_zero]
  simp only [Pi.mul_apply]
  have hinner : ⟪twoSidedWienerIntegral hpos hneg hind φ,
      twoSidedWienerIntegral hpos hneg hind ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ :=
    (twoSidedWienerIntegral hpos hneg hind).inner_map_map φ ψ
  have hL : ∫ ω, twoSidedWienerIntegral hpos hneg hind φ ω *
      twoSidedWienerIntegral hpos hneg hind ψ ω ∂P =
      ⟪twoSidedWienerIntegral hpos hneg hind φ, twoSidedWienerIntegral hpos hneg hind ψ⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
  have hR : ⟪φ, ψ⟫_ℝ = ∫ x : ℝ, φ x * ψ x := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
  rw [hL, hinner, hR]

private lemma tendstoInDistribution_of_tendsto_lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Lp ℝ 2 P} {Y : Lp ℝ 2 P}
    (hX : Tendsto X atTop (𝓝 Y)) :
    TendstoInDistribution (fun n ↦ ⇑(X n)) atTop (⇑Y) (fun _ ↦ P) P := by
  have heLp : Tendsto (fun n ↦ eLpNorm (⇑(X n) - ⇑Y) 2 P) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖X n - Y‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hX
    have hcoe : (fun n ↦ ENNReal.ofReal ‖X n - Y‖) =
        fun n ↦ eLpNorm (⇑(X n) - ⇑Y) 2 P := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae (Lp.coeFn_sub (X n) Y)]
    rw [← hcoe, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  exact (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp).tendstoInDistribution
    fun n ↦ (Lp.stronglyMeasurable (X n)).aemeasurable

private lemma charFun_map_add_eq_mul_of_tendsto_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Lp ℝ 2 P} {Xseq Yseq : ℕ → Lp ℝ 2 P}
    (hX : Tendsto Xseq atTop (𝓝 X)) (hY : Tendsto Yseq atTop (𝓝 Y))
    (hind : ∀ k, IndepFun ⇑(Xseq k) ⇑(Yseq k) P) (t : ℝ) :
    charFun (P.map (⇑(X + Y))) t = charFun (P.map (⇑X)) t * charFun (P.map (⇑Y)) t := by
  have hcfX := (tendstoInDistribution_of_tendsto_lp hX).tendsto_charFun t
  have hcfY := (tendstoInDistribution_of_tendsto_lp hY).tendsto_charFun t
  have hcfXY := (tendstoInDistribution_of_tendsto_lp (hX.add hY)).tendsto_charFun t
  have hprod : (fun k ↦ charFun (P.map (⇑(Xseq k + Yseq k))) t) =
      fun k ↦ charFun (P.map (⇑(Xseq k))) t * charFun (P.map (⇑(Yseq k))) t := by
    ext k
    rw [Measure.map_congr (Lp.coeFn_add (Xseq k) (Yseq k)),
      (hind k).charFun_map_add_eq_mul (Lp.stronglyMeasurable (Xseq k)).aemeasurable
        (Lp.stronglyMeasurable (Yseq k)).aemeasurable,
      Pi.mul_apply]
  rw [hprod] at hcfXY
  exact tendsto_nhds_unique hcfXY (hcfX.mul hcfY)

private lemma hasLaw_twoSidedApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Bpos Bneg : ℝ≥0 → Ω → ℝ} (hpos : IsPreBrownianReal Bpos P)
    (hneg : IsPreBrownianReal Bneg P)
    (hind : IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P)
    (n : ℕ) (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    HasLaw (twoSidedApprox hpos hneg n φ)
      (gaussianReal 0 (‖twoSidedApprox hpos hneg n φ‖₊ ^ 2)) P := by
  have := hpos.isGaussianProcess.isProbabilityMeasure
  refine ⟨(Lp.stronglyMeasurable _).aemeasurable, ?_⟩
  obtain ⟨u, hu_mem, hu_tend⟩ :=
    mem_closure_iff_seq_limit.mp ((denseRange_stepToLp n) (posPart n φ))
  obtain ⟨w, hw_mem, hw_tend⟩ :=
    mem_closure_iff_seq_limit.mp ((denseRange_stepToLp n) (negPart n φ))
  choose v hv using hu_mem
  choose z hz using hw_mem
  have hv_tend : Tendsto (fun k ↦ stepToLp n (v k)) atTop (𝓝 (posPart n φ)) := by
    simpa only [hv] using hu_tend
  have hz_tend : Tendsto (fun k ↦ stepToLp n (z k)) atTop (𝓝 (negPart n φ)) := by
    simpa only [hz] using hw_tend
  have hX_tend : Tendsto (fun k ↦ hpos.wienerIntegral n (stepToLp n (v k))) atTop
      (𝓝 (hpos.wienerIntegral n (posPart n φ))) :=
    ((hpos.wienerIntegral n).continuous.tendsto _).comp hv_tend
  have hY_tend : Tendsto (fun k ↦ hneg.wienerIntegral n (stepToLp n (z k))) atTop
      (𝓝 (hneg.wienerIntegral n (negPart n φ))) :=
    ((hneg.wienerIntegral n).continuous.tendsto _).comp hz_tend
  apply Measure.ext_of_charFun
  ext t
  have hnorm_sq : (‖posPart n φ‖₊ ^ 2 + ‖negPart n φ‖₊ ^ 2 : ℝ≥0) =
      ‖twoSidedApprox hpos hneg n φ‖₊ ^ 2 := by
    ext
    push_cast
    have horth : ⟪hpos.wienerIntegral n (posPart n φ),
        hneg.wienerIntegral n (negPart n φ)⟫_ℝ = 0 :=
      inner_wienerIntegral_eq_zero_of_indep hpos hneg hind n n (posPart n φ) (negPart n φ)
    rw [twoSidedApprox, norm_add_sq_of_inner_eq_zero horth,
      (hpos.wienerIntegral n).norm_map, (hneg.wienerIntegral n).norm_map]
  rw [twoSidedApprox] at hnorm_sq ⊢
  rw [charFun_map_add_eq_mul_of_tendsto_indep hX_tend hY_tend
    (fun k ↦ indepFun_wienerIntegral_stepToLp hpos hneg hind n n (v k) (z k)) t,
    (hpos.hasLaw_wienerIntegral n (posPart n φ)).map_eq,
    (hneg.hasLaw_wienerIntegral n (negPart n φ)).map_eq,
    charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal,
    ← hnorm_sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma hasLaw_twoSidedWienerIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Bpos Bneg : ℝ≥0 → Ω → ℝ} (hpos : IsPreBrownianReal Bpos P)
    (hneg : IsPreBrownianReal Bneg P)
    (hind : IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P)
    (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    HasLaw (twoSidedWienerIntegral hpos hneg hind φ) (gaussianReal 0 (‖φ‖₊ ^ 2)) P := by
  have := hpos.isGaussianProcess.isProbabilityMeasure
  let target := twoSidedWienerIntegral hpos hneg hind φ
  refine ⟨(Lp.stronglyMeasurable target).aemeasurable, ?_⟩
  have hnorm_eq : ‖target‖₊ = ‖φ‖₊ :=
    NNReal.eq ((twoSidedWienerIntegral hpos hneg hind).norm_map φ)
  rw [← hnorm_eq]
  apply Measure.ext_of_charFun
  ext t
  have hg_tend := tendsto_twoSidedApprox hpos hneg hind φ
  have hcf := (tendstoInDistribution_of_tendsto_lp hg_tend).tendsto_charFun t
  have hcf_n : (fun n ↦ charFun (P.map (⇑(twoSidedApprox hpos hneg n φ))) t) =
      fun n ↦ Complex.exp (Complex.ofReal (-(‖twoSidedApprox hpos hneg n φ‖ ^ 2 * t ^ 2 / 2))) := by
    ext n
    rw [(hasLaw_twoSidedApprox hpos hneg hind n φ).map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, zero_sub]
  rw [hcf_n] at hcf
  have hcf_lim : Tendsto
      (fun n ↦ Complex.exp (Complex.ofReal (-(‖twoSidedApprox hpos hneg n φ‖ ^ 2 * t ^ 2 / 2))))
      atTop (𝓝 (Complex.exp (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2))))) := by
    have hnorm_t : Tendsto (fun n ↦ ‖twoSidedApprox hpos hneg n φ‖) atTop (𝓝 ‖target‖) :=
      (continuous_norm.tendsto target).comp hg_tend
    have hr : Tendsto (fun n ↦ -(‖twoSidedApprox hpos hneg n φ‖ ^ 2 * t ^ 2 / 2)) atTop
        (𝓝 (-(‖target‖ ^ 2 * t ^ 2 / 2))) :=
      (((hnorm_t.pow 2).mul_const (t ^ 2)).div_const 2).neg
    have hc : Tendsto (fun n ↦ Complex.ofReal (-(‖twoSidedApprox hpos hneg n φ‖ ^ 2 * t ^ 2 / 2)))
        atTop (𝓝 (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2)))) :=
      (Complex.continuous_ofReal.tendsto _).comp hr
    exact (Complex.continuous_exp.tendsto _).comp hc
  have heq : charFun (P.map (⇑target)) t =
      Complex.exp (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2))) :=
    tendsto_nhds_unique hcf hcf_lim
  change charFun (P.map (⇑target)) t = charFun (gaussianReal 0 (‖target‖₊ ^ 2)) t
  rw [heq, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, zero_sub]

/-- The two-sided Wiener stochastic integral process indexed by `Lp ℝ 2 (volume : Measure ℝ)` is a
centered Gaussian process under `P`. -/
theorem twoSidedWienerIntegral_isGaussianProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Bpos Bneg : ℝ≥0 → Ω → ℝ}
    (hpos : IsPreBrownianReal Bpos P) (hneg : IsPreBrownianReal Bneg P)
    (hind : IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P) :
    IsGaussianProcess
      (fun φ : Lp ℝ 2 (volume : Measure ℝ) ↦ fun ω ↦ twoSidedWienerIntegral hpos hneg hind φ ω)
      P where
  hasGaussianLaw J := by
    have := hpos.isGaussianProcess.isProbabilityMeasure
    have haemeas : AEMeasurable
        (fun ω ↦ J.restrict (fun φ ↦ twoSidedWienerIntegral hpos hneg hind φ ω)) P :=
      AEMeasurable.of_eval fun φ ↦ (Lp.stronglyMeasurable _).aemeasurable
    refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    classical
    let c : J → ℝ := fun φ ↦ L (Pi.single φ 1)
    let η : Lp ℝ 2 (volume : Measure ℝ) := ∑ φ : J, c φ • φ.val
    refine ⟨0, ‖η‖₊ ^ 2, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
    have hL_eval (x : J → ℝ) : L x = ∑ φ : J, c φ * x φ := by
      have hx : x = ∑ φ : J, x φ • Pi.single φ (1 : ℝ) := by
        ext ψ
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hI_eta : twoSidedWienerIntegral hpos hneg hind η =
        ∑ φ : J, c φ • twoSidedWienerIntegral hpos hneg hind φ.val := by
      simp [η, map_sum, map_smul]
    have hae : L ∘ (fun ω ↦ J.restrict (fun φ ↦ twoSidedWienerIntegral hpos hneg hind φ ω)) =ᵐ[P]
        ⇑(twoSidedWienerIntegral hpos hneg hind η) := by
      rw [hI_eta]
      have hcoe_sum := Lp.coeFn_finsetSum (s := (Finset.univ : Finset J))
        (fun φ : J ↦ c φ • twoSidedWienerIntegral hpos hneg hind φ.val)
      have hcoe_smul : ∀ᶠ ω in ae P, ∀ φ : J,
          (c φ • twoSidedWienerIntegral hpos hneg hind φ.val : Lp ℝ 2 P) ω =
            c φ * twoSidedWienerIntegral hpos hneg hind φ.val ω := by
        rw [ae_all_iff]
        intro φ
        filter_upwards [Lp.coeFn_smul (c φ) (twoSidedWienerIntegral hpos hneg hind φ.val)] with ω hω
        rw [hω, Pi.smul_apply, smul_eq_mul]
      filter_upwards [hcoe_sum, hcoe_smul] with ω hsum hsmul
      simp only [Function.comp_apply, Finset.restrict_def, hL_eval]
      rw [hsum, Finset.sum_apply]
      exact (Finset.sum_congr rfl fun φ _ ↦ hsmul φ).symm
    rw [Measure.map_congr hae, (hasLaw_twoSidedWienerIntegral hpos hneg hind η).map_eq]

/-- Two-sided Wiener integrals driven by independent pairs of independent pre-Brownian motions
have zero covariance. -/
theorem twoSidedWienerIntegral_covariance_indep_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁pos B₁neg B₂pos B₂neg : ℝ≥0 → Ω → ℝ}
    (hpos₁ : IsPreBrownianReal B₁pos P) (hneg₁ : IsPreBrownianReal B₁neg P)
    (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P)
    (hpos₂ : IsPreBrownianReal B₂pos P) (hneg₂ : IsPreBrownianReal B₂neg P)
    (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P)
    (hind : IndepFun (fun ω t ↦ (B₁pos t ω, B₁neg t ω))
      (fun ω t ↦ (B₂pos t ω, B₂neg t ω)) P)
    (φ ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    cov[twoSidedWienerIntegral hpos₁ hneg₁ hind₁ φ,
      twoSidedWienerIntegral hpos₂ hneg₂ hind₂ ψ; P] = 0 := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have hpi1 : Measurable (fun (path : ℝ≥0 → ℝ × ℝ) (t : ℝ≥0) ↦ (path t).1) :=
    Measurable.of_eval fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  have hpi2 : Measurable (fun (path : ℝ≥0 → ℝ × ℝ) (t : ℝ≥0) ↦ (path t).2) :=
    Measurable.of_eval fun t ↦ measurable_snd.comp (measurable_pi_apply t)
  have h11 : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₂pos t ω) P := hind.comp hpi1 hpi1
  have h12 : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₂neg t ω) P := hind.comp hpi1 hpi2
  have h21 : IndepFun (fun ω t ↦ B₁neg t ω) (fun ω t ↦ B₂pos t ω) P := hind.comp hpi2 hpi1
  have h22 : IndepFun (fun ω t ↦ B₁neg t ω) (fun ω t ↦ B₂neg t ω) P := hind.comp hpi2 hpi2
  have happrox : ∀ n : ℕ,
      ⟪twoSidedApprox hpos₁ hneg₁ n φ, twoSidedApprox hpos₂ hneg₂ n ψ⟫_ℝ = 0 := by
    intro n
    simp only [twoSidedApprox, inner_add_left, inner_add_right,
      inner_wienerIntegral_eq_zero_of_indep hpos₁ hpos₂ h11,
      inner_wienerIntegral_eq_zero_of_indep hpos₁ hneg₂ h12,
      inner_wienerIntegral_eq_zero_of_indep hneg₁ hpos₂ h21,
      inner_wienerIntegral_eq_zero_of_indep hneg₁ hneg₂ h22, add_zero]
  have hinner : ⟪twoSidedWienerIntegral hpos₁ hneg₁ hind₁ φ,
      twoSidedWienerIntegral hpos₂ hneg₂ hind₂ ψ⟫_ℝ = 0 := by
    have htend : Tendsto (fun n : ℕ ↦
        ⟪twoSidedApprox hpos₁ hneg₁ n φ, twoSidedApprox hpos₂ hneg₂ n ψ⟫_ℝ) atTop
        (𝓝 ⟪twoSidedWienerIntegral hpos₁ hneg₁ hind₁ φ,
          twoSidedWienerIntegral hpos₂ hneg₂ hind₂ ψ⟫_ℝ) :=
      (tendsto_twoSidedApprox hpos₁ hneg₁ hind₁ φ).inner
        (tendsto_twoSidedApprox hpos₂ hneg₂ hind₂ ψ)
    have hconst : (fun n : ℕ ↦
        ⟪twoSidedApprox hpos₁ hneg₁ n φ, twoSidedApprox hpos₂ hneg₂ n ψ⟫_ℝ) = fun _ ↦ 0 :=
      funext happrox
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),
    twoSidedWienerIntegral_integral_eq_zero, twoSidedWienerIntegral_integral_eq_zero,
    mul_zero, sub_zero]
  simp only [Pi.mul_apply]
  have hL : ∫ ω, twoSidedWienerIntegral hpos₁ hneg₁ hind₁ φ ω *
      twoSidedWienerIntegral hpos₂ hneg₂ hind₂ ψ ω ∂P =
      ⟪twoSidedWienerIntegral hpos₁ hneg₁ hind₁ φ,
        twoSidedWienerIntegral hpos₂ hneg₂ hind₂ ψ⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
  rw [hL, hinner]

/-- Unconditional existence of a probability space `(Ω, P)` carrying two independent pairs of
independent standard pre-Brownian motions `(B₁pos, B₁neg)` and `(B₂pos, B₂neg)`, realized on the
4-fold product of `TauCeti.Probability.brownianProjectiveLimit`. -/
theorem exists_two_indep_twoSidedWienerIntegrals :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B₁pos B₁neg B₂pos B₂neg : ℝ≥0 → Ω → ℝ),
      IsPreBrownianReal B₁pos P ∧ IsPreBrownianReal B₁neg P ∧
      IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P ∧
      IsPreBrownianReal B₂pos P ∧ IsPreBrownianReal B₂neg P ∧
      IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P ∧
      IndepFun (fun ω t ↦ (B₁pos t ω, B₁neg t ω)) (fun ω t ↦ (B₂pos t ω, B₂neg t ω)) P := by
  let Ω : Type := Fin 4 → (ℝ≥0 → ℝ)
  let P : Measure Ω := Measure.pi (fun _ : Fin 4 ↦ brownianProjectiveLimit)
  have hpre : ∀ i : Fin 4, IsPreBrownianReal (fun t (ω : Ω) ↦ ω i t) P := fun i ↦
    ⟨fun I ↦ (isPreBrownianReal_eval_brownianProjectiveLimit.hasLaw I).comp
      (measurePreserving_eval (fun _ : Fin 4 ↦ brownianProjectiveLimit) i).hasLaw⟩
  have hind_all : iIndepFun (fun (i : Fin 4) (ω : Ω) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hpairs : IndepFun (fun ω : Ω ↦ (ω 0, ω 1)) (fun ω : Ω ↦ (ω 2, ω 3)) P :=
    hind_all.indepFun_prodMk_prodMk (fun i ↦ measurable_pi_apply i) 0 1 2 3
      (by decide) (by decide) (by decide) (by decide)
  have hzip : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ fun t : ℝ≥0 ↦ (p.1 t, p.2 t)) :=
    Measurable.of_eval fun t ↦
      (measurable_pi_apply t).comp measurable_fst |>.prodMk
        ((measurable_pi_apply t).comp measurable_snd)
  exact ⟨Ω, inferInstance, P, inferInstance,
    (fun t ω ↦ ω 0 t), (fun t ω ↦ ω 1 t), (fun t ω ↦ ω 2 t), (fun t ω ↦ ω 3 t),
    hpre 0, hpre 1, hind_all.indepFun (by decide : (0 : Fin 4) ≠ 1),
    hpre 2, hpre 3, hind_all.indepFun (by decide : (2 : Fin 4) ≠ 3),
    hpairs.comp hzip hzip⟩

end Properties

end ProbabilityTheory
