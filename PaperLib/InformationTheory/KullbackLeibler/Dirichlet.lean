module

public import PaperLib.Probability.Distributions.DirichletEntropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.InformationTheory.KullbackLeibler.FreeEnergyVariational
import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Kullback–Leibler Divergence Between Dirichlet Distributions

This module establishes the closed-form Kullback–Leibler divergence between two Dirichlet
distributions `TauCeti.Probability.dirichletMeasure a₁` and
`TauCeti.Probability.dirichletMeasure a₂` on `EuclideanSpace ℝ ι` for any nonempty finite index
type `ι` and strictly positive concentration vectors `a₁, a₂ : ι → ℝ`.

Using the deleted-coordinate simplex chart `TauCeti.Probability.dirichletChart`, left-inverse KL
invariance (`InformationTheory.klDiv_map_of_leftInverse`), and the Dirichlet logarithmic moments
from `PaperLib.Probability.Distributions.DirichletEntropy`, we prove:
* mutual absolute continuity of positive-parameter Dirichlet measures;
* exact integrability of the log-likelihood ratio and the closed-form identity
  `klDiv (dirichletMeasure a₁) (dirichletMeasure a₂) = ENNReal.ofReal (dirichletKL a₁ a₂)`;
* nonnegativity and (for `2 ≤ Fintype.card ι`) parameter identifiability `dirichletKL a₁ a₂ = 0 ↔
  a₁ = a₂`;
* exact cross-entropy integration in any simplex chart, expressing
  `∫ x, dirichletChartPDFReal a₁ i₀ x * log (dirichletChartPDFReal a₂ i₀ x)` as
  `-dirichletDiffEntropy a₁ - dirichletKL a₁ a₂`.

## Main declarations

* `InformationTheory.dirichletKL`, `InformationTheory.dirichletKL_def`,
  `InformationTheory.dirichletKL_eq_log_mvBeta_add`, `InformationTheory.dirichletKL_self`,
  `InformationTheory.dirichletKL_eq_zero_of_card_eq_one`, `InformationTheory.dirichletKL_fin_two`:
  closed-form Dirichlet KL formula and algebraic specializations.
* `InformationTheory.klDiv_map_dirichletChart`,
  `InformationTheory.withDensity_ofReal_absolutelyContinuous`,
  `InformationTheory.llr_withDensity_ofReal`: chart invariance of `klDiv` and Radon–Nikodym
  log-likelihood ratio of `withDensity` measures with shared support.
* `InformationTheory.dirichletChartPDFReal_pos_of_mem`,
  `InformationTheory.dirichletMeasure_absolutelyContinuous`,
  `InformationTheory.klDiv_dirichletMeasure`, `InformationTheory.klDiv_dirichletMeasure_ne_top`,
  `InformationTheory.integrable_llr_dirichletMeasure`,
  `InformationTheory.toReal_klDiv_dirichletMeasure`, `InformationTheory.dirichletKL_nonneg`:
  exact measure-theoretic Dirichlet KL divergence theorem.
* `InformationTheory.dirichletMeasure_eq_iff`, `InformationTheory.dirichletKL_eq_zero_iff`:
  parameter identifiability and strict positivity off the diagonal for `2 ≤ Fintype.card ι`.
* `InformationTheory.integrable_dirichletChartPDFReal_mul_log_other`,
  `InformationTheory.integral_dirichletChartPDFReal_mul_log_other`:
  chart cross-entropy integral under a Dirichlet distribution.
* `InformationTheory.dirichletKL_pos_witness`: exact evaluation
  `dirichletKL ![2, 1] ![1, 1] = Real.log 2 - 1 / 2` and strict positivity witness.

## References

* Samyajoy Pal, Christian Heumann, *Variational Approach for Efficient KL Divergence Estimation
  in Dirichlet Mixture Models*, arXiv:2403.12158 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace InformationTheory

section ClosedFormDefinition

variable {ι : Type*} [Fintype ι]

/-- Closed-form Kullback–Leibler divergence between two Dirichlet distributions with parameter
vectors `a₁, a₂ : ι → ℝ`. Meaningful when `Nonempty ι` and `∀ i, 0 < a₁ i` and `∀ i, 0 < a₂ i`.
-/
def dirichletKL (a₁ a₂ : ι → ℝ) : ℝ :=
  Real.log (Real.Gamma (∑ i, a₁ i) / Real.Gamma (∑ i, a₂ i)) +
    (∑ i, Real.log (Real.Gamma (a₂ i) / Real.Gamma (a₁ i))) +
    ∑ i, (a₁ i - a₂ i) * (Real.digamma (a₁ i) - Real.digamma (∑ j, a₁ j))

/-- Definitional unfolding of `dirichletKL`. -/
theorem dirichletKL_def (a₁ a₂ : ι → ℝ) :
    dirichletKL a₁ a₂ =
      Real.log (Real.Gamma (∑ i, a₁ i) / Real.Gamma (∑ i, a₂ i)) +
        (∑ i, Real.log (Real.Gamma (a₂ i) / Real.Gamma (a₁ i))) +
        ∑ i, (a₁ i - a₂ i) * (Real.digamma (a₁ i) - Real.digamma (∑ j, a₁ j)) := by
  unfold dirichletKL
  rfl

/-- Multivariate-Beta rewriting of `dirichletKL` for positive concentration vectors. -/
theorem dirichletKL_eq_log_mvBeta_add [Nonempty ι] {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) :
    dirichletKL a₁ a₂ =
      Real.log (mvBeta a₂ / mvBeta a₁) +
        ∑ i, (a₁ i - a₂ i) * (Real.digamma (a₁ i) - Real.digamma (∑ j, a₁ j)) := by
  have hB₁ : 0 < mvBeta a₁ := mvBeta_pos ha₁
  have hB₂ : 0 < mvBeta a₂ := mvBeta_pos ha₂
  have hΓsum₁ : 0 < Real.Gamma (∑ i, a₁ i) :=
    Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha₁ i) Finset.univ_nonempty)
  have hΓsum₂ : 0 < Real.Gamma (∑ i, a₂ i) :=
    Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha₂ i) Finset.univ_nonempty)
  have hΓprod₁ : (∏ i, Real.Gamma (a₁ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha₁ i)).ne'
  have hΓprod₂ : (∏ i, Real.Gamma (a₂ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha₂ i)).ne'
  rw [dirichletKL_def, Real.log_div hB₂.ne' hB₁.ne', log_mvBeta ha₂, log_mvBeta ha₁,
    Real.log_div hΓsum₁.ne' hΓsum₂.ne']
  have hsum_log : (∑ i, Real.log (Real.Gamma (a₂ i) / Real.Gamma (a₁ i))) =
      (∑ i, Real.log (Real.Gamma (a₂ i))) - ∑ i, Real.log (Real.Gamma (a₁ i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_div (Real.Gamma_pos_of_pos (ha₂ i)).ne' (Real.Gamma_pos_of_pos (ha₁ i)).ne'
  rw [hsum_log]
  ring

/-- Self-similarity of `dirichletKL`: `dirichletKL a a = 0`. -/
@[simp, grind =]
theorem dirichletKL_self (a : ι → ℝ) : dirichletKL a a = 0 := by
  rw [dirichletKL_def]
  have hsum : Real.log (Real.Gamma (∑ i, a i) / Real.Gamma (∑ i, a i)) = 0 := by
    by_cases h : Real.Gamma (∑ i, a i) = 0
    · simp [h]
    · rw [div_self h, Real.log_one]
  have hcoord : (∑ i : ι, Real.log (Real.Gamma (a i) / Real.Gamma (a i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h : Real.Gamma (a i) = 0
    · simp [h]
    · rw [div_self h, Real.log_one]
  rw [hsum, hcoord]
  simp

/-- On a one-coordinate simplex (`Fintype.card ι = 1`), `dirichletKL a₁ a₂ = 0`. -/
theorem dirichletKL_eq_zero_of_card_eq_one (hcard : Fintype.card ι = 1) (a₁ a₂ : ι → ℝ) :
    dirichletKL a₁ a₂ = 0 := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ Nat.one_pos)
  have _ : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  let i₀ : ι := Classical.arbitrary ι
  rw [dirichletKL_def]
  simp only [Fintype.sum_subsingleton _ i₀, sub_self, mul_zero]
  rw [← inv_div (Real.Gamma (a₂ i₀)) (Real.Gamma (a₁ i₀)), Real.log_inv]
  ring

/-- Two-coordinate specialization of `dirichletKL` in terms of `![α₁, β₁]` and `![α₂, β₂]`. -/
theorem dirichletKL_fin_two (α₁ β₁ α₂ β₂ : ℝ) :
    dirichletKL (![α₁, β₁] : Fin 2 → ℝ) (![α₂, β₂] : Fin 2 → ℝ) =
      Real.log (Real.Gamma (α₁ + β₁) / Real.Gamma (α₂ + β₂)) +
        Real.log (Real.Gamma α₂ / Real.Gamma α₁) +
        Real.log (Real.Gamma β₂ / Real.Gamma β₁) +
        ((α₁ - α₂) * (Real.digamma α₁ - Real.digamma (α₁ + β₁)) +
          (β₁ - β₂) * (Real.digamma β₁ - Real.digamma (α₁ + β₁))) := by
  rw [dirichletKL_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end ClosedFormDefinition

section MeasureBridge

/-- Pushing finite measures on `{i // i ≠ i₀} → ℝ` forward along the simplex chart
`TauCeti.Probability.dirichletChart i₀` preserves `klDiv`. -/
theorem klDiv_map_dirichletChart {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (μ ν : Measure ({i // i ≠ i₀} → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map (TauCeti.Probability.dirichletChart i₀))
      (ν.map (TauCeti.Probability.dirichletChart i₀)) = klDiv μ ν := by
  let proj : EuclideanSpace ℝ ι → ({i // i ≠ i₀} → ℝ) := fun x j ↦ x j
  have hproj : Measurable proj := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j.val).measurable
  have hinv : Function.LeftInverse proj (TauCeti.Probability.dirichletChart i₀) := fun x ↦ by
    ext j
    exact TauCeti.Probability.dirichletChart_apply_coe i₀ x j
  exact klDiv_map_of_leftInverse μ ν TauCeti.Probability.measurable_dirichletChart hproj hinv

/-- Two `withDensity` measures with real measurable densities where `f` vanishes off `S` and
`g > 0` on `S` satisfy `R.withDensity (ofReal ∘ f) ≪ R.withDensity (ofReal ∘ g)`. -/
theorem withDensity_ofReal_absolutelyContinuous {α : Type*} [MeasurableSpace α]
    {R : Measure α} {f g : α → ℝ} {S : Set α}
    (hg_pos : ∀ x ∈ S, 0 < g x) (hf_zero : ∀ x ∉ S, f x = 0)
    (hf_meas : Measurable f) (hg_meas : Measurable g) :
    R.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≪
      R.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ ?_
  rw [withDensity_apply _ hA, lintegral_eq_zero_iff hg_meas.ennreal_ofReal] at hνA
  rw [withDensity_apply _ hA, lintegral_eq_zero_iff hf_meas.ennreal_ofReal]
  refine hνA.mono fun x hx ↦ ?_
  have hg_le : g x ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  have hxS : x ∉ S := fun hmem ↦ (hg_pos x hmem).not_ge hg_le
  simp [hf_zero x hxS]

/-- For finite `withDensity` measures of measurable real densities with `f` vanishing off `S` and
`g > 0` on `S`, the log-likelihood ratio `llr μ ν` agrees `μ`-almost everywhere with
`log (f x / g x)`. -/
theorem llr_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {R : Measure α} [SigmaFinite R] {f g : α → ℝ} {S : Set α}
    (hg_pos : ∀ x ∈ S, 0 < g x) (hf_zero : ∀ x ∉ S, f x = 0)
    (hf_meas : Measurable f) (hg_meas : Measurable g) :
    llr (R.withDensity (fun x ↦ ENNReal.ofReal (f x)))
        (R.withDensity (fun x ↦ ENNReal.ofReal (g x))) =ᵐ[
        R.withDensity (fun x ↦ ENNReal.ofReal (f x))]
      fun x ↦ Real.log (f x / g x) := by
  let fE : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  let gE : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  let μ := R.withDensity fE
  let ν := R.withDensity gE
  have hμν : μ ≪ ν :=
    withDensity_ofReal_absolutelyContinuous hg_pos hf_zero hf_meas hg_meas
  have hμR : μ ≪ R := withDensity_absolutelyContinuous R fE
  have h1 : μ.rnDeriv R =ᵐ[R] fE := Measure.rnDeriv_withDensity R hf_meas.ennreal_ofReal
  have h2 : ν.rnDeriv R =ᵐ[R] gE := Measure.rnDeriv_withDensity R hg_meas.ennreal_ofReal
  have h3 : μ.rnDeriv ν * ν.rnDeriv R =ᵐ[R] μ.rnDeriv R := Measure.rnDeriv_mul_rnDeriv hμν
  have hf_ne_zero : ∀ᵐ x ∂μ, fE x ≠ 0 :=
    (ae_withDensity_iff hf_meas.ennreal_ofReal).mpr (ae_of_all R fun _ h ↦ h)
  filter_upwards [hμR.ae_le h1, hμR.ae_le h2, hμR.ae_le h3, hf_ne_zero]
    with x hx1 hx2 hx3 hfx0
  have hfx_pos : 0 < f x := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hfx0)
  have hxS : x ∈ S := by_contra fun hnot ↦ hfx_pos.ne' (hf_zero x hnot)
  have hgx_pos : 0 < g x := hg_pos x hxS
  have hgx0 : gE x ≠ 0 := (ENNReal.ofReal_pos.mpr hgx_pos).ne'
  have hgx_top : gE x ≠ ∞ := ENNReal.ofReal_ne_top
  have hmul : μ.rnDeriv ν x * gE x = fE x := by
    simpa only [Pi.mul_apply, hx1, hx2] using hx3
  have hrn : μ.rnDeriv ν x = fE x / gE x := by
    rw [← hmul, ENNReal.mul_div_cancel_right hgx0 hgx_top]
  rw [llr, hrn, ENNReal.toReal_div, ENNReal.toReal_ofReal hfx_pos.le,
    ENNReal.toReal_ofReal hgx_pos.le]

end MeasureBridge

section DirichletKLMain

variable {ι : Type*} [Fintype ι]

private lemma integrable_sum_fun {κ α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) (f : κ → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_fun {κ α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) (f : κ → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum_fun s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- On the chart region `dirichletChartRegion i₀`, `dirichletChartPDFReal a i₀ x` is strictly
positive for positive concentration parameters. -/
theorem dirichletChartPDFReal_pos_of_mem [DecidableEq ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (i₀ : ι) {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    0 < TauCeti.Probability.dirichletChartPDFReal a i₀ x := by
  rw [TauCeti.Probability.dirichletChartPDFReal_of_mem a hx]
  rw [TauCeti.Probability.mem_dirichletChartRegion_iff] at hx
  have hΓsum : 0 < Real.Gamma (∑ i, a i) :=
    Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha i) ⟨i₀, Finset.mem_univ i₀⟩)
  have hΓprod : 0 < ∏ i, Real.Gamma (a i) :=
    Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (ha i)
  have hprod : 0 < ∏ j : {i // i ≠ i₀}, x j ^ (a j - 1) :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hx.1 j) _
  have hrem : 0 < (1 - ∑ j, x j) ^ (a i₀ - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _
  positivity

private lemma isProbabilityMeasure_withDensity_dirichletChartPDFReal [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) :
    IsProbabilityMeasure
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a i₀ x))) := by
  refine ⟨?_⟩
  have hcongr :
      (fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a i₀ x)) =
        TauCeti.Probability.dirichletChartPDF a i₀ := by
    ext x
    exact (TauCeti.Probability.dirichletChartPDF_eq_ofReal a i₀ x).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hcongr,
    TauCeti.Probability.lintegral_dirichletChartPDF_eq_one ha i₀]

private lemma dirichletChartPDFReal_div_eq [DecidableEq ι] {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) (i₀ : ι) {x : {i // i ≠ i₀} → ℝ}
    (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x /
        TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x =
      (mvBeta a₂ / mvBeta a₁) *
        ∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a₁ i - a₂ i) := by
  have _ : Nonempty ι := ⟨i₀⟩
  have hpdf (a : ι → ℝ) :
      TauCeti.Probability.dirichletChartPDFReal a i₀ x =
        (mvBeta a)⁻¹ * ∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a i - 1) := by
    rw [TauCeti.Probability.dirichletChartPDFReal_of_mem a hx, mvBeta_def, inv_div]
    have hsplit := Fintype.prod_eq_mul_prod_subtype_ne
      (fun i ↦ TauCeti.Probability.dirichletChart i₀ x i ^ (a i - 1)) i₀
    rw [hsplit]
    simp only [TauCeti.Probability.dirichletChart_apply_self,
      TauCeti.Probability.dirichletChart_apply_coe]
    ring
  have hB₁ : mvBeta a₁ ≠ 0 := mvBeta_ne_zero ha₁
  have hB₂ : mvBeta a₂ ≠ 0 := mvBeta_ne_zero ha₂
  have hdiv_prod :
      (∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a₁ i - 1)) /
          (∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a₂ i - 1)) =
        ∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a₁ i - a₂ i) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_sub (TauCeti.Probability.dirichletChart_pos hx i),
      show a₁ i - 1 - (a₂ i - 1) = a₁ i - a₂ i by ring]
  rw [hpdf a₁, hpdf a₂, mul_div_mul_comm, inv_div_inv, hdiv_prod]

private lemma log_dirichletChartPDFReal_div_eq [DecidableEq ι] {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) (i₀ : ι) {x : {i // i ≠ i₀} → ℝ}
    (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    Real.log (TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x /
        TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x) =
      Real.log (mvBeta a₂ / mvBeta a₁) +
        ∑ i, (a₁ i - a₂ i) * Real.log (TauCeti.Probability.dirichletChart i₀ x i) := by
  have _ : Nonempty ι := ⟨i₀⟩
  have hB : 0 < mvBeta a₂ / mvBeta a₁ := div_pos (mvBeta_pos ha₂) (mvBeta_pos ha₁)
  have hprod_pos :
      0 < ∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a₁ i - a₂ i) :=
    Finset.prod_pos fun i _ ↦
      Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _
  rw [dirichletChartPDFReal_div_eq ha₁ ha₂ i₀ hx, Real.log_mul hB.ne' hprod_pos.ne',
    Real.log_prod fun i _ ↦
      (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _).ne']
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_rpow (TauCeti.Probability.dirichletChart_pos hx i), mul_comm]

private lemma ae_mem_dirichletChartRegion_withDensity [DecidableEq ι] {a : ι → ℝ}
    (i₀ : ι) :
    ∀ᵐ x ∂((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a i₀ x))),
      x ∈ TauCeti.Probability.dirichletChartRegion i₀ := by
  rw [ae_withDensity_iff (TauCeti.Probability.measurable_dirichletChartPDFReal a i₀).ennreal_ofReal]
  refine ae_of_all _ fun x hx ↦ ?_
  by_contra hnot
  apply hx
  simp [TauCeti.Probability.dirichletChartPDFReal_of_notMem a hnot]

private lemma integrable_dirichletLLR_fun [Nonempty ι] {a₁ a₂ : ι → ℝ} (ha₁ : ∀ i, 0 < a₁ i) :
    Integrable
      (fun p : EuclideanSpace ℝ ι ↦
        Real.log (mvBeta a₂ / mvBeta a₁) + ∑ i, (a₁ i - a₂ i) * Real.log (p i))
      (TauCeti.Probability.dirichletMeasure a₁) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a₁) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha₁
  refine (integrable_const _).add (integrable_sum_fun Finset.univ _ fun i _ ↦ ?_)
  exact (integrable_log_eval_dirichletMeasure ha₁ i).const_mul (a₁ i - a₂ i)

private lemma integral_dirichletLLR_fun [Nonempty ι] {a₁ a₂ : ι → ℝ} (ha₁ : ∀ i, 0 < a₁ i)
    (ha₂ : ∀ i, 0 < a₂ i) :
    (∫ p : EuclideanSpace ℝ ι,
        (Real.log (mvBeta a₂ / mvBeta a₁) + ∑ i, (a₁ i - a₂ i) * Real.log (p i))
        ∂TauCeti.Probability.dirichletMeasure a₁) =
      dirichletKL a₁ a₂ := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a₁) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha₁
  rw [integral_add (integrable_const _) (integrable_sum_fun Finset.univ _ fun i _ ↦
      (integrable_log_eval_dirichletMeasure ha₁ i).const_mul (a₁ i - a₂ i)),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_sum_fun Finset.univ _ fun i _ ↦
      (integrable_log_eval_dirichletMeasure ha₁ i).const_mul (a₁ i - a₂ i),
    dirichletKL_eq_log_mvBeta_add ha₁ ha₂]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_log_eval_dirichletMeasure ha₁ i]

private lemma dirichletChart_llr_summary [Nonempty ι] [DecidableEq ι] {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) (i₀ : ι) :
    let μ₁ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
      (fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x))
    let μ₂ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
      (fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x))
    IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧ (μ₁ ≪ μ₂) ∧
      Integrable (llr μ₁ μ₂) μ₁ ∧ ∫ x, llr μ₁ μ₂ x ∂μ₁ = dirichletKL a₁ a₂ := by
  dsimp only
  let μ₁ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
    (fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x))
  let μ₂ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
    (fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x))
  have _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_withDensity_dirichletChartPDFReal ha₁ i₀
  have _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_withDensity_dirichletChartPDFReal ha₂ i₀
  have hμ₁₂ : μ₁ ≪ μ₂ := withDensity_ofReal_absolutelyContinuous
    (fun _ hx ↦ dirichletChartPDFReal_pos_of_mem ha₂ i₀ hx)
    (fun _ hx ↦ TauCeti.Probability.dirichletChartPDFReal_of_notMem a₁ hx)
    (TauCeti.Probability.measurable_dirichletChartPDFReal a₁ i₀)
    (TauCeti.Probability.measurable_dirichletChartPDFReal a₂ i₀)
  let F : EuclideanSpace ℝ ι → ℝ := fun p ↦
    Real.log (mvBeta a₂ / mvBeta a₁) + ∑ i, (a₁ i - a₂ i) * Real.log (p i)
  have hF_meas : Measurable F := by
    refine measurable_const.add (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.log)
  have hllr_eq : llr μ₁ μ₂ =ᵐ[μ₁] fun x ↦ F (TauCeti.Probability.dirichletChart i₀ x) := by
    have h1 := llr_withDensity_ofReal (R := (volume : Measure ({i // i ≠ i₀} → ℝ)))
      (fun _ hx ↦ dirichletChartPDFReal_pos_of_mem ha₂ i₀ hx)
      (fun _ hx ↦ TauCeti.Probability.dirichletChartPDFReal_of_notMem a₁ hx)
      (TauCeti.Probability.measurable_dirichletChartPDFReal a₁ i₀)
      (TauCeti.Probability.measurable_dirichletChartPDFReal a₂ i₀)
    filter_upwards [h1, ae_mem_dirichletChartRegion_withDensity (a := a₁) i₀] with x hx1 hxS
    rw [hx1, log_dirichletChartPDFReal_div_eq ha₁ ha₂ i₀ hxS]
  have hF_int_dir : Integrable F (TauCeti.Probability.dirichletMeasure a₁) :=
    integrable_dirichletLLR_fun ha₁
  have hcongr₁ :
      TauCeti.Probability.dirichletChartPDF a₁ i₀ =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x) := by
    ext x
    exact TauCeti.Probability.dirichletChartPDF_eq_ofReal a₁ i₀ x
  rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha₁ i₀,
    hcongr₁] at hF_int_dir
  have hF_int_chart :
      Integrable (fun x ↦ F (TauCeti.Probability.dirichletChart i₀ x)) μ₁ :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      TauCeti.Probability.measurable_dirichletChart.aemeasurable).mp hF_int_dir
  have hllr_int : Integrable (llr μ₁ μ₂) μ₁ := hF_int_chart.congr hllr_eq.symm
  have hkl_int : ∫ x, llr μ₁ μ₂ x ∂μ₁ = dirichletKL a₁ a₂ := by
    have hmap : Measure.map (TauCeti.Probability.dirichletChart i₀) μ₁ =
        TauCeti.Probability.dirichletMeasure a₁ := by
      rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha₁ i₀, hcongr₁]
    rw [integral_congr_ae hllr_eq,
      ← integral_map TauCeti.Probability.measurable_dirichletChart.aemeasurable
        hF_meas.aestronglyMeasurable,
      hmap, integral_dirichletLLR_fun ha₁ ha₂]
  exact ⟨inferInstance, inferInstance, hμ₁₂, hllr_int, hkl_int⟩

/-- Positive-parameter Dirichlet measures on the same finite index type are mutually absolutely
continuous. -/
theorem dirichletMeasure_absolutelyContinuous [Nonempty ι] {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) :
    TauCeti.Probability.dirichletMeasure a₁ ≪ TauCeti.Probability.dirichletMeasure a₂ := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have hcongr₁ :
      TauCeti.Probability.dirichletChartPDF a₁ i₀ =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x) :=
    funext (TauCeti.Probability.dirichletChartPDF_eq_ofReal a₁ i₀)
  have hcongr₂ :
      TauCeti.Probability.dirichletChartPDF a₂ i₀ =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x) :=
    funext (TauCeti.Probability.dirichletChartPDF_eq_ofReal a₂ i₀)
  rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha₁ i₀,
    TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha₂ i₀,
    hcongr₁, hcongr₂]
  refine Measure.AbsolutelyContinuous.map ?_ TauCeti.Probability.measurable_dirichletChart
  exact withDensity_ofReal_absolutelyContinuous
    (fun _ hx ↦ dirichletChartPDFReal_pos_of_mem ha₂ i₀ hx)
    (fun _ hx ↦ TauCeti.Probability.dirichletChartPDFReal_of_notMem a₁ hx)
    (TauCeti.Probability.measurable_dirichletChartPDFReal a₁ i₀)
    (TauCeti.Probability.measurable_dirichletChartPDFReal a₂ i₀)

/-- **Closed-form Kullback–Leibler divergence between Dirichlet distributions** (`ℝ≥0∞`-valued
form): for positive parameter vectors `a₁, a₂ : ι → ℝ` on a nonempty finite index type `ι`,
`klDiv (dirichletMeasure a₁) (dirichletMeasure a₂) = ENNReal.ofReal (dirichletKL a₁ a₂)`. -/
theorem klDiv_dirichletMeasure [Nonempty ι] {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) :
    klDiv (TauCeti.Probability.dirichletMeasure a₁)
        (TauCeti.Probability.dirichletMeasure a₂) =
      ENNReal.ofReal (dirichletKL a₁ a₂) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨hP₁, hP₂, hμ₁₂, hllr_int, hkl_int⟩ := dirichletChart_llr_summary ha₁ ha₂ i₀
  have _ := hP₁
  have _ := hP₂
  have hcongr₁ :
      TauCeti.Probability.dirichletChartPDF a₁ i₀ =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x) :=
    funext (TauCeti.Probability.dirichletChartPDF_eq_ofReal a₁ i₀)
  have hcongr₂ :
      TauCeti.Probability.dirichletChartPDF a₂ i₀ =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x) :=
    funext (TauCeti.Probability.dirichletChartPDF_eq_ofReal a₂ i₀)
  rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha₁ i₀,
    TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha₂ i₀,
    hcongr₁, hcongr₂, klDiv_map_dirichletChart i₀, klDiv_of_ac_of_integrable hμ₁₂ hllr_int,
    hkl_int]
  simp_rw [probReal_univ, add_sub_cancel_right]

/-- The KL divergence between two positive-parameter Dirichlet measures is finite. -/
theorem klDiv_dirichletMeasure_ne_top [Nonempty ι] {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) :
    klDiv (TauCeti.Probability.dirichletMeasure a₁)
        (TauCeti.Probability.dirichletMeasure a₂) ≠ ∞ := by
  rw [klDiv_dirichletMeasure ha₁ ha₂]
  exact ENNReal.ofReal_ne_top

/-- The log-likelihood ratio between two positive-parameter Dirichlet measures is integrable under
the first measure. -/
theorem integrable_llr_dirichletMeasure [Nonempty ι] {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) :
    Integrable
      (llr (TauCeti.Probability.dirichletMeasure a₁) (TauCeti.Probability.dirichletMeasure a₂))
      (TauCeti.Probability.dirichletMeasure a₁) :=
  (klDiv_ne_top_iff.mp (klDiv_dirichletMeasure_ne_top ha₁ ha₂)).2

/-- Positivity (Gibbs' inequality) for the closed-form Dirichlet KL divergence `dirichletKL`. -/
theorem dirichletKL_nonneg [Nonempty ι] {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) :
    0 ≤ dirichletKL a₁ a₂ := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨hP₁, hP₂, hμ₁₂, hllr_int, hkl_int⟩ := dirichletChart_llr_summary ha₁ ha₂ i₀
  have _ := hP₁
  have _ := hP₂
  have hnn := integral_llr_add_sub_measure_univ_nonneg hμ₁₂ hllr_int
  simp_rw [probReal_univ, add_sub_cancel_right, hkl_int] at hnn
  exact hnn

/-- Real-valued closed-form Kullback–Leibler divergence between Dirichlet distributions:
`(klDiv (dirichletMeasure a₁) (dirichletMeasure a₂)).toReal = dirichletKL a₁ a₂`. -/
theorem toReal_klDiv_dirichletMeasure [Nonempty ι] {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) :
    (klDiv (TauCeti.Probability.dirichletMeasure a₁)
        (TauCeti.Probability.dirichletMeasure a₂)).toReal =
      dirichletKL a₁ a₂ := by
  rw [klDiv_dirichletMeasure ha₁ ha₂, ENNReal.toReal_ofReal (dirichletKL_nonneg ha₁ ha₂)]

end DirichletKLMain

section Identifiability

variable {ι : Type*} [Fintype ι]

/-- For at least two coordinates (`2 ≤ Fintype.card ι`) and positive concentration vectors,
`dirichletMeasure a₁ = dirichletMeasure a₂ ↔ a₁ = a₂` (via means and coordinate variances). -/
theorem dirichletMeasure_eq_iff (hcard : 2 ≤ Fintype.card ι) {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) :
    TauCeti.Probability.dirichletMeasure a₁ = TauCeti.Probability.dirichletMeasure a₂ ↔
      a₁ = a₂ := by
  classical
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let A₁ : ℝ := ∑ j, a₁ j
  let A₂ : ℝ := ∑ j, a₂ j
  have hA₁ : 0 < A₁ := Finset.sum_pos (fun j _ ↦ ha₁ j) Finset.univ_nonempty
  have hA₂ : 0 < A₂ := Finset.sum_pos (fun j _ ↦ ha₂ j) Finset.univ_nonempty
  have hmean : ∀ i, a₁ i / A₁ = a₂ i / A₂ := fun i ↦ by
    have h1 := TauCeti.Probability.integral_eval_dirichletMeasure ha₁ i
    have h2 := TauCeti.Probability.integral_eval_dirichletMeasure ha₂ i
    rw [heq] at h1
    exact h1.symm.trans h2
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨j₀, hj₀⟩ := exists_ne i₀
  have hm_pos : 0 < a₁ i₀ / A₁ := div_pos (ha₁ i₀) hA₁
  have hm_lt : a₁ i₀ / A₁ < 1 := by
    rw [div_lt_one hA₁]
    have hle : a₁ i₀ + a₁ j₀ ≤ A₁ := by
      rw [← Finset.sum_pair hj₀.symm]
      exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ (ha₁ k).le
    linarith [ha₁ j₀]
  have hvar : Var[fun x : EuclideanSpace ℝ ι ↦ x i₀;
      TauCeti.Probability.dirichletMeasure a₁] =
      Var[fun x : EuclideanSpace ℝ ι ↦ x i₀;
      TauCeti.Probability.dirichletMeasure a₂] := by
    rw [heq]
  rw [TauCeti.Probability.variance_eval_dirichletMeasure ha₁ i₀,
    TauCeti.Probability.variance_eval_dirichletMeasure ha₂ i₀] at hvar
  have hvar1 : a₁ i₀ * (A₁ - a₁ i₀) / (A₁ ^ 2 * (A₁ + 1)) =
      (a₁ i₀ / A₁) * (1 - a₁ i₀ / A₁) / (A₁ + 1) := by
    field_simp
  have hvar2 : a₂ i₀ * (A₂ - a₂ i₀) / (A₂ ^ 2 * (A₂ + 1)) =
      (a₂ i₀ / A₂) * (1 - a₂ i₀ / A₂) / (A₂ + 1) := by
    field_simp
  change a₁ i₀ * (A₁ - a₁ i₀) / (A₁ ^ 2 * (A₁ + 1)) =
      a₂ i₀ * (A₂ - a₂ i₀) / (A₂ ^ 2 * (A₂ + 1)) at hvar
  rw [hvar1, hvar2, ← hmean i₀] at hvar
  have hnum : (a₁ i₀ / A₁) * (1 - a₁ i₀ / A₁) ≠ 0 :=
    (mul_pos hm_pos (sub_pos.mpr hm_lt)).ne'
  have hden1 : A₁ + 1 ≠ 0 := by linarith
  have hden2 : A₂ + 1 ≠ 0 := by linarith
  rw [div_eq_div_iff hden1 hden2] at hvar
  have hAsum : A₁ = A₂ := by
    have h1 := mul_left_cancel₀ hnum hvar
    linarith
  ext i
  have hm := hmean i
  rw [hAsum] at hm
  have hmul_i := congrArg (· * A₂) hm
  field_simp [hA₂.ne'] at hmul_i
  exact hmul_i

/-- Self-identification of `dirichletKL` for `2 ≤ Fintype.card ι`: `dirichletKL a₁ a₂ = 0 ↔
a₁ = a₂`. -/
theorem dirichletKL_eq_zero_iff (hcard : 2 ≤ Fintype.card ι) {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) :
    dirichletKL a₁ a₂ = 0 ↔ a₁ = a₂ := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a₁) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha₁
  have _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a₂) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha₂
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, dirichletKL_self]⟩
  have hkl : klDiv (TauCeti.Probability.dirichletMeasure a₁)
      (TauCeti.Probability.dirichletMeasure a₂) = 0 := by
    rw [klDiv_dirichletMeasure ha₁ ha₂, h, ENNReal.ofReal_zero]
  exact (dirichletMeasure_eq_iff hcard ha₁ ha₂).mp (klDiv_eq_zero_iff.mp hkl)

end Identifiability

section CrossEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrability of `f₁(x) * log (f₂(x))` against Lebesgue measure in any simplex chart, for two
positive-parameter Dirichlet distributions. -/
theorem integrable_dirichletChartPDFReal_mul_log_other {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) (i₀ : ι) :
    Integrable
      (fun x : {i // i ≠ i₀} → ℝ ↦
        TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x *
          Real.log (TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x))
      volume := by
  have _ : Nonempty ι := ⟨i₀⟩
  let g : EuclideanSpace ℝ ι → ℝ := fun p ↦
    -Real.log (mvBeta a₂) + ∑ i, (a₂ i - 1) * Real.log (p i)
  have hg_meas : Measurable g := by
    refine measurable_const.add (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.log)
  have hg_int_dir : Integrable g (TauCeti.Probability.dirichletMeasure a₁) := by
    have _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a₁) :=
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha₁
    exact (integrable_const _).add (integrable_sum_fun Finset.univ _ fun i _ ↦
      (integrable_log_eval_dirichletMeasure ha₁ i).const_mul (a₂ i - 1))
  rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha₁ i₀,
    integrable_map_measure hg_meas.aestronglyMeasurable
      TauCeti.Probability.measurable_dirichletChart.aemeasurable] at hg_int_dir
  have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)),
      TauCeti.Probability.dirichletChartPDF a₁ i₀ x < ∞ :=
    ae_of_all _ fun x ↦ by
      rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top
  have hwd := (integrable_withDensity_iff
    (TauCeti.Probability.measurable_dirichletChartPDF a₁ i₀) hlt).mp hg_int_dir
  refine hwd.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Function.comp_apply, TauCeti.Probability.dirichletChartPDF_eq_ofReal,
    ENNReal.toReal_ofReal (TauCeti.Probability.dirichletChartPDFReal_nonneg ha₁ i₀ x)]
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
  · rw [mul_comm]
    congr 1
    dsimp only [g]
    have hpdf : TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x =
        (mvBeta a₂)⁻¹ * ∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a₂ i - 1) := by
      rw [TauCeti.Probability.dirichletChartPDFReal_of_mem a₂ hx, mvBeta_def, inv_div]
      have hsplit := Fintype.prod_eq_mul_prod_subtype_ne
        (fun i ↦ TauCeti.Probability.dirichletChart i₀ x i ^ (a₂ i - 1)) i₀
      rw [hsplit]
      simp only [TauCeti.Probability.dirichletChart_apply_self,
        TauCeti.Probability.dirichletChart_apply_coe]
      ring
    have hprod_ne :
        (∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a₂ i - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _).ne'
    rw [hpdf, Real.log_mul (inv_ne_zero (mvBeta_ne_zero ha₂)) hprod_ne, Real.log_inv,
      Real.log_prod fun i _ ↦
        (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _).ne']
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_rpow (TauCeti.Probability.dirichletChart_pos hx i), mul_comm]
  · simp [TauCeti.Probability.dirichletChartPDFReal_of_notMem a₁ hx]

/-- **Cross-entropy of two Dirichlet distributions in a simplex chart**:
`∫ x, dirichletChartPDFReal a₁ i₀ x * log (dirichletChartPDFReal a₂ i₀ x) =`
`-dirichletDiffEntropy a₁ - dirichletKL a₁ a₂`. -/
theorem integral_dirichletChartPDFReal_mul_log_other {a₁ a₂ : ι → ℝ}
    (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) (i₀ : ι) :
    (∫ x : {i // i ≠ i₀} → ℝ,
        TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x *
          Real.log (TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x)) =
      -dirichletDiffEntropy a₁ - dirichletKL a₁ a₂ := by
  have _ : Nonempty ι := ⟨i₀⟩
  have _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a₁) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha₁
  let g : EuclideanSpace ℝ ι → ℝ := fun p ↦
    -Real.log (mvBeta a₂) + ∑ i, (a₂ i - 1) * Real.log (p i)
  have hg_meas : Measurable g := by
    refine measurable_const.add (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.log)
  have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)),
      TauCeti.Probability.dirichletChartPDF a₁ i₀ x < ∞ :=
    ae_of_all _ fun x ↦ by
      rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top
  have hcongr :
      (fun x : {i // i ≠ i₀} → ℝ ↦
        TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x *
          Real.log (TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x)) =
      fun x ↦ TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x *
        g (TauCeti.Probability.dirichletChart i₀ x) := by
    ext x
    by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
    · congr 1
      dsimp only [g]
      have hpdf : TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x =
          (mvBeta a₂)⁻¹ * ∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a₂ i - 1) := by
        rw [TauCeti.Probability.dirichletChartPDFReal_of_mem a₂ hx, mvBeta_def, inv_div]
        have hsplit := Fintype.prod_eq_mul_prod_subtype_ne
          (fun i ↦ TauCeti.Probability.dirichletChart i₀ x i ^ (a₂ i - 1)) i₀
        rw [hsplit]
        simp only [TauCeti.Probability.dirichletChart_apply_self,
          TauCeti.Probability.dirichletChart_apply_coe]
        ring
      have hprod_ne :
          (∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (a₂ i - 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦
          (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _).ne'
      rw [hpdf, Real.log_mul (inv_ne_zero (mvBeta_ne_zero ha₂)) hprod_ne, Real.log_inv,
        Real.log_prod fun i _ ↦
          (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _).ne']
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_rpow (TauCeti.Probability.dirichletChart_pos hx i), mul_comm]
    · simp [TauCeti.Probability.dirichletChartPDFReal_of_notMem a₁ hx]
  have hchart_int :
      (∫ x : {i // i ≠ i₀} → ℝ,
        TauCeti.Probability.dirichletChartPDFReal a₁ i₀ x *
          Real.log (TauCeti.Probability.dirichletChartPDFReal a₂ i₀ x)) =
      ∫ p : EuclideanSpace ℝ ι, g p ∂TauCeti.Probability.dirichletMeasure a₁ := by
    rw [hcongr, TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha₁ i₀,
      integral_map TauCeti.Probability.measurable_dirichletChart.aemeasurable
        hg_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_dirichletChartPDF a₁ i₀) hlt]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [TauCeti.Probability.dirichletChartPDF_eq_ofReal,
      ENNReal.toReal_ofReal (TauCeti.Probability.dirichletChartPDFReal_nonneg ha₁ i₀ x),
      smul_eq_mul]
  rw [hchart_int]
  dsimp only [g]
  rw [integral_add (integrable_const _) (integrable_sum_fun Finset.univ _ fun i _ ↦
      (integrable_log_eval_dirichletMeasure ha₁ i).const_mul (a₂ i - 1)),
    integral_const, probReal_univ, one_smul,
    integral_sum_fun Finset.univ _ fun i _ ↦
      (integrable_log_eval_dirichletMeasure ha₁ i).const_mul (a₂ i - 1)]
  simp_rw [integral_const_mul, integral_log_eval_dirichletMeasure ha₁]
  rw [dirichletDiffEntropy_def, dirichletKL_eq_log_mvBeta_add ha₁ ha₂,
    Real.log_div (mvBeta_ne_zero ha₂) (mvBeta_ne_zero ha₁)]
  have hsum_split :
      (∑ i : ι, (a₁ i - 1) * (Real.digamma (a₁ i) - Real.digamma (∑ k, a₁ k))) =
        (∑ i : ι, (a₁ i - 1) * Real.digamma (a₁ i)) -
          ((∑ k, a₁ k) - Fintype.card ι) * Real.digamma (∑ k, a₁ k) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hother :
      (∑ i : ι, (a₂ i - 1) * (Real.digamma (a₁ i) - Real.digamma (∑ k, a₁ k))) =
        (∑ i : ι, (a₁ i - 1) * (Real.digamma (a₁ i) - Real.digamma (∑ k, a₁ k))) -
          (∑ i : ι, (a₁ i - a₂ i) * (Real.digamma (a₁ i) - Real.digamma (∑ k, a₁ k))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hother, hsum_split]
  ring

end CrossEntropy

section Witnesses

/-- Concrete evaluation and strict positivity witness for `dirichletKL`:
`dirichletKL ![2, 1] ![1, 1] = Real.log 2 - 1 / 2 > 0`. -/
theorem dirichletKL_pos_witness :
    dirichletKL (![2, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) = Real.log 2 - 1 / 2 ∧
      0 < dirichletKL (![2, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) := by
  have h2 : ∀ m : ℕ, (2 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd3 : Real.digamma 3 = Real.digamma 2 + 1 / 2 := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using Real.digamma_apply_add_one h2
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hG3 : Real.Gamma 3 = 2 := by simp
  have hval : dirichletKL (![2, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) = Real.log 2 - 1 / 2 := by
    rw [dirichletKL_fin_two]
    norm_num [Real.Gamma_one, hG2, hG3, hd3]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  linarith [Real.log_two_gt_d9]

end Witnesses

end InformationTheory
