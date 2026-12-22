module

public import PaperLib.Probability.Distributions.SignedDistribution.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import TauCeti.Probability.Distributions.Dirichlet.Density

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.ReferenceMeasure

/-!
# Chart-Independent Simplex Reference Measure and Continuous Signed Densities

Develops the chart-independent Lebesgue reference measure
`ProbabilityTheory.simplexRefMeasure ι` on the open standard simplex in `EuclideanSpace ℝ ι`
(of total mass `((Fintype.card ι - 1)! : ℝ)⁻¹`), bridged to `TauCeti.Probability.dirichletMeasure`,
`MeasureTheory.SignedMeasure`, exact monomial and real-power Beta-type moments, the `Fin 2`
`[0, 1]` reduction, and continuous Kleisli bind `ProbabilityTheory.continuousBind`.

## Main declarations

* `ProbabilityTheory.simplexRefMeasure`, `ProbabilityTheory.simplexRefMeasure_eq_map`,
  `ProbabilityTheory.ae_openSimplex_simplexRefMeasure`,
  `ProbabilityTheory.dirichletMeasure_eq_withDensity_simplexRefMeasure`,
  `ProbabilityTheory.simplexRefMeasure_univ_real`,
  `ProbabilityTheory.isFiniteMeasure_simplexRefMeasure`.
* `ProbabilityTheory.simplexIntegral`, `ProbabilityTheory.simplexIntegral_pow`,
  `ProbabilityTheory.simplexIntegral_rpow`, `ProbabilityTheory.simplexIntegral_fin_two`.
* `ProbabilityTheory.IsSignedSimplexDensity`, `ProbabilityTheory.signedSimplexMeasure`,
  `ProbabilityTheory.stdSimplexToEuclidean`, `ProbabilityTheory.stdSimplexHomeomorphSimplex`,
  `ProbabilityTheory.continuousBind`, `ProbabilityTheory.continuousBind_bind`.

## References

* Bart Jacobs, Dario Stein, *Overdrawing Urns using Categories of Signed Probabilities*,
  arXiv:2312.12453 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Convexity MeasureTheory Set
open scoped BigOperators ENNReal Nat

namespace ProbabilityTheory

/-! ### Simplex reference measure, integration, and continuous signed densities -/

section SimplexMeasure

open TauCeti.Probability

private def simplexRefMeasureAux {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    Measure (EuclideanSpace ℝ ι) :=
  ((volume : Measure ({i // i ≠ i₀} → ℝ)).restrict
    (dirichletChartRegion i₀)).map (dirichletChart i₀)

/-- The canonical reference measure on the standard simplex `Δ^ι ⊆ EuclideanSpace ℝ ι`, given
in any deleted-coordinate chart as the pushforward of Lebesgue measure on `dirichletChartRegion`.
Its total mass is `((Fintype.card ι - 1)! : ℝ)⁻¹`. -/
def simplexRefMeasure (ι : Type*) [Fintype ι] [Nonempty ι] : Measure (EuclideanSpace ℝ ι) :=
  @simplexRefMeasureAux ι _ (Classical.decEq ι) (Classical.arbitrary ι)

private lemma measurableSet_openSimplex (ι : Type*) [Fintype ι] :
    MeasurableSet {p : EuclideanSpace ℝ ι | (∀ i, 0 < p i) ∧ ∑ i, p i = 1} := by
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [show {p : EuclideanSpace ℝ ι | ∀ i, 0 < p i} = ⋂ i : ι, {p : EuclideanSpace ℝ ι | 0 < p i}
        from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt measurable_const
        (show Measurable fun p : EuclideanSpace ℝ ι ↦ p i from
          (EuclideanSpace.proj i).continuous.measurable)
  · exact (by fun_prop : Continuous fun p : EuclideanSpace ℝ ι ↦ ∑ i, p i).measurable
      (measurableSet_singleton 1)

private lemma preimage_openSimplex_dirichletChart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) :
    dirichletChart i₀ ⁻¹' {p : EuclideanSpace ℝ ι | (∀ i, 0 < p i) ∧ ∑ i, p i = 1} =
      dirichletChartRegion i₀ := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq, sum_dirichletChart, and_true,
    mem_dirichletChartRegion_iff]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, sub_pos.mp ?_⟩
    · simpa [dirichletChart_apply_coe] using h j.val
    · simpa [dirichletChart_apply_self] using h i₀
  · intro h i
    exact dirichletChart_pos (mem_dirichletChartRegion_iff.mpr h) i

/-- `simplexRefMeasure ι` is independent of the choice of dropped coordinate `i₀ : ι`. -/
theorem simplexRefMeasure_eq_map {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (i₀ : ι) :
    simplexRefMeasure ι =
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).restrict
        (dirichletChartRegion i₀)).map (dirichletChart i₀) := by
  let S : Set (EuclideanSpace ℝ ι) :=
    {p : EuclideanSpace ℝ ι | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}
  have hS : MeasurableSet S := measurableSet_openSimplex ι
  have heq : ∀ (dec : DecidableEq ι) (j : ι),
      @simplexRefMeasureAux ι _ dec j =
        ((volume : Measure ({i // i ≠ j} → ℝ)).map (@dirichletChart ι _ dec j)).restrict S := by
    intro dec j
    rw [simplexRefMeasureAux, ← @preimage_openSimplex_dirichletChart ι _ dec j,
      Measure.restrict_map (@measurable_dirichletChart ι _ dec j) hS]
  have hindep : ∀ (dec₁ dec₂ : DecidableEq ι) (j₁ j₂ : ι),
      @simplexRefMeasureAux ι _ dec₁ j₁ = @simplexRefMeasureAux ι _ dec₂ j₂ := by
    intro dec₁ dec₂ j₁ j₂
    cases Subsingleton.elim dec₁ dec₂
    rw [heq dec₁ j₁, heq dec₁ j₂, @map_dirichletChart_volume_eq ι _ dec₁ j₁ j₂]
  rw [simplexRefMeasure]
  change @simplexRefMeasureAux ι _ (Classical.decEq ι) (Classical.arbitrary ι) =
    @simplexRefMeasureAux ι _ ‹DecidableEq ι› i₀
  exact hindep (Classical.decEq ι) ‹DecidableEq ι› (Classical.arbitrary ι) i₀

/-- Almost every point under `simplexRefMeasure ι` lies in the open simplex: every coordinate is
strictly positive and the coordinates sum to `1`. -/
theorem ae_openSimplex_simplexRefMeasure (ι : Type*) [Fintype ι] [Nonempty ι] :
    ∀ᵐ p ∂simplexRefMeasure ι, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  rw [simplexRefMeasure_eq_map i₀, ae_map_iff measurable_dirichletChart.aemeasurable]
  · filter_upwards [ae_restrict_mem (measurableSet_dirichletChartRegion i₀)] with x hx
    exact ⟨dirichletChart_pos hx, sum_dirichletChart i₀ x⟩
  · exact measurableSet_openSimplex ι

/-- Presentation of `TauCeti.Probability.dirichletMeasure a` as a density with respect to
`simplexRefMeasure ι`. -/
theorem dirichletMeasure_eq_withDensity_simplexRefMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletMeasure a =
      (simplexRefMeasure ι).withDensity fun p ↦ ENNReal.ofReal
        ((Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) * ∏ i, p i ^ (a i - 1)) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let dens : EuclideanSpace ℝ ι → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    ((Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) * ∏ i, p i ^ (a i - 1))
  have hdens : Measurable dens :=
    (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
      (EuclideanSpace.proj i).continuous.measurable.pow_const _)).ennreal_ofReal
  rw [dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
    simplexRefMeasure_eq_map i₀]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_dirichletChart hs,
    withDensity_apply _ (measurable_dirichletChart hs),
    withDensity_apply _ hs,
    ← lintegral_indicator (measurable_dirichletChart hs),
    ← lintegral_indicator hs,
    lintegral_map (hdens.indicator hs) measurable_dirichletChart,
    ← lintegral_indicator (measurableSet_dirichletChartRegion i₀)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ dirichletChartRegion i₀
  · by_cases hxs : dirichletChart i₀ x ∈ s
    · simp only [hx, hxs, indicator_of_mem, mem_preimage, dens, dirichletChartPDF_of_mem a hx]
      congr 1
      have hp := Fintype.prod_eq_mul_prod_subtype_ne
        (fun i ↦ dirichletChart i₀ x i ^ (a i - 1)) i₀
      rw [hp]
      simp only [dirichletChart_apply_self, dirichletChart_apply_coe]
      ring
    · have hnp : x ∉ dirichletChart i₀ ⁻¹' s := hxs
      simp only [hx, hxs, hnp, indicator_of_mem, indicator_of_notMem, not_false_eq_true]
  · by_cases hxs : dirichletChart i₀ x ∈ s
    · simp only [hx, hxs, indicator_of_mem, indicator_of_notMem, mem_preimage,
        dirichletChartPDF_of_notMem a hx, not_false_eq_true]
    · have hnp : x ∉ dirichletChart i₀ ⁻¹' s := hxs
      simp only [hx, hnp, indicator_of_notMem, not_false_eq_true]

/-- The uniform Dirichlet law `dirichletMeasure (fun _ ↦ 1)` is `((Fintype.card ι - 1)! : ℝ)`
times `simplexRefMeasure ι`. -/
theorem dirichletMeasure_ones_eq_smul_simplexRefMeasure (ι : Type*) [Fintype ι] [Nonempty ι] :
    dirichletMeasure (fun _ : ι ↦ (1 : ℝ)) =
      ENNReal.ofReal ((Fintype.card ι - 1)! : ℝ) • simplexRefMeasure ι := by
  have hone : ∀ _ : ι, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  rw [dirichletMeasure_eq_withDensity_simplexRefMeasure hone]
  have hconst : (fun p : EuclideanSpace ℝ ι ↦ ENNReal.ofReal
      ((Real.Gamma (∑ _ : ι, (1 : ℝ)) / ∏ _ : ι, Real.Gamma 1) *
        ∏ i, p i ^ ((1 : ℝ) - 1))) = fun _ ↦ ENNReal.ofReal ((Fintype.card ι - 1)! : ℝ) := by
    ext p
    have hcard : (Fintype.card ι : ℝ) = ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 := by
      have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
      rw [Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel]
    simp [hcard, Real.Gamma_nat_eq_factorial]
  rw [hconst, withDensity_const]

/-- The reference volume of the standard simplex `Δ^ι` equals `((Fintype.card ι - 1)! : ℝ)⁻¹`. -/
@[simp]
theorem simplexRefMeasure_univ (ι : Type*) [Fintype ι] [Nonempty ι] :
    simplexRefMeasure ι Set.univ = ENNReal.ofReal (((Fintype.card ι - 1)! : ℝ)⁻¹) := by
  have h1 : IsProbabilityMeasure (dirichletMeasure (fun _ : ι ↦ (1 : ℝ))) :=
    isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one
  have huniv : dirichletMeasure (fun _ : ι ↦ (1 : ℝ)) Set.univ = 1 := measure_univ
  rw [dirichletMeasure_ones_eq_smul_simplexRefMeasure, smul_apply, smul_eq_mul, mul_comm] at huniv
  have hfac_pos : (0 : ℝ) < ((Fintype.card ι - 1)! : ℝ) := by positivity
  have hmul : ENNReal.ofReal (((Fintype.card ι - 1)! : ℝ)⁻¹) *
      ENNReal.ofReal ((Fintype.card ι - 1)! : ℝ) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hfac_pos.ne', ENNReal.ofReal_one]
  exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hfac_pos).ne' ENNReal.ofReal_ne_top).mp
    (huniv.trans hmul.symm)

/-- The real reference volume of `Δ^ι` equals `((Fintype.card ι - 1)! : ℝ)⁻¹`. -/
@[simp]
theorem simplexRefMeasure_univ_real (ι : Type*) [Fintype ι] [Nonempty ι] :
    (simplexRefMeasure ι).real Set.univ = ((Fintype.card ι - 1)! : ℝ)⁻¹ := by
  rw [measureReal_def, simplexRefMeasure_univ, ENNReal.toReal_ofReal (by positivity)]

instance isFiniteMeasure_simplexRefMeasure (ι : Type*) [Fintype ι] [Nonempty ι] :
    IsFiniteMeasure (simplexRefMeasure ι) where
  measure_univ_lt_top := by
    rw [simplexRefMeasure_univ]
    exact ENNReal.ofReal_lt_top

/-- Integration of a coordinate function `f : (ι → ℝ) → ℝ` over the standard simplex `Δ^ι` with
respect to `simplexRefMeasure ι`. -/
def simplexIntegral (ι : Type*) [Fintype ι] [Nonempty ι] (f : (ι → ℝ) → ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ ι, f p ∂simplexRefMeasure ι

theorem simplexIntegral_def (ι : Type*) [Fintype ι] [Nonempty ι] (f : (ι → ℝ) → ℝ) :
    simplexIntegral ι f = ∫ p : EuclideanSpace ℝ ι, f p ∂simplexRefMeasure ι := (rfl)

theorem simplexIntegral_eq_dirichletMeasure (ι : Type*) [Fintype ι] [Nonempty ι]
    (f : (ι → ℝ) → ℝ) :
    simplexIntegral ι f =
      ((Fintype.card ι - 1)! : ℝ)⁻¹ *
        ∫ p : EuclideanSpace ℝ ι, f p ∂dirichletMeasure (fun _ : ι ↦ (1 : ℝ)) := by
  rw [simplexIntegral, dirichletMeasure_ones_eq_smul_simplexRefMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- Every nonnegative real monomial `∏ i, p i ^ k i` is integrable against `simplexRefMeasure ι`. -/
theorem integrable_pow_simplexRefMeasure (ι : Type*) [Fintype ι] [Nonempty ι] (k : ι → ℕ) :
    Integrable (fun p : EuclideanSpace ℝ ι ↦ ∏ i, p i ^ k i) (simplexRefMeasure ι) := by
  have hint := integrable_prod_pow_dirichletMeasure (fun _ : ι ↦ (1 : ℝ)) k
  rw [dirichletMeasure_ones_eq_smul_simplexRefMeasure] at hint
  exact (integrable_smul_measure (by positivity) (by simp)).mp hint

/-- Closed-form multinomial Beta integral over the standard simplex:
`∫_{Δ^ι} ∏ i, r_i^{k_i} dr = (∏ i, k_i!) / (∑ i, k_i + |ι| - 1)!`. -/
theorem simplexIntegral_pow (ι : Type*) [Fintype ι] [Nonempty ι] (k : ι → ℕ) :
    simplexIntegral ι (fun r ↦ ∏ i, r i ^ k i) =
      (∏ i, ((k i)! : ℝ)) / (((∑ i, k i + Fintype.card ι - 1)! : ℕ) : ℝ) := by
  rw [simplexIntegral_eq_dirichletMeasure, integral_prod_pow_dirichletMeasure fun _ ↦ zero_lt_one]
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hG1 : Real.Gamma (∑ _ : ι, (1 : ℝ)) = ((Fintype.card ι - 1)! : ℝ) := by
    have hc : (Fintype.card ι : ℝ) = ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hcard_pos, Nat.cast_one, sub_add_cancel]
    simp [hc, Real.Gamma_nat_eq_factorial]
  have hG2 : Real.Gamma ((∑ _ : ι, (1 : ℝ)) + ∑ i, (k i : ℝ)) =
      (((∑ i, k i + Fintype.card ι - 1)! : ℕ) : ℝ) := by
    have hc : (∑ _ : ι, (1 : ℝ)) + ∑ i, (k i : ℝ) =
        ((∑ i, k i + Fintype.card ι - 1 : ℕ) : ℝ) + 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Nat.le_add_left_of_le hcard_pos), Nat.cast_add, Nat.cast_one, Nat.cast_sum]
      ring
    rw [hc, Real.Gamma_nat_eq_factorial]
  have hG3 : ∀ i : ι, Real.Gamma (1 + (k i : ℝ)) / Real.Gamma 1 = ((k i)! : ℝ) := fun i ↦ by
    rw [Real.Gamma_one, div_one, add_comm, Real.Gamma_nat_eq_factorial]
  rw [hG1, hG2]
  simp_rw [hG3]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

/-- Closed-form Dirichlet integral over the standard simplex with positive shifts `0 < 1 + q i`. -/
theorem simplexIntegral_rpow {ι : Type*} [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq : ∀ i, 0 < 1 + q i) :
    simplexIntegral ι (fun r ↦ ∏ i, r i ^ q i) =
      (∏ i, Real.Gamma (1 + q i)) / Real.Gamma ((Fintype.card ι : ℝ) + ∑ i, q i) := by
  rw [simplexIntegral_eq_dirichletMeasure,
    integral_prod_rpow_dirichletMeasure (fun _ ↦ zero_lt_one) hq]
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hG1 : Real.Gamma (∑ _ : ι, (1 : ℝ)) = ((Fintype.card ι - 1)! : ℝ) := by
    have hc : (Fintype.card ι : ℝ) = ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hcard_pos, Nat.cast_one, sub_add_cancel]
    simp [hc, Real.Gamma_nat_eq_factorial]
  rw [hG1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp_rw [Real.Gamma_one, div_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

/-- On `Fin 2`, `simplexIntegral (Fin 2) f` reduces to the interval integral over `[0, 1]`
via `r ↦ ![r, 1 - r]`. -/
theorem simplexIntegral_fin_two (f : (Fin 2 → ℝ) → ℝ) :
    simplexIntegral (Fin 2) f = ∫ r in Icc (0 : ℝ) 1, f ![r, 1 - r] := by
  rw [simplexIntegral_def, simplexRefMeasure_eq_map (1 : Fin 2)]
  have : Unique {i : Fin 2 // i ≠ 1} :=
    ⟨⟨⟨0, by decide⟩⟩, fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact rfl; exact absurd rfl hi]⟩
  let e : ℝ ≃ᵐ ({i : Fin 2 // i ≠ 1} → ℝ) :=
    (MeasurableEquiv.funUnique {i : Fin 2 // i ≠ 1} ℝ).symm
  let chartMap : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ dirichletChart (1 : Fin 2) (e r)
  have hmp : MeasurePreserving e volume volume := by
    convert (volume_preserving_funUnique {i : Fin 2 // i ≠ 1} ℝ).symm
  have hpre : e ⁻¹' dirichletChartRegion (1 : Fin 2) = Ioo (0 : ℝ) 1 := by
    ext r
    simp only [mem_preimage, mem_dirichletChartRegion_iff, e,
      MeasurableEquiv.funUnique_symm_apply]
    have huniq : ∀ j : {i : Fin 2 // i ≠ 1}, j = ⟨0, by decide⟩ := fun j ↦ Subsingleton.elim _ _
    constructor
    · rintro ⟨h1, h2⟩
      have hj0 := h1 ⟨0, by decide⟩
      rw [Fintype.sum_eq_single ⟨0, by decide⟩ (fun j hj ↦ absurd (huniq j) hj)] at h2
      exact ⟨hj0, h2⟩
    · intro hr
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [huniq j]
        exact hr.1
      · rw [Fintype.sum_eq_single ⟨0, by decide⟩ (fun j hj ↦ absurd (huniq j) hj)]
        exact hr.2
  have hmeas_emb : MeasurableEmbedding chartMap := by
    refine Measurable.measurableEmbedding ?_ ?_
    · exact measurable_dirichletChart.comp e.measurable
    · intro r₁ r₂ hr
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hr
      simpa [chartMap, e, dirichletChart_apply_of_ne] using h0
  have hmap_vol : (volume : Measure ({i : Fin 2 // i ≠ 1} → ℝ)).restrict
      (dirichletChartRegion (1 : Fin 2)) =
      ((volume : Measure ℝ).restrict (Ioo 0 1)).map e := by
    rw [← hmp.map_eq, Measure.restrict_map e.measurable (measurableSet_dirichletChartRegion 1),
      hpre]
  rw [hmap_vol, Measure.map_map measurable_dirichletChart e.measurable,
    show dirichletChart (1 : Fin 2) ∘ ⇑e = chartMap from rfl, hmeas_emb.integral_map,
    setIntegral_congr_set Ioo_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
  have hvec : (fun i : Fin 2 ↦ chartMap r i) = ![r, 1 - r] := by
    funext i
    fin_cases i
    · simp [chartMap, e, dirichletChart_apply_of_ne]
    · change chartMap r 1 = ![r, 1 - r] 1
      have huniq : ∀ j : {i : Fin 2 // i ≠ 1}, j = ⟨0, by decide⟩ :=
        fun j ↦ Subsingleton.elim _ _
      simp only [chartMap, e, dirichletChart_apply_self, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [Fintype.sum_eq_single ⟨0, by decide⟩ (fun j hj ↦ absurd (huniq j) hj)]
      rfl
  exact congrArg f hvec

/-! ### Continuous signed densities and `StdSimplex` embedding -/

/-- A function `f : (ι → ℝ) → ℝ` is a continuous signed probability density on `Δ^ι` if it is
integrable against `simplexRefMeasure ι` and integrates to `1`. -/
def IsSignedSimplexDensity (ι : Type*) [Fintype ι] [Nonempty ι] (f : (ι → ℝ) → ℝ) : Prop :=
  Integrable (fun p : EuclideanSpace ℝ ι ↦ f p) (simplexRefMeasure ι) ∧
    simplexIntegral ι f = 1

theorem isSignedSimplexDensity_iff (ι : Type*) [Fintype ι] [Nonempty ι] (f : (ι → ℝ) → ℝ) :
    IsSignedSimplexDensity ι f ↔
      Integrable (fun p : EuclideanSpace ℝ ι ↦ f p) (simplexRefMeasure ι) ∧
        simplexIntegral ι f = 1 := Iff.rfl

/-- The Mathlib `SignedMeasure` on `EuclideanSpace ℝ ι` associated to a density `f`. -/
def signedSimplexMeasure (ι : Type*) [Fintype ι] [Nonempty ι] (f : (ι → ℝ) → ℝ) :
    SignedMeasure (EuclideanSpace ℝ ι) :=
  (simplexRefMeasure ι).withDensityᵥ fun p ↦ f p

theorem signedSimplexMeasure_apply (ι : Type*) [Fintype ι] [Nonempty ι] {f : (ι → ℝ) → ℝ}
    (hf : Integrable (fun p : EuclideanSpace ℝ ι ↦ f p) (simplexRefMeasure ι))
    {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    signedSimplexMeasure ι f s = ∫ p in s, f p ∂simplexRefMeasure ι :=
  withDensityᵥ_apply hf hs

theorem signedSimplexMeasure_univ {ι : Type*} [Fintype ι] [Nonempty ι] {f : (ι → ℝ) → ℝ}
    (hf : IsSignedSimplexDensity ι f) :
    signedSimplexMeasure ι f Set.univ = 1 := by
  rw [signedSimplexMeasure_apply ι hf.1 MeasurableSet.univ, setIntegral_univ]
  exact hf.2

/-- Continuous embedding of `StdSimplex ℝ ι` into `EuclideanSpace ℝ ι`. -/
def stdSimplexToEuclidean {ι : Type*} (ω : StdSimplex ℝ ι) :
    EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm ω.weights

@[simp]
theorem stdSimplexToEuclidean_apply {ι : Type*} (ω : StdSimplex ℝ ι) (i : ι) :
    stdSimplexToEuclidean ω i = ω.weights i := (rfl)

/-- Homeomorphism between `StdSimplex ℝ ι` and the closed standard simplex subset of
`EuclideanSpace ℝ ι`. -/
def stdSimplexHomeomorphSimplex (ι : Type*) [Fintype ι] :
    StdSimplex ℝ ι ≃ₜ {p : EuclideanSpace ℝ ι // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} where
  toFun ω := ⟨stdSimplexToEuclidean ω, ω.weights_nonneg, ω.total_of_fintype⟩
  invFun p :=
    { weights := Finsupp.equivFunOnFinite.symm fun i ↦ p.val i
      nonneg := fun i ↦ p.property.1 i
      total := by simpa [Finsupp.sum_fintype] using p.property.2 }
  left_inv ω := by
    ext i
    simp
  right_inv p := by
    ext i
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (EuclideanSpace.equiv ι ℝ).symm.continuous.comp
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
  continuous_invFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    exact (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal

/-- Any continuous function `g : (ι → ℝ) → ℝ` is integrable against `simplexRefMeasure ι`. -/
theorem integrable_of_continuous_simplexRefMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : (ι → ℝ) → ℝ} (hg : Continuous (fun p : EuclideanSpace ℝ ι ↦ g p)) :
    Integrable (fun p : EuclideanSpace ℝ ι ↦ g p) (simplexRefMeasure ι) := by
  let B : Set (EuclideanSpace ℝ ι) :=
    (EuclideanSpace.equiv ι ℝ).symm '' (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1)
  have hB_compact : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (EuclideanSpace.equiv ι ℝ).symm.continuous
  obtain ⟨C, hC⟩ := hB_compact.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_openSimplex_simplexRefMeasure ι] with p ⟨hp0, hp1⟩
  refine hC p ⟨fun i ↦ p i, fun i _ ↦ ⟨(hp0 i).le, ?_⟩, rfl⟩
  have hle : p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ ↦ (hp0 j).le) (Finset.mem_univ i)
  linarith

/-- Kleisli pushforward of a signed simplex density `f` along a channel
`c : StdSimplex ℝ ι → SignedDist ℝ κ` over a finite codomain `κ`. -/
def continuousBind {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (f : (ι → ℝ) → ℝ) (c : StdSimplex ℝ ι → SignedDist ℝ κ)
    (hc : ∀ y, Integrable (fun p : EuclideanSpace ℝ ι ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) y else 0) * f p)
      (simplexRefMeasure ι))
    (hf : simplexIntegral ι f = 1) : SignedDist ℝ κ where
  weights := Finsupp.equivFunOnFinite.symm fun y ↦
    ∫ p : EuclideanSpace ℝ ι,
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) y else 0) * f p
      ∂simplexRefMeasure ι
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [← MeasureTheory.integral_finsetSum _ (fun y _ ↦ hc y)]
    have hsum : (fun p : EuclideanSpace ℝ ι ↦
        ∑ y : κ, (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
          c ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) y else 0) * f p)
        =ᵐ[simplexRefMeasure ι] fun p ↦ f p := by
      filter_upwards [ae_openSimplex_simplexRefMeasure ι] with p ⟨hp0, hp1⟩
      have hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := ⟨fun i ↦ (hp0 i).le, hp1⟩
      simp_rw [dite_eq_left hp, ← Finset.sum_mul, SignedDist.sum_fintype, one_mul]
    rw [integral_congr_ae hsum, ← simplexIntegral_def]
    exact hf

theorem continuousBind_apply {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (f : (ι → ℝ) → ℝ) (c : StdSimplex ℝ ι → SignedDist ℝ κ)
    (hc : ∀ y, Integrable (fun p : EuclideanSpace ℝ ι ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) y else 0) * f p)
      (simplexRefMeasure ι))
    (hf : simplexIntegral ι f = 1) (y : κ) :
    continuousBind f c hc hf y =
      ∫ p : EuclideanSpace ℝ ι,
        (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
          c ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) y else 0) * f p
        ∂simplexRefMeasure ι := by
  rw [← SignedDist.weights_apply, continuousBind]
  simp

theorem continuousBind_apply_of_continuous {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {f : (ι → ℝ) → ℝ} {c : StdSimplex ℝ ι → SignedDist ℝ κ}
    (hc : ∀ y, Integrable (fun p : EuclideanSpace ℝ ι ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) y else 0) * f p)
      (simplexRefMeasure ι))
    (hf : simplexIntegral ι f = 1)
    {g : κ → (ι → ℝ) → ℝ}
    (hg : ∀ y (ω : StdSimplex ℝ ι), c ω y = g y (stdSimplexToEuclidean ω)) (y : κ) :
    continuousBind f c hc hf y = simplexIntegral ι (fun r ↦ g y r * f r) := by
  rw [continuousBind_apply, simplexIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_openSimplex_simplexRefMeasure ι] with p ⟨hp0, hp1⟩
  have hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := ⟨fun i ↦ (hp0 i).le, hp1⟩
  rw [dite_eq_left hp, hg y _]
  have hr_eq : (stdSimplexToEuclidean ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) :
      ι → ℝ) = fun i ↦ p i := by
    ext i
    have hinv := (stdSimplexHomeomorphSimplex ι).right_inv ⟨p, hp⟩
    exact congrArg (fun q : {q : EuclideanSpace ℝ ι // (∀ i, 0 ≤ q i) ∧
      ∑ i, q i = 1} ↦ q.val i) hinv
  rw [hr_eq]

theorem continuousBind_bind {ι κ μ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Fintype μ]
    {f : (ι → ℝ) → ℝ} {c : StdSimplex ℝ ι → SignedDist ℝ κ}
    (d : κ → SignedDist ℝ μ)
    (hc : ∀ y, Integrable (fun p : EuclideanSpace ℝ ι ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) y else 0) * f p)
      (simplexRefMeasure ι))
    (hcd : ∀ z, Integrable (fun p : EuclideanSpace ℝ ι ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        ((c ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩)).bind d) z else 0) * f p)
      (simplexRefMeasure ι))
    (hf : simplexIntegral ι f = 1) :
    (continuousBind f c hc hf).bind d =
      continuousBind f (fun ω ↦ (c ω).bind d) hcd hf := by
  ext z
  rw [SignedDist.bind_apply_fintype, continuousBind_apply]
  simp_rw [continuousBind_apply, ← integral_mul_const]
  have hint : ∀ y : κ, Integrable (fun p : EuclideanSpace ℝ ι ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) y else 0) * f p * d y z)
      (simplexRefMeasure ι) := fun y ↦ (hc y).mul_const (d y z)
  rw [← integral_finsetSum _ (fun y _ ↦ hint y)]
  refine integral_congr_ae ?_
  filter_upwards [ae_openSimplex_simplexRefMeasure ι] with p ⟨hp0, hp1⟩
  have hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := ⟨fun i ↦ (hp0 i).le, hp1⟩
  simp_rw [dite_eq_left hp, SignedDist.bind_apply_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

theorem map_continuousBind {ι κ μ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {f : (ι → ℝ) → ℝ} {c : StdSimplex ℝ ι → SignedDist ℝ κ}
    (hc : ∀ y, Integrable (fun p : EuclideanSpace ℝ ι ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) y else 0) * f p)
      (simplexRefMeasure ι))
    (hf : simplexIntegral ι f = 1) (g : κ → μ) :
    (continuousBind f c hc hf).map g =
      (continuousBind f c hc hf).bind (fun y ↦ SignedDist.single (g y)) :=
  SignedDist.map_eq_bind_single _ g

end SimplexMeasure

end ProbabilityTheory
