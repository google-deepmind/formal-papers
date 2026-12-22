module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Approximate Composition for Measure-Theoretic Differential Privacy

This module develops adaptive and independent composition theorems for $(\alpha, \beta)$-approximate
indistinguishability and $(\varepsilon, \delta)$-differential privacy of probability-measure-valued
mechanisms on arbitrary measurable spaces:

1. **Adaptive binary product composition (`bindProd`)**: preservation of
   $(\alpha, \beta)$-indistinguishability and $(\varepsilon, \delta)$-differential privacy under
   two-stage adaptive composition
   $(P_1 \gg\!\!= (x \mapsto (\mathrm{Prod.mk}\,x)_* P_2(x)))$ of probability-measure kernels,
   yielding additive parameter composition $(\alpha_1 + \alpha_2, \beta_1 + \beta_2)$ without
   nonnegativity assumptions on $\alpha_1, \alpha_2$.
2. **Independent binary product composition (`prod_of_isProbabilityMeasure`)**: additive composition
   $(\alpha_1 + \alpha_2, \beta_1 + \beta_2)$ for independent binary product measures
   $P_1 \otimes P_2$ and $Q_1 \otimes Q_2$ of probability measures and differentially private
   mechanisms.
3. **Finite product composition (`pi_of_isProbabilityMeasure`)**: additive composition
   $(\sum_i \alpha_i, \sum_i \beta_i)$ across arbitrary finite products `Measure.pi` of
   probability measures, together with finite-index $(\sum_i \varepsilon_i, \sum_i \delta_i)$-DP
   and constant-budget $(k \varepsilon_0, k \delta_0)$-DP specializations on `Fin k`.
4. **Edge cases and sharpness witnesses on `Bool`**: empty-index $(0, 0)$-indistinguishability,
   a strict $\delta > 0$ binary product witness on `Bool`, and a sharpness counterexample showing
   that unit-mass normalization cannot be dropped from $(\alpha, \beta)$-product composition.

## Main declarations

- `InformationTheory.IsApproxIndistinguishable.bindProd_of_isProbabilityMeasure`,
  `InformationTheory.IsDifferentiallyPrivate.bindProd_of_isProbabilityMeasure`:
  adaptive binary product composition for probability kernels and differentially private mechanisms.
- `InformationTheory.IsApproxIndistinguishable.prod_of_isProbabilityMeasure`,
  `InformationTheory.IsDifferentiallyPrivate.prod_of_isProbabilityMeasure`:
  independent binary product composition for probability measures and differentially private
  mechanisms.
- `InformationTheory.IsApproxIndistinguishable.pi_of_isProbabilityMeasure`,
  `InformationTheory.IsDifferentiallyPrivate.pi_of_isProbabilityMeasure`,
  `InformationTheory.IsDifferentiallyPrivate.pi_const_of_isProbabilityMeasure`:
  finite product composition across `Measure.pi` and $k$-fold constant-budget specialization.
- `InformationTheory.isApproxIndistinguishable_pi_isEmpty`,
  `InformationTheory.exists_isApproxIndistinguishable_prod_approx`,
  `InformationTheory.not_isApproxIndistinguishable_prod_unnormalized`:
  empty-index witness, strict-$\delta$ `Bool` product witness, and unnormalized finite-measure
  counterexample.

## References

* Daniel J. Spencer, Kaiyan Shi, Emil T. Khabiboulline, Gorjan Alagic, Alexey V. Gorshkov,
  *Differentially private quantum sensor networks*, arXiv:2607.06521 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Adaptive and independent binary product composition -/

section BindProdComposition

private lemma measurable_measure_prodMk_left_of_measurable {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {Q : Θ₁ → Measure Θ₂} (hQm : Measurable Q)
    (hQfin : ∀ x, IsFiniteMeasure (Q x)) {E : Set (Θ₁ × Θ₂)} (hE : MeasurableSet E) :
    Measurable fun x ↦ Q x (Prod.mk x ⁻¹' E) := by
  induction E, hE using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hs
    classical
    have hEq : (fun x ↦ Q x (Prod.mk x ⁻¹' (A ×ˢ B))) =
        A.indicator (fun x ↦ Q x B) := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx, Set.indicator]
    rw [hEq]
    exact ((Measure.measurable_coe hB).comp hQm).indicator hA
  | compl s hs ihs =>
    have hEq : (fun x ↦ Q x (Prod.mk x ⁻¹' sᶜ)) =
        fun x ↦ Q x Set.univ - Q x (Prod.mk x ⁻¹' s) := by
      ext x
      rw [Set.preimage_compl,
        measure_compl (measurable_prodMk_left hs) (measure_ne_top (Q x) _)]
    rw [hEq]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hQm).sub ihs
  | iUnion f hfd hfm ihf =>
    have hEq : (fun x ↦ Q x (Prod.mk x ⁻¹' ⋃ i, f i)) =
        fun x ↦ ∑' i, Q x (Prod.mk x ⁻¹' f i) := by
      ext x
      rw [Set.preimage_iUnion, measure_iUnion]
      · exact hfd.mono fun _ _ h ↦ h.preimage _
      · exact fun i ↦ measurable_prodMk_left (hfm i)
    rw [hEq]
    exact Measurable.tsum ihf

private lemma measurable_map_prodMk_of_measurable {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {Q : Θ₁ → Measure Θ₂} (hQm : Measurable Q)
    (hQfin : ∀ x, IsFiniteMeasure (Q x)) :
    Measurable fun x ↦ (Q x).map (Prod.mk x) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  simp_rw [Measure.map_apply measurable_prodMk_left hE]
  exact measurable_measure_prodMk_left_of_measurable hQm hQfin hE

private lemma nonempty_of_isProbabilityMeasure {Θ : Type*} [MeasurableSpace Θ]
    (P : Measure Θ) [IsProbabilityMeasure P] : Nonempty Θ := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set Θ), measure_empty] at h1
  exact zero_ne_one h1

private lemma exists_measurable_probKernel_ae_eq {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {P₁ : Measure Θ₁} [IsProbabilityMeasure P₁]
    {P₂ : Θ₁ → Measure Θ₂} (hP₂m : AEMeasurable P₂ P₁)
    (hP₂ : ∀ x, IsProbabilityMeasure (P₂ x)) :
    ∃ P₂' : Θ₁ → Measure Θ₂, Measurable P₂' ∧ (∀ x, IsProbabilityMeasure (P₂' x)) ∧
      P₂ =ᵐ[P₁] P₂' := by
  have hne : Nonempty Θ₁ := nonempty_of_isProbabilityMeasure P₁
  let x₀ : Θ₁ := Classical.arbitrary Θ₁
  let P₂_raw := hP₂m.mk P₂
  let S : Set Θ₁ := {x | P₂_raw x Set.univ = 1}
  have hS : MeasurableSet S :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hP₂m.measurable_mk)
      (MeasurableSet.singleton 1)
  let P₂' : Θ₁ → Measure Θ₂ := fun x ↦ if x ∈ S then P₂_raw x else P₂ x₀
  refine ⟨P₂', Measurable.ite hS hP₂m.measurable_mk measurable_const, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ S
    · simp only [P₂', hx, ↓reduceIte]
      exact ⟨hx⟩
    · simp only [P₂', hx, ↓reduceIte]
      exact hP₂ x₀
  · filter_upwards [hP₂m.ae_eq_mk] with x hx
    have hxS : x ∈ S := by
      change P₂_raw x Set.univ = 1
      dsimp only [P₂_raw]
      rw [← hx]
      exact (hP₂ x).measure_univ
    simp [P₂', hxS, P₂_raw, hx]

private lemma aemeasurable_map_prodMk {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {P₁ : Measure Θ₁} [IsProbabilityMeasure P₁]
    {P₂ : Θ₁ → Measure Θ₂} (hP₂m : AEMeasurable P₂ P₁)
    (hP₂ : ∀ x, IsProbabilityMeasure (P₂ x)) :
    AEMeasurable (fun x ↦ (P₂ x).map (Prod.mk x)) P₁ := by
  obtain ⟨P₂', hP₂'m, hP₂'prob, hP₂'ae⟩ := exists_measurable_probKernel_ae_eq hP₂m hP₂
  refine ⟨fun x ↦ (P₂' x).map (Prod.mk x),
    measurable_map_prodMk_of_measurable hP₂'m
      (fun x ↦ by have _ := hP₂'prob x; infer_instance), ?_⟩
  exact hP₂'ae.mono fun x hx ↦ congrArg (Measure.map (Prod.mk x)) hx

private lemma isProbabilityMeasure_bindProd {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {P₁ : Measure Θ₁} [IsProbabilityMeasure P₁]
    {P₂ : Θ₁ → Measure Θ₂} (hP₂m : AEMeasurable P₂ P₁)
    (hP₂ : ∀ x, IsProbabilityMeasure (P₂ x)) :
    IsProbabilityMeasure (P₁.bind fun x ↦ (P₂ x).map (Prod.mk x)) := by
  refine isProbabilityMeasure_bind (aemeasurable_map_prodMk hP₂m hP₂) (ae_of_all P₁ fun x ↦ ?_)
  have _ := hP₂ x
  exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance

private lemma measureReal_bindProd_eq_integral {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {P₁ : Measure Θ₁} [IsProbabilityMeasure P₁]
    {P₂ : Θ₁ → Measure Θ₂} (hP₂m : Measurable P₂)
    (hP₂ : ∀ x, IsProbabilityMeasure (P₂ x)) {E : Set (Θ₁ × Θ₂)} (hE : MeasurableSet E) :
    (P₁.bind fun x ↦ (P₂ x).map (Prod.mk x)).real E =
      ∫ x, (P₂ x).real (Prod.mk x ⁻¹' E) ∂P₁ := by
  have hfin : ∀ x, IsFiniteMeasure (P₂ x) := fun x ↦ by have _ := hP₂ x; infer_instance
  have ha_m : Measurable fun x ↦ (P₂ x).real (Prod.mk x ⁻¹' E) :=
    (measurable_measure_prodMk_left_of_measurable hP₂m hfin hE).ennreal_toReal
  have ha_int : Integrable (fun x ↦ (P₂ x).real (Prod.mk x ⁻¹' E)) P₁ := by
    refine Integrable.of_bound ha_m.aestronglyMeasurable 1 (ae_of_all P₁ fun x ↦ ?_)
    have _ := hP₂ x
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hmap_m : Measurable fun x ↦ (P₂ x).map (Prod.mk x) :=
    measurable_map_prodMk_of_measurable hP₂m hfin
  have hof : ENNReal.ofReal (∫ x, (P₂ x).real (Prod.mk x ⁻¹' E) ∂P₁) =
      (P₁.bind fun x ↦ (P₂ x).map (Prod.mk x)) E := by
    rw [ofReal_integral_eq_lintegral_ofReal ha_int (ae_of_all P₁ fun _ ↦ measureReal_nonneg),
      Measure.bind_apply hE hmap_m.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have _ := hP₂ x
    rw [Measure.map_apply measurable_prodMk_left hE, ofReal_measureReal]
  have hnonneg : 0 ≤ ∫ x, (P₂ x).real (Prod.mk x ⁻¹' E) ∂P₁ :=
    integral_nonneg fun _ ↦ measureReal_nonneg
  rw [measureReal_def, ← hof, ENNReal.toReal_ofReal hnonneg]

private lemma integrable_unitInterval_of_measurable_Icc {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsFiniteMeasure μ] {f : Θ → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ 1) :
    Integrable f μ := by
  refine Integrable.of_bound hf_m.aestronglyMeasurable 1 (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (hf_nn x)]
  exact hf_le x

private lemma integrable_Ioc_measureReal_ge {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] (w : Θ → ℝ) :
    Integrable (fun t : ℝ ↦ μ.real {x | t ≤ w x}) (volume.restrict (Set.Ioc 0 1)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    simp [Real.volume_Ioc]
  have hanti : Antitone fun t : ℝ ↦ μ.real {x | t ≤ w x} := fun t₁ t₂ hle ↦
    measureReal_mono fun x hx ↦ hle.trans hx
  refine Integrable.of_bound hanti.measurable.aestronglyMeasurable 1
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma bindProd_real_le_of_isProbabilityMeasure {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {α₁ β₁ α₂ β₂ : ℝ}
    {P₁ Q₁ : Measure Θ₁} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    {P₂ Q₂ : Θ₁ → Measure Θ₂}
    (hP₂m : AEMeasurable P₂ P₁) (hQ₂m : AEMeasurable Q₂ Q₁)
    (hP₂ : ∀ x, IsProbabilityMeasure (P₂ x)) (hQ₂ : ∀ x, IsProbabilityMeasure (Q₂ x))
    (h₁ : IsApproxIndistinguishable α₁ β₁ P₁ Q₁)
    (h₂ : ∀ x, IsApproxIndistinguishable α₂ β₂ (P₂ x) (Q₂ x))
    {E : Set (Θ₁ × Θ₂)} (hE : MeasurableSet E) :
    (P₁.bind fun x ↦ (P₂ x).map (Prod.mk x)).real E ≤
      Real.exp (α₁ + α₂) * (Q₁.bind fun x ↦ (Q₂ x).map (Prod.mk x)).real E + (β₁ + β₂) := by
  classical
  obtain ⟨P₂', hP₂'m, hP₂'prob, hP₂'ae⟩ := exists_measurable_probKernel_ae_eq hP₂m hP₂
  obtain ⟨Q₂', hQ₂'m, hQ₂'prob, hQ₂'ae⟩ := exists_measurable_probKernel_ae_eq hQ₂m hQ₂
  have hbindP :
      (P₁.bind fun x ↦ (P₂ x).map (Prod.mk x)) = P₁.bind fun x ↦ (P₂' x).map (Prod.mk x) :=
    Measure.bind_congr_right (hP₂'ae.mono fun x hx ↦ congrArg (Measure.map (Prod.mk x)) hx)
  have hbindQ :
      (Q₁.bind fun x ↦ (Q₂ x).map (Prod.mk x)) = Q₁.bind fun x ↦ (Q₂' x).map (Prod.mk x) :=
    Measure.bind_congr_right (hQ₂'ae.mono fun x hx ↦ congrArg (Measure.map (Prod.mk x)) hx)
  rw [hbindP, hbindQ, measureReal_bindProd_eq_integral hP₂'m hP₂'prob hE,
    measureReal_bindProd_eq_integral hQ₂'m hQ₂'prob hE]
  have hne₁ : Nonempty Θ₁ := nonempty_of_isProbabilityMeasure P₁
  have hβ₂ : 0 ≤ β₂ := by
    have h0 := ((h₂ (Classical.arbitrary Θ₁)).approxIndistinguishableReal MeasurableSet.empty).1
    simpa using h0
  obtain ⟨N_Q, hNQ_sub, hNQ_m, hNQ_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hQ₂'ae)
  let a : Θ₁ → ℝ := fun x ↦ (P₂' x).real (Prod.mk x ⁻¹' E)
  let b : Θ₁ → ℝ := fun x ↦ (Q₂' x).real (Prod.mk x ⁻¹' E)
  let u : Θ₁ → ℝ := fun x ↦ min (Real.exp α₂ * b x) 1
  let w : Θ₁ → ℝ := fun x ↦ if x ∈ N_Q then 1 else u x
  have ha_m : Measurable a :=
    (measurable_measure_prodMk_left_of_measurable hP₂'m
      (fun x ↦ by have _ := hP₂'prob x; infer_instance) hE).ennreal_toReal
  have hb_m : Measurable b :=
    (measurable_measure_prodMk_left_of_measurable hQ₂'m
      (fun x ↦ by have _ := hQ₂'prob x; infer_instance) hE).ennreal_toReal
  have hu_m : Measurable u := (hb_m.const_mul (Real.exp α₂)).min measurable_const
  have hw_m : Measurable w := Measurable.ite hNQ_m measurable_const hu_m
  have ha_le_one : ∀ x, a x ≤ 1 := fun x ↦ by
    have _ := hP₂'prob x
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hb_le_one : ∀ x, b x ≤ 1 := fun x ↦ by
    have _ := hQ₂'prob x
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦
    le_min (mul_nonneg (Real.exp_nonneg α₂) measureReal_nonneg) zero_le_one
  have hu_le_one : ∀ x, u x ≤ 1 := fun x ↦ min_le_right _ _
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ by
    by_cases hx : x ∈ N_Q
    · simp [w, hx]
    · simp [w, hx, hu_nn]
  have hw_le_one : ∀ x, w x ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ N_Q
    · simp [w, hx]
    · simp [w, hx, hu_le_one]
  have ha_int_P : Integrable a P₁ :=
    integrable_unitInterval_of_measurable_Icc ha_m (fun _ ↦ measureReal_nonneg) ha_le_one
  have hb_int_Q : Integrable b Q₁ :=
    integrable_unitInterval_of_measurable_Icc hb_m (fun _ ↦ measureReal_nonneg) hb_le_one
  have hu_int_Q : Integrable u Q₁ := integrable_unitInterval_of_measurable_Icc hu_m hu_nn hu_le_one
  have hw_int_P : Integrable w P₁ := integrable_unitInterval_of_measurable_Icc hw_m hw_nn hw_le_one
  have hw_int_Q : Integrable w Q₁ := integrable_unitInterval_of_measurable_Icc hw_m hw_nn hw_le_one
  have ha_ae_le : ∀ᵐ x ∂P₁, a x ≤ w x + β₂ := by
    filter_upwards [hP₂'ae] with x hxP
    by_cases hxN : x ∈ N_Q
    · have hw1 : w x = 1 := by dsimp only [w]; split_ifs; rfl
      rw [hw1]
      exact (ha_le_one x).trans (le_add_of_nonneg_right hβ₂)
    · have hxQ : Q₂ x = Q₂' x := by
        by_contra hne
        exact hxN (hNQ_sub hne)
      have hEx : MeasurableSet (Prod.mk x ⁻¹' E) := measurable_prodMk_left hE
      have hInd := ((h₂ x).approxIndistinguishableReal hEx).1
      have ha_eq : a x = (P₂ x).real (Prod.mk x ⁻¹' E) := by simp [a, hxP]
      have hb_eq : b x = (Q₂ x).real (Prod.mk x ⁻¹' E) := by simp [b, hxQ]
      have hwu : w x = u x := by dsimp only [w]; split_ifs; rfl
      rw [hwu]
      dsimp only [u]
      rw [min_add]
      refine le_min ?_ ((ha_le_one x).trans (le_add_of_nonneg_right hβ₂))
      rw [ha_eq, hb_eq]
      exact hInd
  have hw_ae_Q : w =ᵐ[Q₁] u := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hNQ_zero
    by_contra hxN
    apply hx
    dsimp only [w]
    split_ifs
    rfl
  have hvol_Ioc : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [measureReal_def, Real.volume_Ioc]
  have hIoc_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    simp [Real.volume_Ioc]
  have hIntP_le : ∫ x, a x ∂P₁ ≤ (∫ x, w x ∂P₁) + β₂ := by
    calc
      ∫ x, a x ∂P₁ ≤ ∫ x, (w x + β₂) ∂P₁ :=
        integral_mono_ae ha_int_P (hw_int_P.add (integrable_const β₂)) ha_ae_le
      _ = (∫ x, w x ∂P₁) + β₂ := by
        rw [integral_add hw_int_P (integrable_const β₂), integral_const β₂, smul_eq_mul,
          probReal_univ, one_mul]
  have hSlice_le :
      ∫ t in Set.Ioc (0 : ℝ) 1, P₁.real {x | t ≤ w x} ≤
        Real.exp α₁ * (∫ t in Set.Ioc (0 : ℝ) 1, Q₁.real {x | t ≤ w x}) + β₁ := by
    have hpt : ∀ t : ℝ, P₁.real {x | t ≤ w x} ≤ Real.exp α₁ * Q₁.real {x | t ≤ w x} + β₁ :=
      fun t ↦ (h₁.approxIndistinguishableReal (measurableSet_le measurable_const hw_m)).1
    calc
      ∫ t in Set.Ioc (0 : ℝ) 1, P₁.real {x | t ≤ w x}
          ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp α₁ * Q₁.real {x | t ≤ w x} + β₁) :=
        integral_mono (integrable_Ioc_measureReal_ge w)
          (((integrable_Ioc_measureReal_ge w).const_mul (Real.exp α₁)).add (integrable_const β₁))
          hpt
      _ = Real.exp α₁ * (∫ t in Set.Ioc (0 : ℝ) 1, Q₁.real {x | t ≤ w x}) + β₁ := by
        rw [integral_add ((integrable_Ioc_measureReal_ge w).const_mul (Real.exp α₁))
          (integrable_const β₁), integral_const_mul, integral_const β₁, smul_eq_mul,
          hvol_Ioc, one_mul]
  have hLayerP : ∫ x, w x ∂P₁ = ∫ t in Set.Ioc (0 : ℝ) 1, P₁.real {x | t ≤ w x} :=
    hw_int_P.integral_eq_integral_Ioc_meas_le (ae_of_all P₁ hw_nn) (ae_of_all P₁ hw_le_one)
  have hLayerQ : ∫ x, w x ∂Q₁ = ∫ t in Set.Ioc (0 : ℝ) 1, Q₁.real {x | t ≤ w x} :=
    hw_int_Q.integral_eq_integral_Ioc_meas_le (ae_of_all Q₁ hw_nn) (ae_of_all Q₁ hw_le_one)
  have hu_le_Q : ∫ x, u x ∂Q₁ ≤ Real.exp α₂ * ∫ x, b x ∂Q₁ := by
    calc
      ∫ x, u x ∂Q₁ ≤ ∫ x, Real.exp α₂ * b x ∂Q₁ :=
        integral_mono hu_int_Q (hb_int_Q.const_mul (Real.exp α₂)) fun x ↦ min_le_left _ _
      _ = Real.exp α₂ * ∫ x, b x ∂Q₁ := integral_const_mul _ _
  calc
    ∫ x, a x ∂P₁ ≤ (∫ x, w x ∂P₁) + β₂ := hIntP_le
    _ = (∫ t in Set.Ioc (0 : ℝ) 1, P₁.real {x | t ≤ w x}) + β₂ := by rw [hLayerP]
    _ ≤ (Real.exp α₁ * (∫ t in Set.Ioc (0 : ℝ) 1, Q₁.real {x | t ≤ w x}) + β₁) + β₂ := by
      linarith [hSlice_le]
    _ = Real.exp α₁ * (∫ x, w x ∂Q₁) + (β₁ + β₂) := by rw [← hLayerQ]; ring
    _ = Real.exp α₁ * (∫ x, u x ∂Q₁) + (β₁ + β₂) := by rw [integral_congr_ae hw_ae_Q]
    _ ≤ Real.exp α₁ * (Real.exp α₂ * ∫ x, b x ∂Q₁) + (β₁ + β₂) := by
      have hmul := mul_le_mul_of_nonneg_left hu_le_Q (Real.exp_nonneg α₁)
      linarith
    _ = Real.exp (α₁ + α₂) * (∫ x, b x ∂Q₁) + (β₁ + β₂) := by
      rw [← mul_assoc, ← Real.exp_add]

/-- Adaptive binary product composition for $(\alpha, \beta)$-approximate indistinguishability:
if probability measures $P_1, Q_1$ satisfy $P_1 \approx_{\alpha_1, \beta_1} Q_1$ and
probability-measure kernels $P_2, Q_2 : \Theta_1 \to \mathrm{Measure}\,\Theta_2$ satisfy
$P_2(x) \approx_{\alpha_2, \beta_2} Q_2(x)$ for every $x \in \Theta_1$ (with $P_2$ a.e.-measurable
w.r.t. $P_1$ and $Q_2$ a.e.-measurable w.r.t. $Q_1$), then the adaptive joint distributions
$P_1 \gg\!\!= (x \mapsto (\mathrm{Prod.mk}\,x)_* P_2(x))$ and
$Q_1 \gg\!\!= (x \mapsto (\mathrm{Prod.mk}\,x)_* Q_2(x))$ satisfy
$(\alpha_1 + \alpha_2, \beta_1 + \beta_2)$-approximate indistinguishability. -/
theorem IsApproxIndistinguishable.bindProd_of_isProbabilityMeasure {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {α₁ β₁ α₂ β₂ : ℝ}
    {P₁ Q₁ : Measure Θ₁} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    {P₂ Q₂ : Θ₁ → Measure Θ₂}
    (hP₂m : AEMeasurable P₂ P₁) (hQ₂m : AEMeasurable Q₂ Q₁)
    (hP₂ : ∀ x, IsProbabilityMeasure (P₂ x)) (hQ₂ : ∀ x, IsProbabilityMeasure (Q₂ x))
    (h₁ : IsApproxIndistinguishable α₁ β₁ P₁ Q₁)
    (h₂ : ∀ x, IsApproxIndistinguishable α₂ β₂ (P₂ x) (Q₂ x)) :
    IsApproxIndistinguishable (α₁ + α₂) (β₁ + β₂)
      (P₁.bind fun x ↦ (P₂ x).map (Prod.mk x))
      (Q₁.bind fun x ↦ (Q₂ x).map (Prod.mk x)) := by
  have _ : IsProbabilityMeasure (P₁.bind fun x ↦ (P₂ x).map (Prod.mk x)) :=
    isProbabilityMeasure_bindProd hP₂m hP₂
  have _ : IsProbabilityMeasure (Q₁.bind fun x ↦ (Q₂ x).map (Prod.mk x)) :=
    isProbabilityMeasure_bindProd hQ₂m hQ₂
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  refine ⟨bindProd_real_le_of_isProbabilityMeasure hP₂m hQ₂m hP₂ hQ₂ h₁ h₂ hE, ?_⟩
  simpa [add_comm] using
    bindProd_real_le_of_isProbabilityMeasure hQ₂m hP₂m hQ₂ hP₂ h₁.symm
      (fun x ↦ (h₂ x).symm) hE

/-- Adaptive binary product composition for $(\varepsilon, \delta)$-differential privacy: if
$A_1$ is $(\varepsilon_1, \delta_1)$-differentially private and $A_2(x, y)$ is a
probability-measure kernel that is a.e.-measurable in $y$ under $A_1(x)$ and
$(\varepsilon_2, \delta_2)$-differentially private in $x$ for every $y \in \Theta_1$, then the
adaptive composition $x \mapsto A_1(x) \gg\!\!= (y \mapsto (\mathrm{Prod.mk}\,y)_* A_2(x, y))$
is $(\varepsilon_1 + \varepsilon_2, \delta_1 + \delta_2)$-differentially private. -/
theorem IsDifferentiallyPrivate.bindProd_of_isProbabilityMeasure {Z Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {n : ℕ}
    {A₁ : (Fin n → Z) → Measure Θ₁} {A₂ : (Fin n → Z) → Θ₁ → Measure Θ₂}
    {ε₁ δ₁ ε₂ δ₂ : ℝ}
    (hP₁ : ∀ x, IsProbabilityMeasure (A₁ x))
    (hA₂m : ∀ x, AEMeasurable (A₂ x) (A₁ x))
    (hP₂ : ∀ x y, IsProbabilityMeasure (A₂ x y))
    (hA₁ : IsDifferentiallyPrivate A₁ ε₁ δ₁)
    (hA₂ : ∀ y, IsDifferentiallyPrivate (fun x ↦ A₂ x y) ε₂ δ₂) :
    IsDifferentiallyPrivate
      (fun x ↦ (A₁ x).bind fun y ↦ (A₂ x y).map (Prod.mk y))
      (ε₁ + ε₂) (δ₁ + δ₂) := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  have _ := hP₁ x
  have _ := hP₁ x'
  exact ((isDifferentiallyPrivate_iff _ _ _).mp hA₁ x x' hAdj).bindProd_of_isProbabilityMeasure
    (hA₂m x) (hA₂m x') (hP₂ x) (hP₂ x')
    (fun y ↦ (isDifferentiallyPrivate_iff _ _ _).mp (hA₂ y) x x' hAdj)

/-- Independent binary product composition for probability measures under
$(\alpha, \beta)$-approximate indistinguishability:
$P_1 \otimes P_2 \approx_{\alpha_1 + \alpha_2, \beta_1 + \beta_2} Q_1 \otimes Q_2$. -/
theorem IsApproxIndistinguishable.prod_of_isProbabilityMeasure {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {α₁ β₁ α₂ β₂ : ℝ}
    {P₁ Q₁ : Measure Θ₁} {P₂ Q₂ : Measure Θ₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    (h₁ : IsApproxIndistinguishable α₁ β₁ P₁ Q₁)
    (h₂ : IsApproxIndistinguishable α₂ β₂ P₂ Q₂) :
    IsApproxIndistinguishable (α₁ + α₂) (β₁ + β₂) (P₁.prod P₂) (Q₁.prod Q₂) := by
  rw [Measure.prod_eq_of_sfinite, Measure.prod_eq_of_sfinite]
  exact h₁.bindProd_of_isProbabilityMeasure aemeasurable_const aemeasurable_const
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ h₂)

/-- Independent binary product composition for probability-measure-valued differentially private
mechanisms: if $A$ is $(\varepsilon_1, \delta_1)$-DP and $B$ is $(\varepsilon_2, \delta_2)$-DP, then
$x \mapsto A(x) \otimes B(x)$ is $(\varepsilon_1 + \varepsilon_2, \delta_1 + \delta_2)$-DP. -/
theorem IsDifferentiallyPrivate.prod_of_isProbabilityMeasure {Z Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {n : ℕ}
    {A : (Fin n → Z) → Measure Θ₁} {B : (Fin n → Z) → Measure Θ₂} {ε₁ δ₁ ε₂ δ₂ : ℝ}
    (hP₁ : ∀ x, IsProbabilityMeasure (A x)) (hP₂ : ∀ x, IsProbabilityMeasure (B x))
    (hA : IsDifferentiallyPrivate A ε₁ δ₁) (hB : IsDifferentiallyPrivate B ε₂ δ₂) :
    IsDifferentiallyPrivate (fun x ↦ (A x).prod (B x)) (ε₁ + ε₂) (δ₁ + δ₂) := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  have _ := hP₁ x
  have _ := hP₁ x'
  have _ := hP₂ x
  have _ := hP₂ x'
  exact ((isDifferentiallyPrivate_iff _ _ _).mp hA x x' hAdj).prod_of_isProbabilityMeasure
    ((isDifferentiallyPrivate_iff _ _ _).mp hB x x' hAdj)

end BindProdComposition

/-! ### Finite product composition across `Measure.pi` -/

section PiComposition

private lemma isProbabilityMeasure_tprod {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {P : ∀ i, Measure (X i)}
    (hP : ∀ i, IsProbabilityMeasure (P i)) :
    ∀ l : List ι, IsProbabilityMeasure (Measure.tprod l P)
  | [] => by
    rw [Measure.tprod_nil]
    exact ⟨Measure.dirac_apply_of_mem (Set.mem_univ _)⟩
  | i :: l => by
    rw [Measure.tprod_cons]
    exact @Measure.prod.instIsProbabilityMeasure _ _ _ _ (P i) (Measure.tprod l P)
      (hP i) (isProbabilityMeasure_tprod hP l)

private lemma isApproxIndistinguishable_tprod_of_isProbabilityMeasure {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {P Q : ∀ i, Measure (X i)} {α β : ι → ℝ}
    (hP : ∀ i, IsProbabilityMeasure (P i)) (hQ : ∀ i, IsProbabilityMeasure (Q i))
    (h : ∀ i, IsApproxIndistinguishable (α i) (β i) (P i) (Q i)) :
    ∀ l : List ι,
      IsApproxIndistinguishable ((l.map α).sum) ((l.map β).sum)
        (Measure.tprod l P) (Measure.tprod l Q)
  | [] => by
    simp only [List.map_nil, List.sum_nil, Measure.tprod_nil]
    have _ : IsProbabilityMeasure (Measure.dirac (PUnit.unit : List.TProd X [])) :=
      ⟨Measure.dirac_apply_of_mem (Set.mem_univ _)⟩
    exact isApproxIndistinguishable_zero_zero_refl (Measure.dirac PUnit.unit)
  | i :: l => by
    simp only [List.map_cons, List.sum_cons, Measure.tprod_cons]
    have _ := hP i
    have _ := hQ i
    have _ := isProbabilityMeasure_tprod hP l
    have _ := isProbabilityMeasure_tprod hQ l
    exact (h i).prod_of_isProbabilityMeasure
      (isApproxIndistinguishable_tprod_of_isProbabilityMeasure hP hQ h l)

/-- Finite product composition of probability measures under $(\alpha_i, \beta_i)$-approximate
indistinguishability:
$\bigotimes_i P_i \approx_{\sum_i \alpha_i, \sum_i \beta_i} \bigotimes_i Q_i$. -/
theorem IsApproxIndistinguishable.pi_of_isProbabilityMeasure {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {P Q : ∀ i, Measure (X i)} {α β : ι → ℝ}
    (hP : ∀ i, IsProbabilityMeasure (P i)) (hQ : ∀ i, IsProbabilityMeasure (Q i))
    (h : ∀ i, IsApproxIndistinguishable (α i) (β i) (P i) (Q i)) :
    IsApproxIndistinguishable (∑ i, α i) (∑ i, β i) (Measure.pi P) (Measure.pi Q) := by
  classical
  have _ : ∀ i, IsFiniteMeasure (P i) := fun i ↦ by have _ := hP i; infer_instance
  have _ : ∀ i, IsFiniteMeasure (Q i) := fun i ↦ by have _ := hQ i; infer_instance
  have _ : Encodable ι := Fintype.toEncodable ι
  rw [← Measure.pi'_eq_pi P, ← Measure.pi'_eq_pi Q]
  have hsumα : ∑ i, α i = ((Encodable.sortedUniv ι).map α).sum := by
    rw [← List.sum_toFinset α (Encodable.sortedUniv_nodup ι), Encodable.sortedUniv_toFinset]
  have hsumβ : ∑ i, β i = ((Encodable.sortedUniv ι).map β).sum := by
    rw [← List.sum_toFinset β (Encodable.sortedUniv_nodup ι), Encodable.sortedUniv_toFinset]
  rw [hsumα, hsumβ, Measure.pi', Measure.pi']
  exact (isApproxIndistinguishable_tprod_of_isProbabilityMeasure hP hQ h
    (Encodable.sortedUniv ι)).map
    (MeasurableEquiv.piMeasurableEquivTProd (Encodable.sortedUniv_nodup ι)
      Encodable.mem_sortedUniv).symm.measurable

/-- Finite product composition for probability-measure-valued differentially private mechanisms:
if each $A_i$ is $(\varepsilon_i, \delta_i)$-DP, then $x \mapsto \bigotimes_i A_i(x)$ is
$(\sum_i \varepsilon_i, \sum_i \delta_i)$-DP. -/
theorem IsDifferentiallyPrivate.pi_of_isProbabilityMeasure {Z ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ℕ}
    {A : ∀ i : ι, (Fin n → Z) → Measure (X i)} {ε δ : ι → ℝ}
    (hProb : ∀ i x, IsProbabilityMeasure (A i x))
    (hDP : ∀ i, IsDifferentiallyPrivate (A i) (ε i) (δ i)) :
    IsDifferentiallyPrivate (fun x ↦ Measure.pi fun i ↦ A i x) (∑ i, ε i) (∑ i, δ i) := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  exact IsApproxIndistinguishable.pi_of_isProbabilityMeasure
    (fun i ↦ hProb i x) (fun i ↦ hProb i x')
    (fun i ↦ (isDifferentiallyPrivate_iff _ _ _).mp (hDP i) x x' hAdj)

/-- Basic sequential composition for $k$ probability-measure-valued $(\varepsilon_0, \delta_0)$-DP
mechanisms: $x \mapsto \bigotimes_{i = 0}^{k - 1} A_i(x)$ is $(k \varepsilon_0, k \delta_0)$-DP.
-/
theorem IsDifferentiallyPrivate.pi_const_of_isProbabilityMeasure {Z : Type*} {k : ℕ}
    {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] {n : ℕ}
    {A : ∀ i : Fin k, (Fin n → Z) → Measure (X i)} {ε₀ δ₀ : ℝ}
    (hProb : ∀ i x, IsProbabilityMeasure (A i x))
    (hDP : ∀ i, IsDifferentiallyPrivate (A i) ε₀ δ₀) :
    IsDifferentiallyPrivate (fun x ↦ Measure.pi fun i ↦ A i x) (k * ε₀) (k * δ₀) := by
  have h := IsDifferentiallyPrivate.pi_of_isProbabilityMeasure (ε := fun _ ↦ ε₀)
    (δ := fun _ ↦ δ₀) hProb hDP
  simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using h

end PiComposition

/-! ### Edge cases, positive witnesses, and unnormalized sharpness counterexample -/

section Witnesses

/-- Empty-index edge case: for an empty finite index type $\iota$, the product measures
$\bigotimes_{i \in \iota} P_i$ and $\bigotimes_{i \in \iota} Q_i$ are $(0, 0)$-indistinguishable.
-/
lemma isApproxIndistinguishable_pi_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (P Q : ∀ i, Measure (X i)) :
    IsApproxIndistinguishable 0 0 (Measure.pi P) (Measure.pi Q) := by
  let x₀ : ∀ i, X i := isEmptyElim
  rw [Measure.pi_of_empty P x₀, Measure.pi_of_empty Q x₀]
  exact isApproxIndistinguishable_zero_zero_refl (Measure.dirac x₀)

/-- Positive witness on `Bool`: there exist distinct probability measures $P_1 \neq Q_1$ and
$P_2 \neq Q_2$ with strict $\beta_1, \beta_2 > 0$ whose product is
$(\alpha_1 + \alpha_2, \beta_1 + \beta_2)$-indistinguishable. -/
lemma exists_isApproxIndistinguishable_prod_approx :
    ∃ (α₁ β₁ α₂ β₂ : ℝ) (P₁ Q₁ P₂ Q₂ : Measure Bool),
      0 < α₁ ∧ 0 < β₁ ∧ 0 < α₂ ∧ 0 < β₂ ∧
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure Q₁ ∧
      IsProbabilityMeasure P₂ ∧ IsProbabilityMeasure Q₂ ∧
      P₁ ≠ Q₁ ∧ P₂ ≠ Q₂ ∧
      IsApproxIndistinguishable α₁ β₁ P₁ Q₁ ∧
      IsApproxIndistinguishable α₂ β₂ P₂ Q₂ ∧
      IsApproxIndistinguishable (α₁ + α₂) (β₁ + β₂) (P₁.prod P₂) (Q₁.prod Q₂) := by
  classical
  let mix (a b : ℝ) : Measure Bool :=
    ENNReal.ofReal a • Measure.dirac true + ENNReal.ofReal b • Measure.dirac false
  have hprob {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      IsProbabilityMeasure (mix a b) := by
    refine ⟨?_⟩
    simp only [mix, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hreal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (E : Set Bool) :
      (mix a b).real E = (if true ∈ E then a else 0) + (if false ∈ E then b else 0) := by
    rw [measureReal_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' true MeasurableSet.of_discrete,
      Measure.dirac_apply' false MeasurableSet.of_discrete, smul_eq_mul, smul_eq_mul]
    by_cases h0 : true ∈ E <;> by_cases h1 : false ∈ E <;>
      simp [h0, h1, ENNReal.toReal_add, ha, hb]
  let P : Measure Bool := mix (3 / 4) (1 / 4)
  let Q : Measure Bool := mix (1 / 4) (3 / 4)
  have hP : IsProbabilityMeasure P := hprob (by norm_num) (by norm_num) (by norm_num)
  have hQ : IsProbabilityMeasure Q := hprob (by norm_num) (by norm_num) (by norm_num)
  have hne : P ≠ Q := by
    intro hEq
    have hval := congrArg (fun μ : Measure Bool ↦ μ.real {true}) hEq
    rw [hreal (by norm_num) (by norm_num) {true},
      hreal (by norm_num) (by norm_num) {true}] at hval
    simp at hval
    norm_num at hval
  have hPQ : IsApproxIndistinguishable (Real.log 2) (1 / 4) P Q := by
    rw [isApproxIndistinguishable_iff_forall]
    intro E _
    rw [approxIndistinguishableReal_iff, Real.exp_log (by norm_num),
      hreal (by norm_num) (by norm_num) E, hreal (by norm_num) (by norm_num) E]
    by_cases h0 : true ∈ E <;> by_cases h1 : false ∈ E <;>
      simp only [h0, h1, ↓reduceIte] <;> norm_num
  refine ⟨Real.log 2, 1 / 4, Real.log 2, 1 / 4, P, Q, P, Q,
    Real.log_pos (by norm_num), by norm_num, Real.log_pos (by norm_num), by norm_num,
    hP, hQ, hP, hQ, hne, hne, hPQ, hPQ, hPQ.prod_of_isProbabilityMeasure hPQ⟩

/-- Sharpness counterexample without unit-mass normalization: two pairs of finite measures
$P_1 = Q_1 = 2 \delta_{\mathrm{true}}$ and $P_2 = 2 \delta_{\mathrm{true}}, Q_2 = 0$ on `Bool`
satisfy $P_1 \approx_{0, 0} Q_1$ and $P_2 \approx_{0, 2} Q_2$, yet
$P_1 \otimes P_2 \not\approx_{0, 0 + 2} Q_1 \otimes Q_2$ since $(P_1 \otimes P_2)(\top) = 4 > 2$. -/
lemma not_isApproxIndistinguishable_prod_unnormalized :
    ∃ P₁ Q₁ P₂ Q₂ : Measure Bool,
      IsFiniteMeasure P₁ ∧ IsFiniteMeasure Q₁ ∧
      IsFiniteMeasure P₂ ∧ IsFiniteMeasure Q₂ ∧
      IsApproxIndistinguishable 0 0 P₁ Q₁ ∧
      IsApproxIndistinguishable 0 2 P₂ Q₂ ∧
      ¬ IsApproxIndistinguishable 0 (0 + 2) (P₁.prod P₂) (Q₁.prod Q₂) := by
  let P₁ : Measure Bool := (2 : ℝ≥0∞) • Measure.dirac true
  let Q₁ : Measure Bool := (2 : ℝ≥0∞) • Measure.dirac true
  let P₂ : Measure Bool := (2 : ℝ≥0∞) • Measure.dirac true
  let Q₂ : Measure Bool := 0
  have hfin₁ : IsFiniteMeasure P₁ := ⟨by simp [P₁]⟩
  have hfin₂ : IsFiniteMeasure P₂ := ⟨by simp [P₂]⟩
  have hfinQ₂ : IsFiniteMeasure Q₂ := ⟨by simp [Q₂]⟩
  refine ⟨P₁, Q₁, P₂, Q₂, hfin₁, hfin₁, hfin₂, hfinQ₂,
    isApproxIndistinguishable_zero_zero_refl P₁, ?_, ?_⟩
  · rw [isApproxIndistinguishable_iff_forall]
    intro E _
    rw [approxIndistinguishableReal_iff, Real.exp_zero, one_mul]
    have hP₂E : P₂.real E ≤ 2 := by
      calc
        P₂.real E ≤ P₂.real Set.univ := measureReal_mono (Set.subset_univ E)
        _ = 2 := by simp [P₂, measureReal_def]
    simp only [Q₂, measureReal_zero_apply]
    constructor <;> linarith [measureReal_nonneg (μ := P₂) (s := E)]
  · intro hProd
    have huniv := (hProd.approxIndistinguishableReal MeasurableSet.univ).1
    have hmass : (P₁.prod P₂).real Set.univ = 4 := by
      rw [← Set.univ_prod_univ, measureReal_prod_prod]
      simp [P₁, P₂, measureReal_def]
      norm_num
    have hzero : (Q₁.prod Q₂).real Set.univ = 0 := by
      simp [Q₂]
    rw [hmass, hzero, Real.exp_zero, mul_zero, zero_add] at huniv
    norm_num at huniv

end Witnesses

end InformationTheory
