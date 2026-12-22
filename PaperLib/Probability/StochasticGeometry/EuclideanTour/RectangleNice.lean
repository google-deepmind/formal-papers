module

public import PaperLib.Geometry.Euclidean.NoncrossingTour.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.StochasticGeometry.EuclideanTour.Serpentine
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Uniform Rectangle Measures, Unique-Nearest-Point Niceness, and Partition Mixtures

This module develops uniform Borel probability measures on non-degenerate planar axis-aligned
rectangles $R = [x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}] \subset \mathbb{R}^2$,
the unique-nearest-point niceness probability bound (`≤ 6 / n`) for $n$ i.i.d. uniform points
in $R$, and finite-partition mixture decompositions of `EuclideanSpace.unitCubeMeasure 2`:

* **Uniform rectangle probability measure** (`EuclideanGeometry.PlanarBox.uniformMeasure`):
  normalization `(ENNReal.ofReal R.area)⁻¹ • volume.restrict R`, coordinate independence
  (`EuclideanGeometry.PlanarBox.indepFun_coords_uniformMeasure`), uniform one-dimensional
  marginals (`EuclideanGeometry.PlanarBox.hasLaw_coord0_uniformMeasure`,
  `EuclideanGeometry.PlanarBox.hasLaw_coord1_uniformMeasure`), identification with
  `EuclideanSpace.unitCubeMeasure 2` on the unit square, and almost-sure general-position and
  off-grid properties under the $n$-fold product measure.
* **Unique-nearest-point niceness probability**: for $n \ge 2$ independent uniform points in $R$,
  the probability that `R.IsNice x` fails is at most $6 / n$
  (`EuclideanGeometry.PlanarBox.measureReal_not_isNice_le`), so `R.IsNice x` holds with
  probability at least $1 - 6 / n$
  (`EuclideanGeometry.PlanarBox.one_sub_six_div_le_measureReal_isNice`), yielding
  general-position nice point configurations in $R$ for every $n \ge 7$
  (`EuclideanGeometry.PlanarBox.exists_isNice_of_uniformMeasure`).
* **Finite-partition mixture decomposition**: for any finite cover of $[0, 1]^2$ by axis-aligned
  rectangles whose pairwise intersections have Lebesgue measure zero,
  `EuclideanSpace.unitCubeMeasure 2` and its $n$-fold product decompose as area-weighted convex
  combinations of rectangle product measures
  (`ProbabilityTheory.unitCubeMeasure_eq_sum_rect_uniformMeasure`,
  `ProbabilityTheory.pi_unitCubeMeasure_eq_sum_rect_uniformMeasure`,
  `ProbabilityTheory.integral_pi_unitCubeMeasure_eq_sum`), with binomial lower-tail Chernoff
  concentration on cell counts (`ProbabilityTheory.sum_rect_weight_filter_card_le_chernoff`).

## Main declarations

* `EuclideanGeometry.PlanarBox.uniformMeasure`,
  `EuclideanGeometry.PlanarBox.uniformMeasure_def`,
  `EuclideanGeometry.instIsProbabilityMeasurePlanarBoxUniformMeasure`,
  `EuclideanGeometry.PlanarBox.volume_rect`,
  `EuclideanGeometry.PlanarBox.uniformMeasure_rect`,
  `EuclideanGeometry.PlanarBox.uniformMeasure_unitSquareBox`.
* `EuclideanGeometry.PlanarBox.ae_mem_openBox`,
  `EuclideanGeometry.PlanarBox.ae_mem_rect`,
  `EuclideanGeometry.PlanarBox.ae_mem_rect_pi`,
  `EuclideanGeometry.PlanarBox.hasLaw_coord0_uniformMeasure`,
  `EuclideanGeometry.PlanarBox.hasLaw_coord1_uniformMeasure`,
  `EuclideanGeometry.PlanarBox.indepFun_coords_uniformMeasure`.
* `EuclideanGeometry.PlanarBox.ae_coord_ne_pi`,
  `EuclideanGeometry.PlanarBox.ae_injective_pi`,
  `EuclideanGeometry.PlanarBox.ae_not_collinear_pi`,
  `EuclideanGeometry.PlanarBox.ae_coord_not_mem_finset_pi`.
* `EuclideanGeometry.PlanarBox.measureReal_not_isNice_le`,
  `EuclideanGeometry.PlanarBox.one_sub_six_div_le_measureReal_isNice`,
  `EuclideanGeometry.PlanarBox.exists_isNice_of_uniformMeasure`.
* `ProbabilityTheory.sum_rect_area_eq_one`,
  `ProbabilityTheory.unitCubeMeasure_eq_sum_rect_uniformMeasure`,
  `ProbabilityTheory.pi_unitCubeMeasure_eq_sum_rect_uniformMeasure`,
  `ProbabilityTheory.integrable_pi_rect_uniformMeasure`,
  `ProbabilityTheory.integral_pi_unitCubeMeasure_eq_sum`,
  `ProbabilityTheory.sum_rect_weight_filter_card_le_chernoff`,
  `ProbabilityTheory.exists_two_rect_partition_unitCube`.

## References

* Bodo Manthey, Jesse van Rhijn, *Approximation Ineffectiveness of a Tour-Untangling Heuristic*,
  arXiv:2302.11264 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

private lemma measure_biUnion_finset_of_null_inter {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset β) {B : β → Set α}
    (hB : ∀ r, MeasurableSet (B r))
    (hdisj : ∀ r₁ ∈ s, ∀ r₂ ∈ s, r₁ ≠ r₂ → μ (B r₁ ∩ B r₂) = 0) :
    μ (⋃ r ∈ s, B r) = ∑ r ∈ s, μ (B r) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hdisj_s : ∀ r₁ ∈ s, ∀ r₂ ∈ s, r₁ ≠ r₂ → μ (B r₁ ∩ B r₂) = 0 :=
      fun r₁ hr₁ r₂ hr₂ hne ↦ hdisj r₁ (Finset.mem_insert_of_mem hr₁)
        r₂ (Finset.mem_insert_of_mem hr₂) hne
    have hmeas_s : MeasurableSet (⋃ r ∈ s, B r) :=
      Finset.measurableSet_biUnion s fun r _ ↦ hB r
    have hnull : μ (B a ∩ ⋃ r ∈ s, B r) = 0 := by
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff s.countable_toSet).mpr fun r hr ↦ ?_
      exact hdisj a (Finset.mem_insert_self a s) r (Finset.mem_insert_of_mem hr)
        (fun h ↦ ha (h ▸ hr))
    have hadd := measure_union_add_inter (B a) hmeas_s (μ := μ)
    rw [hnull, add_zero, ih hdisj_s] at hadd
    simpa [ha] using hadd

namespace EuclideanGeometry

/-! ### 1. Uniform probability measure on an axis-aligned rectangle -/

section UniformRectMeasure

private noncomputable def finTwoEuclideanEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_finTwoEuclideanEquiv :
    MeasurePreserving finTwoEuclideanEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (measurePreserving_finTwoArrow (volume : Measure ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma finTwoEuclideanEquiv_preimage_prod (A B : Set ℝ) :
    finTwoEuclideanEquiv ⁻¹' (A ×ˢ B) = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ A ∧ p 1 ∈ B} := by
  ext p
  simp [finTwoEuclideanEquiv]

private lemma volume_finTwoEuclideanEquiv_preimage_prod {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (finTwoEuclideanEquiv ⁻¹' (A ×ˢ B)) =
      volume A * volume B := by
  rw [measurePreserving_finTwoEuclideanEquiv.measure_preimage (hA.prod hB).nullMeasurableSet,
    Measure.prod_prod]

/-- The uniform Borel probability measure on an axis-aligned rectangle `R`, defined as
`(ENNReal.ofReal R.area)⁻¹ • volume.restrict R`. -/
noncomputable def PlanarBox.uniformMeasure (R : PlanarBox) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (ENNReal.ofReal R.area)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict R

/-- Definitional unfolding of `EuclideanGeometry.PlanarBox.uniformMeasure`. -/
theorem PlanarBox.uniformMeasure_def (R : PlanarBox) :
    R.uniformMeasure =
      (ENNReal.ofReal R.area)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict R :=
  rfl

/-- The two-dimensional Lebesgue measure of an axis-aligned rectangle `R` equals
`ENNReal.ofReal R.area`. -/
theorem PlanarBox.volume_rect (R : PlanarBox) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (R : Set (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal R.area := by
  have hpre : (R : Set (EuclideanSpace ℝ (Fin 2))) =
      finTwoEuclideanEquiv ⁻¹' (Set.Icc R.xMin R.xMax ×ˢ Set.Icc R.yMin R.yMax) := by
    rw [finTwoEuclideanEquiv_preimage_prod]
    ext p
    simp [PlanarBox.mem_iff]
  rw [hpre, volume_finTwoEuclideanEquiv_preimage_prod measurableSet_Icc measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (sub_nonneg.mpr R.hx.le),
    PlanarBox.area_def]

private lemma measurePreserving_finTwoEuclideanEquiv_uniformMeasure (R : PlanarBox) :
    MeasurePreserving finTwoEuclideanEquiv R.uniformMeasure
      ((TauCeti.Probability.uniformMeasure R.xMin R.xMax).prod
        (TauCeti.Probability.uniformMeasure R.yMin R.yMax)) := by
  refine ⟨finTwoEuclideanEquiv.measurable, (Measure.ext_prod fun {A B} hA hB ↦ ?_).symm⟩
  rw [MeasurableEquiv.map_apply, PlanarBox.uniformMeasure_def, smul_apply,
    smul_eq_mul, Measure.restrict_apply' R.measurableSet]
  have hinter : (finTwoEuclideanEquiv ⁻¹' (A ×ˢ B)) ∩ (R : Set (EuclideanSpace ℝ (Fin 2))) =
      finTwoEuclideanEquiv ⁻¹' ((A ∩ Set.Icc R.xMin R.xMax) ×ˢ (B ∩ Set.Icc R.yMin R.yMax)) := by
    rw [finTwoEuclideanEquiv_preimage_prod, finTwoEuclideanEquiv_preimage_prod]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe, PlanarBox.mem_iff]
    tauto
  rw [hinter, volume_finTwoEuclideanEquiv_preimage_prod (hA.inter measurableSet_Icc)
    (hB.inter measurableSet_Icc)]
  have hvolA : volume (A ∩ Set.Icc R.xMin R.xMax) = volume (A ∩ Set.Ioc R.xMin R.xMax) :=
    measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ioc_ae_eq_Icc.symm)
  have hvolB : volume (B ∩ Set.Icc R.yMin R.yMax) = volume (B ∩ Set.Ioc R.yMin R.yMax) :=
    measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ioc_ae_eq_Icc.symm)
  have hinv : (ENNReal.ofReal R.area)⁻¹ =
      (ENNReal.ofReal (R.xMax - R.xMin))⁻¹ * (ENNReal.ofReal (R.yMax - R.yMin))⁻¹ := by
    rw [PlanarBox.area_def, ENNReal.ofReal_mul (sub_nonneg.mpr R.hx.le),
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr R.hx)).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
  rw [hvolA, hvolB, hinv, mul_mul_mul_comm, ← TauCeti.Probability.uniformMeasure_apply,
    ← TauCeti.Probability.uniformMeasure_apply, Measure.prod_prod]

/-- `R.uniformMeasure` is a Borel probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasurePlanarBoxUniformMeasure (R : PlanarBox) :
    IsProbabilityMeasure R.uniformMeasure := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure R.xMin R.xMax) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure R.hx
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure R.yMin R.yMax) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure R.hy
  refine ⟨?_⟩
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) = finTwoEuclideanEquiv ⁻¹' Set.univ :=
    rfl
  rw [huniv, (measurePreserving_finTwoEuclideanEquiv_uniformMeasure R).measure_preimage
    MeasurableSet.univ.nullMeasurableSet, measure_univ]

/-- The uniform measure of `R` itself is `1`. -/
@[simp]
theorem PlanarBox.uniformMeasure_rect (R : PlanarBox) :
    R.uniformMeasure (R : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  rw [PlanarBox.uniformMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply R.measurableSet, Set.inter_self, R.volume_rect,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr R.area_pos).ne' ENNReal.ofReal_ne_top]

/-- The uniform measure on `PlanarBox.unitSquareBox` coincides with
`EuclideanSpace.unitCubeMeasure 2`. -/
theorem PlanarBox.uniformMeasure_unitSquareBox :
    PlanarBox.unitSquareBox.uniformMeasure = EuclideanSpace.unitCubeMeasure 2 := by
  have harea : PlanarBox.unitSquareBox.area = 1 := by
    rw [PlanarBox.area_def]
    change (1 - 0) * (1 - 0) = (1 : ℝ)
    norm_num
  rw [PlanarBox.uniformMeasure_def, harea, ENNReal.ofReal_one, inv_one, one_smul,
    PlanarBox.unitSquareBox_coe_eq_unitCube, EuclideanSpace.unitCubeMeasure_def]

private lemma ae_mem_Ioo_uniformMeasure {a b : ℝ} :
    ∀ᵐ t ∂TauCeti.Probability.uniformMeasure a b, t ∈ Set.Ioo a b := by
  have hne : ∀ᵐ t ∂TauCeti.Probability.uniformMeasure a b, t ≠ b := by
    rw [ae_iff]
    simp only [Classical.not_not]
    change TauCeti.Probability.uniformMeasure a b {b} = 0
    rw [TauCeti.Probability.uniformMeasure_apply]
    exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure, hne] with t ht htb
  exact ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩

/-- A point sampled from `R.uniformMeasure` lies in the open interior box
`(R.xMin, R.xMax) × (R.yMin, R.yMax)` almost surely. -/
theorem PlanarBox.ae_mem_openBox (R : PlanarBox) :
    ∀ᵐ p ∂R.uniformMeasure, p 0 ∈ Set.Ioo R.xMin R.xMax ∧ p 1 ∈ Set.Ioo R.yMin R.yMax := by
  have hmp := measurePreserving_finTwoEuclideanEquiv_uniformMeasure R
  have h0 : ∀ᵐ q ∂((TauCeti.Probability.uniformMeasure R.xMin R.xMax).prod
      (TauCeti.Probability.uniformMeasure R.yMin R.yMax)), q.1 ∈ Set.Ioo R.xMin R.xMax :=
    Measure.quasiMeasurePreserving_fst.ae ae_mem_Ioo_uniformMeasure
  have h1 : ∀ᵐ q ∂((TauCeti.Probability.uniformMeasure R.xMin R.xMax).prod
      (TauCeti.Probability.uniformMeasure R.yMin R.yMax)), q.2 ∈ Set.Ioo R.yMin R.yMax :=
    Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioo_uniformMeasure
  filter_upwards [hmp.quasiMeasurePreserving.ae (h0.and h1)] with p hp
  exact hp

/-- A point sampled from `R.uniformMeasure` belongs to `R` almost surely. -/
theorem PlanarBox.ae_mem_rect (R : PlanarBox) :
    ∀ᵐ p ∂R.uniformMeasure, p ∈ R := by
  filter_upwards [R.ae_mem_openBox] with p hp
  rw [PlanarBox.mem_iff]
  exact ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩

/-- Under the $n$-fold product of `R.uniformMeasure`, every point belongs to `R` almost surely. -/
theorem PlanarBox.ae_mem_rect_pi (R : PlanarBox) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ R.uniformMeasure), ∀ i : Fin n, x i ∈ R :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ R.uniformMeasure) i).quasiMeasurePreserving.ae
      R.ae_mem_rect

/-- Under `R.uniformMeasure`, the first coordinate `p ↦ p 0` has the uniform distribution on
`(R.xMin, R.xMax]`. -/
theorem PlanarBox.hasLaw_coord0_uniformMeasure (R : PlanarBox) :
    ProbabilityTheory.HasLaw (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
      (TauCeti.Probability.uniformMeasure R.xMin R.xMax) R.uniformMeasure := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure R.yMin R.yMax) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure R.hy
  have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
      R.uniformMeasure (TauCeti.Probability.uniformMeasure R.xMin R.xMax) :=
    measurePreserving_fst.comp (measurePreserving_finTwoEuclideanEquiv_uniformMeasure R)
  exact ⟨(EuclideanSpace.proj (0 : Fin 2)).continuous.aemeasurable, hmp.map_eq⟩

/-- Under `R.uniformMeasure`, the second coordinate `p ↦ p 1` has the uniform distribution on
`(R.yMin, R.yMax]`. -/
theorem PlanarBox.hasLaw_coord1_uniformMeasure (R : PlanarBox) :
    ProbabilityTheory.HasLaw (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1)
      (TauCeti.Probability.uniformMeasure R.yMin R.yMax) R.uniformMeasure := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure R.xMin R.xMax) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure R.hx
  have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1)
      R.uniformMeasure (TauCeti.Probability.uniformMeasure R.yMin R.yMax) :=
    measurePreserving_snd.comp (measurePreserving_finTwoEuclideanEquiv_uniformMeasure R)
  exact ⟨(EuclideanSpace.proj (1 : Fin 2)).continuous.aemeasurable, hmp.map_eq⟩

/-- Under `R.uniformMeasure`, the two coordinates `p ↦ p 0` and `p ↦ p 1` are independent
random variables. -/
theorem PlanarBox.indepFun_coords_uniformMeasure (R : PlanarBox) :
    ProbabilityTheory.IndepFun (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) R.uniformMeasure := by
  have hm0 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) R.uniformMeasure :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.aemeasurable
  have hm1 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) R.uniformMeasure :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.aemeasurable
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hm0 hm1,
    R.hasLaw_coord0_uniformMeasure.map_eq, R.hasLaw_coord1_uniformMeasure.map_eq]
  exact (measurePreserving_finTwoEuclideanEquiv_uniformMeasure R).map_eq

private lemma uniformMeasure_le_smul_volume (R : PlanarBox) :
    R.uniformMeasure ≤
      (ENNReal.ofReal R.area)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  intro s
  rw [PlanarBox.uniformMeasure_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  gcongr
  exact Measure.restrict_le_self

private lemma uniformMeasure_null_of_volume_null (R : PlanarBox)
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : (volume : Measure (EuclideanSpace ℝ (Fin 2))) S = 0) :
    R.uniformMeasure S = 0 :=
  nonpos_iff_eq_zero.mp ((uniformMeasure_le_smul_volume R S).trans_eq (by simp [hS]))

private lemma uniformMeasure_singleton (R : PlanarBox) (p : EuclideanSpace ℝ (Fin 2)) :
    R.uniformMeasure {p} = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by decide⟩ 1, fun h ↦ ?_⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v ⟨0, by decide⟩) h
    simp at h0
  exact uniformMeasure_null_of_volume_null R (measure_singleton p)

private lemma uniformMeasure_coord_eq_zero (R : PlanarBox) (c : Fin 2) (t : ℝ) :
    R.uniformMeasure {p : EuclideanSpace ℝ (Fin 2) | p c = t} = 0 := by
  refine uniformMeasure_null_of_volume_null R ?_
  fin_cases c
  · change (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {p : EuclideanSpace ℝ (Fin 2) | p 0 = t} = 0
    have hpre : finTwoEuclideanEquiv ⁻¹' (({t} : Set ℝ) ×ˢ Set.univ) =
        {p : EuclideanSpace ℝ (Fin 2) | p 0 = t} := by
      ext p; simp [finTwoEuclideanEquiv]
    rw [← hpre, volume_finTwoEuclideanEquiv_preimage_prod (measurableSet_singleton t)
      MeasurableSet.univ, Real.volume_singleton, zero_mul]
  · change (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = t} = 0
    have hpre : finTwoEuclideanEquiv ⁻¹' ((Set.univ : Set ℝ) ×ˢ ({t} : Set ℝ)) =
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = t} := by
      ext p; simp [finTwoEuclideanEquiv]
    rw [← hpre, volume_finTwoEuclideanEquiv_preimage_prod MeasurableSet.univ
      (measurableSet_singleton t), Real.volume_singleton, mul_zero]

private lemma ae_eval_ne_uniformMeasure_pi (R : PlanarBox) {ι : Type*} [Fintype ι]
    {a b : ι} (hab : a ≠ b) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι ↦ R.uniformMeasure), y a ≠ y b := by
  rw [ae_iff]
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : ι ↦ R.uniformMeasure) hab
  let diag : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := {q | q.1 = q.2}
  have hdiag : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : (fun y : ι → EuclideanSpace ℝ (Fin 2) ↦ (y a, y b)) ⁻¹' diag =
      {y : ι → EuclideanSpace ℝ (Fin 2) | ¬ y a ≠ y b} := by
    ext y; simp [diag]
  rw [← hpre, hmp.measure_preimage hdiag.nullMeasurableSet, Measure.prod_apply hdiag]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag)).2
    (ae_of_all _ fun u ↦ ?_)
  have hslice : Prod.mk u ⁻¹' diag = ({u} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext v; simp [diag, eq_comm]
  simp only [Pi.zero_apply]
  rw [hslice]
  exact uniformMeasure_singleton R u

private lemma uniformMeasure_planarCross_eq_zero (R : PlanarBox)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hne : p₁ ≠ p₂) :
    R.uniformMeasure
      {p₃ : EuclideanSpace ℝ (Fin 2) | planarCross (p₂ - p₁) (p₃ - p₁) = 0} = 0 := by
  refine uniformMeasure_null_of_volume_null R ?_
  let S : Set (ℝ × ℝ) :=
    {q | (p₂ 0 - p₁ 0) * (q.2 - p₁ 1) - (p₂ 1 - p₁ 1) * (q.1 - p₁ 0) = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  have hpre : finTwoEuclideanEquiv ⁻¹' S =
      {p₃ : EuclideanSpace ℝ (Fin 2) | planarCross (p₂ - p₁) (p₃ - p₁) = 0} := by
    ext p₃; simp [S, finTwoEuclideanEquiv, planarCross_def]
  rw [← hpre, measurePreserving_finTwoEuclideanEquiv.measure_preimage hS.nullMeasurableSet]
  have hcoord : p₂ 0 - p₁ 0 ≠ 0 ∨ p₂ 1 - p₁ 1 ≠ 0 := by
    by_contra! hboth
    apply hne
    ext c
    fin_cases c
    · exact (sub_eq_zero.mp hboth.1).symm
    · exact (sub_eq_zero.mp hboth.2).symm
  rcases hcoord with hx0 | hy0
  · rw [Measure.prod_apply hS]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)).2
      (ae_of_all _ fun u ↦ ?_)
    have hslice : Prod.mk u ⁻¹' S =
        {p₁ 1 + (p₂ 1 - p₁ 1) * (u - p₁ 0) / (p₂ 0 - p₁ 0)} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_singleton_iff]
      constructor
      · intro h
        have hmul : (p₂ 0 - p₁ 0) * (v - p₁ 1) = (p₂ 1 - p₁ 1) * (u - p₁ 0) := sub_eq_zero.mp h
        have hdiv : v - p₁ 1 = (p₂ 1 - p₁ 1) * (u - p₁ 0) / (p₂ 0 - p₁ 0) :=
          eq_div_of_mul_eq hx0 (by linarith)
        linarith
      · intro hv
        have hdiv : v - p₁ 1 = (p₂ 1 - p₁ 1) * (u - p₁ 0) / (p₂ 0 - p₁ 0) := by linarith
        rw [hdiv, mul_div_cancel₀ _ hx0, sub_self]
    simp only [Pi.zero_apply]
    rw [hslice, Real.volume_singleton]
  · rw [Measure.prod_apply_symm hS]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)).2
      (ae_of_all _ fun v ↦ ?_)
    have hslice : (·, v) ⁻¹' S =
        {p₁ 0 + (p₂ 0 - p₁ 0) * (v - p₁ 1) / (p₂ 1 - p₁ 1)} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_singleton_iff]
      constructor
      · intro h
        have hmul : (p₂ 1 - p₁ 1) * (u - p₁ 0) = (p₂ 0 - p₁ 0) * (v - p₁ 1) :=
          (sub_eq_zero.mp h).symm
        have hdiv : u - p₁ 0 = (p₂ 0 - p₁ 0) * (v - p₁ 1) / (p₂ 1 - p₁ 1) :=
          eq_div_of_mul_eq hy0 (by linarith)
        linarith
      · intro hu
        have hdiv : u - p₁ 0 = (p₂ 0 - p₁ 0) * (v - p₁ 1) / (p₂ 1 - p₁ 1) := by linarith
        rw [hdiv, mul_div_cancel₀ _ hy0, sub_self]
    simp only [Pi.zero_apply]
    rw [hslice, Real.volume_singleton]

/-- Under the $n$-fold product of `R.uniformMeasure`, any two distinct points `x i` and `x j`
almost surely have distinct `c`-th coordinates. -/
theorem PlanarBox.ae_coord_ne_pi (R : PlanarBox) {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (c : Fin 2) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ R.uniformMeasure), x i c ≠ x j c := by
  rw [ae_iff]
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ R.uniformMeasure) hij
  let bad : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := {q | q.1 c = q.2 c}
  have hbad : MeasurableSet bad :=
    measurableSet_eq_fun ((EuclideanSpace.proj c).continuous.measurable.comp measurable_fst)
      ((EuclideanSpace.proj c).continuous.measurable.comp measurable_snd)
  have hpre : (fun x : Fin n → EuclideanSpace ℝ (Fin 2) ↦ (x i, x j)) ⁻¹' bad =
      {x : Fin n → EuclideanSpace ℝ (Fin 2) | ¬ x i c ≠ x j c} := by
    ext x; simp [bad]
  rw [← hpre, hmp.measure_preimage hbad.nullMeasurableSet, Measure.prod_apply hbad]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hbad)).2
    (ae_of_all _ fun u ↦ ?_)
  have hslice : Prod.mk u ⁻¹' bad = {v : EuclideanSpace ℝ (Fin 2) | v c = u c} := by
    ext v; simp [bad, eq_comm]
  simp only [Pi.zero_apply]
  rw [hslice]
  exact uniformMeasure_coord_eq_zero R c (u c)

/-- Under the $n$-fold product of `R.uniformMeasure`, the point assignment
`x : Fin n → EuclideanSpace ℝ (Fin 2)` is almost surely injective. -/
theorem PlanarBox.ae_injective_pi (R : PlanarBox) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ R.uniformMeasure), Function.Injective x := by
  change ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ R.uniformMeasure), ∀ i j : Fin n, x i = x j → i = j
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun _ _ ↦ hij
  · filter_upwards [R.ae_coord_ne_pi hij 0] with x hx hxeq
    exact absurd (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxeq) hx

private lemma ae_planarCross_ne_zero_pi (R : PlanarBox) {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ R.uniformMeasure),
      planarCross (x j - x i) (x k - x i) ≠ 0 := by
  classical
  rw [ae_iff]
  let idxI : {r : Fin n // r ≠ k} := ⟨i, hik⟩
  let idxJ : {r : Fin n // r ≠ k} := ⟨j, hjk⟩
  let bad : Set (EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2))) :=
    {q | planarCross (q.2 idxJ - q.2 idxI) (q.1 - q.2 idxI) = 0}
  have hcoord : ∀ c : Fin 2, Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v c) := fun c ↦
    (EuclideanSpace.proj c).continuous
  have hcross_meas :
      Measurable fun q :
          EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2)) ↦
        planarCross (q.2 idxJ - q.2 idxI) (q.1 - q.2 idxI) := by
    have h0j : Measurable fun q :
        EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2)) ↦
        (q.2 idxJ - q.2 idxI) 0 :=
      (hcoord 0).measurable.comp
        ((measurable_pi_apply idxJ).comp measurable_snd |>.sub
          ((measurable_pi_apply idxI).comp measurable_snd))
    have h1j : Measurable fun q :
        EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2)) ↦
        (q.2 idxJ - q.2 idxI) 1 :=
      (hcoord 1).measurable.comp
        ((measurable_pi_apply idxJ).comp measurable_snd |>.sub
          ((measurable_pi_apply idxI).comp measurable_snd))
    have h0k : Measurable fun q :
        EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2)) ↦
        (q.1 - q.2 idxI) 0 :=
      (hcoord 0).measurable.comp
        (measurable_fst.sub ((measurable_pi_apply idxI).comp measurable_snd))
    have h1k : Measurable fun q :
        EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2)) ↦
        (q.1 - q.2 idxI) 1 :=
      (hcoord 1).measurable.comp
        (measurable_fst.sub ((measurable_pi_apply idxI).comp measurable_snd))
    simp_rw [planarCross_def]
    exact (h0j.mul h1k).sub (h1j.mul h0k)
  have hbad : MeasurableSet bad := measurableSet_eq_fun hcross_meas measurable_const
  have hpre : (MeasurableEquiv.piSplitAt k fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) ⁻¹' bad =
      {x : Fin n → EuclideanSpace ℝ (Fin 2) |
        ¬ planarCross (x j - x i) (x k - x i) ≠ 0} := by
    ext x; simp [bad, idxI, idxJ, MeasurableEquiv.piSplitAt_apply]
  have hsplit := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ R.uniformMeasure) k
  rw [← hpre, hsplit.measure_preimage hbad.nullMeasurableSet, Measure.prod_apply_symm hbad]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hbad)).2 ?_
  have hij_sub : idxI ≠ idxJ := fun h ↦ hij (congr_arg Subtype.val h)
  filter_upwards [ae_eval_ne_uniformMeasure_pi R hij_sub] with y hy
  have hslice : (·, y) ⁻¹' bad =
      {p₃ : EuclideanSpace ℝ (Fin 2) | planarCross (y idxJ - y idxI) (p₃ - y idxI) = 0} := by
    ext p₃; simp [bad]
  rw [hslice]
  exact uniformMeasure_planarCross_eq_zero R hy

/-- Under the $n$-fold product of `R.uniformMeasure`, every triple of distinct indices
`(i, j, k)` almost surely determines three non-collinear points `{x i, x j, x k}`. -/
theorem PlanarBox.ae_not_collinear_pi (R : PlanarBox) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ R.uniformMeasure),
      ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        ¬ Collinear ℝ ({x i, x j, x k} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro k
  by_cases hij : i = j
  · exact ae_of_all _ fun _ h _ _ ↦ absurd hij h
  by_cases hik : i = k
  · exact ae_of_all _ fun _ _ h _ ↦ absurd hik h
  by_cases hjk : j = k
  · exact ae_of_all _ fun _ _ _ h ↦ absurd hjk h
  filter_upwards [ae_planarCross_ne_zero_pi R hij hik hjk] with x hx _ _ _
  exact (planarCross_ne_zero_iff_not_collinear (x i) (x j) (x k)).mp hx

/-- Under the $n$-fold product of `R.uniformMeasure`, every point's coordinates almost surely
avoid any prescribed finite set `S : Finset ℝ`. -/
theorem PlanarBox.ae_coord_not_mem_finset_pi (R : PlanarBox) (n : ℕ) (S : Finset ℝ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ R.uniformMeasure),
      ∀ i : Fin n, x i 0 ∉ S ∧ x i 1 ∉ S := by
  rw [ae_all_iff]
  intro i
  have hsingle : ∀ c : Fin 2, ∀ᵐ p ∂R.uniformMeasure, p c ∉ S := fun c ↦ by
    have hall : ∀ᵐ p ∂R.uniformMeasure, ∀ t ∈ (S : Set ℝ), p c ≠ t := by
      rw [ae_ball_iff S.countable_toSet]
      intro t _
      rw [ae_iff]
      simpa using uniformMeasure_coord_eq_zero R c t
    filter_upwards [hall] with p hp hmem
    exact hp _ hmem rfl
  have hboth : ∀ᵐ p ∂R.uniformMeasure, p 0 ∉ S ∧ p 1 ∉ S := (hsingle 0).and (hsingle 1)
  exact (measurePreserving_eval (fun _ : Fin n ↦ R.uniformMeasure) i).quasiMeasurePreserving.ae
    hboth

end UniformRectMeasure

/-! ### 2. Unique-nearest-point niceness probability (`≤ 6 / n`) -/

section NicenessProbability

private noncomputable def coordSplitEquiv (n : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin 2)) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) where
  toFun x := (fun i ↦ x i 0, fun i ↦ x i 1)
  invFun p := fun i ↦ WithLp.toLp 2 ![p.1 i, p.2 i]
  left_inv x := by
    funext i
    ext c
    fin_cases c <;> simp
  right_inv p := by
    ext i <;> simp
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦
      (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦
        (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp (measurable_pi_apply i))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    refine (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun c ↦ ?_
    fin_cases c
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd

@[simp]
private lemma coordSplitEquiv_apply (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    coordSplitEquiv n x = (fun i ↦ x i 0, fun i ↦ x i 1) :=
  rfl

private lemma ext_pi_pi {n : ℕ} {μ ν : Measure ((Fin n → ℝ) × (Fin n → ℝ))} [IsFiniteMeasure μ]
    (h : ∀ s t : Fin n → Set ℝ, (∀ i, MeasurableSet (s i)) → (∀ i, MeasurableSet (t i)) →
      μ (Set.univ.pi s ×ˢ Set.univ.pi t) = ν (Set.univ.pi s ×ˢ Set.univ.pi t)) :
    μ = ν := by
  refine MeasureTheory.ext_of_generate_finite
    (Set.image2 (· ×ˢ ·)
      (Set.univ.pi '' Set.univ.pi fun _ : Fin n ↦ {s : Set ℝ | MeasurableSet s})
      (Set.univ.pi '' Set.univ.pi fun _ : Fin n ↦ {t : Set ℝ | MeasurableSet t})) ?_ ?_ ?_ ?_
  · exact (generateFrom_eq_prod generateFrom_pi generateFrom_pi
      (IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet)
      (IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet)).symm
  · exact isPiSystem_pi.prod isPiSystem_pi
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact h s t (fun i ↦ hs i (Set.mem_univ i)) (fun i ↦ ht i (Set.mem_univ i))
  · simpa using h (fun _ ↦ Set.univ) (fun _ ↦ Set.univ)
      (fun _ ↦ MeasurableSet.univ) (fun _ ↦ MeasurableSet.univ)

private lemma measurePreserving_coordSplitEquiv (R : PlanarBox) (n : ℕ) :
    MeasurePreserving (coordSplitEquiv n)
      (Measure.pi fun _ : Fin n ↦ R.uniformMeasure)
      ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure R.xMin R.xMax).prod
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure R.yMin R.yMax)) := by
  refine ⟨(coordSplitEquiv n).measurable, (ext_pi_pi fun s t hs ht ↦ ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have hpre : (coordSplitEquiv n) ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t) =
      Set.univ.pi (fun i ↦ finTwoEuclideanEquiv ⁻¹' (s i ×ˢ t i)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
      coordSplitEquiv_apply, finTwoEuclideanEquiv_preimage_prod, Set.mem_ofPred_eq, forall_and]
  rw [hpre, Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(measurePreserving_finTwoEuclideanEquiv_uniformMeasure R).measure_preimage
    ((hs i).prod (ht i)).nullMeasurableSet, Measure.prod_prod]

private def isMinIdx {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : Prop :=
  ∀ j : Fin n, u i ≤ u j

private def isMaxIdx {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : Prop :=
  ∀ j : Fin n, u j ≤ u i

private lemma measurableSet_isMinIdx {n : ℕ} (i : Fin n) :
    MeasurableSet {u : Fin n → ℝ | isMinIdx u i} := by
  have heq : {u : Fin n → ℝ | isMinIdx u i} =
      ⋂ j : Fin n, {u : Fin n → ℝ | u i ≤ u j} := by
    ext u; simp [isMinIdx]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (isClosed_le (continuous_apply i) (continuous_apply j)).measurableSet

private lemma measurableSet_isMaxIdx {n : ℕ} (i : Fin n) :
    MeasurableSet {u : Fin n → ℝ | isMaxIdx u i} := by
  have heq : {u : Fin n → ℝ | isMaxIdx u i} =
      ⋂ j : Fin n, {u : Fin n → ℝ | u j ≤ u i} := by
    ext u; simp [isMaxIdx]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (isClosed_le (continuous_apply j) (continuous_apply i)).measurableSet

private lemma uniformMeasure_singleton_zero {a b : ℝ} (t : ℝ) :
    TauCeti.Probability.uniformMeasure a b {t} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)

private lemma pi_coord_eq_zero_of_singleton_zero {n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ t : ℝ, μ {t} = 0) {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n ↦ μ) {u : Fin n → ℝ | u i = u j} = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij
  let diag : Set (ℝ × ℝ) := {q | q.1 = q.2}
  have hdiag : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : (fun u : Fin n → ℝ ↦ (u i, u j)) ⁻¹' diag = {u : Fin n → ℝ | u i = u j} := by
    ext u; simp [diag]
  rw [← hpre, hmp.measure_preimage hdiag.nullMeasurableSet, Measure.prod_apply hdiag]
  refine le_of_eq ((lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag)).2
    (ae_of_all _ fun a ↦ ?_))
  have hslice : Prod.mk a ⁻¹' diag = ({a} : Set ℝ) := by
    ext b; simp [diag, eq_comm]
  simp only [Pi.zero_apply]
  rw [hslice]
  exact hμ a

private lemma measure_pi_eq_one_div_of_perm_cover {n : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ t : ℝ, μ {t} = 0)
    (S : Fin n → Set (Fin n → ℝ))
    (hS_meas : ∀ k : Fin n, MeasurableSet (S k))
    (hS_perm : ∀ (τ : Equiv.Perm (Fin n)) (k : Fin n) (u : Fin n → ℝ),
      (fun j ↦ u (τ j)) ∈ S k ↔ u ∈ S (τ k))
    (hS_cover : (⋃ k ∈ (Finset.univ : Finset (Fin n)), S k) = Set.univ)
    (hS_disj : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → S k₁ ∩ S k₂ ⊆ {u : Fin n → ℝ | u k₁ = u k₂})
    (i : Fin n) :
    (Measure.pi fun _ : Fin n ↦ μ).real (S i) = 1 / (n : ℝ) := by
  classical
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let i₀ : Fin n := ⟨0, hn⟩
  have hsymm : ∀ k : Fin n, P (S k) = P (S i₀) := fun k ↦ by
    let τ : Equiv.Perm (Fin n) := Equiv.swap i₀ k
    let φ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ).symm
    have hmp : MeasurePreserving φ P P :=
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) τ).symm
    have hφ : ∀ u : Fin n → ℝ, φ u = fun j ↦ u (τ j) :=
      fun u ↦ funext fun j ↦ Equiv.piCongrLeft_symm_apply (fun _ : Fin n ↦ ℝ) τ u j
    have hpre : φ ⁻¹' S i₀ = S k := by
      ext u
      rw [Set.mem_preimage, hφ u, hS_perm τ i₀ u, Equiv.swap_apply_left]
    rw [← hpre, hmp.measure_preimage (hS_meas i₀).nullMeasurableSet]
  have hdisj : ∀ k₁ ∈ (Finset.univ : Finset (Fin n)), ∀ k₂ ∈ (Finset.univ : Finset (Fin n)),
      k₁ ≠ k₂ → P (S k₁ ∩ S k₂) = 0 := fun k₁ _ k₂ _ hk ↦
    measure_mono_null (hS_disj k₁ k₂ hk) (pi_coord_eq_zero_of_singleton_zero hμ hk)
  have hsum : ∑ k : Fin n, P (S k) = 1 := by
    rw [← measure_biUnion_finset_of_null_inter P Finset.univ hS_meas hdisj,
      hS_cover, measure_univ]
  have hsum_real : ∑ k : Fin n, P.real (S k) = 1 := by
    have h1 := congr_arg ENNReal.toReal hsum
    rw [ENNReal.toReal_sum (fun k _ ↦ measure_ne_top P _), ENNReal.toReal_one] at h1
    exact h1
  have hconst : ∑ k : Fin n, P.real (S k) = (n : ℝ) * P.real (S i) := by
    have heq : ∀ k : Fin n, P.real (S k) = P.real (S i) := fun k ↦ by
      simp only [measureReal_def, hsymm k, hsymm i]
    rw [Finset.sum_congr rfl fun k _ ↦ heq k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hconst] at hsum_real
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact (eq_div_iff hn_ne).mpr (by linarith)

private lemma measure_pi_isMinIdx_eq_one_div {n : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ t : ℝ, μ {t} = 0) (i : Fin n) :
    (Measure.pi fun _ : Fin n ↦ μ).real {u : Fin n → ℝ | isMinIdx u i} = 1 / (n : ℝ) := by
  refine measure_pi_eq_one_div_of_perm_cover hn hμ (fun k ↦ {u | isMinIdx u k})
    measurableSet_isMinIdx (fun τ k u ↦ ?_) ?_
    (fun k₁ k₂ _ u hu ↦ le_antisymm (hu.1 k₂) (hu.2 k₁)) i
  · exact ⟨fun h m ↦ by simpa using h (τ⁻¹ m), fun h j ↦ h (τ j)⟩
  · ext u
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ u
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    exact ⟨k, fun j ↦ hk j (Finset.mem_univ j)⟩

private lemma measure_pi_isMaxIdx_eq_one_div {n : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ t : ℝ, μ {t} = 0) (i : Fin n) :
    (Measure.pi fun _ : Fin n ↦ μ).real {u : Fin n → ℝ | isMaxIdx u i} = 1 / (n : ℝ) := by
  refine measure_pi_eq_one_div_of_perm_cover hn hμ (fun k ↦ {u | isMaxIdx u k})
    measurableSet_isMaxIdx (fun τ k u ↦ ?_) ?_
    (fun k₁ k₂ _ u hu ↦ le_antisymm (hu.2 k₁) (hu.1 k₂)) i
  · exact ⟨fun h m ↦ by simpa using h (τ⁻¹ m), fun h j ↦ h (τ j)⟩
  · ext u
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ u
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    exact ⟨k, fun j ↦ hk j (Finset.mem_univ j)⟩

private lemma min_ne_max_of_injective {n : ℕ} (hn : 2 ≤ n) {u : Fin n → ℝ}
    (hu : Function.Injective u) {i₁ i₂ : Fin n} (h₁ : isMinIdx u i₁) (h₂ : isMaxIdx u i₂) :
    i₁ ≠ i₂ := by
  intro heq
  rw [← heq] at h₂
  let p₀ : Fin n := ⟨0, by omega⟩
  let p₁ : Fin n := ⟨1, by omega⟩
  have hp01 : p₀ ≠ p₁ := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp [p₀, p₁] at hv
    omega
  by_cases h0 : p₀ = i₁
  · have hp1_ne : p₁ ≠ i₁ := fun h ↦ hp01 (h0.trans h.symm)
    have hlt : u i₁ < u p₁ := lt_of_le_of_ne (h₁ p₁) (fun h ↦ hp1_ne (hu h.symm))
    linarith [h₂ p₁]
  · have hlt : u i₁ < u p₀ := lt_of_le_of_ne (h₁ p₀) (fun h ↦ h0 (hu h.symm))
    linarith [h₂ p₀]

private lemma isNice_of_injective_coords_and_no_shared_extrema {n : ℕ} (hn : 2 ≤ n)
    {R : PlanarBox} {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hxR : ∀ i : Fin n, x i ∈ R)
    (hinj0 : Function.Injective (fun i ↦ x i 0))
    (hinj1 : Function.Injective (fun i ↦ x i 1))
    (hLB : ∀ i : Fin n, ¬ (isMinIdx (fun k ↦ x k 0) i ∧ isMinIdx (fun k ↦ x k 1) i))
    (hLT : ∀ i : Fin n, ¬ (isMinIdx (fun k ↦ x k 0) i ∧ isMaxIdx (fun k ↦ x k 1) i))
    (hRB : ∀ i : Fin n, ¬ (isMaxIdx (fun k ↦ x k 0) i ∧ isMinIdx (fun k ↦ x k 1) i))
    (hRT : ∀ i : Fin n, ¬ (isMaxIdx (fun k ↦ x k 0) i ∧ isMaxIdx (fun k ↦ x k 1) i)) :
    R.IsNice x := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨iL, _, hiL_mem⟩ := Finset.exists_min_image Finset.univ (fun k ↦ x k 0) hne
  obtain ⟨iR, _, hiR_mem⟩ := Finset.exists_max_image Finset.univ (fun k ↦ x k 0) hne
  obtain ⟨iB, _, hiB_mem⟩ := Finset.exists_min_image Finset.univ (fun k ↦ x k 1) hne
  obtain ⟨iT, _, hiT_mem⟩ := Finset.exists_max_image Finset.univ (fun k ↦ x k 1) hne
  have hiL : isMinIdx (fun k ↦ x k 0) iL := fun j ↦ hiL_mem j (Finset.mem_univ j)
  have hiR : isMaxIdx (fun k ↦ x k 0) iR := fun j ↦ hiR_mem j (Finset.mem_univ j)
  have hiB : isMinIdx (fun k ↦ x k 1) iB := fun j ↦ hiB_mem j (Finset.mem_univ j)
  have hiT : isMaxIdx (fun k ↦ x k 1) iT := fun j ↦ hiT_mem j (Finset.mem_univ j)
  have hiLR : iL ≠ iR := min_ne_max_of_injective hn hinj0 hiL hiR
  have hiBT : iB ≠ iT := min_ne_max_of_injective hn hinj1 hiB hiT
  have hiLB : iL ≠ iB := fun h ↦ hLB iL ⟨hiL, h ▸ hiB⟩
  have hiLT : iL ≠ iT := fun h ↦ hLT iL ⟨hiL, h ▸ hiT⟩
  have hiRB : iR ≠ iB := fun h ↦ hRB iR ⟨hiR, h ▸ hiB⟩
  have hiRT : iR ≠ iT := fun h ↦ hRT iR ⟨hiR, h ▸ hiT⟩
  let idx : RectEdge → Fin n
    | .left => iL
    | .right => iR
    | .bottom => iB
    | .top => iT
  have hidx_inj : Function.Injective idx := by
    intro e₁ e₂ h
    cases e₁ <;> cases e₂ <;> dsimp [idx] at h <;>
      first
      | rfl
      | exact absurd h hiLR
      | exact absurd h hiLR.symm
      | exact absurd h hiBT
      | exact absurd h hiBT.symm
      | exact absurd h hiLB
      | exact absurd h hiLB.symm
      | exact absurd h hiLT
      | exact absurd h hiLT.symm
      | exact absurd h hiRB
      | exact absurd h hiRB.symm
      | exact absurd h hiRT
      | exact absurd h hiRT.symm
  refine ⟨idx, hidx_inj, fun e j hje ↦ ?_⟩
  rw [R.infDist_edgeSet (hxR (idx e)) e, R.infDist_edgeSet (hxR j) e]
  cases e <;> dsimp [idx] at hje ⊢
  · exact sub_lt_sub_right
      (lt_of_le_of_ne (hiL j) (fun heq ↦ hje (hinj0 heq.symm))) R.xMin
  · exact sub_lt_sub_left
      (lt_of_le_of_ne (hiR j) (fun heq ↦ hje (hinj0 heq))) R.xMax
  · exact sub_lt_sub_right
      (lt_of_le_of_ne (hiB j) (fun heq ↦ hje (hinj1 heq.symm))) R.yMin
  · exact sub_lt_sub_left
      (lt_of_le_of_ne (hiT j) (fun heq ↦ hje (hinj1 heq))) R.yMax

private lemma measureReal_iUnion_pair_extrema (R : PlanarBox) {n : ℕ} (hn : 2 ≤ n)
    {S₀ S₁ : Fin n → Set (Fin n → ℝ)}
    (hS₀_meas : ∀ i, MeasurableSet (S₀ i)) (hS₁_meas : ∀ i, MeasurableSet (S₁ i))
    (hS₀_prob : ∀ i,
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure R.xMin R.xMax).real (S₀ i) =
        1 / (n : ℝ))
    (hS₁_prob : ∀ i,
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure R.yMin R.yMax).real (S₁ i) =
        1 / (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ R.uniformMeasure).real
        (⋃ i : Fin n, {x : Fin n → EuclideanSpace ℝ (Fin 2) |
          (fun k ↦ x k 0) ∈ S₀ i ∧ (fun k ↦ x k 1) ∈ S₁ i}) ≤
      1 / (n : ℝ) := by
  let P := Measure.pi fun _ : Fin n ↦ R.uniformMeasure
  let P₀ := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure R.xMin R.xMax
  let P₁ := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure R.yMin R.yMax
  have hterm : ∀ i : Fin n,
      P.real {x : Fin n → EuclideanSpace ℝ (Fin 2) |
        (fun k ↦ x k 0) ∈ S₀ i ∧ (fun k ↦ x k 1) ∈ S₁ i} =
        (1 / (n : ℝ)) * (1 / (n : ℝ)) := by
    intro i
    have hpre : (coordSplitEquiv n) ⁻¹' (S₀ i ×ˢ S₁ i) =
        {x : Fin n → EuclideanSpace ℝ (Fin 2) |
          (fun k ↦ x k 0) ∈ S₀ i ∧ (fun k ↦ x k 1) ∈ S₁ i} := by
      ext x; simp only [Set.mem_preimage, coordSplitEquiv_apply, Set.mem_prod, Set.mem_ofPred_eq]
    have hmeas : P {x | (fun k ↦ x k 0) ∈ S₀ i ∧ (fun k ↦ x k 1) ∈ S₁ i} =
        P₀ (S₀ i) * P₁ (S₁ i) := by
      rw [← hpre, (measurePreserving_coordSplitEquiv R n).measure_preimage
        ((hS₀_meas i).prod (hS₁_meas i)).nullMeasurableSet, Measure.prod_prod]
    rw [measureReal_def, hmeas, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hS₀_prob i, hS₁_prob i]
  refine (measureReal_iUnion_fintype_le _).trans_eq ?_
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

private lemma measureReal_not_injective_coord_eq_zero (R : PlanarBox) (n : ℕ) (c : Fin 2) :
    (Measure.pi fun _ : Fin n ↦ R.uniformMeasure).real
      {x : Fin n → EuclideanSpace ℝ (Fin 2) | ¬ Function.Injective (fun i ↦ x i c)} = 0 := by
  rw [measureReal_eq_zero_iff]
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ R.uniformMeasure),
      Function.Injective (fun i ↦ x i c) := by
    change ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ R.uniformMeasure),
      ∀ i j : Fin n, x i c = x j c → i = j
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ _ ↦ hij
    · filter_upwards [R.ae_coord_ne_pi hij c] with x hx hxeq
      exact absurd hxeq hx
  exact ae_iff.mp hae

/-- **Unique-nearest-point niceness failure bound**: for `n ≥ 2` independent uniform points
in an axis-aligned rectangle `R`, the probability that `R.IsNice x` fails is at most `6 / n`. -/
theorem PlanarBox.measureReal_not_isNice_le (R : PlanarBox) {n : ℕ} (hn : 2 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ R.uniformMeasure).real {x | ¬ R.IsNice x} ≤ 6 / (n : ℝ) := by
  have hn_pos : 0 < n := by omega
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure R.xMin R.xMax) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure R.hx
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure R.yMin R.yMax) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure R.hy
  let P := Measure.pi fun _ : Fin n ↦ R.uniformMeasure
  change P.real {x | ¬ R.IsNice x} ≤ 6 / (n : ℝ)
  let E_rect : Set (Fin n → EuclideanSpace ℝ (Fin 2)) := {x | ¬ ∀ i : Fin n, x i ∈ R}
  let E_inj0 : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    {x | ¬ Function.Injective (fun i ↦ x i 0)}
  let E_inj1 : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    {x | ¬ Function.Injective (fun i ↦ x i 1)}
  let E_LB : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    ⋃ i : Fin n, {x | (fun k ↦ x k 0) ∈ {u | isMinIdx u i} ∧
      (fun k ↦ x k 1) ∈ {v | isMinIdx v i}}
  let E_LT : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    ⋃ i : Fin n, {x | (fun k ↦ x k 0) ∈ {u | isMinIdx u i} ∧
      (fun k ↦ x k 1) ∈ {v | isMaxIdx v i}}
  let E_RB : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    ⋃ i : Fin n, {x | (fun k ↦ x k 0) ∈ {u | isMaxIdx u i} ∧
      (fun k ↦ x k 1) ∈ {v | isMinIdx v i}}
  let E_RT : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    ⋃ i : Fin n, {x | (fun k ↦ x k 0) ∈ {u | isMaxIdx u i} ∧
      (fun k ↦ x k 1) ∈ {v | isMaxIdx v i}}
  have hsub : {x : Fin n → EuclideanSpace ℝ (Fin 2) | ¬ R.IsNice x} ⊆
      E_rect ∪ E_inj0 ∪ E_inj1 ∪ E_LB ∪ E_LT ∪ E_RB ∪ E_RT := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    simp only [E_rect, E_inj0, E_inj1, E_LB, E_LT, E_RB, E_RT, Set.mem_ofPred_eq,
      Classical.not_not, Set.mem_iUnion, not_exists, not_and] at h1 h2 h3 h4 h5 h6 h7
    exact hx (isNice_of_injective_coords_and_no_shared_extrema hn h1 h2 h3
      (fun i hi ↦ h4 i hi.1 hi.2) (fun i hi ↦ h5 i hi.1 hi.2)
      (fun i hi ↦ h6 i hi.1 hi.2) (fun i hi ↦ h7 i hi.1 hi.2))
  have hP_rect : P.real E_rect = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp (R.ae_mem_rect_pi n)
  have hP_inj0 : P.real E_inj0 = 0 := measureReal_not_injective_coord_eq_zero R n 0
  have hP_inj1 : P.real E_inj1 = 0 := measureReal_not_injective_coord_eq_zero R n 1
  have hmin0 := fun i ↦ measure_pi_isMinIdx_eq_one_div hn_pos
    (μ := TauCeti.Probability.uniformMeasure R.xMin R.xMax) uniformMeasure_singleton_zero i
  have hmax0 := fun i ↦ measure_pi_isMaxIdx_eq_one_div hn_pos
    (μ := TauCeti.Probability.uniformMeasure R.xMin R.xMax) uniformMeasure_singleton_zero i
  have hmin1 := fun i ↦ measure_pi_isMinIdx_eq_one_div hn_pos
    (μ := TauCeti.Probability.uniformMeasure R.yMin R.yMax) uniformMeasure_singleton_zero i
  have hmax1 := fun i ↦ measure_pi_isMaxIdx_eq_one_div hn_pos
    (μ := TauCeti.Probability.uniformMeasure R.yMin R.yMax) uniformMeasure_singleton_zero i
  have hP_LB : P.real E_LB ≤ 1 / (n : ℝ) :=
    measureReal_iUnion_pair_extrema R hn measurableSet_isMinIdx measurableSet_isMinIdx hmin0 hmin1
  have hP_LT : P.real E_LT ≤ 1 / (n : ℝ) :=
    measureReal_iUnion_pair_extrema R hn measurableSet_isMinIdx measurableSet_isMaxIdx hmin0 hmax1
  have hP_RB : P.real E_RB ≤ 1 / (n : ℝ) :=
    measureReal_iUnion_pair_extrema R hn measurableSet_isMaxIdx measurableSet_isMinIdx hmax0 hmin1
  have hP_RT : P.real E_RT ≤ 1 / (n : ℝ) :=
    measureReal_iUnion_pair_extrema R hn measurableSet_isMaxIdx measurableSet_isMaxIdx hmax0 hmax1
  have hunion : P.real (E_rect ∪ E_inj0 ∪ E_inj1 ∪ E_LB ∪ E_LT ∪ E_RB ∪ E_RT) ≤
      P.real E_rect + P.real E_inj0 + P.real E_inj1 + P.real E_LB + P.real E_LT +
        P.real E_RB + P.real E_RT := by
    have u1 := measureReal_union_le (E_rect ∪ E_inj0 ∪ E_inj1 ∪ E_LB ∪ E_LT ∪ E_RB) E_RT (μ := P)
    have u2 := measureReal_union_le (E_rect ∪ E_inj0 ∪ E_inj1 ∪ E_LB ∪ E_LT) E_RB (μ := P)
    have u3 := measureReal_union_le (E_rect ∪ E_inj0 ∪ E_inj1 ∪ E_LB) E_LT (μ := P)
    have u4 := measureReal_union_le (E_rect ∪ E_inj0 ∪ E_inj1) E_LB (μ := P)
    have u5 := measureReal_union_le (E_rect ∪ E_inj0) E_inj1 (μ := P)
    have u6 := measureReal_union_le E_rect E_inj0 (μ := P)
    linarith
  have hfour : (4 : ℝ) / (n : ℝ) ≤ 6 / (n : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
  calc
    P.real {x | ¬ R.IsNice x}
        ≤ P.real (E_rect ∪ E_inj0 ∪ E_inj1 ∪ E_LB ∪ E_LT ∪ E_RB ∪ E_RT) :=
          measureReal_mono hsub
    _ ≤ P.real E_rect + P.real E_inj0 + P.real E_inj1 + P.real E_LB + P.real E_LT +
          P.real E_RB + P.real E_RT := hunion
    _ ≤ 0 + 0 + 0 + 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) := by linarith
    _ = 4 / (n : ℝ) := by ring
    _ ≤ 6 / (n : ℝ) := hfour

/-- **Unique-nearest-point niceness probability lower bound**: for `n ≥ 2` independent uniform
points in an axis-aligned rectangle `R`, the probability that `R.IsNice x` holds is at least
`1 - 6 / n`. -/
theorem PlanarBox.one_sub_six_div_le_measureReal_isNice (R : PlanarBox)
    {n : ℕ} (hn : 2 ≤ n) :
    1 - 6 / (n : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ R.uniformMeasure).real {x | R.IsNice x} := by
  let P := Measure.pi fun _ : Fin n ↦ R.uniformMeasure
  have huniv : P.real Set.univ ≤ P.real {x | R.IsNice x} + P.real {x | ¬ R.IsNice x} := by
    have hcover : (Set.univ : Set (Fin n → EuclideanSpace ℝ (Fin 2))) =
        {x | R.IsNice x} ∪ {x | ¬ R.IsNice x} := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
      exact Classical.em (R.IsNice x)
    rw [hcover]
    exact measureReal_union_le _ _
  have hprob : P.real Set.univ = 1 := by simp [P]
  have hfail := R.measureReal_not_isNice_le hn
  linarith

/-- **Non-vacuity witness**: for any axis-aligned rectangle `R` and any `n ≥ 7`, there exists an
`n`-point configuration `x` in `R` that is injective, has no three collinear points, and satisfies
`R.IsNice x`. -/
theorem PlanarBox.exists_isNice_of_uniformMeasure (R : PlanarBox)
    {n : ℕ} (hn : 7 ≤ n) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ i, x i ∈ R) ∧
      Function.Injective x ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        ¬ Collinear ℝ ({x i, x j, x k} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      R.IsNice x := by
  let P := Measure.pi fun _ : Fin n ↦ R.uniformMeasure
  let Good : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    {x | (∀ i, x i ∈ R) ∧
      Function.Injective x ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        ¬ Collinear ℝ ({x i, x j, x k} : Set (EuclideanSpace ℝ (Fin 2))))}
  have hae_good : ∀ᵐ x ∂P, x ∈ Good := by
    filter_upwards [R.ae_mem_rect_pi n, R.ae_injective_pi n, R.ae_not_collinear_pi n] with
      x hmem hinj hcol
    exact ⟨hmem, hinj, hcol⟩
  have hnull_compl : P Goodᶜ = 0 := ae_iff.mp hae_good
  have hpos : (0 : ℝ) < P.real {x | R.IsNice x} := by
    have h1 := R.one_sub_six_div_le_measureReal_isNice (by omega : 2 ≤ n)
    have hn_ge : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h6 : 6 / (n : ℝ) ≤ 6 / 7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_ge
    linarith
  have hne : ({x | R.IsNice x} ∩ Good).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hemp
    have hsub : {x : Fin n → EuclideanSpace ℝ (Fin 2) | R.IsNice x} ⊆ Goodᶜ := by
      intro x hx hxG
      have hmem : x ∈ {x | R.IsNice x} ∩ Good := ⟨hx, hxG⟩
      rw [hemp] at hmem
      exact hmem
    have hzero : P.real {x | R.IsNice x} = 0 :=
      measureReal_mono_null hsub (by rw [measureReal_def, hnull_compl, ENNReal.toReal_zero])
    linarith
  obtain ⟨x, hxNice, hxGood⟩ := hne
  exact ⟨x, hxGood.1, hxGood.2.1, hxGood.2.2, hxNice⟩

end NicenessProbability

end EuclideanGeometry

namespace ProbabilityTheory

/-! ### 3. Finite-partition mixture decomposition of `unitCubeMeasure 2` -/

section PartitionMixture

/-- **Finite-partition mixture decomposition of `EuclideanSpace.unitCubeMeasure 2`**: if
`R : Fin m → PlanarBox` covers `[0, 1]^2` with pairwise Lebesgue-null intersections, then
`EuclideanSpace.unitCubeMeasure 2` equals the area-weighted sum of `R r`'s uniform measures. -/
theorem unitCubeMeasure_eq_sum_rect_uniformMeasure {m : ℕ}
    (R : Fin m → EuclideanGeometry.PlanarBox)
    (hcover : (⋃ r : Fin m, (R r : Set (EuclideanSpace ℝ (Fin 2)))) =
      EuclideanSpace.unitCube 2)
    (hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) ((R r₁ : Set _) ∩ (R r₂ : Set _)) = 0) :
    EuclideanSpace.unitCubeMeasure 2 =
      ∑ r : Fin m, ENNReal.ofReal (R r).area • (R r).uniformMeasure := by
  have hterm : ∀ r : Fin m,
      ENNReal.ofReal (R r).area • (R r).uniformMeasure =
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (R r) := by
    intro r
    rw [EuclideanGeometry.PlanarBox.uniformMeasure_def, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (R r).area_pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  simp_rw [hterm]
  rw [← Measure.sum_fintype]
  ext A hA
  rw [EuclideanSpace.unitCubeMeasure_def, ← hcover, Measure.restrict_apply hA,
    Measure.sum_apply _ hA, tsum_fintype]
  have hinter : A ∩ (⋃ r : Fin m, (R r : Set (EuclideanSpace ℝ (Fin 2)))) =
      ⋃ r ∈ (Finset.univ : Finset (Fin m)), (A ∩ (R r : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [Set.inter_iUnion]
    simp
  rw [hinter]
  have hdisj_A : ∀ r₁ ∈ (Finset.univ : Finset (Fin m)), ∀ r₂ ∈ (Finset.univ : Finset (Fin m)),
      r₁ ≠ r₂ → (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        ((A ∩ (R r₁ : Set _)) ∩ (A ∩ (R r₂ : Set _))) = 0 := by
    intro r₁ _ r₂ _ hr
    refine measure_mono_null ?_ (hdisj r₁ r₂ hr)
    intro p hp
    exact ⟨hp.1.2, hp.2.2⟩
  rw [measure_biUnion_finset_of_null_inter volume Finset.univ
    (fun r ↦ hA.inter (R r).measurableSet) hdisj_A]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Measure.restrict_apply hA]

/-- The areas of any finite almost-disjoint cover of `[0, 1]^2` by axis-aligned rectangles sum
to `1`. -/
theorem sum_rect_area_eq_one {m : ℕ}
    (R : Fin m → EuclideanGeometry.PlanarBox)
    (hcover : (⋃ r : Fin m, (R r : Set (EuclideanSpace ℝ (Fin 2)))) =
      EuclideanSpace.unitCube 2)
    (hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) ((R r₁ : Set _) ∩ (R r₂ : Set _)) = 0) :
    ∑ r : Fin m, (R r).area = 1 := by
  have heq := congr_arg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ Set.univ)
    (unitCubeMeasure_eq_sum_rect_uniformMeasure R hcover hdisj)
  rw [measure_univ, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype] at heq
  simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ (R r).area_pos.le)] at heq
  have h1 := congr_arg ENNReal.toReal heq
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun r _ ↦ (R r).area_pos.le)] at h1
  exact h1.symm

/-- **Product-measure finite-partition mixture decomposition**: for any finite almost-disjoint
cover `R : Fin m → PlanarBox` of `[0, 1]^2` and `n : ℕ`, the $n$-fold product of
`EuclideanSpace.unitCubeMeasure 2` equals the area-product mixture over all cell assignments
`κ : Fin n → Fin m`. -/
theorem pi_unitCubeMeasure_eq_sum_rect_uniformMeasure {m n : ℕ}
    (R : Fin m → EuclideanGeometry.PlanarBox)
    (hcover : (⋃ r : Fin m, (R r : Set (EuclideanSpace ℝ (Fin 2)))) =
      EuclideanSpace.unitCube 2)
    (hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) ((R r₁ : Set _) ∩ (R r₂ : Set _)) = 0) :
    (Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2) =
      ∑ κ : Fin n → Fin m,
        (∏ j : Fin n, ENNReal.ofReal (R (κ j)).area) •
          Measure.pi fun j : Fin n ↦ (R (κ j)).uniformMeasure := by
  refine Measure.ext_pi fun s hs ↦ ?_
  rw [Measure.pi_pi, ← Measure.sum_fintype, Measure.sum_apply _ (MeasurableSet.univ_pi hs),
    tsum_fintype]
  have hfactor : ∀ j : Fin n,
      (EuclideanSpace.unitCubeMeasure 2) (s j) =
        ∑ r : Fin m, ENNReal.ofReal (R r).area * (R r).uniformMeasure (s j) := by
    intro j
    rw [unitCubeMeasure_eq_sum_rect_uniformMeasure R hcover hdisj, ← Measure.sum_fintype,
      Measure.sum_apply _ (hs j), tsum_fintype]
    simp [smul_eq_mul]
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

/-- Integrability of an observable `f` on `([0, 1]^2)^n` implies integrability with respect to
every cell-product rectangle measure `Measure.pi (fun j ↦ (R (κ j)).uniformMeasure)` in a finite
almost-disjoint rectangle partition of `[0, 1]^2`. -/
theorem integrable_pi_rect_uniformMeasure {m n : ℕ}
    (R : Fin m → EuclideanGeometry.PlanarBox)
    (hcover : (⋃ r : Fin m, (R r : Set (EuclideanSpace ℝ (Fin 2)))) =
      EuclideanSpace.unitCube 2)
    (hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) ((R r₁ : Set _) ∩ (R r₂ : Set _)) = 0)
    {f : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2))
    (κ : Fin n → Fin m) :
    Integrable f (Measure.pi fun j : Fin n ↦ (R (κ j)).uniformMeasure) := by
  rw [pi_unitCubeMeasure_eq_sum_rect_uniformMeasure R hcover hdisj] at hf
  have hκ_smul : Integrable f
      ((∏ j : Fin n, ENNReal.ofReal (R (κ j)).area) •
        Measure.pi fun j : Fin n ↦ (R (κ j)).uniformMeasure) :=
    (integrable_finsetSum_measure.mp hf) κ (Finset.mem_univ κ)
  have hw0 : (∏ j : Fin n, ENNReal.ofReal (R (κ j)).area) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ENNReal.ofReal_pos.mpr (R (κ j)).area_pos).ne'
  have hw_top : (∏ j : Fin n, ENNReal.ofReal (R (κ j)).area) ≠ ⊤ :=
    ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  exact (integrable_smul_measure hw0 hw_top).mp hκ_smul

/-- **Expectation mixture decomposition on `([0, 1]^2)^n`**: for any finite almost-disjoint cover
`R : Fin m → PlanarBox` of `[0, 1]^2` and any integrable function `f` on `([0, 1]^2)^n`,
the expectation of `f` under the i.i.d. uniform unit-square measure equals the area-weighted
mixture over all cell assignments `κ : Fin n → Fin m`. -/
theorem integral_pi_unitCubeMeasure_eq_sum {m n : ℕ}
    (R : Fin m → EuclideanGeometry.PlanarBox)
    (hcover : (⋃ r : Fin m, (R r : Set (EuclideanSpace ℝ (Fin 2)))) =
      EuclideanSpace.unitCube 2)
    (hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) ((R r₁ : Set _) ∩ (R r₂ : Set _)) = 0)
    {f : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2)) :
    ∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2) =
      ∑ κ : Fin n → Fin m, (∏ j : Fin n, (R (κ j)).area) *
        ∫ x, f x ∂(Measure.pi fun j : Fin n ↦ (R (κ j)).uniformMeasure) := by
  have hint_all : ∀ κ ∈ (Finset.univ : Finset (Fin n → Fin m)),
      Integrable f ((∏ j : Fin n, ENNReal.ofReal (R (κ j)).area) •
        Measure.pi fun j : Fin n ↦ (R (κ j)).uniformMeasure) := by
    have hf' := hf
    rw [pi_unitCubeMeasure_eq_sum_rect_uniformMeasure R hcover hdisj] at hf'
    exact integrable_finsetSum_measure.mp hf'
  rw [pi_unitCubeMeasure_eq_sum_rect_uniformMeasure R hcover hdisj,
    integral_finsetSum_measure hint_all]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul,
    ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (R (κ j)).area_pos.le),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (R (κ j)).area_pos.le)]

/-- **Binomial lower-tail Chernoff bound on partition cell-assignment weights**: for any finite
almost-disjoint cover `R : Fin m → PlanarBox` of `[0, 1]^2`, any cell `r : Fin m`, and
any `k : ℕ` with `(k : ℝ) ≤ (n : ℝ) * (R r).area`, the total mixture weight of assignments
`κ : Fin n → Fin m` visiting cell `r` at most `k` times satisfies the multiplicative lower-tail
Chernoff bound with mean `n * (R r).area`. -/
theorem sum_rect_weight_filter_card_le_chernoff {m n : ℕ}
    (R : Fin m → EuclideanGeometry.PlanarBox)
    (hcover : (⋃ r : Fin m, (R r : Set (EuclideanSpace ℝ (Fin 2)))) =
      EuclideanSpace.unitCube 2)
    (hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) ((R r₁ : Set _) ∩ (R r₂ : Set _)) = 0)
    (r : Fin m) {k : ℕ} (hk : (k : ℝ) ≤ (n : ℝ) * (R r).area) :
    ∑ κ ∈ Finset.univ.filter (fun κ : Fin n → Fin m ↦
        (Finset.univ.filter fun j ↦ κ j = r).card ≤ k),
      (∏ j : Fin n, (R (κ j)).area) ≤
      Real.exp (k : ℝ) *
        Real.exp (-((k : ℝ) ^ 2 / (2 * (n : ℝ) * (R r).area))) *
        Real.exp (-((n : ℝ) * (R r).area / 2)) := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin 2)) := (R r : Set (EuclideanSpace ℝ (Fin 2)))
  have hA : MeasurableSet A := (R r).measurableSet
  have hA_sub : A ⊆ EuclideanSpace.unitCube 2 := by
    rw [← hcover]
    exact Set.subset_iUnion (fun s : Fin m ↦ (R s : Set (EuclideanSpace ℝ (Fin 2)))) r
  have hA_meas : (EuclideanSpace.unitCubeMeasure 2) A = ENNReal.ofReal (R r).area := by
    rw [EuclideanSpace.unitCubeMeasure_def, Measure.restrict_apply hA,
      Set.inter_eq_left.mpr hA_sub, (R r).volume_rect]
  have hA_real : (EuclideanSpace.unitCubeMeasure 2).real A = (R r).area := by
    rw [measureReal_def, hA_meas, ENNReal.toReal_ofReal (R r).area_pos.le]
  let E : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    {x | (Finset.univ.filter fun j ↦ x j ∈ A).card ≤ k}
  let P_κ : (Fin n → Fin m) → Measure (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    fun κ ↦ Measure.pi fun j : Fin n ↦ (R (κ j)).uniformMeasure
  have hP_κ : ∀ κ : Fin n → Fin m,
      P_κ κ E = if (Finset.univ.filter fun j ↦ κ j = r).card ≤ k then 1 else 0 := by
    intro κ
    have hae : ∀ᵐ x ∂P_κ κ, ∀ j : Fin n, (x j ∈ A ↔ κ j = r) := by
      rw [ae_all_iff]
      intro j
      have hqmp :=
        (measurePreserving_eval (fun i : Fin n ↦ (R (κ i)).uniformMeasure) j).quasiMeasurePreserving
      refine hqmp.ae (p := fun p ↦ p ∈ A ↔ κ j = r) ?_
      by_cases hκ : κ j = r
      · filter_upwards [(R (κ j)).ae_mem_rect] with p hp
        dsimp only [A]
        rw [hκ] at hp ⊢
        exact iff_of_true (SetLike.mem_coe.mpr hp) rfl
      · have hnot : ∀ᵐ p ∂(R (κ j)).uniformMeasure, p ∉ A := by
          rw [ae_iff]
          simp only [Classical.not_not]
          change (R (κ j)).uniformMeasure A = 0
          rw [EuclideanGeometry.PlanarBox.uniformMeasure_def, smul_apply,
            smul_eq_mul, Measure.restrict_apply hA]
          have hinter0 : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
              (A ∩ (R (κ j) : Set _)) = 0 := by
            rw [Set.inter_comm]
            exact hdisj (κ j) r hκ
          rw [hinter0, mul_zero]
        filter_upwards [hnot] with p hp
        exact ⟨fun h ↦ absurd h hp, fun h ↦ absurd h hκ⟩
    have hcongr : E =ᵐ[P_κ κ] {x : Fin n → EuclideanSpace ℝ (Fin 2) |
        (Finset.univ.filter fun j ↦ κ j = r).card ≤ k} := by
      filter_upwards [hae] with x hx
      simp only [E, Set.mem_ofPred_eq]
      have hfilt : (Finset.univ.filter fun j ↦ x j ∈ A) =
          (Finset.univ.filter fun j ↦ κ j = r) := by
        ext j; simp [hx j]
      rw [hfilt]
    rw [measure_congr hcongr]
    split_ifs with hcard
    · have huniv : {x : Fin n → EuclideanSpace ℝ (Fin 2) |
          (Finset.univ.filter fun j ↦ κ j = r).card ≤ k} = Set.univ := by
        ext x; simp [hcard]
      rw [huniv, measure_univ]
    · have hemp : {x : Fin n → EuclideanSpace ℝ (Fin 2) |
          (Finset.univ.filter fun j ↦ κ j = r).card ≤ k} = ∅ := by
        ext x; simp [hcard]
      rw [hemp, measure_empty]
  have hprob_eq : (Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2).real E =
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin n → Fin m ↦
          (Finset.univ.filter fun j ↦ κ j = r).card ≤ k),
        (∏ j : Fin n, (R (κ j)).area) := by
    have henn : (Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2) E =
        ∑ κ ∈ Finset.univ.filter (fun κ : Fin n → Fin m ↦
            (Finset.univ.filter fun j ↦ κ j = r).card ≤ k),
          ∏ j : Fin n, ENNReal.ofReal (R (κ j)).area := by
      rw [pi_unitCubeMeasure_eq_sum_rect_uniformMeasure R hcover hdisj, ← Measure.sum_fintype,
        Measure.sum_apply_of_countable, tsum_fintype]
      have hsummand : ∀ κ : Fin n → Fin m,
          ((∏ j : Fin n, ENNReal.ofReal (R (κ j)).area) • P_κ κ) E =
            if (Finset.univ.filter fun j ↦ κ j = r).card ≤ k then
              ∏ j : Fin n, ENNReal.ofReal (R (κ j)).area
            else 0 := by
        intro κ
        rw [smul_apply, smul_eq_mul, hP_κ κ]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun κ _ ↦ hsummand κ, ← Finset.sum_filter]
    rw [measureReal_def, henn, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (R (κ j)).area_pos.le),
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (R (κ j)).area_pos.le)]
    · intro κ _
      exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  rw [← hprob_eq, ← hA_real]
  exact measureReal_card_filter_mem_le_exp_chernoff_nat hA (hk.trans_eq (by rw [hA_real]))

/-- **Non-vacuity witness**: there exists a two-rectangle partition of `[0, 1]^2` into
`[0, 1/2] × [0, 1]` and `[1/2, 1] × [0, 1]` satisfying the cover and Lebesgue-null intersection
hypotheses with areas `1/2` and `1/2`. -/
theorem exists_two_rect_partition_unitCube :
    ∃ R : Fin 2 → EuclideanGeometry.PlanarBox,
      (⋃ r : Fin 2, (R r : Set (EuclideanSpace ℝ (Fin 2)))) = EuclideanSpace.unitCube 2 ∧
      (∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ →
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) ((R r₁ : Set _) ∩ (R r₂ : Set _)) = 0) ∧
      (R 0).area = 1 / 2 ∧
      (R 1).area = 1 / 2 := by
  let R₀ : EuclideanGeometry.PlanarBox := ⟨0, 1 / 2, 0, 1, by norm_num, zero_lt_one⟩
  let R₁ : EuclideanGeometry.PlanarBox := ⟨1 / 2, 1, 0, 1, by norm_num, zero_lt_one⟩
  let R : Fin 2 → EuclideanGeometry.PlanarBox := ![R₀, R₁]
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Set.mem_iUnion, Fin.exists_fin_two, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff, R₀, R₁, Set.mem_Icc,
      EuclideanSpace.mem_unitCube_iff, Fin.forall_fin_two]
    constructor
    · rintro (⟨⟨h0, h1⟩, hy⟩ | ⟨⟨h0, h1⟩, hy⟩)
      · exact ⟨⟨h0, by linarith⟩, hy⟩
      · exact ⟨⟨by linarith, h1⟩, hy⟩
    · rintro ⟨⟨hx0, hx1⟩, hy⟩
      rcases le_or_gt (p 0) (1 / 2) with hle | hgt
      · exact Or.inl ⟨⟨hx0, hle⟩, hy⟩
      · exact Or.inr ⟨⟨hgt.le, hx1⟩, hy⟩
  · intro r₁ r₂ hr
    have hline : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {p : EuclideanSpace ℝ (Fin 2) | p 0 = 1 / 2} = 0 := by
      have hpre : EuclideanGeometry.finTwoEuclideanEquiv ⁻¹' (({1 / 2} : Set ℝ) ×ˢ Set.univ) =
          {p : EuclideanSpace ℝ (Fin 2) | p 0 = 1 / 2} := by
        ext p; simp [EuclideanGeometry.finTwoEuclideanEquiv]
      rw [← hpre, EuclideanGeometry.volume_finTwoEuclideanEquiv_preimage_prod
        (measurableSet_singleton _) MeasurableSet.univ, Real.volume_singleton, zero_mul]
    refine measure_mono_null (fun p hp ↦ ?_) hline
    fin_cases r₁ <;> fin_cases r₂
    · exact absurd rfl hr
    · simp only [Set.mem_inter_iff, SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff,
        R, R₀, R₁, Set.mem_Icc] at hp
      exact le_antisymm hp.1.1.2 hp.2.1.1
    · simp only [Set.mem_inter_iff, SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff,
        R, R₀, R₁, Set.mem_Icc] at hp
      exact le_antisymm hp.2.1.2 hp.1.1.1
    · exact absurd rfl hr
  · rw [EuclideanGeometry.PlanarBox.area_def]
    change (1 / 2 - 0) * (1 - 0) = (1 / 2 : ℝ)
    norm_num
  · rw [EuclideanGeometry.PlanarBox.area_def]
    change (1 - 1 / 2) * (1 - 0) = (1 / 2 : ℝ)
    norm_num

end PartitionMixture

end ProbabilityTheory
