module

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Copula.Multivariate.Calculus

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Measure.Real

/-!
# Multivariate Sklar's Theorem, Distributional Transforms, and Density Factorization

This module develops arbitrary-dimension (`d : ℕ`) cumulative distribution functions, marginal
projections, randomized probability integral transforms `realDistTransform`, Sklar's representation
and uniqueness theorems for multivariate probability measures `π : Measure (Fin d → ℝ)` and
`d`-tuples of real random variables, product-measure and bivariate (`d = 2`) identifications, and
mixed-partial copula density factorizations via iterated coordinate derivatives `iterPartial`.

## Main declarations

* `ProbabilityTheory.marginal`, `ProbabilityTheory.multivariateJointCdf`: coordinate marginal
  measures and joint cumulative distribution function on `Fin d → ℝ`.
* `ProbabilityTheory.realDistTransform`,
  `ProbabilityTheory.prod_unitUniformMeasure_realDistTransform_le`: Rüschendorf's randomized
  probability integral transform for arbitrary real probability measures and its uniform law.
* `ProbabilityTheory.sklarCopulaPi`, `ProbabilityTheory.multivariateJointCdf_eq_sklarCopulaPi`,
  `ProbabilityTheory.exists_multivariateCopula_jointCdf`: explicit multivariate Sklar copula and
  general `d`-dimensional Sklar representation theorem (for arbitrary marginals, with or without
  atoms).
* `ProbabilityTheory.dense_range_cdfUnit_pi`,
  `ProbabilityTheory.eq_sklarCopulaPi_of_multivariateJointCdf_eq`,
  `ProbabilityTheory.existsUnique_multivariateCopula_jointCdf`,
  `ProbabilityTheory.sklarCopulaPi_pi`, `ProbabilityTheory.equivBivariate_sklarCopulaPi`:
  density of atomless CDF ranges in `Fin d → unitInterval`, uniqueness of Sklar's `d`-copula for
  atomless marginals, product-measure identification, and `d = 2` reduction to `sklarCopula`.
* `ProbabilityTheory.rvJointCdf`, `ProbabilityTheory.rvSklarCopula`,
  `ProbabilityTheory.rvJointCdf_eq_rvSklarCopula`, `ProbabilityTheory.existsUnique_rvSklarCopula`:
  random-variable formulations of multivariate Sklar existence and uniqueness.
* `ProbabilityTheory.MultivariateCopula.cdf`, `ProbabilityTheory.iterPartial`,
  `ProbabilityTheory.iterPartial_multivariateJointCdf_of_copula`,
  `ProbabilityTheory.iterPartial_multivariateJointCdf_eq_sklarCopulaPi`: clamped `ℝᵈ` extension
  and iterated mixed-partial copula density factorization.
* `ProbabilityTheory.multivariateJointCdf_dirac_eq_copula_cdfUnit`: atomic non-uniqueness
  witness on `Fin d → ℝ`.

## References

* Heyang Gong, *An Information Aggregation Operator*, arXiv:2401.15867 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Marginal Measures and Joint CDFs on `Fin d → ℝ` -/

section MarginalsAndJointCdf

/-- The `i`-th one-dimensional marginal measure `π.map (fun x ↦ x i)` of a measure `π` on
`Fin d → ℝ`. -/
def marginal {d : ℕ} (π : Measure (Fin d → ℝ)) (i : Fin d) : Measure ℝ :=
  π.map (fun x : Fin d → ℝ ↦ x i)

/-- Definitional unfolding of `ProbabilityTheory.marginal`. -/
theorem marginal_def {d : ℕ} (π : Measure (Fin d → ℝ)) (i : Fin d) :
    marginal π i = π.map (fun x : Fin d → ℝ ↦ x i) := (rfl)

/-- Evaluation of `marginal π i` on a measurable set `s : Set ℝ`. -/
@[simp]
theorem marginal_apply {d : ℕ} (π : Measure (Fin d → ℝ)) (i : Fin d) {s : Set ℝ}
    (hs : MeasurableSet s) :
    marginal π i s = π ((fun x : Fin d → ℝ ↦ x i) ⁻¹' s) :=
  Measure.map_apply (measurable_pi_apply i) hs

/-- Each coordinate marginal of a probability measure on `Fin d → ℝ` is a probability measure. -/
instance instIsProbabilityMeasureMarginal {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] (i : Fin d) : IsProbabilityMeasure (marginal π i) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance

/-- The `i`-th marginal of a product probability measure `Measure.pi μ` equals `μ i`. -/
@[simp]
theorem marginal_pi {d : ℕ} (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin d) : marginal (Measure.pi μ) i = μ i :=
  (measurePreserving_eval μ i).map_eq

/-- The **multivariate cumulative distribution function**
`F_π(x) = π({z : Fin d → ℝ | ∀ i, z i ≤ x i})` of a measure `π` on `Fin d → ℝ`. -/
def multivariateJointCdf {d : ℕ} (π : Measure (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  π.real {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i}

/-- Definitional unfolding of `ProbabilityTheory.multivariateJointCdf`. -/
theorem multivariateJointCdf_def {d : ℕ} (π : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    multivariateJointCdf π x = π.real {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} := (rfl)

/-- Measurability of the multivariate lower orthant `{z : Fin d → ℝ | ∀ i, z i ≤ x i}`. -/
private lemma measurableSet_orthant {d : ℕ} (x : Fin d → ℝ) :
    MeasurableSet {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} := by
  have heq : {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} =
      ⋂ i : Fin d, (fun z : Fin d → ℝ ↦ z i) ⁻¹' Set.Iic (x i) := by
    ext z; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (measurable_pi_apply i)

/-- For a finite measure `π` on `Fin d → ℝ`, `ENNReal.ofReal (multivariateJointCdf π x)` equals
the measure of the lower orthant `{z | ∀ i, z i ≤ x i}`. -/
theorem ofReal_multivariateJointCdf {d : ℕ} (π : Measure (Fin d → ℝ)) [IsFiniteMeasure π]
    (x : Fin d → ℝ) :
    ENNReal.ofReal (multivariateJointCdf π x) = π {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} := by
  rw [multivariateJointCdf_def, ofReal_measureReal]

/-- Nonnegativity of `multivariateJointCdf`. -/
theorem multivariateJointCdf_nonneg {d : ℕ} (π : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    0 ≤ multivariateJointCdf π x :=
  measureReal_nonneg

/-- Upper bound `multivariateJointCdf π x ≤ 1` for a probability measure `π` on `Fin d → ℝ`. -/
theorem multivariateJointCdf_le_one {d : ℕ} (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    (x : Fin d → ℝ) : multivariateJointCdf π x ≤ 1 :=
  measureReal_le_one

/-- Coordinatewise monotonicity of `multivariateJointCdf`. -/
theorem multivariateJointCdf_mono {d : ℕ} (π : Measure (Fin d → ℝ)) [IsFiniteMeasure π]
    {x y : Fin d → ℝ} (hxy : x ≤ y) :
    multivariateJointCdf π x ≤ multivariateJointCdf π y :=
  measureReal_mono fun _ hz i ↦ (hz i).trans (hxy i)

/-- The multivariate joint CDF of a product probability measure `Measure.pi μ` factors as
`∏ i, cdf (μ i) (x i)`. -/
@[simp]
theorem multivariateJointCdf_pi {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (x : Fin d → ℝ) :
    multivariateJointCdf (Measure.pi μ) x = ∏ i : Fin d, cdf (μ i) (x i) := by
  have hbox : {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} = Set.univ.pi (fun i ↦ Set.Iic (x i)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_const]
  rw [multivariateJointCdf_def, measureReal_def, hbox,
    Measure.pi_pi μ (fun i ↦ Set.Iic (x i)), ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [cdf_eq_real, measureReal_def]

end MarginalsAndJointCdf

/-! ### 2. Randomized Distributional Transform for Real Probability Laws -/

section RealDistTransform

/-- **Rüschendorf's randomized probability integral transform** for an arbitrary probability
measure `μ` on `ℝ`: `realDistTransform μ y θ = μ((-∞, y)) + θ * μ({y})`. -/
def realDistTransform (μ : Measure ℝ) (y θ : ℝ) : ℝ :=
  μ.real (Set.Iio y) + θ * (cdf μ y - μ.real (Set.Iio y))

/-- Definitional unfolding of `ProbabilityTheory.realDistTransform`. -/
theorem realDistTransform_def (μ : Measure ℝ) (y θ : ℝ) :
    realDistTransform μ y θ = μ.real (Set.Iio y) + θ * (cdf μ y - μ.real (Set.Iio y)) := (rfl)

private lemma measureReal_Iio_le_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    μ.real (Set.Iio y) ≤ cdf μ y := by
  rw [cdf_eq_real]
  exact measureReal_mono Set.Iio_subset_Iic_self

private lemma cdf_sub_measureReal_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    cdf μ y - μ.real (Set.Iio y) = μ.real {y} := by
  have hsplit : Set.Iic y = Set.Iio y ∪ {y} := by
    ext z; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    exact le_iff_lt_or_eq
  have hdisj : Disjoint (Set.Iio y) {y} :=
    disjoint_left.mpr fun _ hz1 hz2 ↦ ne_of_lt hz1 hz2
  rw [cdf_eq_real, hsplit, measureReal_union hdisj (measurableSet_singleton y)]
  ring

/-- For any probability measure `μ` on `ℝ`, `y : ℝ`, and `θ ∈ [0, 1]`,
`realDistTransform μ y θ ∈ [0, 1]`. -/
theorem realDistTransform_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    realDistTransform μ y θ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [realDistTransform_def]
  have hle : μ.real (Set.Iio y) ≤ cdf μ y := measureReal_Iio_le_cdf μ y
  exact ⟨by nlinarith [measureReal_nonneg (μ := μ) (s := Set.Iio y), hθ.1],
    by nlinarith [cdf_le_one μ y, hθ.2]⟩

/-- Joint Borel measurability of `(y, θ) ↦ realDistTransform μ y θ` for any finite measure `μ`. -/
theorem measurable_realDistTransform (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × ℝ ↦ realDistTransform μ p.1 p.2) := by
  have hmono_iio : Monotone (fun y : ℝ ↦ μ.real (Set.Iio y)) :=
    fun _ _ hxy ↦ measureReal_mono (Set.Iio_subset_Iio hxy)
  have hmono_cdf : Monotone (cdf μ) := monotone_cdf μ
  have hfun : (fun p : ℝ × ℝ ↦ realDistTransform μ p.1 p.2) =
      fun p ↦ μ.real (Set.Iio p.1) + p.2 * (cdf μ p.1 - μ.real (Set.Iio p.1)) := rfl
  rw [hfun]
  exact (hmono_iio.measurable.comp measurable_fst).add
    (measurable_snd.mul ((hmono_cdf.measurable.comp measurable_fst).sub
      (hmono_iio.measurable.comp measurable_fst)))

/-- For an atomless probability measure `μ` on `ℝ`, `realDistTransform μ y θ` reduces identically
to `cdf μ y`. -/
@[simp]
theorem realDistTransform_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (y θ : ℝ) :
    realDistTransform μ y θ = cdf μ y := by
  have h0 : μ.real {y} = 0 := by simp [measureReal_def]
  have h1 : μ.real (Set.Iio y) = cdf μ y := by
    have hsub := cdf_sub_measureReal_Iio μ y
    rw [h0] at hsub
    exact (sub_eq_zero.mp hsub).symm
  rw [realDistTransform_def, h1, sub_self, mul_zero, add_zero]

private lemma measure_cdf_eq_zero_null (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ {y : ℝ | cdf μ y ≤ 0} = 0 := by
  let S : Set ℝ := {y : ℝ | cdf μ y ≤ 0}
  change μ S = 0
  by_cases hSne : ¬ S.Nonempty
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne, measure_empty]
  push Not at hSne
  have hbdd : BddAbove S := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    refine ⟨M, fun y hy ↦ le_of_not_gt fun hMy ↦ ?_⟩
    have h1 : (1 / 2 : ℝ) < cdf μ y := (hM M le_rfl).trans_le (monotone_cdf μ hMy.le)
    linarith [show cdf μ y ≤ 0 from hy]
  let b : ℝ := sSup S
  by_cases hbS : b ∈ S
  · have hsub : S ⊆ Set.Iic b := fun y hy ↦ le_csSup hbdd hy
    have hzero : μ.real S = 0 :=
      le_antisymm ((measureReal_mono hsub).trans_eq
        (by rw [← cdf_eq_real]; exact le_antisymm hbS (cdf_nonneg μ b))) measureReal_nonneg
    rw [← ofReal_measureReal, hzero, ENNReal.ofReal_zero]
  · have hsub : S ⊆ Set.Iio b := fun y hy ↦
      lt_of_le_of_ne (le_csSup hbdd hy) fun hyb ↦ hbS (hyb ▸ hy)
    have hunion : Set.Iio b = ⋃ n : ℕ, Set.Iic (b - 1 / ((n : ℝ) + 1)) := by
      ext y; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (sub_lt_self b (by positivity))⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
      exact ⟨n, by linarith⟩
    have hmono : Monotone (fun n : ℕ ↦ Set.Iic (b - 1 / ((n : ℝ) + 1))) := fun m n hmn y hy ↦ by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      exact hy.trans (by linarith)
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [← hunion] at hlim
    have hzero : ∀ n : ℕ, μ (Set.Iic (b - 1 / ((n : ℝ) + 1))) = 0 := fun n ↦ by
      obtain ⟨y, hyS, hygt⟩ :=
        exists_lt_of_lt_csSup hSne (sub_lt_self b (by positivity : 0 < 1 / ((n : ℝ) + 1)))
      have hcdf0 : cdf μ (b - 1 / ((n : ℝ) + 1)) = 0 :=
        le_antisymm ((monotone_cdf μ hygt.le).trans hyS) (cdf_nonneg μ _)
      rw [← ofReal_measureReal, ← cdf_eq_real, hcdf0, ENNReal.ofReal_zero]
    have hlim' : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 (μ (Set.Iio b))) := by
      simpa only [Function.comp_def, hzero] using hlim
    exact measure_mono_null hsub (tendsto_nhds_unique hlim' tendsto_const_nhds)

private lemma eq_of_realDistTransform_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {y θ c : ℝ} (hθ : 0 < θ) (hc : c ≤ μ.real (Set.Iio y))
    (hT : realDistTransform μ y θ ≤ c) : cdf μ y = c := by
  rw [realDistTransform_def] at hT
  have hle : μ.real (Set.Iio y) ≤ cdf μ y := measureReal_Iio_le_cdf μ y
  have hmul : θ * (cdf μ y - μ.real (Set.Iio y)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hmul with h0 | hsub
  · exact absurd h0 hθ.ne'
  · linarith

/-- **Uniformity of `realDistTransform`**: for any probability measure `μ` on `ℝ` and any
`t ∈ [0, 1]`, `(μ.prod unitUniformMeasure).real {p | realDistTransform μ p.1 p.2 ≤ t} = t`. -/
theorem prod_unitUniformMeasure_realDistTransform_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (μ.prod unitUniformMeasure).real {p : ℝ × ℝ | realDistTransform μ p.1 p.2 ≤ t} = t := by
  have haeΘ : ∀ᵐ p ∂(μ.prod unitUniformMeasure), p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_Ioo_unitUniformMeasure
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hsub : {p : ℝ × ℝ | realDistTransform μ p.1 p.2 ≤ 0} ⊆
        {p : ℝ × ℝ | p.2 ∉ Set.Ioo (0 : ℝ) 1} ∪ Prod.fst ⁻¹' {y : ℝ | cdf μ y ≤ 0} := by
      intro p hp
      by_cases hθ : p.2 ∈ Set.Ioo (0 : ℝ) 1
      · right
        exact (eq_of_realDistTransform_le μ hθ.1 measureReal_nonneg hp).le
      · exact Or.inl hθ
    have hnull1 : (μ.prod unitUniformMeasure) {p : ℝ × ℝ | p.2 ∉ Set.Ioo (0 : ℝ) 1} = 0 :=
      ae_iff.mp haeΘ
    have hnull2 : (μ.prod unitUniformMeasure) (Prod.fst ⁻¹' {y : ℝ | cdf μ y ≤ 0}) = 0 := by
      rw [← Measure.fst_apply (measurableSet_le (monotone_cdf μ).measurable measurable_const),
        Measure.fst_prod]
      exact measure_cdf_eq_zero_null μ
    have hnull : (μ.prod unitUniformMeasure) {p : ℝ × ℝ | realDistTransform μ p.1 p.2 ≤ 0} = 0 :=
      measure_mono_null hsub (measure_union_null hnull1 hnull2)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have hae : ({p : ℝ × ℝ | realDistTransform μ p.1 p.2 ≤ 1} : Set (ℝ × ℝ)) =ᵐ[
          μ.prod unitUniformMeasure] Set.univ := by
        filter_upwards [haeΘ] with p hp
        exact ⟨fun _ ↦ trivial,
          fun _ ↦ (realDistTransform_mem_Icc μ p.1 ⟨hp.1.le, hp.2.le⟩).2⟩
      rw [measureReal_congr hae, probReal_univ]
    · let q : ℝ := μ.quantile t
      have hgt_null : (μ.prod unitUniformMeasure)
          {p : ℝ × ℝ | q < p.1 ∧ realDistTransform μ p.1 p.2 ≤ t} = 0 := by
        have hsub : {p : ℝ × ℝ | q < p.1 ∧ realDistTransform μ p.1 p.2 ≤ t} ⊆
            {p : ℝ × ℝ | p.2 ∉ Set.Ioo (0 : ℝ) 1} ∪
              Prod.fst ⁻¹' (⋃ r : ℚ, {y : ℝ | (r : ℝ) < y ∧ cdf μ r = cdf μ y}) := by
          rintro ⟨y, θ⟩ ⟨hqy, hT⟩
          by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) 1
          · right
            obtain ⟨r, hqr, hry⟩ := exists_rat_btwn hqy
            have htr : t ≤ cdf μ r := (μ.quantile_le_iff ht0 ht1).mp hqr.le
            have hry_iio : cdf μ r ≤ μ.real (Set.Iio y) := by
              rw [cdf_eq_real]
              exact measureReal_mono (Set.Iic_subset_Iio.mpr hry)
            have hFy : cdf μ y = t :=
              eq_of_realDistTransform_le μ hθ.1 (htr.trans hry_iio) hT
            have hFr : cdf μ r = t :=
              le_antisymm (hry_iio.trans ((measureReal_Iio_le_cdf μ y).trans_eq hFy)) htr
            exact Set.mem_iUnion.mpr ⟨r, hry, hFr.trans hFy.symm⟩
          · exact Or.inl hθ
        have hplat : μ (⋃ r : ℚ, {y : ℝ | (r : ℝ) < y ∧ cdf μ r = cdf μ y}) = 0 :=
          measure_iUnion_null fun r ↦ Measure.measure_plateau_eq_zero
        have hmplat : MeasurableSet (⋃ r : ℚ, {y : ℝ | (r : ℝ) < y ∧ cdf μ r = cdf μ y}) :=
          MeasurableSet.iUnion fun r ↦ measurableSet_Ioi.inter
            (measurableSet_eq_fun measurable_const (monotone_cdf μ).measurable)
        refine measure_mono_null hsub (measure_union_null (ae_iff.mp haeΘ) ?_)
        rw [← Measure.fst_apply hmplat, Measure.fst_prod]
        exact hplat
      have hae_notgt : ∀ᵐ p ∂(μ.prod unitUniformMeasure),
          ¬ (q < p.1 ∧ realDistTransform μ p.1 p.2 ≤ t) :=
        ae_iff.mpr (by simpa using hgt_null)
      have hdecomp : ({p : ℝ × ℝ | realDistTransform μ p.1 p.2 ≤ t} : Set (ℝ × ℝ)) =ᵐ[
          μ.prod unitUniformMeasure]
          {p : ℝ × ℝ | p.1 < q} ∪
            {p : ℝ × ℝ | p.1 = q ∧ realDistTransform μ q p.2 ≤ t} := by
        filter_upwards [haeΘ, hae_notgt] with ⟨y, θ⟩ hθ hnotgt
        refine ⟨fun hT ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_trichotomy y q with hlt | rfl | hgt
          · exact Or.inl hlt
          · exact Or.inr ⟨rfl, hT⟩
          · exact absurd ⟨hgt, hT⟩ hnotgt
        · rcases h with hlt | ⟨rfl, hT⟩
          · have hFlt : cdf μ y < t := (μ.lt_quantile_iff ht0 ht1).mp hlt
            rw [realDistTransform_def]
            nlinarith [measureReal_Iio_le_cdf μ y, hθ.2]
          · exact hT
      have hdisj : Disjoint {p : ℝ × ℝ | p.1 < q}
          {p : ℝ × ℝ | p.1 = q ∧ realDistTransform μ q p.2 ≤ t} :=
        disjoint_left.mpr fun _ hlt ⟨heq, _⟩ ↦ ne_of_lt hlt heq
      have hmeas_eq : MeasurableSet {p : ℝ × ℝ | p.1 = q ∧ realDistTransform μ q p.2 ≤ t} :=
        (measurableSet_eq_fun measurable_fst measurable_const).inter
          (measurableSet_le ((measurable_realDistTransform μ).comp
            (measurable_const.prodMk measurable_snd)) measurable_const)
      have hfst_iio : (μ.prod unitUniformMeasure).real {p : ℝ × ℝ | p.1 < q} =
          μ.real (Set.Iio q) := by
        have hpre : {p : ℝ × ℝ | p.1 < q} = Prod.fst ⁻¹' Set.Iio q := rfl
        rw [hpre, ← map_measureReal_apply measurable_fst measurableSet_Iio]
        simp
      rw [measureReal_congr hdecomp, measureReal_union hdisj hmeas_eq, hfst_iio]
      have hLq : μ.real (Set.Iio q) ≤ t := μ.measureReal_Iio_quantile_le ht0
      have htFq : t ≤ cdf μ q := μ.le_cdf_quantile ht1
      have hsub_eq : cdf μ q - μ.real (Set.Iio q) = μ.real {q} :=
        cdf_sub_measureReal_Iio μ q
      have hatom : (μ.prod unitUniformMeasure).real
          {p : ℝ × ℝ | p.1 = q ∧ realDistTransform μ q p.2 ≤ t} = t - μ.real (Set.Iio q) := by
        rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := {q})) with ha0 | hapos
        · have hzero : (μ.prod unitUniformMeasure) {p : ℝ × ℝ | p.1 = q} = 0 := by
            have hpre : {p : ℝ × ℝ | p.1 = q} = Prod.fst ⁻¹' {q} := rfl
            rw [hpre, ← Measure.fst_apply (measurableSet_singleton q), Measure.fst_prod,
              ← ofReal_measureReal, ← ha0, ENNReal.ofReal_zero]
          have hsub : {p : ℝ × ℝ | p.1 = q ∧ realDistTransform μ q p.2 ≤ t} ⊆
              {p : ℝ × ℝ | p.1 = q} := fun _ hp' ↦ hp'.1
          have hle0 : (μ.prod unitUniformMeasure).real
              {p : ℝ × ℝ | p.1 = q ∧ realDistTransform μ q p.2 ≤ t} = 0 := by
            rw [measureReal_def, measure_mono_null hsub hzero, ENNReal.toReal_zero]
          linarith
        · let r : ℝ := (t - μ.real (Set.Iio q)) / μ.real {q}
          have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (sub_nonneg.mpr hLq) hapos.le,
              (div_le_one hapos).mpr (by linarith)⟩
          have hset_eq : {p : ℝ × ℝ | p.1 = q ∧ realDistTransform μ q p.2 ≤ t} =
              ({q} : Set ℝ) ×ˢ Set.Iic r := by
            ext ⟨y, θ⟩
            simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iic,
              and_congr_right_iff]
            rintro rfl
            rw [realDistTransform_def, hsub_eq, le_div_iff₀ hapos]
            constructor <;> intro h <;> linarith
          rw [hset_eq, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
            ← measureReal_def, ← measureReal_def,
            measureReal_Iic_unitUniformMeasure_of_mem_Icc hr_mem]
          exact mul_div_cancel₀ _ hapos.ne'
      linarith

end RealDistTransform

/-! ### 3. General Multivariate Sklar Existence, Uniqueness, and Specializations -/

section MultivariateSklar

private abbrev unifPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ unitUniformMeasure)

private def coordTransform {d : ℕ} (π : Measure (Fin d → ℝ)) (i : Fin d)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  realDistTransform (marginal π i) (p.1 i) (p.2 i)

private lemma measurable_coordTransform {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsFiniteMeasure π] (i : Fin d) : Measurable (coordTransform π i) := by
  have : IsFiniteMeasure (marginal π i) :=
    (Measure.isFiniteMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  have hcomp : coordTransform π i =
      (fun p : ℝ × ℝ ↦ realDistTransform (marginal π i) p.1 p.2) ∘
        fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (p.1 i, p.2 i) := rfl
  rw [hcomp]
  exact (measurable_realDistTransform (marginal π i)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

private lemma map_projPair_prod_unifPi {d : ℕ} (π : Measure (Fin d → ℝ)) (i : Fin d) :
    (π.prod (unifPi d)).map (Prod.map (fun z : Fin d → ℝ ↦ z i) (fun θ : Fin d → ℝ ↦ θ i)) =
      (marginal π i).prod unitUniformMeasure := by
  have hmp := Measure.map_prod_map π (unifPi d) (measurable_pi_apply i) (measurable_pi_apply i)
  rw [← hmp, ← marginal_def, unifPi,
    (measurePreserving_eval (fun _ : Fin d ↦ unitUniformMeasure) i).map_eq]

private lemma prod_unifPi_coordTransform_le {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] (i : Fin d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (π.prod (unifPi d)).real {p : (Fin d → ℝ) × (Fin d → ℝ) | coordTransform π i p ≤ t} = t := by
  let φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ × ℝ :=
    Prod.map (fun z : Fin d → ℝ ↦ z i) (fun θ : Fin d → ℝ ↦ θ i)
  have hφ : Measurable φ :=
    (measurable_pi_apply i).prodMap (measurable_pi_apply i)
  have hpre : {p | coordTransform π i p ≤ t} =
      φ ⁻¹' {q : ℝ × ℝ | realDistTransform (marginal π i) q.1 q.2 ≤ t} := rfl
  have hmeas : MeasurableSet {q : ℝ × ℝ | realDistTransform (marginal π i) q.1 q.2 ≤ t} :=
    measurableSet_le (measurable_realDistTransform (marginal π i)) measurable_const
  rw [hpre, ← map_measureReal_apply hφ hmeas, map_projPair_prod_unifPi π i,
    prod_unitUniformMeasure_realDistTransform_le (marginal π i) ht]

private lemma ae_mem_Ioo_unifPi {d : ℕ} :
    ∀ᵐ θ ∂(unifPi d), ∀ i : Fin d, θ i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  refine (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioo).mp ?_
  have hmap : (unifPi d).map (fun θ : Fin d → ℝ ↦ θ i) = unitUniformMeasure :=
    (measurePreserving_eval (fun _ : Fin d ↦ unitUniformMeasure) i).map_eq
  rw [hmap]
  exact ae_mem_Ioo_unitUniformMeasure

private lemma ae_mem_Ioo_prod_unifPi {d : ℕ} (π : Measure (Fin d → ℝ)) :
    ∀ᵐ p ∂(π.prod (unifPi d)), ∀ i : Fin d, p.2 i ∈ Set.Ioo (0 : ℝ) 1 :=
  QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_Ioo_unifPi

/-- **Multivariate Sklar copula** extracted from an arbitrary Borel probability measure `π` on
`Fin d → ℝ` (with or without atoms) via Rüschendorf's coordinatewise randomized distributional
transform. When all marginals of `π` are atomless, `sklarCopulaPi π u` simplifies directly to
`π.real {z : Fin d → ℝ | ∀ i, cdf (marginal π i) (z i) ≤ u i}`. -/
def sklarCopulaPi {d : ℕ} (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π] :
    MultivariateCopula d where
  toFun u := (π.prod (unifPi d)).real
    {p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i : Fin d, coordTransform π i p ≤ u i}
  grounded' := by
    rintro u ⟨i, hi⟩
    refine le_antisymm ?_ measureReal_nonneg
    calc (π.prod (unifPi d)).real {p | ∀ j : Fin d, coordTransform π j p ≤ u j}
        ≤ (π.prod (unifPi d)).real {p | coordTransform π i p ≤ (0 : ℝ)} :=
          measureReal_mono fun _ hp ↦ (hp i).trans_eq (by simp [hi])
      _ = 0 := prod_unifPi_coordTransform_le π i ⟨le_rfl, zero_le_one⟩
  uniform_margin' i t := by
    have hae : ({p : (Fin d → ℝ) × (Fin d → ℝ) |
        ∀ j : Fin d, coordTransform π j p ≤ Function.update (1 : Fin d → unitInterval) i t j} :
        Set ((Fin d → ℝ) × (Fin d → ℝ))) =ᵐ[π.prod (unifPi d)]
        {p | coordTransform π i p ≤ t} := by
      filter_upwards [ae_mem_Ioo_prod_unifPi π] with p hp
      refine ⟨fun h ↦ by simpa using h i, fun hi j ↦ ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · simpa using hi
      · simp only [Function.update_of_ne hji, Pi.one_apply, Set.Icc.coe_one]
        exact (realDistTransform_mem_Icc (marginal π j) (p.1 j)
          ⟨(hp j).1.le, (hp j).2.le⟩).2
    rw [measureReal_congr hae,
      prod_unifPi_coordTransform_le π i ⟨unitInterval.nonneg t, unitInterval.le_one t⟩]
  hyperrectVol_nonneg' a b hab := by
    rw [hyperrectVol_measureReal_sublevel (π.prod (unifPi d)) (coordTransform π)
      (measurable_coordTransform π) hab]
    exact measureReal_nonneg

private lemma sklarCopulaPi_apply_eq_prod {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] (u : Fin d → unitInterval) :
    sklarCopulaPi π u = (π.prod (unifPi d)).real
      {p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i : Fin d, coordTransform π i p ≤ u i} := by
  rw [← MultivariateCopula.toFun_eq_coe]; rfl

/-- Pointwise evaluation of `ProbabilityTheory.sklarCopulaPi` when all one-dimensional marginals
`marginal π i` are atomless (`[NullSingletonClass (marginal π i)]`). -/
@[simp, grind =]
theorem sklarCopulaPi_apply {d : ℕ} (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ i, NullSingletonClass (marginal π i)] (u : Fin d → unitInterval) :
    sklarCopulaPi π u =
      π.real {z : Fin d → ℝ | ∀ i : Fin d, cdf (marginal π i) (z i) ≤ u i} := by
  rw [sklarCopulaPi_apply_eq_prod]
  have hset : {p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i : Fin d, coordTransform π i p ≤ u i} =
      Prod.fst ⁻¹' {z : Fin d → ℝ | ∀ i : Fin d, cdf (marginal π i) (z i) ≤ u i} := by
    ext ⟨z, θ⟩
    simp only [Set.mem_ofPred_eq, coordTransform, realDistTransform_of_nullSingletonClass,
      Set.mem_preimage]
  have hmeas : MeasurableSet {z : Fin d → ℝ | ∀ i : Fin d, cdf (marginal π i) (z i) ≤ u i} := by
    have heq : {z : Fin d → ℝ | ∀ i : Fin d, cdf (marginal π i) (z i) ≤ u i} =
        ⋂ i : Fin d, (fun z : Fin d → ℝ ↦ z i) ⁻¹' {x : ℝ | cdf (marginal π i) x ≤ u i} := by
      ext z; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_le (monotone_cdf (marginal π i)).measurable measurable_const).preimage
        (measurable_pi_apply i)
  rw [hset, ← map_measureReal_apply measurable_fst hmeas]
  simp

/-- **Multivariate Sklar's existence theorem**: for every dimension `d : ℕ` and every Borel
probability measure `π` on `Fin d → ℝ` (with arbitrary marginals, including atomic or discontinuous
marginals), `multivariateJointCdf π x = sklarCopulaPi π (fun i ↦ cdfUnit (marginal π i) (x i))`
for all `x : Fin d → ℝ`. -/
theorem multivariateJointCdf_eq_sklarCopulaPi {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] (x : Fin d → ℝ) :
    multivariateJointCdf π x = sklarCopulaPi π (fun i ↦ cdfUnit (marginal π i) (x i)) := by
  rw [multivariateJointCdf_def, sklarCopulaPi_apply_eq_prod]
  simp only [coe_cdfUnit]
  let Bad (i : Fin d) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
    Prod.fst ⁻¹' ((fun z : Fin d → ℝ ↦ z i) ⁻¹'
      {y : ℝ | x i < y ∧ cdf (marginal π i) (x i) = cdf (marginal π i) y})
  have hbad_null : (π.prod (unifPi d)) (⋃ i : Fin d, Bad i) = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    have hm_base : MeasurableSet
        {y : ℝ | x i < y ∧ cdf (marginal π i) (x i) = cdf (marginal π i) y} :=
      measurableSet_Ioi.inter
        (measurableSet_eq_fun measurable_const (monotone_cdf (marginal π i)).measurable)
    have hm : MeasurableSet ((fun z : Fin d → ℝ ↦ z i) ⁻¹'
        {y : ℝ | x i < y ∧ cdf (marginal π i) (x i) = cdf (marginal π i) y}) :=
      hm_base.preimage (measurable_pi_apply i)
    rw [show Bad i = Prod.fst ⁻¹' _ from rfl, ← Measure.fst_apply hm, Measure.fst_prod,
      ← Measure.map_apply (measurable_pi_apply i) hm_base, ← marginal_def]
    exact Measure.measure_plateau_eq_zero
  have hae_good : ∀ᵐ p ∂(π.prod (unifPi d)),
      (∀ i : Fin d, p.2 i ∈ Set.Ioo (0 : ℝ) 1) ∧ p ∉ ⋃ i : Fin d, Bad i :=
    (ae_mem_Ioo_prod_unifPi π).and (compl_mem_ae_iff.mpr hbad_null)
  have hae_eq : (Prod.fst ⁻¹' {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} :
      Set ((Fin d → ℝ) × (Fin d → ℝ))) =ᵐ[π.prod (unifPi d)]
      {p : (Fin d → ℝ) × (Fin d → ℝ) |
        ∀ i : Fin d, coordTransform π i p ≤ cdf (marginal π i) (x i)} := by
    filter_upwards [hae_good] with ⟨z, θ⟩ ⟨hθ, hnotbad⟩
    refine ⟨fun hz i ↦ ?_, fun hT i ↦ ?_⟩
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz
      change realDistTransform (marginal π i) (z i) (θ i) ≤ cdf (marginal π i) (x i)
      rw [realDistTransform_def]
      have hle : (marginal π i).real (Set.Iio (z i)) ≤ cdf (marginal π i) (z i) :=
        measureReal_Iio_le_cdf (marginal π i) (z i)
      have hnonneg : 0 ≤ (marginal π i).real (Set.Iio (z i)) := measureReal_nonneg
      have hcdf_mono : cdf (marginal π i) (z i) ≤ cdf (marginal π i) (x i) :=
        monotone_cdf (marginal π i) (hz i)
      have hθ1 : θ i ≤ 1 := (hθ i).2.le
      nlinarith
    · by_contra hnot
      push Not at hnot
      have hle_iio : cdf (marginal π i) (x i) ≤ (marginal π i).real (Set.Iio (z i)) := by
        rw [cdf_eq_real]
        exact measureReal_mono (Set.Iic_subset_Iio.mpr hnot)
      have hFz : cdf (marginal π i) (z i) = cdf (marginal π i) (x i) :=
        eq_of_realDistTransform_le (marginal π i) (hθ i).1 hle_iio (hT i)
      exact hnotbad (Set.mem_iUnion.mpr ⟨i, hnot, hFz.symm⟩)
  have hfst : π.real {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} =
      (π.prod (unifPi d)).real (Prod.fst ⁻¹' {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i}) := by
    conv_lhs => rw [← Measure.fst_prod (μ := π) (ν := unifPi d)]
    rw [Measure.fst, map_measureReal_apply measurable_fst (measurableSet_orthant x)]
  rw [hfst, measureReal_congr hae_eq]

/-- Existence form of multivariate Sklar's theorem: for every dimension `d : ℕ` and every
probability measure `π` on `Fin d → ℝ`, there exists `C : MultivariateCopula d` such that
`multivariateJointCdf π x = C (fun i ↦ cdfUnit (marginal π i) (x i))` for all `x : Fin d → ℝ`. -/
theorem exists_multivariateCopula_jointCdf {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] :
    ∃ C : MultivariateCopula d, ∀ x : Fin d → ℝ,
      multivariateJointCdf π x = C (fun i ↦ cdfUnit (marginal π i) (x i)) :=
  ⟨sklarCopulaPi π, multivariateJointCdf_eq_sklarCopulaPi π⟩

/-- For any family `μ : Fin d → Measure ℝ` of atomless Borel probability measures on `ℝ`, the range
of `x ↦ (fun i ↦ cdfUnit (μ i) (x i))` is dense in `Fin d → unitInterval`. -/
theorem dense_range_cdfUnit_pi {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    Dense (Set.range fun x : Fin d → ℝ ↦ fun i : Fin d ↦ cdfUnit (μ i) (x i)) := by
  have hcomp : (fun x : Fin d → ℝ ↦ fun i : Fin d ↦ cdfUnit (μ i) (x i)) =
      Pi.map (fun i x ↦ cdfUnit (μ i) x) := rfl
  rw [hcomp, Set.range_piMap]
  exact dense_pi (Set.univ : Set (Fin d)) fun i _ ↦ dense_range_cdfUnit (μ i)

/-- **Uniqueness of Sklar's multivariate copula**: any `d`-copula `C` representing
`multivariateJointCdf π` at the marginal CDFs of an atomless-marginal probability measure `π` on
`Fin d → ℝ` equals `sklarCopulaPi π`. -/
theorem eq_sklarCopulaPi_of_multivariateJointCdf_eq {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i, NullSingletonClass (marginal π i)]
    {C : MultivariateCopula d}
    (hC : ∀ x : Fin d → ℝ, multivariateJointCdf π x = C (fun i ↦ cdfUnit (marginal π i) (x i))) :
    C = sklarCopulaPi π := by
  have hfun : (C : (Fin d → unitInterval) → ℝ) = sklarCopulaPi π := by
    refine Continuous.ext_on (dense_range_cdfUnit_pi (marginal π))
      C.continuous (sklarCopulaPi π).continuous ?_
    rintro _ ⟨x, rfl⟩
    rw [← hC x, multivariateJointCdf_eq_sklarCopulaPi]
  ext u
  exact congrFun hfun u

/-- **Multivariate Sklar's representation and uniqueness theorem**: for every dimension `d : ℕ` and
every probability measure `π` on `Fin d → ℝ` with atomless marginals `marginal π i`, there exists a
unique `d`-copula `C : MultivariateCopula d` such that
`multivariateJointCdf π x = C (fun i ↦ cdfUnit (marginal π i) (x i))` for all `x : Fin d → ℝ`. -/
theorem existsUnique_multivariateCopula_jointCdf {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i, NullSingletonClass (marginal π i)] :
    ∃! C : MultivariateCopula d, ∀ x : Fin d → ℝ,
      multivariateJointCdf π x = C (fun i ↦ cdfUnit (marginal π i) (x i)) :=
  ⟨sklarCopulaPi π, multivariateJointCdf_eq_sklarCopulaPi π,
    fun _ hC ↦ eq_sklarCopulaPi_of_multivariateJointCdf_eq π hC⟩

/-- Sklar's `d`-copula of a product probability measure `Measure.pi μ` with atomless marginals is
`MultivariateCopula.indep d`. -/
@[simp]
theorem sklarCopulaPi_pi {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    @sklarCopulaPi d (Measure.pi μ) inferInstance = MultivariateCopula.indep d := by
  have hnull : ∀ i, NullSingletonClass (marginal (Measure.pi μ) i) := fun i ↦ by
    rw [marginal_pi]; infer_instance
  refine (@eq_sklarCopulaPi_of_multivariateJointCdf_eq d (Measure.pi μ) inferInstance hnull
    (MultivariateCopula.indep d) fun x ↦ ?_).symm
  rw [multivariateJointCdf_pi, MultivariateCopula.indep_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coe_cdfUnit, marginal_pi]

/-- In dimension `d = 2`, pushing `π : Measure (Fin 2 → ℝ)` forward along `x ↦ (x 0, x 1)`
identifies `equivBivariate (sklarCopulaPi π)` with the bivariate `sklarCopula`. -/
theorem equivBivariate_sklarCopulaPi (π : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure π]
    [∀ i, NullSingletonClass (marginal π i)] :
    let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
      { toFun x := (x 0, x 1)
        invFun p := ![p.1, p.2]
        left_inv x := by ext i; fin_cases i <;> rfl
        right_inv p := by ext <;> rfl
        measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
        measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
          fin_cases i
          · exact measurable_fst
          · exact measurable_snd }
    have hfst : (π.map e).fst = marginal π 0 := by
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable, marginal_def]; rfl
    have hsnd : (π.map e).snd = marginal π 1 := by
      rw [Measure.snd, Measure.map_map measurable_snd e.measurable, marginal_def]; rfl
    have hnull0 : NullSingletonClass (π.map e).fst := by rw [hfst]; infer_instance
    have hnull1 : NullSingletonClass (π.map e).snd := by rw [hsnd]; infer_instance
    MultivariateCopula.equivBivariate (sklarCopulaPi π) = sklarCopula (π.map e) := by
  intro e hfst hsnd hnull0 hnull1
  ext u v
  rw [MultivariateCopula.equivBivariate_apply, sklarCopulaPi_apply, sklarCopula_apply, hfst, hsnd,
    map_measureReal_apply e.measurable]
  · congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fin.forall_fin_two, e]
    rfl
  · exact (measurableSet_le (monotone_cdf (marginal π 0)).measurable measurable_const).prod
      (measurableSet_le (monotone_cdf (marginal π 1)).measurable measurable_const)

end MultivariateSklar

/-! ### 4. Random-Variable Formulations of Multivariate Sklar's Theorem -/

section RandomVariables

/-- Joint cumulative distribution function of a `d`-tuple of real random variables
`X : Fin d → Ω → ℝ` under a measure `P` on `Ω`:
`rvJointCdf P X x = P.real {ω | ∀ i, X i ω ≤ x i}`. -/
def rvJointCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) (x : Fin d → ℝ) : ℝ :=
  P.real {ω : Ω | ∀ i : Fin d, X i ω ≤ x i}

/-- Definitional unfolding of `ProbabilityTheory.rvJointCdf`. -/
theorem rvJointCdf_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) (x : Fin d → ℝ) :
    rvJointCdf P X x = P.real {ω : Ω | ∀ i : Fin d, X i ω ≤ x i} := (rfl)

/-- Joint law `P.map (fun ω i ↦ X i ω)` of a measurable `d`-tuple of random variables
`X : Fin d → Ω → ℝ`. -/
def rvLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) : Measure (Fin d → ℝ) :=
  P.map (fun ω i ↦ X i ω)

/-- Definitional unfolding of `ProbabilityTheory.rvLaw`. -/
theorem rvLaw_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) :
    rvLaw P X = P.map (fun ω i ↦ X i ω) := (rfl)

private lemma measurable_rvTuple {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω i ↦ X i ω) :=
  measurable_pi_iff.mpr hX

/-- The joint law `rvLaw P X` of a measurable `d`-tuple of random variables on a probability space
is a probability measure. -/
theorem isProbabilityMeasure_rvLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    IsProbabilityMeasure (rvLaw P X) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rvTuple X hX).aemeasurable).mpr inferInstance

/-- The `i`-th marginal of `rvLaw P X` equals `P.map (X i)`. -/
@[simp]
theorem marginal_rvLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (i : Fin d) :
    marginal (rvLaw P X) i = P.map (X i) := by
  rw [marginal_def, rvLaw_def, Measure.map_map (measurable_pi_apply i) (measurable_rvTuple X hX)]
  rfl

/-- `rvJointCdf P X x` equals `multivariateJointCdf (rvLaw P X) x`. -/
theorem rvJointCdf_eq_multivariateJointCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (x : Fin d → ℝ) :
    rvJointCdf P X x = multivariateJointCdf (rvLaw P X) x := by
  rw [multivariateJointCdf_def, rvLaw_def,
    map_measureReal_apply (measurable_rvTuple X hX) (measurableSet_orthant x)]
  rfl

/-- Sklar's `d`-copula of a measurable `d`-tuple of real random variables `X : Fin d → Ω → ℝ` on
a probability space `(Ω, P)`. -/
def rvSklarCopula {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i)) : MultivariateCopula d :=
  @sklarCopulaPi d (rvLaw P X) (isProbabilityMeasure_rvLaw P X hX)

/-- Definitional unfolding of `ProbabilityTheory.rvSklarCopula`. -/
theorem rvSklarCopula_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    rvSklarCopula P X hX =
      @sklarCopulaPi d (rvLaw P X) (isProbabilityMeasure_rvLaw P X hX) := by
  rw [rvSklarCopula]

/-- **Sklar's existence theorem for random variables**: for any `d`-tuple of measurable real
random variables `X : Fin d → Ω → ℝ` on a probability space `(Ω, P)`,
`rvJointCdf P X x = rvSklarCopula P X hX (fun i ↦ cdfUnit (P.map (X i)) (x i))` for all
`x : Fin d → ℝ`. -/
theorem rvJointCdf_eq_rvSklarCopula {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (x : Fin d → ℝ) :
    rvJointCdf P X x = rvSklarCopula P X hX (fun i ↦ cdfUnit (P.map (X i)) (x i)) := by
  let _ : IsProbabilityMeasure (rvLaw P X) := isProbabilityMeasure_rvLaw P X hX
  rw [rvJointCdf_eq_multivariateJointCdf P X hX x, multivariateJointCdf_eq_sklarCopulaPi]
  simp only [rvSklarCopula, marginal_rvLaw P X hX]

/-- **Sklar's representation and uniqueness theorem for random variables**: if each marginal law
`P.map (X i)` is atomless (`[∀ i, NullSingletonClass (P.map (X i))]`), there exists a unique
`d`-copula `C : MultivariateCopula d` such that
`rvJointCdf P X x = C (fun i ↦ cdfUnit (P.map (X i)) (x i))` for all `x : Fin d → ℝ`. -/
theorem existsUnique_rvSklarCopula {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    [∀ i, NullSingletonClass (P.map (X i))] :
    ∃! C : MultivariateCopula d, ∀ x : Fin d → ℝ,
      rvJointCdf P X x = C (fun i ↦ cdfUnit (P.map (X i)) (x i)) := by
  let _ : IsProbabilityMeasure (rvLaw P X) := isProbabilityMeasure_rvLaw P X hX
  have hnull : ∀ i, NullSingletonClass (marginal (rvLaw P X) i) := fun i ↦ by
    rw [marginal_rvLaw P X hX]; infer_instance
  refine ⟨rvSklarCopula P X hX, rvJointCdf_eq_rvSklarCopula P X hX, fun C hC ↦ ?_⟩
  refine eq_sklarCopulaPi_of_multivariateJointCdf_eq (rvLaw P X) fun x ↦ ?_
  rw [← rvJointCdf_eq_multivariateJointCdf P X hX x, hC x]
  simp only [marginal_rvLaw P X hX]

end RandomVariables

/-! ### 5. Clamped `ℝᵈ` Extension and Mixed-Partial Copula Density Factorization -/

section DensityFactorization

namespace MultivariateCopula

/-- Clamped extension of a `d`-copula `C` to `Fin d → ℝ`, precomposing with coordinatewise
metric projection `Set.projIcc 0 1 zero_le_one`. -/
def cdf {d : ℕ} (C : MultivariateCopula d) (u : Fin d → ℝ) : ℝ :=
  C (fun i : Fin d ↦ Set.projIcc 0 1 zero_le_one (u i))

/-- Definitional unfolding of `MultivariateCopula.cdf`. -/
theorem cdf_def {d : ℕ} (C : MultivariateCopula d) (u : Fin d → ℝ) :
    C.cdf u = C (fun i : Fin d ↦ Set.projIcc 0 1 zero_le_one (u i)) := (rfl)

/-- Evaluating `C.cdf` at a `unitInterval`-valued tuple `u` recovers `C u`. -/
theorem cdf_coe {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    C.cdf (fun i ↦ (u i : ℝ)) = C u := by
  rw [cdf_def]
  congr 1; ext i; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (u i).property)

/-- Joint continuity of `C.cdf` on `Fin d → ℝ`. -/
theorem continuous_cdf {d : ℕ} (C : MultivariateCopula d) : Continuous C.cdf := by
  have hproj : Continuous (fun u : Fin d → ℝ ↦ fun i : Fin d ↦ Set.projIcc 0 1 zero_le_one (u i)) :=
    continuous_pi fun i ↦
      (continuous_projIcc (a := (0 : ℝ)) (b := (1 : ℝ)) (h := zero_le_one)).comp
        (continuous_apply i)
  exact C.continuous.comp hproj

end MultivariateCopula

/-- Clamped `ℝᵈ` form of multivariate Sklar's representation:
`multivariateJointCdf π x = (sklarCopulaPi π).cdf (fun i ↦ cdf (marginal π i) (x i))`. -/
theorem multivariateJointCdf_eq_sklarCopulaPi_cdf {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] (x : Fin d → ℝ) :
    multivariateJointCdf π x = (sklarCopulaPi π).cdf (fun i ↦ cdf (marginal π i) (x i)) := by
  rw [multivariateJointCdf_eq_sklarCopulaPi, MultivariateCopula.cdf_def]
  congr 1; ext i; exact congrArg Subtype.val (projIcc_cdf (marginal π i) (x i)).symm

/-- Iterated coordinate partial derivative `iterPartial k F x` of `F : (Fin d → ℝ) → ℝ` along
coordinates `0, 1, ..., k - 1` (acting as the identity step when `d ≤ k`). -/
def iterPartial {d : ℕ} : ℕ → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0, F, x => F x
  | k + 1, F, x =>
      if hk : k < d then
        deriv (fun t : ℝ ↦ iterPartial k F (Function.update x ⟨k, hk⟩ t)) (x ⟨k, hk⟩)
      else
        iterPartial k F x

/-- Zero-order iterated partial derivative `iterPartial 0 F x = F x`. -/
@[simp, grind =]
theorem iterPartial_zero {d : ℕ} (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    iterPartial 0 F x = F x := (rfl)

/-- Recursive step of `iterPartial` at index `k < d`. -/
theorem iterPartial_succ_of_lt {d : ℕ} (k : ℕ) (hk : k < d) (F : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    iterPartial (k + 1) F x =
      deriv (fun t : ℝ ↦ iterPartial k F (Function.update x ⟨k, hk⟩ t)) (x ⟨k, hk⟩) := by
  change (if hk' : k < d then
    deriv (fun t : ℝ ↦ iterPartial k F (Function.update x ⟨k, hk'⟩ t)) (x ⟨k, hk'⟩)
    else iterPartial k F x) = _
  split_ifs
  rfl

/-- Recursive step of `iterPartial` when `d ≤ k`. -/
theorem iterPartial_succ_of_ge {d : ℕ} (k : ℕ) (hk : ¬ k < d) (F : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    iterPartial (k + 1) F x = iterPartial k F x := by
  change (if hk' : k < d then
    deriv (fun t : ℝ ↦ iterPartial k F (Function.update x ⟨k, hk'⟩ t)) (x ⟨k, hk'⟩)
    else iterPartial k F x) = _
  split_ifs
  rfl

private lemma iterPartial_prefix_formula {d : ℕ} (K : (Fin d → ℝ) → ℝ)
    (G : Fin d → ℝ → ℝ) (g : Fin d → ℝ) (x : Fin d → ℝ)
    (hG : ∀ i : Fin d, HasDerivAt (G i) (g i) (x i))
    (hK : ∀ (k : ℕ) (hk : k < d),
      ∀ᶠ w in 𝓝 (fun i ↦ G i (x i)),
        HasDerivAt (fun t : ℝ ↦ iterPartial k K (Function.update w ⟨k, hk⟩ t))
          (iterPartial (k + 1) K w) (w ⟨k, hk⟩)) :
    ∀ k : ℕ, k ≤ d →
      ∀ᶠ y in 𝓝 x,
        (∀ j : Fin d, j.val < k → y j = x j) →
        iterPartial k (fun z ↦ K (fun i ↦ G i (z i))) y =
          iterPartial k K (fun i ↦ G i (y i)) *
            ∏ j : Fin d, if j.val < k then g j else 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine Eventually.of_forall fun y _ ↦ ?_
    simp
  | succ k ih =>
    intro hkd
    have hk : k < d := hkd
    obtain ⟨Uk, hUk_eq, hUk_open, hUk_mem⟩ :=
      eventually_nhds_iff.mp (ih (Nat.le_of_succ_le hkd))
    have hcontG : ContinuousAt (fun y : Fin d → ℝ ↦ fun i ↦ G i (y i)) x :=
      continuousAt_pi.mpr fun i ↦
        ContinuousAt.comp (x := x) (hG i).continuousAt (continuous_apply i).continuousAt
    obtain ⟨Wk, hWk_deriv, hWk_open, hWk_mem⟩ := eventually_nhds_iff.mp (hK k hk)
    have hU_mem : Uk ∩ (fun y : Fin d → ℝ ↦ fun i ↦ G i (y i)) ⁻¹' Wk ∈ 𝓝 x :=
      inter_mem (hUk_open.mem_nhds hUk_mem) (hcontG.preimage_mem_nhds (hWk_open.mem_nhds hWk_mem))
    filter_upwards [hU_mem] with y ⟨hyUk, hyWk⟩ hy_agree
    have hyk_eq : y ⟨k, hk⟩ = x ⟨k, hk⟩ := hy_agree ⟨k, hk⟩ (Nat.lt_succ_self k)
    have hupd_mem : ∀ᶠ t in 𝓝 (x ⟨k, hk⟩), Function.update y ⟨k, hk⟩ t ∈ Uk := by
      have hcont_upd : ContinuousAt (fun t : ℝ ↦ Function.update y ⟨k, hk⟩ t) (x ⟨k, hk⟩) :=
        continuousAt_pi.mpr fun j ↦ by
          rcases eq_or_ne j ⟨k, hk⟩ with rfl | hjk
          · simp only [Function.update_self]; exact continuousAt_id
          · simp only [Function.update_of_ne hjk]; exact continuousAt_const
      have hyUk' : Function.update y ⟨k, hk⟩ (x ⟨k, hk⟩) ∈ Uk := by
        rwa [← hyk_eq, Function.update_eq_self]
      exact hcont_upd.preimage_mem_nhds (hUk_open.mem_nhds hyUk')
    have hfun_ev : (fun t : ℝ ↦
        iterPartial k (fun z ↦ K (fun i ↦ G i (z i))) (Function.update y ⟨k, hk⟩ t)) =ᶠ[
        𝓝 (x ⟨k, hk⟩)]
        fun t : ℝ ↦
          iterPartial k K (Function.update (fun i ↦ G i (y i)) ⟨k, hk⟩ (G ⟨k, hk⟩ t)) *
            ∏ j : Fin d, if j.val < k then g j else 1 := by
      filter_upwards [hupd_mem] with t htUk
      have ht_agree : ∀ j : Fin d, j.val < k → Function.update y ⟨k, hk⟩ t j = x j := by
        intro j hjk
        have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hjk.ne (by simpa using congrArg Fin.val h)
        rw [Function.update_of_ne hne]
        exact hy_agree j (Nat.lt_succ_of_lt hjk)
      rw [hUk_eq (Function.update y ⟨k, hk⟩ t) htUk ht_agree]
      congr 2
      ext i
      rcases eq_or_ne i ⟨k, hk⟩ with rfl | hik <;> simp [*]
    have houter : HasDerivAt
        (fun s : ℝ ↦ iterPartial k K (Function.update (fun i ↦ G i (y i)) ⟨k, hk⟩ s))
        (iterPartial (k + 1) K (fun i ↦ G i (y i))) (G ⟨k, hk⟩ (x ⟨k, hk⟩)) := by
      have hderiv := hWk_deriv (fun i ↦ G i (y i)) hyWk
      simpa [hyk_eq] using hderiv
    have hchain : HasDerivAt
        (fun t : ℝ ↦
          iterPartial k K (Function.update (fun i ↦ G i (y i)) ⟨k, hk⟩ (G ⟨k, hk⟩ t)) *
            ∏ j : Fin d, if j.val < k then g j else 1)
        ((iterPartial (k + 1) K (fun i ↦ G i (y i)) * g ⟨k, hk⟩) *
          ∏ j : Fin d, if j.val < k then g j else 1)
        (x ⟨k, hk⟩) :=
      (houter.comp (x ⟨k, hk⟩) (hG ⟨k, hk⟩)).mul_const _
    have hderiv_eq :
        deriv (fun t : ℝ ↦
          iterPartial k (fun z ↦ K (fun i ↦ G i (z i))) (Function.update y ⟨k, hk⟩ t))
          (y ⟨k, hk⟩) =
        (iterPartial (k + 1) K (fun i ↦ G i (y i)) * g ⟨k, hk⟩) *
          ∏ j : Fin d, if j.val < k then g j else 1 := by
      rw [hyk_eq]
      exact (hchain.congr_of_eventuallyEq hfun_ev).deriv
    rw [iterPartial_succ_of_lt k hk, hderiv_eq, mul_assoc]
    congr 1
    have hsplit : (fun j : Fin d ↦ if j.val < k + 1 then g j else 1) =
        fun j : Fin d ↦
          (if j = ⟨k, hk⟩ then g ⟨k, hk⟩ else 1) * (if j.val < k then g j else 1) := by
      ext j
      rcases eq_or_ne j ⟨k, hk⟩ with rfl | hjk
      · simp
      · have hval : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
        have hiff : j.val < k + 1 ↔ j.val < k := by omega
        simp [hjk, hiff]
    have hsingle : (∏ x : Fin d, if x = (⟨k, hk⟩ : Fin d) then g ⟨k, hk⟩ else 1) = g ⟨k, hk⟩ :=
      Finset.prod_ite_eq' Finset.univ (⟨k, hk⟩ : Fin d) (fun _ ↦ g ⟨k, hk⟩) |>.trans
        (by simp)
    rw [hsplit, Finset.prod_mul_distrib, hsingle]

/-- **Multivariate chain rule for iterated mixed partial derivatives**: if `H(z) = K(G₀(z₀), ...,
G_{d-1}(z_{d-1}))`, each `G i` has derivative `g i` at `x i`, and `K` admits iterated coordinate
derivatives near `fun i ↦ G i (x i)`, then
`iterPartial d H x = iterPartial d K (fun i ↦ G i (x i)) * ∏ i, g i`. -/
theorem iterPartial_comp_eq {d : ℕ} (K : (Fin d → ℝ) → ℝ)
    (G : Fin d → ℝ → ℝ) (g : Fin d → ℝ) (x : Fin d → ℝ)
    (hG : ∀ i : Fin d, HasDerivAt (G i) (g i) (x i))
    (hK : ∀ (k : ℕ) (hk : k < d),
      ∀ᶠ w in 𝓝 (fun i ↦ G i (x i)),
        HasDerivAt (fun t : ℝ ↦ iterPartial k K (Function.update w ⟨k, hk⟩ t))
          (iterPartial (k + 1) K w) (w ⟨k, hk⟩)) :
    iterPartial d (fun z ↦ K (fun i ↦ G i (z i))) x =
      iterPartial d K (fun i ↦ G i (x i)) * ∏ i : Fin d, g i := by
  have h := (iterPartial_prefix_formula K G g x hG hK d le_rfl).self_of_nhds fun _ _ ↦ rfl
  refine h.trans ?_
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by simp [j.isLt]

private lemma iterPartial_congr_fun {d : ℕ} (k : ℕ) {F₁ F₂ : (Fin d → ℝ) → ℝ}
    (hF : F₁ = F₂) (x : Fin d → ℝ) :
    iterPartial k F₁ x = iterPartial k F₂ x := by
  subst hF; rfl

/-- **Multivariate copula density factorization (general `d`-copula form)**: if
`multivariateJointCdf π z = C.cdf (fun i ↦ cdf (marginal π i) (z i))`, each marginal CDF has
derivative `f i (x i)` at `x i`, and `C.cdf` admits iterated mixed partial derivatives near
`fun i ↦ cdf (marginal π i) (x i)`, then `iterPartial d (multivariateJointCdf π) x` equals
`iterPartial d C.cdf (fun i ↦ cdf (marginal π i) (x i)) * ∏ i, f i (x i)`. -/
theorem iterPartial_multivariateJointCdf_of_copula {d : ℕ} (π : Measure (Fin d → ℝ))
    (C : MultivariateCopula d) (f : Fin d → ℝ → ℝ) (x : Fin d → ℝ)
    (hrep : ∀ z : Fin d → ℝ, multivariateJointCdf π z = C.cdf (fun i ↦ cdf (marginal π i) (z i)))
    (hf : ∀ i : Fin d, HasDerivAt (cdf (marginal π i)) (f i (x i)) (x i))
    (hC : ∀ (k : ℕ) (hk : k < d),
      ∀ᶠ w in 𝓝 (fun i ↦ cdf (marginal π i) (x i)),
        HasDerivAt (fun t : ℝ ↦ iterPartial k C.cdf (Function.update w ⟨k, hk⟩ t))
          (iterPartial (k + 1) C.cdf w) (w ⟨k, hk⟩)) :
    iterPartial d (multivariateJointCdf π) x =
      iterPartial d C.cdf (fun i ↦ cdf (marginal π i) (x i)) * ∏ i : Fin d, f i (x i) := by
  rw [iterPartial_congr_fun d (funext hrep) x]
  exact iterPartial_comp_eq C.cdf (fun i ↦ cdf (marginal π i)) (fun i ↦ f i (x i)) x hf hC

/-- **Multivariate copula density factorization via `sklarCopulaPi`**: for any probability measure
`π` on `Fin d → ℝ` whose marginal CDFs have derivatives `f i (x i)` at `x i` and whose Sklar copula
admits iterated mixed partial derivatives near `fun i ↦ cdf (marginal π i) (x i)`,
`iterPartial d (multivariateJointCdf π) x` equals
`iterPartial d (sklarCopulaPi π).cdf (fun i ↦ cdf (marginal π i) (x i)) * ∏ i, f i (x i)`. -/
theorem iterPartial_multivariateJointCdf_eq_sklarCopulaPi {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] (f : Fin d → ℝ → ℝ) (x : Fin d → ℝ)
    (hf : ∀ i : Fin d, HasDerivAt (cdf (marginal π i)) (f i (x i)) (x i))
    (hC : ∀ (k : ℕ) (hk : k < d),
      ∀ᶠ w in 𝓝 (fun i ↦ cdf (marginal π i) (x i)),
        HasDerivAt (fun t : ℝ ↦ iterPartial k (sklarCopulaPi π).cdf (Function.update w ⟨k, hk⟩ t))
          (iterPartial (k + 1) (sklarCopulaPi π).cdf w) (w ⟨k, hk⟩)) :
    iterPartial d (multivariateJointCdf π) x =
      iterPartial d (sklarCopulaPi π).cdf (fun i ↦ cdf (marginal π i) (x i)) *
        ∏ i : Fin d, f i (x i) :=
  iterPartial_multivariateJointCdf_of_copula π (sklarCopulaPi π) f x
    (multivariateJointCdf_eq_sklarCopulaPi_cdf π) hf hC

end DensityFactorization

/-! ### 6. Atomic Non-Uniqueness Witness -/

section Witnesses

/-- Atomic non-uniqueness witness on `Fin d → ℝ`: for a Dirac point mass `Measure.dirac a`,
*every* `d`-copula `C : MultivariateCopula d` satisfies Sklar's equation simultaneously. -/
theorem multivariateJointCdf_dirac_eq_copula_cdfUnit {d : ℕ} [NeZero d] (a : Fin d → ℝ)
    (C : MultivariateCopula d) (x : Fin d → ℝ) :
    multivariateJointCdf (Measure.dirac a) x =
      C (fun i ↦ cdfUnit (marginal (Measure.dirac a) i) (x i)) := by
  have hmarg (i : Fin d) : marginal (Measure.dirac a) i = Measure.dirac (a i) := by
    rw [marginal_def, Measure.map_dirac' (measurable_pi_apply i)]
  have hcdf (i : Fin d) :
      cdfUnit (marginal (Measure.dirac a) i) (x i) = if a i ≤ x i then 1 else 0 := by
    ext
    rw [coe_cdfUnit, hmarg i, cdf_eq_real, measureReal_def,
      Measure.dirac_apply' (a i) measurableSet_Iic]
    split_ifs with h <;> simp [h]
  have hu : (fun i ↦ cdfUnit (marginal (Measure.dirac a) i) (x i)) =
      fun i ↦ if a i ≤ x i then (1 : unitInterval) else 0 := funext hcdf
  rw [hu, multivariateJointCdf_def, measureReal_def,
    Measure.dirac_apply' a (measurableSet_orthant x)]
  by_cases hall : ∀ i : Fin d, a i ≤ x i
  · have hone : (fun i : Fin d ↦ if a i ≤ x i then (1 : unitInterval) else 0) = 1 := by
      ext i; simp [hall i]
    rw [hone, C.map_one]
    simp [Set.mem_ofPred_eq, hall]
  · have hnot := hall
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hi0 : (if a i ≤ x i then (1 : unitInterval) else 0) = 0 := by simp [hi.not_ge]
    rw [C.map_eq_zero_of_apply_eq_zero hi0]
    simp [Set.mem_ofPred_eq, hall]

end Witnesses

end ProbabilityTheory
