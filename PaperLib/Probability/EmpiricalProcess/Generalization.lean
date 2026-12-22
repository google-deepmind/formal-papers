module

public import PaperLib.Probability.EmpiricalProcess.Chaining

import Mathlib.Analysis.Real.Cardinality

/-!
# Hoeffding Sample-Mean Concentration, Pointwise-Separable Classes, PAC Bounds, and Dudley

Non-asymptotic Hoeffding inequalities for independent and i.i.d. bounded sample means, pointwise
separability (`HasCountablePointwiseDense`) and continuous parametric reduction, two-sided PAC
Rademacher generalization bounds, uniform-norm covering numbers (`supCoveringNumber`), and
infimum-truncated $L^\infty$ Dudley entropy integral bounds.

## Main declarations

- `ProbabilityTheory.measureReal_abs_mean_sub_mean_integral_ge_le_hoeffding`,
  `ProbabilityTheory.measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding`,
  `ProbabilityTheory.measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding`:
  Hoeffding concentration for independent and i.i.d. sample means.
- `ProbabilityTheory.HasCountablePointwiseDense`,
  `ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous`,
  `ProbabilityTheory.empiricalSupDiscrepancy_eq_of_pointwiseDense`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_eq_of_pointwiseDense`,
  `ProbabilityTheory.absPopulationRademacherComplexity_eq_of_pointwiseDense`:
  countable pointwise-dense reduction for empirical suprema and Rademacher complexities.
- `ProbabilityTheory.absEmpiricalRademacherComplexity_le_two_mul_of_zero_mem`,
  `ProbabilityTheory.absPopulationRademacherComplexity_le_two_mul_of_zero_mem`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_ge_two_mul_absRad_add_le`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_le_pac_ge`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_le_pac_ge_of_neg_eq`:
  two-sided PAC Rademacher generalization bounds for zero-containing and symmetric classes.
- `ProbabilityTheory.IsSupNet`, `ProbabilityTheory.supCoveringNumber`,
  `ProbabilityTheory.externalCoveringNumber_toEmpiricalL2_le_supCoveringNumber`,
  `ProbabilityTheory.empiricalRademacherComplexity_le_dudley_truncated`,
  `ProbabilityTheory.empiricalRademacherComplexity_le_dudley_inf`,
  `ProbabilityTheory.populationRademacherComplexity_le_dudley_truncated`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_le_dudley_truncated_of_zero_mem`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_le_dudley_inf_of_zero_mem`,
  `ProbabilityTheory.absPopulationRademacherComplexity_le_dudley_truncated_of_zero_mem`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_singleton_one_counterexample`:
  uniform covering numbers, truncated $L^\infty$ Dudley chaining, and sharpness counterexample.
- `ProbabilityTheory.exists_hasCountablePointwiseDense_parametric_witness`,
  `ProbabilityTheory.not_hasCountablePointwiseDense_singleton_indicators`,
  `ProbabilityTheory.exists_hoeffding_rademacher_witness`,
  `ProbabilityTheory.exists_pac_rademacher_witness`,
  `ProbabilityTheory.exists_truncated_dudley_witness`: `[Nontrivial]` non-vacuity and sharpness
  witnesses.

## References

* Liang Chen, *A Note on the High-dimensional Sparse Fourier Transform in the Continuous
  Setting*, arXiv:2102.10939 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Hoeffding's Inequality for Independent & I.I.D. Sample Means -/
section Hoeffding

private lemma measureReal_abs_ge_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : Ω → ℝ} {v : ℝ≥0}
    (hW : HasSubgaussianMGF W v μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |W ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hsub : {ω | t ≤ |W ω|} ⊆ {ω | t ≤ W ω} ∪ {ω | t ≤ (-W) ω} := fun ω hω ↦
    (le_abs.mp (Set.mem_ofPred_eq ▸ hω)).elim Or.inl Or.inr
  calc μ.real {ω | t ≤ |W ω|}
      ≤ μ.real ({ω | t ≤ W ω} ∪ {ω | t ≤ (-W) ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ W ω} + μ.real {ω | t ≤ (-W) ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) + Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
        add_le_add (hW.measure_ge_le ht) (hW.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by ring

/-- Two-sided Hoeffding tail inequality for sample means of independent bounded random variables. -/
theorem measureReal_abs_mean_sub_mean_integral_ge_le_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z μ) (hmeas : ∀ i, Measurable (Z i)) {a b : Fin n → ℝ}
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Icc (a i) (b i))
    (hsum_pos : 0 < ∑ i, (b i - a i) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |((n : ℝ)⁻¹ * ∑ i, Z i ω) - ((n : ℝ)⁻¹ * ∑ i, ∫ ω', Z i ω' ∂μ)|} ≤
      2 * Real.exp (-2 * (n : ℝ) ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  let v : Fin n → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  have hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ Z i ω - μ[Z i]) (v i) μ := fun i ↦
    hasSubgaussianMGF_of_mem_Icc (hmeas i).aemeasurable (hbdd i)
  have hindep_c : iIndepFun (fun i ω ↦ Z i ω - μ[Z i]) μ :=
    hindep.comp (fun _ (x : ℝ) ↦ x - _) fun _ ↦ measurable_id.sub measurable_const
  let c : ℝ≥0 := ⟨((n : ℝ)⁻¹) ^ 2, sq_nonneg _⟩
  have hmean_subG : HasSubgaussianMGF
      (fun ω ↦ ((n : ℝ)⁻¹ * ∑ i, Z i ω) - ((n : ℝ)⁻¹ * ∑ i, ∫ ω', Z i ω' ∂μ))
      (c * ∑ i, v i) μ := by
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun (X := fun i ω ↦ Z i ω - μ[Z i])
      hindep_c (s := Finset.univ) fun i _ ↦ hsubG i
    refine (hsum.const_mul (n : ℝ)⁻¹).congr (ae_of_all μ fun ω ↦ ?_)
    simp only [Finset.sum_sub_distrib]; ring
  have hv_coe : ((c * ∑ i, v i : ℝ≥0) : ℝ) = ((n : ℝ)⁻¹) ^ 2 * (∑ i, (b i - a i) ^ 2) / 4 := by
    have hdiv : ∀ i, ((v i : ℝ≥0) : ℝ) = (b i - a i) ^ 2 / 4 := fun i ↦ by
      dsimp [v]; rw [div_pow, sq_abs]; norm_num
    rw [NNReal.coe_mul, NNReal.coe_sum, show (c : ℝ) = ((n : ℝ)⁻¹) ^ 2 from rfl]
    simp_rw [hdiv, ← Finset.sum_div]; ring
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_ne : ∑ i, (b i - a i) ^ 2 ≠ 0 := hsum_pos.ne'
  refine (measureReal_abs_ge_le_of_hasSubgaussianMGF hmean_subG ht).trans_eq ?_
  congr 2; rw [hv_coe]; field_simp; ring

/-- Two-sided Hoeffding tail inequality for empirical expectations of i.i.d. bounded functions. -/
theorem measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {f : α → ℝ} (hf : Measurable f) {a b : ℝ} (hab : a < b) (hbdd : ∀ᵐ z ∂P, f z ∈ Icc a b)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | t ≤ |empiricalExpectation x f - ∫ z, f z ∂P|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let Z : Fin n → (Fin n → α) → ℝ := fun i x ↦ f (x i)
  have hindep : iIndepFun Z Pn :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P) (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ f) fun _ ↦ hf
  have hmap : ∀ i, Pn.map (fun x : Fin n → α ↦ x i) = P := fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq
  have hZ_int : ∀ i, ∫ x', Z i x' ∂Pn = ∫ z, f z ∂P := fun i ↦ by
    rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable, hmap i]
  have hsum_eq : ∑ _ : Fin n, (b - a) ^ 2 = (n : ℝ) * (b - a) ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hhoef := measureReal_abs_mean_sub_mean_integral_ge_le_hoeffding hn hindep
    (fun i ↦ hf.comp (measurable_pi_apply i))
    (fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable ((hmap i).symm ▸ hbdd))
    (hsum_eq ▸ mul_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos (sub_pos.mpr hab))) ht
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have heq_set : {x : Fin n → α | t ≤ |empiricalExpectation x f - ∫ z, f z ∂P|} =
      {x | t ≤ |((n : ℝ)⁻¹ * ∑ i, Z i x) - ((n : ℝ)⁻¹ * ∑ i, ∫ x', Z i x' ∂Pn)|} := by
    ext x; simp_rw [empiricalExpectation_def, Fintype.card_fin, hZ_int, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; rw [inv_mul_cancel_left₀ hn_ne]
  rw [heq_set]; refine hhoef.trans_eq ?_; congr 2
  have hba_ne : (b - a) ^ 2 ≠ 0 := (sq_pos_of_pos (sub_pos.mpr hab)).ne'
  rw [hsum_eq]; field_simp

private lemma measureReal_compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (huniv : univ ⊆ A ∪ B) {δ : ℝ} (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real A := by
  have hun : 1 ≤ μ.real A + μ.real B := (probReal_univ (μ := μ)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

/-- High-probability Hoeffding confidence bound for empirical expectations of i.i.d. bounded
functions, including the degenerate case `a = b`. -/
theorem measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {f : α → ℝ} (hf : Measurable f) {a b : ℝ} (hab : a ≤ b) (hbdd : ∀ᵐ z ∂P, f z ∈ Icc a b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | |empiricalExpectation x f - ∫ z, f z ∂P| ≤
        (b - a) * √(Real.log (2 / δ) / (2 * (n : ℝ)))} := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hPae : f =ᵐ[P] fun _ ↦ a := hbdd.mono fun z hz ↦ le_antisymm hz.2 hz.1
    have hint : ∫ z, f z ∂P = a := by
      rw [integral_congr_ae hPae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hPnae : ∀ᵐ x ∂Pn, ∀ i : Fin n, f (x i) = a := ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq.symm ▸ hPae)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsub : ∀ᵐ x ∂Pn, x ∈ {x : Fin n → α | |empiricalExpectation x f - ∫ z, f z ∂P| ≤
        (a - a) * √(Real.log (2 / δ) / (2 * (n : ℝ)))} := hPnae.mono fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, sub_self, zero_mul, hint, empiricalExpectation_def,
        Fintype.card_fin, hx, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ hn_ne, sub_self, abs_zero]
    have hm_set : MeasurableSet {x : Fin n → α | |empiricalExpectation x f - ∫ z, f z ∂P| ≤
        (a - a) * √(Real.log (2 / δ) / (2 * (n : ℝ)))} :=
      measurableSet_le (continuous_abs.measurable.comp
        ((measurable_empiricalExpectation hf).sub measurable_const)) measurable_const
    rw [measureReal_def, (mem_ae_iff_prob_eq_one hm_set).mp hsub, ENNReal.toReal_one]; linarith
  · let t : ℝ := (b - a) * √(Real.log (2 / δ) / (2 * (n : ℝ)))
    have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    have ht_nn : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hab) (Real.sqrt_nonneg _)
    have hexp_eq : 2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) = δ := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab_lt).ne'
      have harg : -2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2 = -Real.log (2 / δ) := by
        dsimp [t]; rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]; field_simp
      rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ)]; field_simp
    exact measureReal_compl_ge_one_sub
      (fun x _ ↦ (le_total |empiricalExpectation x f - ∫ z, f z ∂P| t).elim Or.inl Or.inr)
      ((measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
        hn hf hab_lt hbdd ht_nn).trans_eq hexp_eq)

end Hoeffding

/-! ### 2. Pointwise-Separable Function Classes -/
section PointwiseSeparable

/-- A function class $\mathcal{F} \subseteq \mathbb{R}^\alpha$ admits a countable
pointwise-dense subclass if some countable $\mathcal{F}_0 \subseteq \mathcal{F}$ approximates
every $f \in \mathcal{F}$ pointwise by a sequence in $\mathcal{F}_0$. -/
def HasCountablePointwiseDense {α : Type*} (ℱ : Set (α → ℝ)) : Prop :=
  ∃ ℱ₀ : Set (α → ℝ), ℱ₀ ⊆ ℱ ∧ ℱ₀.Countable ∧
    ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧ ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (f x))

/-- Definitional expansion of `HasCountablePointwiseDense`. -/
lemma hasCountablePointwiseDense_def {α : Type*} (ℱ : Set (α → ℝ)) :
    HasCountablePointwiseDense ℱ =
      (∃ ℱ₀ : Set (α → ℝ), ℱ₀ ⊆ ℱ ∧ ℱ₀.Countable ∧
        ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
          ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (f x))) := rfl

/-- Any countable function class has a countable pointwise-dense subclass (itself). -/
theorem HasCountablePointwiseDense.of_countable {α : Type*} {ℱ : Set (α → ℝ)}
    (hℱ : ℱ.Countable) : HasCountablePointwiseDense ℱ :=
  ⟨ℱ, Subset.rfl, hℱ, fun f hf ↦ ⟨fun _ ↦ f, fun _ ↦ hf, fun _ ↦ tendsto_const_nhds⟩⟩

/-- The empty class has a countable pointwise-dense subclass. -/
@[simp] theorem hasCountablePointwiseDense_empty {α : Type*} :
    HasCountablePointwiseDense (∅ : Set (α → ℝ)) :=
  HasCountablePointwiseDense.of_countable countable_empty

/-- Any singleton class has a countable pointwise-dense subclass. -/
@[simp] theorem hasCountablePointwiseDense_singleton {α : Type*} (f : α → ℝ) :
    HasCountablePointwiseDense ({f} : Set (α → ℝ)) :=
  HasCountablePointwiseDense.of_countable (countable_singleton f)

/-- Binary unions preserve `HasCountablePointwiseDense`. -/
theorem HasCountablePointwiseDense.union {α : Type*} {ℱ 𝒢 : Set (α → ℝ)}
    (hℱ : HasCountablePointwiseDense ℱ) (h𝒢 : HasCountablePointwiseDense 𝒢) :
    HasCountablePointwiseDense (ℱ ∪ 𝒢) := by
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := hℱ
  obtain ⟨𝒢₀, h𝒢₀_sub, h𝒢₀_cnt, h𝒢₀_lim⟩ := h𝒢
  refine ⟨ℱ₀ ∪ 𝒢₀, union_subset_union hℱ₀_sub h𝒢₀_sub, hℱ₀_cnt.union h𝒢₀_cnt, ?_⟩
  rintro f (hf | hg)
  · obtain ⟨u, hu, hlim⟩ := hℱ₀_lim f hf; exact ⟨u, fun k ↦ Or.inl (hu k), hlim⟩
  · obtain ⟨u, hu, hlim⟩ := h𝒢₀_lim f hg; exact ⟨u, fun k ↦ Or.inr (hu k), hlim⟩

/-- Pointwise negation preserves `HasCountablePointwiseDense`. -/
theorem HasCountablePointwiseDense.neg {α : Type*} {ℱ : Set (α → ℝ)}
    (hℱ : HasCountablePointwiseDense ℱ) : HasCountablePointwiseDense ((-·) '' ℱ) := by
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := hℱ
  refine ⟨(-·) '' ℱ₀, image_mono hℱ₀_sub, hℱ₀_cnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu, hlim⟩ := hℱ₀_lim f hf
  exact ⟨fun k ↦ -u k, fun k ↦ mem_image_of_mem _ (hu k), fun x ↦ (hlim x).neg⟩

/-- If `Θ` is first-countable and second-countable and `Φ : Θ → α → ℝ` is continuous in each
coordinate, then `Φ '' S` admits a countable pointwise-dense subclass for every `S : Set Θ`. -/
theorem hasCountablePointwiseDense_image_of_continuous {Θ α : Type*} [TopologicalSpace Θ]
    [FirstCountableTopology Θ] [SecondCountableTopology Θ] (S : Set Θ) (Φ : Θ → α → ℝ)
    (hcont : ∀ x, Continuous (fun θ ↦ Φ θ x)) : HasCountablePointwiseDense (Φ '' S) := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨Φ '' (Subtype.val '' D), image_mono (by rintro _ ⟨⟨_, hs⟩, _, rfl⟩; exact hs),
    (hD_cnt.image _).image Φ, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨θ, hθ⟩)
  exact ⟨fun k ↦ Φ (u k).val, fun k ↦ mem_image_of_mem Φ (mem_image_of_mem _ (hu_mem k)),
    fun x ↦ (hcont x).continuousAt.tendsto.comp
      (continuous_subtypeVal.continuousAt.tendsto.comp hu_tend)⟩

section FunctionalInvariance
variable {α κ : Type*} [Fintype κ]

private lemma tendsto_empiricalExpectation {x : κ → α} {f : α → ℝ} {u : ℕ → α → ℝ}
    (hlim : ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) :
    Tendsto (fun k ↦ empiricalExpectation x (u k)) atTop (𝓝 (empiricalExpectation x f)) := by
  simp_rw [empiricalExpectation_def]
  exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hlim (x i))

private lemma tendsto_integral_of_bdd [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P]
    {C : ℝ} {u : ℕ → α → ℝ} {f : α → ℝ} (hm_u : ∀ k, Measurable (u k))
    (hbdd_u : ∀ k z, |u k z| ≤ C) (hlim : ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) :
    Tendsto (fun k ↦ ∫ z, u k z ∂P) atTop (𝓝 (∫ z, f z ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun k ↦ (hm_u k).aestronglyMeasurable)
    (integrable_const C) (fun k ↦ ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd_u k z))
    (ae_of_all P hlim)

private lemma sSup_eq_of_pointwise_approx {ℱ₀ ℱ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    (q : (α → ℝ) → ℝ) (hbdd : BddAbove (q '' ℱ))
    (happrox : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      Tendsto (fun k ↦ q (u k)) atTop (𝓝 (q f))) :
    sSup (q '' ℱ) = sSup (q '' ℱ₀) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne; · simp [subset_empty_iff.mp hsub]
  have hne₀ : ℱ₀.Nonempty := let ⟨f, hf⟩ := hne; let ⟨u, hu, _⟩ := happrox f hf; ⟨u 0, hu 0⟩
  have hbdd₀ : BddAbove (q '' ℱ₀) := hbdd.mono (image_mono hsub)
  refine le_antisymm (csSup_le (hne.image q) ?_)
    (csSup_le_csSup hbdd (hne₀.image q) (image_mono hsub))
  rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu, hlim⟩ := happrox f hf
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ le_csSup hbdd₀ (mem_image_of_mem q (hu k)))

private lemma abs_emp_sub_int_le_two_mul [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {C : ℝ} (hC : 0 ≤ C) {g : α → ℝ} (hg : Measurable g)
    (hbdd : ∀ z, |g z| ≤ C) (x : κ → α) :
    |empiricalExpectation x g - ∫ z, g z ∂P| ≤ 2 * C := by
  have hint : Integrable g P :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all P fun z ↦ by simpa using hbdd z)
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp only [empiricalExpectation_of_isEmpty, zero_sub, abs_neg]
    calc |∫ z, g z ∂P| ≤ ∫ z, |g z| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
      _ ≤ ∫ _ : α, C ∂P := integral_mono hint.abs (integrable_const C) hbdd
      _ = C := by simp
      _ ≤ 2 * C := by linarith
  · exact abs_empiricalExpectation_sub_integral_le_of_osc P hint
      (fun a b ↦ by linarith [abs_sub (g a) (g b), hbdd a, hbdd b]) x

private lemma abs_rad_sum_le_of_bdd {x : κ → α} {B : ℝ} (hB : 0 ≤ B) {g : α → ℝ}
    (hbdd : ∀ i, |g (x i)| ≤ B) (ε : κ → ℤˣ) :
    |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)| ≤ B := by
  rcases isEmpty_or_nonempty κ with hκ | hκ; · simpa [Fintype.card_eq_zero] using hB
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hp.le)).trans ?_
  calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, |((ε i : ℤ) : ℝ) * g (x i)|
      ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ _i : κ, B := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hp.le)
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hbdd i]
    _ = B := by simp [hp.ne']

/-- Two-sided empirical supremum discrepancy agrees on any pointwise-dense subclass for uniformly
bounded measurable classes. -/
theorem empiricalSupDiscrepancy_eq_of_pointwiseDense [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) (x : κ → α) :
    empiricalSupDiscrepancy P ℱ x = empiricalSupDiscrepancy P ℱ₀ x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩; · simp [subset_empty_iff.mp hsub]
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbdd f₀ hf₀ a₀)
  rw [empiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def]
  refine sSup_eq_of_pointwise_approx hsub _
    ⟨2 * C, fun _ ⟨g, hg, h⟩ ↦ h ▸ abs_emp_sub_int_le_two_mul hC (hmeas g hg) (hbdd g hg) x⟩
    fun f hf ↦ ?_
  obtain ⟨u, hu, hlim⟩ := hdense f hf
  exact ⟨u, hu, ((tendsto_empiricalExpectation hlim).sub (tendsto_integral_of_bdd
    (fun k ↦ hmeas _ (hsub (hu k))) (fun k ↦ hbdd _ (hsub (hu k))) hlim)).abs⟩

/-- One-sided empirical supremum excess agrees on any pointwise-dense subclass for uniformly
bounded measurable classes. -/
theorem empiricalSupExcess_eq_of_pointwiseDense [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) (x : κ → α) :
    empiricalSupExcess P ℱ x = empiricalSupExcess P ℱ₀ x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩; · simp [subset_empty_iff.mp hsub]
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbdd f₀ hf₀ a₀)
  rw [empiricalSupExcess_def, empiricalSupExcess_def]
  refine sSup_eq_of_pointwise_approx hsub _
    ⟨2 * C, fun _ ⟨g, hg, h⟩ ↦
      h ▸ (le_abs_self _).trans (abs_emp_sub_int_le_two_mul hC (hmeas g hg) (hbdd g hg) x)⟩
    fun f hf ↦ ?_
  obtain ⟨u, hu, hlim⟩ := hdense f hf
  exact ⟨u, hu, (tendsto_empiricalExpectation hlim).sub (tendsto_integral_of_bdd
    (fun k ↦ hmeas _ (hsub (hu k))) (fun k ↦ hbdd _ (hsub (hu k))) hlim)⟩

/-- One-sided empirical Rademacher complexity agrees on any pointwise-dense subclass for uniformly
bounded classes. -/
theorem empiricalRademacherComplexity_eq_of_pointwiseDense {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) (x : κ → α) :
    empiricalRademacherComplexity ℱ x = empiricalRademacherComplexity ℱ₀ x := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ; · simp
  obtain ⟨i₀⟩ := hκ; simp_rw [empiricalRademacherComplexity_def]
  refine Finset.expect_congr rfl fun ε _ ↦ sSup_eq_of_pointwise_approx hsub _ ?_ fun f hf ↦ ?_
  · rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩; · simp
    have hC : 0 ≤ C := (abs_nonneg _).trans (hbdd f₀ hf₀ (x i₀))
    exact ⟨C, fun _ ⟨g, hg, h⟩ ↦
      h ▸ (le_abs_self _).trans (abs_rad_sum_le_of_bdd hC (fun i ↦ hbdd g hg (x i)) ε)⟩
  · obtain ⟨u, hu, hlim⟩ := hdense f hf
    exact ⟨u, hu, tendsto_const_nhds.mul
      (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul (hlim (x i)))⟩

/-- Two-sided empirical Rademacher complexity agrees on any pointwise-dense subclass for uniformly
bounded classes. -/
theorem absEmpiricalRademacherComplexity_eq_of_pointwiseDense {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) (x : κ → α) :
    absEmpiricalRademacherComplexity ℱ x = absEmpiricalRademacherComplexity ℱ₀ x := by
  rw [absEmpiricalRademacherComplexity_eq_union_neg, absEmpiricalRademacherComplexity_eq_union_neg]
  refine empiricalRademacherComplexity_eq_of_pointwiseDense
    (union_subset_union hsub (image_mono hsub)) (C := C) ?_ ?_ x
  · rintro h (hh | ⟨f, hf, rfl⟩) z; exacts [hbdd h hh z, (abs_neg _).trans_le (hbdd f hf z)]
  · rintro h (hh | ⟨f, hf, rfl⟩)
    · obtain ⟨u, hu, hlim⟩ := hdense h hh; exact ⟨u, fun k ↦ Or.inl (hu k), hlim⟩
    · obtain ⟨u, hu, hlim⟩ := hdense f hf
      exact ⟨fun k ↦ -u k, fun k ↦ Or.inr (mem_image_of_mem _ (hu k)), fun z ↦ (hlim z).neg⟩

omit [Fintype κ] in
/-- One-sided population Rademacher complexity agrees on any pointwise-dense subclass for uniformly
bounded classes. -/
theorem populationRademacherComplexity_eq_of_pointwiseDense [MeasurableSpace α] (P : Measure α)
    (κ : Type*) [Fintype κ] {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ) {C : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) :
    populationRademacherComplexity κ P ℱ = populationRademacherComplexity κ P ℱ₀ := by
  simp_rw [populationRademacherComplexity_def,
    empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hdense]

omit [Fintype κ] in
/-- Two-sided population Rademacher complexity agrees on any pointwise-dense subclass for uniformly
bounded classes. -/
theorem absPopulationRademacherComplexity_eq_of_pointwiseDense [MeasurableSpace α] (P : Measure α)
    (κ : Type*) [Fintype κ] {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ) {C : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) :
    absPopulationRademacherComplexity κ P ℱ = absPopulationRademacherComplexity κ P ℱ₀ := by
  simp_rw [absPopulationRademacherComplexity_def,
    absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hdense]

end FunctionalInvariance
end PointwiseSeparable

/-! ### 3. Two-Sided PAC Rademacher Generalization Bounds -/
section PACGeneralization

/-- When `0 ∈ ℱ`, two-sided empirical Rademacher complexity is at most twice the one-sided
empirical Rademacher complexity. -/
theorem absEmpiricalRademacherComplexity_le_two_mul_of_zero_mem {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℱ) {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    (x : κ → α) :
    absEmpiricalRademacherComplexity ℱ x ≤ 2 * empiricalRademacherComplexity ℱ x := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ; · simp
  obtain ⟨i₀⟩ := hκ
  let rad : (κ → ℤˣ) → (α → ℝ) → ℝ :=
    fun ε f ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbdd 0 h0 (x i₀))
  have hbd : ∀ ε, BddAbove ((fun f ↦ rad ε f) '' ℱ) := fun ε ↦ ⟨C, fun _ ⟨f, hf, h⟩ ↦
    h ▸ (le_abs_self _).trans (abs_rad_sum_le_of_bdd hC (fun i ↦ hbdd f hf (x i)) ε)⟩
  have hpos_sup : ∀ ε, 0 ≤ sSup ((fun f ↦ rad ε f) '' ℱ) := fun ε ↦
    (show rad ε 0 = 0 by simp [rad]).symm.le.trans (le_csSup (hbd ε) (mem_image_of_mem _ h0))
  have hpt : ∀ ε, sSup ((fun f ↦ |rad ε f|) '' ℱ) ≤
      sSup ((fun f ↦ rad ε f) '' ℱ) + sSup ((fun f ↦ rad (-ε) f) '' ℱ) := fun ε ↦
    csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) <| by
      rintro _ ⟨f, hf, rfl⟩
      have hneg : -rad ε f = rad (-ε) f := by simp [rad, Finset.sum_neg_distrib, mul_neg]
      exact abs_le'.mpr
        ⟨(le_csSup (hbd ε) (mem_image_of_mem _ hf)).trans (le_add_of_nonneg_right (hpos_sup (-ε))),
         hneg ▸ (le_csSup (hbd (-ε)) (mem_image_of_mem _ hf)).trans
           (le_add_of_nonneg_left (hpos_sup ε))⟩
  rw [absEmpiricalRademacherComplexity_def, empiricalRademacherComplexity_def]
  have hexp_le := Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt ε
  have hneg_exp : (𝔼 ε : κ → ℤˣ, sSup ((fun f ↦ rad (-ε) f) '' ℱ)) =
      𝔼 ε : κ → ℤˣ, sSup ((fun f ↦ rad ε f) '' ℱ) :=
    Fintype.expect_equiv (Equiv.neg (κ → ℤˣ)) _ _ fun _ ↦ rfl
  rwa [Finset.expect_add_distrib, hneg_exp, ← two_mul] at hexp_le

/-- When `0 ∈ ℱ`, two-sided population Rademacher complexity is at most twice the one-sided
population Rademacher complexity. -/
theorem absPopulationRademacherComplexity_le_two_mul_of_zero_mem {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (κ : Type*) [Fintype κ] {ℱ : Set (α → ℝ)}
    (h0 : (0 : α → ℝ) ∈ ℱ) (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) :
    absPopulationRademacherComplexity κ P ℱ ≤ 2 * populationRademacherComplexity κ P ℱ := by
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P; obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbdd 0 h0 a₀)
  rw [absPopulationRademacherComplexity_eq_of_pointwiseDense P κ hsub hbdd hlim,
    populationRademacherComplexity_eq_of_pointwiseDense P κ hsub hbdd hlim,
    absPopulationRademacherComplexity_def, populationRademacherComplexity_def, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ absEmpiricalRademacherComplexity_nonneg _ _)
    ((integrable_empiricalRademacherComplexity_of_bdd P hcnt (fun f hf ↦ hmeas f (hsub hf)) hC
      (fun f hf ↦ hbdd f (hsub hf))).const_mul 2) (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x,
    ← absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
  exact absEmpiricalRademacherComplexity_le_two_mul_of_zero_mem h0 hbdd x

/-- Sharp McDiarmid + symmetrization tail bound for `empiricalSupDiscrepancy` on uniformly
bounded pointwise-separable classes. -/
theorem measureReal_empiricalSupDiscrepancy_ge_two_mul_absRad_add_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {𝒢 : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g) {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α |
          2 * absPopulationRademacherComplexity (Fin n) P 𝒢 + t ≤ empiricalSupDiscrepancy P 𝒢 x} ≤
      Real.exp (-(n : ℝ) * t ^ 2 / (2 * C ^ 2)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
  have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hmeas g (hsub hg)
  have hbd₀ : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ C := fun g hg ↦ hbdd g (hsub hg)
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) P hcnt hm₀ hC.le hbd₀
  have hmc := measureReal_empiricalSupDiscrepancy_sub_ge_le_of_bdd (κ := Fin n) P hcnt hm₀ hC hbd₀
    ht
  have heq_disc := empiricalSupDiscrepancy_eq_of_pointwiseDense (κ := Fin n) P hsub hmeas hbdd hlim
  have heq_rad := absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim
  have hset : {x : Fin n → α |
      2 * absPopulationRademacherComplexity (Fin n) P 𝒢 + t ≤ empiricalSupDiscrepancy P 𝒢 x} ⊆
      {x : Fin n → α | t ≤ empiricalSupDiscrepancy P 𝒢₀ x -
        ∫ y, empiricalSupDiscrepancy P 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ P)} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, heq_disc, heq_rad] at hx ⊢; linarith
  exact ((measureReal_mono hset).trans hmc).trans_eq (by simp [Fintype.card_fin])

/-- Sharp high-probability PAC generalization bound with `C * √(2 * log (1 / δ) / n)`. -/
theorem measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {𝒢 : Set (α → ℝ)} (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupDiscrepancy P 𝒢 x ≤
        2 * absPopulationRademacherComplexity (Fin n) P 𝒢 +
          C * √(2 * Real.log (1 / δ) / (n : ℝ))} := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · have h_zero : ∀ x : Fin n → α, empiricalSupDiscrepancy P 𝒢 x = 0 := fun x ↦ by
      refine le_antisymm ?_ (empiricalSupDiscrepancy_nonneg _ _ _)
      rw [empiricalSupDiscrepancy_def]
      rcases 𝒢.eq_empty_or_nonempty with rfl | hne; · simp
      refine csSup_le (hne.image _) ?_; rintro _ ⟨g, hg, rfl⟩
      have hg0 : g = 0 := funext fun z ↦ abs_nonpos_iff.mp (hbdd g hg z); simp [hg0]
    have hrad0 : absPopulationRademacherComplexity (Fin n) P 𝒢 = 0 := by
      rw [absPopulationRademacherComplexity_def]
      have h0 : ∀ x : Fin n → α, absEmpiricalRademacherComplexity 𝒢 x = 0 := fun x ↦ le_antisymm
        (absEmpiricalRademacherComplexity_le_of_bdd le_rfl fun g hg i ↦ hbdd g hg (x i))
        (absEmpiricalRademacherComplexity_nonneg _ _)
      simp [h0]
    have huniv : {x : Fin n → α | empiricalSupDiscrepancy P 𝒢 x ≤
        2 * absPopulationRademacherComplexity (Fin n) P 𝒢 +
          0 * √(2 * Real.log (1 / δ) / (n : ℝ))} = Set.univ := by ext x; simp [h_zero x, hrad0]
    rw [huniv, probReal_univ]; linarith
  · let t : ℝ := C * √(2 * Real.log (1 / δ) / (n : ℝ))
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    have ht_nn : 0 ≤ t := mul_nonneg hC_pos.le (Real.sqrt_nonneg _)
    have hexp : Real.exp (-(n : ℝ) * t ^ 2 / (2 * C ^ 2)) = δ := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hC_ne : C ≠ 0 := hC_pos.ne'
      have harg : -(n : ℝ) * t ^ 2 / (2 * C ^ 2) = -Real.log (1 / δ) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog_nn) (by positivity))]
        field_simp
      rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ)]; field_simp
    exact measureReal_compl_ge_one_sub
      (fun x _ ↦ (le_total (empiricalSupDiscrepancy P 𝒢 x) _).elim Or.inl Or.inr)
      ((measureReal_empiricalSupDiscrepancy_ge_two_mul_absRad_add_le
        P hn hsep hmeas hC_pos hbdd ht_nn).trans_eq hexp)

/-- Paper-matched two-sided PAC Rademacher bound with `4 * C * √(2 * log (4 / δ) / n)`. -/
theorem measureReal_empiricalSupDiscrepancy_le_pac_ge {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {𝒢 : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupDiscrepancy P 𝒢 x ≤
        2 * absPopulationRademacherComplexity (Fin n) P 𝒢 +
          4 * C * √(2 * Real.log (4 / δ) / (n : ℝ))} := by
  have hsharp :=
    measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge P hn hsep hmeas hC hbdd hδ hδ1
  have hlog : Real.log (1 / δ) ≤ Real.log (4 / δ) :=
    Real.log_le_log (one_div_pos.mpr hδ) (div_le_div_of_nonneg_right (by norm_num) hδ.le)
  have hsqrt : C * √(2 * Real.log (1 / δ) / (n : ℝ)) ≤
      4 * C * √(2 * Real.log (4 / δ) / (n : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog zero_le_two) (Nat.cast_nonneg n))
    exact (mul_le_mul_of_nonneg_left h1 hC).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine hsharp.trans (measureReal_mono fun x hx ↦ ?_)
  have hx' : empiricalSupDiscrepancy P 𝒢 x ≤
      2 * absPopulationRademacherComplexity (Fin n) P 𝒢 +
        C * √(2 * Real.log (1 / δ) / (n : ℝ)) := by simpa only [Set.mem_ofPred_eq] using hx
  exact hx'.trans (add_le_add le_rfl hsqrt)

/-- Symmetric-class specialization (`-𝒢 = 𝒢`) matching the classical one-sided PAC Rademacher
generalization inequality. -/
theorem measureReal_empiricalSupDiscrepancy_le_pac_ge_of_neg_eq {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {𝒢 : Set (α → ℝ)}
    (hsym : (-·) '' 𝒢 = 𝒢) (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupDiscrepancy P 𝒢 x ≤
        2 * populationRademacherComplexity (Fin n) P 𝒢 +
          4 * C * √(2 * Real.log (4 / δ) / (n : ℝ))} := by
  have heq : absPopulationRademacherComplexity (Fin n) P 𝒢 =
      populationRademacherComplexity (Fin n) P 𝒢 := by
    simp_rw [absPopulationRademacherComplexity_def, populationRademacherComplexity_def,
      absEmpiricalRademacherComplexity_eq_of_neg_eq hsym]
  simpa only [heq] using
    measureReal_empiricalSupDiscrepancy_le_pac_ge P hn hsep hmeas hC hbdd hδ hδ1

end PACGeneralization

/-! ### 4. Uniform-Norm Covering Numbers and Truncated Dudley Chaining -/
section SupCovering

/-- A finite set `𝒩 : Finset (α → ℝ)` is an `Ω`-uniform `ε`-net for `ℱ` if every `f ∈ ℱ` lies
within `ε` in supremum norm on `Ω` of some `g ∈ 𝒩`. -/
def IsSupNet {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) (𝒩 : Finset (α → ℝ)) : Prop :=
  ∀ f ∈ ℱ, ∃ g ∈ 𝒩, ∀ x ∈ Ω, |f x - g x| ≤ ε

/-- Definitional expansion of `IsSupNet`. -/
lemma isSupNet_def {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) (𝒩 : Finset (α → ℝ)) :
    IsSupNet Ω ε ℱ 𝒩 = (∀ f ∈ ℱ, ∃ g ∈ 𝒩, ∀ x ∈ Ω, |f x - g x| ≤ ε) := rfl

/-- Characterization of `IsSupNet`. -/
@[simp] theorem isSupNet_iff {α : Type*} {Ω : Set α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {𝒩 : Finset (α → ℝ)} :
    IsSupNet Ω ε ℱ 𝒩 ↔ ∀ f ∈ ℱ, ∃ g ∈ 𝒩, ∀ x ∈ Ω, |f x - g x| ≤ ε := Iff.rfl

/-- An `Ω`-uniform `ε₁`-net is also an `ε₂`-net for `ε₁ ≤ ε₂`. -/
theorem IsSupNet.mono_eps {α : Type*} {Ω : Set α} {ε₁ ε₂ : ℝ} {ℱ : Set (α → ℝ)}
    {𝒩 : Finset (α → ℝ)} (h : IsSupNet Ω ε₁ ℱ 𝒩) (hle : ε₁ ≤ ε₂) : IsSupNet Ω ε₂ ℱ 𝒩 :=
  fun f hf ↦ let ⟨g, hg, hd⟩ := h f hf; ⟨g, hg, fun x hx ↦ (hd x hx).trans hle⟩

/-- An `Ω`-uniform `ε`-net for `𝒢` covers every subset `ℱ ⊆ 𝒢`. -/
theorem IsSupNet.mono_set {α : Type*} {Ω : Set α} {ε : ℝ} {ℱ 𝒢 : Set (α → ℝ)}
    {𝒩 : Finset (α → ℝ)} (h : IsSupNet Ω ε 𝒢 𝒩) (hsub : ℱ ⊆ 𝒢) : IsSupNet Ω ε ℱ 𝒩 :=
  fun f hf ↦ h f (hsub hf)

/-- The `Ω`-uniform `ε`-covering number of `ℱ`, valued in `ℕ∞`. -/
def supCoveringNumber {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) : ℕ∞ :=
  ⨅ (𝒩 : Finset (α → ℝ)) (_ : IsSupNet Ω ε ℱ 𝒩), (𝒩.card : ℕ∞)

/-- Definitional expansion of `supCoveringNumber`. -/
lemma supCoveringNumber_def {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    supCoveringNumber Ω ε ℱ =
      ⨅ (𝒩 : Finset (α → ℝ)) (_ : IsSupNet Ω ε ℱ 𝒩), (𝒩.card : ℕ∞) := rfl

/-- The uniform covering number of the empty class is `0`. -/
@[simp] theorem supCoveringNumber_empty {α : Type*} (Ω : Set α) (ε : ℝ) :
    supCoveringNumber Ω ε (∅ : Set (α → ℝ)) = 0 :=
  le_antisymm ((iInf₂_le (∅ : Finset (α → ℝ)) fun _ hf ↦ False.elim hf).trans (by simp))
    (OrderBot.bot_le _)

/-- Every `Ω`-uniform `ε`-net gives an upper bound on `supCoveringNumber Ω ε ℱ`. -/
theorem IsSupNet.supCoveringNumber_le_card {α : Type*} {Ω : Set α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {𝒩 : Finset (α → ℝ)} (h : IsSupNet Ω ε ℱ 𝒩) :
    supCoveringNumber Ω ε ℱ ≤ (𝒩.card : ℕ∞) := iInf₂_le 𝒩 h

/-- `supCoveringNumber Ω ε ℱ = 0` if and only if `ℱ = ∅`. -/
@[simp] theorem supCoveringNumber_eq_zero {α : Type*} {Ω : Set α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    supCoveringNumber Ω ε ℱ = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ supCoveringNumber_empty Ω ε⟩
  by_contra hne; obtain ⟨f, hf⟩ := Set.ne_empty_iff_nonempty.mp hne
  have h1 : (1 : ℕ∞) ≤ supCoveringNumber Ω ε ℱ := le_iInf₂ fun 𝒩 h𝒩 ↦ by
    obtain ⟨g, hg, _⟩ := h𝒩 f hf; exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩
  rw [h] at h1; exact not_lt_of_ge h1 (by decide)

/-- `0 < supCoveringNumber Ω ε ℱ` if and only if `ℱ.Nonempty`. -/
@[simp] theorem supCoveringNumber_pos_iff {α : Type*} {Ω : Set α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    0 < supCoveringNumber Ω ε ℱ ↔ ℱ.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, supCoveringNumber_eq_zero, ← ne_eq, Set.ne_empty_iff_nonempty]

/-- The uniform covering number of a singleton class for `0 ≤ ε` is `1`. -/
@[simp] theorem supCoveringNumber_singleton {α : Type*} (Ω : Set α) {ε : ℝ} (hε : 0 ≤ ε)
    (f : α → ℝ) : supCoveringNumber Ω ε ({f} : Set (α → ℝ)) = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun 𝒩 h𝒩 ↦ ?_)
  · refine (IsSupNet.supCoveringNumber_le_card (𝒩 := {f}) fun g hg ↦ ?_).trans (by simp)
    rw [mem_singleton_iff.mp hg]
    exact ⟨f, Finset.mem_singleton_self _, fun _ _ ↦ by simpa using hε⟩
  · obtain ⟨g, hg, _⟩ := h𝒩 f (mem_singleton f); exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩

/-- Antitonicity of `supCoveringNumber` in the radius `ε`. -/
theorem supCoveringNumber_anti {α : Type*} (Ω : Set α) {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂)
    (ℱ : Set (α → ℝ)) : supCoveringNumber Ω ε₂ ℱ ≤ supCoveringNumber Ω ε₁ ℱ :=
  le_iInf₂ fun _ h𝒩 ↦ (h𝒩.mono_eps hle).supCoveringNumber_le_card

/-- Monotonicity of `supCoveringNumber` in the function class `ℱ`. -/
theorem supCoveringNumber_mono_set {α : Type*} (Ω : Set α) (ε : ℝ) {ℱ 𝒢 : Set (α → ℝ)}
    (hsub : ℱ ⊆ 𝒢) : supCoveringNumber Ω ε ℱ ≤ supCoveringNumber Ω ε 𝒢 :=
  le_iInf₂ fun _ h𝒩 ↦ (h𝒩.mono_set hsub).supCoveringNumber_le_card

/-- Subadditivity of `supCoveringNumber` under binary unions. -/
theorem supCoveringNumber_union_le {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ 𝒢 : Set (α → ℝ)) :
    supCoveringNumber Ω ε (ℱ ∪ 𝒢) ≤ supCoveringNumber Ω ε ℱ + supCoveringNumber Ω ε 𝒢 := by
  classical
  rw [supCoveringNumber_def Ω ε ℱ, ENat.iInf₂_add]; refine le_iInf₂ fun 𝒩₁ h𝒩₁ ↦ ?_
  rw [supCoveringNumber_def Ω ε 𝒢, ENat.add_iInf₂]; refine le_iInf₂ fun 𝒩₂ h𝒩₂ ↦ ?_
  have hnet : IsSupNet Ω ε (ℱ ∪ 𝒢) (𝒩₁ ∪ 𝒩₂) := by
    rintro f (hf | hg)
    · obtain ⟨g, hg, hd⟩ := h𝒩₁ f hf; exact ⟨g, Finset.mem_union_left _ hg, hd⟩
    · obtain ⟨g, hg, hd⟩ := h𝒩₂ f hg; exact ⟨g, Finset.mem_union_right _ hg, hd⟩
  exact hnet.supCoveringNumber_le_card.trans (mod_cast Finset.card_union_le 𝒩₁ 𝒩₂)

/-- Extracting a finite `Ω`-uniform `ε`-net of cardinality at most `M` from
`supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal M`. -/
theorem exists_isSupNet_card_le_of_supCoveringNumber_le {α : Type*} {Ω : Set α} {ε : ℝ}
    {ℱ : Set (α → ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hle : supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal M) :
    ∃ 𝒩 : Finset (α → ℝ), IsSupNet Ω ε ℱ 𝒩 ∧ (𝒩.card : ℝ) ≤ M := by
  have hlt : supCoveringNumber Ω ε ℱ < ⊤ :=
    ENat.toENNReal_lt_top.mp (hle.trans_lt ENNReal.ofReal_lt_top)
  rw [supCoveringNumber_def] at hlt
  have hex : ∃ 𝒩 : Finset (α → ℝ), IsSupNet Ω ε ℱ 𝒩 := by
    by_contra hnone; push Not at hnone
    exact hlt.ne (iInf_eq_top.mpr fun 𝒩 ↦ iInf_eq_top.mpr fun h𝒩 ↦ False.elim (hnone 𝒩 h𝒩))
  have : Nonempty {𝒩 : Finset (α → ℝ) // IsSupNet Ω ε ℱ 𝒩} := ⟨⟨hex.choose, hex.choose_spec⟩⟩
  obtain ⟨⟨𝒩₀, h𝒩₀⟩, hmin⟩ :=
    ENat.exists_eq_iInf (fun 𝒩 : {𝒩 : Finset (α → ℝ) // IsSupNet Ω ε ℱ 𝒩} ↦ (𝒩.val.card : ℕ∞))
  refine ⟨𝒩₀, h𝒩₀, ?_⟩
  have hmin' : (𝒩₀.card : ℕ∞) = supCoveringNumber Ω ε ℱ := by
    rw [hmin, supCoveringNumber_def, iInf_subtype]
  have hle' : ((𝒩₀.card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    rw [← ENat.toENNReal_coe, hmin']; exact hle
  rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hM] at hle'

/-- Any uniform `ε`-net on `Ω` induces an external `ε`-cover in `EmpiricalL2 x` whenever
every sample coordinate lies in `Ω`. -/
theorem externalCoveringNumber_toEmpiricalL2_le_supCoveringNumber {α κ : Type*} [Fintype κ]
    {Ω : Set α} {x : κ → α} (hx : ∀ i, x i ∈ Ω) {ε : ℝ} (hε : 0 ≤ ε) (ℱ : Set (α → ℝ)) :
    Metric.externalCoveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) ≤
      supCoveringNumber Ω ε ℱ := by
  classical
  refine le_iInf₂ fun 𝒩 h𝒩 ↦ ?_
  have hC : Metric.IsCover (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)
      ((𝒩.image (toEmpiricalL2 x) : Finset (EmpiricalL2 x)) : Set (EmpiricalL2 x)) := by
    refine Metric.isCover_iff_subset_iUnion_closedBall.mpr fun _ ⟨f, hf, hEq⟩ ↦ ?_
    subst hEq; obtain ⟨g, hg, hbd⟩ := h𝒩 f hf
    refine Set.mem_iUnion₂.mpr
      ⟨toEmpiricalL2 x g, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg), ?_⟩
    rw [Metric.mem_closedBall, dist_toEmpiricalL2]
    rcases isEmpty_or_nonempty κ with hκ | hκ; · simp [empiricalL2Dist_of_isEmpty]
    have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    rw [empiricalL2Dist_def, empiricalExpectation_def, Real.coe_toNNReal ε hε]
    refine Real.sqrt_le_iff.mpr ⟨hε, ?_⟩
    calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (f (x i) - g (x i)) ^ 2
        ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ _i : κ, ε ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hp.le)
          exact sq_le_sq' (abs_le.mp (hbd (x i) (hx i))).1 (abs_le.mp (hbd (x i) (hx i))).2
      _ = ε ^ 2 := by simp [hp.ne']
  refine (Metric.IsCover.externalCoveringNumber_le_encard hC).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast Finset.card_image_le

end SupCovering

section TruncatedDudley

private lemma expect_fin_units_classical {n : ℕ} (f : (Fin n → ℤˣ) → ℝ) :
    (let _ := Classical.decEq (Fin n); 𝔼 ε : Fin n → ℤˣ, f ε) = 𝔼 ε : Fin n → ℤˣ, f ε :=
  congrArg (fun s : Finset (Fin n → ℤˣ) ↦ s.expect f) (by ext; simp)

private lemma expect_sup'_finset_pair_rademacher_le {α : Type*} {n : ℕ} (hn : 0 < n) {Ω : Set α}
    {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {P : Finset ((α → ℝ) × (α → ℝ))} (hP : P.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (hdist : ∀ p ∈ P, ∀ y ∈ Ω, |p.1 y - p.2 y| ≤ r) :
    (𝔼 ε : Fin n → ℤˣ, P.sup' hP
      (fun p ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * (p.1 (x i) - p.2 (x i)))) ≤
      r * √(2 * Real.log (P.card : ℝ)) / √(n : ℝ) := by
  let _ := Classical.decEq (Fin n → ℝ)
  let A : Finset (Fin n → ℝ) := P.image (fun p i ↦ p.1 (x i) - p.2 (x i))
  have hA : A.Nonempty := hP.image _
  have hR : ∀ a ∈ A, √(∑ i, (a i) ^ 2) ≤ r * √(n : ℝ) := fun a ha ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    have hsum : ∑ i : Fin n, (p.1 (x i) - p.2 (x i)) ^ 2 ≤ (n : ℝ) * r ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ (sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (hdist p hp (x i) (hx i)) 2)).trans_eq (by simp)
    exact (Real.sqrt_le_sqrt hsum).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hr, mul_comm])
  have hmass := expect_sup'_sum_rademacher_le hA (by positivity : 0 ≤ r * √(n : ℝ)) hR
  have hlog : Real.log (A.card : ℝ) ≤ Real.log (P.card : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_le.mpr Finset.card_image_le)
  have hsup_eq : ∀ ε : Fin n → ℤˣ,
      P.sup' hP (fun p ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * (p.1 (x i) - p.2 (x i))) =
        ((n : ℕ) : ℝ)⁻¹ * A.sup' hA (fun a ↦ ∑ i, ((ε i : ℤ) : ℝ) * a i) := fun ε ↦ by
    rw [← Finset.mul₀_sup' (inv_nonneg.mpr (Nat.cast_nonneg n)) _ P hP, Finset.sup'_image]; rfl
  simp_rw [hsup_eq, ← Finset.mul_expect]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_sqrt : (n : ℝ)⁻¹ * √(n : ℝ) = (√(n : ℝ))⁻¹ := by
    field_simp; exact Real.sq_sqrt hn_pos.le
  calc ((n : ℕ) : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ, A.sup' hA (fun a ↦ ∑ i, ((ε i : ℤ) : ℝ) * a i)
      ≤ ((n : ℕ) : ℝ)⁻¹ * (r * √(n : ℝ) * √(2 * Real.log (A.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hn_pos.le)
    _ ≤ ((n : ℕ) : ℝ)⁻¹ * (r * √(n : ℝ) * √(2 * Real.log (P.card : ℝ))) := by gcongr
    _ = r * √(2 * Real.log (P.card : ℝ)) / √(n : ℝ) := by
        rw [show ((n : ℕ) : ℝ)⁻¹ * (r * √(n : ℝ) * √(2 * Real.log (P.card : ℝ))) =
          ((n : ℝ)⁻¹ * √(n : ℝ)) * r * √(2 * Real.log (P.card : ℝ)) by ring, hinv_sqrt]; ring

private lemma dyadic_chain_step_bound {α : Type*} {n : ℕ} (hn : 0 < n) {Ω : Set α} {x : Fin n → α}
    (hx : ∀ i, x i ∈ Ω) {S : Finset (α → ℝ)} (hS : S.Nonempty)
    {C₀ C₁ : Finset (α → ℝ)} {π₀ π₁ : (α → ℝ) → (α → ℝ)}
    (hπ₀_mem : ∀ f ∈ S, π₀ f ∈ C₀) (hπ₁_mem : ∀ f ∈ S, π₁ f ∈ C₁)
    {r : ℝ} (hr : 0 ≤ r) (hlink : ∀ f ∈ S, ∀ y ∈ Ω, |π₀ f y - π₁ f y| ≤ 3 * r)
    {Nbound : ℝ} (hN_ge : 1 ≤ Nbound) (hC₀ : (C₀.card : ℝ) ≤ Nbound)
    (hC₁ : (C₁.card : ℝ) ≤ Nbound) :
    (𝔼 ε : Fin n → ℤˣ, S.sup' hS
      (fun f ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * (π₀ f (x i) - π₁ f (x i)))) ≤
      6 / √(n : ℝ) * (r * √(Real.log Nbound)) := by
  let _ := Classical.decEq ((α → ℝ) × (α → ℝ)); let _ := Classical.decEq (α → ℝ)
  let P : Finset ((α → ℝ) × (α → ℝ)) := S.image (fun f ↦ (π₀ f, π₁ f))
  have hP : P.Nonempty := Finset.Nonempty.image hS _
  have hP_sub : P ⊆ C₀ ×ˢ C₁ := by
    rintro p hp; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hπ₀_mem f hf, hπ₁_mem f hf⟩
  have hP_card : (P.card : ℝ) ≤ Nbound ^ 2 :=
    (Nat.cast_le.mpr (Finset.card_le_card hP_sub)).trans <| by
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul hC₀ hC₁ (Nat.cast_nonneg _) (by positivity)
  let evalP : (α → ℝ) × (α → ℝ) → (Fin n → ℤˣ) → ℝ :=
    fun p ε ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * (p.1 (x i) - p.2 (x i))
  have hmass := expect_sup'_finset_pair_rademacher_le hn hx hP (by positivity : 0 ≤ 3 * r)
    fun p hp y hy ↦ by obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp; exact hlink f hf y hy
  have hlog : Real.log (P.card : ℝ) ≤ 2 * Real.log Nbound :=
    (Real.log_le_log (Nat.cast_pos.mpr hP.card_pos) hP_card).trans_eq
      (by rw [Real.log_pow]; norm_num)
  calc (𝔼 ε : Fin n → ℤˣ, S.sup' hS
        (fun f ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * (π₀ f (x i) - π₁ f (x i))))
      ≤ 3 * r * √(2 * Real.log (P.card : ℝ)) / √(n : ℝ) :=
        (Finset.expect_le_expect fun ε _ ↦ Finset.sup'_le hS _ fun f hf ↦
          Finset.le_sup' (s := P) (fun p ↦ evalP p ε) (Finset.mem_image_of_mem _ hf)).trans hmass
    _ ≤ 3 * r * √(2 * (2 * Real.log Nbound)) / √(n : ℝ) := by gcongr
    _ = 6 / √(n : ℝ) * (r * √(Real.log Nbound)) := by
        rw [show 2 * (2 * Real.log Nbound) = 2 ^ 2 * Real.log Nbound by ring,
          Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]; ring

private lemma expect_sup'_le_dudley_truncated_finset {α : Type*} {n : ℕ} (hn : 0 < n)
    {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {S : Finset (α → ℝ)} (hS : S.Nonempty)
    {M : ℝ} (hM : 0 < M) (hbdd : ∀ f ∈ S, ∀ y ∈ Ω, |f y| ≤ M)
    {N : ℝ → ℝ} (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε (S : Set (α → ℝ)) ≤ ENNReal.ofReal (N ε))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδM : δ ≤ M)
    (hint : IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume δ M) :
    (𝔼 ε : Fin n → ℤˣ, S.sup' hS
      (fun f ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i))) ≤
      2 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) := by
  have hrad_le : ∀ (g : α → ℝ) {B : ℝ}, 0 ≤ B → (∀ i, |g (x i)| ≤ B) →
      ∀ ε : Fin n → ℤˣ, |((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)| ≤ B :=
    fun g B hB hg ε ↦ by simpa only [Fintype.card_fin] using abs_rad_sum_le_of_bdd hB hg ε
  have hint_nn : 0 ≤ ∫ ε in δ..M, √(Real.log (N ε)) :=
    intervalIntegral.integral_nonneg hδM fun _ _ ↦ Real.sqrt_nonneg _
  by_cases h2δM : M ≤ 2 * δ
  · exact (Finset.expect_le Finset.univ_nonempty fun ε _ ↦ Finset.sup'_le hS _ fun f hf ↦
      (le_abs_self _).trans ((hrad_le f hM.le (fun i ↦ hbdd f hf (x i) (hx i)) ε).trans h2δM)).trans
        (le_add_of_nonneg_right (by positivity))
  have h2δ_lt : 2 * δ < M := lt_of_not_ge h2δM
  obtain ⟨K, hrK_le, hM_lt⟩ : ∃ K : ℕ, 2 ^ (K + 1) * δ ≤ M ∧ M < 2 ^ (K + 2) * δ := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * δ) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1)).atTop_mul_const hδ_pos
    obtain ⟨m₀, hm₀⟩ := (tendsto_atTop.mp hpow (M + 1)).exists
    have hex : ∃ m : ℕ, M < (2 : ℝ) ^ (m + 1) * δ := ⟨m₀, by linarith⟩
    have hK_lt : M < (2 : ℝ) ^ (Nat.find hex + 1) * δ := Nat.find_spec hex
    have hK_pos : 0 < Nat.find hex := by
      by_contra h0; have hz : Nat.find hex = 0 := Nat.le_zero.mp (not_lt.mp h0)
      rw [hz] at hK_lt; simp only [zero_add, pow_one] at hK_lt; linarith
    have hmin := not_lt.mp (Nat.find_min hex (Nat.sub_lt hK_pos zero_lt_one))
    exact ⟨Nat.find hex - 1, hmin, by rwa [show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega]⟩
  let r : ℕ → ℝ := fun j ↦ 2 ^ (j + 1) * δ
  have hr_pos : ∀ j, 0 < r j := fun j ↦ by dsimp [r]; positivity
  have hr_lt_M : ∀ j < K, r j < M := fun j hj ↦
    (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega))
      hδ_pos).trans_le hrK_le
  let N_eff : ℕ → ℝ := fun j ↦ if j < K then N (r j) else if r K < M then N (r K) else 1
  have hN_eff_ge : ∀ j ≤ K, 1 ≤ N_eff j := fun j _ ↦ by
    dsimp [N_eff]; split_ifs with h1 h2
    · exact hN_ge (r j) ⟨hr_pos j, hr_lt_M j h1⟩
    · exact hN_ge (r K) ⟨hr_pos K, h2⟩
    · exact le_rfl
  let _ := Classical.decEq (α → ℝ)
  have hex_net : ∀ j : ℕ, ∃ C : Finset (α → ℝ), ∃ π : (α → ℝ) → (α → ℝ),
      (j ≤ K → (C.card : ℝ) ≤ N_eff j ∧ ∀ f ∈ S, π f ∈ C ∧ ∀ y ∈ Ω, |f y - π f y| ≤ r j) ∧
      (K < j → C = {0} ∧ ∀ f, π f = 0) := fun j ↦ by
    by_cases hj : j ≤ K
    · by_cases hj_top : j = K ∧ r K = M
      · refine ⟨{0}, fun _ ↦ 0,
          fun _ ↦ ⟨?_, fun f hf ↦ ⟨Finset.mem_singleton_self _, fun y hy ↦ ?_⟩⟩,
          fun h ↦ False.elim (not_lt_of_ge hj h)⟩
        · simp [N_eff, hj_top.1, hj_top.2]
        · simpa [hj_top.1, hj_top.2] using hbdd f hf y hy
      · have hltM : r j < M := hj.lt_or_eq.elim (hr_lt_M j) fun h ↦
          lt_of_le_of_ne (h ▸ hrK_le) fun heq ↦ hj_top ⟨h, h ▸ heq⟩
        have hNeff_eq : N_eff j = N (r j) := by
          dsimp [N_eff]; rcases hj.lt_or_eq with hlt | rfl; · simp [hlt]
          · simp [hltM]
        have hge1 : 1 ≤ N (r j) := hN_ge (r j) ⟨hr_pos j, hltM⟩
        obtain ⟨C, hC_net, hC_card⟩ := exists_isSupNet_card_le_of_supCoveringNumber_le
          (by linarith) (hN_cov (r j) ⟨hr_pos j, hltM⟩)
        have hex_π : ∀ f, ∃ g, f ∈ S → g ∈ C ∧ ∀ y ∈ Ω, |f y - g y| ≤ r j := fun f ↦
          if hf : f ∈ S then let ⟨g, hg, hd⟩ := hC_net f hf; ⟨g, fun _ ↦ ⟨hg, hd⟩⟩
          else ⟨0, fun h ↦ False.elim (hf h)⟩
        choose π hπ using hex_π
        exact ⟨C, π, fun _ ↦ ⟨hNeff_eq ▸ hC_card, fun f hf ↦ hπ f hf⟩,
          fun h ↦ False.elim (not_lt_of_ge hj h)⟩
    · exact ⟨{0}, fun _ ↦ 0, fun h ↦ False.elim (hj h), fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩
  choose C π hCπ_le hCπ_gt using hex_net
  let rad : (Fin n → ℤˣ) → (α → ℝ) → ℝ :=
    fun ε f ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)
  have htel : ∀ f ∈ S, ∀ ε, rad ε f =
      rad ε (f - π 0 f) + ∑ j ∈ Finset.range (K + 1), rad ε (π j f - π (j + 1) f) := by
    intro f _ ε
    have hK0 : ∀ y, π (K + 1) f y = 0 := fun y ↦ by
      rw [(hCπ_gt (K + 1) (Nat.lt_succ_self K)).2 f]; rfl
    have hrad_sum : ∀ m, (∑ j ∈ Finset.range m, rad ε (π j f - π (j + 1) f)) =
        rad ε (π 0 f) - rad ε (π m f) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, sub_add]; congr 1
        simp only [rad, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hrad_sum (K + 1), show rad ε (π (K + 1) f) = 0 from by simp [rad, hK0]]
    simp only [rad, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have hsup_pt : ∀ ε, S.sup' hS (rad ε) ≤
      2 * δ + ∑ j ∈ Finset.range (K + 1), S.sup' hS (fun f ↦ rad ε (π j f - π (j + 1) f)) := by
    intro ε; refine Finset.sup'_le hS _ fun f hf ↦ ?_
    have h0 : rad ε (f - π 0 f) ≤ 2 * δ := (le_abs_self _).trans <| by
      dsimp only [rad]; exact (hrad_le (f - π 0 f) (hr_pos 0).le
        (fun i ↦ ((hCπ_le 0 (Nat.zero_le K)).2 f hf).2 (x i) (hx i)) ε).trans_eq (by simp [r])
    rw [htel f hf ε]
    exact add_le_add h0 (Finset.sum_le_sum fun j _ ↦
      Finset.le_sup' (fun g ↦ rad ε (π j g - π (j + 1) g)) hf)
  have hexp_le : (𝔼 ε, S.sup' hS (rad ε)) ≤ 2 * δ +
      ∑ j ∈ Finset.range (K + 1), 𝔼 ε, S.sup' hS (fun f ↦ rad ε (π j f - π (j + 1) f)) :=
    (Finset.expect_le_expect fun ε _ ↦ hsup_pt ε).trans_eq (by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
        Finset.expect_sum_comm])
  have hchain_j : ∀ j ∈ Finset.range (K + 1),
      (𝔼 ε, S.sup' hS (fun f ↦ rad ε (π j f - π (j + 1) f))) ≤
        6 / √(n : ℝ) * (r j * √(Real.log (N_eff j))) := by
    intro j hj
    have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hC0 : ((C j).card : ℝ) ≤ N_eff j := (hCπ_le j hj_le).1
    have hC1 : ((C (j + 1)).card : ℝ) ≤ N_eff j := by
      rcases hj_le.lt_or_eq with hj_lt | rfl
      · have hNj : N_eff j = N (r j) := by dsimp [N_eff]; simp [hj_lt]
        have hrm : r j ≤ r (j + 1) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) hδ_pos.le
        refine (hCπ_le (j + 1) hj_lt).1.trans ?_; rw [hNj]; dsimp only [N_eff]
        split_ifs with hj1 hrK
        · exact hN_anti (hr_pos j) hrm (hr_lt_M (j + 1) hj1)
        · exact hN_anti (hr_pos j) ((show j + 1 = K by omega) ▸ hrm) hrK
        · exact hN_ge (r j) ⟨hr_pos j, hr_lt_M j hj_lt⟩
      · rw [(hCπ_gt (j + 1) (Nat.lt_succ_self j)).1]; simpa using hN_eff_ge j le_rfl
    have hlink : ∀ f ∈ S, ∀ y ∈ Ω, |π j f y - π (j + 1) f y| ≤ 3 * r j := fun f hf y hy ↦ by
      have hj_bd := ((hCπ_le j hj_le).2 f hf).2 y hy
      rcases hj_le.lt_or_eq with hj_lt | rfl
      · have hj1_bd := ((hCπ_le (j + 1) hj_lt).2 f hf).2 y hy
        have h2r : r (j + 1) = 2 * r j := by dsimp [r]; ring
        calc |π j f y - π (j + 1) f y| ≤ |π j f y - f y| + |f y - π (j + 1) f y| := abs_sub_le ..
          _ = |f y - π j f y| + |f y - π (j + 1) f y| := by rw [abs_sub_comm]
          _ ≤ r j + 2 * r j := add_le_add hj_bd (h2r ▸ hj1_bd)
          _ = 3 * r j := by ring
      · rw [(hCπ_gt (j + 1) (Nat.lt_succ_self j)).2 f, Pi.zero_apply, sub_zero]
        have hM_2r : M ≤ 2 * r j := by
          dsimp [r]; linarith [show 2 ^ (j + 2) * δ = 2 * (2 ^ (j + 1) * δ) by ring]
        calc |π j f y| ≤ |π j f y - f y| + |f y| := by
              simpa [sub_add_cancel] using abs_add_le (π j f y - f y) (f y)
          _ = |f y - π j f y| + |f y| := by rw [abs_sub_comm]
          _ ≤ r j + M := add_le_add hj_bd (hbdd f hf y hy)
          _ ≤ 3 * r j := by linarith
    exact dyadic_chain_step_bound hn hx hS (fun f hf ↦ ((hCπ_le j hj_le).2 f hf).1)
      (fun f hf ↦ by
        rcases hj_le.lt_or_eq with hj_lt | rfl
        · exact ((hCπ_le (j + 1) hj_lt).2 f hf).1
        · rw [(hCπ_gt (j + 1) (Nat.lt_succ_self j)).1, (hCπ_gt (j + 1) (Nat.lt_succ_self j)).2 f]
          exact Finset.mem_singleton_self _)
      (hr_pos j).le hlink (hN_eff_ge j hj_le) hC0 hC1
  let I : ℕ → Set ℝ := fun j ↦ Set.Ioc (r j / 2) (r j)
  have hI_sub : ∀ j ∈ Finset.range (K + 1), I j ⊆ Set.Ioc δ M := fun j hj ε hε ↦ by
    have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hr_ge : δ ≤ r j / 2 := by
      have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have heq : r j / 2 = (2 : ℝ) ^ j * δ := by dsimp [r]; rw [pow_succ]; ring
      rw [heq]; nlinarith
    have hr_le : r j ≤ M := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hj_le 1)) hδ_pos.le).trans hrK_le
    exact ⟨hr_ge.trans_lt hε.1, hε.2.trans hr_le⟩
  have hI_int : IntegrableOn (fun ε ↦ √(Real.log (N ε))) (Set.Ioc δ M) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδM).mp hint
  have hI_term : ∀ j ∈ Finset.range (K + 1),
      r j * √(Real.log (N_eff j)) ≤ 2 * ∫ ε in I j, √(Real.log (N ε)) := fun j hj ↦ by
    have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj_top : j = K ∧ ¬ r K < M
    · have h1 : N_eff j = 1 := by simp [N_eff, hj_top.1, hj_top.2]
      rw [h1, Real.log_one, Real.sqrt_zero, mul_zero]
      exact mul_nonneg zero_le_two
        (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _)
    · have hltM : r j < M := hj_le.lt_or_eq.elim (hr_lt_M j) fun h ↦ by
        subst h; exact lt_of_le_of_ne hrK_le fun heq ↦ hj_top ⟨rfl, not_lt.mpr heq.ge⟩
      have hNeff_eq : N_eff j = N (r j) := by
        dsimp [N_eff]; rcases hj_le.lt_or_eq with hlt | rfl; · simp [hlt]
        · simp [hltM]
      have hmono : ∫ _ in I j, √(Real.log (N (r j))) ≤ ∫ ε in I j, √(Real.log (N ε)) :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hI_int.mono_set (hI_sub j hj)) measurableSet_Ioc fun ε hε ↦ Real.sqrt_le_sqrt
            (Real.log_le_log (by linarith [hN_ge (r j) ⟨hr_pos j, hltM⟩])
              (hN_anti (lt_trans (by positivity) hε.1) hε.2 hltM))
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [hr_pos j]), smul_eq_mul]
        at hmono
      rw [hNeff_eq, show r j * √(Real.log (N (r j))) =
        2 * ((r j - r j / 2) * √(Real.log (N (r j)))) by ring]
      exact mul_le_mul_of_nonneg_left hmono zero_le_two
  have hI_disj : ((Finset.range (K + 1) : Set ℕ)).Pairwise (Function.onFun Disjoint I) := by
    have haux : ∀ a b : ℕ, a < b → Disjoint (I a) (I b) := fun a b hab ↦
      Set.disjoint_left.mpr fun ε hεa hεb ↦ by
        have hbd : r a ≤ r b / 2 := by
          have hp : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
          have heq : r b / 2 = (2 : ℝ) ^ b * δ := by dsimp [r]; rw [pow_succ]; ring
          dsimp [r]; rw [heq]; nlinarith
        linarith [hεa.2, hεb.1]
    intro j₁ _ j₂ _ hne
    exact (lt_or_gt_of_ne hne).elim (haux j₁ j₂) fun hgt ↦ (haux j₂ j₁ hgt).symm
  have hsum_int : (∑ j ∈ Finset.range (K + 1), r j * √(Real.log (N_eff j))) ≤
      2 * ∫ ε in δ..M, √(Real.log (N ε)) := by
    calc (∑ j ∈ Finset.range (K + 1), r j * √(Real.log (N_eff j)))
        ≤ 2 * ∑ j ∈ Finset.range (K + 1), ∫ ε in I j, √(Real.log (N ε)) :=
          (Finset.sum_le_sum hI_term).trans_eq (Finset.mul_sum _ _ _).symm
      _ = 2 * ∫ ε in ⋃ j ∈ Finset.range (K + 1), I j, √(Real.log (N ε)) := by
          rw [integral_biUnion_finset (Finset.range (K + 1)) (fun _ _ ↦ measurableSet_Ioc)
            hI_disj (fun j hj ↦ hI_int.mono_set (hI_sub j hj))]
      _ ≤ 2 * ∫ ε in Set.Ioc δ M, √(Real.log (N ε)) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hI_int
            (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (Set.iUnion₂_subset hI_sub).eventuallySubset)
            zero_le_two
      _ = 2 * ∫ ε in δ..M, √(Real.log (N ε)) := by rw [intervalIntegral.integral_of_le hδM]
  calc (𝔼 ε, S.sup' hS (rad ε))
      ≤ 2 * δ + ∑ j ∈ Finset.range (K + 1), 𝔼 ε, S.sup' hS (fun f ↦ rad ε (π j f - π (j + 1) f)) :=
        hexp_le
    _ ≤ 2 * δ + ∑ j ∈ Finset.range (K + 1), 6 / √(n : ℝ) * (r j * √(Real.log (N_eff j))) :=
        add_le_add le_rfl (Finset.sum_le_sum hchain_j)
    _ = 2 * δ + (6 / √(n : ℝ)) * ∑ j ∈ Finset.range (K + 1), r j * √(Real.log (N_eff j)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * δ + (6 / √(n : ℝ)) * (2 * ∫ ε in δ..M, √(Real.log (N ε))) := by gcongr
    _ = 2 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) := by ring

private lemma expect_sup'_le_dudley_truncated_finset_of_le {α : Type*} {n : ℕ} (hn : 0 < n)
    {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {S : Finset (α → ℝ)} (hS : S.Nonempty)
    {M : ℝ} (hM : 0 < M) (hbdd : ∀ f ∈ S, ∀ y ∈ Ω, |f y| ≤ M)
    {N : ℝ → ℝ} (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε (S : Set (α → ℝ)) ≤ ENNReal.ofReal (N ε))
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδM : δ ≤ M)
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M) :
    (𝔼 ε : Fin n → ℤˣ, S.sup' hS
      (fun f ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i))) ≤
      2 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) := by
  rcases eq_or_lt_of_le hδ_nn with rfl | hδ_pos
  · let δm : ℕ → ℝ := fun m ↦ M / 2 ^ (m + 2)
    have hδm_pos : ∀ m, 0 < δm m := fun m ↦ by dsimp [δm]; positivity
    have hδm_le : ∀ m, δm m ≤ M := fun m ↦ div_le_self hM.le (one_le_pow₀ (by norm_num))
    have hstep : ∀ m, (𝔼 ε : Fin n → ℤˣ, S.sup' hS
          (fun f ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i))) ≤
        2 * δm m + (12 / √(n : ℝ)) * ∫ ε in δm m..M, √(Real.log (N ε)) := fun m ↦
      expect_sup'_le_dudley_truncated_finset hn hx hS hM hbdd hN_anti hN_ge hN_cov
        (hδm_pos m) (hδm_le m) (hint (δm m) ⟨(hδm_pos m).le, hδm_le m⟩)
    have hδm_tend : Tendsto δm atTop (𝓝 0) := by
      have hp : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 2)
      simpa [δm, div_eq_mul_inv, one_div] using hp.const_mul M
    have hcont : ContinuousOn (fun t ↦ ∫ ε in t..M, √(Real.log (N ε))) (Icc 0 M) := by
      have h0M := (intervalIntegral.continuousOn_primitive_interval'
        (hint 0 ⟨le_rfl, hM.le⟩) right_mem_uIcc).neg.congr fun t _ ↦
          intervalIntegral.integral_symm M t
      rwa [uIcc_of_le hM.le] at h0M
    have hint_tend : Tendsto (fun m ↦ ∫ ε in δm m..M, √(Real.log (N ε))) atTop
        (𝓝 (∫ ε in (0 : ℝ)..M, √(Real.log (N ε)))) :=
      (hcont.continuousWithinAt ⟨le_rfl, hM.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hδm_tend, Eventually.of_forall fun m ↦ ⟨(hδm_pos m).le, hδm_le m⟩⟩)
    exact (ge_of_tendsto ((hδm_tend.const_mul 2).add (hint_tend.const_mul (12 / √(n : ℝ))))
      (Eventually.of_forall hstep)).trans_eq (by ring)
  · exact expect_sup'_le_dudley_truncated_finset hn hx hS hM hbdd hN_anti hN_ge hN_cov
      hδ_pos hδM (hint δ ⟨hδ_nn, hδM⟩)

private lemma tendsto_sup'_range {ι : Type*} (u : ℕ → ι) (φ : ι → ℝ)
    (hbdd : BddAbove (range fun k ↦ φ (u k))) :
    Tendsto (fun m : ℕ ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun k ↦ φ (u k))
      atTop (𝓝 (sSup (range fun k ↦ φ (u k)))) :=
  tendsto_atTop_isLUB (fun _ _ hmn ↦ Finset.sup'_mono (fun k ↦ φ (u k))
    (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one)
    ⟨by rintro _ ⟨m, rfl⟩; exact (Finset.sup'_le_iff _ _).mpr fun k _ ↦ le_csSup hbdd ⟨k, rfl⟩,
     fun _ hb ↦ csSup_le (range_nonempty _) fun _ ⟨k, h⟩ ↦ h ▸ (Finset.le_sup' (fun m ↦ φ (u m))
       (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hb ⟨k, rfl⟩)⟩

/-- Exact `(2, 12)` one-sided truncated $L^\infty$ Dudley entropy integral bound for
`empiricalRademacherComplexity`. -/
theorem empiricalRademacherComplexity_le_two_mul_dudley_truncated {α : Type*} {n : ℕ} (hn : 0 < n)
    {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty)
    (hsep : HasCountablePointwiseDense ℱ) {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδM : δ ≤ M)
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M) :
    empiricalRademacherComplexity ℱ x ≤
      2 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep
  have hne₀ : ℱ₀.Nonempty := let ⟨f, hf⟩ := hne; let ⟨u, hu, _⟩ := hdense f hf; ⟨u 0, hu 0⟩
  have hrad_eq : empiricalRademacherComplexity ℱ x = empiricalRademacherComplexity ℱ₀ x := by
    let _ := Classical.decEq (Fin n); simp_rw [empiricalRademacherComplexity_def]
    refine Finset.expect_congr rfl fun ε _ ↦ sSup_eq_of_pointwise_approx hsub _ ?_ fun f hf ↦ ?_
    · exact ⟨M, fun _ ⟨g, hg, h⟩ ↦ h ▸ (le_abs_self _).trans
        (abs_rad_sum_le_of_bdd hM.le (fun i ↦ hbdd g hg (x i) (hx i)) ε)⟩
    · obtain ⟨u, hu, hlim⟩ := hdense f hf
      exact ⟨u, hu, tendsto_const_nhds.mul
        (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul (hlim (x i)))⟩
  rw [hrad_eq]; let _ := Classical.decEq (α → ℝ); obtain ⟨g, hg_eq⟩ := hcnt.exists_eq_range hne₀
  let S : ℕ → Finset (α → ℝ) := fun m ↦ (Finset.range (m + 1)).image g
  have hS_ne : ∀ m, (S m).Nonempty := fun _ ↦ Finset.Nonempty.image Finset.nonempty_range_add_one g
  have hS_sub : ∀ m, (S m : Set (α → ℝ)) ⊆ ℱ := fun m _ hf ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf; exact hsub (hg_eq ▸ mem_range_self k)
  have hstep : ∀ m, (𝔼 ε : Fin n → ℤˣ, (S m).sup' (hS_ne m)
        (fun f ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i))) ≤
      2 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) := fun m ↦
    expect_sup'_le_dudley_truncated_finset_of_le hn hx (hS_ne m) hM
      (fun f hf ↦ hbdd f (hS_sub m hf)) hN_anti hN_ge
      (fun ε hε ↦ (ENat.toENNReal_mono (supCoveringNumber_mono_set Ω ε (hS_sub m))).trans
        (hN_cov ε hε)) hδ_nn hδM hint
  let rad : (Fin n → ℤˣ) → (α → ℝ) → ℝ :=
    fun ε f ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)
  have htend_ε : ∀ ε : Fin n → ℤˣ,
      Tendsto (fun m ↦ (S m).sup' (hS_ne m) (rad ε)) atTop (𝓝 (sSup (rad ε '' ℱ₀))) := fun ε ↦ by
    have hsup_eq : (fun m : ℕ ↦ (S m).sup' (hS_ne m) (rad ε)) = fun m ↦
        (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun k ↦ rad ε (g k) :=
      funext fun m ↦ by simp [S, Finset.sup'_image]
    have himg_eq : rad ε '' ℱ₀ = range fun k ↦ rad ε (g k) := by rw [hg_eq, ← range_comp]; rfl
    rw [hsup_eq, himg_eq]
    refine tendsto_sup'_range g (rad ε) ⟨M, fun _ ⟨k, hk⟩ ↦ hk ▸ (le_abs_self _).trans ?_⟩
    simpa only [rad, Fintype.card_fin] using abs_rad_sum_le_of_bdd hM.le
      (fun i ↦ hbdd (g k) (hsub (hg_eq ▸ mem_range_self k)) (x i) (hx i)) ε
  have htend : Tendsto (fun m ↦ 𝔼 ε : Fin n → ℤˣ, (S m).sup' (hS_ne m) (rad ε)) atTop
      (𝓝 (empiricalRademacherComplexity ℱ₀ x)) := by
    rw [empiricalRademacherComplexity_def]
    have hfin := (expect_fin_units_classical (fun ε ↦ sSup (rad ε '' ℱ₀))).symm
    simp only [rad, Fintype.card_fin] at hfin ⊢
    rw [← hfin, Fintype.expect_eq_sum_div_card]; simp_rw [Fintype.expect_eq_sum_div_card]
    exact (tendsto_finsetSum Finset.univ fun ε _ ↦ htend_ε ε).div_const _
  exact le_of_tendsto htend (Eventually.of_forall hstep)

/-- Standard `(4, 12)` one-sided truncated $L^\infty$ Dudley entropy integral bound for
`empiricalRademacherComplexity`. -/
theorem empiricalRademacherComplexity_le_dudley_truncated {α : Type*} {n : ℕ} (hn : 0 < n)
    {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty)
    (hsep : HasCountablePointwiseDense ℱ) {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδM : δ ≤ M)
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M) :
    empiricalRademacherComplexity ℱ x ≤
      4 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) :=
  (empiricalRademacherComplexity_le_two_mul_dudley_truncated hn hx hne hsep hM hbdd hN_anti hN_ge
    hN_cov hδ_nn hδM hint).trans (add_le_add (by linarith) le_rfl)

private lemma populationRademacherComplexity_le_of_ae_mem {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} {Ω : Set α} (hΩ : P Ωᶜ = 0)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) {B : ℝ}
    (hpt : ∀ x : Fin n → α, (∀ i, x i ∈ Ω) → empiricalRademacherComplexity ℱ x ≤ B) :
    populationRademacherComplexity (Fin n) P ℱ ≤ B := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim,
    populationRademacherComplexity_def]
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  have hPnae : ∀ᵐ x ∂Pn, ∀ i : Fin n, x i ∈ Ω := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq.symm ▸ (mem_ae_iff.mpr hΩ))
  refine (integral_mono_ae (integrable_empiricalRademacherComplexity_of_bdd P hcnt
    (fun f hf ↦ hmeas f (hsub hf)) hC (fun f hf ↦ hbdd f (hsub hf))) (integrable_const B)
    (hPnae.mono fun x hx ↦ ?_)).trans_eq (by simp)
  rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]; exact hpt x hx

/-- Infimum-truncated `(4, 12)` one-sided Dudley bound for `empiricalRademacherComplexity`. -/
theorem empiricalRademacherComplexity_le_dudley_inf {α : Type*} {n : ℕ} (hn : 0 < n)
    {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty)
    (hsep : HasCountablePointwiseDense ℱ) {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M) :
    empiricalRademacherComplexity ℱ x ≤
      sInf ((fun δ ↦ 4 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε))) '' Icc 0 M) :=
  le_csInf (Set.Nonempty.image _ ⟨0, left_mem_Icc.mpr hM.le⟩) fun _ ⟨_, hδ, h⟩ ↦
    h ▸ empiricalRademacherComplexity_le_dudley_truncated hn hx hne hsep hM hbdd hN_anti hN_ge
      hN_cov hδ.1 hδ.2 hint

/-- Truncated `(4, 12)` one-sided Dudley bound for `populationRademacherComplexity`. -/
theorem populationRademacherComplexity_le_dudley_truncated {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {Ω : Set α} (hΩ : P Ωᶜ = 0)
    {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hC : 0 ≤ C) (hbdd_all : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    {M : ℝ} (hM : 0 < M) (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδM : δ ≤ M)
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M) :
    populationRademacherComplexity (Fin n) P ℱ ≤
      4 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) :=
  populationRademacherComplexity_le_of_ae_mem P hΩ hsep hmeas hC hbdd_all fun _ hx ↦
    empiricalRademacherComplexity_le_dudley_truncated hn hx hne hsep hM hbdd hN_anti hN_ge hN_cov
      hδ_nn hδM hint

/-- Infimum-truncated `(4, 12)` one-sided Dudley bound for `populationRademacherComplexity`. -/
theorem populationRademacherComplexity_le_dudley_inf {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {Ω : Set α} (hΩ : P Ωᶜ = 0)
    {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hC : 0 ≤ C) (hbdd_all : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    {M : ℝ} (hM : 0 < M) (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M) :
    populationRademacherComplexity (Fin n) P ℱ ≤
      sInf ((fun δ ↦ 4 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε))) '' Icc 0 M) :=
  le_csInf (Set.Nonempty.image _ ⟨0, left_mem_Icc.mpr hM.le⟩) fun _ ⟨_, hδ, h⟩ ↦
    h ▸ populationRademacherComplexity_le_dudley_truncated P hn hΩ hne hsep hmeas hC hbdd_all hM
      hbdd hN_anti hN_ge hN_cov hδ.1 hδ.2 hint

private lemma absEmpiricalRademacherComplexity_le_two_mul_on {α : Type*} {n : ℕ} {Ω : Set α}
    {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {ℱ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℱ) {M : ℝ}
    (hM : 0 < M) (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) :
    absEmpiricalRademacherComplexity ℱ x ≤ 2 * empiricalRademacherComplexity ℱ x := by
  classical
  let cut : (α → ℝ) → (α → ℝ) := fun f z ↦ if z ∈ Ω then f z else 0
  have himg : ∀ (φ : (α → ℝ) → ℝ), (∀ f, φ (cut f) = φ f) → φ '' (cut '' ℱ) = φ '' ℱ :=
    fun φ hφ ↦ by
      ext r; exact ⟨by rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, (hφ f).symm⟩,
        by rintro ⟨f, hf, rfl⟩; exact ⟨cut f, mem_image_of_mem cut hf, hφ f⟩⟩
  have hsum : ∀ (ε : Fin n → ℤˣ) (f : α → ℝ),
      ∑ i, ((ε i : ℤ) : ℝ) * cut f (x i) = ∑ i, ((ε i : ℤ) : ℝ) * f (x i) := fun ε f ↦
    Finset.sum_congr rfl fun i _ ↦ by dsimp [cut]; simp [hx i]
  have heq1 : absEmpiricalRademacherComplexity (cut '' ℱ) x =
      absEmpiricalRademacherComplexity ℱ x := by
    simp_rw [absEmpiricalRademacherComplexity_def]
    exact Finset.expect_congr rfl fun ε _ ↦ congrArg sSup (himg _ fun f ↦ by rw [hsum])
  have heq2 : empiricalRademacherComplexity (cut '' ℱ) x = empiricalRademacherComplexity ℱ x := by
    simp_rw [empiricalRademacherComplexity_def]
    exact Finset.expect_congr rfl fun ε _ ↦ congrArg sSup (himg _ fun f ↦ by rw [hsum])
  rw [← heq1, ← heq2]
  have hcut0 : (0 : α → ℝ) ∈ cut '' ℱ :=
    ⟨(0 : α → ℝ), h0, by ext z; dsimp [cut]; split_ifs <;> rfl⟩
  refine absEmpiricalRademacherComplexity_le_two_mul_of_zero_mem hcut0 (C := M) ?_ x
  rintro _ ⟨f, hf, rfl⟩ z; by_cases hz : z ∈ Ω
  · simpa [cut, hz] using hbdd f hf z hz
  · simpa [cut, hz] using hM.le

/-- Truncated `(4, 24)` two-sided Dudley bound for `absEmpiricalRademacherComplexity` when
`0 ∈ ℱ`. -/
theorem absEmpiricalRademacherComplexity_le_dudley_truncated_of_zero_mem {α : Type*} {n : ℕ}
    (hn : 0 < n) {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {ℱ : Set (α → ℝ)}
    (h0 : (0 : α → ℝ) ∈ ℱ) (hsep : HasCountablePointwiseDense ℱ) {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδM : δ ≤ M)
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M) :
    absEmpiricalRademacherComplexity ℱ x ≤
      4 * δ + (24 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) :=
  (absEmpiricalRademacherComplexity_le_two_mul_on hx h0 hM hbdd).trans
    ((mul_le_mul_of_nonneg_left (empiricalRademacherComplexity_le_two_mul_dudley_truncated hn hx
      ⟨0, h0⟩ hsep hM hbdd hN_anti hN_ge hN_cov hδ_nn hδM hint) zero_le_two).trans_eq (by ring))

/-- Infimum-truncated `(4, 24)` two-sided Dudley bound for `absEmpiricalRademacherComplexity` when
`0 ∈ ℱ`. -/
theorem absEmpiricalRademacherComplexity_le_dudley_inf_of_zero_mem {α : Type*} {n : ℕ} (hn : 0 < n)
    {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {ℱ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℱ)
    (hsep : HasCountablePointwiseDense ℱ) {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M) :
    absEmpiricalRademacherComplexity ℱ x ≤
      sInf ((fun δ ↦ 4 * δ + (24 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε))) '' Icc 0 M) :=
  le_csInf (Set.Nonempty.image _ ⟨0, left_mem_Icc.mpr hM.le⟩) fun _ ⟨_, hδ, h⟩ ↦
    h ▸ absEmpiricalRademacherComplexity_le_dudley_truncated_of_zero_mem hn hx h0 hsep hM hbdd
      hN_anti hN_ge hN_cov hδ.1 hδ.2 hint

/-- Truncated `(4, 24)` two-sided Dudley bound for `absPopulationRademacherComplexity` when
`0 ∈ ℱ`. -/
theorem absPopulationRademacherComplexity_le_dudley_truncated_of_zero_mem {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {Ω : Set α} (hΩ : P Ωᶜ = 0) {ℱ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℱ)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hbdd_all : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδM : δ ≤ M)
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M) :
    absPopulationRademacherComplexity (Fin n) P ℱ ≤
      4 * δ + (24 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) :=
  (absPopulationRademacherComplexity_le_two_mul_of_zero_mem P (Fin n) h0 hsep hmeas hbdd_all).trans
    ((mul_le_mul_of_nonneg_left (populationRademacherComplexity_le_of_ae_mem P hΩ hsep hmeas hC
      hbdd_all fun _ hx ↦ empiricalRademacherComplexity_le_two_mul_dudley_truncated hn hx ⟨0, h0⟩
      hsep hM hbdd hN_anti hN_ge hN_cov hδ_nn hδM hint) zero_le_two).trans_eq (by ring))

/-- Infimum-truncated `(4, 24)` two-sided Dudley bound for `absPopulationRademacherComplexity`
when `0 ∈ ℱ`. -/
theorem absPopulationRademacherComplexity_le_dudley_inf_of_zero_mem {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {Ω : Set α} (hΩ : P Ωᶜ = 0)
    {ℱ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℱ) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hC : 0 ≤ C) (hbdd_all : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    {M : ℝ} (hM : 0 < M) (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M) :
    absPopulationRademacherComplexity (Fin n) P ℱ ≤
      sInf ((fun δ ↦ 4 * δ + (24 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε))) '' Icc 0 M) :=
  le_csInf (Set.Nonempty.image _ ⟨0, left_mem_Icc.mpr hM.le⟩) fun _ ⟨_, hδ, h⟩ ↦
    h ▸ absPopulationRademacherComplexity_le_dudley_truncated_of_zero_mem P hn hΩ h0 hsep hmeas
      hC hbdd_all hM hbdd hN_anti hN_ge hN_cov hδ.1 hδ.2 hint

/-- Symmetric-class specialization (`-ℱ = ℱ`) improving the truncated Dudley constant on
`absEmpiricalRademacherComplexity` from `24` to `12`. -/
theorem absEmpiricalRademacherComplexity_le_dudley_truncated_of_neg_eq {α : Type*} {n : ℕ}
    (hn : 0 < n) {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {ℱ : Set (α → ℝ)}
    (hsym : (-·) '' ℱ = ℱ) (hne : ℱ.Nonempty) (hsep : HasCountablePointwiseDense ℱ)
    {M : ℝ} (hM : 0 < M) (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδM : δ ≤ M)
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M) :
    absEmpiricalRademacherComplexity ℱ x ≤
      4 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) :=
  (absEmpiricalRademacherComplexity_eq_of_neg_eq hsym x).symm ▸
    empiricalRademacherComplexity_le_dudley_truncated hn hx hne hsep hM hbdd hN_anti hN_ge hN_cov
      hδ_nn hδM hint

/-- Sharpness counterexample for the `0 ∈ ℱ` condition in the two-sided Dudley theorem:
for the singleton class `{(1 : α → ℝ)}`, every `Ω`-uniform `ε`-covering number is `1` (so the
entropy integral vanishes identically), yet `absEmpiricalRademacherComplexity {1} x = 1` at
`n = 1`. -/
theorem absEmpiricalRademacherComplexity_singleton_one_counterexample {α : Type*} (Ω : Set α)
    (x : Fin 1 → α) :
    (∀ ε : ℝ, 0 ≤ ε → supCoveringNumber Ω ε ({(1 : α → ℝ)} : Set (α → ℝ)) = 1) ∧
      sInf ((fun δ ↦ 4 * δ + (24 / √(1 : ℝ)) *
        ∫ _ in δ..(1 : ℝ), √(Real.log (1 : ℝ))) '' Icc 0 1) = 0 ∧
      absEmpiricalRademacherComplexity ({(1 : α → ℝ)} : Set (α → ℝ)) x = 1 := by
  refine ⟨fun ε hε ↦ supCoveringNumber_singleton Ω hε _, ?_, ?_⟩
  · have himg : ((fun δ : ℝ ↦ 4 * δ + (24 / √(1 : ℝ)) *
        ∫ _ in δ..(1 : ℝ), √(Real.log (1 : ℝ))) '' Icc 0 1) = (4 * ·) '' Icc 0 1 := by
      ext y; simp [Real.log_one]
    rw [himg]
    exact le_antisymm (csInf_le ⟨0, fun _ ⟨δ, hδ, h⟩ ↦ h ▸ mul_nonneg (by norm_num) hδ.1⟩
      ⟨0, left_mem_Icc.mpr zero_le_one, by norm_num⟩)
      (le_csInf (Set.Nonempty.image _ ⟨0, left_mem_Icc.mpr zero_le_one⟩)
        fun _ ⟨δ, hδ, h⟩ ↦ h ▸ mul_nonneg (by norm_num) hδ.1)
  · let _ := Classical.decEq (Fin 1); rw [absEmpiricalRademacherComplexity_def]
    let e : ℤˣ ≃ (Fin 1 → ℤˣ) := (Equiv.funUnique (Fin 1) ℤˣ).symm
    rw [← Fintype.expect_equiv e
      (fun u ↦ sSup ((fun f : α → ℝ ↦ |(Fintype.card (Fin 1) : ℝ)⁻¹ *
        ∑ i, ((e u i : ℤ) : ℝ) * f (x i)|) '' ({(1 : α → ℝ)} : Set (α → ℝ))))
      _ (fun _ ↦ rfl)]
    simp only [image_singleton, csSup_singleton, Fintype.card_fin, Nat.cast_one, inv_one, one_mul,
      Fin.sum_univ_one, Pi.one_apply, mul_one, e, Equiv.funUnique_symm_apply,
      Fintype.expect_eq_sum_div_card]
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide),
      show Fintype.card ℤˣ = 2 by decide]; norm_num

end TruncatedDudley

/-! ### 5. Non-Vacuity, Parametric, and Sharpness Witnesses -/
section Witnesses

/-- `[Nontrivial]` continuous parametric witness on `ℝ`: bounded ReLU-type maps on `[-1, 1]`
admit a countable pointwise-dense subclass. -/
theorem exists_hasCountablePointwiseDense_parametric_witness :
    Nontrivial ℝ ∧ HasCountablePointwiseDense ((fun θ z ↦ max 0 (θ * z)) '' Icc (-1 : ℝ) 1) :=
  ⟨inferInstance, hasCountablePointwiseDense_image_of_continuous (Icc (-1 : ℝ) 1)
    (fun θ z ↦ max 0 (θ * z))
    fun _ ↦ continuous_const.max (continuous_id.mul continuous_const)⟩

/-- Separation witness: the uncountable class of singleton indicators on `ℝ` fails
`HasCountablePointwiseDense`. -/
theorem not_hasCountablePointwiseDense_singleton_indicators :
    ¬ HasCountablePointwiseDense {f : ℝ → ℝ | ∃ a : ℝ, f = ({a} : Set ℝ).indicator 1} := by
  rintro ⟨ℱ₀, hsub, hcnt, hlim⟩
  have hun : Cardinal.mk ℱ₀ < Cardinal.mk ℝ :=
    (hcnt.le_aleph0).trans_lt (by rw [Cardinal.mk_real]; exact Cardinal.aleph0_lt_continuum)
  have hmem : ∀ f : ℱ₀, ∃ a : ℝ, (f : ℝ → ℝ) = ({a} : Set ℝ).indicator 1 := fun ⟨f, hf⟩ ↦ hsub hf
  choose idx hidx using hmem
  have hnot : Set.range idx ≠ univ := fun heq ↦ by
    have hcard := Cardinal.mk_range_le (f := idx)
    rw [heq, Cardinal.mk_univ] at hcard; exact not_lt_of_ge hcard hun
  have hex : ∃ a : ℝ, a ∉ Set.range idx := by
    by_contra! h; exact hnot (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨a, ha⟩ := hex
  obtain ⟨u, hu_mem, hu_lim⟩ := hlim (({a} : Set ℝ).indicator 1) ⟨a, rfl⟩
  have hzero : ∀ k, u k a = 0 := fun k ↦ by
    have hab : a ≠ idx ⟨u k, hu_mem k⟩ := fun h ↦ ha ⟨⟨u k, hu_mem k⟩, h.symm⟩
    have huk : u k = ({idx ⟨u k, hu_mem k⟩} : Set ℝ).indicator 1 := hidx ⟨u k, hu_mem k⟩
    rw [huk]; exact Set.indicator_of_notMem (by simpa using hab) 1
  have hlim0 : Tendsto (fun k ↦ u k a) atTop (𝓝 0) := by simp [hzero]
  have heq1 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 (by simpa using hu_lim a)
  norm_num at heq1

/-- `[Nontrivial]` active Hoeffding witness under `TauCeti.Probability.rademacherMeasure`. -/
theorem exists_hoeffding_rademacher_witness :
    Nontrivial ℝ ∧ IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
      1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 8 ↦ TauCeti.Probability.rademacherMeasure).real
        {x : Fin 8 → ℝ |
          |empiricalExpectation x (id : ℝ → ℝ) -
            ∫ z, (id : ℝ → ℝ) z ∂TauCeti.Probability.rademacherMeasure| ≤
          (1 - (-1 : ℝ)) * √(Real.log (2 / (1 / 2 : ℝ)) / (2 * (8 : ℝ)))} := by
  refine ⟨inferInstance, inferInstance,
    measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding
      (P := TauCeti.Probability.rademacherMeasure) (f := (id : ℝ → ℝ)) (by decide : 0 < 8)
      measurable_id (by norm_num : (-1 : ℝ) ≤ 1) ?_ (by norm_num) (by norm_num)⟩
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id] with z hz
  rcases hz with rfl | rfl <;> norm_num

/-- `[Nontrivial]` active two-sided PAC Rademacher witness on `ℝ` for a symmetric continuous
parametric class `[-1, 1] ∋ θ ↦ max (-1) (min 1 (θ * ·))`. -/
theorem exists_pac_rademacher_witness :
    Nontrivial ℝ ∧ IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
      let 𝒢 : Set (ℝ → ℝ) := (fun θ z ↦ max (-1 : ℝ) (min 1 (θ * z))) '' Icc (-1 : ℝ) 1
      HasCountablePointwiseDense 𝒢 ∧ (-·) '' 𝒢 = 𝒢 ∧
        1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure).real
          {x : Fin 4 → ℝ | empiricalSupDiscrepancy TauCeti.Probability.rademacherMeasure 𝒢 x ≤
            2 * populationRademacherComplexity (Fin 4) TauCeti.Probability.rademacherMeasure 𝒢 +
              4 * 1 * √(2 * Real.log (4 / (1 / 2 : ℝ)) / (4 : ℝ))} := by
  let 𝒢 : Set (ℝ → ℝ) := (fun θ z ↦ max (-1 : ℝ) (min 1 (θ * z))) '' Icc (-1 : ℝ) 1
  have hsep : HasCountablePointwiseDense 𝒢 := hasCountablePointwiseDense_image_of_continuous
    (Icc (-1 : ℝ) 1) (fun θ z ↦ max (-1 : ℝ) (min 1 (θ * z)))
    fun _ ↦ continuous_const.max (continuous_const.min (continuous_id.mul continuous_const))
  have hsym : (-·) '' 𝒢 = 𝒢 := by
    ext g; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨-θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, funext fun z ↦ ?_⟩
      simp only [Pi.neg_apply, neg_mul, max_def, min_def]; split_ifs <;> linarith
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨fun z ↦ max (-1 : ℝ) (min 1 (-θ * z)),
        ⟨-θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, rfl⟩, funext fun z ↦ ?_⟩
      simp only [Pi.neg_apply, neg_mul, max_def, min_def]; split_ifs <;> linarith
  have hmeas : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨θ, _, rfl⟩
    exact measurable_const.max (measurable_const.min (measurable_const.mul measurable_id))
  have hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ (1 : ℝ) := by
    rintro _ ⟨θ, _, rfl⟩ z
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  exact ⟨inferInstance, inferInstance, hsep, hsym,
    measureReal_empiricalSupDiscrepancy_le_pac_ge_of_neg_eq
      TauCeti.Probability.rademacherMeasure (by decide : 0 < 4) hsym hsep hmeas zero_le_one hbdd
      (by norm_num) (by norm_num)⟩

/-- `[Nontrivial]` active truncated Dudley witness on `ℝ`: `{0, id}` on `Ω = [-1, 1]` has `0 ∈ ℱ`
and satisfies the truncated `(4, 24)` bound with nontrivial positive complexity at `n = 1`. -/
theorem exists_truncated_dudley_witness :
    Nontrivial ℝ ∧
      let Ω : Set ℝ := Icc (-1 : ℝ) 1
      let ℱ : Set (ℝ → ℝ) := {(0 : ℝ → ℝ), id}
      let x : Fin 1 → ℝ := fun _ ↦ 1
      (∀ i, x i ∈ Ω) ∧ (0 : ℝ → ℝ) ∈ ℱ ∧
        0 < absEmpiricalRademacherComplexity ℱ x ∧
        absEmpiricalRademacherComplexity ℱ x ≤
          4 * (1 / 2 : ℝ) + (24 / √(1 : ℝ)) * ∫ _ in (1 / 2 : ℝ)..1, √(Real.log 2) := by
  let Ω : Set ℝ := Icc (-1 : ℝ) 1
  let ℱ : Set (ℝ → ℝ) := {(0 : ℝ → ℝ), id}
  let x : Fin 1 → ℝ := fun _ ↦ 1
  have hx : ∀ i, x i ∈ Ω := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ → ℝ) ∈ ℱ := Or.inl rfl
  have hpos : 0 < absEmpiricalRademacherComplexity ℱ x := by
    let _ := Classical.decEq (Fin 1); rw [absEmpiricalRademacherComplexity_def]
    let e : ℤˣ ≃ (Fin 1 → ℤˣ) := (Equiv.funUnique (Fin 1) ℤˣ).symm
    rw [← Fintype.expect_equiv e _ _ (fun _ ↦ rfl), Fintype.expect_eq_sum_div_card]
    have hval : ∀ u : ℤˣ, |(Fintype.card (Fin 1) : ℝ)⁻¹ *
        ∑ i, ((e u i : ℤ) : ℝ) * (id : ℝ → ℝ) (x i)| = 1 := fun u ↦ by
      simp only [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, id_eq, x, e,
        Equiv.funUnique_symm_apply, mul_one]
      rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
    have hge : ∀ u : ℤˣ, 1 ≤ sSup ((fun f : ℝ → ℝ ↦ |(Fintype.card (Fin 1) : ℝ)⁻¹ *
        ∑ i, ((e u i : ℤ) : ℝ) * f (x i)|) '' ℱ) := fun u ↦
      (hval u).symm.le.trans (le_csSup ⟨1, fun _ ⟨f, hf, h⟩ ↦ h ▸ by
        rcases hf with rfl | rfl; · simp
        · exact (hval u).le⟩ ⟨id, Or.inr rfl, rfl⟩)
    have hsum : (2 : ℝ) ≤ ∑ u : ℤˣ, sSup ((fun f : ℝ → ℝ ↦ |(Fintype.card (Fin 1) : ℝ)⁻¹ *
        ∑ i, ((e u i : ℤ) : ℝ) * f (x i)|) '' ℱ) :=
      (show (∑ _u : ℤˣ, (1 : ℝ)) = 2 by simp).symm.trans_le (Finset.sum_le_sum fun u _ ↦ hge u)
    have hcard : (Fintype.card ℤˣ : ℝ) = 2 := by norm_num
    calc (0 : ℝ) < 2 / 2 := by norm_num
      _ ≤ _ := by rw [hcard]; exact div_le_div_of_nonneg_right hsum (by norm_num)
  have hcov : ∀ ε ∈ Ioo (0 : ℝ) 1, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal 2 := fun ε hε ↦ by
    let _ := Classical.decEq (ℝ → ℝ)
    let 𝒩 : Finset (ℝ → ℝ) := {(0 : ℝ → ℝ), id}
    have hnet : IsSupNet Ω ε ℱ 𝒩 := by
      rintro f (rfl | rfl)
      · exact ⟨0, Finset.mem_insert_self _ _, fun y _ ↦ by simpa using hε.1.le⟩
      · exact ⟨id, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          fun y _ ↦ by simpa using hε.1.le⟩
    have hcard2 : 𝒩.card ≤ 2 := Finset.card_le_two
    calc (supCoveringNumber Ω ε ℱ : ℝ≥0∞) ≤ (2 : ℕ∞) :=
          ENat.toENNReal_mono (hnet.supCoveringNumber_le_card.trans (by exact_mod_cast hcard2))
      _ = ENNReal.ofReal 2 := by norm_num
  have hdud := absEmpiricalRademacherComplexity_le_dudley_truncated_of_zero_mem
    (by decide : 0 < 1) hx h0 (HasCountablePointwiseDense.of_countable
      ((Set.finite_insert.mpr (Set.finite_singleton _)).countable))
    zero_lt_one (fun f hf y hy ↦ by rcases hf with rfl | rfl <;> [norm_num; exact abs_le.mpr hy])
    (N := fun _ ↦ (2 : ℝ)) (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
    (fun ε hε ↦ hcov ε hε) (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun t _ ↦ intervalIntegrable_const)
  exact ⟨inferInstance, hx, h0, hpos, by simpa only [Nat.cast_one] using hdud⟩

end Witnesses

end ProbabilityTheory
