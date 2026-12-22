module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeFollmer

import TauCeti.Algebra.BigOperators.Fin

/-!
# Stochastic Multidimensional Space-Time $C^{1,2}$ Itô Formulas

This module proves the stochastic multidimensional space-time $C^{1,2}$ Itô formula on arbitrary
raw filtered probability spaces `(Ω, ℱ, P)` against finite families of independent filtered
pre-Brownian motions `hB : IsFilteredIndepPreBrownian ℱ B P`:

1. **Polarized quadratic/cross-variation in probability**:
   `IsFilteredIndepPreBrownian.tendstoInMeasure_covariationSum_indepMultiIto_pair` and
   `IsFilteredIndepPreBrownian.tendstoInMeasure_covariationSum_multiLocalItoIntegral_pair`.
2. **Dyadic Riemann–Itô convergence**:
   `IsFilteredIndepPreBrownian.tendstoInMeasure_dyadic_riemannIto_spacetime_multidim` and
   `locallyBrownianIntegrable_spaceTimeGradCoord_mul`.
3. **Multidimensional space-time $C^{1,2}$ Itô formulas**:
   `IsFilteredIndepPreBrownian.ito_formula_spacetime_multidim` (with `predictableLeftSample`),
   `IsFilteredIndepPreBrownian.ito_formula_spacetime_multidim_predictable` (for strongly
   predictable integrands), and `IsFilteredIndepPreBrownian.ito_formula_spacetime_multidim_sub`
   (increment form on `Ioc t s`).

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian`
  (`tendstoInMeasure_covariationSum_indepMultiIto_pair`,
   `tendstoInMeasure_covariationSum_multiLocalItoIntegral_pair`,
   `tendstoInMeasure_dyadic_riemannIto_spacetime_multidim`,
   `ito_formula_spacetime_multidim`, `ito_formula_spacetime_multidim_predictable`,
   `ito_formula_spacetime_multidim_sub`).
* `ProbabilityTheory.locallyBrownianIntegrable_spaceTimeGradCoord_mul`.

## References

* Bangyan Liao, Chenglei Yu, Yuchen Yang, Chuanrui Wang, Zhisheng Song, et al., *Path Integral
  Value Matching for Linear Quadratic Stochastic Optimal Control*, arXiv:2608.10777 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section Helpers

private lemma Ioc_ae_eq_Iic_nnvolume (t : ℝ≥0) : Ioc 0 t =ᵐ[nnvolume] Iic t := by
  rw [eventuallyEqSet_iff]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ≥0))] with s hs
  simp only [mem_compl_iff, mem_singleton_iff, Set.mem_Ioc, Set.mem_Iic] at hs ⊢
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨pos_of_ne_zero hs, h⟩⟩

private lemma integral_Iic_eq_Ioc_nnvolume (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume :=
  (setIntegral_congr_set (Ioc_ae_eq_Iic_nnvolume t)).symm

private lemma integrableOn_Iic_iff_Ioc_nnvolume (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume :=
  (integrableOn_congr_set_ae (Ioc_ae_eq_Iic_nnvolume t)).symm

private lemma integral_Ioc_real_eq_nnvolume (f : ℝ → ℝ) (t : ℝ≥0) :
    ∫ r in Ioc (0 : ℝ) (t : ℝ), f r ∂volume = ∫ s in Ioc 0 t, f (s : ℝ) ∂nnvolume := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ Ici 0 := fun _ hr ↦ hr.1.le
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t := by ext s; simp
  rw [← inter_eq_self_of_subset_left hsub, ← Measure.restrict_restrict measurableSet_Ioc,
    ← map_coe_nnvolume, he.setIntegral_map, hpre]

private lemma brownianIntegrable_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {σ₁ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : BrownianIntegrable ℱ P σ₁) (h₂ : BrownianIntegrable ℱ P σ₂) :
    BrownianIntegrable ℱ P (fun t ω ↦ σ₁ t ω - σ₂ t ω) :=
  ⟨h₁.isStronglyPredictable.sub h₂.isStronglyPredictable,
    fun T ↦ (h₁.memLp T).sub (h₂.memLp T)⟩

private lemma locallyBrownianIntegrable_finset_sum {κ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset κ) {σ : κ → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (σ i)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, σ i t ω) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using
      (⟨stronglyMeasurable_zero, Eventually.of_forall fun _ _ ↦ MemLp.zero⟩ :
        LocallyBrownianIntegrable ℱ P (fun _ _ ↦ 0))
  | insert a s ha ih =>
    have heq : (fun t ω ↦ ∑ i ∈ insert a s, σ i t ω) =
        fun t ω ↦ σ a t ω + ∑ i ∈ s, σ i t ω := by
      ext t ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hσ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_finset_sum {ι α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} {A : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) A μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A μ := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using integrableOn_zero
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendstoInMeasure_const_mul_real {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (c : ℝ) (hf : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun n ω ↦ c * f n ω) atTop (fun ω ↦ c * g ω) := by
  by_cases hc : c = 0
  · subst hc
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [zero_mul, sub_zero, norm_zero]
    rw [show {x : Ω | ε ≤ 0} = ∅ from Set.eq_empty_of_forall_notMem fun _ h ↦ hε.not_ge h]
    simp
  · rw [tendstoInMeasure_iff_norm] at hf ⊢
    intro ε hε
    have h1 := hf (ε / |c|) (div_pos hε (abs_pos.mpr hc))
    refine h1.congr fun n ↦ congrArg P <| Set.ext fun ω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact div_le_iff₀' (abs_pos.mpr hc)

private lemma isStronglyPredictable_coe_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) := by
  have heq : (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) =
      predictableLeftSample (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) := by
    ext s ω
    exact (predictableLeftSample_eq_of_continuous
      (X := fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) NNReal.continuous_coe s).symm
  rw [heq]
  exact isStronglyPredictable_predictableLeftSample fun _ ↦ stronglyMeasurable_const

private lemma isStoppingTime_finset_inf {κ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (s : Finset κ) {τ : κ → Ω → WithTop ℝ≥0}
    (hτ : ∀ i ∈ s, IsStoppingTime ℱ (τ i)) :
    IsStoppingTime ℱ (fun ω ↦ s.inf fun i ↦ τ i ω) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact (fun (t : ℝ≥0) ↦ (@MeasurableSet.empty Ω (ℱ t)).congr
      (Set.ext fun _ ↦ iff_of_false False.elim fun h ↦ (WithTop.coe_lt_top t).not_ge h) :
      IsStoppingTime ℱ (fun _ ↦ (⊤ : WithTop ℝ≥0)))
  | insert a s ha ih =>
    have heq : (fun ω ↦ (insert a s).inf fun i ↦ τ i ω) =
        (τ a) ⊓ fun ω ↦ s.inf fun i ↦ τ i ω := by
      ext ω; exact Finset.inf_insert
    rw [heq]
    exact (hτ a (Finset.mem_insert_self a s)).min
      (ih fun i hi ↦ hτ i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_inf_top {κ : Type*} (s : Finset κ)
    {f : κ → ℕ → WithTop ℝ≥0} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 ⊤)) :
    Tendsto (fun n ↦ s.inf fun i ↦ f i n) atTop (𝓝 ⊤) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.inf_empty] using tendsto_const_nhds
  | insert a s ha ih =>
    have heq : (fun n ↦ (insert a s).inf fun i ↦ f i n) =
        fun n ↦ f a n ⊓ s.inf fun i ↦ f i n := by
      ext n; exact Finset.inf_insert
    rw [heq]
    simpa only [top_inf_eq] using
      (hf a (Finset.mem_insert_self a s)).min (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma multiLocalItoIntegral_sum_indist {ι κ Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (s : Finset κ) {H : κ → ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i ∈ s, ∀ r, LocallyBrownianIntegrable ℱ P (H i r)) :
    (fun t ω ↦ ∑ i ∈ s, multiLocalItoIntegral hB (H i) t ω) ≡ᵐ[P]
      multiLocalItoIntegral hB (fun r t ω ↦ ∑ i ∈ s, H i r t ω) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hzero : ∀ᵐ ω ∂P, ∀ r : ι, ∀ t : ℝ≥0,
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (fun _ _ ↦ 0) t ω = 0 :=
      ae_all_iff.mpr fun r ↦
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral_zero_indist (hc r)
    filter_upwards [hzero] with ω hω t
    simp [multiLocalItoIntegral_apply, hω]
  | insert a s ha ih =>
    have h1 := ih fun i hi r ↦ hH i (Finset.mem_insert_of_mem hi) r
    have hsum_loc (r : ι) : LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i r t ω) :=
      locallyBrownianIntegrable_finset_sum s fun i hi ↦ hH i (Finset.mem_insert_of_mem hi) r
    have hadd : ∀ᵐ ω ∂P, ∀ r : ι, ∀ t : ℝ≥0,
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun u ω' ↦ H a r u ω' + ∑ i ∈ s, H i r u ω') t ω =
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H a r) t ω +
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun u ω' ↦ ∑ i ∈ s, H i r u ω') t ω :=
      ae_all_iff.mpr fun r ↦
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral_add_indist (hc r)
          (hH a (Finset.mem_insert_self a s) r) (hsum_loc r)
    filter_upwards [h1, hadd] with ω h1ω haddω t
    simp only [Finset.sum_insert ha, multiLocalItoIntegral_apply] at h1ω ⊢
    rw [h1ω t, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (haddω r t).symm

end Helpers

section StochasticMultidimIto

/-- Cross-variation in `P`-measure for two global `indepMultiIto` integrals `M₁, M₂` along
vanishing-mesh partitions `π` of `[0, u]`, obtained by polarizing
`tendstoInMeasure_covariationSum_indepMultiIto`. -/
theorem IsFilteredIndepPreBrownian.tendstoInMeasure_covariationSum_indepMultiIto_pair
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {σ₁ σ₂ : ι → ℝ≥0 → Ω → ℝ}
    (hσ₁ : ∀ r, BrownianIntegrable ℱ P (σ₁ r))
    (hσ₂ : ∀ r, BrownianIntegrable ℱ P (σ₂ r))
    {u : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0}
    (hπ : ∀ n, IsGridPartition u (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ covariationSum (fun s ↦ indepMultiIto hB σ₁ s ω)
        (fun s ↦ indepMultiIto hB σ₂ s ω) (π n))
      atTop (fun ω ↦ ∫ s in Ioc 0 u, ∑ r : ι, σ₁ r s ω * σ₂ r s ω ∂nnvolume) := by
  have := hB.isProbabilityMeasure
  let σP : ι → ℝ≥0 → Ω → ℝ := fun r s ω ↦ σ₁ r s ω + σ₂ r s ω
  let σM : ι → ℝ≥0 → Ω → ℝ := fun r s ω ↦ σ₁ r s ω - σ₂ r s ω
  have hσP : ∀ r, BrownianIntegrable ℱ P (σP r) := fun r ↦ (hσ₁ r).add (hσ₂ r)
  have hσM : ∀ r, BrownianIntegrable ℱ P (σM r) := fun r ↦ brownianIntegrable_sub (hσ₁ r) (hσ₂ r)
  have hqvP := hB.tendstoInMeasure_covariationSum_indepMultiIto hc hσP hπ hmesh
  have hqvM := hB.tendstoInMeasure_covariationSum_indepMultiIto hc hσM hπ hmesh
  have hI_add : indepMultiIto hB σP ≡ᵐ[P]
      fun s ω ↦ indepMultiIto hB σ₁ s ω + indepMultiIto hB σ₂ s ω := by
    have hall := ae_all_iff.mpr fun r : ι ↦
      (hB.coord_isFilteredPreBrownianReal r).itoIntegral_add_indist (hc r) (hσ₁ r) (hσ₂ r)
    filter_upwards [hall] with ω hω s
    simp only [indepMultiIto_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ hω r s
  have hI_sub : indepMultiIto hB σM ≡ᵐ[P]
      fun s ω ↦ indepMultiIto hB σ₁ s ω - indepMultiIto hB σ₂ s ω := by
    have hall := ae_all_iff.mpr fun r : ι ↦
      (hB.coord_isFilteredPreBrownianReal r).itoIntegral_sub_indist (hc r) (hσ₁ r) (hσ₂ r)
    filter_upwards [hall] with ω hω s
    simp only [indepMultiIto_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ hω r s
  have hdiff : TendstoInMeasure P
      (fun n ω ↦ (1 / 4) * (covariationSum (fun s ↦ indepMultiIto hB σP s ω)
          (fun s ↦ indepMultiIto hB σP s ω) (π n) -
        covariationSum (fun s ↦ indepMultiIto hB σM s ω)
          (fun s ↦ indepMultiIto hB σM s ω) (π n)))
      atTop (fun ω ↦ (1 / 4) * (multiItoQuadVar σP u ω - multiItoQuadVar σM u ω)) := by
    have hneg : TendstoInMeasure P
        (fun n ω ↦ -covariationSum (fun s ↦ indepMultiIto hB σM s ω)
          (fun s ↦ indepMultiIto hB σM s ω) (π n))
        atTop (fun ω ↦ -multiItoQuadVar σM u ω) :=
      ((tendstoInMeasure_const_mul_real (-1 : ℝ) hqvM).congr_left fun n ↦
        .of_forall fun ω ↦ by ring).congr_right (.of_forall fun ω ↦ by ring)
    have hsub := tendstoInMeasure_add_real hqvP hneg
    exact ((tendstoInMeasure_const_mul_real (1 / 4 : ℝ) hsub).congr_left fun n ↦
      .of_forall fun ω ↦ by ring).congr_right
      (.of_forall fun ω ↦ by ring)
  refine (hdiff.congr_left fun n ↦ ?_).congr_right ?_
  · filter_upwards [hI_add, hI_sub] with ω hP hM
    have hP' : covariationSum (fun s ↦ indepMultiIto hB σP s ω)
        (fun s ↦ indepMultiIto hB σP s ω) (π n) =
        covariationSum (fun s ↦ indepMultiIto hB σ₁ s ω + indepMultiIto hB σ₂ s ω)
          (fun s ↦ indepMultiIto hB σ₁ s ω + indepMultiIto hB σ₂ s ω) (π n) := by
      simp only [covariationSum_def, hP]
    have hM' : covariationSum (fun s ↦ indepMultiIto hB σM s ω)
        (fun s ↦ indepMultiIto hB σM s ω) (π n) =
        covariationSum (fun s ↦ indepMultiIto hB σ₁ s ω - indepMultiIto hB σ₂ s ω)
          (fun s ↦ indepMultiIto hB σ₁ s ω - indepMultiIto hB σ₂ s ω) (π n) := by
      simp only [covariationSum_def, hM]
    rw [hP', hM']
    simp only [covariationSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · filter_upwards [ae_all_iff.mpr fun r ↦ (hσ₁ r).locallyBrownianIntegrable.ae_integrableOn_sq,
      ae_all_iff.mpr fun r ↦ (hσ₂ r).locallyBrownianIntegrable.ae_integrableOn_sq]
      with ω h1ω h2ω
    have hiP_r (r : ι) : IntegrableOn (fun s ↦ (σP r s ω) ^ 2) (Ioc 0 u) nnvolume :=
      ((h1ω r u).add (h2ω r u)).const_mul 2 |>.mono'
        ((((hσP r).isStronglyPredictable.pow 2).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          dsimp only [σP, Pi.add_apply]
          nlinarith [sq_nonneg (σ₁ r s ω - σ₂ r s ω)])
    have hiM_r (r : ι) : IntegrableOn (fun s ↦ (σM r s ω) ^ 2) (Ioc 0 u) nnvolume :=
      ((h1ω r u).add (h2ω r u)).const_mul 2 |>.mono'
        ((((hσM r).isStronglyPredictable.pow 2).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          dsimp only [σM, Pi.add_apply]
          nlinarith [sq_nonneg (σ₁ r s ω + σ₂ r s ω)])
    simp only [multiItoQuadVar_apply, itoQuadVar_apply]
    rw [← integral_finsetSum Finset.univ fun r _ ↦ hiP_r r,
      ← integral_finsetSum Finset.univ fun r _ ↦ hiM_r r,
      ← integral_sub
        (integrableOn_finset_sum Finset.univ fun r _ ↦ hiP_r r)
        (integrableOn_finset_sum Finset.univ fun r _ ↦ hiM_r r),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [σP, σM]; ring

/-- Cross-variation in `P`-measure for two localized multidimensional Itô integrals along
vanishing-mesh partitions `π` of `[0, u]`. -/
theorem IsFilteredIndepPreBrownian.tendstoInMeasure_covariationSum_multiLocalItoIntegral_pair
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {σ₁ σ₂ : ι → ℝ≥0 → Ω → ℝ}
    (hσ₁ : ∀ r, LocallyBrownianIntegrable ℱ P (σ₁ r))
    (hσ₂ : ∀ r, LocallyBrownianIntegrable ℱ P (σ₂ r))
    {u : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0}
    (hπ : ∀ n, IsGridPartition u (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ covariationSum (fun s ↦ multiLocalItoIntegral hB σ₁ s ω)
        (fun s ↦ multiLocalItoIntegral hB σ₂ s ω) (π n))
      atTop (fun ω ↦ ∫ s in Ioc 0 u, ∑ r : ι, σ₁ r s ω * σ₂ r s ω ∂nnvolume) := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := Filtration.ambientNullAugmentation P ℱ
  let hB' := hB.ambientNullAugmentation
  have hle := (Filtration.ambientNullAugmentation P).le_closure ℱ
  let f (p : Bool × ι) : ℝ≥0 → Ω → ℝ := fun s ω ↦ if p.1 then σ₁ p.2 s ω else σ₂ p.2 s ω
  have hf_loc (p : Bool × ι) : LocallyBrownianIntegrable ℱ P (f p) := by
    cases hp : p.1
    · simpa [f, hp] using hσ₂ p.2
    · simpa [f, hp] using hσ₁ p.2
  have hloc (p : Bool × ι) : ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      IsLocalizingSequence 𝒢 τ P ∧ Monotone τ ∧ (∀ n ω, 0 < τ n ω) ∧
      ∀ R, BrownianIntegrable 𝒢 P (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ R ω then f p s ω else 0) :=
    (locallyBrownianIntegrable_mono hle (hf_loc p)).exists_isLocalizingSequence_brownianIntegrable
  choose τp hτp_loc hτp_mono _ hτp_bi using hloc
  let τ (R : ℕ) (ω : Ω) : WithTop ℝ≥0 := Finset.univ.inf fun p : Bool × ι ↦ τp p R ω
  have hτ_st (R : ℕ) : IsStoppingTime 𝒢 (τ R) :=
    isStoppingTime_finset_inf Finset.univ fun p _ ↦ (hτp_loc p).isStoppingTime R
  have hτ_mono : Monotone τ := fun R₁ R₂ hR ω ↦
    Finset.le_inf fun p hp ↦ (Finset.inf_le hp).trans (hτp_mono p hR ω)
  have hτ_top : ∀ᵐ ω ∂P, Tendsto (fun R ↦ τ R ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.mpr fun p ↦ (hτp_loc p).tendsto_top] with ω hω
    exact tendsto_finset_inf_top Finset.univ fun p _ ↦ hω p
  let σ₁R (R : ℕ) (r : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ τ R ω then σ₁ r s ω else 0
  let σ₂R (R : ℕ) (r : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ τ R ω then σ₂ r s ω else 0
  have hσ₁R_bi (R : ℕ) (r : ι) : BrownianIntegrable 𝒢 P (σ₁R R r) := by
    have heq : σ₁R R r = fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ R ω then
        (if (s : WithTop ℝ≥0) ≤ τp (true, r) R ω then f (true, r) s ω else 0) else 0 := by
      ext s ω; dsimp only [σ₁R, f]; simp only [↓reduceIte]
      by_cases h1 : (s : WithTop ℝ≥0) ≤ τ R ω
      · have h2 : (s : WithTop ℝ≥0) ≤ τp (true, r) R ω :=
          h1.trans (Finset.inf_le (Finset.mem_univ (true, r)))
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right h1, ite_eq_right h1]
    rw [heq]; exact (hτp_bi (true, r) R).ite_le (hτ_st R)
  have hσ₂R_bi (R : ℕ) (r : ι) : BrownianIntegrable 𝒢 P (σ₂R R r) := by
    have heq : σ₂R R r = fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ R ω then
        (if (s : WithTop ℝ≥0) ≤ τp (false, r) R ω then f (false, r) s ω else 0) else 0 := by
      ext s ω; dsimp only [σ₂R, f]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (s : WithTop ℝ≥0) ≤ τ R ω
      · have h2 : (s : WithTop ℝ≥0) ≤ τp (false, r) R ω :=
          h1.trans (Finset.inf_le (Finset.mem_univ (false, r)))
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right h1, ite_eq_right h1]
    rw [heq]; exact (hτp_bi (false, r) R).ite_le (hτ_st R)
  let L (ω : Ω) : ℝ := ∫ s in Ioc 0 u, ∑ r : ι, σ₁ r s ω * σ₂ r s ω ∂nnvolume
  let FR (R n : ℕ) (ω : Ω) : ℝ :=
    covariationSum (fun s ↦ indepMultiIto hB' (σ₁R R) s ω)
      (fun s ↦ indepMultiIto hB' (σ₂R R) s ω) (π n) +
      (L ω - ∫ s in Ioc 0 u, ∑ r : ι, σ₁R R r s ω * σ₂R R r s ω ∂nnvolume)
  have hFR (R : ℕ) : TendstoInMeasure P (FR R) atTop L := by
    have hprob := hB'.tendstoInMeasure_covariationSum_indepMultiIto_pair hc
      (hσ₁R_bi R) (hσ₂R_bi R) hπ hmesh
    rw [tendstoInMeasure_iff_norm] at hprob ⊢
    intro ε hε
    refine (hprob ε hε).congr fun n ↦ congrArg P <| Set.ext fun ω ↦ ?_
    simp only [Set.mem_ofPred_eq, show FR R n ω - L ω =
      covariationSum (fun s ↦ indepMultiIto hB' (σ₁R R) s ω)
        (fun s ↦ indepMultiIto hB' (σ₂R R) s ω) (π n) -
        ∫ s in Ioc 0 u, ∑ r : ι, σ₁R R r s ω * σ₂R R r s ω ∂nnvolume by dsimp only [FR]; ring]
  refine tendstoInMeasure_of_increasing_events hFR
    (fun R ↦ 𝒢.le u _ ((hτ_st R).measurableSet_gt u))
    (hτ_top.mono fun ω htop ↦ (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top u))).exists)
    (fun _ _ hr ω hω ↦ lt_of_lt_of_le hω (hτ_mono hr ω)) fun R n ↦ ?_
  have hstop1 := ae_all_iff.mpr fun r ↦
    (hB'.coord_isFilteredPreBrownianReal r).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      (hc r) (locallyBrownianIntegrable_mono hle (hσ₁ r)) (hτ_st R) (hσ₁R_bi R r)
  have hstop2 := ae_all_iff.mpr fun r ↦
    (hB'.coord_isFilteredPreBrownianReal r).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      (hc r) (locallyBrownianIntegrable_mono hle (hσ₂ r)) (hτ_st R) (hσ₂R_bi R r)
  have haug1 := ae_all_iff.mpr fun r ↦
    (hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ambientNullAugmentation_indist
      (hc r) (hσ₁ r)
  have haug2 := ae_all_iff.mpr fun r ↦
    (hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ambientNullAugmentation_indist
      (hc r) (hσ₂ r)
  filter_upwards [hstop1, hstop2, haug1, haug2] with ω hs1 hs2 ha1 ha2 huτ
  have hI1 (s : ℝ≥0) (hs : s ≤ u) :
      multiLocalItoIntegral hB σ₁ s ω = indepMultiIto hB' (σ₁R R) s ω := by
    simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hst := hs1 r s
    rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans huτ.le)] at hst
    exact (ha1 r s).symm.trans hst
  have hI2 (s : ℝ≥0) (hs : s ≤ u) :
      multiLocalItoIntegral hB σ₂ s ω = indepMultiIto hB' (σ₂R R) s ω := by
    simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hst := hs2 r s
    rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans huτ.le)] at hst
    exact (ha2 r s).symm.trans hst
  have hL_eq : L ω = ∫ s in Ioc 0 u, ∑ r : ι, σ₁R R r s ω * σ₂R R r s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ Finset.sum_congr rfl fun r _ ↦ by
      dsimp only [σ₁R, σ₂R]
      rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans huτ.le),
        ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans huτ.le)]
  dsimp only [FR]
  rw [hL_eq, sub_self, add_zero]
  simp only [covariationSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [hI1 _ ((hπ n).mem_Icc k.succ).2, hI1 _ ((hπ n).mem_Icc k.castSucc).2,
      hI2 _ ((hπ n).mem_Icc k.succ).2, hI2 _ ((hπ n).mem_Icc k.castSucc).2]

/-- Dyadic Riemann–Itô convergence in `P`-measure for multidimensional space-time integrands. -/
theorem
    IsFilteredIndepPreBrownian.tendstoInMeasure_dyadic_riemannIto_spacetime_multidim
    {ι Ω : Type*} [Fintype ι] {d : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F)
    {T : ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    {σ : Fin d → ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i r, LocallyBrownianIntegrable ℱ P (σ i r))
    {b : Fin d → ℝ≥0 → Ω → ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b i s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
      X t ω i = X 0 ω i + multiLocalItoIntegral hB (σ i) t ω + ∫ s in Iic t, b i s ω ∂nnvolume) :
    TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m), ∑ i : Fin d,
        spaceTimeGradCoord F i (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0) : ℝ)
          (X (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω) *
          (X ((((k + 1 : ℕ) : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω i -
           X (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω i))
      atTop
      (fun ω ↦ ∑ i : Fin d, (multiLocalItoIntegral hB (fun r s ω' ↦
          predictableLeftSample (fun u ω'' ↦
            spaceTimeGradCoord F i (u : ℝ) (X u ω'')) s ω' * σ i r s ω') T ω +
        ∫ s in Iic T, spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω ∂nnvolume)) := by
  have := hB.isProbabilityMeasure
  have hterm (i : Fin d) : TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        spaceTimeGradCoord F i (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0) : ℝ)
          (X (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω) *
          (X ((((k + 1 : ℕ) : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω i -
           X (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω i))
      atTop
      (fun ω ↦ multiLocalItoIntegral hB (fun r s ω' ↦
          predictableLeftSample (fun u ω'' ↦
            spaceTimeGradCoord F i (u : ℝ) (X u ω'')) s ω' * σ i r s ω') T ω +
        ∫ s in Iic T, spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω ∂nnvolume) :=
    hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hc
      (G := fun s ω ↦ spaceTimeGradCoord F i (s : ℝ) (X s ω))
      (fun s ↦ ((hF.continuous_spaceTimeGradCoord i).comp
        (continuous_const.prodMk continuous_id)).measurable.comp (hX_ad s))
      (hX_cont.mono fun ω hcω ↦ (hF.continuous_spaceTimeGradCoord i).comp
        (NNReal.continuous_coe.prodMk hcω))
      (fun s ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hX_ad s))
      (hσ i) (hb i) (hX.mono fun ω hω t ht ↦ hω t ht i)
  refine (tendstoInMeasure_finset_sum_real Finset.univ fun i _ ↦ hterm i).congr_left
    fun m ↦ .of_forall fun ω ↦ Finset.sum_comm

/-- Chain-rule local Brownian integrability for
`spaceTimeGradCoord F i · (predictableLeftSample X ·) * σ i r`. -/
theorem locallyBrownianIntegrable_spaceTimeGradCoord_mul {ι Ω : Type*} {d : ℕ}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    {σ : Fin d → ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i r, LocallyBrownianIntegrable ℱ P (σ i r))
    (r : ι) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦
      ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω) * σ i r s ω) := by
  refine locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦ ?_
  have hpred_X := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hg_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hF.continuous_spaceTimeGradCoord i).stronglyMeasurable.comp_measurable
      ((isStronglyPredictable_coe_time ℱ).measurable.prodMk hpred_X.measurable)
  exact (hσ i r).mul_continuous_predictable hg_pred (hX_cont.mono fun ω hcω ↦ by
    have hcG : Continuous (fun s : ℝ≥0 ↦ spaceTimeGradCoord F i (s : ℝ) (X s ω)) :=
      (hF.continuous_spaceTimeGradCoord i).comp (NNReal.continuous_coe.prodMk hcω)
    exact hcG.congr fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcω s])

private lemma integrableOn_spacetime_multidim_drift {ι : Type*} [Fintype ι] {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F)
    {X : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hX : Continuous X)
    {σ : Fin d → ι → ℝ≥0 → ℝ} {b : Fin d → ℝ≥0 → ℝ} {t : ℝ≥0}
    (hb : ∀ i, IntegrableOn (b i) (Iic t) nnvolume)
    (hσ : ∀ i r, IntegrableOn (fun s ↦ (σ i r s) ^ 2) (Ioc 0 t) nnvolume)
    (hcross_meas : ∀ i j r, AEStronglyMeasurable (fun s ↦ σ i r s * σ j r s)
      (nnvolume.restrict (Iic t))) :
    IntegrableOn (fun s : ℝ≥0 ↦
      spaceTimeTimeDeriv F (s : ℝ) (X s) +
      ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s) * b i s +
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
        spaceTimeHessCoord F i j (s : ℝ) (X s) * (∑ r : ι, σ i r s * σ j r s))
      (Iic t) nnvolume := by
  have hpath : Continuous (fun s : ℝ≥0 ↦ ((s : ℝ), X s)) :=
    NNReal.continuous_coe.prodMk hX
  have ht_int : IntegrableOn (fun s : ℝ≥0 ↦ spaceTimeTimeDeriv F (s : ℝ) (X s))
      (Iic t) nnvolume := by
    rw [← Set.Icc_bot]
    exact (hF.continuous_spaceTimeTimeDeriv.comp hpath).continuousOn.integrableOn_compact
      isCompact_Icc
  have hgrad_int : IntegrableOn (fun s : ℝ≥0 ↦
      ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s) * b i s) (Iic t) nnvolume := by
    refine integrableOn_finset_sum Finset.univ fun i _ ↦ ?_
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hF.continuous_spaceTimeGradCoord i).comp hpath).continuousOn (s := Icc (0 : ℝ≥0) t)
    exact ((hb i).norm.const_mul C).mono'
      (((hF.continuous_spaceTimeGradCoord i).comp hpath).aestronglyMeasurable.mul
        (hb i).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  have hhess_int : IntegrableOn (fun s : ℝ≥0 ↦ (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
      spaceTimeHessCoord F i j (s : ℝ) (X s) * (∑ r : ι, σ i r s * σ j r s))
      (Iic t) nnvolume := by
    refine (integrableOn_finset_sum Finset.univ fun i _ ↦
      integrableOn_finset_sum Finset.univ fun j _ ↦ ?_).const_mul (1 / 2)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hF.continuous_spaceTimeHessCoord i j).comp hpath).continuousOn (s := Icc (0 : ℝ≥0) t)
    have hcross_int : IntegrableOn (fun s : ℝ≥0 ↦ ∑ r : ι, σ i r s * σ j r s)
        (Iic t) nnvolume := by
      refine integrableOn_finset_sum Finset.univ fun r _ ↦ ?_
      have hsi : IntegrableOn (fun s ↦ (σ i r s) ^ 2) (Iic t) nnvolume :=
        (integrableOn_Iic_iff_Ioc_nnvolume _ t).mpr (hσ i r)
      have hsj : IntegrableOn (fun s ↦ (σ j r s) ^ 2) (Iic t) nnvolume :=
        (integrableOn_Iic_iff_Ioc_nnvolume _ t).mpr (hσ j r)
      exact (hsi.add hsj).mono' (hcross_meas i j r)
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|σ i r s| - |σ j r s|), sq_abs (σ i r s), sq_abs (σ j r s)])
    exact (hcross_int.norm.const_mul C).mono'
      (((hF.continuous_spaceTimeHessCoord i j).comp hpath).aestronglyMeasurable.mul
        hcross_int.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  exact (ht_int.add hgrad_int).add hhess_int

private lemma ito_formula_spacetime_multidim_fixed_time
    {ι Ω : Type*} [Fintype ι] {d : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F) (t : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    {σ : Fin d → ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i r, LocallyBrownianIntegrable ℱ P (σ i r))
    {b : Fin d → ℝ≥0 → Ω → ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b i s ω) (Iic t) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t, ∀ i : Fin d,
      X s ω i = X 0 ω i + multiLocalItoIntegral hB (σ i) s ω + ∫ u in Iic s, b i u ω ∂nnvolume) :
    (fun ω ↦ F (t : ℝ) (X t ω) - F (0 : ℝ) (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB (fun r s ω' ↦
        ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') *
          σ i r s ω') t ω +
      ∫ s in Iic t,
        (spaceTimeTimeDeriv F (s : ℝ) (X s ω) +
         ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω +
         (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
           spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
             (∑ r : ι, σ i r s ω * σ j r s ω))
        ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := Filtration.ambientNullAugmentation P ℱ
  let hB' := hB.ambientNullAugmentation
  have hle := (Filtration.ambientNullAugmentation P).le_closure ℱ
  have hσ' (i : Fin d) (r : ι) := locallyBrownianIntegrable_mono hle (hσ i r)
  have hloc (p : Fin d × ι) : ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      IsLocalizingSequence 𝒢 τ P ∧ Monotone τ ∧ (∀ n ω, 0 < τ n ω) ∧
      ∀ R, BrownianIntegrable 𝒢 P (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ R ω then
        σ p.1 p.2 s ω else 0) :=
    (hσ' p.1 p.2).exists_isLocalizingSequence_brownianIntegrable
  choose τp hτp_loc hτp_mono _ hτp_bi using hloc
  let τ (R : ℕ) (ω : Ω) : WithTop ℝ≥0 := Finset.univ.inf fun p : Fin d × ι ↦ τp p R ω
  have hτ_st (R : ℕ) : IsStoppingTime 𝒢 (τ R) :=
    isStoppingTime_finset_inf Finset.univ fun p _ ↦ (hτp_loc p).isStoppingTime R
  have hτ_mono : Monotone τ := fun R₁ R₂ hR ω ↦
    Finset.le_inf fun p hp ↦ (Finset.inf_le hp).trans (hτp_mono p hR ω)
  have hτ_top : ∀ᵐ ω ∂P, Tendsto (fun R ↦ τ R ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.mpr fun p ↦ (hτp_loc p).tendsto_top] with ω hω
    exact tendsto_finset_inf_top Finset.univ fun p _ ↦ hω p
  have hS := hB.tendstoInMeasure_dyadic_riemannIto_spacetime_multidim hc hF (T := t)
    hX_ad hX_cont hσ hb hX
  let G_pred (i : Fin d) (r : ι) (s : ℝ≥0) (ω' : Ω) : ℝ :=
    predictableLeftSample (fun u ω'' ↦ spaceTimeGradCoord F i (u : ℝ) (X u ω'')) s ω' *
      σ i r s ω'
  have hG_pred_loc (i : Fin d) (r : ι) : LocallyBrownianIntegrable ℱ P (G_pred i r) := by
    have hpred_G := isStronglyPredictable_predictableLeftSample
      (X := fun u ω ↦ spaceTimeGradCoord F i (u : ℝ) (X u ω))
      fun u ↦ (((hF.continuous_spaceTimeGradCoord i).comp
        (continuous_const.prodMk continuous_id)).measurable.comp (hX_ad u)).stronglyMeasurable
    exact (hσ i r).mul_continuous_predictable hpred_G (hX_cont.mono fun ω hcω ↦ by
      have hcG : Continuous (fun u : ℝ≥0 ↦ spaceTimeGradCoord F i (u : ℝ) (X u ω)) :=
        (hF.continuous_spaceTimeGradCoord i).comp (NNReal.continuous_coe.prodMk hcω)
      exact hcG.congr fun s ↦ (predictableLeftSample_eq_of_continuous hcG s).symm)
  have hG_sum_indist := multiLocalItoIntegral_sum_indist hB hc Finset.univ
    fun i _ r ↦ hG_pred_loc i r
  have hG_congr_r (r : ι) :
      (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
        (fun s ω' ↦ ∑ i : Fin d, G_pred i r s ω') ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (fun s ω' ↦
        ∑ i : Fin d,
          spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') * σ i r s ω') := by
    refine (hB.coord_isFilteredPreBrownianReal r).localItoIntegral_congr_indist (hc r)
      (locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦ hG_pred_loc i r)
      (locallyBrownianIntegrable_spaceTimeGradCoord_mul hF hX_ad hX_cont hσ r).isStronglyPredictable
      fun _ ↦ hX_cont.mono fun ω hcω ↦ .of_forall fun s ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hcG : Continuous (fun u : ℝ≥0 ↦ spaceTimeGradCoord F i (u : ℝ) (X u ω)) :=
      (hF.continuous_spaceTimeGradCoord i).comp (NNReal.continuous_coe.prodMk hcω)
    dsimp only [G_pred]
    rw [predictableLeftSample_eq_of_continuous
        (X := fun u ω'' ↦ spaceTimeGradCoord F i (u : ℝ) (X u ω'')) hcG s,
      predictableLeftSample_eq_of_continuous hcω s]
  have hG_congr :
      multiLocalItoIntegral hB (fun r s ω' ↦ ∑ i : Fin d, G_pred i r s ω') ≡ᵐ[P]
      multiLocalItoIntegral hB (fun r s ω' ↦
        ∑ i : Fin d,
          spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') * σ i r s ω') := by
    filter_upwards [ae_all_iff.mpr hG_congr_r] with ω hω s
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun r _ ↦ hω r s
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ R ω →
      F (t : ℝ) (X t ω) - F (0 : ℝ) (X 0 ω) =
        multiLocalItoIntegral hB (fun r s ω' ↦
          ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') *
            σ i r s ω') t ω +
        ∫ s in Iic t,
          (spaceTimeTimeDeriv F (s : ℝ) (X s ω) +
           ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω +
           (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
             spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
               (∑ r : ι, σ i r s ω * σ j r s ω))
          ∂nnvolume := by
    let σR (i : Fin d) (r : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if (s : WithTop ℝ≥0) ≤ τ R ω then σ i r s ω else 0
    have hσR_bi (i : Fin d) (r : ι) : BrownianIntegrable 𝒢 P (σR i r) := by
      have heq : σR i r = fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ R ω then
          (if (s : WithTop ℝ≥0) ≤ τp (i, r) R ω then σ i r s ω else 0) else 0 := by
        ext s ω; dsimp only [σR]
        by_cases h1 : (s : WithTop ℝ≥0) ≤ τ R ω
        · have h2 : (s : WithTop ℝ≥0) ≤ τp (i, r) R ω :=
            h1.trans (Finset.inf_le (Finset.mem_univ (i, r)))
          rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h2]
        · rw [ite_eq_right h1, ite_eq_right h1]
      rw [heq]; exact (hτp_bi (i, r) R).ite_le (hτ_st R)
    let M_R (i : Fin d) : ℝ≥0 → Ω → ℝ := indepMultiIto hB' (σR i)
    let gPM (sgn : Bool) (i j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
      ∑ r : ι, (if sgn then σR i r s ω + σR j r s ω else σR i r s ω - σR j r s ω) ^ 2
    have hgPM_nn (sgn : Bool) (i j : Fin d) (s : ℝ≥0) (ω : Ω) : 0 ≤ gPM sgn i j s ω :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hgPM_int (sgn : Bool) (i j : Fin d) :
        ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ gPM sgn i j s ω) (Ioc 0 S) nnvolume := by
      have hbi (r : ι) : BrownianIntegrable 𝒢 P
          (fun s ω ↦ if sgn then σR i r s ω + σR j r s ω else σR i r s ω - σR j r s ω) := by
        cases sgn
        · simpa using brownianIntegrable_sub (hσR_bi i r) (hσR_bi j r)
        · simpa using (hσR_bi i r).add (hσR_bi j r)
      filter_upwards [ae_all_iff.mpr fun r ↦ (hbi r).locallyBrownianIntegrable.ae_integrableOn_sq]
        with ω hω S
      exact integrableOn_finset_sum Finset.univ fun r _ ↦ hω r S
    let Q_rat := {q : ℚ // (q : ℝ) ∈ Icc 0 (t : ℝ)}
    let q_nn (q : Q_rat) : ℝ≥0 := ⟨(q : ℝ), q.property.1⟩
    let idx := Unit ⊕ ((Fin d × Fin d) × Bool × (Unit ⊕ Q_rat))
    let seq : idx → ℕ → Ω → ℝ
      | Sum.inl (), m, ω => ∑ k ∈ Finset.range (2 ^ m), ∑ i : Fin d,
          spaceTimeGradCoord F i (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0) : ℝ)
            (X (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω) *
            (X ((((k + 1 : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω i -
             X (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω i)
      | Sum.inr ((i, j), sgn, Sum.inl ()), m, ω =>
          covariationSum (fun s ↦ if sgn then M_R i s ω + M_R j s ω else M_R i s ω - M_R j s ω)
            (fun s ↦ if sgn then M_R i s ω + M_R j s ω else M_R i s ω - M_R j s ω)
            (fun l ↦ min (uniformNNRealGrid t m l) t)
      | Sum.inr ((i, j), sgn, Sum.inr q), m, ω =>
          covariationSum (fun s ↦ if sgn then M_R i s ω + M_R j s ω else M_R i s ω - M_R j s ω)
            (fun s ↦ if sgn then M_R i s ω + M_R j s ω else M_R i s ω - M_R j s ω)
            (fun l ↦ min (uniformNNRealGrid t m l) (q_nn q))
    let lim : idx → Ω → ℝ
      | Sum.inl (), ω => ∑ i : Fin d, (multiLocalItoIntegral hB (G_pred i) t ω +
          ∫ s in Iic t, spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω ∂nnvolume)
      | Sum.inr ((i, j), sgn, Sum.inl ()), ω => ∫ s in Ioc 0 t, gPM sgn i j s ω ∂nnvolume
      | Sum.inr ((i, j), sgn, Sum.inr q), ω =>
          ∫ s in Ioc 0 (q_nn q), gPM sgn i j s ω ∂nnvolume
    obtain ⟨φ, hφ, hae_seq⟩ :=
        exists_strictMono_ae_forall_countable (f := seq) (g := lim) fun a ↦ by
      rcases a with ⟨⟩ | ⟨⟨i, j⟩, sgn, ⟨⟩ | q⟩
      · exact hS
      · have hbi (r : ι) : BrownianIntegrable 𝒢 P
            (fun s ω ↦ if sgn then σR i r s ω + σR j r s ω else σR i r s ω - σR j r s ω) := by
          cases sgn
          · simpa using brownianIntegrable_sub (hσR_bi i r) (hσR_bi j r)
          · simpa using (hσR_bi i r).add (hσR_bi j r)
        have hI : (fun s ω ↦ if sgn then M_R i s ω + M_R j s ω else M_R i s ω - M_R j s ω) ≡ᵐ[P]
            indepMultiIto hB' (fun r s ω ↦
              if sgn then σR i r s ω + σR j r s ω else σR i r s ω - σR j r s ω) := by
          cases sgn
          · have hall := ae_all_iff.mpr fun r ↦
              ((hB'.coord_isFilteredPreBrownianReal r).itoIntegral_sub_indist (hc r)
                (hσR_bi i r) (hσR_bi j r)).symm
            filter_upwards [hall] with ω hω s
            simp only [Bool.false_eq_true, ↓reduceIte, M_R, indepMultiIto_apply,
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ hω r s
          · have hall := ae_all_iff.mpr fun r ↦
              ((hB'.coord_isFilteredPreBrownianReal r).itoIntegral_add_indist (hc r)
                (hσR_bi i r) (hσR_bi j r)).symm
            filter_upwards [hall] with ω hω s
            simp only [↓reduceIte, M_R, indepMultiIto_apply, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ hω r s
        have hqv := hB'.tendstoInMeasure_covariationSum_indepMultiIto hc hbi
          (fun m ↦ isGridPartition_min le_rfl (hπ m))
          (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
            (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone t)) hmesh)
        refine (hqv.congr_left fun m ↦ hI.mono fun ω hω ↦ ?_).congr_right ?_
        · dsimp only [seq]
          rw [covariationSum_def, covariationSum_def]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [← hω, ← hω]
        · filter_upwards [ae_all_iff.mpr fun r ↦
            (hbi r).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω
          dsimp only [lim, gPM]
          rw [multiItoQuadVar_apply]
          simp only [itoQuadVar_apply]
          exact (integral_finsetSum Finset.univ fun r _ ↦ hω r t).symm
      · have hbi (r : ι) : BrownianIntegrable 𝒢 P
            (fun s ω ↦ if sgn then σR i r s ω + σR j r s ω else σR i r s ω - σR j r s ω) := by
          cases sgn
          · simpa using brownianIntegrable_sub (hσR_bi i r) (hσR_bi j r)
          · simpa using (hσR_bi i r).add (hσR_bi j r)
        have hI : (fun s ω ↦ if sgn then M_R i s ω + M_R j s ω else M_R i s ω - M_R j s ω) ≡ᵐ[P]
            indepMultiIto hB' (fun r s ω ↦
              if sgn then σR i r s ω + σR j r s ω else σR i r s ω - σR j r s ω) := by
          cases sgn
          · have hall := ae_all_iff.mpr fun r ↦
              ((hB'.coord_isFilteredPreBrownianReal r).itoIntegral_sub_indist (hc r)
                (hσR_bi i r) (hσR_bi j r)).symm
            filter_upwards [hall] with ω hω s
            simp only [Bool.false_eq_true, ↓reduceIte, M_R, indepMultiIto_apply,
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ hω r s
          · have hall := ae_all_iff.mpr fun r ↦
              ((hB'.coord_isFilteredPreBrownianReal r).itoIntegral_add_indist (hc r)
                (hσR_bi i r) (hσR_bi j r)).symm
            filter_upwards [hall] with ω hω s
            simp only [↓reduceIte, M_R, indepMultiIto_apply, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ hω r s
        have hu : q_nn q ≤ t := NNReal.coe_le_coe.mp q.property.2
        have hqv := hB'.tendstoInMeasure_covariationSum_indepMultiIto hc hbi
          (fun m ↦ isGridPartition_min hu (hπ m))
          (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
            (fun m ↦ NNReal.coe_le_coe.mpr
              (partitionMesh_min_le (hπ m).monotone (q_nn q))) hmesh)
        refine (hqv.congr_left fun m ↦ hI.mono fun ω hω ↦ ?_).congr_right ?_
        · dsimp only [seq]
          rw [covariationSum_def, covariationSum_def]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [← hω, ← hω]
        · filter_upwards [ae_all_iff.mpr fun r ↦
            (hbi r).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω
          dsimp only [lim, gPM]
          rw [multiItoQuadVar_apply]
          simp only [itoQuadVar_apply]
          exact (integral_finsetSum Finset.univ fun r _ ↦ hω r (q_nn q)).symm
    have hM_cont : ∀ᵐ ω ∂P, ∀ i : Fin d, Continuous (fun s ↦ M_R i s ω) :=
      ae_all_iff.mpr fun i ↦ hB'.ae_continuous_indepMultiIto hc (hσR_bi i)
    have hstop : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ r : ι, ∀ s : ℝ≥0,
        stoppedProcess ((hB'.coord_isFilteredPreBrownianReal r).localItoIntegral (σ i r))
            (τ R) s ω =
          (hB'.coord_isFilteredPreBrownianReal r).itoIntegral (σR i r) s ω :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦
        (hB'.coord_isFilteredPreBrownianReal r
          ).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
          (hc r) (hσ' i r) (hτ_st R) (hσR_bi i r)
    have haug : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ r : ι, ∀ s : ℝ≥0,
        (hB'.coord_isFilteredPreBrownianReal r).localItoIntegral (σ i r) s ω =
          (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (σ i r) s ω :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ambientNullAugmentation_indist
          (hc r) (hσ i r)
    have hσ_sq : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ r : ι,
        IntegrableOn (fun s ↦ (σ i r s ω) ^ 2) (Ioc 0 t) nnvolume :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦
        (hσ i r).ae_integrableOn_sq.mono fun ω hω ↦ hω t
    filter_upwards [hX_cont, ae_all_iff.mpr hb, hX, hσ_sq, hM_cont,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hgPM_int true i j,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hgPM_int false i j,
      hae_seq, hstop, haug, hG_sum_indist.ae_eq_eval t, hG_congr.ae_eq_eval t]
      with ω hcX hbω hXω hσsqω hMω hgPω hgMω hseqω hstopω haugω hGsumω hGcongrω htτ
    let Vp (i j : Fin d) : StieltjesFunction ℝ :=
      densityStieltjes (fun s ↦ hgPM_nn true i j s ω) (hgPω i j)
    let Vm (i j : Fin d) : StieltjesFunction ℝ :=
      densityStieltjes (fun s ↦ hgPM_nn false i j s ω) (hgMω i j)
    have hb_ioc (k : Fin d) : IntegrableOn (fun u ↦ b k u ω) (Ioc 0 t) nnvolume :=
      (integrableOn_Iic_iff_Ioc_nnvolume _ t).mp (hbω k)
    have hX_eq_MR (i : Fin d) (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
        X r.toNNReal ω i = M_R i r.toNNReal ω +
          (X 0 ω i + ∫ u in Ioc 0 (min r.toNNReal t), b i u ω ∂nnvolume) := by
      have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hMR_eq : multiLocalItoIntegral hB (σ i) r.toNNReal ω = M_R i r.toNNReal ω := by
        simp only [multiLocalItoIntegral_apply, M_R, indepMultiIto_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hst := hstopω i k r.toNNReal
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans htτ.le)] at hst
        exact (haugω i k r.toNNReal).symm.trans hst
      rw [hXω r.toNNReal hr_le i, hMR_eq, min_eq_left hr_le, integral_Iic_eq_Ioc_nnvolume]
      ring
    have hqv_X (sgn : Bool) (i j : Fin d) :
        HasPathwiseQuadVarAlong
          (fun r : ℝ ↦ if sgn then X r.toNNReal ω i + X r.toNNReal ω j
            else X r.toNNReal ω i - X r.toNNReal ω j)
          (if sgn then Vp i j else Vm i j) 0 (t : ℝ) atTop
          (fun m l ↦ (uniformNNRealGrid t (φ m) l : ℝ)) := by
      have hbase : HasPathwiseQuadVarAlong
          (fun r : ℝ ↦ if sgn then M_R i r.toNNReal ω + M_R j r.toNNReal ω
            else M_R i r.toNNReal ω - M_R j r.toNNReal ω)
          (if sgn then Vp i j else Vm i j) 0 (t : ℝ) atTop
          (fun m l ↦ (uniformNNRealGrid t (φ m) l : ℝ)) := by
        cases sgn
        · simpa only [Bool.false_eq_true, ↓reduceIte] using
            hasPathwiseQuadVarAlong_of_clipped_covariationSum
              (M := fun s ↦ M_R i s ω - M_R j s ω) (V := Vm i j)
              ((hMω i).sub (hMω j))
              (continuous_densityStieltjes (fun s ↦ hgPM_nn false i j s ω) (hgMω i j))
              (by simp [Vm]) (fun m ↦ hπ (φ m)) (hmesh.comp hφ.tendsto_atTop)
              (by simpa [seq, lim, Vm] using hseqω (Sum.inr ((i, j), false, Sum.inl ())))
              (fun q hq ↦ by
                have hq_eq : q_nn ⟨q, hq⟩ = (q : ℝ).toNNReal :=
                  NNReal.coe_injective (Real.coe_toNNReal (q : ℝ) hq.1).symm
                dsimp only [Vm]
                rw [densityStieltjes_apply (fun s ↦ hgPM_nn false i j s ω) (hgMω i j), ← hq_eq]
                exact hseqω (Sum.inr ((i, j), false, Sum.inr ⟨q, hq⟩)))
        · simpa only [↓reduceIte] using
            hasPathwiseQuadVarAlong_of_clipped_covariationSum
              (M := fun s ↦ M_R i s ω + M_R j s ω) (V := Vp i j)
              ((hMω i).add (hMω j))
              (continuous_densityStieltjes (fun s ↦ hgPM_nn true i j s ω) (hgPω i j))
              (by simp [Vp]) (fun m ↦ hπ (φ m)) (hmesh.comp hφ.tendsto_atTop)
              (by simpa [seq, lim, Vp] using hseqω (Sum.inr ((i, j), true, Sum.inl ())))
              (fun q hq ↦ by
                have hq_eq : q_nn ⟨q, hq⟩ = (q : ℝ).toNNReal :=
                  NNReal.coe_injective (Real.coe_toNNReal (q : ℝ) hq.1).symm
                dsimp only [Vp]
                rw [densityStieltjes_apply (fun s ↦ hgPM_nn true i j s ω) (hgPω i j), ← hq_eq]
                exact hseqω (Sum.inr ((i, j), true, Sum.inr ⟨q, hq⟩)))
      have hAbv_pm : ContinuousOn (fun r : ℝ ↦
            (if sgn then X 0 ω i + X 0 ω j else X 0 ω i - X 0 ω j) +
              ∫ u in Ioc 0 (min r.toNNReal t),
                (if sgn then b i u ω + b j u ω else b i u ω - b j u ω) ∂nnvolume)
            (Icc 0 (t : ℝ)) ∧
          BoundedVariationOn (fun r : ℝ ↦
            (if sgn then X 0 ω i + X 0 ω j else X 0 ω i - X 0 ω j) +
              ∫ u in Ioc 0 (min r.toNNReal t),
                (if sgn then b i u ω + b j u ω else b i u ω - b j u ω) ∂nnvolume)
            (Icc 0 (t : ℝ)) := by
        cases sgn
        · simpa using continuousOn_and_bv_real_integral (X 0 ω i - X 0 ω j)
            ((hb_ioc i).sub (hb_ioc j))
        · simpa using continuousOn_and_bv_real_integral (X 0 ω i + X 0 ω j)
            ((hb_ioc i).add (hb_ioc j))
      refine hasPathwiseQuadVarAlong_congr_Icc
        (hbase.add_of_boundedVariationOn t.coe_nonneg hAbv_pm.1 hAbv_pm.2) fun r hr ↦ ?_
      dsimp only [Pi.add_apply]
      rw [hX_eq_MR i r hr, hX_eq_MR j r hr]
      have hint_i := (hb_ioc i).mono_set (Set.Ioc_subset_Ioc_right (min_le_right r.toNNReal t))
      have hint_j := (hb_ioc j).mono_set (Set.Ioc_subset_Ioc_right (min_le_right r.toNNReal t))
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [integral_sub hint_i hint_j]
        ring
      · simp only [↓reduceIte]
        rw [integral_add hint_i hint_j]
        ring
    have hpath := tendsto_spacetime_foellmer_ito_multidim hF
      (X := fun r : ℝ ↦ X r.toNNReal ω) (a := 0) (b := (t : ℝ)) t.coe_nonneg
      (hcX.comp continuous_real_toNNReal).continuousOn
      (N := fun m ↦ 2 ^ φ m)
      (fun m _ _ hab ↦ NNReal.coe_le_coe.mpr ((hπ (φ m)).monotone hab))
      (fun m ↦ NNReal.coe_eq_zero.mpr (hπ (φ m)).zero_eq)
      (fun m ↦ NNReal.coe_inj.mpr (hπ (φ m)).last_eq)
      (fun m i ↦ coe_sub_coe_le_partitionMesh (hπ (φ m)).monotone i)
      (hmesh.comp hφ.tendsto_atTop)
      (fun i j ↦ by simpa using hqv_X true i j)
      (fun i j ↦ by simpa using hqv_X false i j)
    have hS_lim : Tendsto (fun m ↦ ∑ k : Fin (2 ^ φ m), ∑ i : Fin d,
        spaceTimeGradCoord F i (uniformNNRealGrid t (φ m) k.castSucc : ℝ)
          (X (uniformNNRealGrid t (φ m) k.castSucc) ω) *
          (X (uniformNNRealGrid t (φ m) k.succ) ω i -
           X (uniformNNRealGrid t (φ m) k.castSucc) ω i)) atTop
        (𝓝 (multiLocalItoIntegral hB (fun r s ω' ↦
            ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') *
              σ i r s ω') t ω +
          ∑ i : Fin d, ∫ s in Iic t,
            spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω ∂nnvolume)) := by
      have h1 := hseqω (Sum.inl ())
      have hlim_eq : lim (Sum.inl ()) ω =
          multiLocalItoIntegral hB (fun r s ω' ↦
            ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') *
              σ i r s ω') t ω +
          ∑ i : Fin d, ∫ s in Iic t,
            spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω ∂nnvolume := by
        dsimp only [lim]
        rw [Finset.sum_add_distrib, hGsumω, hGcongrω]
      rw [hlim_eq] at h1
      refine h1.congr fun m ↦ ?_
      dsimp only [seq]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [uniformNNRealGrid_apply, Fin.val_castSucc, Fin.val_succ]
      push_cast
      rfl
    have hS_lim' : Tendsto (fun m ↦ ∑ k : Fin (2 ^ φ m), ∑ i : Fin d,
        spaceTimeGradCoord F i (uniformNNRealGrid t (φ m) k.castSucc : ℝ)
          (X ((uniformNNRealGrid t (φ m) k.castSucc : ℝ)).toNNReal ω) *
          (X ((uniformNNRealGrid t (φ m) k.succ : ℝ)).toNNReal ω i -
           X ((uniformNNRealGrid t (φ m) k.castSucc : ℝ)).toNNReal ω i)) atTop
        (𝓝 (multiLocalItoIntegral hB (fun r s ω' ↦
            ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') *
              σ i r s ω') t ω +
          ∑ i : Fin d, ∫ s in Iic t,
            spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω ∂nnvolume)) := by
      simpa only [Real.toNNReal_coe] using hS_lim
    have heq := tendsto_nhds_unique hS_lim' hpath
    simp only [Real.toNNReal_coe, Real.toNNReal_zero] at heq
    have htime_eq : (∫ s in (0 : ℝ)..(t : ℝ), spaceTimeTimeDeriv F s (X s.toNNReal ω)) =
        ∫ s in Iic t, spaceTimeTimeDeriv F (s : ℝ) (X s ω) ∂nnvolume := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg,
        integral_Ioc_real_eq_nnvolume (fun s ↦ spaceTimeTimeDeriv F s (X s.toNNReal ω)) t,
        integral_Iic_eq_Ioc_nnvolume]
      simp only [Real.toNNReal_coe]
    have hhess_eq (i j : Fin d) :
        (1 / 4) * ((∫ s in Ioc 0 (t : ℝ),
            spaceTimeHessCoord F i j s (X s.toNNReal ω) ∂(Vp i j).measure) -
          (∫ s in Ioc 0 (t : ℝ),
            spaceTimeHessCoord F i j s (X s.toNNReal ω) ∂(Vm i j).measure)) =
        ∫ s in Iic t, spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
          (∑ r : ι, σ i r s ω * σ j r s ω) ∂nnvolume := by
      have hcont_ij : ContinuousOn (fun s : ℝ ↦ spaceTimeHessCoord F i j s (X s.toNNReal ω))
          (Icc 0 (t : ℝ)) :=
        ((hF.continuous_spaceTimeHessCoord i j).comp
          (continuous_id.prodMk (hcX.comp continuous_real_toNNReal))).continuousOn
      rw [setIntegral_densityStieltjes_eq _ (hgPω i j) t hcont_ij,
        setIntegral_densityStieltjes_eq _ (hgMω i j) t hcont_ij]
      simp only [Real.toNNReal_coe, gPM, ↓reduceIte, Bool.false_eq_true]
      have h1 : IntegrableOn (fun s : ℝ≥0 ↦ spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
          ∑ r : ι, (σR i r s ω + σR j r s ω) ^ 2) (Ioc 0 t) nnvolume := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((hF.continuous_spaceTimeHessCoord i j).comp
            (NNReal.continuous_coe.prodMk hcX)).continuousOn (s := Icc (0 : ℝ≥0) t)
        exact ((hgPω i j t).norm.const_mul C).mono'
          (((hF.continuous_spaceTimeHessCoord i j).comp
            (NNReal.continuous_coe.prodMk hcX)).aestronglyMeasurable.mul
            (hgPω i j t).aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hC s ⟨hs.1.le, hs.2⟩) (abs_nonneg _))
      have h2 : IntegrableOn (fun s : ℝ≥0 ↦ spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
          ∑ r : ι, (σR i r s ω - σR j r s ω) ^ 2) (Ioc 0 t) nnvolume := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((hF.continuous_spaceTimeHessCoord i j).comp
            (NNReal.continuous_coe.prodMk hcX)).continuousOn (s := Icc (0 : ℝ≥0) t)
        exact ((hgMω i j t).norm.const_mul C).mono'
          (((hF.continuous_spaceTimeHessCoord i j).comp
            (NNReal.continuous_coe.prodMk hcX)).aestronglyMeasurable.mul
            (hgMω i j t).aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hC s ⟨hs.1.le, hs.2⟩) (abs_nonneg _))
      rw [← integral_sub h1 h2, ← integral_const_mul, integral_Iic_eq_Ioc_nnvolume]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hle_s : (s : WithTop ℝ≥0) ≤ τ R ω := (WithTop.coe_le_coe.mpr hs.2).trans htτ.le
      simp only [σR, ite_eq_left hle_s]
      rw [← mul_sub, ← Finset.sum_sub_distrib, mul_comm (1 / 4 : ℝ), mul_assoc]
      have hsum_eq :
          (∑ r : ι, ((σ i r s ω + σ j r s ω) ^ 2 - (σ i r s ω - σ j r s ω) ^ 2)) * (1 / 4) =
            ∑ r : ι, σ i r s ω * σ j r s ω := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsum_eq]
    rw [htime_eq] at heq
    simp_rw [hhess_eq] at heq
    have hpath_comb : Continuous (fun s : ℝ≥0 ↦ ((s : ℝ), X s ω)) :=
      NNReal.continuous_coe.prodMk hcX
    have ht_int : IntegrableOn (fun s : ℝ≥0 ↦ spaceTimeTimeDeriv F (s : ℝ) (X s ω))
        (Iic t) nnvolume := by
      rw [← Set.Icc_bot]
      exact (hF.continuous_spaceTimeTimeDeriv.comp hpath_comb).continuousOn.integrableOn_compact
        isCompact_Icc
    have hgrad_int (i : Fin d) : IntegrableOn
        (fun s : ℝ≥0 ↦ spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω) (Iic t) nnvolume := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hF.continuous_spaceTimeGradCoord i).comp hpath_comb).continuousOn (s := Icc (0 : ℝ≥0) t)
      exact ((hbω i).norm.const_mul C).mono'
        (((hF.continuous_spaceTimeGradCoord i).comp hpath_comb).aestronglyMeasurable.mul
          (hbω i).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
    have hhess_int (i j : Fin d) : IntegrableOn (fun s : ℝ≥0 ↦
        spaceTimeHessCoord F i j (s : ℝ) (X s ω) * (∑ r : ι, σ i r s ω * σ j r s ω))
        (Iic t) nnvolume := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hF.continuous_spaceTimeHessCoord i j).comp hpath_comb).continuousOn
        (s := Icc (0 : ℝ≥0) t)
      have hcross_int : IntegrableOn (fun s : ℝ≥0 ↦ ∑ r : ι, σ i r s ω * σ j r s ω)
          (Iic t) nnvolume := by
        refine integrableOn_finset_sum Finset.univ fun r _ ↦ ?_
        have hsi : IntegrableOn (fun s ↦ (σ i r s ω) ^ 2) (Iic t) nnvolume :=
          (integrableOn_Iic_iff_Ioc_nnvolume _ t).mpr (hσsqω i r)
        have hsj : IntegrableOn (fun s ↦ (σ j r s ω) ^ 2) (Iic t) nnvolume :=
          (integrableOn_Iic_iff_Ioc_nnvolume _ t).mpr (hσsqω j r)
        exact (hsi.add hsj).mono'
          ((((hσ i r).isStronglyPredictable.mul (hσ j r).isStronglyPredictable).mono
            ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (|σ i r s ω| - |σ j r s ω|),
              sq_abs (σ i r s ω), sq_abs (σ j r s ω)])
      exact (hcross_int.norm.const_mul C).mono'
        (((hF.continuous_spaceTimeHessCoord i j).comp hpath_comb).aestronglyMeasurable.mul
          hcross_int.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
    have hgrad_sum : (∑ i : Fin d, ∫ s in Iic t,
        spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω ∂nnvolume) =
        ∫ s in Iic t, ∑ i : Fin d,
          spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω ∂nnvolume :=
      (integral_finsetSum Finset.univ fun i _ ↦ hgrad_int i).symm
    have hhess_sum_int : (1 / 2) * (∑ i : Fin d, ∑ j : Fin d, ∫ s in Iic t,
        spaceTimeHessCoord F i j (s : ℝ) (X s ω) * (∑ r : ι, σ i r s ω * σ j r s ω) ∂nnvolume) =
        ∫ s in Iic t, (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
          spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
            (∑ r : ι, σ i r s ω * σ j r s ω) ∂nnvolume := by
      have h1 : ∀ i : Fin d, (∑ j : Fin d, ∫ s in Iic t,
          spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
            (∑ r : ι, σ i r s ω * σ j r s ω) ∂nnvolume) =
          ∫ s in Iic t, ∑ j : Fin d,
            spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
              (∑ r : ι, σ i r s ω * σ j r s ω) ∂nnvolume := fun i ↦
        (integral_finsetSum Finset.univ fun j _ ↦ hhess_int i j).symm
      simp_rw [h1]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrableOn_finset_sum Finset.univ fun j _ ↦ hhess_int i j, ← integral_const_mul]
    have h12 : IntegrableOn (fun s : ℝ≥0 ↦
        spaceTimeTimeDeriv F (s : ℝ) (X s ω) +
        ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω) (Iic t) nnvolume :=
      ht_int.add (integrableOn_finset_sum Finset.univ fun i _ ↦ hgrad_int i)
    have hsum_int :
        (∫ s in Iic t, spaceTimeTimeDeriv F (s : ℝ) (X s ω) ∂nnvolume) +
        (∫ s in Iic t, ∑ i : Fin d,
          spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω ∂nnvolume) +
        (∫ s in Iic t, (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
          spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
            (∑ r : ι, σ i r s ω * σ j r s ω) ∂nnvolume) =
        ∫ s in Iic t,
          (spaceTimeTimeDeriv F (s : ℝ) (X s ω) +
           ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω +
           (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
             spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
               (∑ r : ι, σ i r s ω * σ j r s ω))
          ∂nnvolume := by
      rw [← integral_add ht_int (integrableOn_finset_sum Finset.univ fun i _ ↦ hgrad_int i),
        ← integral_add h12 ((integrableOn_finset_sum Finset.univ fun i _ ↦
          integrableOn_finset_sum Finset.univ fun j _ ↦ hhess_int i j).const_mul (1 / 2))]
    rw [hgrad_sum, hhess_sum_int] at heq
    linarith
  filter_upwards [hτ_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hR R hR'

/-- **Multidimensional space-time $C^{1,2}$ Itô formula** on arbitrary raw filtered probability
spaces (simultaneous `P`-almost-sure identity for all `t ≤ T`, using `predictableLeftSample X`
for `Adapted ℱ X` processes). -/
theorem IsFilteredIndepPreBrownian.ito_formula_spacetime_multidim
    {ι Ω : Type*} [Fintype ι] {d : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F)
    {T : ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    {σ : Fin d → ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i r, LocallyBrownianIntegrable ℱ P (σ i r))
    {b : Fin d → ℝ≥0 → Ω → ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b i s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
      X t ω i = X 0 ω i + multiLocalItoIntegral hB (σ i) t ω + ∫ s in Iic t, b i s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      F (t : ℝ) (X t ω) - F (0 : ℝ) (X 0 ω) =
        multiLocalItoIntegral hB (fun r s ω' ↦
          ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') *
            σ i r s ω') t ω +
        ∫ s in Iic t,
          (spaceTimeTimeDeriv F (s : ℝ) (X s ω) +
           ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω +
           (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
             spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
               (∑ r : ι, σ i r s ω * σ j r s ω))
          ∂nnvolume := by
  let H_ito : ι → ℝ≥0 → Ω → ℝ := fun r s ω' ↦
    ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') * σ i r s ω'
  have hH_loc (r : ι) : LocallyBrownianIntegrable ℱ P (H_ito r) :=
    locallyBrownianIntegrable_spaceTimeGradCoord_mul hF hX_ad hX_cont hσ r
  let D : ℝ≥0 → Ω → ℝ := fun s ω ↦
    spaceTimeTimeDeriv F (s : ℝ) (X s ω) +
    ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω +
    (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
      spaceTimeHessCoord F i j (s : ℝ) (X s ω) * (∑ r : ι, σ i r s ω * σ j r s ω)
  have hD_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ D s ω) (Iic T) nnvolume := by
    filter_upwards [hX_cont, ae_all_iff.mpr hb,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦ (hσ i r).ae_integrableOn_sq]
      with ω hcX hbω hσsqω
    exact integrableOn_spacetime_multidim_drift hF hcX hbω (fun i r ↦ hσsqω i r T)
      fun i j r ↦ ((((hσ i r).isStronglyPredictable.mul (hσ j r).isStronglyPredictable).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hfix (t : ℝ≥0) (ht : t ≤ T) := ito_formula_spacetime_multidim_fixed_time hB hc hF t
    hX_ad hX_cont hσ (fun i ↦ (hb i).mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    (hX.mono fun _ h s hs i ↦ h s (hs.trans ht) i)
  have hRc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦
      multiLocalItoIntegral hB H_ito t ω + ∫ s in Iic t, D s ω ∂nnvolume) (Icc 0 T) := by
    filter_upwards [hB.ae_continuous_multiLocalItoIntegral hc hH_loc, hD_int] with ω hcM hdω
    have h1 := (continuousOn_and_boundedVariationOn_integral_Ioc
      ((integrableOn_Iic_iff_Ioc_nnvolume _ T).mp hdω)).1
    exact hcM.continuousOn.add (h1.congr fun t ht ↦ by
      dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc_nnvolume])
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ hcX ↦
      ((hF.continuous.comp (NNReal.continuous_coe.prodMk hcX)).sub continuous_const).continuousOn)
    hRc (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of
`IsFilteredIndepPreBrownian.ito_formula_spacetime_multidim`, with `X s ω'` appearing directly
inside `multiLocalItoIntegral`. -/
theorem IsFilteredIndepPreBrownian.ito_formula_spacetime_multidim_predictable
    {ι Ω : Type*} [Fintype ι] {d : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F)
    {T : ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    {σ : Fin d → ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i r, LocallyBrownianIntegrable ℱ P (σ i r))
    {b : Fin d → ℝ≥0 → Ω → ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b i s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
      X t ω i = X 0 ω i + multiLocalItoIntegral hB (σ i) t ω + ∫ s in Iic t, b i s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      F (t : ℝ) (X t ω) - F (0 : ℝ) (X 0 ω) =
        multiLocalItoIntegral hB (fun r s ω' ↦
          ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s ω') * σ i r s ω') t ω +
        ∫ s in Iic t,
          (spaceTimeTimeDeriv F (s : ℝ) (X s ω) +
           ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s ω) * b i s ω +
           (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
             spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
               (∑ r : ι, σ i r s ω * σ j r s ω))
          ∂nnvolume := by
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hpred_H (r : ι) : IsStronglyPredictable ℱ
      (fun s ω' ↦ ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s ω') * σ i r s ω') := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact ((hF.continuous_spaceTimeGradCoord i).stronglyMeasurable.comp_measurable
      ((isStronglyPredictable_coe_time ℱ).measurable.prodMk
        hX_pred.measurable)).mul (hσ i r).isStronglyPredictable
  have hcongr_r (r : ι) :
      (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (fun s ω' ↦
        ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') * σ i r s ω')
      ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (fun s ω' ↦
        ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s ω') * σ i r s ω') :=
    (hB.coord_isFilteredPreBrownianReal r).localItoIntegral_congr_indist (hc r)
      (locallyBrownianIntegrable_spaceTimeGradCoord_mul hF hX_ad hX_cont hσ r)
      (hpred_H r) fun _ ↦ hX_cont.mono fun ω hcω ↦ .of_forall fun s ↦
        Finset.sum_congr rfl fun i _ ↦ by rw [predictableLeftSample_eq_of_continuous hcω s]
  filter_upwards [hB.ito_formula_spacetime_multidim hc hF hX_ad hX_cont hσ hb hX,
    ae_all_iff.mpr hcongr_r] with ω hito hcr t ht
  have heq : multiLocalItoIntegral hB (fun r s ω' ↦
      ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') * σ i r s ω') t ω =
      multiLocalItoIntegral hB (fun r s ω' ↦
        ∑ i : Fin d, spaceTimeGradCoord F i (s : ℝ) (X s ω') * σ i r s ω') t ω := by
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun r _ ↦ hcr r t
  rw [← heq]
  exact hito t ht

/-- Increment form of `IsFilteredIndepPreBrownian.ito_formula_spacetime_multidim_predictable` on
`Ioc t s` for `t ≤ s ≤ T`. -/
theorem IsFilteredIndepPreBrownian.ito_formula_spacetime_multidim_sub
    {ι Ω : Type*} [Fintype ι] {d : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSpaceTimeC12 F)
    {T t s : ℝ≥0} (hts : t ≤ s) (hsT : s ≤ T)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ X u ω))
    {σ : Fin d → ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i r, LocallyBrownianIntegrable ℱ P (σ i r))
    {b : Fin d → ℝ≥0 → Ω → ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ b i u ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ u ≤ T, ∀ i : Fin d,
      X u ω i = X 0 ω i + multiLocalItoIntegral hB (σ i) u ω + ∫ v in Iic u, b i v ω ∂nnvolume) :
    ∀ᵐ ω ∂P,
      F (s : ℝ) (X s ω) - F (t : ℝ) (X t ω) =
        multiLocalItoIntegral hB (fun r u ω' ↦ (Ioc t s).indicator (fun _ ↦
          ∑ i : Fin d, spaceTimeGradCoord F i (u : ℝ) (X u ω') * σ i r u ω') u) s ω +
        ∫ u in Ioc t s,
          (spaceTimeTimeDeriv F (u : ℝ) (X u ω) +
           ∑ i : Fin d, spaceTimeGradCoord F i (u : ℝ) (X u ω) * b i u ω +
           (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
             spaceTimeHessCoord F i j (u : ℝ) (X u ω) *
               (∑ r : ι, σ i r u ω * σ j r u ω))
          ∂nnvolume := by
  let H : ι → ℝ≥0 → Ω → ℝ := fun r u ω' ↦
    ∑ i : Fin d, spaceTimeGradCoord F i (u : ℝ) (X u ω') * σ i r u ω'
  have hH_loc (r : ι) : LocallyBrownianIntegrable ℱ P (H r) := by
    refine locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦ ?_
    have hg_pred : IsStronglyPredictable ℱ
        (fun s ω' ↦ spaceTimeGradCoord F i (s : ℝ) (X s ω')) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (hF.continuous_spaceTimeGradCoord i).stronglyMeasurable.comp_measurable
        ((isStronglyPredictable_coe_time ℱ).measurable.prodMk hX_pred.measurable)
    exact (hσ i r).mul_continuous_predictable hg_pred (hX_cont.mono fun ω hcω ↦
      (hF.continuous_spaceTimeGradCoord i).comp (NNReal.continuous_coe.prodMk hcω))
  have hIoc_indist (r : ι) :
      (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
        (fun u ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ H r u ω') u) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
        (fun (u : ℝ≥0) ω' ↦ (if (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) then H r u ω' else 0) -
          (if (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) then H r u ω' else 0)) := by
    have heq : (fun (u : ℝ≥0) ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ H r u ω') u) =
        (fun (u : ℝ≥0) ω' ↦ (if (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) then H r u ω' else 0) -
          (if (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) then H r u ω' else 0)) := by
      ext u ω'
      by_cases hut : u ≤ t
      · rw [Set.indicator_of_notMem (fun h ↦ hut.not_gt (Set.mem_Ioc.mp h).1),
          ite_eq_left (WithTop.coe_le_coe.mpr (hut.trans hts)),
          ite_eq_left (WithTop.coe_le_coe.mpr hut), sub_self]
      · have htu : t < u := lt_of_not_ge hut
        by_cases hus : u ≤ s
        · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨htu, hus⟩),
            ite_eq_left (WithTop.coe_le_coe.mpr hus),
            ite_eq_right (WithTop.coe_le_coe.not.mpr hut), sub_zero]
        · rw [Set.indicator_of_notMem (fun h ↦ hus (Set.mem_Ioc.mp h).2),
            ite_eq_right (WithTop.coe_le_coe.not.mpr hus),
            ite_eq_right (WithTop.coe_le_coe.not.mpr hut), sub_self]
    rw [heq]
  have hsub_stoch :
      multiLocalItoIntegral hB (fun r u ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ H r u ω') u) s =ᵐ[P]
      fun ω ↦ multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω := by
    have hall : ∀ᵐ ω ∂P, ∀ r : ι,
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun u ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ H r u ω') u) s ω =
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) s ω -
          (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) t ω := by
      refine ae_all_iff.mpr fun r ↦ ?_
      have hs1 := (hIoc_indist r).ae_eq_eval s
      have hs2 := ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_sub_indist (hc r)
        ((hH_loc r).ite_le (isStoppingTime_const ℱ s))
        ((hH_loc r).ite_le (isStoppingTime_const ℱ t))).ae_eq_eval s
      have hs3 := ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ite_le_indist (hc r)
        (hH_loc r) (isStoppingTime_const ℱ s)).ae_eq_eval s
      have hs4 := ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ite_le_indist (hc r)
        (hH_loc r) (isStoppingTime_const ℱ t)).ae_eq_eval s
      filter_upwards [hs1, hs2, hs3, hs4] with ω h1 h2 h3 h4
      have hss : stoppedProcess
          ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r))
          (fun _ ↦ (s : WithTop ℝ≥0)) s ω =
          (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) s ω :=
        stoppedProcess_eq_of_le le_rfl
      have hst : stoppedProcess
          ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r))
          (fun _ ↦ (t : WithTop ℝ≥0)) s ω =
          (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) t ω := by
        rw [stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (t : WithTop ℝ≥0))
          (WithTop.coe_le_coe.mpr hts)]
        rfl
      dsimp only [Pi.sub_apply] at h2
      rw [h1]
      change (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          ((fun (u : ℝ≥0) ω' ↦ if (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) then H r u ω' else 0) -
           (fun (u : ℝ≥0) ω' ↦ if (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) then H r u ω' else 0))
          s ω =
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) s ω -
          (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) t ω
      rw [h2, h3, h4, hss, hst]
    filter_upwards [hall] with ω hω
    simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ hω r
  let D : ℝ≥0 → Ω → ℝ := fun u ω ↦
    spaceTimeTimeDeriv F (u : ℝ) (X u ω) +
    ∑ i : Fin d, spaceTimeGradCoord F i (u : ℝ) (X u ω) * b i u ω +
    (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
      spaceTimeHessCoord F i j (u : ℝ) (X u ω) * (∑ r : ι, σ i r u ω * σ j r u ω)
  have hD_int : ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ D u ω) (Iic T) nnvolume := by
    filter_upwards [hX_cont, ae_all_iff.mpr hb,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦ (hσ i r).ae_integrableOn_sq]
      with ω hcX hbω hσsqω
    exact integrableOn_spacetime_multidim_drift hF hcX hbω (fun i r ↦ hσsqω i r T)
      fun i j r ↦ ((((hσ i r).isStronglyPredictable.mul (hσ j r).isStronglyPredictable).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  filter_upwards [hB.ito_formula_spacetime_multidim_predictable hc hF hX_pred hX_cont hσ hb hX,
    hsub_stoch, hD_int] with ω hito hstoch hDω
  have hs := hito s hsT
  have ht := hito t (hts.trans hsT)
  have hdrift_sub :
      (∫ u in Iic s, D u ω ∂nnvolume) - (∫ u in Iic t, D u ω ∂nnvolume) =
        ∫ u in Ioc t s, D u ω ∂nnvolume := by
    have hDs : IntegrableOn (fun u ↦ D u ω) (Ioc 0 s) nnvolume :=
      (integrableOn_Iic_iff_Ioc_nnvolume _ s).mp (hDω.mono_set (Iic_subset_Iic.mpr hsT))
    rw [integral_Iic_eq_Ioc_nnvolume, integral_Iic_eq_Ioc_nnvolume,
      ← Ioc_union_Ioc_eq_Ioc (zero_le (a := t)) hts,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hDs.mono_set (Set.Ioc_subset_Ioc_right hts))
        (hDs.mono_set (Set.Ioc_subset_Ioc_left zero_le))]
    ring
  rw [hstoch]
  dsimp only [H, D] at hs ht hdrift_sub ⊢
  linarith

end StochasticMultidimIto

end ProbabilityTheory

end
