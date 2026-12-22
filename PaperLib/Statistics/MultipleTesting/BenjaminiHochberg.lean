module

public import PaperLib.Statistics.MultipleTesting.StepUp

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Benjamini--Hochberg FDR Control and Expected False-Discovery Bounds

Reusable Layer 3 multiple testing theory for the Benjamini--Hochberg linear step-up procedure,
building on `PaperLib.Statistics.MultipleTesting.StepUp`:

1. **Benjamini--Hochberg FDR control and exact uniform identity**: the super-uniform FDR upper
   bound (`Statistics.integral_bh_fdp_le`, `Statistics.fdr_bhRejectionSet_le`) and the exact
   uniform `[0, 1]` FDR identity (`Statistics.integral_bh_fdp_eq`,
   `Statistics.fdr_bhRejectionSet_eq`), together with `iIndepFun` specializations.
2. **Expected false-discovery bound**: for `α ∈ [0, 1)` and mutually independent super-uniform
   null `p`-values on `I₀`, `Statistics.integral_card_bhRejectionSet_inter_le` proves
   `∫ x, #(bhRejectionSet α (P · x) ∩ I₀) ∂μ ≤ α / (1 - α) * #I₀ᶜ + α / (1 - α) ^ 2`.
3. **Non-vacuity witness**: an explicit `[Nontrivial]` two-hypothesis model on `Fin 2 → ℝ` with
   independent uniform `[0, 1]` `p`-values satisfying all hypotheses of the exact BH FDR identity.

Error proportions (`fdp`, `fnp`, `fdr`, `fnr`, `combinedTestingRisk`), general step-up definitions
(`stepUpCount`, `stepUpSet`, `stepUpLeaveOneOutCount`), and Benjamini--Hochberg critical values
(`bhThreshold`, `bhCount`, `bhRejectionSet`) live in
`PaperLib.Statistics.MultipleTesting.StepUp`.

## Main declarations

- `Statistics.integral_bh_fdp_le`, `Statistics.fdr_bhRejectionSet_le`,
  `Statistics.integral_bh_fdp_le_of_iIndepFun`, `Statistics.fdr_bhRejectionSet_le_of_iIndepFun`.
- `Statistics.integral_bh_fdp_eq`, `Statistics.fdr_bhRejectionSet_eq`,
  `Statistics.integral_bh_fdp_eq_of_iIndepFun`, `Statistics.fdr_bhRejectionSet_eq_of_iIndepFun`.
- `Statistics.integral_card_bhRejectionSet_inter_le`,
  `Statistics.integral_falseDiscoveries_bhRejectionSet_le`,
  `Statistics.integral_card_bhRejectionSet_inter_le_of_iIndepFun`.
- `Statistics.uniformUnitIntervalMeasure`, `Statistics.bhUniformWitnessMeasure`,
  `Statistics.bhUniformWitness_fdr_eq`.

## References

* Kweku Abraham, Ismael Castillo, Etienne Roquain, *Sharp multiple testing boundary for sparse
  sequences*, arXiv:2109.13601 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PaperLib.Statistics
open scoped Finset

namespace Statistics

/-! ### Benjamini--Hochberg FDR upper bound and exact uniform identity -/

section BenjaminiHochbergFDR

private theorem measurable_finset_sup_nat {𝒳 κ : Type*} [MeasurableSpace 𝒳]
    (s : Finset κ) (f : κ → 𝒳 → ℕ) (hf : ∀ k ∈ s, Measurable (f k)) :
    Measurable fun x ↦ s.sup (f · x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | insert a s _ ih =>
    have h_eq : (fun x ↦ (insert a s).sup (f · x)) =
        fun x ↦ if f a x ≤ s.sup (f · x) then s.sup (f · x) else f a x := by
      ext x; rw [Finset.sup_insert]; change max (f a x) (s.sup (f · x)) = _; split_ifs <;> omega
    rw [h_eq]
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    exact Measurable.ite (measurableSet_le ha hs) hs ha

private theorem integral_ite_const {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {P : 𝒳 → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x}) (c : ℝ) :
    ∫ x, (if P x then c else 0) ∂μ = μ.real {x | P x} * c := by
  have h_ind : (fun x ↦ if P x then c else 0) = {x | P x}.indicator (fun _ ↦ c) := by
    ext x; simp [Set.indicator]
  rw [h_ind, integral_indicator hP, setIntegral_const, smul_eq_mul]

private theorem integrable_ite_const {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsFiniteMeasure μ] {P : 𝒳 → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x})
    (c : ℝ) :
    Integrable (fun x ↦ if P x then c else 0) μ := by
  have h_ind : (fun x ↦ if P x then c else 0) = {x | P x}.indicator (fun _ ↦ c) := by
    ext x; simp [Set.indicator]
  rw [h_ind]
  exact (integrable_const c).indicator hP

private theorem measurable_of_finset_domain {ι β : Type*} [Finite ι] [MeasurableSpace β]
    (f : Finset ι → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private noncomputable def leaveOneOutFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (i : ι) (q : {j : ι // j ≠ i} → ℝ) : ℕ := by
  classical
  exact (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
    if k ≤ 1 + ∑ j : {j : ι // j ≠ i}, (if q j ≤ τ k then (1 : ℕ) else 0) then k else 0

private theorem stepUpLeaveOneOutCount_eq_leaveOneOutFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (p : ι → ℝ) (i : ι) :
    stepUpLeaveOneOutCount τ p i = leaveOneOutFun τ i (fun j ↦ p j.val) := by
  classical
  rw [stepUpLeaveOneOutCount_def, leaveOneOutFun]
  refine Finset.sup_congr rfl fun k _ ↦ ?_
  have hcard : #(@Finset.filter ι (fun j ↦ p j ≤ τ k)
        (Classical.decPred _) (Finset.univ.erase i)) =
      ∑ j : {j : ι // j ≠ i}, (if p j.val ≤ τ k then (1 : ℕ) else 0) := by
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j hj ↦ ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ
          _⟩,
        (Finset.mem_filter.mp hj).2⟩, rfl⟩)
  simp only [hcard]

private theorem measurable_leaveOneOutFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (i : ι) :
    Measurable (leaveOneOutFun τ i) := by
  unfold leaveOneOutFun
  refine measurable_finset_sup_nat _ _ fun k _ ↦ ?_
  have hsum : Measurable fun q : {j : ι // j ≠ i} → ℝ ↦
      ∑ j : {j : ι // j ≠ i}, (if q j ≤ τ k then (1 : ℕ) else 0) :=
    Finset.measurable_fun_sum _ fun j _ ↦
      Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
        measurable_const measurable_const
  exact Measurable.ite (measurableSet_le measurable_const (measurable_const.add hsum))
    measurable_const measurable_const

private theorem indepFun_coord_rest_of_iIndepFun {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {P : ι → 𝒳 → ℝ}
    (hP_indep : iIndepFun P μ) (hP_meas : ∀ i, Measurable (P i)) (i : ι) :
    IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.val x) μ := by
  have hdisj : Disjoint ({i} : Set ι) {j | j ≠ i} :=
    Set.disjoint_singleton_left.mpr fun h ↦ h rfl
  have hind := hP_indep.indepFun_set {i} {j | j ≠ i} hdisj hP_meas
  exact hind.comp (measurable_pi_apply (⟨i, Set.mem_singleton i⟩ : ↥({i} : Set ι)))
    (Measurable.of_eval fun (j : {j : ι // j ≠ i}) ↦
      measurable_pi_apply (⟨j.val, j.property⟩ : ↥({j : ι | j ≠ i})))

private theorem indepFun_leaveOneOut {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} (τ : ℕ → ℝ) {P : ι → 𝒳 → ℝ} {i : ι}
    (h_ind : IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.val x) μ) :
    IndepFun (P i) (fun x ↦ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i) μ := by
  have h_eq : (fun x ↦ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i) =
      leaveOneOutFun τ i ∘ (fun x (j : {j : ι // j ≠ i}) ↦ P j.val x) :=
    funext fun x ↦ stepUpLeaveOneOutCount_eq_leaveOneOutFun τ (fun j ↦ P j x) i
  rw [h_eq]
  exact h_ind.comp measurable_id (measurable_leaveOneOutFun τ i)

private theorem bh_fdp_pointwise_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I₀ : Finset ι) {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    (#(bhRejectionSet α p ∩ I₀) : ℝ) / max (#(bhRejectionSet α p) : ℝ) 1 =
      ∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        if p i ≤ bhThreshold ι α k ∧ stepUpLeaveOneOutCount (bhThreshold ι α) p i = k
        then (k : ℝ)⁻¹ else 0 := by
  classical
  have hτ : MonotoneOn (bhThreshold ι α) (Set.Icc 1 (Fintype.card ι)) :=
    (monotone_bhThreshold ι hα).monotoneOn _
  by_cases hne : (bhRejectionSet α p).Nonempty
  · set m := #(bhRejectionSet α p)
    have hm₁ : 1 ≤ m := Finset.Nonempty.card_pos hne
    have hm_max : max (m : ℝ) 1 = (m : ℝ) := max_eq_left (by exact_mod_cast hm₁)
    have hfilter_eq : bhRejectionSet α p ∩ I₀ = I₀.filter (· ∈ bhRejectionSet α p) := by
      rw [Finset.inter_comm, Finset.filter_mem_eq_inter]
    rw [hm_max, div_eq_mul_inv, hfilter_eq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_k :
        (∑ k ∈ Finset.Icc 1 (Fintype.card ι),
          if p i ≤ bhThreshold ι α k ∧ stepUpLeaveOneOutCount (bhThreshold ι α) p i = k
          then (k : ℝ)⁻¹ else 0) =
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
          if i ∈ bhRejectionSet α p ∧ m = k then (k : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have heq := mem_stepUpSet_and_card_eq_iff hτ p hk.1 hk.2 (i := i)
      simp only [bhRejectionSet_def, m, heq]
    rw [hsum_k]
    by_cases hi : i ∈ bhRejectionSet α p
    · simp only [hi, true_and, ↓reduceIte, Nat.cast_one, one_mul]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm.symm]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hm₁, Finset.card_le_univ _⟩) hnot
    · simp [hi]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [hne, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hfalse : ¬ (p i ≤ bhThreshold ι α k ∧
        stepUpLeaveOneOutCount (bhThreshold ι α) p i = k) := fun h ↦
      Finset.notMem_empty i (hne ▸ ((mem_stepUpSet_and_card_eq_iff hτ p hk.1 hk.2).mpr h).1)
    simp [hfalse]

private theorem measureReal_le_of_superUniform {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {f : 𝒳 → ℝ}
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | f x ≤ u} ≤ u) {v : ℝ} (hv : 0 ≤ v) :
    μ.real {x | f x ≤ v} ≤ v := by
  by_cases hv1 : v ≤ 1
  · exact hf v ⟨hv, hv1⟩
  · have h1 : μ.real {x | f x ≤ v} ≤ 1 := by simp
    linarith

private theorem sum_measureReal_leaveOneOut_eq_one {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (τ : ℕ → ℝ) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ j, Measurable (P j)) (i : ι) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
      μ.real {x | stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} = 1 := by
  have hm_loo := measurable_stepUpLeaveOneOutCount τ hP_meas i
  have hdisj : (Finset.Icc 1 (Fintype.card ι) : Set ℕ).PairwiseDisjoint
      fun k ↦ {x | stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_eq_fun hm_loo measurable_const)]
  have huniv : (⋃ k ∈ Finset.Icc 1 (Fintype.card ι),
      {x | stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k}) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_univ, iff_true]
    exact ⟨stepUpLeaveOneOutCount τ (fun j ↦ P j x) i,
      ⟨one_le_stepUpLeaveOneOutCount τ _ i, stepUpLeaveOneOutCount_le_card τ _ i⟩, rfl⟩
  rw [huniv]; simp

private theorem bh_integral_fdp_eq_sum_mul {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (I₀ : Finset ι) {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ∀ i ∈ I₀, IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.val x) μ) :
    ∫ x, (#(bhRejectionSet α (fun i ↦ P i x) ∩ I₀) : ℝ) /
        max (#(bhRejectionSet α (fun i ↦ P i x)) : ℝ) 1 ∂μ =
      ∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        (k : ℝ)⁻¹ * μ.real {x | P i x ≤ bhThreshold ι α k} *
          μ.real {x | stepUpLeaveOneOutCount (bhThreshold ι α) (fun j ↦ P j x) i = k} := by
  classical
  simp_rw [bh_fdp_pointwise_eq_sum I₀ hα]
  have hAB_meas (i : ι) (k : ℕ) :
      MeasurableSet {x | P i x ≤ bhThreshold ι α k ∧
        stepUpLeaveOneOutCount (bhThreshold ι α) (fun j ↦ P j x) i = k} :=
    (measurableSet_le (hP_meas i) measurable_const).inter
      (measurableSet_eq_fun (measurable_stepUpLeaveOneOutCount (bhThreshold ι α) hP_meas i)
        measurable_const)
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun k _ ↦
    integrable_ite_const (hAB_meas i k) (k : ℝ)⁻¹]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ integrable_ite_const (hAB_meas i k) (k : ℝ)⁻¹]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_ite_const (hAB_meas i k)]
  have hind := indepFun_leaveOneOut (bhThreshold ι α) (hP_indep i hi)
  have hAB : μ {x | P i x ≤ bhThreshold ι α k ∧
        stepUpLeaveOneOutCount (bhThreshold ι α) (fun j ↦ P j x) i = k} =
      μ {x | P i x ≤ bhThreshold ι α k} *
        μ {x | stepUpLeaveOneOutCount (bhThreshold ι α) (fun j ↦ P j x) i = k} :=
    hind.measure_inter_preimage_eq_mul _ _ measurableSet_Iic (measurableSet_singleton k)
  simp only [Measure.real, hAB, ENNReal.toReal_mul]
  ring

/-- Super-uniform Benjamini--Hochberg FDR upper bound for an arbitrary null subset `I₀ : Finset ι`:
when `0 ≤ α` and each null `P i` (`i ∈ I₀`) is super-uniform and independent of `(P j)_{j ≠ i}`,
the expected false discovery proportion is at most `α * #I₀ / max #ι 1`. -/
theorem integral_bh_fdp_le {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (I₀ : Finset ι) {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ∀ i ∈ I₀, IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.val x) μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    ∫ x, (#(bhRejectionSet α (fun i ↦ P i x) ∩ I₀) : ℝ) /
        max (#(bhRejectionSet α (fun i ↦ P i x)) : ℝ) 1 ∂μ ≤
      α * (#I₀ : ℝ) / max (Fintype.card ι : ℝ) 1 := by
  by_cases hι : IsEmpty ι
  · have hI₀ : I₀ = ∅ := Finset.eq_empty_of_isEmpty I₀
    have hem (x : 𝒳) : bhRejectionSet α (fun i ↦ P i x) = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hI₀, hem]
  · rw [not_isEmpty_iff] at hι
    have hmax : max (Fintype.card ι : ℝ) 1 = (Fintype.card ι : ℝ) :=
      max_eq_left (by exact_mod_cast Fintype.card_pos)
    rw [hmax, bh_integral_fdp_eq_sum_mul I₀ hα hP_meas hP_indep]
    calc
      ∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
          (k : ℝ)⁻¹ * μ.real {x | P i x ≤ bhThreshold ι α k} *
            μ.real {x | stepUpLeaveOneOutCount (bhThreshold ι α) (fun j ↦ P j x) i = k}
        ≤ ∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
            (α / (Fintype.card ι : ℝ)) *
              μ.real {x | stepUpLeaveOneOutCount (bhThreshold ι α) (fun j ↦ P j x) i = k} := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
          have hprob := measureReal_le_of_superUniform (hP_unif i hi) (bhThreshold_nonneg ι hα k)
          have hmul : (k : ℝ)⁻¹ * μ.real {x | P i x ≤ bhThreshold ι α k} ≤
              α / (Fintype.card ι : ℝ) := by
            refine (mul_le_mul_of_nonneg_left hprob (by positivity)).trans_eq ?_
            rw [bhThreshold_def]; field_simp [hk_pos.ne']
          exact mul_le_mul_of_nonneg_right hmul MeasureTheory.measureReal_nonneg
      _ = ∑ i ∈ I₀, (α / (Fintype.card ι : ℝ)) *
            ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
              μ.real {x | stepUpLeaveOneOutCount (bhThreshold ι α) (fun j ↦ P j x) i = k} :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = α * (#I₀ : ℝ) / (Fintype.card ι : ℝ) := by
          simp_rw [sum_measureReal_leaveOneOut_eq_one (bhThreshold ι α) hP_meas, mul_one,
            Finset.sum_const, nsmul_eq_mul]
          ring

/-- Super-uniform Benjamini--Hochberg FDR upper bound specialized to `Statistics.fdr`. -/
theorem fdr_bhRejectionSet_le {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ∀ i ∈ trueNulls H μ,
      IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.val x) μ)
    (hP_unif : ∀ i ∈ trueNulls H μ,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    fdr H μ (fun x ↦ bhRejectionSet α (fun i ↦ P i x)) ≤
      α * (#(trueNulls H μ) : ℝ) / max (Fintype.card ι : ℝ) 1 := by
  simpa [fdr_def, fdp_def, falseDiscoveries_def] using
    integral_bh_fdp_le (trueNulls H μ) hα hP_meas hP_indep hP_unif

/-- Super-uniform Benjamini--Hochberg FDR upper bound under full mutual independence
`iIndepFun P μ`. -/
theorem integral_bh_fdp_le_of_iIndepFun {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    (I₀ : Finset ι) {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    ∫ x, (#(bhRejectionSet α (fun i ↦ P i x) ∩ I₀) : ℝ) /
        max (#(bhRejectionSet α (fun i ↦ P i x)) : ℝ) 1 ∂μ ≤
      α * (#I₀ : ℝ) / max (Fintype.card ι : ℝ) 1 := by
  have : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  exact integral_bh_fdp_le I₀ hα hP_meas
    (fun i _ ↦ indepFun_coord_rest_of_iIndepFun hP_indep hP_meas i) hP_unif

/-- Super-uniform `Statistics.fdr` upper bound under full mutual independence `iIndepFun P μ`. -/
theorem fdr_bhRejectionSet_le_of_iIndepFun {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i ∈ trueNulls H μ,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    fdr H μ (fun x ↦ bhRejectionSet α (fun i ↦ P i x)) ≤
      α * (#(trueNulls H μ) : ℝ) / max (Fintype.card ι : ℝ) 1 := by
  have : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  exact fdr_bhRejectionSet_le H hα hP_meas
    (fun i _ ↦ indepFun_coord_rest_of_iIndepFun hP_indep hP_meas i) hP_unif

/-- Exact Benjamini--Hochberg FDR identity: when `ι` is nonempty, `α ∈ [0, 1]`, and each null
`P i` (`i ∈ I₀`) has uniform `[0, 1]` marginal and is independent of `(P j)_{j ≠ i}`, the
expected false discovery proportion equals `α * #I₀ / #ι`. -/
theorem integral_bh_fdp_eq {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    [Nonempty ι] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (I₀ : Finset ι) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ∀ i ∈ I₀, IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.val x) μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} = u) :
    ∫ x, (#(bhRejectionSet α (fun i ↦ P i x) ∩ I₀) : ℝ) /
        max (#(bhRejectionSet α (fun i ↦ P i x)) : ℝ) 1 ∂μ =
      α * (#I₀ : ℝ) / (Fintype.card ι : ℝ) := by
  rw [bh_integral_fdp_eq_sum_mul I₀ hα₀ hP_meas hP_indep]
  have h_sum_i :
      ∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
          (k : ℝ)⁻¹ * μ.real {x | P i x ≤ bhThreshold ι α k} *
            μ.real {x | stepUpLeaveOneOutCount (bhThreshold ι α) (fun j ↦ P j x) i = k} =
        ∑ i ∈ I₀, (α / (Fintype.card ι : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
            μ.real {x | stepUpLeaveOneOutCount (bhThreshold ι α) (fun j ↦ P j x) i = k} := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    rw [hP_unif i hi _ ⟨bhThreshold_nonneg ι hα₀ k, bhThreshold_le_one ι hα₁ hk.2⟩,
      bhThreshold_def]
    congr 1; field_simp [hk_pos.ne']
  rw [h_sum_i]
  simp_rw [sum_measureReal_leaveOneOut_eq_one (bhThreshold ι α) hP_meas, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- Exact Benjamini--Hochberg FDR identity specialized to `Statistics.fdr`. -/
theorem fdr_bhRejectionSet_eq {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    [Nonempty ι] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ∀ i ∈ trueNulls H μ,
      IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.val x) μ)
    (hP_unif : ∀ i ∈ trueNulls H μ,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} = u) :
    fdr H μ (fun x ↦ bhRejectionSet α (fun i ↦ P i x)) =
      α * (#(trueNulls H μ) : ℝ) / (Fintype.card ι : ℝ) := by
  simpa [fdr_def, fdp_def, falseDiscoveries_def] using
    integral_bh_fdp_eq (trueNulls H μ) hα₀ hα₁ hP_meas hP_indep hP_unif

/-- Exact Benjamini--Hochberg FDR identity under full mutual independence `iIndepFun P μ`. -/
theorem integral_bh_fdp_eq_of_iIndepFun {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] [Nonempty ι] {μ : Measure 𝒳}
    (I₀ : Finset ι) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} = u) :
    ∫ x, (#(bhRejectionSet α (fun i ↦ P i x) ∩ I₀) : ℝ) /
        max (#(bhRejectionSet α (fun i ↦ P i x)) : ℝ) 1 ∂μ =
      α * (#I₀ : ℝ) / (Fintype.card ι : ℝ) := by
  have : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  exact integral_bh_fdp_eq I₀ hα₀ hα₁ hP_meas
    (fun i _ ↦ indepFun_coord_rest_of_iIndepFun hP_indep hP_meas i) hP_unif

/-- Exact `Statistics.fdr` identity under full mutual independence `iIndepFun P μ`. -/
theorem fdr_bhRejectionSet_eq_of_iIndepFun {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] [Nonempty ι] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i ∈ trueNulls H μ,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} = u) :
    fdr H μ (fun x ↦ bhRejectionSet α (fun i ↦ P i x)) =
      α * (#(trueNulls H μ) : ℝ) / (Fintype.card ι : ℝ) := by
  have : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  exact fdr_bhRejectionSet_eq H hα₀ hα₁ hP_meas
    (fun i _ ↦ indepFun_coord_rest_of_iIndepFun hP_indep hP_meas i) hP_unif

end BenjaminiHochbergFDR

/-! ### Expected false-discovery bound for Benjamini--Hochberg -/

section ExpectedFalseDiscoveries

private noncomputable def shiftedNullCount {ι : Type*} [Fintype ι]
    (α : ℝ) (J : Finset ι) (s : ℕ) (p : ι → ℝ) : ℕ :=
  stepUpCount (fun m ↦ α * (s + m : ℝ) / (Fintype.card ι : ℝ)) (fun j : ↥J ↦ p j.val)

private theorem card_bhRejectionSet_inter_le_shiftedNullCount {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I₀ : Finset ι) {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    #(bhRejectionSet α p ∩ I₀) ≤ shiftedNullCount α I₀ (#I₀ᶜ) p := by
  classical
  set m := #(bhRejectionSet α p ∩ I₀)
  by_cases hm0 : m = 0
  · simp [hm0]
  have hm₁ : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hm₂ : m ≤ Fintype.card ↥I₀ := by
    rw [Fintype.card_coe]; exact Finset.card_le_card Finset.inter_subset_right
  have hk_le : bhCount α p ≤ #I₀ᶜ + m := by
    rw [← card_bhRejectionSet hα p]
    have hpart : #(bhRejectionSet α p) =
        #(bhRejectionSet α p ∩ I₀) + #(bhRejectionSet α p ∩ I₀ᶜ) := by
      rw [← Finset.card_union_of_disjoint
        (disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]
    have hcomp : #(bhRejectionSet α p ∩ I₀ᶜ) ≤ #I₀ᶜ :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  rw [shiftedNullCount]
  refine le_stepUpCount_of_le_card_filter _ _ hm₁ hm₂ ?_
  have hsub : (bhRejectionSet α p).subtype (· ∈ I₀) ⊆
      Finset.univ.filter fun j : ↥I₀ ↦
        p j.val ≤ α * ((#I₀ᶜ : ℝ) + m) / (Fintype.card ι : ℝ) := by
    intro j hj
    rw [Finset.mem_subtype, bhRejectionSet_def, mem_stepUpSet_iff, ← bhCount_def] at hj
    have hthresh : bhThreshold ι α (bhCount α p) ≤
        α * ((#I₀ᶜ : ℝ) + m) / (Fintype.card ι : ℝ) := by
      rw [bhThreshold_def]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk_le) hα) (Nat.cast_nonneg _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2.trans hthresh⟩
  have hm_sub : m = #((bhRejectionSet α p).subtype (· ∈ I₀)) := by
    rw [Finset.card_subtype, Finset.filter_mem_eq_inter]
  exact hm_sub.le.trans (Finset.card_le_card hsub)

private theorem leaveOneOut_shifted_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (J : Finset ι) (s : ℕ) (p : ι → ℝ) {i : ι} (hi : i ∈ J) :
    stepUpLeaveOneOutCount (fun m ↦ α * (s + m : ℝ) / (Fintype.card ι : ℝ))
        (fun j : ↥J ↦ p j.val) ⟨i, hi⟩ =
      1 + shiftedNullCount α (J.erase i) (s + 1) p := by
  classical
  let τ : ℕ → ℝ := fun m ↦ α * (s + m : ℝ) / (Fintype.card ι : ℝ)
  let τ' : ℕ → ℝ := fun m ↦ α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)
  have hτ_shift (m : ℕ) : τ (1 + m) = τ' m := by simp [τ, τ', add_assoc]
  have hcard_shift (m : ℕ) :
      #((Finset.univ.erase (⟨i, hi⟩ : ↥J)).filter fun j : ↥J ↦ p j.val ≤ τ (1 + m)) =
        #(Finset.univ.filter fun j : ↥(J.erase i) ↦ p j.val ≤ τ' m) := by
    rw [hτ_shift m]
    refine Finset.card_bij (fun j hj ↦ ⟨j.val, Finset.mem_erase.mpr
        ⟨fun hji ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
            (Subtype.ext hji), j.property⟩⟩)
      (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(J.erase i) → ι) h))
      (fun j hj ↦ ⟨⟨j.val, Finset.mem_of_mem_erase j.property⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp j.property).1
            (congrArg Subtype.val heq),
          Finset.mem_univ _⟩, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
  have hcard_J : Fintype.card ↥J = 1 + Fintype.card ↥(J.erase i) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem hi]
    have hpos : 1 ≤ #J := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  refine le_antisymm ?_ ?_
  · set L := stepUpLeaveOneOutCount τ (fun j : ↥J ↦ p j.val) ⟨i, hi⟩
    have hL₁ : 1 ≤ L := one_le_stepUpLeaveOneOutCount τ _ _
    have hL₂ : L ≤ Fintype.card ↥J := stepUpLeaveOneOutCount_le_card τ _ _
    by_cases hL_eq : L = 1
    · omega
    have hL_f' : L ≤ 1 + #((Finset.univ.erase (⟨i, hi⟩ : ↥J)).filter
        fun j : ↥J ↦ p j.val ≤ τ (1 + (L - 1))) := by
      have hL_split : L = 1 + (L - 1) := by omega
      simpa only [← hL_split] using
        stepUpLeaveOneOutCount_le_one_add_card_filter τ (fun j : ↥J ↦ p j.val) ⟨i, hi⟩
    rw [hcard_shift (L - 1)] at hL_f'
    have hm_le : L - 1 ≤ shiftedNullCount α (J.erase i) (s + 1) p :=
      le_stepUpCount_of_le_card_filter τ' _ (by omega) (by omega) (by omega)
    omega
  · rw [shiftedNullCount]
    set R := stepUpCount τ' (fun j : ↥(J.erase i) ↦ p j.val)
    by_cases hR0 : R = 0
    · rw [hR0, add_zero]; exact one_le_stepUpLeaveOneOutCount τ _ _
    have hR_pos : 0 < R := Nat.pos_of_ne_zero hR0
    have hR_le : R ≤ Fintype.card ↥(J.erase i) := stepUpCount_le_card τ' _
    have hR_f' : R ≤ #(Finset.univ.filter fun j : ↥(J.erase i) ↦ p j.val ≤ τ' R) := by
      convert stepUpCount_le_card_filter_of_pos τ' (fun j : ↥(J.erase i) ↦ p j.val) hR_pos
    refine le_stepUpLeaveOneOutCount_of_le τ _ _ (by omega) (by rw [hcard_J]; omega) ?_
    rw [hcard_shift R]; omega

private theorem measurable_shiftedNullCount {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    (α : ℝ) (J : Finset ι) (s : ℕ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ shiftedNullCount α J s (fun i ↦ P i x) :=
  measurable_stepUpCount _ fun j ↦ hP j.val

private theorem indepFun_coord_shiftedNullCount {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} (I₀ : Finset ι) (α : ℝ)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun (fun (i : ↥I₀) x ↦ P i.val x) μ)
    {J : Finset ι} (hJI₀ : J ⊆ I₀) {i : ι} (hi : i ∈ J) (s : ℕ) :
    IndepFun (P i) (fun x ↦ shiftedNullCount α (J.erase i) (s + 1) (fun j ↦ P j x)) μ := by
  have hiI₀ : i ∈ I₀ := hJI₀ hi
  let S : Finset ↥I₀ := {⟨i, hiI₀⟩}
  let T : Finset ↥I₀ := (J.erase i).subtype (· ∈ I₀)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_singleton_left, Finset.mem_subtype]
    exact Finset.notMem_erase i J
  have hind := hP_indep.indepFun_finset S T hdisj (fun j ↦ hP_meas j.val)
  let φ₂ : (↥T → ℝ) → ℕ := fun f ↦
    stepUpCount (fun m ↦ α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ))
      (fun j : ↥(J.erase i) ↦ f ⟨⟨j.val, hJI₀ (Finset.mem_of_mem_erase j.property)⟩,
        Finset.mem_subtype.mpr j.property⟩)
  have hφ₂ : Measurable φ₂ := measurable_stepUpCount _ fun j ↦
    measurable_pi_apply (⟨⟨j.val, hJI₀ (Finset.mem_of_mem_erase j.property)⟩,
      Finset.mem_subtype.mpr j.property⟩ : ↥T)
  exact hind.comp (measurable_pi_apply (⟨⟨i, hiI₀⟩, Finset.mem_singleton_self _⟩ : ↥S)) hφ₂

private theorem integral_shiftedNullCount_le {ι 𝒳 : Type*} [Fintype ι]
    [MeasurableSpace 𝒳] [Nonempty ι] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (I₀ : Finset ι) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun (fun (i : ↥I₀) x ↦ P i.val x) μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u)
    (n : ℕ) :
    ∀ (J : Finset ι), J ⊆ I₀ → #J = n → ∀ (s : ℕ),
      ∫ x, (shiftedNullCount α J s (fun i ↦ P i x) : ℝ) ∂μ ≤
        α / (1 - α) * (s : ℝ) + α / (1 - α) ^ 2 := by
  classical
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  induction n with
  | zero =>
    intro J _ hJ s
    rw [Finset.card_eq_zero] at hJ; subst hJ
    have hzero (p : ι → ℝ) : shiftedNullCount α ∅ s p = 0 := by
      have hle := stepUpCount_le_card (fun m ↦ α * (s + m : ℝ) / (Fintype.card ι : ℝ))
        (fun j : ↥(∅ : Finset ι) ↦ p j.val)
      simp only [Fintype.card_coe, Finset.card_empty, Nat.le_zero] at hle
      exact hle
    simp only [hzero, Nat.cast_zero, integral_zero]; positivity
  | succ n ih =>
    intro J hJI₀ hJ s
    let τ : ℕ → ℝ := fun m ↦ α * (s + m : ℝ) / (Fintype.card ι : ℝ)
    have hτ_mono : MonotoneOn τ (Set.Icc 1 (Fintype.card ↥J)) := fun a _ b _ hab ↦
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by gcongr) hα₀) (Nat.cast_nonneg _)
    let Q (j : ↥J) (x : 𝒳) : Prop := P j.val x ≤ α * ((s + 1 : ℕ) +
      shiftedNullCount α (J.erase j.val) (s + 1) (fun k ↦ P k x) : ℝ) / (Fintype.card ι : ℝ)
    have hQ_meas (j : ↥J) : MeasurableSet {x | Q j x} := measurableSet_le (hP_meas j.val)
      ((measurable_const.mul (measurable_const.add
        ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
          (measurable_shiftedNullCount α (J.erase j.val) (s + 1) hP_meas)))).div_const _)
    have h_eq_sum (x : 𝒳) :
        (shiftedNullCount α J s (fun i ↦ P i x) : ℝ) =
          ∑ j : ↥J, if Q j x then (1 : ℝ) else 0 := by
      have hcard_eq : #(stepUpSet τ fun k : ↥J ↦ P k.val x) =
          ∑ j : ↥J, if j ∈ stepUpSet τ fun k : ↥J ↦ P k.val x then 1 else 0 := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [shiftedNullCount, ← card_stepUpSet hτ_mono, hcard_eq, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem := mem_stepUpSet_iff_le_stepUpLeaveOneOutCount hτ_mono (fun k : ↥J ↦ P k.val x) j
      have hloo : stepUpLeaveOneOutCount τ (fun k : ↥J ↦ P k.val x) j =
          1 + shiftedNullCount α (J.erase j.val) (s + 1) (fun k ↦ P k x) := by
        convert leaveOneOut_shifted_eq α J s (fun k ↦ P k x) j.property
      rw [hloo] at hmem
      have hτ_eq : τ (1 + shiftedNullCount α (J.erase j.val) (s + 1) (fun k ↦ P k x)) =
          α * ((s + 1 : ℕ) + shiftedNullCount α (J.erase j.val) (s + 1)
            (fun k ↦ P k x) : ℝ) / (Fintype.card ι : ℝ) := by simp [τ, add_assoc]
      rw [hτ_eq] at hmem
      simp [Q, hmem]
    simp_rw [h_eq_sum]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_ite_const (hQ_meas j) 1]
    have h_each_j (j : ↥J) :
        ∫ x, (if Q j x then (1 : ℝ) else 0) ∂μ ≤
          (1 / (Fintype.card ι : ℝ)) * (α / (1 - α) * (s : ℝ) + α / (1 - α) ^ 2) := by
      let K : 𝒳 → ℕ := fun x ↦ shiftedNullCount α (J.erase j.val) (s + 1) (fun k ↦ P k x)
      have hK_meas := measurable_shiftedNullCount α (J.erase j.val) (s + 1) hP_meas
      have hK_le (x : 𝒳) : K x ≤ n := by
        have hcard_er : #(J.erase j.val) = n := by
            rw [Finset.card_erase_of_mem j.property, hJ]; simp
        exact (stepUpCount_le_card _ _).trans_eq (by rw [Fintype.card_coe, hcard_er])
      rw [integral_ite_const (hQ_meas j), mul_one]
      have hA_decomp : {x | Q j x} = ⋃ m ∈ Finset.range (n + 1),
          ({x | P j.val x ≤ α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)} ∩
            {x | K x = m}) := by
        ext x
        simp only [Q, K, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range]
        exact ⟨fun hx ↦ ⟨K x, Nat.lt_succ_of_le (hK_le x), hx, rfl⟩,
          fun ⟨m, _, hx, hm⟩ ↦ hm ▸ hx⟩
      have h_disj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint fun m ↦
          ({x | P j.val x ≤ α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)} ∩
            {x | K x = m}) :=
        fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, hx₁⟩ ⟨_, hx₂⟩ ↦ hne (hx₁.symm.trans hx₂)
      have h_meas_term (m : ℕ) (_ : m ∈ Finset.range (n + 1)) :
          MeasurableSet ({x | P j.val x ≤ α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)} ∩
            {x | K x = m}) :=
        (measurableSet_le (hP_meas j.val) measurable_const).inter
          (measurableSet_eq_fun hK_meas measurable_const)
      rw [hA_decomp, measureReal_biUnion_finset h_disj h_meas_term]
      have hind := indepFun_coord_shiftedNullCount I₀ α hP_meas hP_indep hJI₀ j.property s
      have h_mul_term (m : ℕ) :
          μ.real ({x | P j.val x ≤ α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)} ∩
              {x | K x = m}) =
            μ.real {x | P j.val x ≤ α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)} *
              μ.real {x | K x = m} := by
        have hAB := hind.measure_inter_preimage_eq_mul
          (Set.Iic (α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ))) {m}
          measurableSet_Iic (measurableSet_singleton m)
        change μ ({x | P j.val x ≤ α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)} ∩
              {x | K x = m}) =
            μ {x | P j.val x ≤ α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)} *
              μ {x | K x = m} at hAB
        simp only [Measure.real, hAB, ENNReal.toReal_mul]
      simp_rw [h_mul_term]
      have hsum_K_one : ∑ m ∈ Finset.range (n + 1), μ.real {x | K x = m} = 1 := by
        have h_disjK : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint fun m ↦ {x | K x = m} :=
          fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
        rw [← measureReal_biUnion_finset h_disjK
          (fun _ _ ↦ measurableSet_eq_fun hK_meas measurable_const)]
        have hunivK : (⋃ m ∈ Finset.range (n + 1), {x | K x = m}) = Set.univ := by
          ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, Set.mem_univ,
            iff_true]
          exact ⟨K x, Nat.lt_succ_of_le (hK_le x), rfl⟩
        rw [hunivK]; simp
      have hsum_K_exp :
          ∑ m ∈ Finset.range (n + 1), (m : ℝ) * μ.real {x | K x = m} = ∫ x, (K x : ℝ) ∂μ := by
        have h_eqK (x : 𝒳) :
            (∑ m ∈ Finset.range (n + 1), if K x = m then (m : ℝ) else 0) = (K x : ℝ) := by
          rw [Finset.sum_eq_single (K x)
            (fun m _ hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm.symm)
            (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hK_le x))) hnot)]
          simp
        calc
          ∑ m ∈ Finset.range (n + 1), (m : ℝ) * μ.real {x | K x = m}
            = ∑ m ∈ Finset.range (n + 1), ∫ x, (if K x = m then (m : ℝ) else 0) ∂μ := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [integral_ite_const (measurableSet_eq_fun hK_meas measurable_const), mul_comm]
          _ = ∫ x, ∑ m ∈ Finset.range (n + 1), (if K x = m then (m : ℝ) else 0) ∂μ :=
              (MeasureTheory.integral_finsetSum _ fun m _ ↦
                integrable_ite_const (measurableSet_eq_fun hK_meas measurable_const) _).symm
          _ = ∫ x, (K x : ℝ) ∂μ := integral_congr_ae (ae_of_all μ h_eqK)
      have hbound_sum :
          ∑ m ∈ Finset.range (n + 1),
              μ.real {x | P j.val x ≤ α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)} *
                μ.real {x | K x = m} ≤
            ∑ m ∈ Finset.range (n + 1),
              (α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)) * μ.real {x | K x = m} :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
          (measureReal_le_of_superUniform (hP_unif j.val (hJI₀ j.property)) (by positivity))
          MeasureTheory.measureReal_nonneg
      have halg_sum :
          ∑ m ∈ Finset.range (n + 1),
              (α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)) * μ.real {x | K x = m} =
            (α / (Fintype.card ι : ℝ)) * (((s + 1 : ℕ) : ℝ) + ∫ x, (K x : ℝ) ∂μ) := by
        have h_rew (m : ℕ) :
            (α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)) * μ.real {x | K x = m} =
              (α / (Fintype.card ι : ℝ)) *
                (((s + 1 : ℕ) : ℝ) * μ.real {x | K x = m} + (m : ℝ) * μ.real {x | K x = m}) := by
          ring
        simp_rw [h_rew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_K_one,
          hsum_K_exp, mul_one]
      have h_ih := ih (J.erase j.val) ((Finset.erase_subset _ _).trans hJI₀)
        (by rw [Finset.card_erase_of_mem j.property, hJ]; simp) (s + 1)
      have h_step_alg :
          (α / (Fintype.card ι : ℝ)) *
              (((s + 1 : ℕ) : ℝ) + (α / (1 - α) * ((s + 1 : ℕ) : ℝ) + α / (1 - α) ^ 2)) =
            (1 / (Fintype.card ι : ℝ)) * (α / (1 - α) * (s : ℝ) + α / (1 - α) ^ 2) := by
        push_cast; field_simp [h1α_pos.ne']; ring
      calc
        ∑ m ∈ Finset.range (n + 1),
            μ.real {x | P j.val x ≤ α * ((s + 1 : ℕ) + m : ℝ) / (Fintype.card ι : ℝ)} *
              μ.real {x | K x = m}
          ≤ (α / (Fintype.card ι : ℝ)) * (((s + 1 : ℕ) : ℝ) + ∫ x, (K x : ℝ) ∂μ) :=
            hbound_sum.trans_eq halg_sum
        _ ≤ (α / (Fintype.card ι : ℝ)) *
              (((s + 1 : ℕ) : ℝ) + (α / (1 - α) * ((s + 1 : ℕ) : ℝ) + α / (1 - α) ^ 2)) := by
            gcongr
        _ = (1 / (Fintype.card ι : ℝ)) * (α / (1 - α) * (s : ℝ) + α / (1 - α) ^ 2) := h_step_alg
    calc
      ∑ j : ↥J, ∫ x, (if Q j x then (1 : ℝ) else 0) ∂μ
        ≤ ∑ _j : ↥J, (1 / (Fintype.card ι : ℝ)) * (α / (1 - α) * (s : ℝ) + α / (1 - α) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ h_each_j j
      _ = (#J : ℝ) / (Fintype.card ι : ℝ) * (α / (1 - α) * (s : ℝ) + α / (1 - α) ^ 2) := by
          simp [div_eq_mul_inv]; ring
      _ ≤ 1 * (α / (1 - α) * (s : ℝ) + α / (1 - α) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
          exact_mod_cast Finset.card_le_univ J
      _ = α / (1 - α) * (s : ℝ) + α / (1 - α) ^ 2 := one_mul _

/-- Expected false-discovery bound for Benjamini--Hochberg: for `α ∈ [0, 1)`, measurable `P`,
and mutually independent super-uniform null `p`-values `(P i)_{i ∈ I₀}`, the expected number of
false discoveries `#(bhRejectionSet α (P · x) ∩ I₀)` is at most
`α / (1 - α) * #I₀ᶜ + α / (1 - α) ^ 2`. -/
theorem integral_card_bhRejectionSet_inter_le
    {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (I₀ : Finset ι) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun (fun (i : ↥I₀) x ↦ P i.val x) μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    ∫ x, (#(bhRejectionSet α (fun i ↦ P i x) ∩ I₀) : ℝ) ∂μ ≤
      α / (1 - α) * (#I₀ᶜ : ℝ) + α / (1 - α) ^ 2 := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  by_cases hι : IsEmpty ι
  · have hI₀ : I₀ = ∅ := Finset.eq_empty_of_isEmpty I₀
    simp only [hI₀, Finset.inter_empty, Finset.card_empty, Nat.cast_zero, integral_zero]
    positivity
  · rw [not_isEmpty_iff] at hι
    have h_int_lhs : Integrable (fun x ↦ (#(bhRejectionSet α (fun i ↦ P i x) ∩ I₀) : ℝ)) μ := by
      have hm := (measurable_of_finset_domain fun S : Finset ι ↦ (#(S ∩ I₀) : ℝ)).comp
        (measurable_bhRejectionSet α hP_meas)
      refine Integrable.of_bound hm.aestronglyMeasurable (Fintype.card ι : ℝ)
        (ae_of_all μ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Finset.card_le_univ _
    have h_int_rhs : Integrable
        (fun x ↦ (shiftedNullCount α I₀ (#I₀ᶜ) (fun i ↦ P i x) : ℝ)) μ := by
      have hm := (Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
        (measurable_shiftedNullCount α I₀ (#I₀ᶜ) hP_meas)
      refine Integrable.of_bound hm.aestronglyMeasurable (Fintype.card ι : ℝ)
        (ae_of_all μ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hle : shiftedNullCount α I₀ (#I₀ᶜ) (fun i ↦ P i x) ≤ Fintype.card ι :=
        (stepUpCount_le_card _ _).trans (by rw [Fintype.card_coe]; exact Finset.card_le_univ I₀)
      exact_mod_cast hle
    calc
      ∫ x, (#(bhRejectionSet α (fun i ↦ P i x) ∩ I₀) : ℝ) ∂μ
        ≤ ∫ x, (shiftedNullCount α I₀ (#I₀ᶜ) (fun i ↦ P i x) : ℝ) ∂μ :=
          integral_mono h_int_lhs h_int_rhs fun x ↦
            by exact_mod_cast card_bhRejectionSet_inter_le_shiftedNullCount I₀ hα₀ _
      _ ≤ α / (1 - α) * (#I₀ᶜ : ℝ) + α / (1 - α) ^ 2 :=
          integral_shiftedNullCount_le I₀ hα₀ hα₁ hP_meas hP_indep hP_unif (#I₀) I₀
            Finset.Subset.rfl rfl (#I₀ᶜ)

/-- Expected false-discovery bound specialized to `falseDiscoveries H μ` and `falseNulls H μ`. -/
theorem integral_falseDiscoveries_bhRejectionSet_le
    {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun (fun (i : ↥(trueNulls H μ)) x ↦ P i.val x) μ)
    (hP_unif : ∀ i ∈ trueNulls H μ,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    ∫ x, (falseDiscoveries H μ (bhRejectionSet α (fun i ↦ P i x)) : ℝ) ∂μ ≤
      α / (1 - α) * (#(falseNulls H μ) : ℝ) + α / (1 - α) ^ 2 := by
  simpa [falseDiscoveries_def, falseNulls_def] using
    integral_card_bhRejectionSet_inter_le (trueNulls H μ) hα₀ hα₁ hP_meas hP_indep hP_unif

/-- Expected false-discovery bound under full mutual independence `iIndepFun P μ`. -/
theorem integral_card_bhRejectionSet_inter_le_of_iIndepFun
    {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} (I₀ : Finset ι) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    ∫ x, (#(bhRejectionSet α (fun i ↦ P i x) ∩ I₀) : ℝ) ∂μ ≤
      α / (1 - α) * (#I₀ᶜ : ℝ) + α / (1 - α) ^ 2 := by
  have : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  exact integral_card_bhRejectionSet_inter_le I₀ hα₀ hα₁ hP_meas
    (hP_indep.precomp Subtype.val_injective) hP_unif

end ExpectedFalseDiscoveries

/-! ### Concrete `[Nontrivial]` non-vacuity witness for the exact BH FDR identity -/

section Witness

/-- The uniform `[0, 1]` probability measure on `ℝ`: `volume[|Set.Icc 0 1]`. -/
noncomputable def uniformUnitIntervalMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)

/-- Defining formula for `Statistics.uniformUnitIntervalMeasure`. -/
theorem uniformUnitIntervalMeasure_def :
    uniformUnitIntervalMeasure = ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1) := rfl

/-- `uniformUnitIntervalMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformUnitIntervalMeasure :
    IsProbabilityMeasure uniformUnitIntervalMeasure := by
  rw [uniformUnitIntervalMeasure]
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc]; simp)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- For `u ∈ [0, 1]`, the uniform `[0, 1]` probability measure assigns real measure `u` to
`Set.Iic u`. -/
theorem uniformUnitIntervalMeasure_real_Iic {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    uniformUnitIntervalMeasure.real (Set.Iic u) = u := by
  rw [uniformUnitIntervalMeasure, Measure.real,
    ProbabilityTheory.cond_apply measurableSet_Icc]
  have hIcc : volume (Set.Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; simp
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic u = Set.Icc (0 : ℝ) u := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun ⟨⟨h0, _⟩, hxu⟩ ↦ ⟨h0, hxu⟩, fun ⟨h0, hxu⟩ ↦ ⟨⟨h0, hxu.trans hu.2⟩, hxu⟩⟩
  rw [hIcc, inv_one, one_mul, hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hu.1]

/-- Product uniform `[0, 1]^2` probability measure on `Fin 2 → ℝ`, giving a `[Nontrivial]`
two-hypothesis witness for the Benjamini--Hochberg procedure. -/
noncomputable def bhUniformWitnessMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ uniformUnitIntervalMeasure

/-- Defining formula for `Statistics.bhUniformWitnessMeasure`. -/
theorem bhUniformWitnessMeasure_def :
    bhUniformWitnessMeasure = Measure.pi fun _ : Fin 2 ↦ uniformUnitIntervalMeasure := rfl

/-- `bhUniformWitnessMeasure` is a probability measure. -/
instance instIsProbabilityMeasureBhUniformWitnessMeasure :
    IsProbabilityMeasure bhUniformWitnessMeasure := by
  rw [bhUniformWitnessMeasure]; infer_instance

/-- The coordinate projections on `Fin 2 → ℝ` are mutually independent under
`bhUniformWitnessMeasure`. -/
theorem bhUniformWitness_iIndepFun :
    iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) bhUniformWitnessMeasure :=
  iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Under `bhUniformWitnessMeasure`, each coordinate projection `x ↦ x i` has uniform `[0, 1]`
marginal CDF on `Set.Icc 0 1`. -/
theorem bhUniformWitness_marginal (i : Fin 2) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    bhUniformWitnessMeasure.real {x : Fin 2 → ℝ | x i ≤ u} = u := by
  let s : Fin 2 → Set ℝ := fun j ↦ if j = i then Set.Iic u else Set.univ
  have hpre : {x : Fin 2 → ℝ | x i ≤ u} = Set.univ.pi s := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, s]
    exact ⟨fun hx j ↦ by split_ifs with hji <;> [exact hji ▸ hx; trivial],
      fun hx ↦ by simpa using hx i⟩
  rw [hpre, bhUniformWitnessMeasure, Measure.real, Measure.pi_pi]
  have hprod : ∏ j : Fin 2, uniformUnitIntervalMeasure (s j) =
      uniformUnitIntervalMeasure (Set.Iic u) := by
    fin_cases i <;> simp [Fin.prod_univ_two, s, measure_univ]
  rw [hprod]
  exact uniformUnitIntervalMeasure_real_Iic hu

/-- Concrete `[Nontrivial]` non-vacuity witness instantiating all hypotheses of the exact
Benjamini--Hochberg FDR identity on `Fin 2` with one true null hypothesis and one false null
hypothesis at level `α = 1 / 2` (yielding `FDR = 1 / 4`). -/
theorem bhUniformWitness_fdr_eq :
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun i ↦
      if i = 0 then {bhUniformWitnessMeasure} else ∅
    let P : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
    (Nontrivial (Fin 2)) ∧
      (∀ i, Measurable (P i)) ∧
      iIndepFun P bhUniformWitnessMeasure ∧
      (∀ i ∈ trueNulls H bhUniformWitnessMeasure,
        ∀ u ∈ Set.Icc (0 : ℝ) 1, bhUniformWitnessMeasure.real {x | P i x ≤ u} = u) ∧
      fdr H bhUniformWitnessMeasure (fun x ↦ bhRejectionSet (1 / 2 : ℝ) (fun i ↦ P i x)) =
        (1 / 4 : ℝ) := by
  intro H P
  have hmeas : ∀ i, Measurable (P i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun P bhUniformWitnessMeasure := bhUniformWitness_iIndepFun
  have hunif : ∀ i ∈ trueNulls H bhUniformWitnessMeasure,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, bhUniformWitnessMeasure.real {x | P i x ≤ u} = u :=
    fun i _ u hu ↦ bhUniformWitness_marginal i hu
  have hnull : trueNulls H bhUniformWitnessMeasure = ({0} : Finset (Fin 2)) := by
    ext i; fin_cases i <;> simp [H, mem_trueNulls_iff]
  have hfdr := fdr_bhRejectionSet_eq_of_iIndepFun H (α := 1 / 2)
    (by norm_num) (by norm_num) hmeas hind hunif
  rw [hnull] at hfdr
  norm_num at hfdr
  exact ⟨inferInstance, hmeas, hind, hunif, hfdr⟩

end Witness

end Statistics
