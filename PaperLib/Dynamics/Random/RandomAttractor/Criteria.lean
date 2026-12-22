module

public import PaperLib.Dynamics.Random.RandomAttractor.OmegaLimit

/-!
# Strong Random Attractor Criteria on Polish Metric Spaces

This module proves the main characterization criteria for strong $B$-attractors and strong
$C$-attractors of continuous random dynamical systems (RDS) on Polish metric spaces:

1. **Attractors from compact strongly attracting random sets**:
   -
   `PaperLib.Dynamics.IsContinuousRDS.exists_isStrongBAttractor_iff_exists_stronglyAttractsBounded`
     gives that a continuous RDS over a metric dynamical system admits an $\mathcal{F}$-measurable
     strong $B$-attractor if and only if there exists a closed-valued,
     $\overline{\mathcal{F}}$-Effros-measurable, $P$-a.s. compact random set strongly attracting
     all bounded subsets of $E$.
   -
   `PaperLib.Dynamics.IsContinuousRDS.exists_isStrongCAttractor_iff_exists_stronglyAttractsCompact`
     gives the corresponding characterization for strong $C$-attractors, constructed via the
     essential smallest closed random set over all compact subsets of $E$
     (`PaperLib.MeasureTheory.exists_essSup_closed_randomSet`).
2. **Five-way equivalent criteria (Crauel–Geiss–Scheutzow)**:
   - `PaperLib.Dynamics.IsContinuousRDS.strongBAttractor_tfae`: equivalence among
     (1) existence of an $\mathcal{F}$-measurable strong $B$-attractor,
     (2) existence of an $\overline{\mathcal{F}}$-measurable $P$-a.s. compact strong
     $B$-attractor,
     (3) uniform compactness plus pullback-tail absorption into $\delta$-neighborhoods with
     probability at least $1 - \varepsilon$,
     (4) existence of a closed-valued $\overline{\mathcal{F}}$-Effros-measurable $P$-a.s. compact
     strongly $B$-attracting random set, and
     (5) existence of an $\mathcal{F}$-measurable random compact variable
     $K' : \Omega \to \mathcal{K}(E)$ strongly attracting all bounded subsets.
   - `PaperLib.Dynamics.IsContinuousRDS.strongCAttractor_tfae`: the corresponding 5-way equivalence
     for strong $C$-attractors.
3. **Nontrivial positive and negative witnesses**:
   - Positive witness on any real Polish normed space
     (`PaperLib.Dynamics.strongBAttractor_tfae_expContraction`,
     `PaperLib.Dynamics.strongCAttractor_tfae_expContraction`).
   - Negative drift witness showing the uniform-tail condition (3) directly fails for
     $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$
     (`PaperLib.Dynamics.not_tailCompactAbsorption_add_right`).

## Main declarations

- `PaperLib.Dynamics.IsContinuousRDS.exists_isStrongBAttractor_iff_exists_stronglyAttractsBounded`
- `PaperLib.Dynamics.IsContinuousRDS.exists_isStrongCAttractor_iff_exists_stronglyAttractsCompact`
- `PaperLib.Dynamics.IsContinuousRDS.strongBAttractor_tfae`
- `PaperLib.Dynamics.IsContinuousRDS.strongCAttractor_tfae`
- `PaperLib.Dynamics.strongBAttractor_tfae_expContraction`
- `PaperLib.Dynamics.strongCAttractor_tfae_expContraction`
- `PaperLib.Dynamics.not_tailCompactAbsorption_add_right`

## References

* Hans Crauel, Sarah Geiss, Michael Scheutzow, *Correction to: Criteria for Strong and Weak
  Random Attractors*, arXiv:2309.00571 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib.Dynamics

section SharedHelpers

private lemma cthickening_mono_right {E : Type*} [PseudoEMetricSpace E] {δ : ℝ} {s t : Set E}
    (h : s ⊆ t) : Metric.cthickening δ s ⊆ Metric.cthickening δ t := by
  intro x hx
  rw [Metric.mem_cthickening_iff] at hx ⊢
  exact (Metric.infEDist_anti h).trans hx

private lemma isClosed_ae_of_isCompact_ae {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] {K : Ω → Set E} (hK_cpt : ∀ᵐ ω ∂P, IsCompact (K ω)) :
    ∀ᵐ ω ∂P, IsClosed (K ω) :=
  hK_cpt.mono fun _ hω ↦ hω.isClosed

private lemma mem_iff_forall_mem_cthickening_nat {E : Type*} [PseudoEMetricSpace E]
    {C : Set E} (hC : IsClosed C) {x : E} :
    x ∈ C ↔ ∀ m : ℕ, x ∈ Metric.cthickening (1 / ((m : ℝ) + 1)) C := by
  constructor
  · intro hx m
    exact Metric.mem_cthickening_iff.mpr
      (by rw [Metric.infEDist_zero_of_mem hx]; exact zero_le)
  · intro hall
    rw [← hC.closure_eq, Metric.mem_closure_iff_infEDist_zero]
    have htend_real : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp htend_real
    have hle : Metric.infEDist x C ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m ↦
        Metric.mem_cthickening_iff.mp (hall m)
    exact nonpos_iff_eq_zero.mp hle

private lemma nullMeasurableSet_randomOmegaLimit_subset_of_isClosed
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ_meas : Measurable (Function.uncurry ϑ))
    {B : Set E} (hB : AnalyticSet B) {F : Set E} (hF : IsClosed F) :
    NullMeasurableSet {ω | randomOmegaLimit φ ϑ B ω ⊆ F} P := by
  have hEff := isEffrosMeasurable_null_randomOmegaLimit P hφ hϑ_meas hB
  have hpre : NullMeasurableSet (SetValuedMap.preimage (randomOmegaLimit φ ϑ B) Fᶜ) P :=
    hEff Fᶜ hF.isOpen_compl
  have h_eq : {ω | randomOmegaLimit φ ϑ B ω ⊆ F} =
      (SetValuedMap.preimage (randomOmegaLimit φ ϑ B) Fᶜ)ᶜ := by
    ext ω
    simp [SetValuedMap.mem_preimage_iff, Set.Nonempty, Set.subset_def]
  exact h_eq ▸ hpre.compl

private lemma tail_compact_of_compacts_stronglyAttracts
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ : IsRealMetricDynamicalSystem ϑ P)
    {𝒟 : Set (Set E)} (h𝒟_closed : ∀ B ∈ 𝒟, IsClosed B)
    (K : Ω → Compacts E) (hK_meas : @Measurable Ω (Compacts E) _ (borel (Compacts E)) K)
    (hK_attr : ∀ B ∈ 𝒟, StronglyAttracts φ ϑ P (fun ω ↦ (K ω : Set E)) B) :
    ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ → ∀ B ∈ 𝒟,
      ∃ T : ℝ, 0 < T ∧
        1 - ENNReal.ofReal ε ≤ P {ω | pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C} := by
  have : IsProbabilityMeasure P := hϑ.isProbabilityMeasure
  intro ε hε
  have hK_eff : IsEffrosMeasurable (fun ω ↦ (K ω : Set E)) :=
    PaperLib.TopologicalSpace.Compacts.measurable_borel_iff_isEffrosMeasurable.mp hK_meas
  obtain ⟨C, hC_cpt, hC_meas, hC_ge⟩ :=
    PaperLib.MeasureTheory.exists_isCompact_measure_subset_ge_of_isEffrosMeasurable P
      (fun ω ↦ (K ω).isCompact) hK_eff (half_pos hε)
  rw [measure_univ] at hC_ge
  refine ⟨C, hC_cpt, fun δ hδ B hB𝒟 ↦ ?_⟩
  let S : ℕ → Set Ω := fun n ↦
    {ω | pullbackTail φ ϑ B ((n : ℝ) + 1) ω ⊆ Metric.cthickening δ (K ω : Set E)}
  have hS_null : ∀ n : ℕ, NullMeasurableSet (S n) P := fun n ↦
    nullMeasurableSet_pullbackTail_subset_cthickening P hφ hϑ.measurable_uncurry
      (fun ω ↦ (K ω).isCompact.isClosed) hK_eff (h𝒟_closed B hB𝒟).measurableSet.analyticSet
      (by positivity) δ
  have hS_mono : Monotone S := by
    intro m n hmn ω hω
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact (pullbackTail_antitone_time φ ϑ B hle ω).trans hω
  have h_ae_union : ∀ᵐ ω ∂P, ω ∈ ⋃ n : ℕ, S n := by
    refine (hK_attr B hB𝒟).mono fun ω hω ↦ ?_
    have hev : ∀ᶠ t in atTop,
        Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) (K ω : Set E) < ENNReal.ofReal δ :=
      hω.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    obtain ⟨n, hn⟩ := exists_nat_ge T₀
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rintro x hx_tail
    obtain ⟨t, ht, b, hb, rfl⟩ := mem_pullbackTail_iff.mp hx_tail
    have ht₀ : T₀ ≤ t := hn.trans ((le_add_of_nonneg_right zero_le_one).trans ht)
    have hlt := hT₀ t ht₀
    rw [Metric.mem_cthickening_iff]
    exact (Metric.infEDist_le_hausdorffESemidist (s := φ t (ϑ (-t) ω) '' B)
      (t := (K ω : Set E)) ⟨b, hb, rfl⟩).trans hlt.le
  have h_union_eq_one : P (⋃ n : ℕ, S n) = 1 := by
    have hcompl : P (⋃ n : ℕ, S n)ᶜ = 0 := ae_iff.mp h_ae_union
    rw [← measure_univ (μ := P), ← measure_of_measure_compl_eq_zero hcompl]
  have h_sup : (⨆ n : ℕ, P (S n)) = 1 := by
    rw [← hS_mono.measure_iUnion, h_union_eq_one]
  have h_lt_sup : 1 - ENNReal.ofReal (ε / 2) < ⨆ n : ℕ, P (S n) := by
    rw [h_sup]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨n, hn_ge⟩ := lt_iSup_iff.mp h_lt_sup
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  let A₁ : Set Ω := {ω | (K ω : Set E) ⊆ C}
  let A₂ : Set Ω := S n
  have hA₁_null : NullMeasurableSet A₁ P := hC_meas.nullMeasurableSet
  have hA₂_null : NullMeasurableSet A₂ P := hS_null n
  have hA₁_compl : P A₁ᶜ ≤ ENNReal.ofReal (ε / 2) := by
    rw [measure_compl hC_meas (measure_ne_top P _), measure_univ]
    exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hC_ge).trans_eq (add_comm _ _))
  have hA₂_compl : P A₂ᶜ ≤ ENNReal.ofReal (ε / 2) := by
    rw [measure_compl₀ hA₂_null (measure_ne_top P _), measure_univ]
    exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hn_ge.le).trans_eq (add_comm _ _))
  have h_inter_compl : P (A₁ ∩ A₂)ᶜ ≤ ENNReal.ofReal ε := by
    rw [Set.compl_inter]
    calc
      P (A₁ᶜ ∪ A₂ᶜ) ≤ P A₁ᶜ + P A₂ᶜ := measure_union_le A₁ᶜ A₂ᶜ
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hA₁_compl hA₂_compl
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  have h_inter_ge : 1 - ENNReal.ofReal ε ≤ P (A₁ ∩ A₂) := by
    have hcompl_eq : P (A₁ ∩ A₂)ᶜ = 1 - P (A₁ ∩ A₂) := by
      rw [measure_compl₀ (hA₁_null.inter hA₂_null) (measure_ne_top P _), measure_univ]
    rw [hcompl_eq] at h_inter_compl
    exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp h_inter_compl).trans_eq (add_comm _ _))
  refine h_inter_ge.trans (measure_mono fun ω ⟨hKC, htail⟩ ↦ ?_)
  exact htail.trans (cthickening_mono_right hKC)

private lemma exists_essSup_stronglyAttracts_of_tail_compact
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ : IsRealMetricDynamicalSystem ϑ P)
    {𝒟 : Set (Set E)} (h𝒟_empty : (∅ : Set E) ∈ 𝒟) (h𝒟_closed : ∀ B ∈ 𝒟, IsClosed B)
    (h𝒟_union : ∀ B₁ ∈ 𝒟, ∀ B₂ ∈ 𝒟, B₁ ∪ B₂ ∈ 𝒟)
    (h_tail : ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ → ∀ B ∈ 𝒟,
      ∃ T : ℝ, 0 < T ∧
        1 - ENNReal.ofReal ε ≤ P {ω | pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C}) :
    ∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
      (@IsEffrosMeasurable (NullMeasurableSpace Ω P) E _ _ K) ∧
      (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
      (∀ B ∈ 𝒟, StronglyAttracts φ ϑ P K B) := by
  have : IsProbabilityMeasure P := hϑ.isProbabilityMeasure
  let ι := {B : Set E // B ∈ 𝒟}
  let F : ι → Ω → Set E := fun B ω ↦ randomOmegaLimit φ ϑ B.val ω
  have hF_meas : ∀ B : ι, @IsEffrosMeasurable (NullMeasurableSpace Ω P) E _ _ (F B) := fun B ↦
    isEffrosMeasurable_null_randomOmegaLimit P hφ hϑ.measurable_uncurry
      (h𝒟_closed B.val B.property).measurableSet.analyticSet
  obtain ⟨K, hK_closed, hK_eff, hFK_ae, -, J, hJ_cnt, hJ_eq⟩ :=
    PaperLib.MeasureTheory.exists_essSup_closed_randomSet P F hF_meas
  have h_dir : ∀ s : Finset ι, ∃ k : ι, ∀ ω, (⋃ j ∈ s, F j ω) ⊆ F k ω := by
    intro s
    classical
    have hU_mem : ∀ s' : Finset ι, (⋃ j ∈ s', j.val) ∈ 𝒟 := by
      intro s'
      refine Finset.induction_on s' (by simpa using h𝒟_empty) fun a s' _ ih ↦ ?_
      have h_eq : (⋃ j ∈ insert a s', j.val) = a.val ∪ ⋃ j ∈ s', j.val := by
        ext x
        simp
      rw [h_eq]
      exact h𝒟_union a.val a.property _ ih
    refine ⟨⟨⋃ j ∈ s, j.val, hU_mem s⟩, fun ω ↦ Set.iUnion₂_subset fun j hj ↦ ?_⟩
    exact randomOmegaLimit_mono_left φ ϑ (Set.subset_biUnion_of_mem hj) ω
  have h_tight : ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧
      ∀ B : ι, NullMeasurableSet {ω | F B ω ⊆ C} P ∧
        P Set.univ - ENNReal.ofReal ε ≤ P {ω | F B ω ⊆ C} := by
    intro ε hε
    obtain ⟨C, hC_cpt, hC_tail⟩ := h_tail ε hε
    refine ⟨C, hC_cpt, fun B ↦ ?_⟩
    have hB_ana : AnalyticSet B.val := (h𝒟_closed B.val B.property).measurableSet.analyticSet
    have h_null : NullMeasurableSet {ω | F B ω ⊆ C} P :=
      nullMeasurableSet_randomOmegaLimit_subset_of_isClosed P hφ hϑ.measurable_uncurry hB_ana
        hC_cpt.isClosed
    refine ⟨h_null, ?_⟩
    let E_m : ℕ → Set Ω := fun m ↦
      {ω | F B ω ⊆ Metric.cthickening (1 / ((m : ℝ) + 1)) C}
    have hE_anti : Antitone E_m := fun m n hmn ω hω ↦ by
      refine hω.trans (Metric.cthickening_mono ?_ C)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hE_null : ∀ m : ℕ, NullMeasurableSet (E_m m) P := fun m ↦
      nullMeasurableSet_randomOmegaLimit_subset_of_isClosed P hφ hϑ.measurable_uncurry hB_ana
        Metric.isClosed_cthickening
    have hE_ge : ∀ m : ℕ, 1 - ENNReal.ofReal ε ≤ P (E_m m) := by
      intro m
      obtain ⟨T, hT_pos, hT_ge⟩ := hC_tail (1 / ((m : ℝ) + 1)) (by positivity) B.val B.property
      refine hT_ge.trans (measure_mono fun ω hω x hx ↦ ?_)
      have hx_cl : x ∈ closure (pullbackTail φ ϑ B.val T ω) :=
        (mem_randomOmegaLimit_iff.mp hx) T hT_pos.le
      exact Metric.isClosed_cthickening.closure_subset_iff.mpr hω hx_cl
    have h_inter_eq : (⋂ m : ℕ, E_m m) = {ω | F B ω ⊆ C} := by
      ext ω
      simp only [E_m, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h x hx
        exact (mem_iff_forall_mem_cthickening_nat hC_cpt.isClosed).mpr fun m ↦ h m hx
      · intro h m x hx
        exact (mem_iff_forall_mem_cthickening_nat hC_cpt.isClosed).mp (h hx) m
    rw [measure_univ, ← h_inter_eq, hE_anti.measure_iInter hE_null ⟨0, measure_ne_top P _⟩]
    exact le_iInf hE_ge
  have hK_cpt : ∀ᵐ ω ∂P, IsCompact (K ω) :=
    (PaperLib.MeasureTheory.ae_isCompact_of_essSup_tight P hJ_cnt hJ_eq h_dir h_tight).2
  refine ⟨K, hK_closed, hK_eff, hK_cpt, fun B hB𝒟 ↦ ?_⟩
  let E₀ : Set Ω := {ω | Tendsto (fun t : ℝ ↦
      Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) (K ω)) atTop (𝓝 0)}
  have h_compl_le : ∀ j : ℕ, P E₀ᶜ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    intro j
    let ε : ℝ := 1 / ((j : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨C, hC_cpt, hC_tail⟩ := h_tail ε hε
    choose T hT_pos hT_ge using fun m : ℕ ↦
      hC_tail (1 / ((m : ℝ) + 1)) (by positivity) B hB𝒟
    let M : ℕ → Set Ω := fun m ↦
      {ω | pullbackTail φ ϑ B (T m) ω ⊆ Metric.cthickening (1 / ((m : ℝ) + 1)) C}
    have hB_ana : AnalyticSet B := (h𝒟_closed B hB𝒟).measurableSet.analyticSet
    have hM_null : ∀ m : ℕ, NullMeasurableSet (M m) P := fun m ↦
      nullMeasurableSet_pullbackTail_subset_of_isClosed P hφ hϑ.measurable_uncurry hB_ana
        (hT_pos m).le Metric.isClosed_cthickening
    let U_n : ℕ → Set Ω := fun n ↦ ⋃ k : ℕ, M (n + k)
    have hU_anti : Antitone U_n := fun n₁ n₂ hn ω hω ↦ by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
      refine Set.mem_iUnion.mpr ⟨(n₂ - n₁) + k, ?_⟩
      have hidx : n₁ + (n₂ - n₁ + k) = n₂ + k := by omega
      simpa [U_n, hidx] using hk
    have hU_null : ∀ n : ℕ, NullMeasurableSet (U_n n) P := fun n ↦
      NullMeasurableSet.iUnion fun k ↦ hM_null (n + k)
    let S : Set Ω := ⋂ n : ℕ, U_n n
    have hS_null : NullMeasurableSet S P := NullMeasurableSet.iInter hU_null
    have hS_ge : 1 - ENNReal.ofReal ε ≤ P S := by
      rw [hU_anti.measure_iInter hU_null ⟨0, measure_ne_top P _⟩]
      refine le_iInf fun n ↦ (hT_ge n).trans (measure_mono ?_)
      exact Set.subset_iUnion (fun k ↦ M (n + k)) 0
    have hS_compl : P Sᶜ ≤ ENNReal.ofReal ε := by
      rw [measure_compl₀ hS_null (measure_ne_top P _), measure_univ]
      exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hS_ge).trans_eq (add_comm _ _))
    let A₀ : Set Ω := {ω | F ⟨B, hB𝒟⟩ ω ⊆ K ω}
    have hA₀_compl : P A₀ᶜ = 0 := ae_iff.mp (hFK_ae ⟨B, hB𝒟⟩)
    have hsub : E₀ᶜ ⊆ Sᶜ ∪ A₀ᶜ := by
      rw [← Set.compl_inter]
      refine Set.compl_subset_compl.mpr fun ω ⟨hωS, hωA⟩ ↦ ?_
      have htend_C : Tendsto (fun t : ℝ ↦
          Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) C) atTop (𝓝 0) := by
        rw [ENNReal.tendsto_nhds_zero]
        intro r hr
        obtain ⟨n, hn⟩ : ∃ n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) < r := by
          rcases eq_or_ne r ⊤ with rfl | hr_top
          · exact ⟨0, ENNReal.ofReal_lt_top⟩
          · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr_pos
            refine ⟨n, ?_⟩
            calc
              ENNReal.ofReal (1 / ((n : ℝ) + 1)) < ENNReal.ofReal r.toReal :=
                (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hn
              _ = r := ENNReal.ofReal_toReal hr_top
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hωS n)
        refine eventually_atTop.mpr ⟨T (n + k), fun t ht ↦ ?_⟩
        have h_dist_le : Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) C ≤
            ENNReal.ofReal (1 / (((n + k : ℕ) : ℝ) + 1)) := by
          refine Metric.hausdorffESemidist_le_iff.mpr ?_
          rintro _ ⟨b, hb, rfl⟩
          exact Metric.mem_cthickening_iff.mp (hk (mem_pullbackTail_iff.mpr ⟨t, ht, b, hb, rfl⟩))
        have h_mono : ENNReal.ofReal (1 / (((n + k : ℕ) : ℝ) + 1)) ≤
            ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
          exact_mod_cast Nat.add_le_add_right (Nat.le_add_right n k) 1
        exact ((h_dist_le.trans h_mono).trans_lt hn).le
      exact tendsto_hausdorffESemidist_of_subset_randomOmegaLimit hC_cpt htend_C hωA
    calc
      P E₀ᶜ ≤ P (Sᶜ ∪ A₀ᶜ) := measure_mono hsub
      _ ≤ P Sᶜ + P A₀ᶜ := measure_union_le Sᶜ A₀ᶜ
      _ ≤ ENNReal.ofReal ε + 0 := add_le_add hS_compl hA₀_compl.le
      _ = ENNReal.ofReal ε := add_zero _
  have hE₀_compl : P E₀ᶜ = 0 := by
    have htend_real : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp htend_real
    exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend h_compl_le)
  exact ae_iff.mpr hE₀_compl

end SharedHelpers

/-! ### 1. Strong attractors from compact attracting random sets -/

section EquivalenceAttractingSet

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
  {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}

/-- **Existence of $\mathcal{F}$-measurable strong $B$-attractors from compact strongly
attracting random sets**: a continuous RDS over a metric dynamical system admits an
$\mathcal{F}$-measurable strong $B$-attractor if and only if there exists a closed-valued,
$\overline{\mathcal{F}}$-Effros-measurable, $P$-a.s. compact random set $K$ strongly attracting
every bounded subset of $E$. -/
theorem IsContinuousRDS.exists_isStrongBAttractor_iff_exists_stronglyAttractsBounded
    (hφ : IsContinuousRDS φ ϑ) (hϑ : IsRealMetricDynamicalSystem ϑ P) :
    (∃ A : Ω → Set E, IsStrongBAttractor φ ϑ P A) ↔
      ∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        StronglyAttractsBounded φ ϑ P K := by
  have : IsProbabilityMeasure P := hϑ.isProbabilityMeasure
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A, hA.isClosed, fun U hU ↦ (hA.isEffrosMeasurable U hU).nullMeasurableSet,
      Eventually.of_forall hA.isCompact, hA.stronglyAttractsBounded⟩
  · rintro ⟨K, _, _hK_eff, hK_cpt, hK_attr⟩
    rcases isEmpty_or_nonempty E with _ | ⟨⟨x₀⟩⟩
    · refine ⟨fun _ ↦ ∅, fun _ ↦ isCompact_empty, MeasureTheory.isEffrosMeasurable_const ∅,
        isRandomInvariant_empty φ ϑ P, fun B _ ↦ ?_⟩
      rw [Set.eq_empty_of_isEmpty B]
      exact stronglyAttracts_empty φ ϑ P (fun _ ↦ ∅)
    · let B : ℕ → Set E := fun k ↦ Metric.closedBall x₀ (k : ℝ)
      let A₀ : Ω → Set E := fun ω ↦ closure (⋃ k : ℕ, randomOmegaLimit φ ϑ (B k) ω)
      have hB_closed : ∀ k : ℕ, IsClosed (B k) := fun k ↦ Metric.isClosed_closedBall
      have hB_bdd : ∀ k : ℕ, Bornology.IsBounded (B k) := fun k ↦ Metric.isBounded_closedBall
      have hB_ana : ∀ k : ℕ, AnalyticSet (B k) := fun k ↦ (hB_closed k).measurableSet.analyticSet
      have hA₀_eff : @MeasureTheory.IsEffrosMeasurable
          (MeasureTheory.NullMeasurableSpace Ω P) E _ _ A₀ := by
        intro U hU
        change NullMeasurableSet (SetValuedMap.preimage A₀ U) P
        have h_eq : SetValuedMap.preimage A₀ U =
            ⋃ k : ℕ, SetValuedMap.preimage (randomOmegaLimit φ ϑ (B k)) U := by
          ext ω
          simp only [SetValuedMap.mem_preimage_iff, A₀, closure_inter_open_nonempty_iff hU,
            Set.mem_iUnion]
          exact ⟨fun ⟨x, hx, hxU⟩ ↦ let ⟨k, hxk⟩ := Set.mem_iUnion.mp hx; ⟨k, x, hxk, hxU⟩,
            fun ⟨k, x, hxk, hxU⟩ ↦ ⟨x, Set.mem_iUnion.mpr ⟨k, hxk⟩, hxU⟩⟩
        rw [h_eq]
        exact NullMeasurableSet.iUnion fun k ↦
          isEffrosMeasurable_null_randomOmegaLimit P hφ hϑ.measurable_uncurry (hB_ana k) U hU
      have h_om_sub : ∀ᵐ ω ∂P, ∀ k : ℕ, randomOmegaLimit φ ϑ (B k) ω ⊆ K ω :=
        ae_all_iff.mpr fun k ↦
          randomOmegaLimit_subset_ae_of_stronglyAttracts hK_cpt (hK_attr (B k) (hB_bdd k))
      have hA₀_cpt : ∀ᵐ ω ∂P, IsCompact (A₀ ω) := by
        filter_upwards [hK_cpt, h_om_sub] with ω hKω hω
        have hsub : A₀ ω ⊆ K ω := hKω.isClosed.closure_subset_iff.mpr (Set.iUnion_subset hω)
        exact hKω.of_isClosed_subset isClosed_closure hsub
      have hA₀_attr : StronglyAttractsBounded φ ϑ P A₀ := by
        intro S hS
        obtain ⟨R, hR⟩ := hS.subset_closedBall x₀
        obtain ⟨k, hk⟩ := exists_nat_ge R
        have hSB : S ⊆ B k := hR.trans (Metric.closedBall_subset_closedBall hk)
        have hk_attr : StronglyAttracts φ ϑ P A₀ (B k) := by
          filter_upwards [hK_cpt, hK_attr (B k) (hB_bdd k)] with ω hKω hω
          refine tendsto_hausdorffESemidist_of_subset_randomOmegaLimit hKω hω ?_
          exact (Set.subset_iUnion (fun m ↦ randomOmegaLimit φ ϑ (B m) ω) k).trans subset_closure
        exact hk_attr.mono_right hSB
      have hA₀_inv : IsRandomInvariant φ ϑ P A₀ := by
        intro s hs
        have h_all_tend : ∀ᵐ ω ∂P, ∀ k : ℕ, Tendsto
            (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B k) (K ω))
            atTop (𝓝 0) :=
          ae_all_iff.mpr fun k ↦ hK_attr (B k) (hB_bdd k)
        filter_upwards [hA₀_cpt, hK_cpt, h_all_tend] with ω hA₀ω hKω hω
        refine Subset.antisymm ?_ ?_
        · have himg : φ s ω '' A₀ ω ⊆ closure (φ s ω '' ⋃ k : ℕ, randomOmegaLimit φ ϑ (B k) ω) :=
            image_closure_subset_closure_image (hφ.continuous_space hs ω)
          refine himg.trans (closure_mono ?_)
          rw [Set.image_iUnion]
          exact Set.iUnion_mono fun k ↦ hφ.image_subset_randomOmegaLimit hϑ (B k) hs ω
        · have h_img_closed : IsClosed (φ s ω '' A₀ ω) :=
            (hA₀ω.image (hφ.continuous_space hs ω)).isClosed
          refine h_img_closed.closure_subset_iff.mpr (Set.iUnion_subset fun k ↦ ?_)
          rw [← hφ.image_randomOmegaLimit_eq_of_tendsto_compact hϑ hKω (hω k) hs]
          exact Set.image_mono
            ((Set.subset_iUnion (fun m ↦ randomOmegaLimit φ ϑ (B m) ω) k).trans subset_closure)
      obtain ⟨A, hA_cpt, hA_eff, hA_ae⟩ :=
        PaperLib.MeasureTheory.exists_isEffrosMeasurable_compacts_ae_eq P hA₀_eff hA₀_cpt
      have hA_inv : IsRandomInvariant φ ϑ P A :=
        hA₀_inv.congr_ae (fun t _ ↦ (hϑ.measurePreserving t).quasiMeasurePreserving)
          (hA_ae.mono fun _ h ↦ h.symm)
      have hA_attr : StronglyAttractsBounded φ ϑ P A :=
        hA₀_attr.mono_left_ae (hA_ae.mono fun _ hω ↦ hω.symm.subset)
      exact ⟨A, hA_cpt, hA_eff, hA_inv, hA_attr⟩

/-- **Existence of $\mathcal{F}$-measurable strong $C$-attractors from compact strongly
attracting random sets**: a continuous RDS over a metric dynamical system admits an
$\mathcal{F}$-measurable strong $C$-attractor if and only if there exists a closed-valued,
$\overline{\mathcal{F}}$-Effros-measurable, $P$-a.s. compact random set $K$ strongly attracting
every compact subset of $E$. -/
theorem IsContinuousRDS.exists_isStrongCAttractor_iff_exists_stronglyAttractsCompact
    (hφ : IsContinuousRDS φ ϑ) (hϑ : IsRealMetricDynamicalSystem ϑ P) :
    (∃ A : Ω → Set E, IsStrongCAttractor φ ϑ P A) ↔
      ∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        StronglyAttractsCompact φ ϑ P K := by
  have : IsProbabilityMeasure P := hϑ.isProbabilityMeasure
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A, hA.isClosed, fun U hU ↦ (hA.isEffrosMeasurable U hU).nullMeasurableSet,
      Eventually.of_forall hA.isCompact, hA.stronglyAttractsCompact⟩
  · rintro ⟨K, _, _hK_eff, hK_cpt, hK_attr⟩
    let F : Compacts E → Ω → Set E := fun B ω ↦ randomOmegaLimit φ ϑ (B : Set E) ω
    have hF_meas : ∀ B : Compacts E,
        @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ (F B) :=
      fun B ↦ isEffrosMeasurable_null_randomOmegaLimit P hφ hϑ.measurable_uncurry
        B.isCompact.isClosed.measurableSet.analyticSet
    obtain ⟨A₀, hA₀_closed, hA₀_eff, hFA₀_ae, hA₀_min, J, -, hJ_eq⟩ :=
      PaperLib.MeasureTheory.exists_essSup_closed_randomSet P F hF_meas
    have hA₀_sub_K : ∀ᵐ ω ∂P, A₀ ω ⊆ K ω :=
      hA₀_min K (isClosed_ae_of_isCompact_ae hK_cpt) fun B ↦
        randomOmegaLimit_subset_ae_of_stronglyAttracts hK_cpt (hK_attr (B : Set E) B.isCompact)
    have hA₀_cpt : ∀ᵐ ω ∂P, IsCompact (A₀ ω) := by
      filter_upwards [hK_cpt, hA₀_sub_K] with ω hKω hω
      exact hKω.of_isClosed_subset (hA₀_closed ω) hω
    have hA₀_attr : StronglyAttractsCompact φ ϑ P A₀ := by
      intro B hB
      let B' : Compacts E := ⟨B, hB⟩
      filter_upwards [hK_cpt, hK_attr B hB, hFA₀_ae B'] with ω hKω hω hsub
      exact tendsto_hausdorffESemidist_of_subset_randomOmegaLimit hKω hω hsub
    have hA₀_inv : IsRandomInvariant φ ϑ P A₀ := by
      intro s hs
      have h_fwd : ∀ ω : Ω, φ s ω '' A₀ ω ⊆ A₀ (ϑ s ω) := fun ω ↦ by
        rw [hJ_eq ω, hJ_eq (ϑ s ω)]
        have himg : φ s ω '' closure (⋃ j ∈ J, F j ω) ⊆
            closure (φ s ω '' ⋃ j ∈ J, F j ω) :=
          image_closure_subset_closure_image (hφ.continuous_space hs ω)
        refine himg.trans (closure_mono ?_)
        rw [Set.image_iUnion₂]
        exact Set.iUnion₂_mono fun j _ ↦ hφ.image_subset_randomOmegaLimit hϑ (j : Set E) hs ω
      let G : Ω → Set E := fun ω' ↦ φ s (ϑ (-s) ω') '' A₀ (ϑ (-s) ω')
      have hG_closed : ∀ᵐ ω' ∂P, IsClosed (G ω') := by
        have h_cpt_shift : ∀ᵐ ω' ∂P, IsCompact (A₀ (ϑ (-s) ω')) :=
          (hϑ.measurePreserving_neg s).quasiMeasurePreserving.ae hA₀_cpt
        exact h_cpt_shift.mono fun ω' hω' ↦ (hω'.image (hφ.continuous_space hs _)).isClosed
      have hFG_ae : ∀ B : Compacts E, ∀ᵐ ω' ∂P, F B ω' ⊆ G ω' := by
        intro B
        have h_base : ∀ᵐ ω ∂P, F B (ϑ s ω) ⊆ φ s ω '' A₀ ω := by
          filter_upwards [hK_cpt, hK_attr (B : Set E) B.isCompact, hFA₀_ae B]
            with ω hKω hω hsub
          dsimp only [F]
          rw [← hφ.image_randomOmegaLimit_eq_of_tendsto_compact hϑ hKω hω hs]
          exact Set.image_mono hsub
        have h_shift : ∀ᵐ ω' ∂P, F B (ϑ s (ϑ (-s) ω')) ⊆ φ s (ϑ (-s) ω') '' A₀ (ϑ (-s) ω') :=
          (hϑ.measurePreserving_neg s).quasiMeasurePreserving.ae h_base
        refine h_shift.mono fun ω' hω' ↦ ?_
        rwa [hϑ.apply_neg_self s ω'] at hω'
      have hA₀_sub_G : ∀ᵐ ω' ∂P, A₀ ω' ⊆ G ω' := hA₀_min G hG_closed hFG_ae
      have h_bwd : ∀ᵐ ω ∂P, A₀ (ϑ s ω) ⊆ φ s ω '' A₀ ω := by
        have h_shift : ∀ᵐ ω ∂P, A₀ (ϑ s ω) ⊆ G (ϑ s ω) :=
          (hϑ.measurePreserving s).quasiMeasurePreserving.ae hA₀_sub_G
        refine h_shift.mono fun ω hω ↦ ?_
        simpa only [G, hϑ.neg_apply_self s ω] using hω
      filter_upwards [h_bwd] with ω hω_bwd
      exact Subset.antisymm (h_fwd ω) hω_bwd
    obtain ⟨A, hA_cpt, hA_eff, hA_ae⟩ :=
      PaperLib.MeasureTheory.exists_isEffrosMeasurable_compacts_ae_eq P hA₀_eff hA₀_cpt
    have hA_inv : IsRandomInvariant φ ϑ P A :=
      hA₀_inv.congr_ae (fun t _ ↦ (hϑ.measurePreserving t).quasiMeasurePreserving)
        (hA_ae.mono fun _ h ↦ h.symm)
    have hA_attr : StronglyAttractsCompact φ ϑ P A :=
      hA₀_attr.mono_left_ae (hA_ae.mono fun _ hω ↦ hω.symm.subset)
    exact ⟨A, hA_cpt, hA_eff, hA_inv, hA_attr⟩

end EquivalenceAttractingSet

/-! ### 2. Five-way strong $B$-attractor and strong $C$-attractor criteria -/

section CriteriaTFAE

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
  {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}

/-- **Criteria for strong $B$-attractors (Crauel–Geiss–Scheutzow)**: for a continuous RDS over a
metric dynamical system on a Polish metric space, the following five conditions are equivalent:
1. Existence of an $\mathcal{F}$-measurable strong $B$-attractor.
2. Existence of an $\overline{\mathcal{F}}$-measurable $P$-a.s. compact strong $B$-attractor.
3. For every $\varepsilon > 0$ there is a compact set $C_\varepsilon \subseteq E$ such that for
   every $\delta > 0$ and every bounded closed set $B \subseteq E$, there is $T > 0$ with
   $P\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq C_\varepsilon^\delta\} \ge 1 - \varepsilon$.
4. Existence of a closed-valued $\overline{\mathcal{F}}$-Effros-measurable $P$-a.s. compact
   random set strongly attracting all bounded subsets of $E$.
5. Existence of a Borel-measurable compact-valued random variable $K' : \Omega \to \mathcal{K}(E)$
   strongly attracting all bounded subsets of $E$. -/
theorem IsContinuousRDS.strongBAttractor_tfae
    (hφ : IsContinuousRDS φ ϑ) (hϑ : IsRealMetricDynamicalSystem ϑ P) :
    List.TFAE [
      ∃ A : Ω → Set E, IsStrongBAttractor φ ϑ P A,
      ∃ A : Ω → Set E, IsStrongBAttractorOnNull φ ϑ P A,
      ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, Bornology.IsBounded B → IsClosed B → ∃ T : ℝ, 0 < T ∧
          1 - ENNReal.ofReal ε ≤ P {ω | pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C},
      ∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        StronglyAttractsBounded φ ϑ P K,
      ∃ K' : Ω → Compacts E, @Measurable Ω (Compacts E) _ (borel (Compacts E)) K' ∧
        StronglyAttractsBounded φ ϑ P (fun ω ↦ (K' ω : Set E))
    ] := by
  have h12 : (∃ A : Ω → Set E, IsStrongBAttractor φ ϑ P A) →
      (∃ A : Ω → Set E, IsStrongBAttractorOnNull φ ϑ P A) := by
    rintro ⟨A, hA⟩
    exact ⟨A, hA.isStrongBAttractorOnNull⟩
  have h24 : (∃ A : Ω → Set E, IsStrongBAttractorOnNull φ ϑ P A) →
      (∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        StronglyAttractsBounded φ ϑ P K) := by
    rintro ⟨A, hA⟩
    exact ⟨A, hA.isClosed, hA.isEffrosMeasurable_null, hA.ae_isCompact, hA.stronglyAttractsBounded⟩
  have h41 : (∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        StronglyAttractsBounded φ ϑ P K) →
      (∃ A : Ω → Set E, IsStrongBAttractor φ ϑ P A) :=
    (hφ.exists_isStrongBAttractor_iff_exists_stronglyAttractsBounded hϑ).mpr
  have h15 : (∃ A : Ω → Set E, IsStrongBAttractor φ ϑ P A) →
      (∃ K' : Ω → Compacts E, @Measurable Ω (Compacts E) _ (borel (Compacts E)) K' ∧
        StronglyAttractsBounded φ ϑ P (fun ω ↦ (K' ω : Set E))) := by
    rintro ⟨A, hA⟩
    exact ⟨fun ω ↦ ⟨A ω, hA.isCompact ω⟩,
      PaperLib.TopologicalSpace.Compacts.measurable_borel_iff_isEffrosMeasurable.mpr
        hA.isEffrosMeasurable,
      hA.stronglyAttractsBounded⟩
  have h53 : (∃ K' : Ω → Compacts E, @Measurable Ω (Compacts E) _ (borel (Compacts E)) K' ∧
        StronglyAttractsBounded φ ϑ P (fun ω ↦ (K' ω : Set E))) →
      (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, Bornology.IsBounded B → IsClosed B → ∃ T : ℝ, 0 < T ∧
          1 - ENNReal.ofReal ε ≤ P {ω | pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C}) := by
    rintro ⟨K', hK'_meas, hK'_attr⟩ ε hε
    let 𝒟 : Set (Set E) := {B | Bornology.IsBounded B ∧ IsClosed B}
    obtain ⟨C, hC_cpt, hC_tail⟩ := tail_compact_of_compacts_stronglyAttracts (𝒟 := 𝒟) hφ hϑ
      (fun _ hB ↦ hB.2) K' hK'_meas (fun B hB ↦ hK'_attr B hB.1) ε hε
    exact ⟨C, hC_cpt, fun δ hδ B hB_bdd hB_cl ↦ hC_tail δ hδ B ⟨hB_bdd, hB_cl⟩⟩
  have h34 : (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, Bornology.IsBounded B → IsClosed B → ∃ T : ℝ, 0 < T ∧
          1 - ENNReal.ofReal ε ≤ P {ω | pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C}) →
      (∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        StronglyAttractsBounded φ ϑ P K) := by
    intro h_tail
    let 𝒟 : Set (Set E) := {B | Bornology.IsBounded B ∧ IsClosed B}
    obtain ⟨K, hK_closed, hK_eff, hK_cpt, hK_attr⟩ :=
      exists_essSup_stronglyAttracts_of_tail_compact (𝒟 := 𝒟) hφ hϑ
        ⟨Bornology.isBounded_empty, isClosed_empty⟩ (fun _ hB ↦ hB.2)
        (fun _ hB₁ _ hB₂ ↦ ⟨hB₁.1.union hB₂.1, hB₁.2.union hB₂.2⟩)
        (fun ε hε ↦ let ⟨C, hC_cpt, hC⟩ := h_tail ε hε
          ⟨C, hC_cpt, fun δ hδ B hB ↦ hC δ hδ B hB.1 hB.2⟩)
    refine ⟨K, hK_closed, hK_eff, hK_cpt, fun B hB ↦ ?_⟩
    exact (hK_attr (closure B) ⟨hB.closure, isClosed_closure⟩).mono_right subset_closure
  tfae_have 1 → 2 := h12
  tfae_have 2 → 4 := h24
  tfae_have 4 → 1 := h41
  tfae_have 1 → 5 := h15
  tfae_have 5 → 3 := h53
  tfae_have 3 → 4 := h34
  tfae_finish

/-- **Criteria for strong $C$-attractors (Crauel–Geiss–Scheutzow)**: for a continuous RDS over a
metric dynamical system on a Polish metric space, the following five conditions are equivalent:
1. Existence of an $\mathcal{F}$-measurable strong $C$-attractor.
2. Existence of an $\overline{\mathcal{F}}$-measurable $P$-a.s. compact strong $C$-attractor.
3. For every $\varepsilon > 0$ there is a compact set $C_\varepsilon \subseteq E$ such that for
   every $\delta > 0$ and every compact set $B \subseteq E$, there is $T > 0$ with
   $P\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq C_\varepsilon^\delta\} \ge 1 - \varepsilon$.
4. Existence of a closed-valued $\overline{\mathcal{F}}$-Effros-measurable $P$-a.s. compact
   random set strongly attracting all compact subsets of $E$.
5. Existence of a Borel-measurable compact-valued random variable $K' : \Omega \to \mathcal{K}(E)$
   strongly attracting all compact subsets of $E$. -/
theorem IsContinuousRDS.strongCAttractor_tfae
    (hφ : IsContinuousRDS φ ϑ) (hϑ : IsRealMetricDynamicalSystem ϑ P) :
    List.TFAE [
      ∃ A : Ω → Set E, IsStrongCAttractor φ ϑ P A,
      ∃ A : Ω → Set E, IsStrongCAttractorOnNull φ ϑ P A,
      ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, IsCompact B → ∃ T : ℝ, 0 < T ∧
          1 - ENNReal.ofReal ε ≤ P {ω | pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C},
      ∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        StronglyAttractsCompact φ ϑ P K,
      ∃ K' : Ω → Compacts E, @Measurable Ω (Compacts E) _ (borel (Compacts E)) K' ∧
        StronglyAttractsCompact φ ϑ P (fun ω ↦ (K' ω : Set E))
    ] := by
  have h12 : (∃ A : Ω → Set E, IsStrongCAttractor φ ϑ P A) →
      (∃ A : Ω → Set E, IsStrongCAttractorOnNull φ ϑ P A) := by
    rintro ⟨A, hA⟩
    exact ⟨A, hA.isStrongCAttractorOnNull⟩
  have h24 : (∃ A : Ω → Set E, IsStrongCAttractorOnNull φ ϑ P A) →
      (∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        StronglyAttractsCompact φ ϑ P K) := by
    rintro ⟨A, hA⟩
    exact ⟨A, hA.isClosed, hA.isEffrosMeasurable_null, hA.ae_isCompact, hA.stronglyAttractsCompact⟩
  have h41 : (∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        StronglyAttractsCompact φ ϑ P K) →
      (∃ A : Ω → Set E, IsStrongCAttractor φ ϑ P A) :=
    (hφ.exists_isStrongCAttractor_iff_exists_stronglyAttractsCompact hϑ).mpr
  have h15 : (∃ A : Ω → Set E, IsStrongCAttractor φ ϑ P A) →
      (∃ K' : Ω → Compacts E, @Measurable Ω (Compacts E) _ (borel (Compacts E)) K' ∧
        StronglyAttractsCompact φ ϑ P (fun ω ↦ (K' ω : Set E))) := by
    rintro ⟨A, hA⟩
    exact ⟨fun ω ↦ ⟨A ω, hA.isCompact ω⟩,
      PaperLib.TopologicalSpace.Compacts.measurable_borel_iff_isEffrosMeasurable.mpr
        hA.isEffrosMeasurable,
      hA.stronglyAttractsCompact⟩
  have h53 : (∃ K' : Ω → Compacts E, @Measurable Ω (Compacts E) _ (borel (Compacts E)) K' ∧
        StronglyAttractsCompact φ ϑ P (fun ω ↦ (K' ω : Set E))) →
      (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, IsCompact B → ∃ T : ℝ, 0 < T ∧
          1 - ENNReal.ofReal ε ≤ P {ω | pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C}) := by
    rintro ⟨K', hK'_meas, hK'_attr⟩ ε hε
    obtain ⟨C, hC_cpt, hC_tail⟩ := tail_compact_of_compacts_stronglyAttracts
      (𝒟 := {B | IsCompact B}) hφ hϑ (fun _ hB ↦ hB.isClosed) K' hK'_meas
      (fun B hB ↦ hK'_attr B hB) ε hε
    exact ⟨C, hC_cpt, fun δ hδ B hB ↦ hC_tail δ hδ B hB⟩
  have h34 : (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, IsCompact B → ∃ T : ℝ, 0 < T ∧
          1 - ENNReal.ofReal ε ≤ P {ω | pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C}) →
      (∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        StronglyAttractsCompact φ ϑ P K) := fun h_tail ↦
    exists_essSup_stronglyAttracts_of_tail_compact (𝒟 := {B | IsCompact B}) hφ hϑ
      isCompact_empty (fun _ hB ↦ hB.isClosed) (fun _ hB₁ _ hB₂ ↦ hB₁.union hB₂) h_tail
  tfae_have 1 → 2 := h12
  tfae_have 2 → 4 := h24
  tfae_have 4 → 1 := h41
  tfae_have 1 → 5 := h15
  tfae_have 5 → 3 := h53
  tfae_have 3 → 4 := h34
  tfae_finish

end CriteriaTFAE

/-! ### 3. Domain-authentic positive and negative witnesses -/

section Witnesses

/-- Positive witness: on any separable real Banach space $E$, the linear exponential contraction
$\varphi(t, \omega, x) = e^{-t} x$ over the trivial one-point metric dynamical system satisfies all
five equivalent strong $B$-attractor criteria
(`PaperLib.Dynamics.IsContinuousRDS.strongBAttractor_tfae`),
and in particular the uniform compact tail-absorption criterion (3). -/
theorem strongBAttractor_tfae_expContraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] :
    (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ B : Set E, Bornology.IsBounded B → IsClosed B → ∃ T : ℝ, 0 < T ∧
        1 - ENNReal.ofReal ε ≤ Measure.dirac ()
          {ω | pullbackTail (fun (t : ℝ) (_ : Unit) (x : E) ↦ Real.exp (-t) • x)
            (fun (_ : ℝ) (ω : Unit) ↦ ω) B T ω ⊆ Metric.cthickening δ C}) ∧
      ∃ A : Unit → Set E, IsStrongBAttractor
        (fun (t : ℝ) (_ : Unit) (x : E) ↦ Real.exp (-t) • x)
        (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) A := by
  have hφ : IsContinuousRDS (fun (t : ℝ) (_ : Unit) (x : E) ↦ Real.exp (-t) • x)
      (fun (_ : ℝ) (ω : Unit) ↦ ω) := by
    simpa using isContinuousRDS_expContraction (fun (_ : ℝ) (ω : Unit) ↦ ω) 1
  have hϑ : IsRealMetricDynamicalSystem (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) :=
    IsRealMetricDynamicalSystem.trivial_unit
  have hex : ∃ A : Unit → Set E, IsStrongBAttractor
      (fun (t : ℝ) (_ : Unit) (x : E) ↦ Real.exp (-t) • x)
      (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) A :=
    ⟨fun _ ↦ {0}, isStrongBAttractor_expContraction⟩
  exact ⟨((hφ.strongBAttractor_tfae hϑ).out 1 3).mp hex, hex⟩

/-- Positive witness: on any separable real Banach space $E$, the linear exponential contraction
$\varphi(t, \omega, x) = e^{-t} x$ over the trivial one-point metric dynamical system satisfies all
five equivalent strong $C$-attractor criteria
(`PaperLib.Dynamics.IsContinuousRDS.strongCAttractor_tfae`). -/
theorem strongCAttractor_tfae_expContraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] :
    (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ B : Set E, IsCompact B → ∃ T : ℝ, 0 < T ∧
        1 - ENNReal.ofReal ε ≤ Measure.dirac ()
          {ω | pullbackTail (fun (t : ℝ) (_ : Unit) (x : E) ↦ Real.exp (-t) • x)
            (fun (_ : ℝ) (ω : Unit) ↦ ω) B T ω ⊆ Metric.cthickening δ C}) ∧
      ∃ A : Unit → Set E, IsStrongCAttractor
        (fun (t : ℝ) (_ : Unit) (x : E) ↦ Real.exp (-t) • x)
        (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) A := by
  have hφ : IsContinuousRDS (fun (t : ℝ) (_ : Unit) (x : E) ↦ Real.exp (-t) • x)
      (fun (_ : ℝ) (ω : Unit) ↦ ω) := by
    simpa using isContinuousRDS_expContraction (fun (_ : ℝ) (ω : Unit) ↦ ω) 1
  have hϑ : IsRealMetricDynamicalSystem (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) :=
    IsRealMetricDynamicalSystem.trivial_unit
  have hex : ∃ A : Unit → Set E, IsStrongCAttractor
      (fun (t : ℝ) (_ : Unit) (x : E) ↦ Real.exp (-t) • x)
      (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) A :=
    ⟨fun _ ↦ {0}, isStrongCAttractor_expContraction⟩
  exact ⟨((hφ.strongCAttractor_tfae hϑ).out 1 3).mp hex, hex⟩

/-- Negative witness: for the uniform drift $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over
the trivial one-point metric dynamical system, the uniform compact tail-absorption criterion fails
even for the singleton $B = \{0\}$, matching the absence of strong $C$-attractors and strong
$B$-attractors. -/
theorem not_tailCompactAbsorption_add_right :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ C : Set ℝ, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set ℝ, IsCompact B → ∃ T : ℝ, 0 < T ∧
          1 - ENNReal.ofReal ε ≤ Measure.dirac ()
            {ω | pullbackTail (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t)
              (fun (_ : ℝ) (ω : Unit) ↦ ω) B T ω ⊆ Metric.cthickening δ C}) := by
  intro h
  have hφ : IsContinuousRDS (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t) (fun _ ω ↦ ω) :=
    isContinuousRDS_add_right _
  have hϑ : IsRealMetricDynamicalSystem (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) :=
    IsRealMetricDynamicalSystem.trivial_unit
  exact not_isStrongCAttractor_add_right_unit
    (((hφ.strongCAttractor_tfae hϑ).out 3 1).mp h)

end Witnesses

end PaperLib.Dynamics
