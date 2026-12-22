module

public import PaperLib.Probability.VariationalSPDE.CylindricalIto

/-!
# First Hitting Times and Stopped Cylindrical Wiener Integrals

Provides stopping-time infrastructure for continuous Hilbert-space processes and cylindrical
Hilbert–Schmidt Wiener integrals:

1. `ProbabilityTheory.firstHitTime` and its stopping-time measurability and pre-hit norm bounds.
2. `ProbabilityTheory.isStronglyProgressiveOn_indicator_le_stop`: strong progressivity of
   `1_{s ≤ τ ω} · Φ s ω` for any bounded `ℱ`-stopping time `τ ≤ T`.
3. `ProbabilityTheory.IsCylindricalHSWienerIntegral.stopped`: stopping a cylindrical
   Hilbert–Schmidt Wiener integral at an arbitrary bounded `ℱ`-stopping time `τ ≤ T`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology Interval

namespace ProbabilityTheory

private lemma isCompact_Iic_nnreal (T : ℝ≥0) : IsCompact (Iic T) := by
  rw [← Set.Icc_bot]; exact isCompact_Icc

private lemma sSup_norm_image_Iic_nonneg {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    (f : ℝ≥0 → E) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

private lemma stronglyMeasurable_eval_of_progressive {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressiveOn ℱ T f) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  let φ : ℝ → Iic T × Ω := fun s ↦ (⟨min s.toNNReal T, min_le_right _ _⟩, ω)
  have hφ : @Measurable ℝ (Iic T × Ω) inferInstance
      (Subtype.instMeasurableSpace.prod (ℱ T)) φ :=
    ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk
      measurable_const
  have hsm : StronglyMeasurable (fun s : ℝ ↦ f (min s.toNNReal T) ω) :=
    (hf T le_rfl).comp_measurable hφ
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

/-! ### Section 2: First hitting times and stopped cylindrical Wiener integrals -/

section Stopping

variable {Ω κ U E : Type*} {mΩ : MeasurableSpace Ω}

/-- **First hitting time** of `{‖X t ω‖ ≥ M}` capped at `T`:
`inf ({t ≤ T | M ≤ ‖X t ω‖} ∪ {T})`. -/
noncomputable def firstHitTime [NormedAddCommGroup E] (T : ℝ≥0) (M : ℝ)
    (X : ℝ≥0 → Ω → E) (ω : Ω) : ℝ≥0 :=
  sInf ({t : ℝ≥0 | t ≤ T ∧ M ≤ ‖X t ω‖} ∪ {T})

theorem firstHitTime_le [NormedAddCommGroup E] (T : ℝ≥0) (M : ℝ)
    (X : ℝ≥0 → Ω → E) (ω : Ω) : firstHitTime T M X ω ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inr rfl)

theorem firstHitTime_mem_of_continuousOn [NormedAddCommGroup E] {T : ℝ≥0} {M : ℝ}
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hcont : ContinuousOn (fun t ↦ X t ω) (Iic T)) :
    firstHitTime T M X ω ∈ ({t : ℝ≥0 | t ≤ T ∧ M ≤ ‖X t ω‖} ∪ {T}) := by
  have hcl : IsClosed ({t : ℝ≥0 | t ≤ T ∧ M ≤ ‖X t ω‖} ∪ {T}) := by
    have h1 : IsClosed (Iic T ∩ (fun t : ℝ≥0 ↦ ‖X t ω‖) ⁻¹' Ici M) :=
      hcont.norm.preimage_isClosed_of_isClosed isClosed_Iic isClosed_Ici
    exact h1.union isClosed_singleton
  exact hcl.csInf_mem ⟨T, Or.inr rfl⟩ (OrderBot.bddBelow _)

theorem firstHitTime_le_iff_of_lt [NormedAddCommGroup E] {T t : ℝ≥0} (ht : t < T) {M : ℝ}
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hcont : ContinuousOn (fun s ↦ X s ω) (Iic T)) :
    firstHitTime T M X ω ≤ t ↔ M ≤ sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic t) := by
  constructor
  · intro hle
    have hmem := firstHitTime_mem_of_continuousOn (M := M) hcont
    rcases hmem with ⟨_, hM⟩ | hT
    · exact hM.trans (norm_le_sSup_image_Iic hle (hcont.mono (Iic_subset_Iic.mpr ht.le)))
    · exact absurd (hT ▸ hle) ht.not_ge
  · intro hM
    obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Iic_nnreal t).exists_isMaxOn (nonempty_Iic (a := t))
      (hcont.norm.mono (Iic_subset_Iic.mpr ht.le))
    have hsup_le : sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic t) ≤ ‖X s₀ ω‖ := by
      refine csSup_le ((nonempty_Iic (a := t)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hmax hs
    have hs₀_mem : s₀ ∈ ({s : ℝ≥0 | s ≤ T ∧ M ≤ ‖X s ω‖} ∪ {T}) :=
      Or.inl ⟨(mem_Iic.mp hs₀).trans ht.le, hM.trans hsup_le⟩
    exact (csInf_le (OrderBot.bddBelow _) hs₀_mem).trans (mem_Iic.mp hs₀)

theorem measurableSet_firstHitTime_le [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ}
    {T t : ℝ≥0} (ht : t ≤ T) (M : ℝ) {X : ℝ≥0 → Ω → E}
    (hadapt : ∀ s ≤ T, StronglyMeasurable[ℱ s] (X s))
    (hcont : ∀ ω, ContinuousOn (fun s ↦ X s ω) (Iic T)) :
    MeasurableSet[ℱ t] {ω | firstHitTime T M X ω ≤ t} := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have heq : {ω | firstHitTime t M X ω ≤ t} = univ :=
      eq_univ_of_forall fun ω ↦ firstHitTime_le t M X ω
    rw [heq]; exact MeasurableSet.univ
  · have heq : {ω | firstHitTime T M X ω ≤ t} =
        (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic t)) ⁻¹' Ici M := by
      ext ω; exact firstHitTime_le_iff_of_lt hlt (hcont ω)
    rw [heq]
    have hmeas : @Measurable Ω ℝ (ℱ t) _ (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic t)) :=
      @measurable_sSup_norm_image_Iic Ω E (ℱ t) _ t X
        (fun s hs ↦ (hadapt s (hs.trans ht)).mono (ℱ.mono hs))
        (fun ω ↦ (hcont ω).mono (Iic_subset_Iic.mpr ht))
    exact hmeas measurableSet_Ici

theorem norm_lt_of_lt_firstHitTime [NormedAddCommGroup E] {T : ℝ≥0} {M : ℝ}
    {X : ℝ≥0 → Ω → E} {ω : Ω} {s : ℝ≥0} (hs : s < firstHitTime T M X ω) :
    ‖X s ω‖ < M := by
  by_contra hge
  push Not at hge
  have hs_mem : s ∈ ({r : ℝ≥0 | r ≤ T ∧ M ≤ ‖X r ω‖} ∪ {T}) :=
    Or.inl ⟨hs.le.trans (firstHitTime_le T M X ω), hge⟩
  exact hs.not_ge (csInf_le (OrderBot.bddBelow _) hs_mem)

theorem norm_le_of_le_firstHitTime_of_pos [NormedAddCommGroup E] {T : ℝ≥0} {M : ℝ}
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hcont : ContinuousOn (fun r ↦ X r ω) (Iic T))
    (hpos : 0 < firstHitTime T M X ω) {s : ℝ≥0} (hs : s ≤ firstHitTime T M X ω) :
    ‖X s ω‖ ≤ M := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · let τ := firstHitTime T M X ω
    let u : ℕ → ℝ≥0 := fun k ↦ τ * ((k : ℝ≥0) / ((k : ℝ≥0) + 1))
    have hu_lt (k : ℕ) : u k < τ := by
      have hlt1 : (k : ℝ≥0) / ((k : ℝ≥0) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (lt_add_one (k : ℝ≥0))
      exact mul_lt_of_lt_one_right hpos hlt1
    have hu_lim : Tendsto u atTop (𝓝 τ) := by
      rw [← NNReal.tendsto_coe]
      have hdiv : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        have hrew : (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) =
            fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1) := by
          funext k; field_simp; ring
        rw [hrew]
        simpa using tendsto_const_nhds.sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hmul := hdiv.const_mul (τ : ℝ)
      simpa [u, NNReal.coe_mul, NNReal.coe_div] using hmul
    have hnorm_lim : Tendsto (fun k ↦ ‖X (u k) ω‖) atTop (𝓝 ‖X τ ω‖) := by
      have hca := hcont.norm.continuousWithinAt (mem_Iic.mpr (firstHitTime_le T M X ω))
      exact hca.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Eventually.of_forall fun k ↦ (hu_lt k).le.trans (firstHitTime_le T M X ω)))
    exact le_of_tendsto hnorm_lim
      (Eventually.of_forall fun k ↦ (norm_lt_of_lt_firstHitTime (hu_lt k)).le)
  · exact (norm_lt_of_lt_firstHitTime hlt).le

theorem firstHitTime_eq_of_sSup_lt [NormedAddCommGroup E] {T : ℝ≥0} {M : ℝ}
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hcont : ContinuousOn (fun s ↦ X s ω) (Iic T))
    (hlt : sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic T) < M) :
    firstHitTime T M X ω = T := by
  have heq : {t : ℝ≥0 | t ≤ T ∧ M ≤ ‖X t ω‖} ∪ {T} = {T} := by
    ext t; simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, or_iff_right_iff_imp]
    rintro ⟨ht, hM⟩
    exact absurd (hM.trans_lt ((norm_le_sSup_image_Iic ht hcont).trans_lt hlt)) (lt_irrefl M)
  simp [firstHitTime, heq]

theorem measurableSet_min_stop_le {ℱ : Filtration ℝ≥0 mΩ} {T t : ℝ≥0} (ht : t ≤ T)
    {τ₁ τ₂ : Ω → ℝ≥0}
    (h₁ : ∀ s ≤ T, MeasurableSet[ℱ s] {ω | τ₁ ω ≤ s})
    (h₂ : ∀ s ≤ T, MeasurableSet[ℱ s] {ω | τ₂ ω ≤ s}) :
    MeasurableSet[ℱ t] {ω | min (τ₁ ω) (τ₂ ω) ≤ t} := by
  have heq : {ω | min (τ₁ ω) (τ₂ ω) ≤ t} = {ω | τ₁ ω ≤ t} ∪ {ω | τ₂ ω ≤ t} := by
    ext ω; simp [min_le_iff]
  rw [heq]; exact (h₁ t ht).union (h₂ t ht)

/-- Stopping a strongly progressive process on `[0, T]` by `1_{s ≤ τ ω}` preserves strong
progressivity for every bounded `ℱ`-stopping time `τ ≤ T`. -/
theorem isStronglyProgressiveOn_indicator_le_stop [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {Φ : ℝ≥0 → Ω → E}
    (hΦ : IsStronglyProgressiveOn ℱ T Φ)
    {τ : Ω → ℝ≥0} (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) :
    IsStronglyProgressiveOn ℱ T (fun s ω ↦ if s ≤ τ ω then Φ s ω else 0) := by
  intro t ht
  let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hgt_meas : @MeasurableSet (Iic t × Ω) mP {p : Iic t × Ω | τ p.2 < p.1.val} := by
    let Q := {q : ℚ // 0 ≤ (q : ℝ) ∧ Real.toNNReal (q : ℝ) ≤ t}
    have heq : {p : Iic t × Ω | τ p.2 < p.1.val} =
        ⋃ q : Q, {s : Iic t | (q.val : ℝ) < (s.val : ℝ)} ×ˢ
          {ω : Ω | τ ω ≤ Real.toNNReal (q.val : ℝ)} := by
      ext ⟨s, ω⟩
      simp only [mem_ofPred_eq, mem_iUnion, mem_prod]
      constructor
      · intro hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt)
        have hq0 : 0 ≤ (q : ℝ) := (NNReal.coe_nonneg _).trans hq1.le
        have hqt : Real.toNNReal (q : ℝ) ≤ t :=
          (Real.toNNReal_le_iff_le_coe.mpr hq2.le).trans s.property
        refine ⟨⟨q, hq0, hqt⟩, hq2, ?_⟩
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
        exact hq1.le
      · rintro ⟨⟨q, hq0, _⟩, hqs, hτq⟩
        rw [← NNReal.coe_lt_coe]
        have h1 : (τ ω : ℝ) ≤ (q : ℝ) := by
          simpa [Real.coe_toNNReal _ hq0] using NNReal.coe_le_coe.mpr hτq
        exact h1.trans_lt hqs
    rw [heq]
    refine MeasurableSet.iUnion fun q ↦ ?_
    have hs_meas : MeasurableSet {s : Iic t | (q.val : ℝ) < (s.val : ℝ)} :=
      (isOpen_Ioi.preimage (NNReal.continuous_coe.comp continuous_subtypeVal)).measurableSet
    have hω_meas : MeasurableSet[ℱ t] {ω : Ω | τ ω ≤ Real.toNNReal (q.val : ℝ)} :=
      ℱ.mono q.property.2 _ (hτ_stop _ (q.property.2.trans ht))
    exact hs_meas.prod hω_meas
  have hle_meas : @MeasurableSet (Iic t × Ω) mP {p : Iic t × Ω | p.1.val ≤ τ p.2} := by
    have heq : {p : Iic t × Ω | p.1.val ≤ τ p.2} = {p : Iic t × Ω | τ p.2 < p.1.val}ᶜ := by
      ext p; simp [not_lt]
    rw [heq]; exact hgt_meas.compl
  have heq_fn : (fun p : Iic t × Ω ↦ if p.1.val ≤ τ p.2 then Φ p.1.val p.2 else 0) =
      {p : Iic t × Ω | p.1.val ≤ τ p.2}.indicator (fun p : Iic t × Ω ↦ Φ p.1.val p.2) := by
    funext p; by_cases h : p.1.val ≤ τ p.2 <;> simp [h]
  rw [heq_fn]
  exact (hΦ t ht).indicator hle_meas

private lemma measurable_min_stop {ℱ : Filtration ℝ≥0 mΩ} {T t : ℝ≥0} (ht : t ≤ T)
    {τ : Ω → ℝ≥0} (hτ_stop : ∀ s ≤ T, MeasurableSet[ℱ s] {ω | τ ω ≤ s}) :
    @Measurable Ω ℝ≥0 (ℱ t) _ (fun ω ↦ min t (τ ω)) := by
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) =
      MeasurableSpace.generateFrom (Set.range Set.Iic) :=
    (BorelSpace.measurable_eq (α := ℝ≥0)).trans (borel_eq_generateFrom_Iic ℝ≥0)
  have hm_eq : @Measurable Ω ℝ≥0 (ℱ t) inferInstance (fun ω ↦ min t (τ ω)) =
      @Measurable Ω ℝ≥0 (ℱ t) (MeasurableSpace.generateFrom (Set.range Set.Iic))
        (fun ω ↦ min t (τ ω)) := by rw [hgen]
  rw [hm_eq]
  refine @measurable_generateFrom Ω ℝ≥0 (ℱ t) _ (fun ω ↦ min t (τ ω)) ?_
  rintro _ ⟨r, rfl⟩
  by_cases htr : t ≤ r
  · have heq : (fun ω ↦ min t (τ ω)) ⁻¹' Iic r = univ :=
      eq_univ_of_forall fun ω ↦ (min_le_left t (τ ω)).trans htr
    rw [heq]; exact MeasurableSet.univ
  · have hrt : r < t := lt_of_not_ge htr
    have heq : (fun ω ↦ min t (τ ω)) ⁻¹' Iic r = {ω | τ ω ≤ r} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq, min_le_iff]
      exact ⟨fun h ↦ h.resolve_left htr, Or.inr⟩
    rw [heq]
    exact ℱ.mono hrt.le _ (hτ_stop r (hrt.le.trans ht))

private theorem stopped_grid_wiener
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] E)} {I : ℝ≥0 → Ω → E}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    {N : ℕ} {t : ℕ → ℝ≥0} (ht0 : t 0 = 0) (htN : t N = T)
    (ht_mono : StrictMonoOn t (Iic N))
    {τ : Ω → ℝ≥0} (hτ_val : ∀ ω, ∃ j ≤ N, τ ω = t j)
    (hτ_stop : ∀ i ≤ N, MeasurableSet[ℱ (t i)] {ω | τ ω ≤ t i}) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ if s ≤ τ ω then Φ s ω else 0)
      (fun s ω ↦ I (min s (τ ω)) ω) := by
  classical
  have ht_le {i : ℕ} (hi : i ≤ N) : t i ≤ T :=
    htN ▸ ht_mono.monotoneOn (mem_Iic.mpr hi) (mem_Iic.mpr le_rfl) hi
  have hτ_all : ∀ s ≤ T, MeasurableSet[ℱ s] {ω | τ ω ≤ s} := by
    intro s hs
    have hset : (Finset.filter (fun i ↦ t i ≤ s) (Finset.Iic N)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), ht0 ▸ bot_le⟩⟩
    let j := (Finset.filter (fun i ↦ t i ≤ s) (Finset.Iic N)).max' hset
    have hj_mem := Finset.mem_filter.mp (Finset.max'_mem _ hset)
    have hjN : j ≤ N := Finset.mem_Iic.mp hj_mem.1
    have heq : {ω | τ ω ≤ s} = {ω | τ ω ≤ t j} := by
      ext ω
      obtain ⟨k, hkN, hτk⟩ := hτ_val ω
      simp only [mem_ofPred_eq, hτk]
      constructor
      · intro hks
        have hkj : k ≤ j :=
          Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hkN, hks⟩)
        exact ht_mono.monotoneOn (mem_Iic.mpr hkN) (mem_Iic.mpr hjN) hkj
      · intro hkj; exact hkj.trans hj_mem.2
    rw [heq]; exact ℱ.mono hj_mem.2 _ (hτ_stop j hjN)
  let L : ℕ → Ω → (E →L[ℝ] E) := fun i ω ↦
    if t i < τ ω then ContinuousLinearMap.id ℝ E else 0
  let Φstep : ℕ → ℝ≥0 → Ω → (U →L[ℝ] E) := fun i s ω ↦
    if s ∈ Ioc (t i) (t (i + 1)) then (L i ω).comp (Φ s ω) else 0
  let Jstep : ℕ → ℝ≥0 → Ω → E := fun i s ω ↦
    L i ω (I (min (max s (t i)) (t (i + 1))) ω - I (t i) ω)
  have hstep_wiener (i : ℕ) (hi : i < N) :
      IsCylindricalHSWienerIntegral ℱ P β e T (Φstep i) (Jstep i) := by
    have hti_le : t i ≤ t (i + 1) := ht_mono.monotoneOn (mem_Iic.mpr hi.le)
      (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)
    have hL_meas : StronglyMeasurable[ℱ (t i)] (L i) := by
      have hset : MeasurableSet[ℱ (t i)] {ω | t i < τ ω} := by
        have heq : {ω | t i < τ ω} = {ω | τ ω ≤ t i}ᶜ := by ext ω; simp [not_le]
        rw [heq]; exact (hτ_stop i hi.le).compl
      have heq : L i = {ω | t i < τ ω}.indicator (fun _ ↦ ContinuousLinearMap.id ℝ E) := by
        funext ω; by_cases h : t i < τ ω <;> simp [L, h]
      rw [heq]; exact stronglyMeasurable_const.indicator hset
    exact hI.indicator_Ioc_comp_left hβ hti_le (ht_le (Nat.succ_le_of_lt hi)) hL_meas zero_le_one
      (fun ω ↦ by by_cases h : t i < τ ω <;> simp [L, h, ContinuousLinearMap.norm_id_le])
  have hsum_wiener : ∀ m ≤ N, IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ ∑ i ∈ Finset.range m, Φstep i s ω)
      (fun s ω ↦ ∑ i ∈ Finset.range m, Jstep i s ω) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact isCylindricalHSWienerIntegral_zero (H := E) hβ.isCylindricalPreBrownian e T
    | succ m ih =>
      simpa only [Finset.sum_range_succ] using
        (ih (Nat.le_of_succ_le hm)).wAdd hβ (hstep_wiener m (Nat.lt_of_succ_le hm))
  have hJ_eq : (fun s ω ↦ ∑ i ∈ Finset.range N, Jstep i s ω) =
      fun s ω ↦ I (min s (τ ω)) ω := by
    funext s ω
    obtain ⟨j, hjN, hτj⟩ := hτ_val ω
    have hsplit : ∑ i ∈ Finset.range N, Jstep i s ω =
        ∑ i ∈ Finset.range j, (I (min (max s (t i)) (t (i + 1))) ω - I (t i) ω) := by
      rw [← Finset.sum_subset (Finset.range_mono hjN) fun i hi hnot ↦ ?_]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hilt : i < j := Finset.mem_range.mp hi
        have hlt : t i < τ ω := hτj ▸ ht_mono (mem_Iic.mpr (hilt.le.trans hjN))
          (mem_Iic.mpr hjN) hilt
        simp [Jstep, L, hlt]
      · have hjle : j ≤ i := not_lt.mp (by simpa [Finset.mem_range] using hnot)
        have hnotlt : ¬ t i < τ ω := not_lt.mpr (hτj ▸ ht_mono.monotoneOn (mem_Iic.mpr hjN)
          (mem_Iic.mpr (Finset.mem_range.mp hi).le) hjle)
        simp [Jstep, L, hnotlt]
    rw [hsplit, hτj]
    have htele : ∀ k ≤ j,
        ∑ i ∈ Finset.range k, (I (min (max s (t i)) (t (i + 1))) ω - I (t i) ω) =
          I (min s (t k)) ω := by
      intro k hk
      induction k with
      | zero => simp [ht0, hI.eval_zero ω]
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk (Nat.le_of_succ_le hk)]
        have htk_le : t k ≤ t (k + 1) := ht_mono.monotoneOn
          (mem_Iic.mpr ((Nat.le_of_succ_le hk).trans hjN))
          (mem_Iic.mpr (hk.trans hjN)) (Nat.le_succ k)
        by_cases hsk : s ≤ t k
        · rw [min_eq_left hsk, max_eq_right hsk, min_eq_left htk_le, sub_self, add_zero,
            min_eq_left (hsk.trans htk_le)]
        · have hks : t k ≤ s := le_of_not_ge hsk
          rw [min_eq_right hks, max_eq_left hks, add_sub_cancel]
    exact htele j le_rfl
  have hW := hsum_wiener N le_rfl
  rw [hJ_eq] at hW
  refine hW.congr_integrand_ae
    (isStronglyProgressiveOn_indicator_le_stop hI.isStronglyProgressiveOn hτ_all)
    (fun s hs ω ↦ by
      by_cases h : s ≤ τ ω
      · simp only [h, ↓reduceIte]; exact hI.isHilbertSchmidt hs ω
      · simp only [h, ↓reduceIte]; exact ContinuousLinearMap.isHilbertSchmidt_zero)
    (Eventually.of_forall fun ω ↦ ?_)
  have hIoc : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), s ∈ Ioc (0 : ℝ) T := by
    have h0 : volume ({(0 : ℝ)} : Set ℝ) = 0 := measure_singleton (0 : ℝ)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr h0)] with s hs hne
    exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hne), hs.2⟩
  filter_upwards [hIoc] with s hs
  obtain ⟨j, hjN, hτj⟩ := hτ_val ω
  have hs_pos : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs.1
  have hs_leT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hex : ∃! i, i < N ∧ s.toNNReal ∈ Ioc (t i) (t (i + 1)) := by
    have hset : (Finset.filter (fun i ↦ s.toNNReal ≤ t i) (Finset.Iic N)).Nonempty :=
      ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, htN.symm ▸ hs_leT⟩⟩
    let m := (Finset.filter (fun i ↦ s.toNNReal ≤ t i) (Finset.Iic N)).min' hset
    have hm_mem := Finset.mem_filter.mp (Finset.min'_mem _ hset)
    have hm_leN : m ≤ N := Finset.mem_Iic.mp hm_mem.1
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      exact hs_pos.not_ge (ht0 ▸ (Nat.eq_zero_of_le_zero h0) ▸ hm_mem.2)
    have hm_pred : t (m - 1) < s.toNNReal := by
      by_contra hge; push Not at hge
      have hle : m ≤ m - 1 := Finset.min'_le _ (m - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hge⟩)
      omega
    refine ⟨m - 1, ⟨by omega, hm_pred, by rw [Nat.sub_add_cancel hm_pos]; exact hm_mem.2⟩, ?_⟩
    rintro i ⟨hiN, hi1, hi2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hm_pred.not_ge (hi2.trans (ht_mono.monotoneOn
        (mem_Iic.mpr (Nat.succ_le_of_lt hiN)) (mem_Iic.mpr (by omega : m - 1 ≤ N)) (by omega)))
    · exact hi1.not_ge (hm_mem.2.trans (ht_mono.monotoneOn
        (mem_Iic.mpr hm_leN) (mem_Iic.mpr hiN.le) (by omega)))
  obtain ⟨i, ⟨hiN, hi_mem⟩, hi_uniq⟩ := hex
  rw [Finset.sum_eq_single i
    (fun l hl hne ↦ by
      have hnot : s.toNNReal ∉ Ioc (t l) (t (l + 1)) := fun hm ↦
        hne (hi_uniq l ⟨Finset.mem_range.mp hl, hm⟩)
      simp only [Φstep, hnot, ↓reduceIte])
    (fun h ↦ (h (Finset.mem_range.mpr hiN)).elim)]
  simp only [Φstep, hi_mem, ↓reduceIte]
  have hiff : t i < τ ω ↔ s.toNNReal ≤ τ ω := by
    rw [hτj]
    constructor
    · intro hlt
      have hij : i < j := lt_of_not_ge fun hge ↦
        hlt.not_ge (ht_mono.monotoneOn (mem_Iic.mpr hjN) (mem_Iic.mpr hiN.le) hge)
      exact hi_mem.2.trans (ht_mono.monotoneOn
        (mem_Iic.mpr (Nat.succ_le_of_lt hiN)) (mem_Iic.mpr hjN) (Nat.succ_le_of_lt hij))
    · intro hle; exact hi_mem.1.trans_le hle
  by_cases hcond : s.toNNReal ≤ τ ω
  · simp [L, hiff.mpr hcond, hcond]
  · simp [L, show ¬ t i < τ ω from fun h ↦ hcond (hiff.mp h), hcond]

/-- **Stopping a cylindrical Hilbert–Schmidt Wiener integral** at an arbitrary bounded
`ℱ`-stopping time `τ ≤ T`: `t ↦ I (min t (τ ω)) ω` is the cylindrical Wiener integral of
`1_{s ≤ τ ω} · Φ s ω`. -/
theorem IsCylindricalHSWienerIntegral.stopped
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] E)} {I : ℝ≥0 → Ω → E}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ if s ≤ τ ω then Φ s ω else 0)
      (fun t ω ↦ I (min t (τ ω)) ω) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Φτ : ℝ≥0 → Ω → (U →L[ℝ] E) := fun s ω ↦ if s ≤ τ ω then Φ s ω else 0
  let J : ℝ≥0 → Ω → E := fun t ω ↦ I (min t (τ ω)) ω
  have hΦτ_prog : IsStronglyProgressiveOn ℱ T Φτ :=
    isStronglyProgressiveOn_indicator_le_stop hI.isStronglyProgressiveOn hτ_stop
  have hΦτ_hs : ∀ s ≤ T, ∀ ω, (Φτ s ω).IsHilbertSchmidt := fun s hs ω ↦ by
    by_cases h : s ≤ τ ω
    · simp only [Φτ, h, ↓reduceIte]; exact hI.isHilbertSchmidt hs ω
    · simp only [Φτ, h, ↓reduceIte]; exact ContinuousLinearMap.isHilbertSchmidt_zero
  have hΦτ_norm_le (s : ℝ≥0) (ω : Ω) :
      (Φτ s ω).hilbertSchmidtNorm ^ 2 ≤ (Φ s ω).hilbertSchmidtNorm ^ 2 := by
    by_cases h : s ≤ τ ω
    · simp [Φτ, h]
    · simp [Φτ, h, sq_nonneg]
  have hΦτ_sq_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΦτ_prog hΦτ_hs
  have hΦτ_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φτ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) :=
    hI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω ↦
      hω.mono' (stronglyMeasurable_eval_of_progressive hΦτ_sq_prog ω)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hΦτ_norm_le s.toNNReal ω)
  have hΦτ_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φτ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hsm := (hΦτ_sq_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine hI.integrable_integral_hilbertSchmidtNorm_sq.mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq, hΦτ_ae] with ω hω hωτ
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    exact setIntegral_mono_on hωτ hω measurableSet_Icc fun s _ ↦ hΦτ_norm_le s.toNNReal ω
  have hJ_sup : HasContinuousSupMoment ℱ P T 2 J := by
    have hJ_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (J t) := by
      intro t ht
      let ψ : Ω → Iic t × Ω := fun ω ↦ (⟨min t (τ ω), min_le_left _ _⟩, ω)
      have hψ : @Measurable Ω (Iic t × Ω) (ℱ t) (Subtype.instMeasurableSpace.prod (ℱ t)) ψ :=
        ((measurable_min_stop ht hτ_stop).subtype_mk).prodMk measurable_id
      have hI_prog := hI.hasContinuousSupMoment.isStronglyProgressiveOn t ht
      exact hI_prog.comp_measurable hψ
    have hJ_cont (ω : Ω) : ContinuousOn (fun t : ℝ≥0 ↦ J t ω) (Iic T) :=
      (hI.hasContinuousSupMoment.continuousOn_path ω).comp
        (continuous_id.min continuous_const).continuousOn
        (fun _ _ ↦ (min_le_right _ _).trans (hτ_le ω))
    refine ⟨hJ_adapt, hJ_cont, ?_⟩
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖J t ω‖) '' Iic T)) P :=
      (measurable_sSup_norm_image_Iic (fun t ht ↦ (hJ_adapt t ht).mono (ℱ.le t))
        hJ_cont).aestronglyMeasurable
    refine hI.hasContinuousSupMoment.memLp_sSup_norm.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ J t ω))]
    refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨t, _, rfl⟩
    exact norm_le_sSup_image_Iic ((min_le_right _ _).trans (hτ_le ω))
      (hI.hasContinuousSupMoment.continuousOn_path ω)
  have hJ0 (ω : Ω) : J 0 ω = 0 := by simp [J, hI.eval_zero ω]
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ T) with hT0 | hTpos
  · cases hT0
    have hJ_zero : J = 0 := by
      funext t ω; simp [J, nonpos_iff_eq_zero.mp (hτ_le ω), hI.eval_zero ω]
    change IsCylindricalHSWienerIntegral ℱ P β e 0 Φτ J
    rw [hJ_zero]
    refine (isCylindricalHSWienerIntegral_zero (H := E) hβ.isCylindricalPreBrownian e 0
      ).congr_integrand_ae hΦτ_prog hΦτ_hs ?_
    refine Eventually.of_forall fun ω ↦ ?_
    simp
  · obtain ⟨J', hJ', _, _, _⟩ :=
      hβ.exists_isCylindricalHSWienerIntegral e T hΦτ_prog hΦτ_hs hΦτ_ae hΦτ_int
    refine hJ'.of_ae_eq hJ_sup hJ0 fun t ht ↦ ?_
    let grid : ℕ → ℕ → ℝ≥0 := fun k i ↦ (i : ℝ≥0) / ((2 ^ k : ℕ) : ℝ≥0) * T
    have hgrid0 (k : ℕ) : grid k 0 = 0 := by simp [grid]
    have hgridN (k : ℕ) : grid k (2 ^ k) = T := by
      simp [grid]
    have hgrid_mono (k : ℕ) : StrictMonoOn (grid k) (Iic (2 ^ k)) := by
      intro i _ j _ hij
      dsimp only [grid]
      refine mul_lt_mul_of_pos_right ?_ hTpos
      exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (Nat.cast_lt.mpr hij)
    let idx : ℕ → Ω → ℕ := fun k ω ↦
      (Finset.filter (fun j ↦ τ ω ≤ grid k j) (Finset.Iic (2 ^ k))).min'
        ⟨2 ^ k, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, (hgridN k).symm ▸ hτ_le ω⟩⟩
    let τk : ℕ → Ω → ℝ≥0 := fun k ω ↦ grid k (idx k ω)
    have hτ_le_τk (k : ℕ) (ω : Ω) : τ ω ≤ τk k ω :=
      (Finset.mem_filter.mp (Finset.min'_mem
        (Finset.filter (fun j ↦ τ ω ≤ grid k j) (Finset.Iic (2 ^ k))) _)).2
    have hτk_leT (k : ℕ) (ω : Ω) : τk k ω ≤ T := by
      have hle : idx k ω ≤ 2 ^ k := Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
      exact (hgridN k) ▸ (hgrid_mono k).monotoneOn (mem_Iic.mpr hle) (mem_Iic.mpr le_rfl) hle
    have hτk_upper (k : ℕ) (ω : Ω) : τk k ω ≤ τ ω + T / ((2 ^ k : ℕ) : ℝ≥0) := by
      by_cases h0 : idx k ω = 0
      · simp [τk, h0, hgrid0]
      · have hpos : 0 < idx k ω := Nat.pos_of_ne_zero h0
        have hlt_τ : grid k (idx k ω - 1) < τ ω := by
          by_contra hge; push Not at hge
          have hmem : idx k ω - 1 ∈ Finset.filter (fun j ↦ τ ω ≤ grid k j) (Finset.Iic (2 ^ k)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr
              ((Nat.sub_le _ _).trans (Finset.mem_Iic.mp
                (Finset.mem_filter.mp (Finset.min'_mem _ _)).1)), hge⟩
          have hle : idx k ω ≤ idx k ω - 1 := Finset.min'_le _ _ hmem
          omega
        have hstep : grid k (idx k ω) = grid k (idx k ω - 1) + T / ((2 ^ k : ℕ) : ℝ≥0) := by
          have hcast : (idx k ω : ℝ≥0) = ((idx k ω - 1 : ℕ) : ℝ≥0) + 1 := by
            exact_mod_cast (Nat.sub_add_cancel hpos).symm
          dsimp only [grid]
          rw [hcast, add_div, add_mul, one_div_mul_eq_div]
        change grid k (idx k ω) ≤ _
        rw [hstep]
        exact add_le_add hlt_τ.le le_rfl
    have hτk_lim (ω : Ω) : Tendsto (fun k ↦ τk k ω) atTop (𝓝 (τ ω)) := by
      rw [← NNReal.tendsto_coe]
      have hzero : Tendsto (fun k : ℕ ↦ (τ ω : ℝ) + (T : ℝ) / ((2 : ℝ) ^ k))
          atTop (𝓝 (τ ω : ℝ)) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (T : ℝ))).div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun k ↦ NNReal.coe_le_coe.mpr (hτ_le_τk k ω))
        (fun k ↦ by simpa [NNReal.coe_add, NNReal.coe_div] using
          NNReal.coe_le_coe.mpr (hτk_upper k ω))
    have hτk_stop (k : ℕ) (i : ℕ) (hi : i ≤ 2 ^ k) :
        MeasurableSet[ℱ (grid k i)] {ω | τk k ω ≤ grid k i} := by
      have heq : {ω | τk k ω ≤ grid k i} = {ω | τ ω ≤ grid k i} := by
        ext ω
        simp only [mem_ofPred_eq]
        constructor
        · exact (hτ_le_τk k ω).trans
        · intro hle
          have hmem : i ∈ Finset.filter (fun j ↦ τ ω ≤ grid k j) (Finset.Iic (2 ^ k)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hi, hle⟩
          exact (hgrid_mono k).monotoneOn
            (mem_Iic.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1))
            (mem_Iic.mpr hi) (Finset.min'_le _ _ hmem)
      rw [heq]
      exact hτ_stop (grid k i)
        ((hgridN k) ▸ (hgrid_mono k).monotoneOn (mem_Iic.mpr hi) (mem_Iic.mpr le_rfl) hi)
    have hJk_wiener (k : ℕ) :
        IsCylindricalHSWienerIntegral ℱ P β e T
          (fun s ω ↦ if s ≤ τk k ω then Φ s ω else 0)
          (fun s ω ↦ I (min s (τk k ω)) ω) :=
      stopped_grid_wiener hβ hI (hgrid0 k) (hgridN k) (hgrid_mono k)
        (fun ω ↦ ⟨idx k ω, Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1, rfl⟩)
        (hτk_stop k)
    have hlim_J' : Tendsto (fun k ↦ ∫ ω, ‖I (min t (τk k ω)) ω - J' t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      have hiso (k : ℕ) : ∫ ω, ‖I (min t (τk k ω)) ω - J' t ω‖ ^ 2 ∂P =
          ∫ ω, (∫ s in Icc (0 : ℝ) t,
            ((if s.toNNReal ≤ τk k ω then Φ s.toNNReal ω else 0) -
              Φτ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
        ((hJk_wiener k).wSub hβ hJ').integral_norm_sq_eq ht
      simp_rw [hiso]
      have hmeas_k (k : ℕ) : AEStronglyMeasurable
          (fun ω ↦ ∫ s in Icc (0 : ℝ) t,
            ((if s.toNNReal ≤ τk k ω then Φ s.toNNReal ω else 0) -
              Φτ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
        (((isStronglyProgressiveOn_hilbertSchmidtNorm_sq e
          ((hJk_wiener k).wSub hβ hJ').isStronglyProgressiveOn
          (fun r hr ω ↦ ((hJk_wiener k).wSub hβ hJ').isHilbertSchmidt hr ω)
          ).stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)).aestronglyMeasurable
      have hdiff_le (k : ℕ) (s : ℝ≥0) (ω : Ω) :
          ((if s ≤ τk k ω then Φ s ω else 0) - Φτ s ω).hilbertSchmidtNorm ^ 2 ≤
            (Φ s ω).hilbertSchmidtNorm ^ 2 := by
        by_cases h1 : s ≤ τ ω
        · have h2 : s ≤ τk k ω := h1.trans (hτ_le_τk k ω)
          simp [Φτ, h1, h2, sq_nonneg]
        · by_cases h2 : s ≤ τk k ω
          · simp [Φτ, h1, h2]
          · simp [Φτ, h1, h2, sq_nonneg]
      have hdom_k (k : ℕ) : ∀ᵐ ω ∂P,
          ‖∫ s in Icc (0 : ℝ) t,
            ((if s.toNNReal ≤ τk k ω then Φ s.toNNReal ω else 0) -
              Φτ s.toNNReal ω).hilbertSchmidtNorm ^ 2‖ ≤
          ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
        filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq,
          ((hJk_wiener k).wSub hβ hJ').ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω hωk
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
        calc ∫ s in Icc (0 : ℝ) t,
              ((if s.toNNReal ≤ τk k ω then Φ s.toNNReal ω else 0) -
                Φτ s.toNNReal ω).hilbertSchmidtNorm ^ 2
            ≤ ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
              setIntegral_mono_on
                (hωk.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)))
                (hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)))
                measurableSet_Icc fun s _ ↦ hdiff_le k s.toNNReal ω
          _ ≤ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
              setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)))
      have hpt_ω : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ s in Icc (0 : ℝ) t,
          ((if s.toNNReal ≤ τk k ω then Φ s.toNNReal ω else 0) -
            Φτ s.toNNReal ω).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
        filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
        have hdom_s : IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
            (Icc (0 : ℝ) t) := hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
        have hmeas_s (k : ℕ) : AEStronglyMeasurable (fun s : ℝ ↦
            ((if s.toNNReal ≤ τk k ω then Φ s.toNNReal ω else 0) -
              Φτ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (volume.restrict (Icc (0 : ℝ) t)) :=
          (stronglyMeasurable_eval_of_progressive
            (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e
              ((hJk_wiener k).wSub hβ hJ').isStronglyProgressiveOn
              (fun r hr ω' ↦ ((hJk_wiener k).wSub hβ hJ').isHilbertSchmidt hr ω')) ω).mono_measure
            (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)) le_rfl)
        have hpt_s : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) t)),
            Tendsto (fun k ↦ ((if s.toNNReal ≤ τk k ω then Φ s.toNNReal ω else 0) -
              Φτ s.toNNReal ω).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          by_cases hle : s.toNNReal ≤ τ ω
          · refine tendsto_const_nhds.congr fun k ↦ ?_
            simp [Φτ, hle, hle.trans (hτ_le_τk k ω)]
          · have hgt : τ ω < s.toNNReal := lt_of_not_ge hle
            have hev : ∀ᶠ k in atTop, τk k ω < s.toNNReal :=
              (hτk_lim ω).eventually (gt_mem_nhds hgt)
            refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
            simp [Φτ, hle, hk.not_ge]
        simpa using tendsto_integral_of_dominated_convergence
          (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) hmeas_s hdom_s
          (fun k ↦ Eventually.of_forall fun s ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdiff_le k s.toNNReal ω) hpt_s
      simpa using tendsto_integral_of_dominated_convergence
        (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        hmeas_k hI.integrable_integral_hilbertSchmidtNorm_sq hdom_k hpt_ω
    have hlim_J : Tendsto (fun k ↦ ∫ ω, ‖I (min t (τk k ω)) ω - J t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      have hmeas_k (k : ℕ) : AEStronglyMeasurable
          (fun ω ↦ ‖I (min t (τk k ω)) ω - J t ω‖ ^ 2) P :=
        ((((((hJk_wiener k).hasContinuousSupMoment.stronglyAdapted ht).sub
          (hJ_sup.stronglyAdapted ht)).mono (ℱ.le t)).norm).pow 2).aestronglyMeasurable
      have hdom : Integrable (fun ω ↦ 4 * (sSup ((fun r : ℝ≥0 ↦ ‖I r ω‖) '' Iic T)) ^ 2) P :=
        hI.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq.const_mul 4
      have hbd_k (k : ℕ) : ∀ᵐ ω ∂P, ‖‖I (min t (τk k ω)) ω - J t ω‖ ^ 2‖ ≤
          4 * (sSup ((fun r : ℝ≥0 ↦ ‖I r ω‖) '' Iic T)) ^ 2 := by
        filter_upwards with ω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := norm_le_sSup_image_Iic ((min_le_right t (τk k ω)).trans (hτk_leT k ω))
          (hI.hasContinuousSupMoment.continuousOn_path ω)
        have h2 := norm_le_sSup_image_Iic ((min_le_right t (τ ω)).trans (hτ_le ω))
          (hI.hasContinuousSupMoment.continuousOn_path ω)
        have htri : ‖I (min t (τk k ω)) ω - J t ω‖ ≤
            2 * sSup ((fun r : ℝ≥0 ↦ ‖I r ω‖) '' Iic T) :=
          (norm_sub_le _ _).trans (by linarith)
        have hsq := sq_le_sq' (by linarith [norm_nonneg (I (min t (τk k ω)) ω - J t ω),
          sSup_norm_image_Iic_nonneg (T := T) (fun r ↦ I r ω)]) htri
        linarith
      have hpt : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖I (min t (τk k ω)) ω - J t ω‖ ^ 2) atTop (𝓝 0) := by
        filter_upwards with ω
        have hmin_lim : Tendsto (fun k ↦ min t (τk k ω)) atTop (𝓝 (min t (τ ω))) :=
          tendsto_const_nhds.min (hτk_lim ω)
        have hI_lim : Tendsto (fun k ↦ I (min t (τk k ω)) ω) atTop (𝓝 (J t ω)) :=
          ((hI.hasContinuousSupMoment.continuousOn_path ω).continuousWithinAt
            (mem_Iic.mpr ((min_le_right _ _).trans (hτ_le ω)))).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmin_lim
              (Eventually.of_forall fun k ↦ (min_le_right _ _).trans (hτk_leT k ω)))
        simpa using (((hI_lim.sub (tendsto_const_nhds (x := J t ω))).norm).pow 2)
      simpa using tendsto_integral_of_dominated_convergence _ hmeas_k hdom hbd_k hpt
    have hzero_int : ∫ ω, ‖J t ω - J' t ω‖ ^ 2 ∂P = 0 := by
      have hJ_mem := hJ_sup.memLp_eval ht
      have hJ'_mem := hJ'.hasContinuousSupMoment.memLp_eval ht
      have hle_k (k : ℕ) : ∫ ω, ‖J t ω - J' t ω‖ ^ 2 ∂P ≤
          2 * (∫ ω, ‖I (min t (τk k ω)) ω - J t ω‖ ^ 2 ∂P) +
            2 * ∫ ω, ‖I (min t (τk k ω)) ω - J' t ω‖ ^ 2 ∂P := by
        have hJk_mem := (hJk_wiener k).hasContinuousSupMoment.memLp_eval ht
        have h1 := (hJk_mem.sub hJ_mem).norm.integrable_sq
        have h2 := (hJk_mem.sub hJ'_mem).norm.integrable_sq
        have h0 := (hJ_mem.sub hJ'_mem).norm.integrable_sq
        dsimp only [Pi.sub_apply] at h0 h1 h2
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
        refine integral_mono h0 ((h1.const_mul 2).fun_add (h2.const_mul 2)) fun ω ↦ ?_
        have htri : ‖J t ω - J' t ω‖ ≤
            ‖I (min t (τk k ω)) ω - J t ω‖ + ‖I (min t (τk k ω)) ω - J' t ω‖ := by
          have : J t ω - J' t ω =
              -(I (min t (τk k ω)) ω - J t ω) + (I (min t (τk k ω)) ω - J' t ω) := by abel
          rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
        nlinarith [sq_nonneg (‖I (min t (τk k ω)) ω - J t ω‖ - ‖I (min t (τk k ω)) ω - J' t ω‖),
          norm_nonneg (J t ω - J' t ω)]
      have hsum_zero : Tendsto (fun k ↦
          2 * (∫ ω, ‖I (min t (τk k ω)) ω - J t ω‖ ^ 2 ∂P) +
            2 * ∫ ω, ‖I (min t (τk k ω)) ω - J' t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
        simpa using (hlim_J.const_mul 2).add (hlim_J'.const_mul 2)
      exact le_antisymm (ge_of_tendsto hsum_zero (Eventually.of_forall hle_k))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((hJ_sup.memLp_eval ht).sub (hJ'.hasContinuousSupMoment.memLp_eval ht)).norm.integrable_sq
      ).mp hzero_int
    exact hae0.mono fun ω hω ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

end Stopping

end ProbabilityTheory
