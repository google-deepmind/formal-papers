module

public import PaperLib.Probability.BranchingProcess.CrumpModeJagers.Basic

/-!
# Explosion and Non-Explosion Criteria for Crump–Mode–Jagers Processes

Establishes zero–one laws, first-moment non-explosion criteria, hypothesis-sharpness
counterexamples, and generational-cohort explosion criteria for general Crump–Mode–Jagers (CMJ)
branching processes on Ulam–Harris trees `List ℕ` driven by a reproduction point-process law
`Pξ : Measure (Measure ℝ≥0)`.

Under almost surely infinite offspring (`∀ i, ν.occurrenceTime i < ∞`), first-generation subtree
self-similarity upgrades any positive explosion probability to almost-sure explosion (`0–1` law).
In the opposite direction, the Jagers–Komjáthy first-moment criterion proves `IsNonExplosiveCMJ Pξ`
whenever offspring measures are almost surely locally finite, assign zero mass to `{0}`, and have
finite expected mass on `[0, t₀]` for some `t₀ > 0`; concrete Dirac counterexamples show that
dropping either local finiteness or `{0}`-atomlessness breaks non-explosion. Finally, Iyer's
generational-cohort criterion proves positive explosion probability (and `IsExplosiveCMJ Pξ` under
infinite offspring) whenever summable generation horizons `(t i)` and cohort thresholds `(M i)`
have summable cohort-failure probabilities `(1 - Pξ.real {ν | M (i + 1) < ν (Iic (t i))}) ^ M i`,
including the asymptotic divergence regime `(M i / i) * p i → ∞`.

## Main declarations

- `PaperLib.ProbabilityTheory.cmjLaw_cmjExplosionEvent_eq_zero_or_one`,
  `PaperLib.ProbabilityTheory.isExplosiveCMJ_iff_cmjExplosionEvent_pos`,
  `PaperLib.ProbabilityTheory.isExplosiveCMJ_or_isNonExplosiveCMJ`,
  `PaperLib.ProbabilityTheory.isNonExplosiveCMJ_iff_not_isExplosiveCMJ`
- `PaperLib.ProbabilityTheory.isNonExplosiveCMJ_of_lintegral_Iic_lt_top`,
  `PaperLib.ProbabilityTheory.isNonExplosiveCMJ_of_integrable_measureReal_Iic`
- `PaperLib.ProbabilityTheory.isExplosiveCMJ_dirac_top_smul_dirac_one`,
  `PaperLib.ProbabilityTheory.exists_isExplosiveCMJ_of_not_isLocallyFiniteMeasure`,
  `PaperLib.ProbabilityTheory.exists_isExplosiveCMJ_of_atom_zero`
- `PaperLib.ProbabilityTheory.cmjLaw_cmjExplosionEvent_pos_of_summable_pow_sub`,
  `PaperLib.ProbabilityTheory.isExplosiveCMJ_of_summable_pow_sub`,
  `PaperLib.ProbabilityTheory.cmjLaw_cmjExplosionEvent_pos_of_tendsto_div_mul`,
  `PaperLib.ProbabilityTheory.isExplosiveCMJ_of_tendsto_div_mul`

## References

* Oleksii Galganov, Andrii Ilienko, *Explosion and non-explosion in pure birth
  Crump--Mode--Jagers branching processes*, arXiv:2601.06850 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Zero–One Law under Infinite Offspring -/

private lemma map_eval_cmjLaw (Pξ : Measure (Measure ℝ≥0)) [IsProbabilityMeasure Pξ]
    (u : List ℕ) :
    (cmjLaw Pξ).map (fun ω : List ℕ → Measure ℝ≥0 ↦ ω u) = Pξ := by
  rw [cmjLaw_def, Measure.infinitePi_map_eval]

private lemma ae_eval_cmjLaw_of_ae {Pξ : Measure (Measure ℝ≥0)} [IsProbabilityMeasure Pξ]
    {p : Measure ℝ≥0 → Prop} (hp : MeasurableSet {ν : Measure ℝ≥0 | p ν})
    (hae : ∀ᵐ ν ∂Pξ, p ν) (u : List ℕ) :
    ∀ᵐ ω ∂cmjLaw Pξ, p (ω u) := by
  have hae' : ∀ᵐ ν ∂(cmjLaw Pξ).map (fun ω ↦ ω u), p ν := by
    rwa [map_eval_cmjLaw Pξ u]
  exact (ae_map_iff (measurable_pi_apply u).aemeasurable hp).mp hae'

private lemma measurableSet_forall_occurrenceTime_lt_top :
    MeasurableSet {ν : Measure ℝ≥0 | ∀ i : ℕ, ν.occurrenceTime i < ∞} := by
  have heq : {ν : Measure ℝ≥0 | ∀ i : ℕ, ν.occurrenceTime i < ∞} =
      ⋂ i : ℕ, {ν : Measure ℝ≥0 | ν.occurrenceTime i < ∞} := by
    ext ν; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_lt (Measure.measurable_occurrenceTime i) measurable_const

/-- **Zero–one law for CMJ explosion under infinite offspring**: if every individual almost surely
produces infinitely many finite-time offspring (`∀ i : ℕ, ν.occurrenceTime i < ∞` for `Pξ`-a.e.
`ν`), then the explosion probability `cmjLaw Pξ cmjExplosionEvent` is either `0` or `1`. -/
theorem cmjLaw_cmjExplosionEvent_eq_zero_or_one {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ]
    (hfin : ∀ᵐ ν ∂Pξ, ∀ i : ℕ, ν.occurrenceTime i < ∞) :
    cmjLaw Pξ cmjExplosionEvent = 0 ∨ cmjLaw Pξ cmjExplosionEvent = 1 := by
  by_cases hzero : cmjLaw Pξ cmjExplosionEvent = 0
  · exact Or.inl hzero
  · right
    let P := cmjLaw Pξ
    let B : ℕ → Set (List ℕ → Measure ℝ≥0) :=
      fun i ↦ (clusterSubtree i) ⁻¹' cmjExplosionEventᶜ
    have hB_prob : ∀ i : ℕ, P (B i) = 1 - P cmjExplosionEvent := fun i ↦ by
      rw [(measurePreserving_clusterSubtree_cmjLaw Pξ i).measure_preimage
        measurableSet_cmjExplosionEvent.compl.nullMeasurableSet,
        prob_compl_eq_one_sub measurableSet_cmjExplosionEvent]
    have hprod : ∀ n : ℕ, P (⋂ i ∈ Finset.range n, B i) = (1 - P cmjExplosionEvent) ^ n := by
      intro n
      have hind := (iIndepFun_clusterSubtree_cmjLaw Pξ).measure_inter_preimage_eq_mul
        (Finset.range n) (sets := fun _ ↦ cmjExplosionEventᶜ)
        (fun _ _ ↦ measurableSet_cmjExplosionEvent.compl)
      calc P (⋂ i ∈ Finset.range n, B i)
          = ∏ i ∈ Finset.range n, P (B i) := hind
        _ = ∏ _i ∈ Finset.range n, (1 - P cmjExplosionEvent) :=
            Finset.prod_congr rfl fun i _ ↦ hB_prob i
        _ = (1 - P cmjExplosionEvent) ^ n := by simp
    have hlt_one : 1 - P cmjExplosionEvent < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hzero
    have hle_pow : ∀ n : ℕ, P (⋂ i : ℕ, B i) ≤ (1 - P cmjExplosionEvent) ^ n := fun n ↦ by
      rw [← hprod n]
      exact measure_mono fun ω hω ↦ mem_iInter₂.mpr fun i _ ↦ mem_iInter.mp hω i
    have h_inter_zero : P (⋂ i : ℕ, B i) = 0 := by
      refine le_antisymm ?_ zero_le
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt_one) hle_pow
    have hae_child : ∀ᵐ ω ∂P, ∃ i : ℕ, clusterSubtree i ω ∈ cmjExplosionEvent := by
      rw [ae_iff]
      have hset : {ω : List ℕ → Measure ℝ≥0 |
          ¬ ∃ i : ℕ, clusterSubtree i ω ∈ cmjExplosionEvent} = ⋂ i : ℕ, B i := by ext ω; simp [B]
      rwa [hset]
    have hae_root : ∀ᵐ ω ∂P, ∀ i : ℕ, (ω []).occurrenceTime i < ∞ :=
      ae_eval_cmjLaw_of_ae measurableSet_forall_occurrenceTime_lt_top hfin []
    rw [← isExplosiveCMJ_iff, isExplosiveCMJ_iff_ae]
    filter_upwards [hae_root, hae_child] with ω hroot ⟨i, hi⟩
    exact (mem_cmjExplosionEvent_iff ω).mp (mem_cmjExplosionEvent_of_cmjSubtree
      (v := [i]) (by simpa using hroot i) (by rwa [cmjSubtree_singleton]))

/-- Under almost surely infinite offspring, `IsExplosiveCMJ Pξ` holds if and only if
`cmjExplosionEvent` has strictly positive probability under `cmjLaw Pξ`. -/
theorem isExplosiveCMJ_iff_cmjExplosionEvent_pos {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ]
    (hfin : ∀ᵐ ν ∂Pξ, ∀ i : ℕ, ν.occurrenceTime i < ∞) :
    IsExplosiveCMJ Pξ ↔ 0 < cmjLaw Pξ cmjExplosionEvent := by
  rw [isExplosiveCMJ_iff]
  refine ⟨fun h1 ↦ h1 ▸ zero_lt_one, fun hpos ↦ ?_⟩
  exact (cmjLaw_cmjExplosionEvent_eq_zero_or_one hfin).resolve_left hpos.ne'

/-- Dichotomy under almost surely infinite offspring: a CMJ branching law is either explosive or
non-explosive. -/
theorem isExplosiveCMJ_or_isNonExplosiveCMJ {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ]
    (hfin : ∀ᵐ ν ∂Pξ, ∀ i : ℕ, ν.occurrenceTime i < ∞) :
    IsExplosiveCMJ Pξ ∨ IsNonExplosiveCMJ Pξ :=
  (cmjLaw_cmjExplosionEvent_eq_zero_or_one hfin).elim
    (fun h0 ↦ Or.inr ((isNonExplosiveCMJ_iff Pξ).mpr h0))
    (fun h1 ↦ Or.inl ((isExplosiveCMJ_iff Pξ).mpr h1))

/-- Under almost surely infinite offspring, `IsNonExplosiveCMJ Pξ` is equivalent to
`¬ IsExplosiveCMJ Pξ`. -/
theorem isNonExplosiveCMJ_iff_not_isExplosiveCMJ {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ]
    (hfin : ∀ᵐ ν ∂Pξ, ∀ i : ℕ, ν.occurrenceTime i < ∞) :
    IsNonExplosiveCMJ Pξ ↔ ¬ IsExplosiveCMJ Pξ :=
  ⟨not_isExplosiveCMJ_of_isNonExplosiveCMJ,
    fun hnot ↦ (isExplosiveCMJ_or_isNonExplosiveCMJ hfin).resolve_left hnot⟩

/-! ### 2. Jagers–Komjáthy First-Moment Non-Explosion Criterion -/

private lemma isLocallyFiniteMeasure_nnreal_iff (ν : Measure ℝ≥0) :
    IsLocallyFiniteMeasure ν ↔ ∀ n : ℕ, ν (Iic (n : ℝ≥0)) < ∞ := by
  refine ⟨fun _ _ ↦ measure_Iic_lt_top, fun hfin ↦ ⟨fun x ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨Iic (n : ℝ≥0), Iic_mem_nhds hn, hfin n⟩

private lemma measurableSet_isLocallyFiniteMeasure :
    MeasurableSet {ν : Measure ℝ≥0 | IsLocallyFiniteMeasure ν} := by
  have heq : {ν : Measure ℝ≥0 | IsLocallyFiniteMeasure ν} =
      ⋂ n : ℕ, {ν : Measure ℝ≥0 | ν (Iic (n : ℝ≥0)) < ∞} := by
    ext ν; simp [isLocallyFiniteMeasure_nnreal_iff]
  rw [heq]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_lt (Measure.measurable_coe measurableSet_Iic) measurable_const

private lemma exists_pos_lt_lintegral_Iic_lt_one {Pξ : Measure (Measure ℝ≥0)}
    (hzero : ∀ᵐ ν ∂Pξ, ν {0} = 0) {t₀ : ℝ≥0} (ht₀ : 0 < t₀)
    (hmean : ∫⁻ ν, ν (Iic t₀) ∂Pξ < ∞) :
    ∃ s : ℝ≥0, 0 < s ∧ s < t₀ ∧ ∫⁻ ν, ν (Iic s) ∂Pξ < 1 := by
  let sSeq : ℕ → ℝ≥0 := fun k ↦ t₀ / (k + 2 : ℝ≥0)
  have hs_pos : ∀ k : ℕ, 0 < sSeq k := fun k ↦ div_pos ht₀ (by positivity)
  have hs_lt : ∀ k : ℕ, sSeq k < t₀ := fun k ↦
    div_lt_self ht₀ (by exact_mod_cast (show 1 < k + 2 by omega))
  have hs_anti : Antitone sSeq := by
    intro k m hkm
    exact div_le_div_of_nonneg_left t₀.coe_nonneg (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hkm 2)
  have hinter : (⋂ k : ℕ, Iic (sSeq k)) = ({0} : Set ℝ≥0) := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hx0
      have hx_pos : 0 < x := pos_iff_ne_zero.mpr hx0
      obtain ⟨k, hk⟩ := exists_nat_gt (t₀ / x)
      have hle : x ≤ t₀ / (k + 2 : ℝ≥0) := hx k
      have hmul : x * (k + 2 : ℝ≥0) ≤ t₀ := (le_div_iff₀ (by positivity)).mp hle
      have hgt : t₀ < x * (k + 2 : ℝ≥0) := by
        have hk' : t₀ / x < (k + 2 : ℝ≥0) :=
          hk.trans_le (by exact_mod_cast Nat.le_add_right k 2)
        have := (div_lt_iff₀ hx_pos).mp hk'
        simpa [mul_comm] using this
      exact (hmul.trans_lt hgt).false
    · rintro rfl _
      exact zero_le
  have hae_t₀ : ∀ᵐ ν ∂Pξ, ν (Iic t₀) < ∞ :=
    ae_lt_top (Measure.measurable_coe measurableSet_Iic) hmean.ne
  have hae_lim : ∀ᵐ ν ∂Pξ, Tendsto (fun k : ℕ ↦ ν (Iic (sSeq k))) atTop (𝓝 0) := by
    filter_upwards [hae_t₀, hzero] with ν hν_fin hν_zero
    have hs0_fin : ν (Iic (sSeq 0)) ≠ ∞ :=
      ((measure_mono (Iic_subset_Iic.mpr (hs_lt 0).le)).trans_lt hν_fin).ne
    have htend := tendsto_measure_iInter_atTop
      (fun k ↦ measurableSet_Iic.nullMeasurableSet)
      (fun i j hij ↦ Iic_subset_Iic.mpr (hs_anti hij)) ⟨0, hs0_fin⟩
    rwa [hinter, hν_zero] at htend
  have htend_lint : Tendsto (fun k : ℕ ↦ ∫⁻ ν, ν (Iic (sSeq k)) ∂Pξ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence
      (fun ν ↦ ν (Iic t₀))
      (fun _ ↦ Measure.measurable_coe measurableSet_Iic)
      (fun k ↦ Eventually.of_forall fun ν ↦ measure_mono (Iic_subset_Iic.mpr (hs_lt k).le))
      hmean.ne hae_lim
  obtain ⟨k, hk⟩ := (htend_lint.eventually (Iio_mem_nhds zero_lt_one)).exists
  exact ⟨sSeq k, hs_pos k, hs_lt k, hk⟩

private def cmjCountLe (d : ℕ) (s : ℝ≥0) (ω : List ℕ → Measure ℝ≥0) : ℝ≥0∞ :=
  ∑' u : {u : List ℕ // u.length ≤ d}, if clusterBirthTime ω u.val ≤ (s : ℝ≥0∞) then 1 else 0

@[fun_prop] private lemma measurable_cmjCountLe (d : ℕ) (s : ℝ≥0) :
    Measurable (cmjCountLe d s) := by
  refine Measurable.tsum fun u ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (measurable_clusterBirthTime u.val) measurable_const

private lemma cmjCountLe_zero (s : ℝ≥0) (ω : List ℕ → Measure ℝ≥0) :
    cmjCountLe 0 s ω = 1 := by
  let u₀ : {u : List ℕ // u.length ≤ 0} := ⟨[], le_rfl⟩
  rw [cmjCountLe, tsum_eq_single u₀]
  · simp [u₀]
  · rintro ⟨u, hu⟩ hne
    exact False.elim (hne (Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu))))

private lemma tsum_list_depth_eq_nil_add_cmj (d : ℕ) (f : List ℕ → ℝ≥0∞) :
    (∑' w : {w : List ℕ // w.length ≤ d + 1}, f w.val) =
      f [] + ∑' i : ℕ, ∑' u : {u : List ℕ // u.length ≤ d}, f (u.val ++ [i]) := by
  let w₀ : {w : List ℕ // w.length ≤ d + 1} := ⟨[], Nat.zero_le _⟩
  have h1 := (CompleteLattice.summable.tsum_add_tsum_compl (s := ({w₀} : Set _))
    (f := fun w : {w : List ℕ // w.length ≤ d + 1} ↦ f w.val)
    CompleteLattice.summable).symm
  rw [h1]
  congr 1
  · simp [w₀]
  · let e : (ℕ × {u : List ℕ // u.length ≤ d}) ≃ ↑(({w₀} : Set _)ᶜ) :=
      { toFun := fun ⟨i, ⟨u, hu⟩⟩ ↦ ⟨⟨u ++ [i], by simp [hu]⟩, by simp [w₀]⟩
        invFun := fun ⟨⟨w, hw⟩, hne⟩ ↦ match h : w.reverse with
          | [] => absurd (List.reverse_eq_nil_iff.mp h) (by simpa [w₀] using hne)
          | i :: v => (i, ⟨v.reverse, by
              have hl : w.reverse.length ≤ d + 1 := by simpa using hw
              rw [h] at hl; simpa using Nat.le_of_succ_le_succ hl⟩)
        left_inv := fun ⟨i, ⟨u, _⟩⟩ ↦ by
          dsimp only; split
          · rename_i heq; simp at heq
          · rename_i j v heq
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, hv⟩
            ext <;> simp [← hv]
        right_inv := fun ⟨⟨w, _⟩, hne⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; dsimp only; split
          · rename_i heq; exact absurd (List.reverse_eq_nil_iff.mp heq) (by simpa [w₀] using hne)
          · rename_i i v heq
            have hr := congrArg List.reverse heq
            simpa using hr.symm }
    rw [← e.tsum_eq]
    simpa [e] using tsum_prod (f :=
        fun (i : ℕ) (u : {u : List ℕ // u.length ≤ d}) ↦ f (u.val ++ [i]))

private lemma cmjCountLe_succ_le (d : ℕ) (s : ℝ≥0) (ω : List ℕ → Measure ℝ≥0) :
    cmjCountLe (d + 1) s ω ≤ 1 + ∑' i : ℕ,
      (if (ω []).occurrenceTime i ≤ (s : ℝ≥0∞) then 1 else 0) *
        cmjCountLe d s (clusterSubtree i ω) := by
  rw [cmjCountLe, tsum_list_depth_eq_nil_add_cmj d
    (fun w ↦ if clusterBirthTime ω w ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0)]
  simp only [clusterBirthTime_nil, zero_le, ↓reduceIte]
  refine add_le_add le_rfl (tsum_le_tsum fun i ↦ ?_)
  rw [cmjCountLe, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun u ↦ ?_
  by_cases hsum : clusterBirthTime ω (u.val ++ [i]) ≤ (s : ℝ≥0∞)
  · rw [clusterBirthTime_append_singleton] at hsum
    have hi : (ω []).occurrenceTime i ≤ (s : ℝ≥0∞) := le_self_add.trans hsum
    have hu : clusterBirthTime (clusterSubtree i ω) u.val ≤ (s : ℝ≥0∞) := le_add_self.trans hsum
    rw [clusterBirthTime_append_singleton]
    simp [hsum, hi, hu]
  · simp [hsum]

private lemma monotone_cmjCountLe (s : ℝ≥0) (ω : List ℕ → Measure ℝ≥0) :
    Monotone fun d : ℕ ↦ cmjCountLe d s ω := by
  intro d₁ d₂ hd
  let emb : {u : List ℕ // u.length ≤ d₁} → {u : List ℕ // u.length ≤ d₂} :=
    fun ⟨u, hu⟩ ↦ ⟨u, hu.trans hd⟩
  have hemb : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)
  simpa only [cmjCountLe] using
    tsum_comp_le_tsum_of_injective hemb
      (fun u : {u : List ℕ // u.length ≤ d₂} ↦
        if clusterBirthTime ω u.val ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0)

private lemma iSup_cmjCountLe (s : ℝ≥0) (ω : List ℕ → Measure ℝ≥0) :
    (⨆ d : ℕ, cmjCountLe d s ω) = cmjPointMeasure ω (Iic s) := by
  rw [cmjPointMeasure_Iic]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun d ↦ ?_
    simpa only [cmjCountLe] using
      tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun u : List ℕ ↦ if clusterBirthTime ω u ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0)
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    let d := F.sup List.length
    refine le_iSup_of_le d ?_
    rw [cmjCountLe]
    let emb : {u // u ∈ F} ↪ {u : List ℕ // u.length ≤ d} :=
      ⟨fun ⟨u, hu⟩ ↦ ⟨u, Finset.le_sup hu⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    calc ∑ u ∈ F, (if clusterBirthTime ω u ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0)
        = ∑ u ∈ F.attach.map emb,
            (if clusterBirthTime ω u.val ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) := by
          rw [Finset.sum_map, ← F.sum_attach]; rfl
      _ ≤ ∑' u : {u : List ℕ // u.length ≤ d},
            if clusterBirthTime ω u.val ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0 :=
          sum_le_tsum (F.attach.map emb)

private lemma tsum_ite_add_one_le_le (x : ℝ≥0∞) :
    (∑' i : ℕ, if (i + 1 : ℝ≥0∞) ≤ x then (1 : ℝ≥0∞) else 0) ≤ x := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    split_ifs with hN
    · refine (add_le_add ?_ le_rfl).trans hN
      calc ∑ i ∈ Finset.range N, (if (i + 1 : ℝ≥0∞) ≤ x then (1 : ℝ≥0∞) else 0)
          ≤ ∑ _i ∈ Finset.range N, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
        _ = (N : ℝ≥0∞) := by simp
    · simpa using ih

private lemma ae_finite_birthTime_le_of_lintegral_lt_one {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ] {t₀ s : ℝ≥0} (hst₀ : s < t₀)
    (hmean_t₀ : ∫⁻ ν, ν (Iic t₀) ∂Pξ < ∞)
    (hm_lt_one : ∫⁻ ν, ν (Iic s) ∂Pξ < 1) :
    ∀ᵐ ω ∂cmjLaw Pξ, {u : List ℕ | clusterBirthTime ω u ≤ (s : ℝ≥0∞)}.Finite := by
  let P := cmjLaw Pξ
  let m : ℝ≥0∞ := ∫⁻ ν, ν (Iic s) ∂Pξ
  have hm_sub_pos : 1 - m ≠ 0 := (tsub_pos_iff_lt.mpr hm_lt_one).ne'
  have hm_sub_top : 1 - m ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hfixed : 1 + m * (1 - m)⁻¹ = (1 - m)⁻¹ := by
    calc 1 + m * (1 - m)⁻¹
        = (1 - m) * (1 - m)⁻¹ + m * (1 - m)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hm_sub_pos hm_sub_top]
      _ = (1 - m + m) * (1 - m)⁻¹ := (add_mul _ _ _).symm
      _ = (1 - m)⁻¹ := by rw [tsub_add_cancel_of_le hm_lt_one.le, one_mul]
  have hroot_sum_le : (∑' i : ℕ,
      ∫⁻ ω, (if (ω []).occurrenceTime i ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) ∂P) ≤ m := by
    have hmeas_i : ∀ i : ℕ, Measurable fun ν : Measure ℝ≥0 ↦
        if ν.occurrenceTime i ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0 := fun i ↦
      Measurable.ite (measurableSet_le (Measure.measurable_occurrenceTime i) measurable_const)
        measurable_const measurable_const
    have hmap_i : ∀ i : ℕ,
        ∫⁻ ω, (if (ω []).occurrenceTime i ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) ∂P =
          ∫⁻ ν, (if ν.occurrenceTime i ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) ∂Pξ := fun i ↦ by
      rw [← map_eval_cmjLaw Pξ [], lintegral_map (hmeas_i i) (measurable_pi_apply [])]
    simp_rw [hmap_i]
    rw [← lintegral_tsum fun i ↦ (hmeas_i i).aemeasurable]
    have hae_t₀ : ∀ᵐ ν ∂Pξ, ν (Iic t₀) < ∞ :=
      ae_lt_top (Measure.measurable_coe measurableSet_Iic) hmean_t₀.ne
    refine lintegral_mono_ae ?_
    filter_upwards [hae_t₀] with ν hν_fin
    have hcongr : (∑' i : ℕ, if ν.occurrenceTime i ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) =
        ∑' i : ℕ, if (i + 1 : ℝ≥0∞) ≤ ν (Iic s) then (1 : ℝ≥0∞) else 0 := by
      refine tsum_congr fun i ↦ ?_
      simp only [ν.occurrenceTime_le_iff_of_measure_Iic_ne_top i s ⟨t₀, hst₀, hν_fin.ne⟩]
    rw [hcongr]
    exact tsum_ite_add_one_le_le (ν (Iic s))
  have hbound_d : ∀ d : ℕ, ∫⁻ ω, cmjCountLe d s ω ∂P ≤ (1 - m)⁻¹ := by
    intro d
    induction d with
    | zero =>
      simp [cmjCountLe_zero]
    | succ d ih =>
      have hle1 : ∫⁻ ω, cmjCountLe (d + 1) s ω ∂P ≤
          1 + ∑' i : ℕ, ∫⁻ ω,
            ((if (ω []).occurrenceTime i ≤ (s : ℝ≥0∞) then 1 else 0) *
              cmjCountLe d s (clusterSubtree i ω)) ∂P := by
        refine (lintegral_mono (cmjCountLe_succ_le d s)).trans ?_
        have hterm_meas : ∀ i : ℕ, Measurable fun ω : List ℕ → Measure ℝ≥0 ↦
            (if (ω []).occurrenceTime i ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) *
              cmjCountLe d s (clusterSubtree i ω) := fun i ↦ by
          refine Measurable.mul ?_ ((measurable_cmjCountLe d s).comp (measurable_clusterSubtree i))
          exact Measurable.ite
            (measurableSet_le ((Measure.measurable_occurrenceTime i).comp (measurable_pi_apply []))
              measurable_const) measurable_const measurable_const
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
          lintegral_tsum fun i ↦ (hterm_meas i).aemeasurable]
      have hfactor : ∀ i : ℕ,
          ∫⁻ ω, ((if (ω []).occurrenceTime i ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) *
            cmjCountLe d s (clusterSubtree i ω)) ∂P =
            (∫⁻ ω, (if (ω []).occurrenceTime i ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) ∂P) *
              ∫⁻ ω, cmjCountLe d s ω ∂P := by
        intro i
        let φroot : Measure ℝ≥0 → ℝ≥0∞ := fun ν ↦
          if ν.occurrenceTime i ≤ (s : ℝ≥0∞) then 1 else 0
        have hφ : Measurable φroot :=
          Measurable.ite (measurableSet_le (Measure.measurable_occurrenceTime i) measurable_const)
            measurable_const measurable_const
        have hind_i : (φroot ∘ fun ω : List ℕ → Measure ℝ≥0 ↦ ω []) ⟂ᵢ[P]
            (cmjCountLe d s ∘ clusterSubtree i) :=
          (indepFun_root_single_clusterSubtree_cmjLaw Pξ i).comp hφ (measurable_cmjCountLe d s)
        have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
          (hφ.comp (measurable_pi_apply [])).aemeasurable
          ((measurable_cmjCountLe d s).comp (measurable_clusterSubtree i)).aemeasurable hind_i
        have hsub_eq : ∫⁻ ω, cmjCountLe d s (clusterSubtree i ω) ∂P =
            ∫⁻ ω, cmjCountLe d s ω ∂P :=
          (measurePreserving_clusterSubtree_cmjLaw Pξ i).lintegral_comp (measurable_cmjCountLe d s)
        simpa [Function.comp_def, φroot, hsub_eq] using hmul
      calc ∫⁻ ω, cmjCountLe (d + 1) s ω ∂P
          ≤ 1 + ∑' i : ℕ,
              (∫⁻ ω, (if (ω []).occurrenceTime i ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) ∂P) *
                ∫⁻ ω, cmjCountLe d s ω ∂P := by
            simpa only [hfactor] using hle1
        _ = 1 + (∑' i : ℕ,
              ∫⁻ ω, (if (ω []).occurrenceTime i ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) ∂P) *
                ∫⁻ ω, cmjCountLe d s ω ∂P := by
            rw [ENNReal.tsum_mul_right]
        _ ≤ 1 + m * (1 - m)⁻¹ :=
            add_le_add le_rfl (mul_le_mul' hroot_sum_le ih)
        _ = (1 - m)⁻¹ := hfixed
  have hlint_lt_top : ∫⁻ ω, cmjPointMeasure ω (Iic s) ∂P < ∞ := by
    have hsup : ∫⁻ ω, cmjPointMeasure ω (Iic s) ∂P =
        ⨆ d : ℕ, ∫⁻ ω, cmjCountLe d s ω ∂P := by
      simp_rw [← iSup_cmjCountLe s]
      exact lintegral_iSup (fun d ↦ measurable_cmjCountLe d s)
        (fun d₁ d₂ hd ω ↦ monotone_cmjCountLe s ω hd)
    rw [hsup]
    exact (iSup_le hbound_d).trans_lt (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hm_sub_pos))
  have hae_fin : ∀ᵐ ω ∂P, cmjPointMeasure ω (Iic s) < ∞ :=
    ae_lt_top ((Measure.measurable_coe measurableSet_Iic).comp measurable_cmjPointMeasure)
      hlint_lt_top.ne
  filter_upwards [hae_fin] with ω hω
  exact (cmjPointMeasure_Iic_lt_top_iff_finite ω s).mp hω

private lemma exists_ancestral_crossing {ω : List ℕ → Measure ℝ≥0} {T : ℝ≥0} {w : List ℕ}
    (hw : ¬ clusterBirthTime ω w ≤ (T : ℝ≥0∞)) :
    ∃ (u' p : List ℕ) (j : ℕ),
      w = u' ++ (j :: p) ∧
        clusterBirthTime ω p ≤ (T : ℝ≥0∞) ∧
        ¬ clusterBirthTime ω (j :: p) ≤ (T : ℝ≥0∞) := by
  induction w with
  | nil => exact absurd (by simp : clusterBirthTime ω [] ≤ (T : ℝ≥0∞)) hw
  | cons i v ih =>
    by_cases hv : clusterBirthTime ω v ≤ (T : ℝ≥0∞)
    · exact ⟨[], v, i, rfl, hv, hw⟩
    · obtain ⟨u', p, j, rfl, hp, hjp⟩ := ih hv
      exact ⟨i :: u', p, j, rfl, hp, hjp⟩

private lemma finite_birthTime_le_of_step {ω : List ℕ → Measure ℝ≥0} {s : ℝ≥0} (hs : 0 < s)
    (hsub : ∀ v : List ℕ, {u : List ℕ | clusterBirthTime (cmjSubtree v ω) u ≤ (s : ℝ≥0∞)}.Finite)
    (hlf : ∀ u : List ℕ, IsLocallyFiniteMeasure (ω u)) (t : ℝ≥0) :
    {w : List ℕ | clusterBirthTime ω w ≤ (t : ℝ≥0∞)}.Finite := by
  let F : ℕ → Set (List ℕ) := fun k ↦
    {w : List ℕ | clusterBirthTime ω w ≤ (((k + 1 : ℕ) : ℝ≥0) * s : ℝ≥0∞)}
  have hF : ∀ k : ℕ, (F k).Finite := by
    intro k
    induction k with
    | zero =>
      simpa [F] using hsub []
    | succ k ih =>
      let Tk : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) * s
      let M : List ℕ → ℕ := fun p ↦ ⌊(ω p (Iic (Tk + s))).toNNReal⌋₊
      let G : List ℕ → ℕ → Set (List ℕ) := fun p j ↦
        (fun u' : List ℕ ↦ u' ++ (j :: p)) ''
          {u' : List ℕ | clusterBirthTime (cmjSubtree (j :: p) ω) u' ≤ (s : ℝ≥0∞)}
      have hG_fin : ∀ (p : List ℕ) (j : ℕ), (G p j).Finite := fun p j ↦
        (hsub (j :: p)).image _
      have hcover : F (k + 1) ⊆
          F k ∪ ⋃ p ∈ F k, ⋃ j ∈ (Finset.range (M p) : Set ℕ), G p j := by
        intro w hw
        by_cases hwk : w ∈ F k
        · exact Or.inl hwk
        · right
          have hw_le : clusterBirthTime ω w ≤ ((Tk + s : ℝ≥0) : ℝ≥0∞) := by
            have heq : ((((k + 1 + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * (s : ℝ≥0∞)) =
                ((Tk + s : ℝ≥0) : ℝ≥0∞) := by
              simp [Tk, ENNReal.coe_add, ENNReal.coe_mul]; ring
            have hw' : clusterBirthTime ω w ≤
                ((((k + 1 + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * (s : ℝ≥0∞)) := hw
            rwa [heq] at hw'
          obtain ⟨u', p, j, rfl, hp, hjp⟩ := exists_ancestral_crossing hwk
          have hocc_le : (ω p).occurrenceTime j ≤ ((Tk + s : ℝ≥0) : ℝ≥0∞) := by
            have hle1 : (ω p).occurrenceTime j ≤ clusterBirthTime ω (j :: p) := by
              rw [clusterBirthTime_cons]
              exact le_add_self
            exact (hle1.trans (clusterBirthTime_le_of_suffix ω ⟨u', rfl⟩)).trans hw_le
          have hj_lt : j ∈ (Finset.range (M p) : Set ℕ) := by
            have := hlf p
            have hmass : (j + 1 : ℝ≥0∞) ≤ ω p (Iic (Tk + s)) :=
              ((ω p).occurrenceTime_le_iff j (Tk + s)).mp hocc_le
            have hfin_p : ω p (Iic (Tk + s)) ≠ ∞ := (measure_Iic_lt_top (μ := ω p)).ne
            have hnn : ((j + 1 : ℕ) : ℝ≥0) ≤ (ω p (Iic (Tk + s))).toNNReal := by
              rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin_p]
              exact_mod_cast hmass
            have hle_floor : j + 1 ≤ M p := Nat.le_floor hnn
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_succ_le hle_floor))
          have hu'_le : clusterBirthTime (cmjSubtree (j :: p) ω) u' ≤ (s : ℝ≥0∞) := by
            have htk_lt : (Tk : ℝ≥0∞) < clusterBirthTime ω (j :: p) := not_le.mp hjp
            have hadd : (Tk : ℝ≥0∞) + clusterBirthTime (cmjSubtree (j :: p) ω) u' ≤
                (Tk : ℝ≥0∞) + (s : ℝ≥0∞) := by
              calc (Tk : ℝ≥0∞) + clusterBirthTime (cmjSubtree (j :: p) ω) u'
                  ≤ clusterBirthTime ω (j :: p) + clusterBirthTime (cmjSubtree (j :: p) ω) u' :=
                    add_le_add htk_lt.le le_rfl
                _ = clusterBirthTime ω (u' ++ (j :: p)) :=
                    (clusterBirthTime_append ω (j :: p) u').symm
                _ ≤ (Tk : ℝ≥0∞) + (s : ℝ≥0∞) := by simpa [ENNReal.coe_add] using hw_le
            exact (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).mp hadd
          exact mem_iUnion₂.mpr ⟨p, hp, mem_iUnion₂.mpr ⟨j, hj_lt, ⟨u', hu'_le, rfl⟩⟩⟩
      exact (ih.union (ih.biUnion fun p _ ↦
        (Finset.finite_toSet _).biUnion fun j _ ↦ hG_fin p j)).subset hcover
  let k := ⌈(t / s : ℝ≥0)⌉₊
  refine (hF k).subset fun w hw ↦ ?_
  have ht_le : t ≤ ((k + 1 : ℕ) : ℝ≥0) * s := by
    calc t = (t / s) * s := (div_mul_cancel₀ t hs.ne').symm
      _ ≤ (k : ℝ≥0) * s := mul_le_mul_of_nonneg_right (Nat.le_ceil _) s.coe_nonneg
      _ ≤ ((k + 1 : ℕ) : ℝ≥0) * s :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) s.coe_nonneg
  exact hw.trans (ENNReal.coe_le_coe.mpr ht_le)

/-- **Jagers–Komjáthy first-moment non-explosion criterion**: if `Pξ` is concentrated on locally
finite measures on `ℝ≥0` with zero mass at `{0}` and `∫⁻ ν, ν (Iic t₀) ∂Pξ < ∞` for some strictly
positive window `t₀ > 0`, then the CMJ branching process is almost surely non-explosive
(`IsNonExplosiveCMJ Pξ`). -/
theorem isNonExplosiveCMJ_of_lintegral_Iic_lt_top {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ]
    (hlf : ∀ᵐ ν ∂Pξ, IsLocallyFiniteMeasure ν)
    (hzero : ∀ᵐ ν ∂Pξ, ν {0} = 0)
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀)
    (hmean : ∫⁻ ν, ν (Iic t₀) ∂Pξ < ∞) :
    IsNonExplosiveCMJ Pξ := by
  obtain ⟨s, hs_pos, hs_lt, hm_lt_one⟩ := exists_pos_lt_lintegral_Iic_lt_one hzero ht₀ hmean
  have hae_root_fin := ae_finite_birthTime_le_of_lintegral_lt_one hs_lt hmean hm_lt_one
  have hae_sub : ∀ᵐ ω ∂cmjLaw Pξ,
      ∀ v : List ℕ, {u : List ℕ | clusterBirthTime (cmjSubtree v ω) u ≤ (s : ℝ≥0∞)}.Finite := by
    rw [ae_all_iff]; intro v
    have hmeas_set : MeasurableSet
        {ω' : List ℕ → Measure ℝ≥0 | {u : List ℕ | clusterBirthTime ω' u ≤ (s : ℝ≥0∞)}.Finite} := by
      have heq : {ω' : List ℕ → Measure ℝ≥0 |
          {u : List ℕ | clusterBirthTime ω' u ≤ (s : ℝ≥0∞)}.Finite} =
          {ω' : List ℕ → Measure ℝ≥0 | cmjPointMeasure ω' (Iic s) < ∞} :=
        Set.ext fun ω' ↦ (cmjPointMeasure_Iic_lt_top_iff_finite ω' s).symm
      rw [heq]
      exact measurableSet_lt ((Measure.measurable_coe measurableSet_Iic).comp
        measurable_cmjPointMeasure) measurable_const
    have hae_map : ∀ᵐ ω' ∂(cmjLaw Pξ).map (cmjSubtree v),
        {u : List ℕ | clusterBirthTime ω' u ≤ (s : ℝ≥0∞)}.Finite := by
      rwa [(measurePreserving_cmjSubtree Pξ v).map_eq]
    exact (ae_map_iff (measurable_cmjSubtree v).aemeasurable hmeas_set).mp hae_map
  have hae_lf : ∀ᵐ ω ∂cmjLaw Pξ, ∀ u : List ℕ, IsLocallyFiniteMeasure (ω u) :=
    ae_all_iff.mpr fun u ↦ ae_eval_cmjLaw_of_ae measurableSet_isLocallyFiniteMeasure hlf u
  rw [isNonExplosiveCMJ_iff_ae]
  filter_upwards [hae_sub, hae_lf] with ω hsub hlf_ω
  exact (cmjExplosionTime_eq_top_iff_forall_finite_birthTime_le ω).mpr
    (finite_birthTime_le_of_step hs_pos hsub hlf_ω)

/-- Bochner-integrability corollary of `isNonExplosiveCMJ_of_lintegral_Iic_lt_top`: if `Pξ` is
concentrated on locally finite `{0}`-atomless measures and `ν ↦ ν.real (Iic t₀)` is `Pξ`-integrable
for some `t₀ > 0`, then `IsNonExplosiveCMJ Pξ`. -/
theorem isNonExplosiveCMJ_of_integrable_measureReal_Iic {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ]
    (hlf : ∀ᵐ ν ∂Pξ, IsLocallyFiniteMeasure ν)
    (hzero : ∀ᵐ ν ∂Pξ, ν {0} = 0)
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀)
    (hint : Integrable (fun ν : Measure ℝ≥0 ↦ ν.real (Iic t₀)) Pξ) :
    IsNonExplosiveCMJ Pξ := by
  refine isNonExplosiveCMJ_of_lintegral_Iic_lt_top hlf hzero ht₀ ?_
  have hae_eq : (fun ν : Measure ℝ≥0 ↦ ν (Iic t₀)) =ᵐ[Pξ]
      fun ν : Measure ℝ≥0 ↦ ENNReal.ofReal (ν.real (Iic t₀)) := by
    exact hlf.mono fun ν hν ↦ (ENNReal.ofReal_toReal (measure_Iic_lt_top (μ := ν)).ne).symm
  rw [lintegral_congr_ae hae_eq]
  exact (lintegral_mono fun ν ↦ by simp [Real.eNorm_eq_ofReal measureReal_nonneg]).trans_lt hint.2

/-! ### 3. Hypothesis-Sharpness Counterexamples for Jagers–Komjáthy -/

/-- Deterministic reproduction law `Measure.dirac ((∞ : ℝ≥0∞) • Measure.dirac 1)` placing infinite
mass at `1 : ℝ≥0` generates an explosive CMJ process (infinitely many births at time `1`). -/
theorem isExplosiveCMJ_dirac_top_smul_dirac_one :
    IsExplosiveCMJ (Measure.dirac ((∞ : ℝ≥0∞) • Measure.dirac 1)) := by
  let ν₀ : Measure ℝ≥0 := (∞ : ℝ≥0∞) • Measure.dirac 1
  have hmeas : MeasurableSet {ν : Measure ℝ≥0 | ν (Iic (1 : ℝ≥0)) = ∞} :=
    measurableSet_eq_fun (Measure.measurable_coe measurableSet_Iic) measurable_const
  have hae_root := ae_eval_cmjLaw_of_ae hmeas
    ((ae_dirac_iff (a := ν₀) hmeas).mpr (by simp [ν₀])) []
  exact (isExplosiveCMJ_iff_ae _).mpr (hae_root.mono fun ω hω ↦
    (cmjExplosionTime_lt_top_iff_exists_Iic_eq_top ω).mpr
      ⟨1, cmjPointMeasure_Iic_eq_top_of_root_Iic_eq_top hω⟩)

/-- **Sharpness of local finiteness in Jagers–Komjáthy**: there exists a reproduction probability
law `Pξ` satisfying `ν {0} = 0` almost surely and `∫⁻ ν, ν (Iic t₀) ∂Pξ < ∞` for some `t₀ > 0`, yet
generating an explosive CMJ process (`IsExplosiveCMJ Pξ`). -/
theorem exists_isExplosiveCMJ_of_not_isLocallyFiniteMeasure :
    ∃ Pξ : Measure (Measure ℝ≥0),
      IsProbabilityMeasure Pξ ∧
        (∀ᵐ ν ∂Pξ, ν {0} = 0) ∧
        (∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∫⁻ ν, ν (Iic t₀) ∂Pξ < ∞) ∧
        IsExplosiveCMJ Pξ := by
  let ν₀ : Measure ℝ≥0 := (∞ : ℝ≥0∞) • Measure.dirac 1
  refine ⟨Measure.dirac ν₀, inferInstance, ?_, ⟨(2 : ℝ≥0)⁻¹, by positivity, ?_⟩,
    isExplosiveCMJ_dirac_top_smul_dirac_one⟩
  · have hmeas : MeasurableSet {ν : Measure ℝ≥0 | ν {0} = 0} :=
      measurableSet_eq_fun (Measure.measurable_coe (measurableSet_singleton 0)) measurable_const
    rw [ae_dirac_iff hmeas]; simp [ν₀]
  · rw [lintegral_dirac' ν₀ (Measure.measurable_coe measurableSet_Iic)]
    have hnot : (1 : ℝ≥0) ∉ Iic (2 : ℝ≥0)⁻¹ := by norm_num
    simp [ν₀, hnot]

/-- **Sharpness of `{0}`-atomlessness in Jagers–Komjáthy**: there exists a reproduction probability
law `Pξ` concentrated on locally finite measures with `∫⁻ ν, ν (Iic t₀) ∂Pξ < ∞` for some `t₀ > 0`,
yet generating an explosive CMJ process (`IsExplosiveCMJ Pξ`). -/
theorem exists_isExplosiveCMJ_of_atom_zero :
    ∃ Pξ : Measure (Measure ℝ≥0),
      IsProbabilityMeasure Pξ ∧
        (∀ᵐ ν ∂Pξ, IsLocallyFiniteMeasure ν) ∧
        (∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∫⁻ ν, ν (Iic t₀) ∂Pξ < ∞) ∧
        IsExplosiveCMJ Pξ := by
  let ν₀ : Measure ℝ≥0 := (2 : ℕ) • Measure.dirac 0
  refine ⟨Measure.dirac ν₀, inferInstance, ?_, ⟨1, zero_lt_one, ?_⟩,
    isExplosiveCMJ_dirac_two_smul_dirac_zero⟩
  · exact (ae_dirac_iff measurableSet_isLocallyFiniteMeasure).mpr
      (inferInstanceAs (IsLocallyFiniteMeasure ν₀))
  · rw [lintegral_dirac' ν₀ (Measure.measurable_coe measurableSet_Iic)]; simp [ν₀]

/-! ### 4. Iyer's Generational-Cohort Explosion Criterion -/

private def iyerMeasGood (t : ℕ → ℝ≥0) (M : ℕ → ℕ) (k : ℕ) : Set (Measure ℝ≥0) :=
  {ν : Measure ℝ≥0 | (M (k + 1) : ℝ≥0∞) < ν (Iic (t k))}

private def iyerRootGood (t : ℕ → ℝ≥0) (M : ℕ → ℕ) (k : ℕ) : Set (List ℕ → Measure ℝ≥0) :=
  (fun ω ↦ ω []) ⁻¹' iyerMeasGood t M k

private lemma measurableSet_iyerMeasGood (t : ℕ → ℝ≥0) (M : ℕ → ℕ) (k : ℕ) :
    MeasurableSet (iyerMeasGood t M k) :=
  measurableSet_lt measurable_const (Measure.measurable_coe measurableSet_Iic)

private lemma measurableSet_iyerRootGood (t : ℕ → ℝ≥0) (M : ℕ → ℕ) (k : ℕ) :
    MeasurableSet (iyerRootGood t M k) :=
  (measurableSet_iyerMeasGood t M k).preimage (measurable_pi_apply [])

private def iyerCohortGood (t : ℕ → ℝ≥0) (M : ℕ → ℕ) :
    ℕ → ℕ → Set (List ℕ → Measure ℝ≥0)
  | _, 0 => univ
  | k, N + 1 =>
    ⋃ m ∈ Finset.range (M k),
      (clusterSubtree m) ⁻¹' (iyerRootGood t M k ∩ iyerCohortGood t M (k + 1) N)

private lemma measurableSet_iyerCohortGood (t : ℕ → ℝ≥0) (M : ℕ → ℕ) :
    ∀ (N k : ℕ), MeasurableSet (iyerCohortGood t M k N)
  | 0, _ => .univ
  | N + 1, k =>
    Finset.measurableSet_biUnion _ fun m _ ↦
      ((measurableSet_iyerRootGood t M k).inter
        (measurableSet_iyerCohortGood t M N (k + 1))).preimage (measurable_clusterSubtree m)

private lemma exists_preimage_clusterSubtree_iyerCohortGood (t : ℕ → ℝ≥0) (M : ℕ → ℕ) (k N : ℕ) :
    ∃ S : Set (ℕ → List ℕ → Measure ℝ≥0), MeasurableSet S ∧
      iyerCohortGood t M k N = (fun ω m ↦ clusterSubtree m ω) ⁻¹' S := by
  cases N with
  | zero => exact ⟨univ, .univ, rfl⟩
  | succ N =>
    refine ⟨⋃ m ∈ Finset.range (M k),
      (fun f : ℕ → List ℕ → Measure ℝ≥0 ↦ f m) ⁻¹'
        (iyerRootGood t M k ∩ iyerCohortGood t M (k + 1) N), ?_, ?_⟩
    · exact Finset.measurableSet_biUnion _ fun m _ ↦
        ((measurableSet_iyerRootGood t M k).inter
          (measurableSet_iyerCohortGood t M N (k + 1))).preimage (measurable_pi_apply m)
    · ext ω; simp [iyerCohortGood]

private lemma antitone_iyerCohortGood (t : ℕ → ℝ≥0) (M : ℕ → ℕ) (k : ℕ) :
    Antitone (iyerCohortGood t M k) := by
  have hsucc : ∀ (N k : ℕ), iyerCohortGood t M k (N + 1) ⊆ iyerCohortGood t M k N := by
    intro N
    induction N with
    | zero => intro _; exact subset_univ _
    | succ N ih =>
      intro k ω hω
      obtain ⟨m, hm, hroot, hcoh⟩ := mem_iUnion₂.mp hω
      exact mem_iUnion₂.mpr ⟨m, hm, hroot, ih (k + 1) hcoh⟩
  exact antitone_nat_of_succ_le fun N ↦ hsucc N k

private lemma one_sub_mul_pow_le {p s : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (m : ℕ) :
    (1 - p * s) ^ m ≤ (1 - s) + s * (1 - p) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hps : 0 ≤ 1 - p * s := by nlinarith
    have hp_pow : (1 - p) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp₁) (sub_le_self 1 hp₀)
    have hdiff : 0 ≤ ((1 - s) + s * (1 - p) ^ (m + 1)) -
        ((1 - s) + s * (1 - p) ^ m) * (1 - p * s) := by
      have hid : ((1 - s) + s * (1 - p) ^ (m + 1)) -
          ((1 - s) + s * (1 - p) ^ m) * (1 - p * s) =
          p * s * (1 - s) * (1 - (1 - p) ^ m) := by rw [pow_succ]; ring
      rw [hid]
      exact mul_nonneg (mul_nonneg (mul_nonneg hp₀ hs₀) (sub_nonneg.mpr hs₁))
        (sub_nonneg.mpr hp_pow)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih hps).trans (sub_nonneg.mp hdiff)

private lemma probReal_le_one_cmj {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) :
    μ.real A ≤ 1 := by
  rw [measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma probReal_compl_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) :
    μ.real Aᶜ = 1 - μ.real A := by
  rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub hA,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

private lemma measureReal_iyerRootGood_inter_preimage {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ] (t : ℕ → ℝ≥0) (M : ℕ → ℕ) (k : ℕ)
    {S : Set (ℕ → List ℕ → Measure ℝ≥0)} (hS : MeasurableSet S) :
    (cmjLaw Pξ).real (iyerRootGood t M k ∩ (fun ω m ↦ clusterSubtree m ω) ⁻¹' S) =
      Pξ.real (iyerMeasGood t M k) *
        (cmjLaw Pξ).real ((fun ω m ↦ clusterSubtree m ω) ⁻¹' S) := by
  have hind := (indepFun_root_clusterSubtree_cmjLaw Pξ).measure_inter_preimage_eq_mul
    (iyerMeasGood t M k) S (measurableSet_iyerMeasGood t M k) hS
  have hroot : (cmjLaw Pξ) (iyerRootGood t M k) = Pξ (iyerMeasGood t M k) := by
    calc (cmjLaw Pξ) (iyerRootGood t M k)
        = ((cmjLaw Pξ).map (fun ω ↦ ω [])) (iyerMeasGood t M k) :=
          (Measure.map_apply (measurable_pi_apply []) (measurableSet_iyerMeasGood t M k)).symm
      _ = Pξ (iyerMeasGood t M k) := by rw [map_eval_cmjLaw]
  rw [measureReal_def, show iyerRootGood t M k = (fun ω ↦ ω []) ⁻¹' iyerMeasGood t M k from rfl,
    hind, ENNReal.toReal_mul]
  change ((cmjLaw Pξ) (iyerRootGood t M k)).toReal * _ = _
  rw [hroot]
  rfl

private lemma one_sub_measureReal_iyerCohortGood_le {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ] (t : ℕ → ℝ≥0) (M : ℕ → ℕ) :
    ∀ (N k : ℕ),
      1 - (cmjLaw Pξ).real (iyerCohortGood t M k N) ≤
        ∑ j ∈ Finset.range N, (1 - Pξ.real (iyerMeasGood t M (k + j))) ^ M (k + j) := by
  let P := cmjLaw Pξ
  let p : ℕ → ℝ := fun i ↦ Pξ.real (iyerMeasGood t M i)
  intro N
  induction N with
  | zero => intro _; simp [iyerCohortGood]
  | succ N ih =>
    intro k
    let Ak := iyerRootGood t M k ∩ iyerCohortGood t M (k + 1) N
    have hAk_meas : MeasurableSet Ak :=
      (measurableSet_iyerRootGood t M k).inter (measurableSet_iyerCohortGood t M N (k + 1))
    obtain ⟨S, hS_meas, hS_eq⟩ := exists_preimage_clusterSubtree_iyerCohortGood t M (k + 1) N
    have hAk_prob : P.real Ak = p k * P.real (iyerCohortGood t M (k + 1) N) := by
      simpa only [Ak, p, hS_eq] using measureReal_iyerRootGood_inter_preimage t M k hS_meas
    have hcompl_set : (iyerCohortGood t M k (N + 1))ᶜ =
        ⋂ m ∈ Finset.range (M k), (clusterSubtree m) ⁻¹' Akᶜ := by ext ω; simp [iyerCohortGood, Ak]
    have hcompl_meas : P (iyerCohortGood t M k (N + 1))ᶜ = (P Akᶜ) ^ M k := by
      rw [hcompl_set, (iIndepFun_clusterSubtree_cmjLaw Pξ).measure_inter_preimage_eq_mul
        (Finset.range (M k)) (sets := fun _ ↦ Akᶜ) (fun _ _ ↦ hAk_meas.compl)]
      calc ∏ m ∈ Finset.range (M k), P ((clusterSubtree m) ⁻¹' Akᶜ)
          = ∏ _m ∈ Finset.range (M k), P Akᶜ := Finset.prod_congr rfl fun m _ ↦
              (measurePreserving_clusterSubtree_cmjLaw Pξ m).measure_preimage
                hAk_meas.compl.nullMeasurableSet
        _ = (P Akᶜ) ^ M k := by simp
    have hcompl_real : 1 - P.real (iyerCohortGood t M k (N + 1)) =
        (1 - p k * P.real (iyerCohortGood t M (k + 1) N)) ^ M k := by
      rw [← probReal_compl_eq P (measurableSet_iyerCohortGood t M (N + 1) k),
        measureReal_def, hcompl_meas, ENNReal.toReal_pow, ← measureReal_def,
        probReal_compl_eq P hAk_meas, hAk_prob]
    have hstep := one_sub_mul_pow_le
      (hp₀ := measureReal_nonneg) (hp₁ := probReal_le_one_cmj Pξ _)
      (hs₀ := measureReal_nonneg) (hs₁ := probReal_le_one_cmj P _) (M k)
      (p := p k) (s := P.real (iyerCohortGood t M (k + 1) N))
    have hstep' : (1 - p k * P.real (iyerCohortGood t M (k + 1) N)) ^ M k ≤
        (1 - P.real (iyerCohortGood t M (k + 1) N)) + (1 - p k) ^ M k :=
      hstep.trans (add_le_add le_rfl (mul_le_of_le_one_left
        (pow_nonneg (sub_nonneg.mpr (probReal_le_one_cmj Pξ _)) _) (probReal_le_one_cmj P _)))
    calc 1 - P.real (iyerCohortGood t M k (N + 1))
        ≤ (1 - P.real (iyerCohortGood t M (k + 1) N)) + (1 - p k) ^ M k := by
          rwa [← hcompl_real] at hstep'
      _ ≤ (∑ j ∈ Finset.range N, (1 - p (k + 1 + j)) ^ M (k + 1 + j)) +
            (1 - p k) ^ M k := add_le_add (ih (k + 1)) le_rfl
      _ = ∑ j ∈ Finset.range (N + 1), (1 - p (k + j)) ^ M (k + j) := by
          rw [Finset.sum_range_succ', add_zero]
          exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by
            rw [show k + 1 + j = k + (j + 1) by omega])

private lemma exists_length_birthTime_le_of_iyerCohortGood {t : ℕ → ℝ≥0} {M : ℕ → ℕ}
    (N : ℕ) {k : ℕ} (hM : ∀ j ≥ k + 1, 1 ≤ M j) {ω : List ℕ → Measure ℝ≥0}
    (hroot : ω ∈ iyerRootGood t M k) (hcoh : ω ∈ iyerCohortGood t M (k + 1) N) :
    ∃ u : List ℕ, u.length = N + 1 ∧
      clusterBirthTime ω u ≤ ((t k + ∑ j ∈ Finset.range N, t (k + 1 + j) : ℝ≥0) : ℝ≥0∞) := by
  induction N generalizing k ω with
  | zero =>
    have h1 : (1 : ℝ≥0∞) ≤ ω [] (Iic (t k)) :=
      (show (1 : ℝ≥0∞) ≤ (M (k + 1) : ℝ≥0∞) by exact_mod_cast hM (k + 1) le_rfl).trans hroot.le
    exact ⟨[0], rfl, by simpa using (ω []).occurrenceTime_le_of_le (n := 0) (by simpa using h1)⟩
  | succ N ih =>
    simp only [iyerCohortGood, mem_iUnion, Finset.mem_range] at hcoh
    obtain ⟨m, hm_lt, hroot_m, hcoh_m⟩ := hcoh
    obtain ⟨u', hu'_len, hu'_bt⟩ := ih (fun j hj ↦ hM j (by omega)) hroot_m hcoh_m
    have hm_occ : (ω []).occurrenceTime m ≤ (t k : ℝ≥0∞) :=
      (ω []).occurrenceTime_le_of_le
        ((show (m + 1 : ℝ≥0∞) ≤ (M (k + 1) : ℝ≥0∞) by exact_mod_cast hm_lt).trans hroot.le)
    refine ⟨u' ++ [m], by simp [hu'_len], ?_⟩
    rw [clusterBirthTime_append_singleton]
    refine (add_le_add hm_occ hu'_bt).trans ?_
    have hsum_eq : t k + (t (k + 1) + ∑ j ∈ Finset.range N, t (k + 1 + 1 + j)) =
        t k + ∑ j ∈ Finset.range (N + 1), t (k + 1 + j) := by
      rw [Finset.sum_range_succ', add_comm (∑ j ∈ Finset.range N, _)]
      exact congrArg (t k + ·) (congrArg (t (k + 1) + ·) (Finset.sum_congr rfl fun j _ ↦ by
        rw [show k + 1 + 1 + j = k + 1 + (j + 1) by omega]))
    exact le_of_eq (by exact_mod_cast hsum_eq)

/-- **Iyer's generational-cohort criterion for positive explosion probability**: if generation time
windows `(t i)_{i : ℕ}` satisfy `Summable (fun i ↦ (t i : ℝ))` and cohort sizes `(M i)_{i : ℕ}`
satisfy `Summable (fun i ↦ (1 - Pξ.real {ν | M (i + 1) < ν (Iic (t i))}) ^ M i)`, then
`0 < cmjLaw Pξ cmjExplosionEvent`. -/
theorem cmjLaw_cmjExplosionEvent_pos_of_summable_pow_sub {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ] {t : ℕ → ℝ≥0} (ht : Summable fun i : ℕ ↦ (t i : ℝ)) {M : ℕ → ℕ}
    (hsum : Summable fun i : ℕ ↦ (1 - Pξ.real {ν | (M (i + 1) : ℝ≥0∞) < ν (Iic (t i))}) ^ M i) :
    0 < cmjLaw Pξ cmjExplosionEvent := by
  let P := cmjLaw Pξ
  let p : ℕ → ℝ := fun i ↦ Pξ.real (iyerMeasGood t M i)
  let q : ℕ → ℝ := fun i ↦ (1 - p i) ^ M i
  have hq_sum : Summable q := hsum
  have hq_nonneg : ∀ i : ℕ, 0 ≤ q i := fun i ↦
    pow_nonneg (sub_nonneg.mpr (probReal_le_one_cmj Pξ _)) _
  obtain ⟨K, hK_lt⟩ := ((tendsto_sum_nat_add q).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have htail_K : ∑' m : ℕ, q (K + m) < 1 / 2 := by
    have heq : (∑' m : ℕ, q (K + m)) = ∑' m : ℕ, q (m + K) :=
      tsum_congr fun m ↦ by rw [add_comm]
    exact heq.trans_lt hK_lt
  have hq_lt_half : ∀ j ≥ K, q j < 1 / 2 := by
    intro j hj
    have hsum_K : Summable fun m : ℕ ↦ q (K + m) :=
      hq_sum.comp_injective (add_right_injective K)
    have hle : q (K + (j - K)) ≤ ∑' m : ℕ, q (K + m) :=
      hsum_K.le_tsum (j - K) fun m _ ↦ hq_nonneg (K + m)
    have hidx : K + (j - K) = j := Nat.add_sub_of_le hj
    rw [hidx] at hle
    exact hle.trans_lt htail_K
  have hpK_pos : 0 < p K := by
    by_contra hpK_le
    have hpK_zero : p K = 0 := le_antisymm (not_lt.mp hpK_le) measureReal_nonneg
    have hqK_one : q K = 1 := by simp [q, hpK_zero]
    linarith [hq_lt_half K le_rfl]
  have hM_pos : ∀ j ≥ K, 1 ≤ M j := by
    intro j hj
    by_contra hMj
    have hMj_zero : M j = 0 := by omega
    have hqj_one : q j = 1 := by simp [q, hMj_zero]
    linarith [hq_lt_half j hj]
  let Esub : Set (List ℕ → Measure ℝ≥0) := ⋂ N : ℕ, iyerCohortGood t M (K + 1) N
  have hEsub_ge : 1 / 2 ≤ P.real Esub := by
    have htend_meas := tendsto_measure_iInter_atTop
      (fun N ↦ (measurableSet_iyerCohortGood t M N (K + 1)).nullMeasurableSet)
      (antitone_iyerCohortGood t M (K + 1)) ⟨0, measure_ne_top P _⟩
    have htend_real : Tendsto (fun N : ℕ ↦ P.real (iyerCohortGood t M (K + 1) N))
        atTop (𝓝 (P.real Esub)) :=
      (ENNReal.tendsto_toReal (measure_ne_top P Esub)).comp htend_meas
    have hsum_K1 : Summable fun j : ℕ ↦ q (K + 1 + j) :=
      hq_sum.comp_injective (add_right_injective (K + 1))
    have htend_lb : Tendsto (fun N : ℕ ↦ 1 - ∑ j ∈ Finset.range N, q (K + 1 + j))
        atTop (𝓝 (1 - ∑' j : ℕ, q (K + 1 + j))) :=
      tendsto_const_nhds.sub hsum_K1.hasSum.tendsto_sum_nat
    have hlim_le : 1 - ∑' j : ℕ, q (K + 1 + j) ≤ P.real Esub :=
      le_of_tendsto_of_tendsto htend_lb htend_real (Eventually.of_forall fun N ↦ by
        linarith [one_sub_measureReal_iyerCohortGood_le (Pξ := Pξ) t M N (K + 1)])
    have htsum_le : ∑' j : ℕ, q (K + 1 + j) ≤ ∑' m : ℕ, q (K + m) := by
      have hsum_K : Summable fun m : ℕ ↦ q (K + m) :=
        hq_sum.comp_injective (add_right_injective K)
      have hsplit := hsum_K.tsum_eq_zero_add
      have hcongr : (∑' b : ℕ, q (K + (b + 1))) = ∑' j : ℕ, q (K + 1 + j) :=
        tsum_congr fun b ↦ by rw [show K + (b + 1) = K + 1 + b by omega]
      linarith [hq_nonneg (K + 0)]
    linarith
  have hgood_pos : 0 < P.real (iyerRootGood t M K ∩ Esub) := by
    choose S hS_meas hS_eq using fun N ↦ exists_preimage_clusterSubtree_iyerCohortGood t M (K + 1) N
    have hEsub_pre : Esub = (fun ω m ↦ clusterSubtree m ω) ⁻¹' (⋂ N : ℕ, S N) := by
      ext ω; simp [Esub, hS_eq]
    have hprod_real : P.real (iyerRootGood t M K ∩ Esub) = p K * P.real Esub := by
      rw [hEsub_pre]
      exact measureReal_iyerRootGood_inter_preimage t M K (MeasurableSet.iInter hS_meas)
    rw [hprod_real]
    exact (show (0 : ℝ) < p K * (1 / 2) by positivity).trans_le
      (mul_le_mul_of_nonneg_left hEsub_ge hpK_pos.le)
  have hsub_explosion : iyerRootGood t M K ∩ Esub ⊆ cmjExplosionEvent := by
    rintro ω ⟨hroot, hsub⟩
    rw [mem_cmjExplosionEvent_iff, cmjExplosionTime_lt_top_iff_exists_infinite_birthTime_le]
    have ht_K : Summable fun m : ℕ ↦ (t (K + m) : ℝ) :=
      ht.comp_injective (add_right_injective K)
    let Tstar : ℝ≥0 := ⟨∑' m : ℕ, (t (K + m) : ℝ), tsum_nonneg fun _ ↦ NNReal.coe_nonneg _⟩
    refine ⟨Tstar, ?_⟩
    have hex : ∀ N : ℕ, ∃ u : List ℕ,
        u.length = N + 1 ∧ clusterBirthTime ω u ≤ (Tstar : ℝ≥0∞) := by
      intro N
      have hcoh_N : ω ∈ iyerCohortGood t M (K + 1) N := mem_iInter.mp hsub N
      obtain ⟨u, hu_len, hu_bt⟩ := exists_length_birthTime_le_of_iyerCohortGood N
        (fun j hj ↦ hM_pos j (by omega)) hroot hcoh_N
      refine ⟨u, hu_len, hu_bt.trans (ENNReal.coe_le_coe.mpr ?_)⟩
      rw [← NNReal.coe_le_coe]
      have hfin_eq : ((t K + ∑ j ∈ Finset.range N, t (K + 1 + j) : ℝ≥0) : ℝ) =
          ∑ m ∈ Finset.range (N + 1), (t (K + m) : ℝ) := by
        push_cast
        rw [Finset.sum_range_succ', add_comm, add_zero]
        exact congrArg (· + (t K : ℝ)) (Finset.sum_congr rfl fun j _ ↦ by
          rw [show K + 1 + j = K + (j + 1) by omega])
      rw [hfin_eq]
      exact ht_K.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ NNReal.coe_nonneg _
    choose u_fn hu_len hu_bt using hex
    have hinj : Function.Injective u_fn := fun m n hmn ↦ by
      have hlen := congrArg List.length hmn
      rw [hu_len m, hu_len n] at hlen; omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨N, rfl⟩; exact hu_bt N
  have hexp_real_pos : 0 < P.real cmjExplosionEvent :=
    hgood_pos.trans_le (measureReal_mono hsub_explosion)
  exact pos_iff_ne_zero.mpr fun h0 ↦ hexp_real_pos.ne' (by simp [P, measureReal_def, h0])

/-- **Iyer's generational-cohort criterion for almost-sure explosion**: under almost surely
infinite offspring (`∀ i, ν.occurrenceTime i < ∞`), if `Summable (fun i ↦ (t i : ℝ))` and
`Summable (fun i ↦ (1 - Pξ.real {ν | M (i + 1) < ν (Iic (t i))}) ^ M i)`, then `IsExplosiveCMJ Pξ`.
-/
theorem isExplosiveCMJ_of_summable_pow_sub {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ]
    (hfin : ∀ᵐ ν ∂Pξ, ∀ i : ℕ, ν.occurrenceTime i < ∞)
    {t : ℕ → ℝ≥0} (ht : Summable fun i : ℕ ↦ (t i : ℝ)) {M : ℕ → ℕ}
    (hsum : Summable fun i : ℕ ↦ (1 - Pξ.real {ν | (M (i + 1) : ℝ≥0∞) < ν (Iic (t i))}) ^ M i) :
    IsExplosiveCMJ Pξ :=
  (isExplosiveCMJ_iff_cmjExplosionEvent_pos hfin).mpr
    (cmjLaw_cmjExplosionEvent_pos_of_summable_pow_sub ht hsum)

/-- Asymptotic-divergence corollary of Iyer's generational-cohort criterion: if
`Summable (fun i ↦ (t i : ℝ))` and
`((M i : ℝ) / (i : ℝ)) * Pξ.real {ν | M (i + 1) < ν (Iic (t i))} → ∞` as `i → ∞`, then
`0 < cmjLaw Pξ cmjExplosionEvent`. -/
theorem cmjLaw_cmjExplosionEvent_pos_of_tendsto_div_mul {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ] {t : ℕ → ℝ≥0} (ht : Summable fun i : ℕ ↦ (t i : ℝ)) {M : ℕ → ℕ}
    (htend : Tendsto (fun i : ℕ ↦
      ((M i : ℝ) / (i : ℝ)) * Pξ.real {ν | (M (i + 1) : ℝ≥0∞) < ν (Iic (t i))}) atTop atTop) :
    0 < cmjLaw Pξ cmjExplosionEvent := by
  refine cmjLaw_cmjExplosionEvent_pos_of_summable_pow_sub (M := M) ht ?_
  let p : ℕ → ℝ := fun i ↦ Pξ.real {ν | (M (i + 1) : ℝ≥0∞) < ν (Iic (t i))}
  have hgeom : Summable fun i : ℕ ↦ (Real.exp (-1)) ^ i :=
    summable_geometric_of_lt_one (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.mpr (by norm_num))
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [htend.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop 1]
    with i hi hi1
  have hp_nonneg : 0 ≤ 1 - p i := sub_nonneg.mpr (probReal_le_one_cmj Pξ _)
  rw [Real.norm_of_nonneg (pow_nonneg hp_nonneg _)]
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
  have hprod_ge : (i : ℝ) ≤ (M i : ℝ) * p i := by
    have hmul := mul_le_mul_of_nonneg_right hi hi_pos.le
    have hsimp : (((M i : ℝ) / (i : ℝ)) * p i) * (i : ℝ) = (M i : ℝ) * p i := by field_simp
    rwa [one_mul, hsimp] at hmul
  calc (1 - p i) ^ M i
      ≤ (Real.exp (-p i)) ^ M i :=
          pow_le_pow_left₀ hp_nonneg (by linarith [Real.add_one_le_exp (-p i)]) (M i)
    _ = Real.exp (-((M i : ℝ) * p i)) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-(i : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hprod_ge)
    _ = (Real.exp (-1)) ^ i := by rw [← Real.exp_natCast_mul]; ring_nf

/-- Under almost surely infinite offspring, if `Summable (fun i ↦ (t i : ℝ))` and
`((M i : ℝ) / (i : ℝ)) * Pξ.real {ν | M (i + 1) < ν (Iic (t i))} → ∞` as `i → ∞`, then
`IsExplosiveCMJ Pξ`. -/
theorem isExplosiveCMJ_of_tendsto_div_mul {Pξ : Measure (Measure ℝ≥0)}
    [IsProbabilityMeasure Pξ]
    (hfin : ∀ᵐ ν ∂Pξ, ∀ i : ℕ, ν.occurrenceTime i < ∞)
    {t : ℕ → ℝ≥0} (ht : Summable fun i : ℕ ↦ (t i : ℝ)) {M : ℕ → ℕ}
    (htend : Tendsto (fun i : ℕ ↦
      ((M i : ℝ) / (i : ℝ)) * Pξ.real {ν | (M (i + 1) : ℝ≥0∞) < ν (Iic (t i))}) atTop atTop) :
    IsExplosiveCMJ Pξ :=
  (isExplosiveCMJ_iff_cmjExplosionEvent_pos hfin).mpr
    (cmjLaw_cmjExplosionEvent_pos_of_tendsto_div_mul ht htend)

end PaperLib.ProbabilityTheory
