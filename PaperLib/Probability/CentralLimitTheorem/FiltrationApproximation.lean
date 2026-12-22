module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference

import Mathlib.Probability.BorelCantelli

/-!
# Filtration Supremum Approximation and Quadratic-Variation Martingale Tightness

This module establishes measure-theoretic approximation lemmas for countable suprema of sub-`σ`-
algebras `⨆ m, G m` together with two martingale-difference-array estimates driven by optional
quadratic variation under standard Lean axioms:

1. **Symmetric-difference approximation on monotone `σ`-algebra suprema**:
   `MeasureTheory.exists_measurableSet_symmDiff_lt_of_iSup` shows that for any monotone sequence
   of sub-`σ`-algebras `(G m)` on a finite measure space, every `(⨆ m, G m)`-measurable set is
   approximated in symmetric-difference measure by a `G m`-measurable set for some finite `m`.
2. **Measurability in `⨆ m, G m` from convergence in probability**:
   `MeasureTheory.aestronglyMeasurable_iSup_of_tendsto_measure` proves that if `Q n` is
   `G n`-strongly measurable and `Q n →^P v`, then `v` is `(⨆ m, G m)`-a.e. strongly measurable.
3. **Finite partition approximation**:
   `MeasureTheory.exists_partition_approx_of_aestronglyMeasurable` produces a finite
   `G m`-measurable partition approximating an `(⨆ m, G m)`-a.e. strongly measurable function `v`
   on `[c_lo, c_hi]` to arbitrary precision `δ₀` off a set of measure `< η`.
4. **Row-length growth and optional quadratic-variation tightness**:
   `ProbabilityTheory.tendsto_atTop_of_optQuadVar_pos` deduces `k n → ∞` from asymptotic jump
   negligibility and `∑_{j < k n} ξ n j ^ 2 →^P v > 0`, and
   `ProbabilityTheory.IsMartingaleDiffArray.measureReal_abs_sum_ge_le_of_quadVar` bounds
   `P₀.real {ω | R ≤ |∑_{j < k n} ξ n j ω|}` in terms of `P₀.real {ω | K₀ < ∑ ξ^2}` and
   `(K₀ + B) / R ^ 2`.

## Main declarations

* `MeasureTheory.exists_measurableSet_symmDiff_lt_of_iSup`
* `MeasureTheory.aestronglyMeasurable_iSup_of_tendsto_measure`
* `MeasureTheory.exists_partition_approx_of_aestronglyMeasurable`
* `ProbabilityTheory.tendsto_atTop_of_optQuadVar_pos`
* `ProbabilityTheory.IsMartingaleDiffArray.measureReal_abs_sum_ge_le_of_quadVar`

## References

* Gabriel Saco, *Fixed-Horizon Self-Normalized Inference for Adaptive Experiments via Martingale
  AIPW/DML with Logged Propensities*, arXiv:2602.15559 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology symmDiff

section PrivateFoldMax

private lemma fold_max_zero_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma fold_max_zero_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j ∈ s, f j ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_le (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma le_fold_max_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hj
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hjt ↦ (ih hjt).trans (le_max_right _ _)

private lemma fold_max_zero_le_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j) : s.fold max (0 : ℝ) f ≤ ∑ j ∈ s, f j :=
  fold_max_zero_le s (Finset.sum_nonneg hf) fun _ hj ↦ Finset.single_le_sum hf hj

private lemma stronglyMeasurable_fold_max_zero {ι Ω₀ : Type*} {m : MeasurableSpace Ω₀}
    (s : Finset ι) {f : ι → Ω₀ → ℝ} (hf : ∀ j ∈ s, StronglyMeasurable[m] (f j)) :
    StronglyMeasurable[m] (fun ω ↦ s.fold max (0 : ℝ) (fun j ↦ f j ω)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [stronglyMeasurable_const]
  | insert a t _ ih =>
    have heq : (fun ω ↦ (insert a t).fold max (0 : ℝ) (fun j ↦ f j ω)) =
        fun ω ↦ max (f a ω) (t.fold max (0 : ℝ) (fun j ↦ f j ω)) := by
      ext ω; exact Finset.fold_insert_idem
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).sup
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end PrivateFoldMax

namespace MeasureTheory

/-- **Symmetric-difference approximation on a monotone filtration supremum**: if `(G m)` is a
monotone sequence of sub-`σ`-algebras on a finite measure space `(Ω₀, P₀)` and `E` is
`(⨆ m, G m)`-measurable, then for every `ε > 0` there exist `m : ℕ` and a `G m`-measurable set `A`
with `P₀.real (E ∆ A) < ε`. -/
theorem exists_measurableSet_symmDiff_lt_of_iSup {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {G : ℕ → MeasurableSpace Ω₀}
    (hG_mono : Monotone G) (hG_le : ∀ m, G m ≤ mΩ₀)
    {E : Set Ω₀} (hE : MeasurableSet[⨆ m, G m] E) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∃ A : Set Ω₀, MeasurableSet[G m] A ∧ P₀.real (E ∆ A) < ε := by
  let 𝒮 : MeasurableSpace Ω₀ :=
    { MeasurableSet' := fun s ↦ MeasurableSet[mΩ₀] s ∧
        ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∃ A : Set Ω₀, MeasurableSet[G m] A ∧ P₀.real (s ∆ A) < δ
      measurableSet_empty := ⟨@MeasurableSet.empty _ mΩ₀, fun δ hδ ↦
        ⟨0, ∅, @MeasurableSet.empty _ (G 0), by simpa using hδ⟩⟩
      measurableSet_compl := fun s hs ↦ ⟨hs.1.compl, fun δ hδ ↦ by
        obtain ⟨m, A, hAm, hlt⟩ := hs.2 δ hδ
        refine ⟨m, Aᶜ, hAm.compl, ?_⟩
        simpa [compl_symmDiff_compl] using hlt⟩
      measurableSet_iUnion := fun f hf ↦ ⟨MeasurableSet.iUnion fun i ↦ (hf i).1, fun δ hδ ↦ by
        have htend : Tendsto (fun N : ℕ ↦ P₀ (⋃ i ∈ Finset.range N, f i)) atTop
            (𝓝 (P₀ (⋃ i, f i))) := by
          have heq : (⋃ i, f i) = ⋃ N : ℕ, ⋃ i ∈ Finset.range N, f i := by
            ext x; simp only [Set.mem_iUnion, Finset.mem_range]; constructor
            · rintro ⟨i, hi⟩; exact ⟨i + 1, i, Nat.lt_succ_self i, hi⟩
            · rintro ⟨_, i, _, hi⟩; exact ⟨i, hi⟩
          rw [heq]
          exact tendsto_measure_iUnion_atTop fun i j hij ↦
            Set.biUnion_subset_biUnion_left (Finset.range_mono hij)
        have htend_real : Tendsto (fun N : ℕ ↦ P₀.real (⋃ i ∈ Finset.range N, f i)) atTop
            (𝓝 (P₀.real (⋃ i, f i))) :=
          (ENNReal.continuousAt_toReal (measure_ne_top P₀ _)).tendsto.comp htend
        have hex : ∃ N : ℕ, P₀.real (⋃ i, f i) - δ / 2 <
            P₀.real (⋃ i ∈ Finset.range N, f i) :=
          eventually_atTop.mp ((tendsto_order.mp htend_real).1
            (P₀.real (⋃ i, f i) - δ / 2) (by linarith)) |>.imp fun _ h ↦ h _ le_rfl
        obtain ⟨N, hN⟩ := hex
        have hstep : ∀ i ∈ Finset.range N, ∃ m : ℕ, ∃ A : Set Ω₀,
            MeasurableSet[G m] A ∧ P₀.real (f i ∆ A) < δ / (2 * ((N : ℝ) + 1)) :=
          fun i _ ↦ (hf i).2 _ (by positivity)
        choose ms As hAs_meas hAs_lt using hstep
        let M : ℕ := (Finset.range N).sup fun i ↦ if hi : i ∈ Finset.range N then ms i hi else 0
        let A : Set Ω₀ := ⋃ i ∈ Finset.range N, if hi : i ∈ Finset.range N then As i hi else ∅
        have hAm : MeasurableSet[G M] A := by
          refine @Finset.measurableSet_biUnion _ _ (G M) _ (Finset.range N) fun i hi ↦ ?_
          simp only [hi, ↓reduceDIte]
          have hle_M : ms i hi ≤ M := le_trans (by simp only [hi, ↓reduceDIte]; exact le_rfl)
            (Finset.le_sup (f := fun i ↦ if hi : i ∈ Finset.range N then ms i hi else 0) hi)
          exact hG_mono hle_M _ (hAs_meas i hi)
        refine ⟨M, A, hAm, ?_⟩
        have hsub : (⋃ i, f i) ∆ A ⊆
            ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i) ∪
              ⋃ i ∈ Finset.range N, (f i ∆ if hi : i ∈ Finset.range N then As i hi else ∅) := by
          intro x hx
          dsimp only [A] at hx
          simp only [Set.mem_symmDiff, Set.mem_iUnion] at hx
          simp only [Set.mem_union, Set.mem_sdiff, Set.mem_iUnion]
          rcases hx with ⟨⟨i, hxi⟩, hxA⟩ | ⟨hxA, hxf⟩
          · by_cases hiN : i ∈ Finset.range N
            · exact Or.inr ⟨i, hiN, Or.inl ⟨hxi, fun hxAi ↦ hxA ⟨i, hiN, hxAi⟩⟩⟩
            · by_cases hxin : ∃ i, ∃ (_ : i ∈ Finset.range N), x ∈ f i
              · obtain ⟨j, hjN, hxj⟩ := hxin
                exact Or.inr ⟨j, hjN, Or.inl ⟨hxj, fun hxAj ↦ hxA ⟨j, hjN, hxAj⟩⟩⟩
              · exact Or.inl ⟨⟨i, hxi⟩, hxin⟩
          · obtain ⟨i, hiN, hxAi⟩ := hxA
            exact Or.inr ⟨i, hiN, Or.inr ⟨hxAi, fun hxi ↦ hxf ⟨i, hxi⟩⟩⟩
        have h_diff_eq : P₀.real ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i) =
            P₀.real (⋃ i, f i) - P₀.real (⋃ i ∈ Finset.range N, f i) :=
          measureReal_sdiff (Set.iUnion₂_subset fun _ _ ↦ Set.subset_iUnion _ _)
            (Finset.measurableSet_biUnion (Finset.range N) fun i _ ↦ (hf i).1)
        have h_tail : P₀.real ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i) < δ / 2 := by
          rw [h_diff_eq]; linarith
        have h_approx : P₀.real (⋃ i ∈ Finset.range N,
            (f i ∆ if hi : i ∈ Finset.range N then As i hi else ∅)) ≤
            ∑ i ∈ Finset.range N,
              P₀.real (f i ∆ if hi : i ∈ Finset.range N then As i hi else ∅) :=
          measureReal_biUnion_finset_le _ _
        have h_sum_lt : ∑ i ∈ Finset.range N,
            P₀.real (f i ∆ if hi : i ∈ Finset.range N then As i hi else ∅) < δ / 2 := by
          calc ∑ i ∈ Finset.range N,
                P₀.real (f i ∆ if hi : i ∈ Finset.range N then As i hi else ∅)
              ≤ ∑ _ ∈ Finset.range N, δ / (2 * ((N : ℝ) + 1)) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                simp only [hi, ↓reduceDIte]; exact (hAs_lt i hi).le
            _ = (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) := by simp
            _ < δ / 2 := by
                have hN_lt : (N : ℝ) / ((N : ℝ) + 1) < 1 := by
                  rw [div_lt_one (by positivity)]; linarith
                calc (N : ℝ) * (δ / (2 * ((N : ℝ) + 1)))
                    = (δ / 2) * ((N : ℝ) / ((N : ℝ) + 1)) := by field_simp
                  _ < (δ / 2) * 1 := mul_lt_mul_of_pos_left hN_lt (half_pos hδ)
                  _ = δ / 2 := mul_one _
        calc P₀.real ((⋃ i, f i) ∆ A)
            ≤ P₀.real (((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i) ∪
                ⋃ i ∈ Finset.range N,
                  (f i ∆ if hi : i ∈ Finset.range N then As i hi else ∅)) :=
              measureReal_mono hsub
          _ ≤ P₀.real ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i) +
                P₀.real (⋃ i ∈ Finset.range N,
                  (f i ∆ if hi : i ∈ Finset.range N then As i hi else ∅)) :=
              measureReal_union_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add h_tail (h_approx.trans_lt h_sum_lt)
          _ = δ := add_halves δ⟩ }
  have hle : (⨆ m, G m) ≤ 𝒮 := iSup_le fun m s hs ↦
    ⟨hG_le m s hs, fun δ hδ ↦ ⟨m, s, hs, by simpa using hδ⟩⟩
  exact (hle E hE).2 ε hε

/-- **Filtration-supremum measurability from convergence in probability**: if each `Q n` is
`G n`-strongly measurable on a probability space `(Ω₀, P₀)` and `Q n →^P v`, then `v` is
`AEStronglyMeasurable[⨆ m, G m] v P₀`. -/
theorem aestronglyMeasurable_iSup_of_tendsto_measure {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G : ℕ → MeasurableSpace Ω₀}
    {Q : ℕ → Ω₀ → ℝ} (hQ_sm : ∀ n, StronglyMeasurable[G n] (Q n)) {v : Ω₀ → ℝ}
    (hQ_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P₀.real {ω | ε ≤ |Q n ω - v ω|}) atTop (𝓝 0)) :
    AEStronglyMeasurable[⨆ m, G m] v P₀ := by
  classical
  have hsub : ∀ r : ℕ, ∃ n : ℕ,
      P₀.real {ω | ((2 : ℝ)⁻¹ ^ r) ≤ |Q n ω - v ω|} < (2 : ℝ)⁻¹ ^ r := fun r ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := by positivity
    exact (eventually_atTop.mp ((hQ_prob _ hpos).eventually (gt_mem_nhds hpos))).imp
      fun _ hn ↦ hn _ le_rfl
  choose ns hns using hsub
  let E : ℕ → Set Ω₀ := fun r ↦ {ω | ((2 : ℝ)⁻¹ ^ r) ≤ |Q (ns r) ω - v ω|}
  have hsum_ne_top : ∑' r : ℕ, P₀ (E r) ≠ ∞ := by
    have hgeom : ∑' r : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ r) ≠ ∞ := by
      rw [ENNReal.tsum_geometric]
      have hne0 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ ≠ 0 := by
        intro h
        have hle : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ := tsub_eq_zero_iff_le.mp h
        have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := by simp [ENNReal.inv_lt_one]
        exact absurd hle (not_le_of_gt hlt)
      exact ENNReal.inv_ne_top.mpr hne0
    refine ne_top_of_le_ne_top hgeom (tsum_le_tsum fun r ↦ ?_)
    have hlt : P₀ (E r) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) := by
      have hr := hns r
      rw [measureReal_def] at hr
      rw [← ENNReal.ofReal_toReal (measure_ne_top P₀ (E r))]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr
    have hq_eq : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) = (2 : ℝ≥0∞)⁻¹ ^ r := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    exact hlt.le.trans_eq hq_eq
  have hae_conv : ∀ᵐ ω ∂P₀, Tendsto (fun r ↦ Q (ns r) ω) atTop (𝓝 (v ω)) := by
    have hae_lim : ∀ᵐ ω ∂P₀, ω ∉ limsup E atTop :=
      ae_iff.mpr (by simpa using measure_limsup_atTop_eq_zero hsum_ne_top)
    filter_upwards [hae_lim] with ω hω
    have hev : ∀ᶠ r in atTop, |Q (ns r) ω - v ω| < (2 : ℝ)⁻¹ ^ r := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
        not_forall, not_exists] at hω
      obtain ⟨N, hN⟩ := hω
      refine eventually_atTop.mpr ⟨N, fun r hr ↦ ?_⟩
      by_contra hle
      exact hN r hr (not_lt.mp hle)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow : Tendsto (fun r : ℕ ↦ ((2 : ℝ)⁻¹) ^ r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    filter_upwards [hev, (tendsto_order.mp hpow).2 ε hε] with r hr hlt
    exact (Real.dist_eq _ _ ▸ hr).trans hlt
  let Gsup : MeasurableSpace Ω₀ := ⨆ m, G m
  let E₀ : Set Ω₀ := {ω | CauchySeq (fun r ↦ Q (ns r) ω)}
  have hE₀_meas : MeasurableSet[Gsup] E₀ := by
    have heq : E₀ = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ a ≥ N, ⋂ b ≥ N,
        {ω | |Q (ns a) ω - Q (ns b) ω| < ((k : ℝ) + 1)⁻¹} := by
      ext ω
      simp only [E₀, Set.mem_ofPred_eq, Metric.cauchySeq_iff, Set.mem_iInter,
        Set.mem_iUnion, Real.dist_eq]
      constructor
      · intro h k
        obtain ⟨N, hN⟩ := h ((k : ℝ) + 1)⁻¹ (by positivity)
        exact ⟨N, fun a ha b hb ↦ hN a ha b hb⟩
      · intro h ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h k
        exact ⟨N, fun a ha b hb ↦ (hN a ha b hb).trans (by simpa [one_div] using hk)⟩
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦ ?_
    have ha_sm : StronglyMeasurable[Gsup] (Q (ns a)) := (hQ_sm (ns a)).mono (le_iSup G (ns a))
    have hb_sm : StronglyMeasurable[Gsup] (Q (ns b)) := (hQ_sm (ns b)).mono (le_iSup G (ns b))
    exact (continuous_abs.comp_stronglyMeasurable (ha_sm.sub hb_sm)).measurable
      measurableSet_Iio
  let f : ℕ → Ω₀ → ℝ := fun r ↦ E₀.indicator (Q (ns r))
  have hf_meas (r : ℕ) : @Measurable Ω₀ ℝ Gsup _ (f r) := by
    have hqr : StronglyMeasurable[Gsup] (Q (ns r)) := (hQ_sm (ns r)).mono (le_iSup G (ns r))
    exact hqr.measurable.indicator hE₀_meas
  let g : Ω₀ → ℝ := E₀.indicator fun ω ↦ limUnder atTop (fun r ↦ Q (ns r) ω)
  have hlim : ∀ ω, Tendsto (fun r ↦ f r ω) atTop (𝓝 (g ω)) := fun ω ↦ by
    by_cases hω : ω ∈ E₀
    · simp only [f, g, Set.indicator_of_mem hω]
      exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hω)
    · simp only [f, g, Set.indicator_of_notMem hω]
      exact tendsto_const_nhds
  have hg_meas : @Measurable Ω₀ ℝ Gsup _ g :=
    measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hlim)
  refine ⟨g, hg_meas.stronglyMeasurable, ?_⟩
  filter_upwards [hae_conv] with ω hω
  have hωE : ω ∈ E₀ := hω.cauchySeq
  simp only [g, Set.indicator_of_mem hωE]
  exact tendsto_nhds_unique hω (tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hωE))

/-- **Finite `G m`-measurable partition approximation**: given `v` which is
`AEStronglyMeasurable[⨆ m, G m] v P₀`, bounds `c_lo < c_hi`, and tolerances `δ₀, η > 0`, there
exist a finite stage `m : ℕ`, grid levels `y : Fin L → ℝ` in `[c_lo, c_hi]`, and a pairwise
disjoint `G m`-measurable partition `A : Fin L → Set Ω₀` such that `{c_lo ≤ v ≤ c_hi} ∩ ⋃ ℓ, A ℓ ∩
{δ₀ < |v - y ℓ|}` has `P₀`-probability `< η`. -/
theorem exists_partition_approx_of_aestronglyMeasurable {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G : ℕ → MeasurableSpace Ω₀} (hG_mono : Monotone G) (hG_le : ∀ m, G m ≤ mΩ₀)
    {v : Ω₀ → ℝ} (hv_sm : AEStronglyMeasurable[⨆ m, G m] v P₀)
    {c_lo c_hi δ₀ η : ℝ} (hc_lh : c_lo < c_hi) (hδ₀ : 0 < δ₀) (hη : 0 < η) :
    ∃ (m L : ℕ) (y : Fin L → ℝ) (A : Fin L → Set Ω₀),
      (∀ ℓ, c_lo ≤ y ℓ ∧ y ℓ ≤ c_hi) ∧
      (∀ ℓ, MeasurableSet[G m] (A ℓ)) ∧
      Pairwise (Disjoint on A) ∧
      (⋃ ℓ, A ℓ = Set.univ) ∧
      P₀.real ({ω | c_lo ≤ v ω ∧ v ω ≤ c_hi} ∩
        ⋃ ℓ, (A ℓ ∩ {ω | δ₀ < |v ω - y ℓ|})) < η := by
  classical
  let L : ℕ := Nat.ceil ((c_hi - c_lo) / δ₀) + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  let step : ℝ := (c_hi - c_lo) / (L : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hc_lh) (by positivity)
  have hstep_lt : step < δ₀ := by
    have hlt : (c_hi - c_lo) / δ₀ < (L : ℝ) := by
      have h1 : (c_hi - c_lo) / δ₀ ≤ (Nat.ceil ((c_hi - c_lo) / δ₀) : ℝ) := Nat.le_ceil _
      dsimp only [L]; push_cast; linarith
    dsimp only [step]; rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ₀] at hlt; linarith
  let y : Fin L → ℝ := fun ℓ ↦ c_lo + ((ℓ.val : ℝ) + 1 / 2) * step
  have hy_mem (ℓ : Fin L) : c_lo ≤ y ℓ ∧ y ℓ ≤ c_hi := by
    refine ⟨?_, ?_⟩
    · dsimp only [y]; nlinarith [hstep_pos]
    · have hℓ : (ℓ.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast ℓ.isLt
      have h1 : ((ℓ.val : ℝ) + 1 / 2) * step ≤ (L : ℝ) * step :=
        mul_le_mul_of_nonneg_right (by linarith) hstep_pos.le
      have hLne : (L : ℝ) ≠ 0 := by positivity
      have hLs : (L : ℝ) * step = c_hi - c_lo := by dsimp only [step]; field_simp
      dsimp only [y]; linarith
  let vtilde : Ω₀ → ℝ := hv_sm.mk v
  have hvtilde_sm : StronglyMeasurable[⨆ m, G m] vtilde := hv_sm.stronglyMeasurable_mk
  have hvtilde_ae : v =ᵐ[P₀] vtilde := hv_sm.ae_eq_mk
  let idx : ℝ → Fin L := fun x ↦
    ⟨min (L - 1) (Nat.floor ((x - c_lo) / step)),
      Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hL_pos Nat.zero_lt_one)⟩
  let E : Fin L → Set Ω₀ := fun ℓ ↦ {ω | idx (vtilde ω) = ℓ}
  have hE_meas (ℓ : Fin L) : MeasurableSet[⨆ m, G m] (E ℓ) := by
    have hidx_meas : Measurable idx := by
      intro s _
      rw [show idx ⁻¹' s = ⋃ ℓ' ∈ s, idx ⁻¹' {ℓ'} by ext x; simp]
      refine MeasurableSet.biUnion s.to_countable fun ℓ' _ ↦ ?_
      have heq : idx ⁻¹' {ℓ'} = (fun x : ℝ ↦ (x - c_lo) / step) ⁻¹'
          {u : ℝ | min (L - 1) (Nat.floor u) = ℓ'.val} := by
        ext x; simp [idx, Fin.ext_iff]
      rw [heq]
      refine MeasurableSet.preimage ?_ (by fun_prop)
      have hm : ∀ k : ℕ, MeasurableSet {u : ℝ | k ≤ min (L - 1) (Nat.floor u)} := fun k ↦ by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hk : k ≤ L - 1
          · have hs : {u : ℝ | k ≤ min (L - 1) (Nat.floor u)} = Set.Ici (k : ℝ) := by
              ext u; simp only [Set.mem_ofPred_eq, le_min_iff, hk, true_and, Set.mem_Ici]
              exact Nat.le_floor_iff' hk0
            rw [hs]; exact measurableSet_Ici
          · have hs : {u : ℝ | k ≤ min (L - 1) (Nat.floor u)} = ∅ := by
              ext u; simp only [Set.mem_ofPred_eq, le_min_iff, Set.mem_empty_iff_false, iff_false]
              exact fun h ↦ hk h.1
            rw [hs]; exact MeasurableSet.empty
      have hdiff : {u : ℝ | min (L - 1) (Nat.floor u) = ℓ'.val} =
          {u : ℝ | ℓ'.val ≤ min (L - 1) (Nat.floor u)} \
            {u : ℝ | ℓ'.val + 1 ≤ min (L - 1) (Nat.floor u)} := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
      rw [hdiff]
      exact (hm ℓ'.val).diff (hm (ℓ'.val + 1))
    exact (hidx_meas.comp hvtilde_sm.measurable) (measurableSet_singleton ℓ)
  have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj)
  have hE_univ : ⋃ ℓ, E ℓ = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨idx (vtilde ω), rfl⟩
  let η' : ℝ := η / (2 * ((L : ℝ) + 1) ^ 2)
  have hη'_pos : 0 < η' := by positivity
  have hstep_approx : ∀ ℓ : Fin L, ∃ m : ℕ, ∃ B : Set Ω₀,
      MeasurableSet[G m] B ∧ P₀.real (E ℓ ∆ B) < η' :=
    fun ℓ ↦ exists_measurableSet_symmDiff_lt_of_iSup hG_mono hG_le (hE_meas ℓ) hη'_pos
  choose ms Bs hBs_meas hBs_lt using hstep_approx
  let M : ℕ := Finset.univ.sup ms
  have hBs_M (ℓ : Fin L) : MeasurableSet[G M] (Bs ℓ) :=
    hG_mono (Finset.le_sup (Finset.mem_univ ℓ)) _ (hBs_meas ℓ)
  let A : Fin L → Set Ω₀ := fun ℓ ↦
    if ℓ.val + 1 < L then Bs ℓ \ ⋃ r : Fin L, if r < ℓ then Bs r else ∅
    else (⋃ r : Fin L, if r < ℓ then Bs r else ∅)ᶜ
  have hA_meas (ℓ : Fin L) : MeasurableSet[G M] (A ℓ) := by
    dsimp only [A]
    have hU : MeasurableSet[G M] (⋃ r : Fin L, if r < ℓ then Bs r else ∅) :=
      MeasurableSet.iUnion fun r ↦ by
        split_ifs
        · exact hBs_M r
        · exact @MeasurableSet.empty _ (G M)
    split_ifs
    · exact (hBs_M ℓ).diff hU
    · exact hU.compl
  have hA_disj : Pairwise (Disjoint on A) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm ((Ne.lt_or_gt hij).resolve_left hlt)).symm
    refine Set.disjoint_left.mpr fun ω hωi hωj ↦ ?_
    have hi_lt : i.val + 1 < L := by have := j.isLt; exact lt_of_le_of_lt hlt this
    have hωBi : ω ∈ Bs i := by
      dsimp only [A] at hωi
      simp only [hi_lt, ↓reduceIte] at hωi
      exact hωi.1
    have hmemU : ω ∈ ⋃ r : Fin L, if r < j then Bs r else ∅ :=
      Set.mem_iUnion.mpr ⟨i, by simpa [hlt] using hωBi⟩
    dsimp only [A] at hωj
    split_ifs at hωj
    · exact hωj.2 hmemU
    · exact hωj hmemU
  have hA_univ : ⋃ ℓ, A ℓ = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hne : ∃ r : Fin L, ω ∈ Bs r
    · let S : Finset (Fin L) := Finset.univ.filter fun r ↦ ω ∈ Bs r
      have hSne : S.Nonempty := by
        obtain ⟨r, hr⟩ := hne
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      let r₀ : Fin L := S.min' hSne
      have hr₀_mem := S.min'_mem hSne
      have hr₀_B : ω ∈ Bs r₀ := (Finset.mem_filter.mp hr₀_mem).2
      have hr₀_min : ∀ r : Fin L, r < r₀ → ω ∉ Bs r := fun r hr hωr ↦ by
        have hle := S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hωr⟩)
        exact (not_le_of_gt hr) hle
      refine ⟨r₀, ?_⟩
      dsimp only [A]
      split_ifs
      · refine ⟨hr₀_B, fun hmem ↦ ?_⟩
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hmem
        split_ifs at hr with hlt
        · exact hr₀_min r hlt hr
        · simp at hr
      · intro hmem
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hmem
        split_ifs at hr with hlt
        · exact hr₀_min r hlt hr
        · simp at hr
    · push Not at hne
      let r_last : Fin L := ⟨L - 1, Nat.sub_lt hL_pos Nat.zero_lt_one⟩
      have hnot : ¬ r_last.val + 1 < L := by dsimp only [r_last]; omega
      refine ⟨r_last, ?_⟩
      dsimp only [A]; simp only [hnot, ↓reduceIte]
      intro hmem
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hmem
      split_ifs at hr
      · exact hne r hr
      · simp at hr
  have hclose {x : ℝ} (hx_lo : c_lo ≤ x) (hx_hi : x ≤ c_hi) : |x - y (idx x)| < δ₀ := by
    have hdiv_nn : 0 ≤ (x - c_lo) / step := div_nonneg (sub_nonneg.mpr hx_lo) hstep_pos.le
    have hLs : (L : ℝ) * step = c_hi - c_lo := by
      dsimp only [step]; have hLne : (L : ℝ) ≠ 0 := by positivity
      field_simp
    have hdiv_le : (x - c_lo) / step ≤ (L : ℝ) := by
      rw [div_le_iff₀ hstep_pos]; linarith
    by_cases htop : Nat.floor ((x - c_lo) / step) ≤ L - 1
    · have hidx_val : (idx x).val = Nat.floor ((x - c_lo) / step) := min_eq_right htop
      have h1 : ((idx x).val : ℝ) ≤ (x - c_lo) / step := by
        rw [hidx_val]; exact Nat.floor_le hdiv_nn
      have h2 : (x - c_lo) / step < ((idx x).val : ℝ) + 1 := by
        rw [hidx_val]; exact Nat.lt_floor_add_one _
      have hlo' : c_lo + ((idx x).val : ℝ) * step ≤ x := by
        have := (le_div_iff₀ hstep_pos).mp h1; linarith
      have hhi' : x < c_lo + (((idx x).val : ℝ) + 1) * step := by
        have := (div_lt_iff₀ hstep_pos).mp h2; linarith
      have habs : |x - y (idx x)| ≤ step / 2 := by
        dsimp only [y]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact habs.trans_lt (by linarith)
    · push Not at htop
      have hfloor_ge : (L : ℝ) ≤ (Nat.floor ((x - c_lo) / step) : ℝ) := by exact_mod_cast htop
      have hfloor_le : (Nat.floor ((x - c_lo) / step) : ℝ) ≤ (x - c_lo) / step :=
        Nat.floor_le hdiv_nn
      have hx_eq : x = c_hi := by
        have h1 : (L : ℝ) ≤ (x - c_lo) / step := hfloor_ge.trans hfloor_le
        have := (le_div_iff₀ hstep_pos).mp h1
        linarith
      have hidx_val : (idx x).val = L - 1 := min_eq_left (Nat.le_of_lt htop)
      have hy_val : y (idx x) = c_hi - step / 2 := by
        dsimp only [y]; rw [hidx_val, Nat.cast_sub hL_pos, Nat.cast_one]; linarith
      rw [hy_val, hx_eq, show c_hi - (c_hi - step / 2) = step / 2 by ring,
        abs_of_pos (half_pos hstep_pos)]
      linarith
  have hbad_sub :
      ({ω | c_lo ≤ v ω ∧ v ω ≤ c_hi} ∩ ⋃ ℓ, (A ℓ ∩ {ω | δ₀ < |v ω - y ℓ|})) ⊆
        {ω | v ω ≠ vtilde ω} ∪ ⋃ ℓ, (A ℓ \ E ℓ) := by
    rintro ω ⟨⟨hlo, hhi⟩, hU⟩
    by_cases heq : v ω = vtilde ω
    · right
      obtain ⟨ℓ, hωA, hωδ⟩ := Set.mem_iUnion.mp hU
      refine Set.mem_iUnion.mpr ⟨ℓ, hωA, fun hωE ↦ ?_⟩
      have hidx_eq : idx (v ω) = ℓ := by simpa only [E, Set.mem_ofPred_eq, heq] using hωE
      have hlt := hclose hlo hhi
      rw [hidx_eq] at hlt
      change δ₀ < |v ω - y ℓ| at hωδ
      linarith
    · exact Or.inl heq
  have hAE_bound : P₀.real (⋃ ℓ, (A ℓ \ E ℓ)) < η := by
    have hdiff_sub (r : Fin L) (hr : r.val + 1 < L) :
        A r \ E r ⊆ E r ∆ Bs r := fun ω ⟨hA, hnE⟩ ↦ by
      have hB : ω ∈ Bs r := by
        dsimp only [A] at hA; simp only [hr, ↓reduceIte] at hA; exact hA.1
      exact Or.inr ⟨hB, hnE⟩
    have hEr_sub (r : Fin L) (hr : r.val + 1 < L) :
        E r \ A r ⊆ (E r ∆ Bs r) ∪ ⋃ s : Fin L, (E s ∆ Bs s) := fun ω ⟨hE, hnA⟩ ↦ by
      dsimp only [A] at hnA; simp only [hr, ↓reduceIte] at hnA
      by_cases hB : ω ∈ Bs r
      · right
        have hmemU : ω ∈ ⋃ s : Fin L, if s < r then Bs s else ∅ := by
          by_contra hnot; exact hnA ⟨hB, hnot⟩
        obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hmemU
        split_ifs at hs with hslt
        · have hnEs : ω ∉ E s := fun hEs ↦
            Set.disjoint_left.mp (hE_disj hslt.ne') hE hEs
          exact Set.mem_iUnion.mpr ⟨s, Or.inr ⟨hs, hnEs⟩⟩
        · simp at hs
      · exact Or.inl (Or.inl ⟨hE, hB⟩)
    have h_last_sub (ℓ : Fin L) (_ : ¬ ℓ.val + 1 < L) :
        A ℓ \ E ℓ ⊆ ⋃ r : Fin L, (if r.val + 1 < L then E r \ A r else ∅) := fun ω ⟨hA, hnE⟩ ↦ by
      have hUω : ω ∈ ⋃ r, E r := by rw [hE_univ]; trivial
      obtain ⟨r, hEr⟩ := Set.mem_iUnion.mp hUω
      have hr_ne : r ≠ ℓ := fun heq ↦ hnE (heq ▸ hEr)
      have hr_lt : r.val + 1 < L := by have := r.isLt; omega
      exact Set.mem_iUnion.mpr ⟨r, by
        simp only [hr_lt, ↓reduceIte]
        refine ⟨hEr, fun hAr ↦ Set.disjoint_left.mp (hA_disj hr_ne) hAr hA⟩⟩
    have h_all_sub :
        ⋃ ℓ, (A ℓ \ E ℓ) ⊆ ⋃ r : Fin L, ((E r ∆ Bs r) ∪
          (if r.val + 1 < L then E r \ A r else ∅)) := by
      intro ω hω
      obtain ⟨ℓ, hℓ⟩ := Set.mem_iUnion.mp hω
      by_cases hlt : ℓ.val + 1 < L
      · exact Set.mem_iUnion.mpr ⟨ℓ, Or.inl (hdiff_sub ℓ hlt hℓ)⟩
      · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (h_last_sub ℓ hlt hℓ)
        split_ifs at hr with hrlt
        · exact Set.mem_iUnion.mpr ⟨r, Or.inr (by simp only [hrlt, ↓reduceIte]; exact hr)⟩
        · simp at hr
    have h_each_lt (r : Fin L) :
        P₀.real ((E r ∆ Bs r) ∪ (if r.val + 1 < L then E r \ A r else ∅)) ≤
          2 * η' + ∑ s : Fin L, P₀.real (E s ∆ Bs s) := by
      refine (measureReal_union_le _ _).trans ?_
      split_ifs with hrlt
      · have h1 : P₀.real (E r ∆ Bs r) < η' := hBs_lt r
        have h2 : P₀.real (E r \ A r) ≤
            P₀.real (E r ∆ Bs r) + P₀.real (⋃ s : Fin L, (E s ∆ Bs s)) :=
          (measureReal_mono (hEr_sub r hrlt)).trans (measureReal_union_le _ _)
        have h3 : P₀.real (⋃ s : Fin L, (E s ∆ Bs s)) ≤
            ∑ s : Fin L, P₀.real (E s ∆ Bs s) :=
          measureReal_iUnion_fintype_le _
        linarith
      · have h1 : P₀.real (E r ∆ Bs r) < η' := hBs_lt r
        have h3 : 0 ≤ ∑ s : Fin L, P₀.real (E s ∆ Bs s) :=
          Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
        rw [measureReal_empty]; linarith
    have hsum_delta : ∑ s : Fin L, P₀.real (E s ∆ Bs s) ≤ (L : ℝ) * η' := by
      calc ∑ s : Fin L, P₀.real (E s ∆ Bs s)
          ≤ ∑ _ : Fin L, η' := Finset.sum_le_sum fun s _ ↦ (hBs_lt s).le
        _ = (L : ℝ) * η' := by simp
    have hU_le : P₀.real (⋃ ℓ, (A ℓ \ E ℓ)) ≤
        (L : ℝ) * (2 * η' + (L : ℝ) * η') := by
      calc P₀.real (⋃ ℓ, (A ℓ \ E ℓ))
          ≤ P₀.real (⋃ r : Fin L, ((E r ∆ Bs r) ∪
              (if r.val + 1 < L then E r \ A r else ∅))) := measureReal_mono h_all_sub
        _ ≤ ∑ r : Fin L, P₀.real ((E r ∆ Bs r) ∪
              (if r.val + 1 < L then E r \ A r else ∅)) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ : Fin L, (2 * η' + ∑ s : Fin L, P₀.real (E s ∆ Bs s)) :=
            Finset.sum_le_sum fun r _ ↦ h_each_lt r
        _ = (L : ℝ) * (2 * η' + ∑ s : Fin L, P₀.real (E s ∆ Bs s)) := by simp [mul_add]
        _ ≤ (L : ℝ) * (2 * η' + (L : ℝ) * η') := by gcongr
    have hL_arith : (L : ℝ) * (2 * η' + (L : ℝ) * η') < η := by
      have hnum : (L : ℝ) * (2 + (L : ℝ)) < 2 * ((L : ℝ) + 1) ^ 2 := by nlinarith
      calc (L : ℝ) * (2 * η' + (L : ℝ) * η')
          = η * (((L : ℝ) * (2 + (L : ℝ))) / (2 * ((L : ℝ) + 1) ^ 2)) := by
            dsimp only [η']; ring
        _ < η * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hnum) hη
        _ = η := mul_one η
    exact hU_le.trans_lt hL_arith
  have hnull_v : P₀.real {ω | v ω ≠ vtilde ω} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp hvtilde_ae
  refine ⟨M, L, y, A, hy_mem, hA_meas, hA_disj, hA_univ, ?_⟩
  exact (measureReal_mono hbad_sub).trans_lt <|
    (measureReal_union_le _ _).trans_lt (by rw [hnull_v, zero_add]; exact hAE_bound)

end MeasureTheory

namespace ProbabilityTheory

/-- **Divergence of row lengths under optional quadratic-variation convergence**: if the row maximum
`max_{j < k n} |ξ n j| →^P 0` and the optional quadratic variation `∑_{j < k n} ξ n j ^ 2 →^P v`
for an `AEStronglyMeasurable`, a.e. positive random variable `v`, then `k n → ∞`. -/
theorem tendsto_atTop_of_optQuadVar_pos {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : ℕ → ℕ → Ω₀ → ℝ} {k : ℕ → ℕ} {v : Ω₀ → ℝ}
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω|})
        atTop (𝓝 0))
    (hv_sm : AEStronglyMeasurable v P₀) (hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω) :
    Tendsto k atTop atTop := by
  let vtilde : Ω₀ → ℝ := hv_sm.mk v
  have hvtilde_meas : Measurable vtilde := hv_sm.stronglyMeasurable_mk.measurable
  have hvtilde_ae : v =ᵐ[P₀] vtilde := hv_sm.ae_eq_mk
  have hae_pos : ∀ᵐ ω ∂P₀, 0 < vtilde ω := by
    filter_upwards [hv_pos, hvtilde_ae] with ω h1 h2; rwa [← h2]
  have hU_eq : {ω | 0 < vtilde ω} = ⋃ m : ℕ, {ω | ((m : ℝ) + 1)⁻¹ ≤ vtilde ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ (exists_nat_one_div_lt h).imp fun m hm ↦ by simpa [one_div] using hm.le,
      fun ⟨m, hm⟩ ↦ lt_of_lt_of_le (by positivity) hm⟩
  have hU_prob : P₀ (⋃ m : ℕ, {ω | ((m : ℝ) + 1)⁻¹ ≤ vtilde ω}) = 1 := by
    rw [← hU_eq]
    have hc : P₀ (vtilde ⁻¹' Set.Ioi (0 : ℝ))ᶜ = 0 := ae_iff.mp hae_pos
    have hadd := measure_add_measure_compl
      (hvtilde_meas (measurableSet_Ioi (a := (0 : ℝ)))) (μ := P₀)
    rw [hc, add_zero, measure_univ] at hadd
    simpa only [Set.preimage, Set.mem_Ioi] using hadd
  have htend_m : Tendsto (fun m : ℕ ↦ P₀.real {ω | ((m : ℝ) + 1)⁻¹ ≤ vtilde ω}) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ P₀ {ω | ((m : ℝ) + 1)⁻¹ ≤ vtilde ω}) atTop
        (𝓝 (P₀ (⋃ m : ℕ, {ω | ((m : ℝ) + 1)⁻¹ ≤ vtilde ω}))) :=
      tendsto_measure_iUnion_atTop fun i j hij ω (hω : ((i : ℝ) + 1)⁻¹ ≤ vtilde ω) ↦
        le_trans (inv_anti₀ (by positivity) (by gcongr)) hω
    rw [hU_prob] at h1
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
  obtain ⟨m₀, hm₀⟩ := ((tendsto_order.mp htend_m).1 (1 / 2) (by norm_num)).exists
  let c₀ : ℝ := ((m₀ : ℝ) + 1)⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  let E_v : Set Ω₀ := {ω | c₀ ≤ vtilde ω}
  have hp_pos : 0 < P₀.real E_v := by linarith
  have hQV_tilde : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - vtilde ω|})
        atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hQV_prob ε hε)
    have hnull : P₀.real {ω | v ω ≠ vtilde ω} = 0 := by
      rw [measureReal_eq_zero_iff]; exact ae_iff.mp hvtilde_ae
    have hsub : {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - vtilde ω|} ⊆
        {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω|} ∪ {ω | v ω ≠ vtilde ω} := by
      intro ω hω
      by_cases heq : v ω = vtilde ω
      · left; simpa only [Set.mem_ofPred_eq, heq] using hω
      · exact Or.inr heq
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  rw [tendsto_atTop_atTop]
  intro K₀
  let ε₁ : ℝ := c₀ / 2
  let ε₂ : ℝ := √(c₀ / (4 * ((K₀ : ℝ) + 1)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((hQV_tilde ε₁ (by positivity)).eventually (gt_mem_nhds (by linarith : P₀.real E_v / 3 > 0)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((hmax_prob ε₂ (by positivity)).eventually (gt_mem_nhds (by linarith : P₀.real E_v / 3 > 0)))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  by_contra hkn
  push Not at hkn
  have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
  have h2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hsub : E_v ⊆
      {ω | ε₁ ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - vtilde ω|} ∪
        {ω | ε₂ ≤ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rcases hnot with ⟨hqv, hmax⟩
    change c₀ ≤ vtilde ω at hω
    have hQ_ge : c₀ / 2 < ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 := by
      have := (abs_lt.mp hqv).1; dsimp only [ε₁] at this; linarith
    have hQ_le : ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 ≤ (k n : ℝ) * ε₂ ^ 2 := by
      calc ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2
          ≤ ∑ _ ∈ Finset.range (k n), ε₂ ^ 2 := Finset.sum_le_sum fun j hj ↦ by
            have hj_le : |ξ n j ω| ≤
                (Finset.range (k n)).fold max (0 : ℝ) (fun r ↦ |ξ n r ω|) :=
              le_fold_max_zero (f := fun r ↦ |ξ n r ω|) hj
            have habs_lt : |ξ n j ω| < ε₂ := hj_le.trans_lt hmax
            simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (ξ n j ω)]) habs_lt.le
        _ = (k n : ℝ) * ε₂ ^ 2 := by simp
    have hsq : ε₂ ^ 2 = c₀ / (4 * ((K₀ : ℝ) + 1)) := Real.sq_sqrt (by positivity)
    have hK_le : (k n : ℝ) * ε₂ ^ 2 ≤ c₀ / 4 := by
      rw [hsq]
      have hk_lt : (k n : ℝ) ≤ (K₀ : ℝ) + 1 := by exact_mod_cast hkn.le.trans (Nat.le_succ K₀)
      calc (k n : ℝ) * (c₀ / (4 * ((K₀ : ℝ) + 1)))
          ≤ ((K₀ : ℝ) + 1) * (c₀ / (4 * ((K₀ : ℝ) + 1))) := by gcongr
        _ = c₀ / 4 := by field_simp
    linarith
  have hle := (measureReal_mono (μ := P₀) hsub).trans (measureReal_union_le _ _)
  linarith

/-- **Optional quadratic-variation Lenglart tail inequality**: for any martingale difference array
`(ξ, ℱ, k)` on `(Ω₀, P₀)` with `E[max_{j < k n} ξ n j ^ 2] ≤ B`, and any `K₀ ≥ 0`, `R > 0`,
`P₀.real {ω | R ≤ |∑ j ∈ Finset.range (k n), ξ n j ω|} ≤ P₀.real {ω | K₀ < ∑ ξ^2} +
(K₀ + B) / R ^ 2`. -/
theorem IsMartingaleDiffArray.measureReal_abs_sum_ge_le_of_quadVar {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : ℕ → ℕ → Ω₀ → ℝ} {ℱ : ℕ → Filtration ℕ mΩ₀} {k : ℕ → ℕ} {B K₀ R : ℝ}
    (hξ : IsMartingaleDiffArray ξ ℱ k (fun _ ↦ P₀))
    (hmax_bdd : ∀ n, ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P₀ ≤ B)
    (hK₀ : 0 ≤ K₀) (hR : 0 < R) (n : ℕ) :
    P₀.real {ω | R ≤ |∑ j ∈ Finset.range (k n), ξ n j ω|} ≤
      P₀.real {ω | K₀ < ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2} + (K₀ + B) / R ^ 2 := by
  classical
  let H₀ : ℕ → ℕ → Ω₀ → ℝ := fun n j ω ↦
    if ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K₀ then 1 else 0
  have hH_sm (m j : ℕ) (hj : j < k m) : StronglyMeasurable[ℱ m j] (H₀ m j) := by
    have hsum_sm : StronglyMeasurable[ℱ m j]
        (fun ω ↦ ∑ r ∈ Finset.range j, ξ m r ω ^ 2) :=
      Finset.stronglyMeasurable_fun_sum _ fun r hr ↦ by
        have hlt : r < j := Finset.mem_range.mp hr
        exact ((hξ.stronglyMeasurable m (hlt.trans hj)).mono
          ((ℱ m).mono (Nat.succ_le_of_lt hlt))).pow 2
    have hset : MeasurableSet[ℱ m j] {ω | ∑ r ∈ Finset.range j, ξ m r ω ^ 2 ≤ K₀} :=
      hsum_sm.measurable measurableSet_Iic
    have hHeq : H₀ m j = {ω | ∑ r ∈ Finset.range j, ξ m r ω ^ 2 ≤ K₀}.indicator (fun _ ↦ 1) := by
      ext ω; dsimp only [H₀]; rw [Set.indicator_apply]; simp only [Set.mem_ofPred_eq]
    rw [hHeq]; exact (@stronglyMeasurable_const _ _ (ℱ m j) _ _).indicator hset
  let ξ' : ℕ → ℕ → Ω₀ → ℝ := fun m j ω ↦ H₀ m j ω * ξ m j ω
  have hξ'_mda : IsMartingaleDiffArray ξ' ℱ k (fun _ ↦ P₀) :=
    hξ.bdd_mul (fun m j hj ↦ hH_sm m j hj) fun m j _ ↦
      ⟨1, fun ω ↦ by dsimp only [H₀]; split_ifs <;> norm_num⟩
  let S' : Ω₀ → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n), ξ' n j ω
  have hS'_mem : MemLp S' 2 P₀ := by
    have hsum : ∀ s : Finset ℕ, (∀ j ∈ s, j < k n) → MemLp (fun ω ↦ ∑ j ∈ s, ξ' n j ω) 2 P₀ := by
      intro s hs
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact MemLp.zero
      | insert a t hat ih =>
        have ha : MemLp (ξ' n a) 2 P₀ := hξ'_mda.memLp n (hs a (Finset.mem_insert_self a t))
        have ht := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
        convert ha.add ht using 1
        ext ω
        exact Finset.sum_insert hat
    exact hsum (Finset.range (k n)) fun _ hj ↦ Finset.mem_range.mp hj
  have hS'_int : Integrable (fun ω ↦ S' ω ^ 2) P₀ := hS'_mem.integrable_sq
  have hpt_sq (ω : Ω₀) :
      ∑ j ∈ Finset.range (k n), ξ' n j ω ^ 2 ≤
        K₀ + (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) := by
    let s : Finset ℕ := (Finset.range (k n)).filter
      fun j ↦ ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K₀
    by_cases hs : s.Nonempty
    · let J : ℕ := s.max' hs
      have hJs : J ∈ s := s.max'_mem hs
      have hJk : J < k n := Finset.mem_range.mp (Finset.mem_filter.mp hJs).1
      have hPJ : ∑ r ∈ Finset.range J, ξ n r ω ^ 2 ≤ K₀ := (Finset.mem_filter.mp hJs).2
      have hsplit : Finset.range (k n) = Finset.range (J + 1) ∪ Finset.Ico (J + 1) (k n) := by
        ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (J + 1)) (Finset.Ico (J + 1) (k n)) :=
        Finset.disjoint_left.mpr fun r h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have htail : ∑ j ∈ Finset.Ico (J + 1) (k n), ξ' n j ω ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lo := (Finset.mem_Ico.mp hj).1
        have hj_hi := (Finset.mem_Ico.mp hj).2
        have hnot : ¬ ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K₀ := fun hPj ↦ by
          have hle := s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_hi, hPj⟩)
          change j ≤ J at hle
          omega
        simp [ξ', H₀, hnot]
      have hpref : ∑ j ∈ Finset.range J, ξ' n j ω ^ 2 ≤ K₀ := by
        calc ∑ j ∈ Finset.range J, ξ' n j ω ^ 2
            ≤ ∑ j ∈ Finset.range J, ξ n j ω ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              dsimp only [ξ', H₀]; split_ifs <;> simp [sq_nonneg]
          _ ≤ K₀ := hPJ
      have hlast : ξ' n J ω ^ 2 ≤
          (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) := by
        have h1 : ξ' n J ω ^ 2 ≤ ξ n J ω ^ 2 := by
          dsimp only [ξ', H₀]; rw [ite_eq_left hPJ, one_mul]
        exact h1.trans (le_fold_max_zero (f := fun r ↦ ξ n r ω ^ 2) (Finset.mem_range.mpr hJk))
      conv_lhs => rw [hsplit, Finset.sum_union hdisj, htail, add_zero, Finset.sum_range_succ]
      exact add_le_add hpref hlast
    · have hzero : ∑ j ∈ Finset.range (k n), ξ' n j ω ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot : ¬ ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K₀ := fun hPj ↦
          hs ⟨j, Finset.mem_filter.mpr ⟨hj, hPj⟩⟩
        simp [ξ', H₀, hnot]
      rw [hzero]
      exact add_nonneg hK₀ (fold_max_zero_nonneg _ _)
  have hmax_int :
      Integrable (fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)) P₀ := by
    have hsm : StronglyMeasurable
        (fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)) :=
      stronglyMeasurable_fold_max_zero (Finset.range (k n)) fun j hj ↦
        (hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)).pow 2
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) P₀ :=
      integrable_finsetSum _ fun j hj ↦ hξ.integrable_sq n (Finset.mem_range.mp hj)
    refine hsum_int.mono' hsm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (fold_max_zero_nonneg _ _)]
    exact fold_max_zero_le_sum _ fun _ _ ↦ sq_nonneg _
  have hS'_sq_le : ∫ ω, S' ω ^ 2 ∂P₀ ≤ K₀ + B := by
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ' n j ω ^ 2) P₀ :=
      integrable_finsetSum _ fun j hj ↦ hξ'_mda.integrable_sq n (Finset.mem_range.mp hj)
    have hrhs_int : ∫ ω, rowPredictableQuadVar ξ' ℱ k (fun _ ↦ P₀) n ω ∂P₀ =
        ∫ ω, ∑ j ∈ Finset.range (k n), ξ' n j ω ^ 2 ∂P₀ := by
      simp_rw [rowPredictableQuadVar_def]
      rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp,
        integral_finsetSum _ fun j hj ↦ hξ'_mda.integrable_sq n (Finset.mem_range.mp hj)]
      exact Finset.sum_congr rfl fun j _ ↦ integral_condExp ((ℱ n).le j)
    calc ∫ ω, S' ω ^ 2 ∂P₀
        = ∫ ω, rowPredictableQuadVar ξ' ℱ k (fun _ ↦ P₀) n ω ∂P₀ :=
          hξ'_mda.integral_sum_sq_eq n
      _ = ∫ ω, ∑ j ∈ Finset.range (k n), ξ' n j ω ^ 2 ∂P₀ := hrhs_int
      _ ≤ ∫ ω, K₀ + (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P₀ :=
          integral_mono hsum_int ((integrable_const K₀).add hmax_int) hpt_sq
      _ = K₀ + ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P₀ := by
          rw [integral_add (integrable_const K₀) hmax_int, integral_const, probReal_univ, one_smul]
      _ ≤ K₀ + B := add_le_add le_rfl (hmax_bdd n)
  have hmarkov : P₀.real {ω | R ^ 2 ≤ S' ω ^ 2} ≤ (K₀ + B) / R ^ 2 := by
    have hmul := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ sq_nonneg (S' ω)) hS'_int
      (R ^ 2)
    rw [le_div_iff₀ (sq_pos_of_pos hR)]
    nlinarith [hmul.trans hS'_sq_le]
  have hsub : {ω | R ≤ |∑ j ∈ Finset.range (k n), ξ n j ω|} ⊆
      {ω | K₀ < ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2} ∪ {ω | R ^ 2 ≤ S' ω ^ 2} := by
    intro ω hω
    by_cases hQ : K₀ < ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2
    · exact Or.inl hQ
    · right
      push Not at hQ
      have hSeq : S' ω = ∑ j ∈ Finset.range (k n), ξ n j ω := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle : ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K₀ :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Finset.mem_range.mp hj).le)
            fun _ _ _ ↦ sq_nonneg _).trans hQ
        simp [ξ', H₀, hle]
      change R ^ 2 ≤ S' ω ^ 2
      rw [hSeq]
      calc R ^ 2 ≤ |∑ j ∈ Finset.range (k n), ξ n j ω| ^ 2 := pow_le_pow_left₀ hR.le hω 2
        _ = (∑ j ∈ Finset.range (k n), ξ n j ω) ^ 2 := sq_abs _
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hmarkov))

end ProbabilityTheory

end
