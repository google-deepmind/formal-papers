module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Topology.Sym.Basic

import PaperLib.Topology.Constructions.Sym.Basic
import PaperLib.Topology.Constructions.Sym.Incidence
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Separation, Compactness, Countability, Connectedness, and Metrizability of Symmetric Powers

For a topological space `α` and degree `n : ℕ`, this module establishes the preservation and
positive-degree reflection of classical point-set invariants on the `n`-th symmetric power
`Sym α n`, together with the symmetric bottleneck pseudometric and metric structures on `Sym α n`
when `α` carries a pseudometric or metric.

1. **Separation axioms**: preservation in all degrees `n : ℕ` and sharp positive-degree
   equivalences `Sym α (n + 1) ↔ α` for discreteness, `T₀` (via specialization-minimal
   multiplicity discrepancy and `PaperLib.Sym.hitCount` lower semicontinuity), `T₁`, `T₂`
   (complementing `Sym.instT2Space`), regularity (without `T₀`), and `T₃`.
2. **Compactness, local compactness, countability, separability, and connectedness**:
   positive-degree equivalence for compactness (complementing `Sym.instCompactSpace`), scoped
   instances (under `open scoped PaperLib.Sym`) and positive-degree equivalences without
   separation hypotheses for weak local compactness, local compactness, first-countability,
   second-countability, separability, preconnectedness, and connectedness, together with
   degree-`0` connectedness/path-connectedness and preservation of path-connectedness and local
   path-connectedness.
3. **Symmetric bottleneck distance and metrizability**: the optimal permutation-matching
   `ℓ^∞` distance `PaperLib.Sym.bottleneckDist` on `Sym α n`, its pseudometric/metric laws and
   open-ball identity `ofFn '' Metric.ball f r = {t | bottleneckDist (ofFn f) t < r}`, the
   topology-aligned constructors `PaperLib.Sym.pseudoMetricSpace` and `PaperLib.Sym.metricSpace`,
   and preservation and positive-degree reflection of `PseudoMetrizableSpace` and
   `MetrizableSpace`.
4. **Non-vacuity and strict-separation witnesses**: Sierpiński space `Prop` witnessing
   `T0Space (Sym Prop 2)` with `¬ T1Space (Sym Prop 2)`, and an explicit calculation of
   `PaperLib.Sym.bottleneckDist` on `Sym ℤ 2`.

## Main declarations

- `PaperLib.Sym.instDiscreteTopology`, `PaperLib.Sym.discreteTopology_succ_iff`,
  `PaperLib.Sym.instT0Space`, `PaperLib.Sym.t0Space_succ_iff`, `PaperLib.Sym.instT1Space`,
  `PaperLib.Sym.t1Space_succ_iff`, `PaperLib.Sym.t2Space_succ_iff`,
  `PaperLib.Sym.instRegularSpace`, `PaperLib.Sym.regularSpace_succ_iff`,
  `PaperLib.Sym.instT3Space`, `PaperLib.Sym.t3Space_succ_iff`: separation axioms on `Sym α n` and
  positive-degree equivalences.
- `PaperLib.Sym.compactSpace_succ_iff`, `PaperLib.Sym.instWeaklyLocallyCompactSpace`,
  `PaperLib.Sym.weaklyLocallyCompactSpace_succ_iff`, `PaperLib.Sym.instLocallyCompactSpace`,
  `PaperLib.Sym.locallyCompactSpace_succ_iff`: compactness and local compactness preservation and
  positive-degree reflection without separation hypotheses.
- `PaperLib.Sym.instFirstCountableTopology`, `PaperLib.Sym.firstCountableTopology_succ_iff`,
  `PaperLib.Sym.instSecondCountableTopology`, `PaperLib.Sym.secondCountableTopology_succ_iff`,
  `PaperLib.Sym.instSeparableSpace`, `PaperLib.Sym.separableSpace_succ_iff`: first/second
  countability and separability on `Sym α n`.
- `PaperLib.Sym.instPreconnectedSpace`, `PaperLib.Sym.preconnectedSpace_succ_iff`,
  `PaperLib.Sym.instConnectedSpaceZero`, `PaperLib.Sym.instConnectedSpace`,
  `PaperLib.Sym.connectedSpace_succ_iff`, `PaperLib.Sym.instPathConnectedSpaceZero`,
  `PaperLib.Sym.instPathConnectedSpace`, `PaperLib.Sym.instLocallyPathConnectedSpace`:
  connectedness and path-connectedness invariants on `Sym α n`.
- `PaperLib.Sym.bottleneckDist`, `PaperLib.Sym.bottleneckDist_def`,
  `PaperLib.Sym.bottleneckDist_ofFn`, `PaperLib.Sym.bottleneckDist_nonneg`,
  `PaperLib.Sym.bottleneckDist_ofFn_le_dist`, `PaperLib.Sym.bottleneckDist_self`,
  `PaperLib.Sym.bottleneckDist_comm`, `PaperLib.Sym.bottleneckDist_triangle`,
  `PaperLib.Sym.bottleneckDist_eq_zero_iff`, `PaperLib.Sym.ofFn_image_ball`,
  `PaperLib.Sym.pseudoMetricSpace`, `PaperLib.Sym.pseudoMetricSpace_dist`,
  `PaperLib.Sym.pseudoMetricSpace_toTopologicalSpace`, `PaperLib.Sym.metricSpace`,
  `PaperLib.Sym.metricSpace_dist`, `PaperLib.Sym.metricSpace_toPseudoMetricSpace`,
  `PaperLib.Sym.instPseudoMetrizableSpace`, `PaperLib.Sym.pseudoMetrizableSpace_succ_iff`,
  `PaperLib.Sym.instMetrizableSpace`, `PaperLib.Sym.metrizableSpace_succ_iff`: symmetric
  bottleneck distance, compatible pseudometric/metric structures, and metrizability equivalences.
- `PaperLib.Sym.t0Space_and_not_t1Space_sym_two_prop`,
  `PaperLib.Sym.bottleneckDist_two_int_zero_three_four_one`: domain-authentic separation and metric
  witnesses on `Prop` (Sierpiński space) and `ℤ`.
-/

public section

open Filter Set Topology

namespace PaperLib.Sym

open _root_.Sym

/-! ### Separation axioms -/

section Separation

variable {α : Type*} [TopologicalSpace α] {n : ℕ}

/-- The symmetric power of a discrete space carries the discrete topology. -/
scoped instance instDiscreteTopology [DiscreteTopology α] : DiscreteTopology (Sym α n) :=
  discreteTopology_iff_isOpen_singleton.mpr fun s ↦ by
    obtain ⟨f, rfl⟩ := ofFn_surjective s
    rw [← Set.image_singleton]
    exact isOpenMap_ofFn {f} (isOpen_discrete {f})

/-- In positive degree `n + 1`, `Sym α (n + 1)` is discrete if and only if `α` is discrete. -/
theorem discreteTopology_succ_iff : DiscreteTopology (Sym α (n + 1)) ↔ DiscreteTopology α :=
  ⟨fun _ ↦ (isEmbedding_replicate (α := α) (n := n)).discreteTopology, fun _ ↦ inferInstance⟩

omit [TopologicalSpace α] in
/-- Express `PaperLib.Sym.hitCount U w` as the multiplicity sum over a finite superset `S` of the
support of `w`. -/
private lemma hitCount_eq_sum_count_of_subset [DecidableEq α] (U : Set α) [DecidablePred (· ∈ U)]
    (w : Sym α n) {S : Finset α} (hS : (w : Multiset α).toFinset ⊆ S) :
    hitCount U w = ∑ x ∈ S.filter (· ∈ U), Multiset.count x (w : Multiset α) := by
  rw [hitCount_eq_card_filter]
  have hmem : ∀ x ∈ Multiset.filter (· ∈ U) (w : Multiset α), x ∈ S.filter (· ∈ U) := by
    intro x hx
    rw [Multiset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨hS (Multiset.mem_toFinset.mpr hx.1), hx.2⟩
  rw [← Multiset.sum_count_eq_card hmem]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Multiset.count_filter_of_pos (Finset.mem_filter.mp hx).2]

/-- Given `w₁ w₂ : Sym α n` over a `T₀` space with `w₁ ≠ w₂`, there exists an open set `U` on
which `w₁` and `w₂` have distinct hit multiplicities. -/
private lemma exists_isOpen_hitCount_ne_of_ne [T0Space α] {w₁ w₂ : Sym α n} (hw : w₁ ≠ w₂) :
    ∃ U : Set α, IsOpen U ∧ hitCount U w₁ ≠ hitCount U w₂ := by
  classical
  let S : Finset α := (w₁ : Multiset α).toFinset ∪ (w₂ : Multiset α).toFinset
  let D : Finset α :=
    S.filter fun x ↦ Multiset.count x (w₁ : Multiset α) ≠ Multiset.count x (w₂ : Multiset α)
  have hD_nonempty : D.Nonempty := by
    by_contra! hD
    apply hw
    apply Sym.coe_injective
    rw [Multiset.ext]
    intro x
    by_cases hxS : x ∈ S
    · by_contra hne
      exact Finset.notMem_empty x (hD ▸ Finset.mem_filter.mpr ⟨hxS, hne⟩)
    · simp only [S, Finset.mem_union, Multiset.mem_toFinset, not_or] at hxS
      rw [Multiset.count_eq_zero_of_notMem hxS.1, Multiset.count_eq_zero_of_notMem hxS.2]
  -- Pick `a ∈ D` maximizing `{z ∈ D | a ⤳ z}.card` (maximal in `a ∈ closure {y}`).
  obtain ⟨a, ha_max⟩ :=
    D.exists_maximalFor (fun x ↦ (D.filter (fun z ↦ x ⤳ z)).card) hD_nonempty
  have haD : a ∈ D := ha_max.prop
  have haS : a ∈ S := (Finset.mem_filter.mp haD).1
  have ha_count : Multiset.count a (w₁ : Multiset α) ≠ Multiset.count a (w₂ : Multiset α) :=
    (Finset.mem_filter.mp haD).2
  have ha_maximal : ∀ y ∈ D, y ⤳ a → y = a := by
    intro y hy hya
    by_contra hne
    have hsub : D.filter (fun z ↦ a ⤳ z) ⊂ D.filter (fun z ↦ y ⤳ z) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz ↦ ?_, fun hEq ↦ ?_⟩
      · rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hya.trans hz.2⟩
      · have hy_mem : y ∈ D.filter (fun z ↦ y ⤳ z) :=
          Finset.mem_filter.mpr ⟨hy, specializes_rfl⟩
        rw [← hEq, Finset.mem_filter] at hy_mem
        exact hne (hya.antisymm hy_mem.2).eq
    have hlt := Finset.card_lt_card hsub
    exact absurd (ha_max.le_of_le hy hlt.le) (not_le_of_gt hlt)
  let B : Finset α := S.filter fun b ↦ ¬ b ⤳ a
  have hB : ∀ b ∈ B, ∃ V : Set α, IsOpen V ∧ a ∈ V ∧ b ∉ V := fun b hb ↦
    not_specializes_iff_exists_open.mp (Finset.mem_filter.mp hb).2
  choose V hV_open haV hbV using fun b : B ↦ hB b.val b.property
  let U : Set α := ⋂ b : B, V b
  have hU_open : IsOpen U := isOpen_iInter_of_finite hV_open
  have hUS : S.filter (· ∈ U) = S.filter (fun x ↦ x ⤳ a) := by
    ext x
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hxS
    constructor
    · intro hxU
      by_contra hnot
      exact hbV ⟨x, Finset.mem_filter.mpr ⟨hxS, hnot⟩⟩ (Set.mem_iInter.mp hxU _)
    · intro hxa
      exact Set.mem_iInter.mpr fun b ↦ hxa.mem_open (hV_open b) (haV b)
  have ha_mem : a ∈ S.filter (fun x ↦ x ⤳ a) := Finset.mem_filter.mpr ⟨haS, specializes_rfl⟩
  have hrest :
      ∀ x ∈ (S.filter (fun x ↦ x ⤳ a)).erase a,
        Multiset.count x (w₁ : Multiset α) = Multiset.count x (w₂ : Multiset α) := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_filter] at hx
    by_contra hne
    exact hx.1 (ha_maximal x (Finset.mem_filter.mpr ⟨hx.2.1, hne⟩) hx.2.2)
  refine ⟨U, hU_open, fun hEq ↦ ha_count ?_⟩
  rw [hitCount_eq_sum_count_of_subset U w₁ Finset.subset_union_left,
    hitCount_eq_sum_count_of_subset U w₂ Finset.subset_union_right, hUS,
    ← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ ha_mem,
    Finset.sum_congr rfl hrest] at hEq
  exact Nat.add_right_cancel hEq

/-- The symmetric power of a `T₀` space is `T₀`. -/
scoped instance instT0Space [T0Space α] : T0Space (Sym α n) := by
  rw [t0Space_iff_not_inseparable]
  intro w₁ w₂ hw h_insep
  obtain ⟨U, hU, hne⟩ := exists_isOpen_hitCount_ne_of_ne hw
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hmem₂ : w₂ ∈ {w : Sym α n | hitCount U w₂ ≤ hitCount U w} := Set.mem_ofPred_eq.mpr le_rfl
    have hmem₁ : w₁ ∈ {w : Sym α n | hitCount U w₂ ≤ hitCount U w} :=
      (h_insep.symm.mem_open_iff (isOpen_setOf_le_hitCount hU _)).mp hmem₂
    exact (not_le_of_gt hlt) (Set.mem_ofPred_eq.mp hmem₁)
  · have hmem₁ : w₁ ∈ {w : Sym α n | hitCount U w₁ ≤ hitCount U w} := Set.mem_ofPred_eq.mpr le_rfl
    have hmem₂ : w₂ ∈ {w : Sym α n | hitCount U w₁ ≤ hitCount U w} :=
      (h_insep.mem_open_iff (isOpen_setOf_le_hitCount hU _)).mp hmem₁
    exact (not_le_of_gt hgt) (Set.mem_ofPred_eq.mp hmem₂)

/-- In positive degree `n + 1`, `Sym α (n + 1)` is `T₀` if and only if `α` is `T₀`. -/
theorem t0Space_succ_iff : T0Space (Sym α (n + 1)) ↔ T0Space α :=
  ⟨fun _ ↦ (isEmbedding_replicate (α := α) (n := n)).t0Space, fun _ ↦ inferInstance⟩

/-- The symmetric power of a `T₁` space is `T₁`. -/
scoped instance instT1Space [T1Space α] : T1Space (Sym α n) where
  t1 s := by
    obtain ⟨f, rfl⟩ := ofFn_surjective s
    rw [← Set.image_singleton]
    exact isClosedMap_ofFn {f} isClosed_singleton

/-- In positive degree `n + 1`, `Sym α (n + 1)` is `T₁` if and only if `α` is `T₁`. -/
theorem t1Space_succ_iff : T1Space (Sym α (n + 1)) ↔ T1Space α :=
  ⟨fun _ ↦ (isEmbedding_replicate (α := α) (n := n)).t1Space, fun _ ↦ inferInstance⟩

/-- In positive degree `n + 1`, `Sym α (n + 1)` is `T₂` if and only if `α` is `T₂`. -/
theorem t2Space_succ_iff : T2Space (Sym α (n + 1)) ↔ T2Space α :=
  ⟨fun _ ↦ (isEmbedding_replicate (α := α) (n := n)).t2Space, fun _ ↦ inferInstance⟩

/-- The symmetric power of a regular space is regular. -/
scoped instance instRegularSpace [RegularSpace α] : RegularSpace (Sym α n) := by
  refine .of_exists_mem_nhds_isClosed_subset fun s N hN ↦ ?_
  obtain ⟨Ω, hΩN, hΩ_open, hsΩ⟩ := mem_nhds_iff.mp hN
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  have hf_nhds : ofFn ⁻¹' Ω ∈ 𝓝 f := (hΩ_open.preimage continuous_ofFn).mem_nhds hsΩ
  obtain ⟨K, hK_nhds, hK_closed, hK_sub⟩ := exists_mem_nhds_isClosed_subset hf_nhds
  obtain ⟨V, hVK, hV_open, hfV⟩ := mem_nhds_iff.mp hK_nhds
  have hclV_sub : closure V ⊆ ofFn ⁻¹' Ω := (hK_closed.closure_subset_iff.mpr hVK).trans hK_sub
  let W : Set (Sym α n) := ofFn '' V
  have hW_nhds : W ∈ 𝓝 (ofFn f) := (isOpenMap_ofFn V hV_open).mem_nhds ⟨f, hfV, rfl⟩
  have hcl_img : IsClosed (ofFn '' closure V) := isClosedMap_ofFn (closure V) isClosed_closure
  have hclW_sub : closure W ⊆ ofFn '' closure V :=
    hcl_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
  refine ⟨closure W, mem_of_superset hW_nhds subset_closure, isClosed_closure, ?_⟩
  exact hclW_sub.trans ((Set.image_mono hclV_sub).trans (Ω.image_preimage_subset ofFn) |>.trans hΩN)

/-- In positive degree `n + 1`, `Sym α (n + 1)` is regular if and only if `α` is regular. -/
theorem regularSpace_succ_iff : RegularSpace (Sym α (n + 1)) ↔ RegularSpace α :=
  ⟨fun _ ↦ (isInducing_replicate (α := α) (n := n)).regularSpace, fun _ ↦ inferInstance⟩

/-- The symmetric power of a `T₃` space is `T₃`. -/
scoped instance instT3Space [T3Space α] : T3Space (Sym α n) where

/-- In positive degree `n + 1`, `Sym α (n + 1)` is `T₃` if and only if `α` is `T₃`. -/
theorem t3Space_succ_iff : T3Space (Sym α (n + 1)) ↔ T3Space α :=
  ⟨fun _ ↦ (isEmbedding_replicate (α := α) (n := n)).t3Space, fun _ ↦ inferInstance⟩

end Separation

/-! ### Compactness, local compactness, countability, separability, and connectedness -/

section CompactCountabilityConnected

variable {α : Type*} [TopologicalSpace α] {n : ℕ}

/-- In positive degree `n + 1`, `Sym α (n + 1)` is compact if and only if `α` is compact. -/
theorem compactSpace_succ_iff : CompactSpace (Sym α (n + 1)) ↔ CompactSpace α := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · exact Subsingleton.compactSpace
  · have hcomp_pi : IsCompact (Set.univ : Set (Fin (n + 1) → α)) := by
      rw [← Set.preimage_univ (f := (ofFn : (Fin (n + 1) → α) → Sym α (n + 1)))]
      exact isProperMap_ofFn.isCompact_preimage isCompact_univ
    have hsurj : Function.Surjective (fun g : Fin (n + 1) → α ↦ g 0) :=
      fun x ↦ ⟨fun _ ↦ x, rfl⟩
    rw [← isCompact_univ_iff, ← Set.image_univ_of_surjective hsurj]
    exact hcomp_pi.image (continuous_apply 0)

/-- The symmetric power of a weakly locally compact space is weakly locally compact. -/
scoped instance instWeaklyLocallyCompactSpace [WeaklyLocallyCompactSpace α] :
    WeaklyLocallyCompactSpace (Sym α n) :=
  isOpenQuotientMap_ofFn.weaklyLocallyCompactSpace

/-- In positive degree `n + 1`, `Sym α (n + 1)` is weakly locally compact if and only if `α` is
weakly locally compact (without separation hypotheses). -/
theorem weaklyLocallyCompactSpace_succ_iff :
    WeaklyLocallyCompactSpace (Sym α (n + 1)) ↔ WeaklyLocallyCompactSpace α := by
  refine ⟨fun _ ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨M, hM_comp, hM_nhds⟩ := exists_compact_mem_nhds (Sym.replicate (n + 1) x)
  have hpre_comp : IsCompact (ofFn ⁻¹' M) := isProperMap_ofFn.isCompact_preimage hM_comp
  have hpre_nhds : ofFn ⁻¹' M ∈ 𝓝 (fun _ : Fin (n + 1) ↦ x) := by
    refine continuous_ofFn.continuousAt ?_
    rwa [← replicate_eq_ofFn]
  rw [nhds_pi, Filter.mem_pi] at hpre_nhds
  obtain ⟨I, -, U, hU_nhds, hU_sub⟩ := hpre_nhds
  refine ⟨(fun g : Fin (n + 1) → α ↦ g 0) '' (ofFn ⁻¹' M), hpre_comp.image (continuous_apply 0),
    mem_of_superset (hU_nhds 0) fun y hy ↦ ?_⟩
  classical
  let g : Fin (n + 1) → α := Function.update (fun _ : Fin (n + 1) ↦ x) 0 y
  have hg : g ∈ I.pi U := by
    intro i _
    rcases eq_or_ne i 0 with rfl | hi
    · simpa only [g, Function.update_self] using hy
    · simpa only [g, Function.update_of_ne hi] using mem_of_mem_nhds (hU_nhds i)
  exact ⟨g, hU_sub hg, by simp [g]⟩

/-- The symmetric power of a locally compact space is locally compact. -/
scoped instance instLocallyCompactSpace [LocallyCompactSpace α] : LocallyCompactSpace (Sym α n) :=
  isOpenQuotientMap_ofFn.locallyCompactSpace

/-- In positive degree `n + 1`, `Sym α (n + 1)` is locally compact if and only if `α` is locally
compact (without separation hypotheses). -/
theorem locallyCompactSpace_succ_iff :
    LocallyCompactSpace (Sym α (n + 1)) ↔ LocallyCompactSpace α := by
  refine ⟨fun _ ↦ ⟨fun x N hN ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨W, hWN, hW_open, hxW⟩ := mem_nhds_iff.mp hN
  have hW_sym : {w : Sym α (n + 1) | ∀ a ∈ w, a ∈ W} ∈ 𝓝 (Sym.replicate (n + 1) x) :=
    (isOpen_setOf_forall_mem hW_open).mem_nhds fun a ha ↦ (Sym.mem_replicate.mp ha).2 ▸ hxW
  obtain ⟨M, hM_nhds, hM_sub, hM_comp⟩ :=
    local_compact_nhds (x := Sym.replicate (n + 1) x) hW_sym
  have hpre_comp : IsCompact (ofFn ⁻¹' M) := isProperMap_ofFn.isCompact_preimage hM_comp
  have hpre_nhds : ofFn ⁻¹' M ∈ 𝓝 (fun _ : Fin (n + 1) ↦ x) := by
    refine continuous_ofFn.continuousAt ?_
    rwa [← replicate_eq_ofFn]
  rw [nhds_pi, Filter.mem_pi] at hpre_nhds
  obtain ⟨I, -, U, hU_nhds, hU_sub⟩ := hpre_nhds
  refine ⟨(fun g : Fin (n + 1) → α ↦ g 0) '' (ofFn ⁻¹' M),
    mem_of_superset (hU_nhds 0) fun y hy ↦ ?_, ?_, hpre_comp.image (continuous_apply 0)⟩
  · classical
    let g : Fin (n + 1) → α := Function.update (fun _ : Fin (n + 1) ↦ x) 0 y
    have hg : g ∈ I.pi U := by
      intro i _
      rcases eq_or_ne i 0 with rfl | hi
      · simpa only [g, Function.update_self] using hy
      · simpa only [g, Function.update_of_ne hi] using mem_of_mem_nhds (hU_nhds i)
    exact ⟨g, hU_sub hg, by simp [g]⟩
  · rintro _ ⟨g, hgM, rfl⟩
    exact hWN (hM_sub hgM (g 0) (mem_ofFn.mpr ⟨0, rfl⟩))

/-- The symmetric power of a first-countable space is first-countable. -/
scoped instance instFirstCountableTopology [FirstCountableTopology α] :
    FirstCountableTopology (Sym α n) where
  nhds_generated_countable s := by
    obtain ⟨f, rfl⟩ := ofFn_surjective s
    rw [← isOpenQuotientMap_ofFn.map_nhds_eq f]
    infer_instance

/-- In positive degree `n + 1`, `Sym α (n + 1)` is first-countable if and only if `α` is
first-countable. -/
theorem firstCountableTopology_succ_iff :
    FirstCountableTopology (Sym α (n + 1)) ↔ FirstCountableTopology α :=
  ⟨fun _ ↦ (isInducing_replicate (α := α) (n := n)).firstCountableTopology, fun _ ↦ inferInstance⟩

/-- The symmetric power of a second-countable space is second-countable. -/
scoped instance instSecondCountableTopology [SecondCountableTopology α] :
    SecondCountableTopology (Sym α n) :=
  isOpenQuotientMap_ofFn.secondCountableTopology

/-- In positive degree `n + 1`, `Sym α (n + 1)` is second-countable if and only if `α` is
second-countable. -/
theorem secondCountableTopology_succ_iff :
    SecondCountableTopology (Sym α (n + 1)) ↔ SecondCountableTopology α :=
  ⟨fun _ ↦ (isInducing_replicate (α := α) (n := n)).secondCountableTopology, fun _ ↦ inferInstance⟩

/-- The symmetric power of a separable space is separable. -/
scoped instance instSeparableSpace [TopologicalSpace.SeparableSpace α] :
    TopologicalSpace.SeparableSpace (Sym α n) :=
  isQuotientMap_ofFn.separableSpace

/-- In positive degree `n + 1`, `Sym α (n + 1)` is separable if and only if `α` is separable. -/
theorem separableSpace_succ_iff :
    TopologicalSpace.SeparableSpace (Sym α (n + 1)) ↔ TopologicalSpace.SeparableSpace α := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Sym α (n + 1))
  let E : Set α := ⋃ w ∈ D, {a : α | a ∈ w}
  have hE_count : E.Countable := by
    refine hD_count.biUnion fun w _ ↦ ?_
    obtain ⟨g, rfl⟩ := ofFn_surjective w
    have hrange : {a : α | a ∈ ofFn g} = Set.range g := by
      ext a
      simp
    rw [hrange]
    exact Set.countable_range g
  refine ⟨⟨E, hE_count, dense_iff_inter_open.mpr fun U hU hU_ne ↦ ?_⟩⟩
  obtain ⟨x, hxU⟩ := hU_ne
  have hopen : IsOpen {w : Sym α (n + 1) | ∀ a ∈ w, a ∈ U} := isOpen_setOf_forall_mem hU
  have hne : ({w : Sym α (n + 1) | ∀ a ∈ w, a ∈ U}).Nonempty :=
    ⟨Sym.replicate (n + 1) x, fun a ha ↦ (Sym.mem_replicate.mp ha).2 ▸ hxU⟩
  obtain ⟨w, hwU, hwD⟩ := hD_dense.inter_open_nonempty _ hopen hne
  obtain ⟨g, rfl⟩ := ofFn_surjective w
  have hg0_mem : g 0 ∈ ofFn g := mem_ofFn.mpr ⟨0, rfl⟩
  exact ⟨g 0, hwU (g 0) hg0_mem, Set.mem_biUnion hwD hg0_mem⟩

/-- The symmetric power of a preconnected space is preconnected. -/
scoped instance instPreconnectedSpace [PreconnectedSpace α] : PreconnectedSpace (Sym α n) :=
  ofFn_surjective.denseRange.preconnectedSpace continuous_ofFn

/-- In positive degree `n + 1`, `Sym α (n + 1)` is preconnected if and only if `α` is
preconnected. -/
theorem preconnectedSpace_succ_iff :
    PreconnectedSpace (Sym α (n + 1)) ↔ PreconnectedSpace α := by
  refine ⟨fun _ ↦ preconnectedSpace_iff_clopen.mpr fun S hS ↦ ?_, fun _ ↦ inferInstance⟩
  rcases preconnectedSpace_iff_clopen.mp inferInstance
    {w : Sym α (n + 1) | ∀ a ∈ w, a ∈ S} (isClopen_setOf_forall_mem hS) with h_empty | h_univ
  · left
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hxS
    have hmem : Sym.replicate (n + 1) x ∈ {w : Sym α (n + 1) | ∀ a ∈ w, a ∈ S} :=
      fun a ha ↦ (Sym.mem_replicate.mp ha).2 ▸ hxS
    rw [h_empty] at hmem
    exact Set.notMem_empty _ hmem
  · right
    ext x
    simp only [Set.mem_univ, iff_true]
    have hmem : Sym.replicate (n + 1) x ∈ {w : Sym α (n + 1) | ∀ a ∈ w, a ∈ S} :=
      h_univ ▸ Set.mem_univ _
    exact hmem x (Sym.mem_replicate.mpr ⟨n.succ_ne_zero, rfl⟩)

/-- The zeroth symmetric power `Sym α 0` is unconditionally connected for every topological space
`α`. -/
scoped instance instConnectedSpaceZero : ConnectedSpace (Sym α 0) where
  isPreconnected_univ := Subsingleton.isPreconnected Set.subsingleton_of_subsingleton
  toNonempty := ⟨Sym.nil⟩

/-- The symmetric power of a connected space is connected in every degree `n : ℕ`. -/
scoped instance instConnectedSpace [ConnectedSpace α] : ConnectedSpace (Sym α n) :=
  ofFn_surjective.connectedSpace continuous_ofFn

/-- In positive degree `n + 1`, `Sym α (n + 1)` is connected if and only if `α` is connected. -/
theorem connectedSpace_succ_iff : ConnectedSpace (Sym α (n + 1)) ↔ ConnectedSpace α := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨s⟩ := h.toNonempty
  obtain ⟨g, rfl⟩ := ofFn_surjective s
  have hpre : PreconnectedSpace α := preconnectedSpace_succ_iff.mp h.toPreconnectedSpace
  exact { toPreconnectedSpace := hpre, toNonempty := ⟨g 0⟩ }

/-- The zeroth symmetric power `Sym α 0` is unconditionally path-connected for every topological
space `α`. -/
scoped instance instPathConnectedSpaceZero : PathConnectedSpace (Sym α 0) where
  nonempty := ⟨Sym.nil⟩
  joined x y := Subsingleton.elim x y ▸ Joined.refl x

/-- The symmetric power of a path-connected space is path-connected in every degree `n : ℕ`. -/
scoped instance instPathConnectedSpace [PathConnectedSpace α] : PathConnectedSpace (Sym α n) := by
  cases n with
  | zero => infer_instance
  | succ n => exact ofFn_surjective.pathConnectedSpace continuous_ofFn

/-- The symmetric power of a locally path-connected space is locally path-connected. -/
scoped instance instLocallyPathConnectedSpace [LocallyPathConnectedSpace α] :
    LocallyPathConnectedSpace (Sym α n) :=
  isQuotientMap_ofFn.locallyPathConnectedSpace

end CompactCountabilityConnected

/-! ### Symmetric bottleneck distance and metrizability -/

section BottleneckPseudometric

variable {α : Type*} [PseudoMetricSpace α] {n : ℕ}

/-- Precomposing ordered tuples in `Fin n → α` by a permutation preserves the `ℓ^∞` product
pseudometric. -/
private lemma dist_pi_comp_perm (u v : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    dist (u ∘ σ) (v ∘ σ) = dist u v := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    exact dist_le_pi_dist u v (σ i)
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      dist_le_pi_dist (u ∘ σ) (v ∘ σ) (σ.symm i)

/-- Reindexing an infimum over `Finset.univ : Finset (Equiv.Perm (Fin n))` by an equivalence
leaves the infimum unchanged. -/
private lemma inf'_univ_perm_congr (e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n))
    (F : Equiv.Perm (Fin n) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun σ ↦ F (e σ)) =
      Finset.univ.inf' Finset.univ_nonempty F := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun τ _ ↦ ?_
    simpa only [Equiv.apply_symm_apply] using
      Finset.inf'_le (fun σ ↦ F (e σ)) (Finset.mem_univ (e.symm τ))
  · refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ ↦ ?_
    exact Finset.inf'_le F (Finset.mem_univ (e σ))

/-- The symmetric bottleneck distance on `Sym α n` induced by a pseudometric on `α`, matching
ordered representatives optimally across permutations in the `ℓ^∞` product distance. -/
noncomputable def bottleneckDist (s t : Sym α n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) ↦
    dist (Function.surjInv (ofFn_surjective (α := α) (n := n)) s)
      (Function.surjInv (ofFn_surjective (α := α) (n := n)) t ∘ σ)

/-- Definitional unfolding lemma for `PaperLib.Sym.bottleneckDist`. -/
theorem bottleneckDist_def (s t : Sym α n) :
    bottleneckDist s t =
      Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) ↦
        dist (Function.surjInv (ofFn_surjective (α := α) (n := n)) s)
          (Function.surjInv (ofFn_surjective (α := α) (n := n)) t ∘ σ) := by
  rfl

/-- On ordered representatives `ofFn f` and `ofFn g`, `PaperLib.Sym.bottleneckDist` is the minimum
of the `ℓ^∞` product distances `dist f (g ∘ σ)` over all permutations `σ : Equiv.Perm (Fin n)`. -/
@[simp, grind =]
theorem bottleneckDist_ofFn (f g : Fin n → α) :
    bottleneckDist (ofFn f) (ofFn g) =
      Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) ↦ dist f (g ∘ σ) := by
  rw [bottleneckDist_def]
  obtain ⟨τ₁, hτ₁⟩ :=
    ofFn_eq_ofFn_iff.mp (Function.surjInv_eq ofFn_surjective (ofFn f)).symm
  obtain ⟨τ₂, hτ₂⟩ :=
    ofFn_eq_ofFn_iff.mp (Function.surjInv_eq ofFn_surjective (ofFn g)).symm
  rw [← hτ₁, ← hτ₂]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    (Equiv.mulLeft τ₂).trans (Equiv.mulRight τ₁⁻¹)
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      dist (f ∘ τ₁) ((g ∘ τ₂) ∘ σ) = dist f (g ∘ e σ) := by
    intro σ
    have h1 : (g ∘ τ₂) ∘ σ = (g ∘ e σ) ∘ τ₁ := by
      funext i
      simp [e]
    rw [h1, dist_pi_comp_perm]
  simp_rw [hterm]
  exact inf'_univ_perm_congr e (fun σ ↦ dist f (g ∘ σ))

/-- The symmetric bottleneck distance is nonnegative. -/
theorem bottleneckDist_nonneg (s t : Sym α n) : 0 ≤ bottleneckDist s t := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  rw [bottleneckDist_ofFn]
  exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ dist_nonneg

/-- `Sym.ofFn` is `1`-Lipschitz from the `ℓ^∞` product pseudometric to
`PaperLib.Sym.bottleneckDist`. -/
theorem bottleneckDist_ofFn_le_dist (f g : Fin n → α) :
    bottleneckDist (ofFn f) (ofFn g) ≤ dist f g := by
  rw [bottleneckDist_ofFn]
  exact Finset.inf'_le (fun σ : Equiv.Perm (Fin n) ↦ dist f (g ∘ σ)) (Finset.mem_univ 1)

/-- The symmetric bottleneck distance from any unordered tuple to itself is `0`. -/
@[simp]
theorem bottleneckDist_self (s : Sym α n) : bottleneckDist s s = 0 := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  exact le_antisymm ((bottleneckDist_ofFn_le_dist f f).trans_eq (dist_self f))
    (bottleneckDist_nonneg _ _)

/-- The symmetric bottleneck distance is symmetric. -/
theorem bottleneckDist_comm (s t : Sym α n) : bottleneckDist s t = bottleneckDist t s := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  rw [bottleneckDist_ofFn, bottleneckDist_ofFn]
  have hterm : ∀ σ : Equiv.Perm (Fin n), dist f (g ∘ ⇑σ) = dist g (f ∘ ⇑(σ⁻¹)) := by
    intro σ
    have hcomp : (f ∘ ⇑(σ⁻¹)) ∘ ⇑σ = f := by
      funext i
      simp
    calc
      dist f (g ∘ ⇑σ) = dist ((f ∘ ⇑(σ⁻¹)) ∘ ⇑σ) (g ∘ ⇑σ) := by rw [hcomp]
      _ = dist (f ∘ ⇑(σ⁻¹)) g := dist_pi_comp_perm (f ∘ ⇑(σ⁻¹)) g σ
      _ = dist g (f ∘ ⇑(σ⁻¹)) := dist_comm _ _
  simp_rw [hterm]
  exact inf'_univ_perm_congr (Equiv.inv (Equiv.Perm (Fin n))) (fun τ ↦ dist g (f ∘ ⇑τ))

/-- The symmetric bottleneck distance satisfies the triangle inequality. -/
theorem bottleneckDist_triangle (s t u : Sym α n) :
    bottleneckDist s u ≤ bottleneckDist s t + bottleneckDist t u := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  obtain ⟨h, rfl⟩ := ofFn_surjective u
  rw [bottleneckDist_ofFn, bottleneckDist_ofFn, bottleneckDist_ofFn]
  obtain ⟨σ₁, -, hσ₁⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦ dist f (g ∘ σ))
  obtain ⟨σ₂, -, hσ₂⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦ dist g (h ∘ σ))
  rw [hσ₁, hσ₂]
  calc
    (Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) ↦ dist f (h ∘ ⇑σ)) ≤
        dist f (h ∘ ⇑(σ₂ * σ₁)) :=
      Finset.inf'_le (fun σ : Equiv.Perm (Fin n) ↦ dist f (h ∘ ⇑σ)) (Finset.mem_univ (σ₂ * σ₁))
    _ ≤ dist f (g ∘ ⇑σ₁) + dist (g ∘ ⇑σ₁) (h ∘ ⇑(σ₂ * σ₁)) :=
      dist_triangle f (g ∘ ⇑σ₁) (h ∘ ⇑(σ₂ * σ₁))
    _ = dist f (g ∘ ⇑σ₁) + dist (g ∘ ⇑σ₁) ((h ∘ ⇑σ₂) ∘ ⇑σ₁) := rfl
    _ = dist f (g ∘ ⇑σ₁) + dist g (h ∘ ⇑σ₂) := by rw [dist_pi_comp_perm]

/-- The image under `Sym.ofFn` of an `ℓ^∞` open ball around `f : Fin n → α` is the open ball of the
same radius around `ofFn f` with respect to `PaperLib.Sym.bottleneckDist`. -/
theorem ofFn_image_ball (f : Fin n → α) (r : ℝ) :
    ofFn '' Metric.ball f r = {t : Sym α n | bottleneckDist (ofFn f) t < r} := by
  ext t
  simp only [Set.mem_image, Metric.mem_ball, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [dist_comm] at hg
    exact (bottleneckDist_ofFn_le_dist f g).trans_lt hg
  · intro ht
    obtain ⟨g, rfl⟩ := ofFn_surjective t
    rw [bottleneckDist_ofFn, Finset.inf'_lt_iff] at ht
    obtain ⟨σ, -, hσ⟩ := ht
    refine ⟨g ∘ σ, ?_, ofFn_comp_perm σ g⟩
    rwa [dist_comm]

end BottleneckPseudometric

/-- Construct the symmetric bottleneck `PseudoMetricSpace` structure on `Sym α n` whose underlying
topological space coincides definitionally with the quotient topology `Sym.instTopologicalSpace`.

This is a `def` rather than a global `instance` so that `UniformSpace (Sym α n)` and
`TopologicalSpace (Sym α n)` never form typeclass diamonds when `α` has only a `TopologicalSpace`
or `UniformSpace` in scope. -/
@[instance_reducible]
noncomputable def pseudoMetricSpace (α : Type*) [PseudoMetricSpace α] (n : ℕ) :
    PseudoMetricSpace (Sym α n) :=
  PseudoMetricSpace.ofDistTopology bottleneckDist bottleneckDist_self bottleneckDist_comm
    bottleneckDist_triangle fun W ↦ by
      constructor
      · intro hW s hs
        obtain ⟨f, rfl⟩ := ofFn_surjective s
        obtain ⟨ε, hε, hball⟩ :=
          Metric.isOpen_iff.mp (hW.preimage continuous_ofFn) f hs
        refine ⟨ε, hε, fun t ht ↦ ?_⟩
        have ht_img : t ∈ ofFn '' Metric.ball f ε := by
          rw [ofFn_image_ball]
          exact Set.mem_ofPred_eq.mpr ht
        obtain ⟨g, hg, rfl⟩ := ht_img
        exact hball hg
      · intro hW
        have heq : W = ⋃ (s : Sym α n) (_ : s ∈ W),
            {t : Sym α n | bottleneckDist s t < (hW s ‹_›).choose} := by
          refine Subset.antisymm (fun s hs ↦ ?_) (iUnion₂_subset fun s hs t ht ↦ ?_)
          · refine mem_iUnion₂.mpr ⟨s, hs, ?_⟩
            simp only [Set.mem_ofPred_eq, bottleneckDist_self]
            exact (hW s hs).choose_spec.1
          · exact (hW s hs).choose_spec.2 t (Set.mem_ofPred_eq.mp ht)
        rw [heq]
        refine isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦ ?_
        obtain ⟨f, rfl⟩ := ofFn_surjective s
        rw [← ofFn_image_ball]
        exact isOpenMap_ofFn _ Metric.isOpen_ball

/-- The distance function of `PaperLib.Sym.pseudoMetricSpace α n` is
`PaperLib.Sym.bottleneckDist`. -/
@[simp, grind =]
theorem pseudoMetricSpace_dist {α : Type*} [PseudoMetricSpace α] {n : ℕ} (s t : Sym α n) :
    @dist (Sym α n) (pseudoMetricSpace α n).toDist s t = bottleneckDist s t := by
  rfl

/-- The underlying topological space of `PaperLib.Sym.pseudoMetricSpace α n` coincides
definitionally with `Sym.instTopologicalSpace`. -/
theorem pseudoMetricSpace_toTopologicalSpace (α : Type*) [PseudoMetricSpace α] (n : ℕ) :
    (pseudoMetricSpace α n).toUniformSpace.toTopologicalSpace = instTopologicalSpace := by
  rfl

section BottleneckMetric

variable {α : Type*} [MetricSpace α] {n : ℕ}

/-- Over a metric space `α`, `PaperLib.Sym.bottleneckDist s t = 0` if and only if `s = t`. -/
@[simp]
theorem bottleneckDist_eq_zero_iff {s t : Sym α n} :
    bottleneckDist s t = 0 ↔ s = t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bottleneckDist_self s⟩
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  rw [bottleneckDist_ofFn] at h
  obtain ⟨σ, -, hσ⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦ dist f (g ∘ σ))
  have hfg : f = g ∘ σ := dist_eq_zero.mp (hσ.symm.trans h)
  rw [hfg, ofFn_comp_perm]

end BottleneckMetric

/-- Construct the symmetric bottleneck `MetricSpace` structure on `Sym α n` whose underlying
topological space coincides definitionally with `Sym.instTopologicalSpace`. -/
@[instance_reducible]
noncomputable def metricSpace (α : Type*) [MetricSpace α] (n : ℕ) : MetricSpace (Sym α n) :=
  { pseudoMetricSpace α n with
    eq_of_dist_eq_zero := bottleneckDist_eq_zero_iff.mp }

/-- The distance function of `PaperLib.Sym.metricSpace α n` is `PaperLib.Sym.bottleneckDist`. -/
@[grind =]
theorem metricSpace_dist {α : Type*} [MetricSpace α] {n : ℕ} (s t : Sym α n) :
    @dist (Sym α n) (metricSpace α n).toDist s t = bottleneckDist s t := by
  rfl

/-- The underlying pseudometric space of `PaperLib.Sym.metricSpace α n` is
`PaperLib.Sym.pseudoMetricSpace α n`. -/
theorem metricSpace_toPseudoMetricSpace (α : Type*) [MetricSpace α] (n : ℕ) :
    (metricSpace α n).toPseudoMetricSpace = pseudoMetricSpace α n := by
  rfl

section Metrizability

variable {α : Type*} [TopologicalSpace α] {n : ℕ}

/-- The symmetric power of a pseudometrizable space is pseudometrizable. -/
scoped instance instPseudoMetrizableSpace [TopologicalSpace.PseudoMetrizableSpace α] :
    TopologicalSpace.PseudoMetrizableSpace (Sym α n) := by
  let mα : PseudoMetricSpace α := TopologicalSpace.pseudoMetrizableSpacePseudoMetric α
  let mSym : PseudoMetricSpace (Sym α n) := @pseudoMetricSpace α mα n
  exact @PseudoEMetricSpace.pseudoMetrizableSpace (Sym α n) mSym.toPseudoEMetricSpace

/-- In positive degree `n + 1`, `Sym α (n + 1)` is pseudometrizable if and only if `α` is
pseudometrizable. -/
theorem pseudoMetrizableSpace_succ_iff :
    TopologicalSpace.PseudoMetrizableSpace (Sym α (n + 1)) ↔
      TopologicalSpace.PseudoMetrizableSpace α :=
  ⟨fun _ ↦ (isInducing_replicate (α := α) (n := n)).pseudoMetrizableSpace, fun _ ↦ inferInstance⟩

/-- The symmetric power of a metrizable space is metrizable. -/
scoped instance instMetrizableSpace [TopologicalSpace.MetrizableSpace α] :
    TopologicalSpace.MetrizableSpace (Sym α n) where

/-- In positive degree `n + 1`, `Sym α (n + 1)` is metrizable if and only if `α` is metrizable. -/
theorem metrizableSpace_succ_iff :
    TopologicalSpace.MetrizableSpace (Sym α (n + 1)) ↔ TopologicalSpace.MetrizableSpace α :=
  ⟨fun _ ↦ (isEmbedding_replicate (α := α) (n := n)).metrizableSpace, fun _ ↦ inferInstance⟩

end Metrizability

/-! ### Non-vacuity and strict-separation witnesses -/

/-- Strict-separation witness on `Prop` equipped with the Sierpiński topology (`sierpinskiSpace`):
`Sym Prop 2` is `T₀` (`PaperLib.Sym.instT0Space`) but not `T₁`, witnessing that
`PaperLib.Sym.instT0Space` applies strictly beyond `T₁` spaces. -/
theorem t0Space_and_not_t1Space_sym_two_prop :
    T0Space (Sym Prop 2) ∧ ¬ T1Space (Sym Prop 2) := by
  have hT0_prop : T0Space Prop := by
    rw [t0Space_iff_inseparable]
    intro p q hpq
    apply propext
    constructor
    · intro hp
      have hp_true : p = True := eq_true hp
      subst hp_true
      have hmem : False ∉ ({True} : Set Prop) := by simp
      by_contra hq
      have hq_false : q = False := eq_false hq
      subst hq_false
      exact hmem ((hpq.mem_open_iff isOpen_singleton_true).mp (Set.mem_singleton True))
    · intro hq
      have hq_true : q = True := eq_true hq
      subst hq_true
      have hmem : False ∉ ({True} : Set Prop) := by simp
      by_contra hp
      have hp_false : p = False := eq_false hp
      subst hp_false
      exact hmem ((hpq.symm.mem_open_iff isOpen_singleton_true).mp (Set.mem_singleton True))
  refine ⟨@instT0Space Prop sierpinskiSpace 2 hT0_prop, fun hT1 ↦ ?_⟩
  have hT1_prop : T1Space Prop := (t1Space_succ_iff (α := Prop) (n := 1)).mp hT1
  have hclosed_true : IsClosed ({True} : Set Prop) := @isClosed_singleton Prop _ hT1_prop True
  have hfalse_nhds : ({True}ᶜ : Set Prop) ∈ 𝓝 False :=
    hclosed_true.isOpen_compl.mem_nhds (by simp)
  rw [nhds_false, Filter.mem_top] at hfalse_nhds
  have htrue_in : True ∈ ({True}ᶜ : Set Prop) := hfalse_nhds.symm ▸ Set.mem_univ True
  exact htrue_in (Set.mem_singleton True)

/-- Concrete evaluation witness on `ℤ`: in `Sym ℤ 2`, the symmetric bottleneck distance between
`ofFn ![0, 3]` and `ofFn ![4, 1]` equals `1` (attained by the transposition swapping `(4, 1)` to
`(1, 4)` rather than the identity matching `max |0 - 4| |3 - 1| = 4`). -/
theorem bottleneckDist_two_int_zero_three_four_one :
    bottleneckDist (ofFn ![(0 : ℤ), 3]) (ofFn ![(4 : ℤ), 1]) = 1 := by
  rw [bottleneckDist_ofFn]
  refine le_antisymm ?_ ?_
  · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    refine (Finset.inf'_le (fun τ : Equiv.Perm (Fin 2) ↦ dist ![(0 : ℤ), 3] (![(4 : ℤ), 1] ∘ τ))
      (Finset.mem_univ σ)).trans ?_
    rw [dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    fin_cases i
    · change dist (0 : ℤ) (1 : ℤ) ≤ 1
      rw [Int.dist_eq]
      norm_num
    · change dist (3 : ℤ) (4 : ℤ) ≤ 1
      rw [Int.dist_eq]
      norm_num
  · refine Finset.le_inf' Finset.univ_nonempty _ fun τ _ ↦ ?_
    by_cases hτ0 : τ 0 = 0
    · have h0 : dist (![(0 : ℤ), 3] 0) ((![(4 : ℤ), 1] ∘ τ) 0) = 4 := by
        simp only [Function.comp_apply, hτ0, Matrix.cons_val_zero, Int.dist_eq]
        norm_num
      linarith [dist_le_pi_dist ![(0 : ℤ), 3] (![(4 : ℤ), 1] ∘ τ) 0]
    · have hτ0' : τ 0 = 1 := by
        obtain ⟨k, hk⟩ : ∃ k : ℕ, ∃ hk : k < 2, τ 0 = ⟨k, hk⟩ := ⟨(τ 0).val, (τ 0).isLt, rfl⟩
        rcases hk with ⟨hk, hτ_eq⟩
        have hk0 : k ≠ 0 := fun h ↦ hτ0 (hτ_eq.trans (Fin.ext h))
        exact hτ_eq.trans (Fin.ext (show k = 1 by omega))
      have h0 : dist (![(0 : ℤ), 3] 0) ((![(4 : ℤ), 1] ∘ τ) 0) = 1 := by
        simp only [Function.comp_apply, hτ0', Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.dist_eq]
        norm_num
      linarith [dist_le_pi_dist ![(0 : ℤ), 3] (![(4 : ℤ), 1] ∘ τ) 0]

end PaperLib.Sym
