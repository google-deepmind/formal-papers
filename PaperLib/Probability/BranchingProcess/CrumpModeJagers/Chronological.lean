module

public import PaperLib.Probability.BranchingProcess.CrumpModeJagers.PureBirth
public import PaperLib.Probability.BranchingProcess.CrumpModeJagers.RecursiveTree

import TauCeti.Probability.Independence.InfinitePi

/-!
# Chronological Enumeration and Pre-Explosion Tree Isomorphism

Establishes the full-measure regular pure-birth configuration event `IsRegularCMJConfig`,
constructs the deterministic chronological vertex enumeration `cmjChronVertex` and chronological
parent sequence `cmjChronParent` on Ulam–Harris trees `List ℕ`, proves cylinder-event
measurability of `cmjChronParent`, and constructs the rooted graph isomorphism `cmjChronGraphIso`
between `recursiveTreeGraph (cmjChronParent ω)` and the Ulam–Harris genealogical tree on the
pre-explosion vertex set `{u : List ℕ | clusterBirthTime ω u < cmjExplosionTime ω}`.

## Main declarations

- `PaperLib.ProbabilityTheory.IsRegularCMJConfig`,
  `PaperLib.ProbabilityTheory.isRegularCMJConfig_def`,
  `PaperLib.ProbabilityTheory.measurableSet_isRegularCMJConfig`,
  `PaperLib.ProbabilityTheory.ae_isRegularCMJConfig_pureBirthLaw`
- `PaperLib.ProbabilityTheory.existsUnique_clusterBirthTime_eq_cmjBirthTimeOrd`,
  `PaperLib.ProbabilityTheory.cmjChronVertex`, `PaperLib.ProbabilityTheory.cmjChronVertex_def`,
  `PaperLib.ProbabilityTheory.cmjChronVertex_eq_iff`,
  `PaperLib.ProbabilityTheory.cmjBirthTimeOrd_lt_top`,
  `PaperLib.ProbabilityTheory.cmjBirthTimeOrd_strictMono`,
  `PaperLib.ProbabilityTheory.cmjBirthTimeOrd_lt_cmjExplosionTime`,
  `PaperLib.ProbabilityTheory.cmjChronVertex_injective`,
  `PaperLib.ProbabilityTheory.setOf_clusterBirthTime_le_cmjBirthTimeOrd`,
  `PaperLib.ProbabilityTheory.bijOn_cmjChronVertex`
- `PaperLib.ProbabilityTheory.existsUnique_cmjChronParent_step`,
  `PaperLib.ProbabilityTheory.cmjChronParent`, `PaperLib.ProbabilityTheory.cmjChronParent_def`,
  `PaperLib.ProbabilityTheory.cmjChronVertex_succ`,
  `PaperLib.ProbabilityTheory.cmjChronParent_eq_iff`,
  `PaperLib.ProbabilityTheory.recursivePrefixWord`,
  `PaperLib.ProbabilityTheory.recursivePrefixWord_zero`,
  `PaperLib.ProbabilityTheory.recursivePrefixWord_succ`,
  `PaperLib.ProbabilityTheory.recursivePrefixWord_injective`,
  `PaperLib.ProbabilityTheory.cmjChronParent_prefix_eq_iff`,
  `PaperLib.ProbabilityTheory.measurable_cmjChronParent`
- `PaperLib.ProbabilityTheory.cmjChronGraphIso`,
  `PaperLib.ProbabilityTheory.cmjChronGraphIso_apply`,
  `PaperLib.ProbabilityTheory.cmjChronGraphIso_zero`

## References

* Oleksii Galganov, Andrii Ilienko, *Explosion and non-explosion in pure birth
  Crump--Mode--Jagers branching processes*, arXiv:2601.06850 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Regular Pure-Birth Configurations -/

/-- A CMJ configuration `ω : List ℕ → Measure ℝ≥0` is regular when every individual `u` has
strictly positive interarrival times whose partial sums equal the ordered occurrence times, and
all Ulam–Harris birth times `clusterBirthTime ω u` are finite and pairwise distinct. -/
def IsRegularCMJConfig (ω : List ℕ → Measure ℝ≥0) : Prop :=
  (∀ (u : List ℕ) (k : ℕ), 0 < pureBirthInterarrival (ω u) k ∧
    (ω u).occurrenceTime k =
      ((∑ j ∈ Finset.range (k + 1), pureBirthInterarrival (ω u) j : ℝ≥0) : ℝ≥0∞)) ∧
  (∀ u : List ℕ, clusterBirthTime ω u < ∞) ∧
  Function.Injective (clusterBirthTime ω)

/-- Definitional unfolding of `IsRegularCMJConfig`. -/
theorem isRegularCMJConfig_def (ω : List ℕ → Measure ℝ≥0) :
    IsRegularCMJConfig ω =
      ((∀ (u : List ℕ) (k : ℕ), 0 < pureBirthInterarrival (ω u) k ∧
        (ω u).occurrenceTime k =
          ((∑ j ∈ Finset.range (k + 1), pureBirthInterarrival (ω u) j : ℝ≥0) : ℝ≥0∞)) ∧
      (∀ u : List ℕ, clusterBirthTime ω u < ∞) ∧
      Function.Injective (clusterBirthTime ω)) := (rfl)

/-- The event `{ω | IsRegularCMJConfig ω}` is measurable with respect to the product σ-algebra. -/
theorem measurableSet_isRegularCMJConfig :
    MeasurableSet {ω : List ℕ → Measure ℝ≥0 | IsRegularCMJConfig ω} := by
  have heq : {ω : List ℕ → Measure ℝ≥0 | IsRegularCMJConfig ω} =
      (⋂ (u : List ℕ) (k : ℕ), ({ω | 0 < pureBirthInterarrival (ω u) k} ∩
        {ω | (ω u).occurrenceTime k =
          ((∑ j ∈ Finset.range (k + 1), pureBirthInterarrival (ω u) j : ℝ≥0) : ℝ≥0∞)})) ∩
      ((⋂ u : List ℕ, {ω | clusterBirthTime ω u < ∞}) ∩
        ⋂ p : {p : List ℕ × List ℕ // p.1 ≠ p.2},
          {ω | clusterBirthTime ω p.val.1 ≠ clusterBirthTime ω p.val.2}) := by
    ext ω; simp only [isRegularCMJConfig_def, mem_ofPred_eq, mem_inter_iff, mem_iInter,
      Subtype.forall, Prod.forall, Function.Injective]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun u v huv hbt ↦ huv (h3 hbt)⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun {u v} hbt ↦ by_contra fun huv ↦ h3 u v huv hbt⟩⟩
  rw [heq]
  exact ((MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun k ↦
    (measurableSet_lt measurable_const
      ((measurable_pureBirthInterarrival k).comp (measurable_pi_apply u))).inter
    (measurableSet_eq_fun ((Measure.measurable_occurrenceTime k).comp (measurable_pi_apply u))
      (by fun_prop)))).inter
    ((MeasurableSet.iInter fun u ↦
      measurableSet_lt (measurable_clusterBirthTime u) measurable_const).inter
      (MeasurableSet.iInter fun p ↦ (measurableSet_eq_fun (measurable_clusterBirthTime p.val.1)
        (measurable_clusterBirthTime p.val.2)).compl))

/-- Under `cmjLaw (pureBirthLaw r)` with positive rates `r > 0`, configurations are almost surely
regular. -/
theorem ae_isRegularCMJConfig_pureBirthLaw {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) :
    ∀ᵐ ω ∂cmjLaw (pureBirthLaw r), IsRegularCMJConfig ω := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_nnrealExpMeasure (hr j)
  have _ : IsProbabilityMeasure (pureBirthLaw r) := isProbabilityMeasure_pureBirthLaw hr
  have hae_pos : ∀ᵐ ν ∂pureBirthLaw r, ∀ k : ℕ, 0 < pureBirthInterarrival ν k := by
    have hmeas : MeasurableSet {ν : Measure ℝ≥0 | ∀ k : ℕ, 0 < pureBirthInterarrival ν k} := by
      rw [show {ν : Measure ℝ≥0 | ∀ k : ℕ, 0 < pureBirthInterarrival ν k} =
        ⋂ k : ℕ, {ν | 0 < pureBirthInterarrival ν k} by ext; simp]
      exact MeasurableSet.iInter fun k ↦
        measurableSet_lt measurable_const (measurable_pureBirthInterarrival k)
    rw [pureBirthLaw_def, ae_map_iff measurable_pureBirthPointMap.aemeasurable hmeas, ae_all_iff]
    intro k
    have hae' : ∀ᵐ x : ℝ≥0 ∂(Measure.infinitePi fun j : ℕ ↦ nnrealExpMeasure (r j)).map
        (fun e ↦ e k), 0 < x := by
      rw [Measure.infinitePi_map_eval, nnrealExpMeasure_def,
        ae_map_iff measurable_real_toNNReal.aemeasurable measurableSet_Ioi]
      exact (ae_pos_expMeasure (r k)).mono fun _ hy ↦ Real.toNNReal_pos.mpr hy
    simpa only [pureBirthInterarrival_pureBirthPointMap] using
      (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Ioi).mp hae'
  let S_node : Set (Measure ℝ≥0) := {ν : Measure ℝ≥0 | ∀ k : ℕ,
    0 < pureBirthInterarrival ν k ∧ ν.occurrenceTime k =
      ((∑ j ∈ Finset.range (k + 1), pureBirthInterarrival ν j : ℝ≥0) : ℝ≥0∞)}
  have hmeas_node : MeasurableSet S_node := by
    rw [show S_node = ⋂ k : ℕ, ({ν | 0 < pureBirthInterarrival ν k} ∩
        {ν | ν.occurrenceTime k =
          ((∑ j ∈ Finset.range (k + 1), pureBirthInterarrival ν j : ℝ≥0) : ℝ≥0∞)}) by
      ext; simp [S_node]]
    exact MeasurableSet.iInter fun k ↦
      (measurableSet_lt measurable_const (measurable_pureBirthInterarrival k)).inter
        (measurableSet_eq_fun (Measure.measurable_occurrenceTime k) (by fun_prop))
  have hae_node : ∀ᵐ ω ∂cmjLaw (pureBirthLaw r), ∀ (u : List ℕ) (k : ℕ),
      0 < pureBirthInterarrival (ω u) k ∧ (ω u).occurrenceTime k =
        ((∑ j ∈ Finset.range (k + 1), pureBirthInterarrival (ω u) j : ℝ≥0) : ℝ≥0∞) := by
    rw [ae_all_iff]; intro u
    change ∀ᵐ ω ∂cmjLaw (pureBirthLaw r), (fun ω ↦ ω u) ω ∈ S_node
    rw [← ae_map_iff (measurable_pi_apply u).aemeasurable hmeas_node, cmjLaw_def,
      Measure.infinitePi_map_eval]
    filter_upwards [hae_pos, ae_occurrenceTime_pureBirthLaw_eq_sum hr] with ν h1 h2 k
    exact ⟨h1 k, h2 k⟩
  filter_upwards [hae_node, ae_injective_clusterBirthTime_pureBirthLaw hr] with ω h1 ⟨h2, h3⟩
  exact ⟨h1, h2, h3⟩

private lemma IsRegularCMJConfig.clusterBirthTime_cons_strictMono {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) (u : List ℕ) :
    StrictMono fun j : ℕ ↦ clusterBirthTime ω (j :: u) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    simp only [clusterBirthTime_cons, (hreg.1 u _).2]
    refine ENNReal.add_lt_add_left (hreg.2.1 u).ne ?_
    rw [ENNReal.coe_lt_coe, Finset.sum_range_succ (n := j + 1)]
    exact lt_add_of_pos_right _ (hreg.1 u (j + 1)).1

private def longestSuffixIn (F : Set (List ℕ)) : List ℕ → List ℕ
  | [] => []
  | j :: v => by classical exact if (j :: v) ∈ F then (j :: v) else longestSuffixIn F v

private lemma longestSuffixIn_mem {F : Set (List ℕ)} (h0 : [] ∈ F) (w : List ℕ) :
    longestSuffixIn F w ∈ F := by
  classical
  induction w with
  | nil => exact h0
  | cons j v ih => simp only [longestSuffixIn]; split_ifs <;> assumption

private lemma exists_decomp_longestSuffixIn {F : Set (List ℕ)} (h0 : [] ∈ F) {w : List ℕ}
    (hw : w ∉ F) :
    ∃ (q : List ℕ) (j : ℕ), w = q ++ (j :: longestSuffixIn F w) ∧
      (j :: longestSuffixIn F w) ∉ F := by
  classical
  induction w with
  | nil => exact absurd h0 hw
  | cons i v ih =>
    rw [show longestSuffixIn F (i :: v) = longestSuffixIn F v by
      simp only [longestSuffixIn, hw, ↓reduceIte]]
    by_cases hv : v ∈ F
    · rw [show longestSuffixIn F v = v by
        cases v with | nil => rfl | cons a b => simp [longestSuffixIn, hv]]
      exact ⟨[], i, rfl, hw⟩
    · obtain ⟨q, j, hqv, hjv⟩ := ih hv
      exact ⟨i :: q, j, by rw [List.cons_append]; exact congrArg (i :: ·) hqv, hjv⟩

private lemma IsRegularCMJConfig.exists_next_sublevel {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) (T : ℝ≥0)
    (hfin : {u : List ℕ | clusterBirthTime ω u ≤ (T : ℝ≥0∞)}.Finite) :
    ∃ (k : List ℕ → ℕ) (uStar : List ℕ) (tStar : ℝ≥0),
      (∀ (u : List ℕ) (j : ℕ), j < k u ↔ clusterBirthTime ω (j :: u) ≤ (T : ℝ≥0∞)) ∧
      uStar ∈ {u : List ℕ | clusterBirthTime ω u ≤ (T : ℝ≥0∞)} ∧ T < tStar ∧
      clusterBirthTime ω (k uStar :: uStar) = (tStar : ℝ≥0∞) ∧
      (∀ s : ℝ≥0, T ≤ s → s < tStar →
        {u : List ℕ | clusterBirthTime ω u ≤ (s : ℝ≥0∞)} =
          {u : List ℕ | clusterBirthTime ω u ≤ (T : ℝ≥0∞)}) ∧
      {u : List ℕ | clusterBirthTime ω u ≤ (tStar : ℝ≥0∞)} =
        insert (k uStar :: uStar) {u : List ℕ | clusterBirthTime ω u ≤ (T : ℝ≥0∞)} ∧
      (k uStar :: uStar) ∉ {u : List ℕ | clusterBirthTime ω u ≤ (T : ℝ≥0∞)} := by
  classical
  let F : Set (List ℕ) := {u : List ℕ | clusterBirthTime ω u ≤ (T : ℝ≥0∞)}
  have h0F : [] ∈ F := by simp [F]
  have hex_not : ∀ u : List ℕ, ∃ j : ℕ, j :: u ∉ F := fun u ↦ by
    have hcf : {j : ℕ | j :: u ∈ F}.Finite := @Finite.of_injective {j : ℕ | j :: u ∈ F} F hfin
      (fun j ↦ ⟨j.val :: u, j.property⟩) (fun _ _ h ↦ Subtype.ext (List.cons.inj
          (Subtype.mk.inj h)).1)
    obtain ⟨j, _, hj⟩ := (Set.infinite_univ.sdiff hcf).nonempty; exact ⟨j, hj⟩
  let k : List ℕ → ℕ := fun u ↦ Nat.find (hex_not u)
  have hk_not : ∀ u : List ℕ, k u :: u ∉ F := fun u ↦ Nat.find_spec (hex_not u)
  have hk_iff : ∀ (u : List ℕ) (j : ℕ), j < k u ↔ j :: u ∈ F := fun u j ↦
    ⟨fun hj ↦ not_not.mp (Nat.find_min (hex_not u) hj), fun hj ↦ by_contra fun hge ↦
      hk_not u (((hreg.clusterBirthTime_cons_strictMono u).monotone (not_lt.mp hge)).trans hj)⟩
  let S : Finset (List ℕ) := hfin.toFinset.image fun u ↦ k u :: u
  have hS_ne : S.Nonempty := ⟨k [] :: [], Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr h0F)⟩
  let times : Finset ℝ≥0 := S.image fun w ↦ (clusterBirthTime ω w).toNNReal
  let tStar : ℝ≥0 := times.min' (hS_ne.image _)
  obtain ⟨wStar, hwStarS, hwStar_eq⟩ := Finset.mem_image.mp (Finset.min'_mem times (hS_ne.image _))
  obtain ⟨uStar, huStarF, rfl⟩ := Finset.mem_image.mp hwStarS
  have hwStar_bt : clusterBirthTime ω (k uStar :: uStar) = (tStar : ℝ≥0∞) := by
    dsimp only [tStar]; rw [← hwStar_eq, ENNReal.coe_toNNReal (hreg.2.1 _).ne]
  have hT_lt : T < tStar := by
    rw [← ENNReal.coe_lt_coe, ← hwStar_bt]; exact lt_of_not_ge (hk_not uStar)
  have hwStar_min : ∀ w ∉ F, (tStar : ℝ≥0∞) ≤ clusterBirthTime ω w := by
    intro w hw; obtain ⟨q, j, hw_eq, hju_not⟩ := exists_decomp_longestSuffixIn h0F hw
    let u := longestSuffixIn F w
    have hkj : k u ≤ j := not_lt.mp fun hlt ↦ hju_not ((hk_iff u j).mp hlt)
    have h1 : tStar ≤ (clusterBirthTime ω (k u :: u)).toNNReal := Finset.min'_le times _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
        (hfin.mem_toFinset.mpr (longestSuffixIn_mem h0F w))))
    have ht_le : (tStar : ℝ≥0∞) ≤ clusterBirthTime ω (k u :: u) := by
      rw [← ENNReal.coe_toNNReal (hreg.2.1 _).ne]; exact ENNReal.coe_le_coe.mpr h1
    rw [hw_eq]; exact ht_le.trans (((hreg.clusterBirthTime_cons_strictMono u).monotone hkj).trans
      (clusterBirthTime_le_of_suffix ω ⟨q, rfl⟩))
  refine ⟨k, uStar, tStar, hk_iff, hfin.mem_toFinset.mp huStarF, hT_lt, hwStar_bt, ?_, ?_,
    hk_not uStar⟩
  · intro s hTs hst; ext w; simp only [mem_ofPred_eq]
    exact ⟨fun hws ↦ by_contra fun hwF ↦
        not_lt.mpr (hwStar_min w hwF) (hws.trans_lt (ENNReal.coe_lt_coe.mpr hst)),
      fun hwT ↦ hwT.trans (ENNReal.coe_le_coe.mpr hTs)⟩
  · ext w; simp only [mem_ofPred_eq, mem_insert_iff]
    refine ⟨fun hwt ↦ by_cases (fun hwF : w ∈ F ↦ Or.inr hwF) fun hwF ↦ Or.inl
        (hreg.2.2 (le_antisymm (hwStar_bt ▸ hwt) (hwStar_bt ▸ hwStar_min w hwF))), ?_⟩
    rintro (rfl | hwF)
    · exact hwStar_bt.le
    · exact hwF.trans (ENNReal.coe_le_coe.mpr hT_lt.le)

/-! ### 2. Chronological Enumeration and Pre-Explosion Tree Isomorphism -/

/-- Number of elements of `idxSet : Finset (Fin n)` strictly below its `j`-th order element
equals `j.1`. -/
theorem card_filter_lt_orderEmbOfFin {n : ℕ} (idxSet : Finset (Fin n)) (j : Fin idxSet.card) :
    (idxSet.filter fun r : Fin n ↦ r < idxSet.orderEmbOfFin rfl j).card = j.val := by
  let iso : Fin idxSet.card ≃o idxSet := idxSet.orderIsoOfFin rfl
  rw [← Finset.card_range j.val]
  refine Finset.card_bij (t := Finset.range j.val)
    (fun r hr ↦ (iso.symm ⟨r, (Finset.mem_filter.mp hr).1⟩).val)
    (fun r hr ↦ Finset.mem_range.mpr (by
      simpa [iso] using (iso.symm.lt_iff_lt (y := iso j)).mpr
        (Subtype.mk_lt_mk.mpr (Finset.mem_filter.mp hr).2)))
    (fun _ _ _ _ h ↦ congrArg Subtype.val (iso.symm.injective (Fin.ext h)))
    (fun t ht ↦ ⟨(iso ⟨t, (Finset.mem_range.mp ht).trans j.isLt⟩).val,
      Finset.mem_filter.mpr ⟨(iso ⟨t, (Finset.mem_range.mp ht).trans j.isLt⟩).property,
        iso.lt_iff_lt.mpr (Finset.mem_range.mp ht)⟩, by simp⟩)

/-- Prefix out-degree of `(m n).1` before step `n` is strictly less than the total number of
children of `(m n).1` in `m`. -/
theorem recursivePrefixOutDegree_lt_card_filter {N : ℕ}
    (m : ∀ n : Fin N, Fin (n.val + 1)) (n : Fin N) :
    recursivePrefixOutDegree m n.val (m n).val <
      (Finset.univ.filter fun k : Fin N ↦ (m k).val = (m n).val).card := by
  simp only [recursivePrefixOutDegree_def]
  refine Finset.card_lt_card ⟨fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.2, fun hsub ↦ ?_⟩
  exact absurd (Finset.mem_filter.mp (hsub (by simp))).2.1 (lt_irrefl _)

/-- Prefix out-degree of `j` immediately before its `idx`-th child arrives equals `idx.1`. -/
theorem recursivePrefixOutDegree_orderEmbOfFin {N : ℕ}
    (m : ∀ n : Fin N, Fin (n.val + 1)) (j : ℕ)
    (idx : Fin (Finset.univ.filter fun k : Fin N ↦ (m k).val = j).card) :
    recursivePrefixOutDegree m
      ((Finset.univ.filter fun k : Fin N ↦ (m k).val = j).orderEmbOfFin rfl idx).val j =
          idx.val := by
  let idxSet := Finset.univ.filter fun k : Fin N ↦ (m k).val = j
  have hset : (Finset.univ.filter fun s : Fin N ↦
      s.val < (idxSet.orderEmbOfFin rfl idx).val ∧ (m s).val = j) =
      idxSet.filter fun s : Fin N ↦ s < idxSet.orderEmbOfFin rfl idx := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, idxSet, Fin.lt_def]; tauto
  rw [recursivePrefixOutDegree_def, hset]; exact card_filter_lt_orderEmbOfFin idxSet idx

private lemma cmjBirthTimeOrd_eq_of_sublevel {ω : List ℕ → Measure ℝ≥0}
    (n : ℕ) (S : Finset (List ℕ)) (w₀ : List ℕ) (t : ℝ≥0)
    (hcard : S.card = n + 1) (hw₀S : w₀ ∈ S) (hw₀t : clusterBirthTime ω w₀ = (t : ℝ≥0∞))
    (hsub : {u : List ℕ | clusterBirthTime ω u ≤ (t : ℝ≥0∞)} = (S : Set (List ℕ))) :
    cmjBirthTimeOrd ω n = (t : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · rw [cmjBirthTimeOrd_def]; refine (cmjPointMeasure ω).occurrenceTime_le_of_le ?_
    rw [cmjPointMeasure_Iic, tsum_eq_sum (s := S)]
    · have hsum1 : ∑ u ∈ S,
          (if clusterBirthTime ω u ≤ (t : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) = (S.card : ℝ≥0∞) :=
        (Finset.sum_congr rfl fun u hu ↦ ite_eq_left (by
          have hmem : u ∈ (S : Set (List ℕ)) := Finset.mem_coe.mpr hu
          rwa [← hsub] at hmem)).trans (by simp)
      rw [hsum1, hcard]; push_cast; exact le_rfl
    · intro u hu; exact ite_eq_right fun hle ↦ hu (Finset.mem_coe.mp (hsub ▸ hle))
  · rw [cmjBirthTimeOrd_def, Measure.occurrenceTime_def, le_iInf_iff]; intro s
    rw [le_iInf_iff]; intro hs; by_contra hlt_s
    have hst : s < t := ENNReal.coe_lt_coe.mp (lt_of_not_ge hlt_s)
    let S' : Finset (List ℕ) := S.filter fun u ↦ clusterBirthTime ω u ≤ (s : ℝ≥0∞)
    have hS'_lt : S'.card < S.card := Finset.card_lt_card ⟨Finset.filter_subset _ S,
      fun hsub' ↦ not_le.mpr (ENNReal.coe_lt_coe.mpr hst)
        (hw₀t ▸ (Finset.mem_filter.mp (hsub' hw₀S)).2)⟩
    have hle_n : cmjPointMeasure ω (Iic s) ≤ (n : ℝ≥0∞) := by
      rw [cmjPointMeasure_Iic, tsum_eq_sum (s := S')]
      · calc ∑ u ∈ S', (if clusterBirthTime ω u ≤ (s : ℝ≥0∞) then (1 : ℝ≥0∞) else 0)
            ≤ ∑ _u ∈ S', (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
          _ = (S'.card : ℝ≥0∞) := by simp
          _ ≤ (n : ℝ≥0∞) := by exact_mod_cast Nat.le_of_lt_succ (hcard ▸ hS'_lt)
      · intro u hu; exact ite_eq_right fun hle ↦ hu (Finset.mem_filter.mpr
          ⟨Finset.mem_coe.mp (hsub ▸ hle.trans (ENNReal.coe_le_coe.mpr hst.le)), hle⟩)
    exact Nat.not_succ_le_self n (by exact_mod_cast hs.trans hle_n)

private lemma IsRegularCMJConfig.exists_chronological_prefix {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) (n : ℕ) :
    ∃ (v : Fin (n + 1) → List ℕ) (p : ∀ k : Fin n, Fin (k.val + 1)),
      v 0 = [] ∧
      (∀ k : Fin n, cmjBirthTimeOrd ω k.val < cmjBirthTimeOrd ω (k.val + 1)) ∧
      (∀ k : Fin (n + 1), cmjBirthTimeOrd ω k.val < ∞ ∧
        clusterBirthTime ω (v k) = cmjBirthTimeOrd ω k.val) ∧
      {u : List ℕ | clusterBirthTime ω u ≤ cmjBirthTimeOrd ω n} = Set.range v ∧
      ∀ k : Fin n,
        v k.succ = recursivePrefixOutDegree p k.val (p k).val ::
          v ⟨(p k).val, by have := (p k).isLt; omega⟩ := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ [], fun k ↦ k.elim0, rfl, fun k ↦ k.elim0,
      fun k ↦ by fin_cases k; simp, ?_, fun k ↦ k.elim0⟩
    ext w; simp only [cmjBirthTimeOrd_zero, nonpos_iff_eq_zero, mem_ofPred_eq, mem_range]
    refine ⟨fun hw ↦ ⟨0, ?_⟩, fun ⟨_, hi⟩ ↦ by simp [← hi]⟩
    cases w with
    | nil => rfl
    | cons j u =>
      simp only [clusterBirthTime_cons, (hreg.1 u j).2, add_eq_zero, ENNReal.coe_eq_zero] at hw
      have h0 : pureBirthInterarrival (ω u) 0 ≤ 0 := by
        rw [← hw.2]
        exact Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.mpr (Nat.zero_lt_succ j))
      exact absurd (le_antisymm h0 zero_le) (hreg.1 u 0).1.ne'
  | succ n ih =>
    obtain ⟨v, p, hv0, hord_mono, hbt_eq, hsub_eq, hv_rec⟩ := ih
    let T : ℝ≥0 := (cmjBirthTimeOrd ω n).toNNReal
    have hT_coe : (T : ℝ≥0∞) = cmjBirthTimeOrd ω n :=
      ENNReal.coe_toNNReal (hbt_eq (Fin.last n)).1.ne
    have hFT_eq : {u : List ℕ | clusterBirthTime ω u ≤ (T : ℝ≥0∞)} = Set.range v :=
      hT_coe ▸ hsub_eq
    have hv_inj : Function.Injective v := fun i j hij ↦
      (Fin.strictMono_iff_lt_succ (f := fun k : Fin (n + 1) ↦ cmjBirthTimeOrd ω k.val).mpr
        hord_mono).injective (by simp only [← (hbt_eq i).2, ← (hbt_eq j).2, hij])
    obtain ⟨kChild, uStar, tStar, hk_iff, huStar_mem, hT_lt, hwStar_bt, _, hafter,
      hwStar_not⟩ := hreg.exists_next_sublevel T (hFT_eq ▸ Set.finite_range v)
    obtain ⟨mStar, rfl⟩ := hFT_eq ▸ huStar_mem
    have hk_deg : ∀ m : Fin (n + 1), kChild (v m) = recursivePrefixOutDegree p n m.val := by
      intro m
      let idxSet : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ (p k).val = m.val
      have hcard : idxSet.card = recursivePrefixOutDegree p n m.val := by
        simp [idxSet, recursivePrefixOutDegree_def]
      have hmem_iff : ∀ j : ℕ,
          j :: v m ∈ Set.range v ↔ j < recursivePrefixOutDegree p n m.val := by
        intro j; refine ⟨?_, fun hj ↦ ?_⟩
        · rintro ⟨i, hi⟩
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
          · rw [hv0] at hi; cases hi
          · rw [hv_rec k] at hi; obtain ⟨rfl, hv_eq⟩ := List.cons.inj hi
            have hpkm : (p k).val = m.val := congrArg Fin.val (hv_inj hv_eq)
            rw [← hcard, hpkm, recursivePrefixOutDegree_def]
            refine Finset.card_lt_card ⟨fun r hr ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, idxSet] at hr ⊢; exact hr.2,
              fun hsub ↦ ?_⟩
            have hk_not : k ∉ Finset.univ.filter fun r : Fin n ↦ r.val < k.val ∧
                (p r).val = m.val := by
              simp [hpkm]
            exact hk_not (hsub (by simp [idxSet, hpkm]))
        · let k : Fin n := idxSet.orderEmbOfFin rfl ⟨j, hcard ▸ hj⟩
          have hpkm : (p k).val = m.val :=
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem idxSet rfl ⟨j, hcard ▸ hj⟩)).2
          refine ⟨k.succ, ?_⟩
          rw [hv_rec k, show v ⟨(p k).val, by have := (p k).isLt; omega⟩ = v m from
            congrArg v (Fin.ext hpkm), hpkm]
          exact congrArg (· :: v m) (recursivePrefixOutDegree_orderEmbOfFin p m.val ⟨j, hcard ▸ hj⟩)
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have hmem : recursivePrefixOutDegree p n m.val :: v m ∈ Set.range v := by
          rw [← hFT_eq]; exact (hk_iff (v m) (recursivePrefixOutDegree p n m.val)).mp
              (not_le.mp hgt)
        rw [hmem_iff] at hmem; exact lt_irrefl _ hmem
      · by_contra hlt
        have hmem : kChild (v m) :: v m ∈ {u | clusterBirthTime ω u ≤ (T : ℝ≥0∞)} := by
          rw [hFT_eq]; exact (hmem_iff (kChild (v m))).mpr (not_le.mp hlt)
        exact lt_irrefl _ ((hk_iff (v m) (kChild (v m))).mpr hmem)
    let wStar : List ℕ := recursivePrefixOutDegree p n mStar.val :: v mStar
    have hwStar_eq' : kChild (v mStar) :: v mStar = wStar := by rw [hk_deg mStar]
    rw [hwStar_eq'] at hwStar_bt hafter hwStar_not
    let S_ins : Finset (List ℕ) := insert wStar (Finset.univ.image v)
    have hord_succ : cmjBirthTimeOrd ω (n + 1) = (tStar : ℝ≥0∞) :=
      cmjBirthTimeOrd_eq_of_sublevel (n + 1) S_ins wStar tStar
        (by rw [Finset.card_insert_of_notMem fun hm ↦ (hFT_eq ▸ hwStar_not) (by simpa using hm),
          Finset.card_image_of_injective _ hv_inj, Finset.card_fin])
        (Finset.mem_insert_self _ _) hwStar_bt (by rw [hafter, hFT_eq]; ext u; simp [S_ins])
    let v' : Fin (n + 2) → List ℕ := Fin.snoc (α := fun _ ↦ List ℕ) v wStar
    let p' : ∀ k : Fin (n + 1), Fin (k.val + 1) :=
      Fin.snoc (α := fun i : Fin (n + 1) ↦ Fin (i.val + 1)) p
        ⟨mStar.val, by simp only [Fin.val_last]; omega⟩
    have hdeg_cast : ∀ {k : ℕ}, k ≤ n → ∀ (j : ℕ),
        recursivePrefixOutDegree p' k j = recursivePrefixOutDegree p k j := by
      intro k hk j; simp only [recursivePrefixOutDegree_def]
      refine Finset.card_bij (fun r hr ↦ (⟨r.val, by
          have := (Finset.mem_filter.mp hr).2.1; omega⟩ : Fin n))
        (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun r hr ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hrc : (⟨r.val, by omega⟩ : Fin n).castSucc = r := Fin.ext rfl
        have hp_eq : p' (⟨r.val, by omega⟩ : Fin n).castSucc = p ⟨r.val, by omega⟩ := by
          dsimp only [p']; exact Fin.snoc_castSucc (α :=
              fun i : Fin (n + 1) ↦ Fin (i.val + 1)) _ p _
        rw [← hrc, hp_eq] at hr; exact hr
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1, ?_⟩, Fin.ext rfl⟩
        dsimp only [p']
        rw [Fin.snoc_castSucc (α := fun i : Fin (n + 1) ↦ Fin (i.val + 1))]; exact hr.2
    refine ⟨v', p', by simp [v', hv0], fun k ↦ ?_, fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
      · exact hord_mono k'
      · simp only [Fin.val_last]; rw [← hT_coe, hord_succ, ENNReal.coe_lt_coe]; exact hT_lt
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
      · simpa [v', Fin.snoc_castSucc] using hbt_eq k'
      · simp [v', Fin.snoc_last, hord_succ, hwStar_bt]
    · rw [hord_succ, hafter, hFT_eq]; ext w; simp only [mem_insert_iff, mem_range, v']
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨Fin.last (n + 1), Fin.snoc_last (α := fun _ ↦ List ℕ) _ _⟩
        · exact ⟨k.castSucc, Fin.snoc_castSucc (α := fun _ ↦ List ℕ) wStar v k⟩
      · rintro ⟨k, rfl⟩; rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
        · exact Or.inr ⟨k', (Fin.snoc_castSucc (α := fun _ ↦ List ℕ) wStar v k').symm⟩
        · exact Or.inl (Fin.snoc_last (α := fun _ ↦ List ℕ) _ _)
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
      · have hp'_cast : p' k'.castSucc = p k' := by
          dsimp only [p']; exact Fin.snoc_castSucc (α :=
              fun i : Fin (n + 1) ↦ Fin (i.val + 1)) _ p k'
        have hv'_par : v' ⟨(p' k'.castSucc).val, by
            simp only [hp'_cast, Fin.val_castSucc]; have := (p k').isLt; omega⟩ =
            v ⟨(p k').val, by have := (p k').isLt; omega⟩ := by
          simp only [hp'_cast]; dsimp only [v']
          exact Fin.snoc_castSucc (α := fun _ ↦ List ℕ) wStar v
            ⟨(p k').val, by have := (p k').isLt; omega⟩
        have hstep_cast : k'.castSucc.succ = k'.succ.castSucc := Fin.ext rfl
        rw [hstep_cast, hv'_par]
        dsimp only [v']
        rw [Fin.snoc_castSucc (α := fun _ ↦ List ℕ) wStar v k'.succ]
        simp only [hp'_cast, Fin.val_castSucc]; rw [hdeg_cast (by omega) _, hv_rec k']
      · have hp'_last : p' (Fin.last n) = ⟨mStar.val, by simp only [Fin.val_last]; omega⟩ := by
          dsimp only [p']; exact Fin.snoc_last (α := fun i : Fin (n + 1) ↦ Fin (i.val + 1)) _ _
        have hv'_par : v' ⟨(p' (Fin.last n)).val, by
            simp only [hp'_last, Fin.val_last]; omega⟩ = v mStar := by
          simp only [hp'_last]; dsimp only [v']
          exact Fin.snoc_castSucc (α := fun _ ↦ List ℕ) wStar v mStar
        rw [Fin.succ_last, hv'_par]
        dsimp only [v']
        rw [Fin.snoc_last (α := fun _ ↦ List ℕ) wStar v]
        simp only [hp'_last, Fin.val_last]; rw [hdeg_cast le_rfl _]

/-- On a regular CMJ configuration `ω`, for every `n : ℕ` there exists a unique Ulam–Harris node
`u : List ℕ` whose birth time `clusterBirthTime ω u` equals the `n`-th chronological birth time
`cmjBirthTimeOrd ω n`. -/
theorem existsUnique_clusterBirthTime_eq_cmjBirthTimeOrd {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) (n : ℕ) :
    ∃! u : List ℕ, clusterBirthTime ω u = cmjBirthTimeOrd ω n := by
  obtain ⟨v, _, _, _, hbt_eq, _, _⟩ := hreg.exists_chronological_prefix n
  exact ⟨v (Fin.last n), (hbt_eq (Fin.last n)).2,
    fun u hu ↦ hreg.2.2 (hu.trans (hbt_eq (Fin.last n)).2.symm)⟩

/-- The `n`-th chronologically born Ulam–Harris vertex `cmjChronVertex ω n` on a regular CMJ
configuration `ω` (defaulting to `[]` off `IsRegularCMJConfig ω`). -/
def cmjChronVertex (ω : List ℕ → Measure ℝ≥0) (n : ℕ) : List ℕ := by
  classical
  exact if h : IsRegularCMJConfig ω then
    Classical.choose (existsUnique_clusterBirthTime_eq_cmjBirthTimeOrd h n).exists
  else []

/-- Definitional unfolding of `cmjChronVertex`. -/
theorem cmjChronVertex_def (ω : List ℕ → Measure ℝ≥0) (n : ℕ) :
    cmjChronVertex ω n = by
      classical
      exact if h : IsRegularCMJConfig ω then
        Classical.choose (existsUnique_clusterBirthTime_eq_cmjBirthTimeOrd h n).exists
      else [] := (rfl)

/-- On a regular CMJ configuration `ω`,
`clusterBirthTime ω (cmjChronVertex ω n) = cmjBirthTimeOrd ω n`. -/
@[simp] theorem clusterBirthTime_cmjChronVertex {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) (n : ℕ) :
    clusterBirthTime ω (cmjChronVertex ω n) = cmjBirthTimeOrd ω n := by
  classical
  rw [cmjChronVertex_def]; simp only [hreg, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_clusterBirthTime_eq_cmjBirthTimeOrd hreg n).exists

/-- Characterization of `cmjChronVertex ω n = u` on a regular CMJ configuration `ω`. -/
theorem cmjChronVertex_eq_iff {ω : List ℕ → Measure ℝ≥0} (hreg : IsRegularCMJConfig ω)
    (n : ℕ) (u : List ℕ) :
    cmjChronVertex ω n = u ↔ clusterBirthTime ω u = cmjBirthTimeOrd ω n :=
  ⟨fun h ↦ h ▸ clusterBirthTime_cmjChronVertex hreg n,
    fun h ↦ hreg.2.2 ((clusterBirthTime_cmjChronVertex hreg n).trans h.symm)⟩

/-- The `0`-th chronological vertex is always the immigrant root `[]`. -/
@[simp] theorem cmjChronVertex_zero (ω : List ℕ → Measure ℝ≥0) :
    cmjChronVertex ω 0 = [] := by
  classical
  by_cases hreg : IsRegularCMJConfig ω
  · exact (cmjChronVertex_eq_iff hreg 0 []).mpr (by simp)
  · rw [cmjChronVertex_def]; simp [hreg]

/-- On a regular CMJ configuration `ω`, every chronological birth time `cmjBirthTimeOrd ω n` is
finite. -/
theorem cmjBirthTimeOrd_lt_top {ω : List ℕ → Measure ℝ≥0} (hreg : IsRegularCMJConfig ω) (n : ℕ) :
    cmjBirthTimeOrd ω n < ∞ := by
  rw [← clusterBirthTime_cmjChronVertex hreg n]; exact hreg.2.1 _

/-- On a regular CMJ configuration `ω`, `n ↦ cmjBirthTimeOrd ω n` is strictly increasing. -/
theorem cmjBirthTimeOrd_strictMono {ω : List ℕ → Measure ℝ≥0} (hreg : IsRegularCMJConfig ω) :
    StrictMono (cmjBirthTimeOrd ω) :=
  strictMono_nat_of_lt_succ fun n ↦
    (hreg.exists_chronological_prefix (n + 1)).choose_spec.choose_spec.2.1 (Fin.last n)

/-- On a regular CMJ configuration `ω`, every chronological birth time `cmjBirthTimeOrd ω n` is
strictly less than `cmjExplosionTime ω`. -/
theorem cmjBirthTimeOrd_lt_cmjExplosionTime {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) (n : ℕ) :
    cmjBirthTimeOrd ω n < cmjExplosionTime ω := by
  rw [cmjExplosionTime_def]
  exact ((cmjBirthTimeOrd_strictMono hreg) (Nat.lt_succ_self n)).trans_le
    (le_iSup (cmjBirthTimeOrd ω) (n + 1))

/-- On a regular CMJ configuration `ω`, `n ↦ cmjChronVertex ω n` is injective. -/
theorem cmjChronVertex_injective {ω : List ℕ → Measure ℝ≥0} (hreg : IsRegularCMJConfig ω) :
    Function.Injective (cmjChronVertex ω) := fun m n h ↦
  (cmjBirthTimeOrd_strictMono hreg).injective
    (by rw [← clusterBirthTime_cmjChronVertex hreg m, ← clusterBirthTime_cmjChronVertex hreg n, h])

/-- On a regular CMJ configuration `ω`, the sublevel set
`{u | clusterBirthTime ω u ≤ cmjBirthTimeOrd ω n}` equals
`(Finset.range (n + 1)).image (cmjChronVertex ω)`. -/
theorem setOf_clusterBirthTime_le_cmjBirthTimeOrd {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) (n : ℕ) :
    {u : List ℕ | clusterBirthTime ω u ≤ cmjBirthTimeOrd ω n} =
      (Finset.range (n + 1)).image (cmjChronVertex ω) := by
  obtain ⟨v, _, _, _, hbt_eq, hsub_eq, _⟩ := hreg.exists_chronological_prefix n
  have hv_eq : ∀ k : Fin (n + 1), v k = cmjChronVertex ω k.val := fun k ↦
    ((cmjChronVertex_eq_iff hreg k.val (v k)).mpr (hbt_eq k).2).symm
  rw [hsub_eq]; ext u
  simp only [mem_range, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.val, k.isLt, by rw [← hv_eq k, hk]⟩,
    fun ⟨m, hm, hm_eq⟩ ↦ ⟨⟨m, hm⟩, by rw [hv_eq ⟨m, hm⟩, hm_eq]⟩⟩

/-- On a regular CMJ configuration `ω`, `n ↦ cmjChronVertex ω n` is a bijection from `ℕ` onto the
pre-explosion vertex set `{u : List ℕ | clusterBirthTime ω u < cmjExplosionTime ω}`. -/
theorem bijOn_cmjChronVertex {ω : List ℕ → Measure ℝ≥0} (hreg : IsRegularCMJConfig ω) :
    Set.BijOn (cmjChronVertex ω) Set.univ
      {u : List ℕ | clusterBirthTime ω u < cmjExplosionTime ω} := by
  refine ⟨fun n _ ↦ ?_, (cmjChronVertex_injective hreg).injOn, fun u hu ↦ ?_⟩
  · simp only [mem_ofPred_eq, clusterBirthTime_cmjChronVertex hreg n]
    exact cmjBirthTimeOrd_lt_cmjExplosionTime hreg n
  · simp only [mem_ofPred_eq, cmjExplosionTime_def, lt_iSup_iff] at hu; obtain ⟨n, hn⟩ := hu
    have hmem : u ∈ ((Finset.range (n + 1)).image (cmjChronVertex ω) : Set (List ℕ)) := by
      rw [← setOf_clusterBirthTime_le_cmjBirthTimeOrd hreg n]; exact hn.le
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
    exact ⟨k, Set.mem_univ k, hk⟩

/-- On a regular CMJ configuration `ω`, there exists a unique parent index `m : Fin (n + 1)` such
that `cmjChronVertex ω (n + 1)` is a child of `cmjChronVertex ω m`. -/
theorem existsUnique_cmjChronParent_step {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) (n : ℕ) :
    ∃! m : Fin (n + 1), ∃ j : ℕ, cmjChronVertex ω (n + 1) = j :: cmjChronVertex ω m.val := by
  obtain ⟨v, p, _, _, hbt_eq, _, hv_rec⟩ := hreg.exists_chronological_prefix (n + 1)
  have hv_eq : ∀ k : Fin (n + 2), v k = cmjChronVertex ω k.val := fun k ↦
    ((cmjChronVertex_eq_iff hreg k.val (v k)).mpr (hbt_eq k).2).symm
  let m₀ : Fin (n + 1) := p (Fin.last n)
  have hstep_last : cmjChronVertex ω (n + 1) =
      recursivePrefixOutDegree p n m₀.val :: cmjChronVertex ω m₀.val := by
    have h1 := hv_rec (Fin.last n)
    have h2 : v (Fin.last n).succ = cmjChronVertex ω (n + 1) := by
      rw [hv_eq (Fin.last n).succ]; simp [Fin.val_last]
    rw [h2, hv_eq] at h1; simpa [m₀, Fin.val_last] using h1
  refine ⟨m₀, ⟨recursivePrefixOutDegree p n m₀.val, hstep_last⟩, fun m ⟨j, hj⟩ ↦ ?_⟩
  exact Fin.ext (cmjChronVertex_injective hreg (List.cons.inj (hj.symm.trans hstep_last)).2)

/-- Chronological parent map `cmjChronParent : (List ℕ → Measure ℝ≥0) → RecursiveParentSeq`
assigning to each step `n : ℕ` the unique index `m ≤ n` whose birth vertex `cmjChronVertex ω m`
is the parent of `cmjChronVertex ω (n + 1)` on regular configurations (and `0` otherwise). -/
def cmjChronParent (ω : List ℕ → Measure ℝ≥0) : RecursiveParentSeq := fun n ↦ by
  classical
  exact if h : IsRegularCMJConfig ω then
    Classical.choose (existsUnique_cmjChronParent_step h n).exists
  else 0

/-- Definitional unfolding of `cmjChronParent`. -/
theorem cmjChronParent_def (ω : List ℕ → Measure ℝ≥0) :
    cmjChronParent ω = fun n ↦ by
      classical
      exact if h : IsRegularCMJConfig ω then
        Classical.choose (existsUnique_cmjChronParent_step h n).exists
      else 0 := (rfl)

/-- On a regular CMJ configuration `ω`, `cmjChronVertex ω (n + 1)` is the child of
`cmjChronVertex ω (cmjChronParent ω n)` indexed by `recursiveOutDegree (cmjChronParent ω) n _`. -/
theorem cmjChronVertex_succ {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) (n : ℕ) :
    cmjChronVertex ω (n + 1) =
      recursiveOutDegree (cmjChronParent ω) n (cmjChronParent ω n).val ::
        cmjChronVertex ω (cmjChronParent ω n).val := by
  classical
  obtain ⟨v, p, _, _, hbt_eq, _, hv_rec⟩ := hreg.exists_chronological_prefix (n + 1)
  have hv_eq : ∀ k : Fin (n + 2), v k = cmjChronVertex ω k.val := fun k ↦
    ((cmjChronVertex_eq_iff hreg k.val (v k)).mpr (hbt_eq k).2).symm
  have hp_eq : ∀ k : Fin (n + 1), cmjChronParent ω k.val = p k := fun k ↦ by
    have hspec : ∃ j : ℕ, cmjChronVertex ω (k.val + 1) =
        j :: cmjChronVertex ω (cmjChronParent ω k.val).val := by
      rw [cmjChronParent_def]; dsimp only; simp only [hreg, ↓reduceDIte]
      exact Classical.choose_spec (existsUnique_cmjChronParent_step hreg k.val).exists
    have hstep : cmjChronVertex ω (k.val + 1) =
        recursivePrefixOutDegree p k.val (p k).val :: cmjChronVertex ω (p k).val := by
      have h1 := hv_rec k; rw [hv_eq k.succ, hv_eq] at h1; simpa using h1
    obtain ⟨j, hj⟩ := hspec
    exact Fin.ext (cmjChronVertex_injective hreg (List.cons.inj (hj.symm.trans hstep)).2)
  have hp_last : cmjChronParent ω n = p (Fin.last n) := hp_eq (Fin.last n)
  have hdeg_eq : recursiveOutDegree (cmjChronParent ω) n (cmjChronParent ω n).val =
      recursivePrefixOutDegree p n (p (Fin.last n)).val := by
    rw [hp_last, recursiveOutDegree_def, recursivePrefixOutDegree_def]; simp only [Fin.val_last]
    refine Finset.card_bij
      (fun (k : ℕ) hk ↦ (⟨k, Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)⟩ :
        Fin (n + 1)))
      (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.mk.inj h) (fun k hk ↦ ?_)
    · obtain ⟨hkr, hkm⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hkr,
        (congrArg Fin.val (hp_eq ⟨k, Nat.lt_succ_of_lt (Finset.mem_range.mp hkr)⟩)).symm.trans hkm⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1,
        (congrArg Fin.val (hp_eq k)).trans hk.2⟩, rfl⟩
  rw [hdeg_eq, hp_last]
  have h1 := hv_rec (Fin.last n); rw [hv_eq (Fin.last n).succ, hv_eq] at h1
  simpa [Fin.val_last] using h1

/-- Characterization of `cmjChronParent ω n = m` on a regular CMJ configuration `ω`. -/
theorem cmjChronParent_eq_iff {ω : List ℕ → Measure ℝ≥0} (hreg : IsRegularCMJConfig ω)
    (n : ℕ) (m : Fin (n + 1)) :
    cmjChronParent ω n = m ↔
      cmjChronVertex ω (n + 1) =
        recursiveOutDegree (cmjChronParent ω) n m.val :: cmjChronVertex ω m.val :=
  ⟨fun h ↦ h ▸ cmjChronVertex_succ hreg n, fun h ↦ Fin.ext (cmjChronVertex_injective hreg
    (List.cons.inj ((cmjChronVertex_succ hreg n).symm.trans h)).2)⟩

private def recursivePrefixWordAux {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) : ℕ → List ℕ :=
  Nat.strongRec fun i ih ↦ match i with
    | 0 => []
    | n + 1 =>
      if hn : n < N then
        let k : Fin N := ⟨n, hn⟩
        recursivePrefixOutDegree m n (m k).val :: ih (m k).val (by have := (m k).isLt; omega)
      else []

/-- Deterministic Ulam–Harris word sequence `(u_0, ..., u_N)` generated by a finite parent prefix
`m : ∀ n : Fin N, Fin (n.1 + 1)`, defined recursively by `u_0 = []` and
`u_{n + 1} = recursivePrefixOutDegree m n (m n).1 :: u_{m n}`. -/
def recursivePrefixWord {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) (i : Fin (N + 1)) : List ℕ :=
  recursivePrefixWordAux m i.val

@[simp] theorem recursivePrefixWord_zero {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) :
    recursivePrefixWord m 0 = [] := by
  simp only [recursivePrefixWord, Fin.val_zero]; rw [recursivePrefixWordAux, Nat.strongRec_eq]

theorem recursivePrefixWord_succ {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) (k : Fin N) :
    recursivePrefixWord m k.succ =
      recursivePrefixOutDegree m k.val (m k).val ::
        recursivePrefixWord m ⟨(m k).val, by have := (m k).isLt; omega⟩ := by
  simp only [recursivePrefixWord, Fin.val_succ]
  conv_lhs => unfold recursivePrefixWordAux; rw [Nat.strongRec_eq]
  simp [k.isLt]; rfl

/-- Restricting a parent prefix `p` of length `N + 1` to its first `N` entries preserves prefix
out-degrees up to step `n ≤ N`. -/
theorem recursivePrefixOutDegree_castSucc' {N : ℕ}
    (p : ∀ k : Fin (N + 1), Fin (k.val + 1)) {n : ℕ} (hn : n ≤ N) (m : ℕ) :
    recursivePrefixOutDegree (fun k : Fin N ↦ p k.castSucc) n m =
      recursivePrefixOutDegree p n m := by
  simp only [recursivePrefixOutDegree_def]
  refine Finset.card_bij (fun k _ ↦ k.castSucc)
    (fun k hk ↦ by simpa using hk) (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact ⟨⟨k.val, Nat.lt_of_lt_of_le hk.1 hn⟩, by simp [hk.1, hk.2], rfl⟩

private lemma recursivePrefixWord_castSucc {N : ℕ} (m : ∀ n : Fin (N + 1), Fin (n.val + 1))
    (i : Fin (N + 1)) :
    recursivePrefixWord (fun n : Fin N ↦ m n.castSucc) i = recursivePrefixWord m i.castSucc := by
  rcases i with ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact (recursivePrefixWord_zero _).trans (recursivePrefixWord_zero m).symm
    | succ k =>
      let kf : Fin N := ⟨k, by omega⟩
      have hk_lt : (m kf.castSucc).val < k + 1 := by
        have := (m kf.castSucc).isLt; simp only [Fin.val_castSucc] at this; omega
      have hsub := ih (m kf.castSucc).val hk_lt (by omega)
      change recursivePrefixWord (fun n : Fin N ↦ m n.castSucc) kf.succ =
        recursivePrefixWord m kf.castSucc.succ
      rw [recursivePrefixWord_succ, recursivePrefixWord_succ]
      simp only [kf, Fin.val_castSucc]
      rw [recursivePrefixOutDegree_castSucc' m (by omega) _]
      exact congrArg (_ :: ·) hsub

/-- Prefix out-degree of `j` strictly increases after any step `k < n` with parent `j`. -/
theorem recursivePrefixOutDegree_lt_of_eq {N : ℕ}
    (m : ∀ n : Fin N, Fin (n.val + 1)) {k : Fin N} {n : ℕ} (hkn : k.val < n)
    {j : ℕ} (hmk : (m k).val = j) :
    recursivePrefixOutDegree m k.val j < recursivePrefixOutDegree m n j := by
  simp only [recursivePrefixOutDegree_def]
  refine Finset.card_lt_card ⟨fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact ⟨hs.1.trans hkn, hs.2⟩,
    fun hsub ↦ ?_⟩
  have hk_not : k ∉ Finset.univ.filter fun s : Fin N ↦ s.val < k.val ∧ (m s).val = j := by simp
  exact hk_not (hsub (by simp [hkn, hmk]))

/-- The deterministic Ulam–Harris word map `recursivePrefixWord m : Fin (N + 1) → List ℕ` is
injective. -/
theorem recursivePrefixWord_injective {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) :
    Function.Injective (recursivePrefixWord m) := by
  induction N with
  | zero => intro i j _; exact Fin.ext (by omega)
  | succ N ih =>
    let m' : ∀ n : Fin N, Fin (n.val + 1) := fun n ↦ m n.castSucc
    have hcast : ∀ i : Fin (N + 1), recursivePrefixWord m i.castSucc = recursivePrefixWord m' i :=
      fun i ↦ (recursivePrefixWord_castSucc m i).symm
    have hnot_last : ∀ i : Fin (N + 1),
        recursivePrefixWord m (Fin.last (N + 1)) ≠ recursivePrefixWord m i.castSucc := by
      intro i heq
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · have h1 : recursivePrefixWord m (Fin.last N).succ = recursivePrefixWord m 0 := heq
        rw [recursivePrefixWord_succ, recursivePrefixWord_zero] at h1; cases h1
      · have h1 : recursivePrefixWord m (Fin.last N).succ = recursivePrefixWord m k.castSucc.succ :=
          heq
        rw [recursivePrefixWord_succ, recursivePrefixWord_succ] at h1
        obtain ⟨hdeg, hpar⟩ := List.cons.inj h1
        have hpar_eq : (m (Fin.last N)).val = (m k.castSucc).val := congrArg Fin.val
          (ih m' (a₁ := ⟨(m (Fin.last N)).val, (m (Fin.last N)).isLt⟩)
            (a₂ := ⟨(m k.castSucc).val, by have := (m k.castSucc).isLt; omega⟩)
            (by rw [← hcast, ← hcast]; exact hpar))
        simp only [Fin.val_last, Fin.val_castSucc, hpar_eq] at hdeg
        exact absurd hdeg (recursivePrefixOutDegree_lt_of_eq m (k := k.castSucc) k.isLt rfl).ne'
    intro a b hab
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
      · rw [hcast, hcast] at hab; exact congrArg Fin.castSucc (ih m' hab)
      · exact absurd hab.symm (hnot_last a')
    · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
      · exact absurd hab (hnot_last b')
      · rfl

private lemma cmjChronVertex_eq_recursivePrefixWord {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) {N : ℕ} {m : ∀ n : Fin N, Fin (n.val + 1)}
    (hm : ∀ n : Fin N, cmjChronParent ω n.val = m n) (i : Fin (N + 1)) :
    cmjChronVertex ω i.val = recursivePrefixWord m i := by
  rcases i with ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact (cmjChronVertex_zero ω).trans (recursivePrefixWord_zero m).symm
    | succ n =>
      let nf : Fin N := ⟨n, by omega⟩
      have hih := ih (m nf).val (by have := (m nf).isLt; omega) (by omega)
      have hdeg : recursiveOutDegree (cmjChronParent ω) n (m nf).val =
          recursivePrefixOutDegree m n (m nf).val := by
        rw [recursiveOutDegree_eq_recursivePrefixOutDegree (cmjChronParent ω)
          (n := n) (N := N) (by omega) _]
        simp only [recursivePrefixOutDegree_def]
        exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ by simp only [hm k])
      change cmjChronVertex ω (nf.val + 1) = recursivePrefixWord m nf.succ
      rw [cmjChronVertex_succ hreg n, hm nf, hdeg, hih, recursivePrefixWord_succ m nf]

/-- **Finite-prefix cylinder characterization** of the chronological parent trajectory on a
regular CMJ configuration `ω`: `(cmjChronParent ω 0, ..., cmjChronParent ω (N - 1)) = m` holds
if and only if the generated words `u_n = recursivePrefixWord m n` have strictly increasing birth
times and every candidate next child `u_j · deg_N^+(m, j)` (`0 ≤ j ≤ N`) is born strictly after
`u_N`. -/
theorem cmjChronParent_prefix_eq_iff {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) (N : ℕ) (m : ∀ n : Fin N, Fin (n.val + 1)) :
    (∀ n : Fin N, cmjChronParent ω n.val = m n) ↔
      (∀ n : Fin N,
        clusterBirthTime ω (recursivePrefixWord m n.castSucc) <
          clusterBirthTime ω (recursivePrefixWord m n.succ)) ∧
      ∀ j : Fin (N + 1),
        clusterBirthTime ω (recursivePrefixWord m (Fin.last N)) <
          clusterBirthTime ω
            (recursivePrefixOutDegree m N j.val :: recursivePrefixWord m j) := by
  let u : Fin (N + 1) → List ℕ := recursivePrefixWord m
  constructor
  · intro hm
    have hv : ∀ i : Fin (N + 1), cmjChronVertex ω i.val = u i :=
      cmjChronVertex_eq_recursivePrefixWord hreg hm
    refine ⟨fun n ↦ ?_, fun j ↦ ?_⟩
    · change clusterBirthTime ω (u n.castSucc) < clusterBirthTime ω (u n.succ)
      rw [← hv n.castSucc, ← hv n.succ, clusterBirthTime_cmjChronVertex hreg,
        clusterBirthTime_cmjChronVertex hreg]
      exact (cmjBirthTimeOrd_strictMono hreg) (Nat.lt_succ_self n.val)
    · change clusterBirthTime ω (u (Fin.last N)) <
        clusterBirthTime ω (recursivePrefixOutDegree m N j.val :: u j)
      rw [← hv (Fin.last N), clusterBirthTime_cmjChronVertex hreg]
      by_contra hle
      have hmem : recursivePrefixOutDegree m N j.val :: u j ∈
          ((Finset.range (N + 1)).image (cmjChronVertex ω) : Set (List ℕ)) := by
        rw [← setOf_clusterBirthTime_le_cmjBirthTimeOrd hreg N]; exact not_lt.mp hle
      obtain ⟨r, hr_rng, hr_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
      let rf : Fin (N + 1) := ⟨r, Finset.mem_range.mp hr_rng⟩
      rw [hv rf] at hr_eq
      rcases Fin.eq_zero_or_eq_succ rf with hrf0 | ⟨k, hrfk⟩
      · rw [hrf0] at hr_eq; simp [u] at hr_eq
      · dsimp only [u] at hr_eq; rw [hrfk, recursivePrefixWord_succ] at hr_eq
        obtain ⟨hdeg, hpar⟩ := List.cons.inj hr_eq
        have hk_par : (m k).val = j.val := congrArg Fin.val (recursivePrefixWord_injective m hpar)
        rw [hk_par] at hdeg
        exact absurd hdeg (recursivePrefixOutDegree_lt_of_eq m k.isLt hk_par).ne
  · rintro ⟨hchain, hbound⟩
    have hu_mono : StrictMono fun i : Fin (N + 1) ↦ clusterBirthTime ω (u i) :=
      Fin.strictMono_iff_lt_succ.mpr hchain
    have h0_mem : [] ∈ Set.range u := ⟨0, recursivePrefixWord_zero m⟩
    have hout_gt : ∀ w ∉ Set.range u,
        clusterBirthTime ω (u (Fin.last N)) < clusterBirthTime ω w := by
      intro w hw; obtain ⟨q, c, hw_eq, hcu_not⟩ := exists_decomp_longestSuffixIn h0_mem hw
      obtain ⟨j, hj⟩ := longestSuffixIn_mem h0_mem w; rw [← hj] at hw_eq hcu_not
      have hdeg_le : recursivePrefixOutDegree m N j.val ≤ c := by
        by_contra hlt
        let idxSet : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ (m k).val = j.val
        have hcard : idxSet.card = recursivePrefixOutDegree m N j.val := by
          simp [idxSet, recursivePrefixOutDegree_def]
        let k : Fin N := idxSet.orderEmbOfFin rfl ⟨c, hcard ▸ not_le.mp hlt⟩
        have hkm : (m k).val = j.val :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem idxSet rfl ⟨c, hcard ▸ not_le.mp hlt⟩)).2
        apply hcu_not; refine ⟨k.succ, ?_⟩; dsimp only [u]
        rw [recursivePrefixWord_succ,
          show recursivePrefixWord m ⟨(m k).val, by have := (m k).isLt; omega⟩ =
            recursivePrefixWord m j from congrArg (recursivePrefixWord m) (Fin.ext hkm), hkm]
        exact congrArg (· :: recursivePrefixWord m j)
          (recursivePrefixOutDegree_orderEmbOfFin m j.val ⟨c, hcard ▸ not_le.mp hlt⟩)
      rw [hw_eq]; exact (hbound j).trans_le
        (((hreg.clusterBirthTime_cons_strictMono (u j)).monotone hdeg_le).trans
          (clusterBirthTime_le_of_suffix ω ⟨q, rfl⟩))
    have hsub_u : ∀ i : Fin (N + 1),
        {w : List ℕ | clusterBirthTime ω w ≤ clusterBirthTime ω (u i)} =
          (Finset.Iic i).image u := by
      intro i; ext w
      simp only [mem_ofPred_eq, Finset.coe_image, Finset.coe_Iic, mem_image, mem_Iic]
      refine ⟨fun hw ↦ ?_, fun ⟨r, hri, hru⟩ ↦ hru ▸ hu_mono.monotone hri⟩
      by_cases hwu : w ∈ Set.range u
      · obtain ⟨r, rfl⟩ := hwu; exact ⟨r, hu_mono.le_iff_le.mp hw, rfl⟩
      · exact absurd ((hout_gt w hwu).trans_le hw) (not_lt.mpr (hu_mono.monotone (Fin.le_last i)))
    have hv_eq : ∀ i : Fin (N + 1), cmjChronVertex ω i.val = u i := by
      intro i; let ti : ℝ≥0 := (clusterBirthTime ω (u i)).toNNReal
      have hti_coe : (ti : ℝ≥0∞) = clusterBirthTime ω (u i) :=
        ENNReal.coe_toNNReal (hreg.2.1 (u i)).ne
      rw [cmjChronVertex_eq_iff hreg i.val (u i), ← hti_coe]
      exact (cmjBirthTimeOrd_eq_of_sublevel i.val ((Finset.Iic i).image u) (u i) ti
        (by rw [Finset.card_image_of_injective _ (recursivePrefixWord_injective m), Fin.card_Iic])
        (Finset.mem_image_of_mem u (Finset.mem_Iic.mpr le_rfl))
        hti_coe.symm (hti_coe ▸ hsub_u i)).symm
    intro n
    have h1 : recursiveOutDegree (cmjChronParent ω) n.val (cmjChronParent ω n.val).val ::
        cmjChronVertex ω (cmjChronParent ω n.val).val =
        recursivePrefixOutDegree m n.val (m n).val :: cmjChronVertex ω (m n).val := by
      rw [← cmjChronVertex_succ hreg n.val,
        show cmjChronVertex ω (n.val + 1) = u n.succ by simpa [Fin.val_succ] using hv_eq n.succ,
        hv_eq ⟨(m n).val, by have := (m n).isLt; omega⟩]
      exact recursivePrefixWord_succ m n
    exact Fin.ext (cmjChronVertex_injective hreg (List.cons.inj h1).2)

/-- Measurability of the chronological parent map `cmjChronParent` into `RecursiveParentSeq`. -/
@[fun_prop] theorem measurable_cmjChronParent : Measurable cmjChronParent := by
  refine measurable_recursiveParentSeq_of_cylinder fun N m ↦ ?_
  have heq : cmjChronParent ⁻¹' {ρ : RecursiveParentSeq | ∀ n : Fin N, ρ n.val = m n} =
      ({ω : List ℕ → Measure ℝ≥0 | IsRegularCMJConfig ω} ∩
        ((⋂ n : Fin N, {ω | clusterBirthTime ω (recursivePrefixWord m n.castSucc) <
          clusterBirthTime ω (recursivePrefixWord m n.succ)}) ∩
        (⋂ j : Fin (N + 1), {ω | clusterBirthTime ω (recursivePrefixWord m (Fin.last N)) <
          clusterBirthTime ω
            (recursivePrefixOutDegree m N j.val :: recursivePrefixWord m j)}))) ∪
      ({ω : List ℕ → Measure ℝ≥0 | IsRegularCMJConfig ω}ᶜ ∩
        {_ω : List ℕ → Measure ℝ≥0 | ∀ n : Fin N, (0 : Fin (n.val + 1)) = m n}) := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff]
    by_cases hreg : IsRegularCMJConfig ω
    · simp only [hreg, true_and, not_true_eq_false, false_and, or_false]
      exact cmjChronParent_prefix_eq_iff hreg N m
    · simp only [hreg, false_and, not_false_eq_true, true_and, false_or]
      refine forall_congr' fun n ↦ ?_
      rw [cmjChronParent_def]; dsimp only; simp only [hreg, ↓reduceDIte]
  rw [heq]
  refine (measurableSet_isRegularCMJConfig.inter
    ((MeasurableSet.iInter fun n ↦
      measurableSet_lt (measurable_clusterBirthTime _) (measurable_clusterBirthTime _)).inter
    (MeasurableSet.iInter fun j ↦
      measurableSet_lt (measurable_clusterBirthTime _) (measurable_clusterBirthTime _)))).union
    (measurableSet_isRegularCMJConfig.compl.inter ?_)
  by_cases h0 : ∀ n : Fin N, (0 : Fin (n.val + 1)) = m n
  · convert MeasurableSet.univ; simp [h0]
  · convert MeasurableSet.empty; simp [h0]

/-- Rooted graph isomorphism `recursiveTreeGraph (cmjChronParent ω) ≃g cmjGenealogicalGraph V(ω)`
sending `n : ℕ` to `cmjChronVertex ω n` on any regular CMJ configuration `ω`. -/
def cmjChronGraphIso {ω : List ℕ → Measure ℝ≥0} (hreg : IsRegularCMJConfig ω) :
    recursiveTreeGraph (cmjChronParent ω) ≃g
      cmjGenealogicalGraph {u : List ℕ | clusterBirthTime ω u < cmjExplosionTime ω} where
  toEquiv := (Equiv.Set.univ ℕ).symm.trans ((bijOn_cmjChronVertex hreg).equiv (cmjChronVertex ω))
  map_rel_iff' {a b} := by
    change (cmjGenealogicalGraph _).Adj
      ⟨cmjChronVertex ω a, (bijOn_cmjChronVertex hreg).mapsTo (Set.mem_univ a)⟩
      ⟨cmjChronVertex ω b, (bijOn_cmjChronVertex hreg).mapsTo (Set.mem_univ b)⟩ ↔
      (recursiveTreeGraph (cmjChronParent ω)).Adj a b
    simp only [cmjGenealogicalGraph_adj, recursiveTreeGraph_adj]
    have hstep_adj : ∀ (x y : ℕ),
        (∃ j : ℕ, cmjChronVertex ω y = j :: cmjChronVertex ω x) ↔
          ∃ k : ℕ, x = (cmjChronParent ω k).val ∧ y = k + 1 := by
      intro x y; refine ⟨?_, ?_⟩
      · rintro ⟨j, hj⟩; cases y with
        | zero => rw [cmjChronVertex_zero] at hj; cases hj
        | succ k => exact ⟨k, cmjChronVertex_injective hreg
            (List.cons.inj (hj.symm.trans (cmjChronVertex_succ hreg k))).2, rfl⟩
      · rintro ⟨k, rfl, rfl⟩
        exact ⟨recursiveOutDegree (cmjChronParent ω) k (cmjChronParent ω k).val,
          cmjChronVertex_succ hreg k⟩
    exact or_congr (hstep_adj a b) (hstep_adj b a)

@[simp] theorem cmjChronGraphIso_apply {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) (n : ℕ) :
    (cmjChronGraphIso hreg n).val = cmjChronVertex ω n := by
        simp [cmjChronGraphIso, Set.BijOn.equiv]

theorem cmjChronGraphIso_zero {ω : List ℕ → Measure ℝ≥0}
    (hreg : IsRegularCMJConfig ω) :
    (cmjChronGraphIso hreg 0).val = [] := by simp [cmjChronGraphIso, Set.BijOn.equiv]


end PaperLib.ProbabilityTheory
