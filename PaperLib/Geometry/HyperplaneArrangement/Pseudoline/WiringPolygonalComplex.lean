module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CellularDecomposition
public import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polygonal Complex Skeleton of Projective Wiring Diagrams

This module constructs the finite polygonal complex
`PaperLib.LineArrangement.wiringPolygonalComplex W` cellulating any projective wiring diagram
`W : LineArrangement.WiringDiagram n` over its Serre one-skeleton
`PaperLib.LineArrangement.wiringGraph W`, establishes that every face has at least `3` sides with
no repeated darts, and proves the exact face count formula
`PaperLib.LineArrangement.card_wiringFace`, unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.LineArrangement.WiringFace`, `PaperLib.LineArrangement.wiringFaceDarts`: the five
  topological face types (`topFace`, `bottomFace`, `leftGap`, `rightGap`, `innerGap`) and their
  cyclic boundary dart lists.
- `PaperLib.LineArrangement.wiringPolygonalComplex`: the finite polygonal complex over
  `wiringGraph W`.

## Main results

- `PaperLib.LineArrangement.three_le_wiringFaceDarts_length`,
  `PaperLib.LineArrangement.nodup_wiringFaceDarts`: every face boundary has at least `3` distinct
  darts.
- `PaperLib.LineArrangement.sideCount_eq_card_face_mem`,
  `PaperLib.LineArrangement.card_wiringFace`: face-incidence characterization of `sideCount` and
  total face count formula.

## References

- B. Grünbaum, *Arrangements and Spreads*, CBMS Reg. Conf. Ser. Math. 10, AMS, 1972.
- J. E. Goodman and R. Pollack, *Semispaces of configurations, cell complexes of arrangements*,
  J. Combin. Theory Ser. A 37 (1984), 257–293.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open LineArrangement TauCeti

namespace PaperLib.LineArrangement

section PathChainAndListHelpers

private def IsPathChain (Γ : SerreGraph.{0, 0}) (A B : Γ.V) (L : List Γ.E) : Prop :=
  (L = [] → A = B) ∧
    (∀ h : L ≠ [], Γ.src (L.head h) = A) ∧
    (∀ h : L ≠ [], Γ.tgt (L.getLast h) = B) ∧
    (∀ (k : ℕ) (hk : k + 1 < L.length), Γ.tgt L[k] = Γ.src L[k + 1])

private lemma list_getElem_congr {α : Type*} {L : List α} {i j : ℕ}
    (hij : i = j) (hi : i < L.length) (hj : j < L.length) : L[i] = L[j] := by
  subst hij; rfl

private lemma isPathChain_singleton (Γ : SerreGraph.{0, 0}) (d : Γ.E) :
    IsPathChain Γ (Γ.src d) (Γ.tgt d) [d] :=
  ⟨(fun h ↦ by cases h), fun _ ↦ rfl, fun _ ↦ rfl, (fun _ hk ↦ by simp at hk)⟩

private lemma isPathChain_append {Γ : SerreGraph.{0, 0}} {A B C : Γ.V}
    {L₁ L₂ : List Γ.E} (h₁ : IsPathChain Γ A B L₁) (h₂ : IsPathChain Γ B C L₂) :
    IsPathChain Γ A C (L₁ ++ L₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h
    exact (h₁.1 rfl).trans (h₂.1 rfl)
  · intro h
    by_cases h1 : L₁ = []
    · subst h1; simpa using (h₁.1 rfl).symm ▸ h₂.2.1 (by simpa using h)
    · rw [List.head_append_of_ne_nil h1]; exact h₁.2.1 h1
  · intro h
    by_cases h2 : L₂ = []
    · subst h2; simpa using (h₂.1 rfl) ▸ h₁.2.2.1 (by simpa using h)
    · rw [List.getLast_append_of_ne_nil _ h2]; exact h₂.2.2.1 h2
  · intro k hk
    rw [List.length_append] at hk
    by_cases hk1 : k + 1 < L₁.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hk1), List.getElem_append_left hk1]
      exact h₁.2.2.2 k hk1
    · by_cases heq : k + 1 = L₁.length
      · have hne1 : L₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hne2 : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlt1 : k < L₁.length := by omega
        rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
        have hlast : L₁[k] = L₁.getLast hne1 := by
          rw [List.getLast_eq_getElem]; exact list_getElem_congr (by omega) _ _
        have hhead : L₂[(k + 1) - L₁.length] = L₂.head hne2 := by
          rw [List.head_eq_getElem]; exact list_getElem_congr (by omega) _ _
        rw [hlast, hhead]
        exact (h₁.2.2.1 hne1).trans (h₂.2.1 hne2).symm
      · have hle1 : L₁.length ≤ k := by omega
        rw [List.getElem_append_right hle1, List.getElem_append_right (by omega)]
        have hm : L₂[k + 1 - L₁.length]'(by omega) = L₂[(k - L₁.length) + 1]'(by omega) :=
          list_getElem_congr (by omega) _ _
        rw [hm]
        exact h₂.2.2.2 (k - L₁.length) (by omega)

private lemma isPathChain_rev {Γ : SerreGraph.{0, 0}} {A B : Γ.V} {L : List Γ.E}
    (h : IsPathChain Γ A B L) : IsPathChain Γ B A (L.reverse.map Γ.rev) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    have hL : L = [] := List.reverse_eq_nil_iff.mp (List.map_eq_nil_iff.mp he)
    exact (h.1 hL).symm
  · intro hne
    have hL : L ≠ [] := fun he ↦ hne (by simp [he])
    rw [List.head_map, List.head_reverse, Γ.src_rev]
    exact h.2.2.1 hL
  · intro hne
    have hL : L ≠ [] := fun he ↦ hne (by simp [he])
    rw [List.getLast_map, List.getLast_reverse, Γ.tgt_rev]
    exact h.2.1 hL
  · intro k hk
    rw [List.length_map, List.length_reverse] at hk
    rw [List.getElem_map, List.getElem_map, List.getElem_reverse, List.getElem_reverse,
      Γ.tgt_rev, Γ.src_rev]
    have hm1 : L[L.length - 1 - k]'(by omega) = L[(L.length - 2 - k) + 1]'(by omega) :=
      list_getElem_congr (by omega) _ _
    have hm2 : L[L.length - 1 - (k + 1)]'(by omega) = L[L.length - 2 - k]'(by omega) :=
      list_getElem_congr (by omega) _ _
    rw [hm1, hm2]
    exact (h.2.2.2 (L.length - 2 - k) (by omega)).symm

private lemma isPathChain_tgt_side {Γ : SerreGraph.{0, 0}} {A : Γ.V} {L : List Γ.E}
    (hne : L ≠ []) (h : IsPathChain Γ A A L) (i : Fin L.length) :
    Γ.tgt L[i.val] = Γ.src L[(finRotate L.length i).val] := by
  by_cases hlast : i.val + 1 = L.length
  · have hrot : (finRotate L.length i).val = 0 := by
      rw [Fin.coe_finRotate_eq_ite]
      exact ite_eq_left_iff.mpr fun hne' ↦ absurd hlast hne'
    have hlastE : L[i.val] = L.getLast hne := by
      rw [List.getLast_eq_getElem]
      exact list_getElem_congr (by omega) _ _
    have hheadE : L[(finRotate L.length i).val] = L.head hne := by
      rw [List.head_eq_getElem]
      exact list_getElem_congr hrot _ _
    rw [hlastE, hheadE]
    exact (h.2.2.1 hne).trans (h.2.1 hne).symm
  · have hrot : (finRotate L.length i).val = i.val + 1 := by
      rw [Fin.coe_finRotate_eq_ite]
      exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hlast
    have hnextE : L[(finRotate L.length i).val] = L[i.val + 1]'(by omega) :=
      list_getElem_congr hrot _ _
    rw [hnextE]
    exact h.2.2.2 i.val (by omega)

private lemma isPathChain_of_congr_ends {Γ : SerreGraph.{0, 0}} {A A' B B' : Γ.V}
    {L : List Γ.E} (h : IsPathChain Γ A B L) (hA : A = A') (hB : B = B') :
    IsPathChain Γ A' B' L :=
  hA ▸ hB ▸ h

/-- Unique bracket index inside a strictly increasing nonempty list containing `[head, getLast)`. -/
lemma existsUnique_bracket_of_pairwise {m : ℕ} {l : List (Fin m)}
    (hp : l.Pairwise (fun a b ↦ a.val < b.val)) (hne : l ≠ [])
    {u : Fin m} (hge : (l.head hne).val ≤ u.val) (hlt : u.val < (l.getLast hne).val) :
    ∃! k : Fin (l.length - 1),
      l[k.val].val ≤ u.val ∧ u.val < l[k.val + 1].val := by
  have hmono : ∀ a b : ℕ, a < b → ∀ (ha : a < l.length) (hb : b < l.length),
      l[a].val < l[b].val := fun a b hab ha hb ↦ (List.pairwise_iff_getElem.mp hp) a b ha hb hab
  have hmono_le : ∀ a b : ℕ, a ≤ b → ∀ (ha : a < l.length) (hb : b < l.length),
      l[a].val ≤ l[b].val := fun a b hab ha hb ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt'
    · exact le_rfl
    · exact (hmono a b hlt' ha hb).le
  let S : Finset ℕ := (Finset.range l.length).filter (fun k ↦ ∃ hk : k < l.length, l[k].val ≤ u.val)
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨List.length_pos_of_ne_nil hne, List.length_pos_of_ne_nil hne, ?_⟩
    simpa [List.head_eq_getElem] using hge
  let k := S.max' ⟨0, h0S⟩
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
  obtain ⟨hk_len, hk_le⟩ := hk_mem.2
  change l[k].val ≤ u.val at hk_le
  have hk_lt_last : k < l.length - 1 := by
    by_contra! hge_last
    have hkl : k = l.length - 1 := by omega
    have hlast : l[k] = l.getLast hne := by
      rw [List.getLast_eq_getElem]; exact list_getElem_congr hkl _ _
    rw [hlast] at hk_le
    omega
  have hk_gt : u.val < l[k + 1].val := by
    by_contra! hle
    have hnext : k + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, hle⟩
    have hle_max := Finset.le_max' S (k + 1) hnext
    omega
  refine ⟨⟨k, hk_lt_last⟩, ⟨hk_le, hk_gt⟩, ?_⟩
  rintro ⟨k', hk'⟩ ⟨hk'_le, hk'_gt⟩
  dsimp only at hk'_le hk'_gt
  apply Fin.ext
  dsimp only
  by_contra hne_k
  rcases lt_or_gt_of_ne hne_k with hlt_k | hgt_k
  · have hstep : l[k' + 1].val ≤ l[k].val := hmono_le (k' + 1) k (by omega) (by omega) hk_len
    change k' < k at hlt_k
    omega
  · have hstep : l[k + 1].val ≤ l[k'].val := hmono_le (k + 1) k' (by omega) (by omega) (by omega)
    change k < k' at hgt_k
    omega

end PathChainAndListHelpers

section SlotDartsAndSlices

/-- Canonical geometric edge leaving event `u` along slot `s`. -/
def slotOutGeomEdge {n : ℕ} (W : WiringDiagram n) (s : Fin n) (u : Fin W.numEvents) :
    WiringGeomEdge W :=
  if hu : u ∈ slotEvents W s then
    .eventSeg u ((W.permAt (u.val + 1)).symm s)
      ((inEvent_iff_permAt_succ W u _).mpr (by
        rw [Equiv.apply_symm_apply]
        exact (mem_slotEvents_iff W s).mp hu))
  else .initSeg s

/-- Explicit unfolding of `slotOutGeomEdge W s u` when `u ∈ slotEvents W s`. -/
lemma slotOutGeomEdge_of_mem {n : ℕ} (W : WiringDiagram n) {s : Fin n}
    {u : Fin W.numEvents} (hu : u ∈ slotEvents W s) :
    slotOutGeomEdge W s u =
      .eventSeg u ((W.permAt (u.val + 1)).symm s)
        ((inEvent_iff_permAt_succ W u _).mpr (by
          rw [Equiv.apply_symm_apply]
          exact (mem_slotEvents_iff W s).mp hu)) := by
  dsimp only [slotOutGeomEdge]
  split_ifs
  rfl

private def geomEdgeEvent? {n : ℕ} {W : WiringDiagram n} :
    WiringGeomEdge W → Option (Fin W.numEvents × Fin n)
  | .eventSeg u i _ => some (u, i)
  | _ => none

/-- Injectivity of `(s, u) ↦ slotOutGeomEdge W s u` on pairs with `u ∈ slotEvents W s`. -/
lemma slotOutGeomEdge_inj {n : ℕ} (W : WiringDiagram n) {s₁ s₂ : Fin n}
    {u₁ u₂ : Fin W.numEvents} (h₁ : u₁ ∈ slotEvents W s₁) (h₂ : u₂ ∈ slotEvents W s₂)
    (heq : slotOutGeomEdge W s₁ u₁ = slotOutGeomEdge W s₂ u₂) :
    s₁ = s₂ ∧ u₁ = u₂ := by
  rw [slotOutGeomEdge_of_mem W h₁, slotOutGeomEdge_of_mem W h₂] at heq
  have hopt := Option.some.inj (congrArg geomEdgeEvent? heq)
  have hu : u₁ = u₂ := congrArg Prod.fst hopt
  subst hu
  have hi : (W.permAt (u₁.val + 1)).symm s₁ = (W.permAt (u₁.val + 1)).symm s₂ :=
    congrArg Prod.snd hopt
  have hs : s₁ = s₂ := by
    have h := congrArg (W.permAt (u₁.val + 1)) hi
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact ⟨hs, rfl⟩

/-- Forward (`true`) dart leaving event `u` along slot `s`. -/
def slotOutDart {n : ℕ} (W : WiringDiagram n) (s : Fin n) (u : Fin W.numEvents) :
    WiringDart W :=
  (slotOutGeomEdge W s u, true)

/-- The source vertex of `slotOutDart W s u` is `Sum.inl u` when `u ∈ slotEvents W s`. -/
lemma wiringSrc_slotOutDart {n : ℕ} (W : WiringDiagram n) {s : Fin n}
    {u : Fin W.numEvents} (hu : u ∈ slotEvents W s) :
    (wiringGraph W).src (slotOutDart W s u) = Sum.inl u := by
  change wiringSegSrc W (slotOutGeomEdge W s u) = Sum.inl u
  rw [slotOutGeomEdge_of_mem W hu]
  rfl

private lemma wiringSegTgt_eventSeg {n : ℕ} (W : WiringDiagram n)
    (t : Fin W.numEvents) (i : Fin n) (hi : W.inEvent t i) :
    wiringSegTgt W (.eventSeg t i hi) =
      match nextAfter W t (W.permAt (t.val + 1) i) with
      | some t' => Sum.inl t'
      | none => Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩ := rfl

/-- Target vertex of `slotOutDart W s u` when a next event `u'` covers slot `s`. -/
lemma wiringTgt_slotOutDart_of_some {n : ℕ} (W : WiringDiagram n) {s : Fin n}
    {u u' : Fin W.numEvents} (hu : u ∈ slotEvents W s) (hnext : nextAfter W u s = some u') :
    (wiringGraph W).tgt (slotOutDart W s u) = Sum.inl u' := by
  change wiringSegTgt W (slotOutGeomEdge W s u) = Sum.inl u'
  rw [slotOutGeomEdge_of_mem W hu, wiringSegTgt_eventSeg, Equiv.apply_symm_apply, hnext]

/-- Target vertex of `slotOutDart W s u` when no event after `u` covers slot `s`. -/
lemma wiringTgt_slotOutDart_of_none {n : ℕ} (W : WiringDiagram n) {s : Fin n}
    {u : Fin W.numEvents} (hu : u ∈ slotEvents W s) (hnext : nextAfter W u s = none) :
    (wiringGraph W).tgt (slotOutDart W s u) =
      Sum.inr ⟨W.slope ((W.permAt W.numEvents).symm s), ⟨_, rfl⟩⟩ := by
  change wiringSegTgt W (slotOutGeomEdge W s u) = _
  rw [slotOutGeomEdge_of_mem W hu, wiringSegTgt_eventSeg]
  have hnext' : nextAfter W u (W.permAt (u.val + 1) ((W.permAt (u.val + 1)).symm s)) = none := by
    rwa [Equiv.apply_symm_apply]
  rw [hnext']
  have hend := permAt_end_eq_of_nextAfter_eq_none W hnext'
  rw [Equiv.apply_symm_apply] at hend
  have hinj : (W.permAt (u.val + 1)).symm s = (W.permAt W.numEvents).symm s := by
    apply (W.permAt W.numEvents).injective
    rw [hend, Equiv.apply_symm_apply]
  rw [hinj]

/-- Forward (`true`) event-segment dart slice along slot `s` for events in `[a, b)`. -/
def slotSlice {n : ℕ} (W : WiringDiagram n) (s : Fin n) (a b : ℕ) :
    List (WiringDart W) :=
  ((slotEvents W s).filter (fun u ↦ decide (a ≤ u.val ∧ u.val < b))).map (slotOutDart W s)

/-- Unfolding equation for `slotSlice`. -/
lemma slotSlice_def {n : ℕ} (W : WiringDiagram n) (s : Fin n) (a b : ℕ) :
    slotSlice W s a b =
      ((slotEvents W s).filter (fun u ↦ decide (a ≤ u.val ∧ u.val < b))).map (slotOutDart W s) := by
  unfold slotSlice; rfl

/-- Every slot slice `slotSlice W s a b` has no duplicate darts. -/
@[simp]
lemma slotSlice_nodup {n : ℕ} (W : WiringDiagram n) (s : Fin n) (a b : ℕ) :
    (slotSlice W s a b).Nodup := by
  unfold slotSlice
  refine List.Nodup.map_on ?_ ((List.nodup_finRange W.numEvents).filter _ |>.filter _)
  intro u₁ hu₁ u₂ hu₂ heq
  rw [List.mem_filter] at hu₁ hu₂
  exact (slotOutGeomEdge_inj W hu₁.1 hu₂.1 (congrArg Prod.fst heq)).2

/-- Membership characterization for `slotSlice W s a b`. -/
lemma mem_slotSlice_iff {n : ℕ} (W : WiringDiagram n) {s : Fin n} {a b : ℕ}
    {d : WiringDart W} :
    d ∈ slotSlice W s a b ↔
      ∃ u ∈ slotEvents W s, (a ≤ u.val ∧ u.val < b) ∧ slotOutDart W s u = d := by
  simp only [slotSlice, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

private lemma slotSlice_adj {n : ℕ} (W : WiringDiagram n) (s : Fin n) (a b : ℕ) :
    let lf := (slotEvents W s).filter (fun u ↦ decide (a ≤ u.val ∧ u.val < b))
    ∀ (k : ℕ) (hk : k + 1 < lf.length), nextAfter W lf[k] s = some lf[k + 1] := by
  intro lf k hk
  have hp : lf.Pairwise (fun x y ↦ x.val < y.val) := (pairwise_slotEvents W s).filter _
  have hk_lt : k < lf.length := Nat.lt_of_succ_lt hk
  have hf1 := List.mem_filter.mp (List.getElem_mem hk_lt)
  have hf2 := List.mem_filter.mp (List.getElem_mem hk)
  rw [decide_eq_true_eq] at hf1 hf2
  have hlt12 : lf[k].val < lf[k + 1].val :=
    (List.pairwise_iff_getElem.mp hp) k (k + 1) hk_lt hk (by omega)
  rw [nextAfter_eq_some_iff]
  refine ⟨hf2.1, hlt12, fun u hu hut ↦ ?_⟩
  by_contra! hlt_u
  have hu_lf : u ∈ lf := List.mem_filter.mpr ⟨hu, decide_eq_true ⟨by omega, by omega⟩⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hu_lf
  have h1 : k < m := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · omega
    · have := (List.pairwise_iff_getElem.mp hp) m k hm hk_lt hlt'; omega
  have h2 : m < k + 1 := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · omega
    · have := (List.pairwise_iff_getElem.mp hp) (k + 1) m hk hm hlt'; omega
  omega

private lemma isPathChain_slotSlice_base {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    (a b : ℕ) (hne : ((slotEvents W s).filter (fun u ↦ decide (a ≤ u.val ∧ u.val < b))) ≠ [])
    {A B : W.VertexIndex}
    (hhead : Sum.inl (((slotEvents W s).filter
      (fun u ↦ decide (a ≤ u.val ∧ u.val < b))).head hne) = A)
    (hlast : (wiringGraph W).tgt (slotOutDart W s
      (((slotEvents W s).filter (fun u ↦ decide (a ≤ u.val ∧ u.val < b))).getLast hne)) = B) :
    IsPathChain (wiringGraph W) A B (slotSlice W s a b) := by
  let lf := (slotEvents W s).filter (fun u ↦ decide (a ≤ u.val ∧ u.val < b))
  refine ⟨fun h ↦ absurd (List.map_eq_nil_iff.mp h) hne, ?_, ?_, ?_⟩
  · intro hne'
    have h0 : (slotSlice W s a b).head hne' = slotOutDart W s (lf.head hne) := by
      simp only [slotSlice, lf, List.head_map]
    exact (congrArg (wiringGraph W).src h0).trans
      ((wiringSrc_slotOutDart W (List.mem_filter.mp (List.head_mem hne)).1).trans hhead)
  · intro hne'
    have hl : (slotSlice W s a b).getLast hne' = slotOutDart W s (lf.getLast hne) := by
      simp only [slotSlice, lf, List.getLast_map]
    exact (congrArg (wiringGraph W).tgt hl).trans hlast
  · intro k hk
    have hkf : k + 1 < lf.length := by simpa [slotSlice, lf] using hk
    have hk_sl : k < (slotSlice W s a b).length := Nat.lt_of_succ_lt hk
    have hk' : k < lf.length := Nat.lt_of_succ_lt hkf
    have hmem1 := (List.mem_filter.mp (List.getElem_mem hk')).1
    have hmem2 := (List.mem_filter.mp (List.getElem_mem hkf)).1
    have hadj := slotSlice_adj W s a b k hkf
    have hm1 : (slotSlice W s a b)[k] = slotOutDart W s lf[k] := by
      simp only [slotSlice, lf, List.getElem_map]
    have hm2 : (slotSlice W s a b)[k + 1] = slotOutDart W s lf[k + 1] := by
      simp only [slotSlice, lf, List.getElem_map]
    exact (congrArg (wiringGraph W).tgt hm1).trans
      ((wiringTgt_slotOutDart_of_some W hmem1 hadj).trans
        ((wiringSrc_slotOutDart W hmem2).symm.trans (congrArg (wiringGraph W).src hm2).symm))

private lemma nextAfter_of_slotFilter_getLast {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    (a : ℕ) {c : Fin W.numEvents} (hc : c ∈ slotEvents W s)
    (hne : ((slotEvents W s).filter (fun u ↦ decide (a ≤ u.val ∧ u.val < c.val))) ≠ []) :
    nextAfter W (((slotEvents W s).filter
      (fun u ↦ decide (a ≤ u.val ∧ u.val < c.val))).getLast hne) s = some c := by
  let lf := (slotEvents W s).filter (fun u ↦ decide (a ≤ u.val ∧ u.val < c.val))
  have hp : lf.Pairwise (fun x y ↦ x.val < y.val) := (pairwise_slotEvents W s).filter _
  have hmem := List.mem_filter.mp (List.getLast_mem hne)
  rw [decide_eq_true_eq] at hmem
  rw [nextAfter_eq_some_iff]
  refine ⟨hc, hmem.2.2, fun u hu hut ↦ ?_⟩
  by_contra! hlt_u
  have hu_lf : u ∈ lf := List.mem_filter.mpr ⟨hu, decide_eq_true ⟨hmem.2.1.trans hut.le, hlt_u⟩⟩
  have hle := pairwise_le_getLast hp hne hu_lf
  dsimp only [lf] at hle
  omega

private lemma isPathChain_slotSlice_mid {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    {c₁ c₂ : Fin W.numEvents} (hc₁ : c₁ ∈ slotEvents W s) (hc₂ : c₂ ∈ slotEvents W s)
    (hlt : c₁.val < c₂.val) :
    IsPathChain (wiringGraph W) (Sum.inl c₁) (Sum.inl c₂) (slotSlice W s c₁.val c₂.val) ∧
      slotSlice W s c₁.val c₂.val ≠ [] := by
  let lf := (slotEvents W s).filter (fun u ↦ decide (c₁.val ≤ u.val ∧ u.val < c₂.val))
  have hp : lf.Pairwise (fun x y ↦ x.val < y.val) := (pairwise_slotEvents W s).filter _
  have hc₁_lf : c₁ ∈ lf := List.mem_filter.mpr ⟨hc₁, decide_eq_true ⟨le_rfl, hlt⟩⟩
  have hlf_ne : lf ≠ [] := List.ne_nil_of_mem hc₁_lf
  have hhead : lf.head hlf_ne = c₁ := by
    have hmem := List.mem_filter.mp (List.head_mem hlf_ne)
    rw [decide_eq_true_eq] at hmem
    exact Fin.ext (le_antisymm (pairwise_head_le hp hlf_ne hc₁_lf) hmem.2.1)
  have hlast_next := nextAfter_of_slotFilter_getLast W s c₁.val hc₂ hlf_ne
  refine ⟨isPathChain_slotSlice_base W s c₁.val c₂.val hlf_ne (congrArg Sum.inl hhead) ?_,
      mt List.map_eq_nil_iff.mp hlf_ne⟩
  exact wiringTgt_slotOutDart_of_some W (List.mem_filter.mp (List.getLast_mem hlf_ne)).1
    hlast_next

private lemma isPathChain_slotSlice_init {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    {c : Fin W.numEvents} (hc : c ∈ slotEvents W s) :
    IsPathChain (wiringGraph W) (Sum.inr ⟨W.slope s, ⟨s, rfl⟩⟩) (Sum.inl c)
      ((.initSeg s, true) :: slotSlice W s 0 c.val) := by
  let lf := (slotEvents W s).filter (fun u ↦ decide (0 ≤ u.val ∧ u.val < c.val))
  have hp : lf.Pairwise (fun x y ↦ x.val < y.val) := (pairwise_slotEvents W s).filter _
  by_cases hlf : lf = []
  · have hfirst : firstEvent W s = c := by
      apply Fin.ext
      apply le_antisymm (firstEvent_le_of_mem_slotEvents W s hc)
      by_contra! hlt
      have hmem : firstEvent W s ∈ lf := List.mem_filter.mpr
        ⟨firstEvent_mem_slotEvents W s, decide_eq_true ⟨Nat.zero_le _, hlt⟩⟩
      rw [hlf] at hmem; simp at hmem
    have hslice : slotSlice W s 0 c.val = [] := List.map_eq_nil_iff.mpr hlf
    rw [hslice]
    exact isPathChain_of_congr_ends (isPathChain_singleton (wiringGraph W) (.initSeg s, true))
      rfl (congrArg Sum.inl hfirst)
  · have hhead : lf.head hlf = firstEvent W s := by
      apply Fin.ext
      have hmem := (List.mem_filter.mp (List.head_mem hlf)).1
      have hhead_lt := (decide_eq_true_eq.mp (List.mem_filter.mp (List.head_mem hlf)).2).2
      have hfe_lt : (firstEvent W s).val < c.val :=
        lt_of_le_of_lt (firstEvent_le_of_mem_slotEvents W s hmem) hhead_lt
      have hfe_mem : firstEvent W s ∈ lf := List.mem_filter.mpr
        ⟨firstEvent_mem_slotEvents W s, decide_eq_true ⟨Nat.zero_le _, hfe_lt⟩⟩
      exact le_antisymm (pairwise_head_le hp hlf hfe_mem)
        (firstEvent_le_of_mem_slotEvents W s hmem)
    have hlast_next := nextAfter_of_slotFilter_getLast W s 0 hc hlf
    have htail := isPathChain_slotSlice_base W s 0 c.val hlf (congrArg Sum.inl hhead)
      (wiringTgt_slotOutDart_of_some W (List.mem_filter.mp (List.getLast_mem hlf)).1 hlast_next)
    exact isPathChain_append (isPathChain_singleton (wiringGraph W) (.initSeg s, true)) htail

private lemma isPathChain_slotSlice_tail {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    {c : Fin W.numEvents} (hc : c ∈ slotEvents W s) :
    IsPathChain (wiringGraph W) (Sum.inl c)
      (Sum.inr ⟨W.slope ((W.permAt W.numEvents).symm s), ⟨_, rfl⟩⟩)
      (slotSlice W s c.val W.numEvents) ∧
      slotSlice W s c.val W.numEvents ≠ [] := by
  let lf := (slotEvents W s).filter (fun u ↦ decide (c.val ≤ u.val ∧ u.val < W.numEvents))
  have hp : lf.Pairwise (fun x y ↦ x.val < y.val) := (pairwise_slotEvents W s).filter _
  have hc_lf : c ∈ lf := List.mem_filter.mpr ⟨hc, decide_eq_true ⟨le_rfl, c.isLt⟩⟩
  have hlf_ne : lf ≠ [] := List.ne_nil_of_mem hc_lf
  have hhead : lf.head hlf_ne = c := by
    have hmem := List.mem_filter.mp (List.head_mem hlf_ne)
    rw [decide_eq_true_eq] at hmem
    exact Fin.ext (le_antisymm (pairwise_head_le hp hlf_ne hc_lf) hmem.2.1)
  have hlast_none : nextAfter W (lf.getLast hlf_ne) s = none := by
    rw [nextAfter_eq_none_iff]
    intro u hu
    by_cases huc : c.val ≤ u.val
    · exact pairwise_le_getLast hp hlf_ne
        (List.mem_filter.mpr ⟨hu, decide_eq_true ⟨huc, u.isLt⟩⟩)
    · exact le_trans (by omega : u.val ≤ c.val) (pairwise_le_getLast hp hlf_ne hc_lf)
  refine ⟨isPathChain_slotSlice_base W s c.val W.numEvents hlf_ne (congrArg Sum.inl hhead) ?_,
      mt List.map_eq_nil_iff.mp hlf_ne⟩
  exact wiringTgt_slotOutDart_of_none W (List.mem_filter.mp (List.getLast_mem hlf_ne)).1
    hlast_none

private lemma slotSlice_zero_numEvents_eq_cons {n : ℕ} (W : WiringDiagram n) (s : Fin n) :
    slotSlice W s 0 W.numEvents = slotSlice W s (firstEvent W s).val W.numEvents := by
  refine congrArg (List.map (slotOutDart W s)) (List.filter_congr fun u hu ↦ ?_)
  simp only [Nat.zero_le, true_and, decide_eq_decide]
  exact ⟨fun hlt ↦ ⟨firstEvent_le_of_mem_slotEvents W s hu, hlt⟩, fun h ↦ h.2⟩

private lemma isPathChain_slotSlice_full {n : ℕ} (W : WiringDiagram n) (s : Fin n) :
    IsPathChain (wiringGraph W) (Sum.inr ⟨W.slope s, ⟨s, rfl⟩⟩)
      (Sum.inr ⟨W.slope ((W.permAt W.numEvents).symm s), ⟨_, rfl⟩⟩)
      ((.initSeg s, true) :: slotSlice W s 0 W.numEvents) := by
  rw [slotSlice_zero_numEvents_eq_cons]
  have htail := (isPathChain_slotSlice_tail W s (firstEvent_mem_slotEvents W s)).1
  exact isPathChain_append (isPathChain_singleton (wiringGraph W) (.initSeg s, true)) htail

private lemma finRotate_slopeIndex_of_gap {n : ℕ} (W : WiringDiagram n) {s₁ s₂ : ℤ}
    (hs₁ : s₁ ∈ Set.range W.slope) (hs₂ : s₂ ∈ Set.range W.slope)
    (hlt : s₂ < s₁) (hno : ∀ i : Fin n, ¬ (s₂ < W.slope i ∧ W.slope i < s₁)) :
    finRotate (slopeFinset W).card (slopeIndex W s₁) = slopeIndex W s₂ := by
  let k₁ := slopeIndex W s₁
  let k₂ := slopeIndex W s₂
  have hk_lt : k₁ < k₂ := (slopeIndex_lt_iff W hs₁ hs₂).mpr hlt
  have hsucc : k₂.val = k₁.val + 1 := by
    by_contra! hne
    have hk_gap : k₁.val + 1 < k₂.val := by omega
    let km : Fin (slopeFinset W).card := ⟨k₁.val + 1, by omega⟩
    let sm := (slopeFun W km).val
    have hsm1 : sm < s₁ := by
      have hs := slopeFun_strictAnti W (by dsimp [km]; exact Nat.lt_succ_self k₁.val : k₁ < km)
      have h1 : (slopeFun W k₁).val = s₁ := congrArg Subtype.val (slopeFun_slopeIndex W hs₁)
      dsimp only at hs; rwa [h1] at hs
    have hsm2 : s₂ < sm := by
      have hs := slopeFun_strictAnti W (Fin.lt_def.mpr hk_gap : km < k₂)
      have h2 : (slopeFun W k₂).val = s₂ := congrArg Subtype.val (slopeFun_slopeIndex W hs₂)
      dsimp only at hs; rwa [h2] at hs
    obtain ⟨i, hi⟩ := (slopeFun W km).property
    exact hno i ⟨hi.symm ▸ hsm2, hi.symm ▸ hsm1⟩
  apply Fin.ext
  rw [Fin.coe_finRotate_eq_ite]
  have hlt_len : k₁.val + 1 ≠ (slopeFinset W).card := by omega
  change (if (k₁.val + 1 = (slopeFinset W).card) then 0 else k₁.val + 1) = k₂.val
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt_len]
  exact hsucc.symm

private lemma finRotate_slopeIndex_leftGap {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    (hne : W.slope ⟨j.val, by omega⟩ ≠ W.slope ⟨j.val + 1, by omega⟩) :
    finRotate (slopeFinset W).card (slopeIndex W (W.slope ⟨j.val, by omega⟩)) =
      slopeIndex W (W.slope ⟨j.val + 1, by omega⟩) := by
  have hle := W.slope_antitone (Fin.le_def.mpr (Nat.le_succ j.val) :
    (⟨j.val, by omega⟩ : Fin n) ≤ ⟨j.val + 1, by omega⟩)
  refine finRotate_slopeIndex_of_gap W ⟨_, rfl⟩ ⟨_, rfl⟩
    (lt_of_le_of_ne hle hne.symm) fun i ⟨h1, h2⟩ ↦ ?_
  rcases le_or_gt i.val j.val with hij | hij
  · have := W.slope_antitone (Fin.le_def.mpr hij : i ≤ ⟨j.val, by omega⟩)
    omega
  · have := W.slope_antitone (Fin.le_def.mpr (Nat.succ_le_of_lt hij) :
      ⟨j.val + 1, by omega⟩ ≤ i)
    omega

private lemma finRotate_slopeIndex_rightGap {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    (hne : W.slope ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩) ≠
      W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩)) :
    finRotate (slopeFinset W).card
        (slopeIndex W (W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩))) =
      slopeIndex W (W.slope ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩)) := by
  have hle := slope_permAt_end_mono W
    (Fin.le_def.mpr (Nat.le_succ j.val) : (⟨j.val, by omega⟩ : Fin n) ≤ ⟨j.val + 1, by omega⟩)
  refine finRotate_slopeIndex_of_gap W ⟨_, rfl⟩ ⟨_, rfl⟩
    (lt_of_le_of_ne hle hne) fun i ⟨h1, h2⟩ ↦ ?_
  let q := W.permAt W.numEvents i
  have hqi : (W.permAt W.numEvents).symm q = i := Equiv.symm_apply_apply _ _
  rcases le_or_gt q.val j.val with hqj | hqj
  · have hmono := slope_permAt_end_mono W (Fin.le_def.mpr hqj : q ≤ ⟨j.val, by omega⟩)
    dsimp only at hmono; rw [hqi] at hmono; omega
  · have hmono := slope_permAt_end_mono W
      (Fin.le_def.mpr (Nat.succ_le_of_lt hqj) : ⟨j.val + 1, by omega⟩ ≤ q)
    dsimp only at hmono; rw [hqi] at hmono; omega

/-- Wrap-around dart along the line at infinity from maximum slope to minimum slope. -/
def infWrapDart {n : ℕ} (W : WiringDiagram n) : WiringDart W :=
  (.infSeg ⟨(slopeFinset W).card - 1, by have := two_le_slopeCard W; omega⟩, false)

/-- The source vertex of `infWrapDart W` is the largest-slope vertex at infinity. -/
lemma wiringSrc_infWrapDart {n : ℕ} (W : WiringDiagram n) :
    (wiringGraph W).src (infWrapDart W) =
      Sum.inr ⟨W.slope ⟨0, by have := W.two_le; omega⟩, ⟨_, rfl⟩⟩ := by
  change wiringSegTgt W (.infSeg ⟨(slopeFinset W).card - 1, _⟩) = _
  rw [wiringSegTgt_infSeg]
  have hM := two_le_slopeCard W
  have hrot : finRotate (slopeFinset W).card
      ⟨(slopeFinset W).card - 1, by omega⟩ =
      ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [Fin.coe_finRotate_eq_ite, ite_eq_left_iff.mpr fun h ↦
      absurd (Nat.sub_add_cancel (by omega : 1 ≤ (slopeFinset W).card)) h]
  rw [hrot]
  exact congrArg Sum.inr (Subtype.ext (slopeFun_zero W))

/-- The target vertex of `infWrapDart W` is the smallest-slope vertex at infinity. -/
lemma wiringTgt_infWrapDart {n : ℕ} (W : WiringDiagram n) :
    (wiringGraph W).tgt (infWrapDart W) =
      Sum.inr ⟨W.slope ⟨n - 1, by have := W.two_le; omega⟩, ⟨_, rfl⟩⟩ := by
  change wiringSegSrc W (.infSeg ⟨(slopeFinset W).card - 1, _⟩) = _
  rw [wiringSegSrc_infSeg]
  exact congrArg Sum.inr (Subtype.ext (slopeFun_last W))

end SlotDartsAndSlices

section FacesAndComplex

/-- The five topological face families of the projective surface cellulation of a wiring diagram
`W`: the unbounded top region, the unbounded bottom region, the `n - 1` left wedges, the `n - 1`
right wedges, and the bounded interior gaps between consecutive gap-closing events. -/
inductive WiringFace {n : ℕ} (W : WiringDiagram n) : Type
  | topFace
  | bottomFace
  | leftGap (j : Fin (n - 1))
  | rightGap (j : Fin (n - 1))
  | innerGap (j : Fin (n - 1)) (k : Fin ((gapCloseEvents W j).length - 1))

/-- Equivalence decomposing `WiringFace W` into finite index components. -/
def wiringFaceEquiv {n : ℕ} (W : WiringDiagram n) :
    WiringFace W ≃
      Unit ⊕ Unit ⊕ Fin (n - 1) ⊕ Fin (n - 1) ⊕
        (Σ j : Fin (n - 1), Fin ((gapCloseEvents W j).length - 1)) where
  toFun := fun
    | .topFace => .inl ()
    | .bottomFace => .inr (.inl ())
    | .leftGap j => .inr (.inr (.inl j))
    | .rightGap j => .inr (.inr (.inr (.inl j)))
    | .innerGap j k => .inr (.inr (.inr (.inr ⟨j, k⟩)))
  invFun := fun
    | .inl () => .topFace
    | .inr (.inl ()) => .bottomFace
    | .inr (.inr (.inl j)) => .leftGap j
    | .inr (.inr (.inr (.inl j))) => .rightGap j
    | .inr (.inr (.inr (.inr ⟨j, k⟩))) => .innerGap j k
  left_inv := fun
    | .topFace => rfl
    | .bottomFace => rfl
    | .leftGap _ => rfl
    | .rightGap _ => rfl
    | .innerGap _ _ => rfl
  right_inv := fun
    | .inl () => rfl
    | .inr (.inl ()) => rfl
    | .inr (.inr (.inl _)) => rfl
    | .inr (.inr (.inr (.inl _))) => rfl
    | .inr (.inr (.inr (.inr ⟨_, _⟩))) => rfl

/-- Decidable equality on faces of `wiringPolygonalComplex W`. -/
instance instDecidableEqWiringFace {n : ℕ} (W : WiringDiagram n) :
    DecidableEq (WiringFace W) :=
  (wiringFaceEquiv W).decidableEq

/-- Fintype instance on faces of `wiringPolygonalComplex W`. -/
instance instFintypeWiringFace {n : ℕ} (W : WiringDiagram n) :
    Fintype (WiringFace W) :=
  Fintype.ofEquiv _ (wiringFaceEquiv W).symm

/-- Cyclic boundary dart list of each face `f : WiringFace W` in counterclockwise affine
orientation, closing across infinity segments oriented in `false` direction. -/
def wiringFaceDarts {n : ℕ} (W : WiringDiagram n) :
    WiringFace W → List (WiringDart W)
  | .topFace =>
    (.initSeg ⟨n - 1, by have := W.two_le; omega⟩, true) ::
      slotSlice W ⟨n - 1, by have := W.two_le; omega⟩ 0 W.numEvents ++ [infWrapDart W]
  | .bottomFace =>
    ((.initSeg ⟨0, by have := W.two_le; omega⟩, true) ::
      slotSlice W ⟨0, by have := W.two_le; omega⟩ 0 W.numEvents).reverse.map (wiringRev W) ++
      [infWrapDart W]
  | .leftGap j =>
    let c₀ := firstCloseEvent W j
    let bot := (.initSeg ⟨j.val, by omega⟩, true) :: slotSlice W ⟨j.val, by omega⟩ 0 c₀.val
    let top := ((.initSeg ⟨j.val + 1, by omega⟩, true) ::
      slotSlice W ⟨j.val + 1, by omega⟩ 0 c₀.val).reverse.map (wiringRev W)
    let bridge :=
      if W.slope ⟨j.val, by omega⟩ = W.slope ⟨j.val + 1, by omega⟩ then []
      else [(.infSeg (slopeIndex W (W.slope ⟨j.val, by omega⟩)), false)]
    bot ++ top ++ bridge
  | .rightGap j =>
    let cL := lastCloseEvent W j
    let bot := slotSlice W ⟨j.val, by omega⟩ cL.val W.numEvents
    let iBot := (W.permAt W.numEvents).symm ⟨j.val, by omega⟩
    let iTop := (W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩
    let bridge :=
      if W.slope iBot = W.slope iTop then []
      else [(.infSeg (slopeIndex W (W.slope iTop)), false)]
    let top := (slotSlice W ⟨j.val + 1, by omega⟩ cL.val W.numEvents).reverse.map (wiringRev W)
    bot ++ bridge ++ top
  | .innerGap j k =>
    let h1 : k.val < (gapCloseEvents W j).length := by omega
    let h2 : k.val + 1 < (gapCloseEvents W j).length := by omega
    let c₁ := (gapCloseEvents W j)[k.val]'h1
    let c₂ := (gapCloseEvents W j)[k.val + 1]'h2
    slotSlice W ⟨j.val, by omega⟩ c₁.val c₂.val ++
      (slotSlice W ⟨j.val + 1, by omega⟩ c₁.val c₂.val).reverse.map (wiringRev W)

private lemma no_gt_in_slotSlice_of_length_eq_one {n : ℕ} (W : WiringDiagram n)
    (s : Fin n) {c : Fin W.numEvents} (hc : c ∈ slotEvents W s) (b : ℕ) (hcb : c.val < b)
    (hlen : (slotSlice W s c.val b).length = 1) :
    ∀ u ∈ slotEvents W s, c.val < u.val → b ≤ u.val := by
  intro u hu hcu
  by_contra! hub
  have hmem1 : slotOutDart W s c ∈ slotSlice W s c.val b :=
    (mem_slotSlice_iff W).mpr ⟨c, hc, ⟨le_rfl, hcb⟩, rfl⟩
  have hmem2 : slotOutDart W s u ∈ slotSlice W s c.val b :=
    (mem_slotSlice_iff W).mpr ⟨u, hu, ⟨hcu.le, hub⟩, rfl⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  rw [ha] at hmem1 hmem2
  simp only [List.mem_singleton] at hmem1 hmem2
  have heq := (slotOutGeomEdge_inj W hc hu (congrArg Prod.fst (hmem1.trans hmem2.symm))).2
  exact hcu.ne (congrArg Fin.val heq)

/-- Every face of `wiringPolygonalComplex W` has at least `3` sides. -/
theorem three_le_wiringFaceDarts_length {n : ℕ} (W : WiringDiagram n)
    (f : WiringFace W) : 3 ≤ (wiringFaceDarts W f).length := by
  cases f with
  | topFace =>
    dsimp only [wiringFaceDarts]
    have hne : slotSlice W ⟨n - 1, by have := W.two_le; omega⟩ 0 W.numEvents ≠ [] := by
      have := W.two_le
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (slotEvents_ne_nil W ⟨n - 1, by omega⟩)
      exact List.ne_nil_of_mem ((mem_slotSlice_iff W).mpr ⟨t, ht, ⟨Nat.zero_le _, t.isLt⟩, rfl⟩)
    have hlen := List.length_pos_of_ne_nil hne
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  | bottomFace =>
    dsimp only [wiringFaceDarts]
    have hne : slotSlice W ⟨0, by have := W.two_le; omega⟩ 0 W.numEvents ≠ [] := by
      have := W.two_le
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (slotEvents_ne_nil W ⟨0, by omega⟩)
      exact List.ne_nil_of_mem ((mem_slotSlice_iff W).mpr ⟨t, ht, ⟨Nat.zero_le _, t.isLt⟩, rfl⟩)
    have hlen := List.length_pos_of_ne_nil hne
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_cons,
      List.length_nil]
    omega
  | leftGap j =>
    dsimp only [wiringFaceDarts]
    by_cases hsl : W.slope ⟨j.val, by omega⟩ = W.slope ⟨j.val + 1, by omega⟩
    · simp only [hsl, ↓reduceIte, List.append_nil, List.length_append, List.length_cons,
        List.length_map, List.length_reverse]
      by_contra! hlt
      let c₀ := firstCloseEvent W j
      have h0L : (slotSlice W ⟨j.val, by omega⟩ 0 c₀.val).length = 0 := by dsimp [c₀]; omega
      have h0R : (slotSlice W ⟨j.val + 1, by omega⟩ 0 c₀.val).length = 0 := by dsimp [c₀]; omega
      have hc₀_L := mem_slotEvents_of_mem_gapCloseEvents_left W j (firstCloseEvent_mem W j)
      have hc₀_R := mem_slotEvents_of_mem_gapCloseEvents_right W j (firstCloseEvent_mem W j)
      have hfe_L : firstEvent W ⟨j.val, by omega⟩ = c₀ := by
        apply Fin.ext
        apply le_antisymm (firstEvent_le_of_mem_slotEvents W _ hc₀_L)
        by_contra! hlt'
        have hmem : slotOutDart W ⟨j.val, by omega⟩ (firstEvent W ⟨j.val, by omega⟩) ∈
            slotSlice W ⟨j.val, by omega⟩ 0 c₀.val :=
          (mem_slotSlice_iff W).mpr ⟨_, firstEvent_mem_slotEvents W _, ⟨Nat.zero_le _, hlt'⟩, rfl⟩
        rw [List.eq_nil_of_length_eq_zero h0L] at hmem; simp at hmem
      have hfe_R : firstEvent W ⟨j.val + 1, by omega⟩ = c₀ := by
        apply Fin.ext
        apply le_antisymm (firstEvent_le_of_mem_slotEvents W _ hc₀_R)
        by_contra! hlt'
        have hmem : slotOutDart W ⟨j.val + 1, by omega⟩ (firstEvent W ⟨j.val + 1, by omega⟩) ∈
            slotSlice W ⟨j.val + 1, by omega⟩ 0 c₀.val :=
          (mem_slotSlice_iff W).mpr ⟨_, firstEvent_mem_slotEvents W _, ⟨Nat.zero_le _, hlt'⟩, rfl⟩
        rw [List.eq_nil_of_length_eq_zero h0R] at hmem; simp at hmem
      have hi1 : W.inEvent c₀ ⟨j.val, by omega⟩ := hfe_L ▸ firstEvent_inEvent W _
      have hi2 : W.inEvent c₀ ⟨j.val + 1, by omega⟩ := hfe_R ▸ firstEvent_inEvent W _
      have heq := W.parallel_disjoint c₀ ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ hsl hi1 hi2
      have hv := congrArg Fin.val heq; dsimp at hv; omega
    · simp only [hsl, ↓reduceIte, List.length_append, List.length_cons, List.length_map,
        List.length_reverse, List.length_nil]
      omega
  | rightGap j =>
    dsimp only [wiringFaceDarts]
    let cL := lastCloseEvent W j
    let sL : Fin n := ⟨j.val, by omega⟩
    let sR : Fin n := ⟨j.val + 1, by omega⟩
    have hcL_L := mem_slotEvents_of_mem_gapCloseEvents_left W j (lastCloseEvent_mem W j)
    have hcL_R := mem_slotEvents_of_mem_gapCloseEvents_right W j (lastCloseEvent_mem W j)
    have hlenL := List.length_pos_of_ne_nil (isPathChain_slotSlice_tail W sL hcL_L).2
    have hlenR := List.length_pos_of_ne_nil (isPathChain_slotSlice_tail W sR hcL_R).2
    dsimp only [sL, sR] at hlenL hlenR
    by_cases hsl : W.slope ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩) =
        W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩)
    · simp only [hsl, ↓reduceIte, List.append_nil, List.length_append, List.length_map,
        List.length_reverse]
      by_contra! hlt
      have hlenL1 : (slotSlice W sL cL.val W.numEvents).length = 1 := by
        dsimp only [sL, cL]; omega
      have hlenR1 : (slotSlice W sR cL.val W.numEvents).length = 1 := by
        dsimp only [sR, cL]; omega
      have hnoneL : nextAfter W cL sL = none := (nextAfter_eq_none_iff W cL sL).mpr fun u hu ↦ by
        by_contra! hgt
        exact absurd u.isLt (not_lt.mpr
          (no_gt_in_slotSlice_of_length_eq_one W sL hcL_L W.numEvents cL.isLt hlenL1 u hu hgt))
      have hnoneR : nextAfter W cL sR = none := (nextAfter_eq_none_iff W cL sR).mpr fun u hu ↦ by
        by_contra! hgt
        exact absurd u.isLt (not_lt.mpr
          (no_gt_in_slotSlice_of_length_eq_one W sR hcL_R W.numEvents cL.isLt hlenR1 u hu hgt))
      let aL := (W.permAt (cL.val + 1)).symm sL
      let aR := (W.permAt (cL.val + 1)).symm sR
      have haL_ev : W.inEvent cL aL := (inEvent_iff_permAt_succ W cL _).mpr (by
        rw [Equiv.apply_symm_apply]; exact (mem_slotEvents_iff W sL).mp hcL_L)
      have haR_ev : W.inEvent cL aR := (inEvent_iff_permAt_succ W cL _).mpr (by
        rw [Equiv.apply_symm_apply]; exact (mem_slotEvents_iff W sR).mp hcL_R)
      have hendL : aL = (W.permAt W.numEvents).symm sL := by
        apply (W.permAt W.numEvents).injective
        have := permAt_end_eq_of_nextAfter_eq_none W (t := cL) (i := aL)
          (by rwa [Equiv.apply_symm_apply])
        rw [this, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hendR : aR = (W.permAt W.numEvents).symm sR := by
        apply (W.permAt W.numEvents).injective
        have := permAt_end_eq_of_nextAfter_eq_none W (t := cL) (i := aR)
          (by rwa [Equiv.apply_symm_apply])
        rw [this, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hsl_a : W.slope aL = W.slope aR := by rwa [hendL, hendR]
      have heq := W.parallel_disjoint cL aL aR hsl_a haL_ev haR_ev
      have hs_eq := congrArg (W.permAt (cL.val + 1)) heq
      dsimp only [aL, aR] at hs_eq
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hs_eq
      have hv := congrArg Fin.val hs_eq; dsimp [sL, sR] at hv; omega
    · simp only [hsl, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_reverse]
      omega
  | innerGap j k =>
    dsimp only [wiringFaceDarts]
    let h1 : k.val < (gapCloseEvents W j).length := by omega
    let h2 : k.val + 1 < (gapCloseEvents W j).length := by omega
    let c₁ := (gapCloseEvents W j)[k.val]'h1
    let c₂ := (gapCloseEvents W j)[k.val + 1]'h2
    let sL : Fin n := ⟨j.val, by omega⟩
    let sR : Fin n := ⟨j.val + 1, by omega⟩
    have hlt_c : c₁.val < c₂.val :=
      (List.pairwise_iff_getElem.mp (pairwise_gapCloseEvents W j)) k.val (k.val + 1) h1 h2
        (by omega)
    have hc₁_L := mem_slotEvents_of_mem_gapCloseEvents_left W j (List.getElem_mem h1)
    have hc₂_L := mem_slotEvents_of_mem_gapCloseEvents_left W j (List.getElem_mem h2)
    have hc₁_R := mem_slotEvents_of_mem_gapCloseEvents_right W j (List.getElem_mem h1)
    have hc₂_R := mem_slotEvents_of_mem_gapCloseEvents_right W j (List.getElem_mem h2)
    have hlenL := List.length_pos_of_ne_nil (isPathChain_slotSlice_mid W sL hc₁_L hc₂_L hlt_c).2
    have hlenR := List.length_pos_of_ne_nil (isPathChain_slotSlice_mid W sR hc₁_R hc₂_R hlt_c).2
    dsimp only [sL, sR, c₁, c₂] at hlenL hlenR
    rw [List.length_append, List.length_map, List.length_reverse]
    by_contra! hlt
    have hlenL1 : (slotSlice W sL c₁.val c₂.val).length = 1 := by
      dsimp only [sL, c₁, c₂]; omega
    have hlenR1 : (slotSlice W sR c₁.val c₂.val).length = 1 := by
      dsimp only [sR, c₁, c₂]; omega
    have hnextL : nextAfter W c₁ sL = some c₂ := (nextAfter_eq_some_iff W c₁ sL c₂).mpr
      ⟨hc₂_L, hlt_c, no_gt_in_slotSlice_of_length_eq_one W sL hc₁_L c₂.val hlt_c hlenL1⟩
    have hnextR : nextAfter W c₁ sR = some c₂ := (nextAfter_eq_some_iff W c₁ sR c₂).mpr
      ⟨hc₂_R, hlt_c, no_gt_in_slotSlice_of_length_eq_one W sR hc₁_R c₂.val hlt_c hlenR1⟩
    let aL := (W.permAt (c₁.val + 1)).symm sL
    let aR := (W.permAt (c₁.val + 1)).symm sR
    have haL1 : W.inEvent c₁ aL := (inEvent_iff_permAt_succ W c₁ _).mpr (by
      rw [Equiv.apply_symm_apply]; exact (mem_slotEvents_iff W sL).mp hc₁_L)
    have haR1 : W.inEvent c₁ aR := (inEvent_iff_permAt_succ W c₁ _).mpr (by
      rw [Equiv.apply_symm_apply]; exact (mem_slotEvents_iff W sR).mp hc₁_R)
    have haL2 : W.inEvent c₂ aL := (permAt_eq_of_nextAfter W hc₁_L hnextL).2.1
    have haR2 : W.inEvent c₂ aR := (permAt_eq_of_nextAfter W hc₁_R hnextR).2.1
    have ha_ne : aL ≠ aR := fun h ↦ by
      have hs := congrArg (W.permAt (c₁.val + 1)) h
      dsimp only [aL, aR] at hs
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hs
      have hv := congrArg Fin.val hs; dsimp [sL, sR] at hv; omega
    have hsl_ne : W.slope aL ≠ W.slope aR := fun hsl ↦
      ha_ne (W.parallel_disjoint c₁ aL aR hsl haL1 haR1)
    obtain ⟨_, -, huniq⟩ := W.existsUnique_crossing aL aR hsl_ne
    have h12 : c₁ = c₂ := (huniq c₁ ⟨haL1, haR1⟩).trans (huniq c₂ ⟨haL2, haR2⟩).symm
    omega

private lemma three_le_wiringFaceDarts_pos {n : ℕ} (W : WiringDiagram n)
    (f : WiringFace W) : 0 < (wiringFaceDarts W f).length :=
  lt_of_lt_of_le (by decide) (three_le_wiringFaceDarts_length W f)

private lemma isPathChain_wiringFaceDarts {n : ℕ} (W : WiringDiagram n) (f : WiringFace W) :
    IsPathChain (wiringGraph W)
      ((wiringGraph W).src ((wiringFaceDarts W f).head (List.ne_nil_of_length_pos
        (three_le_wiringFaceDarts_pos W f))))
      ((wiringGraph W).src ((wiringFaceDarts W f).head (List.ne_nil_of_length_pos
        (three_le_wiringFaceDarts_pos W f))))
      (wiringFaceDarts W f) := by
  suffices h : ∃ A, IsPathChain (wiringGraph W) A A (wiringFaceDarts W f) by
    obtain ⟨A, hA⟩ := h
    have hne : wiringFaceDarts W f ≠ [] :=
      List.ne_nil_of_length_pos (three_le_wiringFaceDarts_pos W f)
    exact (hA.2.1 hne).symm ▸ hA
  have sumInr_eq : ∀ {a b : ℤ} {ha : a ∈ Set.range W.slope} {hb : b ∈ Set.range W.slope},
      a = b → (Sum.inr ⟨a, ha⟩ : W.VertexIndex) = Sum.inr ⟨b, hb⟩ := by
    intro a b ha hb h; subst h; rfl
  cases f with
  | topFace =>
    have hc1 := isPathChain_slotSlice_full W ⟨n - 1, by have := W.two_le; omega⟩
    have hc2 := isPathChain_of_congr_ends (isPathChain_singleton (wiringGraph W) (infWrapDart W))
      (wiringSrc_infWrapDart W) (wiringTgt_infWrapDart W)
    refine ⟨Sum.inr ⟨W.slope ⟨n - 1, by have := W.two_le; omega⟩, ⟨_, rfl⟩⟩,
      isPathChain_append ?_ hc2⟩
    exact isPathChain_of_congr_ends hc1 rfl (sumInr_eq (slope_permAt_end_last W))
  | bottomFace =>
    have hc1 := isPathChain_rev (isPathChain_slotSlice_full W ⟨0, by have := W.two_le; omega⟩)
    have hc2 := isPathChain_of_congr_ends (isPathChain_singleton (wiringGraph W) (infWrapDart W))
      (wiringSrc_infWrapDart W) (wiringTgt_infWrapDart W)
    refine ⟨Sum.inr ⟨W.slope ⟨n - 1, by have := W.two_le; omega⟩, ⟨_, rfl⟩⟩,
      isPathChain_append ?_ hc2⟩
    exact isPathChain_of_congr_ends hc1 (sumInr_eq (slope_permAt_end_zero W)) rfl
  | leftGap j =>
    dsimp only [wiringFaceDarts]
    let sL : Fin n := ⟨j.val, by omega⟩
    let sR : Fin n := ⟨j.val + 1, by omega⟩
    have hcL := mem_slotEvents_of_mem_gapCloseEvents_left W j (firstCloseEvent_mem W j)
    have hcR := mem_slotEvents_of_mem_gapCloseEvents_right W j (firstCloseEvent_mem W j)
    have h1 := isPathChain_slotSlice_init W sL hcL
    have h2 := isPathChain_rev (isPathChain_slotSlice_init W sR hcR)
    have h12 := isPathChain_append h1 h2
    refine ⟨Sum.inr ⟨W.slope sL, ⟨sL, rfl⟩⟩, ?_⟩
    by_cases hsl : W.slope sL = W.slope sR
    · have hsl' : W.slope ⟨j.val, by omega⟩ = W.slope ⟨j.val + 1, by omega⟩ := hsl
      simp only [hsl', ↓reduceIte, List.append_nil]
      exact isPathChain_of_congr_ends h12 rfl (sumInr_eq hsl.symm)
    · have hsl' : W.slope ⟨j.val, by omega⟩ ≠ W.slope ⟨j.val + 1, by omega⟩ := hsl
      simp only [hsl', ↓reduceIte]
      let d : WiringDart W := (.infSeg (slopeIndex W (W.slope sL)), false)
      have hsrc : (wiringGraph W).src d = Sum.inr ⟨W.slope sR, ⟨sR, rfl⟩⟩ := by
        change wiringSegTgt W (.infSeg (slopeIndex W (W.slope sL))) = _
        rw [wiringSegTgt_infSeg, finRotate_slopeIndex_leftGap W j hsl,
          slopeFun_slopeIndex W ⟨sR, rfl⟩]
      have htgt : (wiringGraph W).tgt d = Sum.inr ⟨W.slope sL, ⟨sL, rfl⟩⟩ := by
        change wiringSegSrc W (.infSeg (slopeIndex W (W.slope sL))) = _
        rw [wiringSegSrc_infSeg, slopeFun_slopeIndex W ⟨sL, rfl⟩]
      exact isPathChain_append h12
        (isPathChain_of_congr_ends (isPathChain_singleton (wiringGraph W) d) hsrc htgt)
  | rightGap j =>
    dsimp only [wiringFaceDarts]
    let cL := lastCloseEvent W j
    let sL : Fin n := ⟨j.val, by omega⟩
    let sR : Fin n := ⟨j.val + 1, by omega⟩
    have hcL := mem_slotEvents_of_mem_gapCloseEvents_left W j (lastCloseEvent_mem W j)
    have hcR := mem_slotEvents_of_mem_gapCloseEvents_right W j (lastCloseEvent_mem W j)
    have h1 := (isPathChain_slotSlice_tail W sL hcL).1
    have h3 := isPathChain_rev (isPathChain_slotSlice_tail W sR hcR).1
    refine ⟨Sum.inl cL, ?_⟩
    by_cases hsl : W.slope ((W.permAt W.numEvents).symm sL) =
        W.slope ((W.permAt W.numEvents).symm sR)
    · have hsl' : W.slope ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩) =
          W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩) := hsl
      simp only [hsl', ↓reduceIte, List.append_nil]
      exact isPathChain_append (isPathChain_of_congr_ends h1 rfl (sumInr_eq hsl)) h3
    · have hsl' : W.slope ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩) ≠
          W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩) := hsl
      simp only [hsl', ↓reduceIte]
      let iBot := (W.permAt W.numEvents).symm sL
      let iTop := (W.permAt W.numEvents).symm sR
      let d : WiringDart W := (.infSeg (slopeIndex W (W.slope iTop)), false)
      have hsrc : (wiringGraph W).src d = Sum.inr ⟨W.slope iBot, ⟨iBot, rfl⟩⟩ := by
        change wiringSegTgt W (.infSeg (slopeIndex W (W.slope iTop))) = _
        rw [wiringSegTgt_infSeg, finRotate_slopeIndex_rightGap W j hsl,
          slopeFun_slopeIndex W ⟨iBot, rfl⟩]
      have htgt : (wiringGraph W).tgt d = Sum.inr ⟨W.slope iTop, ⟨iTop, rfl⟩⟩ := by
        change wiringSegSrc W (.infSeg (slopeIndex W (W.slope iTop))) = _
        rw [wiringSegSrc_infSeg, slopeFun_slopeIndex W ⟨iTop, rfl⟩]
      exact isPathChain_append
        (isPathChain_append h1
          (isPathChain_of_congr_ends (isPathChain_singleton (wiringGraph W) d) hsrc htgt)) h3
  | innerGap j k =>
    dsimp only [wiringFaceDarts]
    let h1 : k.val < (gapCloseEvents W j).length := by omega
    let h2 : k.val + 1 < (gapCloseEvents W j).length := by omega
    let c₁ := (gapCloseEvents W j)[k.val]'h1
    let c₂ := (gapCloseEvents W j)[k.val + 1]'h2
    let sL : Fin n := ⟨j.val, by omega⟩
    let sR : Fin n := ⟨j.val + 1, by omega⟩
    have hlt_c : c₁.val < c₂.val :=
      (List.pairwise_iff_getElem.mp (pairwise_gapCloseEvents W j)) k.val (k.val + 1) h1 h2
        (by omega)
    have hc₁_L := mem_slotEvents_of_mem_gapCloseEvents_left W j (List.getElem_mem h1)
    have hc₂_L := mem_slotEvents_of_mem_gapCloseEvents_left W j (List.getElem_mem h2)
    have hc₁_R := mem_slotEvents_of_mem_gapCloseEvents_right W j (List.getElem_mem h1)
    have hc₂_R := mem_slotEvents_of_mem_gapCloseEvents_right W j (List.getElem_mem h2)
    exact ⟨Sum.inl c₁, isPathChain_append
      (isPathChain_slotSlice_mid W sL hc₁_L hc₂_L hlt_c).1
      (isPathChain_rev (isPathChain_slotSlice_mid W sR hc₁_R hc₂_R hlt_c).1)⟩

/-- Cyclic boundary matching condition for `wiringFaceDarts W f`. -/
theorem wiringFaceDarts_tgt_side {n : ℕ} (W : WiringDiagram n) (f : WiringFace W)
    (i : Fin (wiringFaceDarts W f).length) :
    (wiringGraph W).tgt (wiringFaceDarts W f)[i.val] =
      (wiringGraph W).src (wiringFaceDarts W f)[(finRotate (wiringFaceDarts W f).length i).val] :=
  isPathChain_tgt_side (List.ne_nil_of_length_pos (three_le_wiringFaceDarts_pos W f))
    (isPathChain_wiringFaceDarts W f) i

/-- The finite polygonal complex cellulating a projective wiring diagram `W`. -/
@[expose] def wiringPolygonalComplex {n : ℕ} (W : WiringDiagram n) :
    TauCeti.PolygonalComplex.{0, 0, 0} where
  graph := wiringGraph W
  Face := WiringFace W
  sides f := (wiringFaceDarts W f).length
  sides_pos f := lt_of_lt_of_le (by decide) (three_le_wiringFaceDarts_length W f)
  side f i := (wiringFaceDarts W f)[i.val]
  tgt_side := wiringFaceDarts_tgt_side W

/-- Every face dart list `wiringFaceDarts W f` has no duplicate darts. -/
@[simp]
theorem nodup_wiringFaceDarts {n : ℕ} (W : WiringDiagram n) (f : WiringFace W) :
    (wiringFaceDarts W f).Nodup := by
  have hall_true : ∀ (s : Fin n) (a b : ℕ) (d : WiringDart W),
      d ∈ slotSlice W s a b → d.2 = true := by
    rintro s a b d hd
    obtain ⟨u, -, -, rfl⟩ := (mem_slotSlice_iff W).mp hd
    rfl
  have hall_false_rev : ∀ (L : List (WiringDart W)),
      (∀ d ∈ L, d.2 = true) → ∀ d ∈ L.reverse.map (wiringRev W), d.2 = false := by
    intro L hL d hd
    rw [List.mem_map] at hd
    obtain ⟨⟨g', b'⟩, hd', rfl⟩ := hd
    rw [List.mem_reverse] at hd'
    rw [wiringRev_apply]
    simp only [Bool.not_eq_false']
    exact hL (g', b') hd'
  have hzero_nodup : ∀ (s : Fin n) (b : ℕ),
      ((.initSeg s, true) :: slotSlice W s 0 b).Nodup := by
    intro s b
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, slotSlice_nodup W s 0 b⟩
    obtain ⟨u, hu, -, heq⟩ := (mem_slotSlice_iff W).mp hm
    have hfe := congrArg Prod.fst heq
    dsimp only [slotOutDart] at hfe
    rw [slotOutGeomEdge_of_mem W hu] at hfe
    cases hfe
  have hrev_nodup : ∀ (L : List (WiringDart W)), L.Nodup → (L.reverse.map (wiringRev W)).Nodup := by
    intro L hL
    refine List.Nodup.map (fun d₁ d₂ h ↦ ?_) (List.nodup_reverse.mpr hL)
    rcases d₁ with ⟨g₁, b₁⟩; rcases d₂ with ⟨g₂, b₂⟩
    simp only [wiringRev_apply, Prod.mk.injEq, Bool.not_inj_iff] at h
    exact Prod.ext h.1 h.2
  cases f with
  | topFace =>
    dsimp only [wiringFaceDarts]
    refine List.nodup_append.mpr
      ⟨hzero_nodup _ _, List.nodup_singleton _, fun d₁ hd1 d₂ hd2 heq ↦ ?_⟩
    simp only [List.mem_singleton] at hd2; subst hd2; subst heq
    rcases List.mem_cons.mp hd1 with h | h
    · cases h
    · have ht := hall_true _ _ _ _ h; simp [infWrapDart] at ht
  | bottomFace =>
    dsimp only [wiringFaceDarts]
    refine List.nodup_append.mpr
      ⟨hrev_nodup _ (hzero_nodup _ _), List.nodup_singleton _, fun d₁ hd1 d₂ hd2 heq ↦ ?_⟩
    simp only [List.mem_singleton] at hd2; subst hd2; subst heq
    rw [List.mem_map] at hd1
    obtain ⟨d', hd', hd⟩ := hd1
    rw [List.mem_reverse] at hd'
    rcases List.mem_cons.mp hd' with rfl | hmem
    · cases hd
    · obtain ⟨u, hu, -, rfl⟩ := (mem_slotSlice_iff W).mp hmem
      have hg := congrArg Prod.fst hd
      dsimp only [slotOutDart] at hg
      rw [wiringRev_apply, slotOutGeomEdge_of_mem W hu] at hg
      cases hg
  | leftGap j =>
    dsimp only [wiringFaceDarts]
    let c₀ := firstCloseEvent W j
    let bot := (.initSeg ⟨j.val, by omega⟩, true) :: slotSlice W ⟨j.val, by omega⟩ 0 c₀.val
    let top := ((.initSeg ⟨j.val + 1, by omega⟩, true) ::
      slotSlice W ⟨j.val + 1, by omega⟩ 0 c₀.val).reverse.map (wiringRev W)
    have hbot_true : ∀ d ∈ bot, d.2 = true := fun d hd ↦ by
      rcases List.mem_cons.mp hd with rfl | h
      · rfl
      · exact hall_true _ _ _ _ h
    have htop_false : ∀ d ∈ top, d.2 = false := hall_false_rev _ fun d hd ↦ by
      rcases List.mem_cons.mp hd with rfl | h
      · rfl
      · exact hall_true _ _ _ _ h
    have hbt : (bot ++ top).Nodup := List.nodup_append.mpr ⟨hzero_nodup _ _,
      hrev_nodup _ (hzero_nodup _ _), fun d₁ h1 d₂ h2 heq ↦ by
        have := hbot_true d₁ h1; have := htop_false d₂ h2; simp_all⟩
    split_ifs
    · simpa [bot, top, List.append_nil] using hbt
    · refine List.nodup_append.mpr ⟨hbt, List.nodup_singleton _, fun d₁ hd1 d₂ hd2 heq ↦ ?_⟩
      simp only [List.mem_singleton] at hd2; subst hd2; subst heq
      rcases List.mem_append.mp hd1 with h1 | h2
      · have ht := hbot_true _ h1; simp at ht
      · rw [List.mem_map] at h2
        obtain ⟨d', hd', hd⟩ := h2
        rw [List.mem_reverse] at hd'
        rcases List.mem_cons.mp hd' with rfl | hm
        · cases hd
        · obtain ⟨u, hu, -, rfl⟩ := (mem_slotSlice_iff W).mp hm
          have hg := congrArg Prod.fst hd
          dsimp only [slotOutDart] at hg
          rw [wiringRev_apply, slotOutGeomEdge_of_mem W hu] at hg
          cases hg
  | rightGap j =>
    dsimp only [wiringFaceDarts]
    let cL := lastCloseEvent W j
    let bot := slotSlice W ⟨j.val, by omega⟩ cL.val W.numEvents
    let top := (slotSlice W ⟨j.val + 1, by omega⟩ cL.val W.numEvents).reverse.map (wiringRev W)
    have hbot_nd : bot.Nodup := slotSlice_nodup W _ _ _
    have htop_nd : top.Nodup := hrev_nodup _ (slotSlice_nodup W _ _ _)
    have htop_false : ∀ d ∈ top, d.2 = false := hall_false_rev _ (hall_true _ _ _)
    split_ifs
    · refine List.nodup_append.mpr ⟨by rw [List.append_nil]; exact hbot_nd, htop_nd,
        fun d₁ h1 d₂ h2 heq ↦ ?_⟩
      simp only [List.append_nil] at h1
      have := hall_true _ _ _ _ h1; have := htop_false d₂ h2; simp_all
    · have h1 : (bot ++ [((.infSeg (slopeIndex W (W.slope
          ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩))) : WiringGeomEdge W),
          false)]).Nodup :=
        List.nodup_append.mpr ⟨hbot_nd, List.nodup_singleton _, fun d₁ ha d₂ hb heq ↦ by
          simp only [List.mem_singleton] at hb; subst hb; subst heq
          have ht := hall_true _ _ _ _ ha; simp at ht⟩
      refine List.nodup_append.mpr ⟨h1, htop_nd, fun d₁ ha d₂ hb heq ↦ ?_⟩
      subst heq
      rcases List.mem_append.mp ha with ha1 | ha2
      · have := hall_true _ _ _ _ ha1; have := htop_false d₁ hb; simp_all
      · simp only [List.mem_singleton] at ha2
        rw [List.mem_map] at hb
        obtain ⟨d', hd', hd⟩ := hb
        rw [List.mem_reverse] at hd'
        obtain ⟨u, hu, -, rfl⟩ := (mem_slotSlice_iff W).mp hd'
        have hg := congrArg Prod.fst (hd.trans ha2)
        dsimp only [slotOutDart] at hg
        rw [wiringRev_apply, slotOutGeomEdge_of_mem W hu] at hg
        cases hg
  | innerGap j k =>
    dsimp only [wiringFaceDarts]
    refine List.nodup_append.mpr ⟨slotSlice_nodup W _ _ _,
      hrev_nodup _ (slotSlice_nodup W _ _ _), fun d₁ h1 d₂ h2 heq ↦ ?_⟩
    have ht := hall_true _ _ _ _ h1
    have hf := hall_false_rev _ (hall_true _ _ _) d₂ h2
    simp_all

/-- Because each face dart list has no duplicates, `sideCount d` counts the faces containing `d`. -/
theorem sideCount_eq_card_face_mem {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) :
    (wiringPolygonalComplex W).sideCount d =
      Nat.card {f : WiringFace W // d ∈ wiringFaceDarts W f} := by
  classical
  let e : (wiringPolygonalComplex W).graph.E := d
  change (wiringPolygonalComplex W).sideCount e =
    Nat.card {f : WiringFace W // d ∈ wiringFaceDarts W f}
  have hex : ∀ (f : WiringFace W), d ∈ wiringFaceDarts W f →
      ∃ i : Fin ((wiringPolygonalComplex W).sides f),
        (wiringPolygonalComplex W).side f i = e := by
    intro f hf
    obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.mp hf
    exact ⟨⟨i, hi⟩, hid⟩
  let eqv : {c : (wiringPolygonalComplex W).Corner //
      (wiringPolygonalComplex W).outgoing c = e} ≃
      {f : WiringFace W // d ∈ wiringFaceDarts W f} :=
    { toFun := fun c ↦
        ⟨c.val.1, by
          have ho : (wiringFaceDarts W c.val.1)[c.val.2.val] = d :=
            ((wiringPolygonalComplex W).outgoing_def c.val).symm.trans c.property
          exact ho ▸ List.getElem_mem c.val.2.isLt⟩
      invFun := fun f ↦
        ⟨⟨f.val, (hex f.val f.property).choose⟩,
          ((wiringPolygonalComplex W).outgoing_def _).trans (hex f.val f.property).choose_spec⟩
      left_inv := fun ⟨⟨f, i⟩, hi⟩ ↦ by
        apply Subtype.ext
        have hi' : (wiringFaceDarts W f)[i.val] = d :=
          ((wiringPolygonalComplex W).outgoing_def ⟨f, i⟩).symm.trans hi
        have hf : d ∈ wiringFaceDarts W f := hi' ▸ List.getElem_mem i.isLt
        have hj' : (wiringFaceDarts W f)[((hex f hf).choose).val] = d :=
          (hex f hf).choose_spec
        have hij : ((hex f hf).choose).val = i.val :=
          (List.Nodup.getElem_inj_iff (nodup_wiringFaceDarts W f)).mp (hj'.trans hi'.symm)
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hij))
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
  rw [(wiringPolygonalComplex W).sideCount_def, Nat.card_congr eqv]

/-- Exact face count of `wiringPolygonalComplex W`. -/
theorem card_wiringFace {n : ℕ} (W : WiringDiagram n) :
    Nat.card (WiringFace W) = n + 1 + ∑ j : Fin (n - 1), (gapCloseEvents W j).length := by
  classical
  have htwo := W.two_le
  rw [Nat.card_congr (wiringFaceEquiv W), Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_sigma]
  have hsum : (∑ j : Fin (n - 1), ((gapCloseEvents W j).length - 1)) + (n - 1) =
      ∑ j : Fin (n - 1), (gapCloseEvents W j).length := by
    have hcard : n - 1 = ∑ _j : Fin (n - 1), 1 := by simp
    conv_lhs => rhs; rw [hcard]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos := List.length_pos_of_ne_nil (gapCloseEvents_ne_nil W j)
    omega
  omega

/-- Unfolding equation for `slotOutDart`. -/
lemma slotOutDart_def {n : ℕ} (W : WiringDiagram n) (s : Fin n) (u : Fin W.numEvents) :
    slotOutDart W s u = (slotOutGeomEdge W s u, true) := by
  unfold slotOutDart; rfl

/-- Unfolding equation for `infWrapDart`. -/
lemma infWrapDart_def {n : ℕ} (W : WiringDiagram n) :
    infWrapDart W =
      (.infSeg ⟨(slopeFinset W).card - 1, by have := two_le_slopeCard W; omega⟩, false) := by
  unfold infWrapDart; rfl

/-- Unfolding equation for `wiringFaceDarts W .topFace`. -/
lemma wiringFaceDarts_topFace {n : ℕ} (W : WiringDiagram n) :
    wiringFaceDarts W .topFace =
      (.initSeg ⟨n - 1, by have := W.two_le; omega⟩, true) ::
        slotSlice W ⟨n - 1, by have := W.two_le; omega⟩ 0 W.numEvents ++ [infWrapDart W] := by
  unfold wiringFaceDarts; rfl

/-- Unfolding equation for `wiringFaceDarts W .bottomFace`. -/
lemma wiringFaceDarts_bottomFace {n : ℕ} (W : WiringDiagram n) :
    wiringFaceDarts W .bottomFace =
      ((.initSeg ⟨0, by have := W.two_le; omega⟩, true) ::
        slotSlice W ⟨0, by have := W.two_le; omega⟩ 0 W.numEvents).reverse.map (wiringRev W) ++
        [infWrapDart W] := by
  unfold wiringFaceDarts; rfl

/-- Unfolding equation for `wiringFaceDarts W (.leftGap j)`. -/
lemma wiringFaceDarts_leftGap {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1)) :
    wiringFaceDarts W (.leftGap j) =
      let c₀ := firstCloseEvent W j
      let bot := (.initSeg ⟨j.val, by omega⟩, true) :: slotSlice W ⟨j.val, by omega⟩ 0 c₀.val
      let top := ((.initSeg ⟨j.val + 1, by omega⟩, true) ::
        slotSlice W ⟨j.val + 1, by omega⟩ 0 c₀.val).reverse.map (wiringRev W)
      let bridge :=
        if W.slope ⟨j.val, by omega⟩ = W.slope ⟨j.val + 1, by omega⟩ then []
        else [(.infSeg (slopeIndex W (W.slope ⟨j.val, by omega⟩)), false)]
      bot ++ top ++ bridge := by
  unfold wiringFaceDarts; rfl

/-- Unfolding equation for `wiringFaceDarts W (.rightGap j)`. -/
lemma wiringFaceDarts_rightGap {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1)) :
    wiringFaceDarts W (.rightGap j) =
      let cL := lastCloseEvent W j
      let bot := slotSlice W ⟨j.val, by omega⟩ cL.val W.numEvents
      let iBot := (W.permAt W.numEvents).symm ⟨j.val, by omega⟩
      let iTop := (W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩
      let bridge :=
        if W.slope iBot = W.slope iTop then []
        else [(.infSeg (slopeIndex W (W.slope iTop)), false)]
      let top := (slotSlice W ⟨j.val + 1, by omega⟩ cL.val W.numEvents).reverse.map (wiringRev W)
      bot ++ bridge ++ top := by
  unfold wiringFaceDarts; rfl

/-- Unfolding equation for `wiringFaceDarts W (.innerGap j k)`. -/
lemma wiringFaceDarts_innerGap {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    (k : Fin ((gapCloseEvents W j).length - 1)) :
    wiringFaceDarts W (.innerGap j k) =
      let c₁ := (gapCloseEvents W j)[k.val]'(by omega)
      let c₂ := (gapCloseEvents W j)[k.val + 1]'(by omega)
      slotSlice W ⟨j.val, by omega⟩ c₁.val c₂.val ++
        (slotSlice W ⟨j.val + 1, by omega⟩ c₁.val c₂.val).reverse.map (wiringRev W) := by
  unfold wiringFaceDarts; rfl

end FacesAndComplex

section DartHelpers

/-- Reversal `wiringRev W` is an involution on `WiringDart W`. -/
lemma wiringRev_invol {n : ℕ} (W : WiringDiagram n) :
    Function.Involutive (wiringRev W) := by
  rintro ⟨g, b⟩; simp [wiringRev_apply]

/-- Membership characterization for `L.reverse.map (wiringRev W)`. -/
lemma mem_revMap_wiringRev_iff {n : ℕ} (W : WiringDiagram n)
    (L : List (WiringDart W)) (d : WiringDart W) :
    d ∈ L.reverse.map (wiringRev W) ↔ wiringRev W d ∈ L := by
  rw [List.mem_map]
  constructor
  · rintro ⟨d', hd', rfl⟩
    rw [wiringRev_invol W d']
    exact List.mem_reverse.mp hd'
  · intro hd
    exact ⟨wiringRev W d, List.mem_reverse.mpr hd, wiringRev_invol W d⟩

/-- A `slotOutGeomEdge` for a participating slot event is never an `initSeg`. -/
lemma slotOutGeomEdge_ne_initSeg {n : ℕ} (W : WiringDiagram n) {s s' : Fin n}
    {u : Fin W.numEvents} (hu : u ∈ slotEvents W s) :
    slotOutGeomEdge W s u ≠ .initSeg s' := by
  rw [slotOutGeomEdge_of_mem W hu]; intro h; cases h

/-- A `slotOutGeomEdge` for a participating slot event is never an `infSeg`. -/
lemma slotOutGeomEdge_ne_infSeg {n : ℕ} (W : WiringDiagram n) {s : Fin n}
    {u : Fin W.numEvents} (hu : u ∈ slotEvents W s) (k : Fin (slopeFinset W).card) :
    slotOutGeomEdge W s u ≠ .infSeg k := by
  rw [slotOutGeomEdge_of_mem W hu]; intro h; cases h

/-- Membership characterization of a canonical `slotOutDart` in a `slotSlice`. -/
lemma slotOutDart_mem_slotSlice_iff {n : ℕ} (W : WiringDiagram n)
    {s₀ s : Fin n} {u₀ : Fin W.numEvents} (hu₀ : u₀ ∈ slotEvents W s₀) (a b : ℕ) :
    slotOutDart W s₀ u₀ ∈ slotSlice W s a b ↔ s₀ = s ∧ a ≤ u₀.val ∧ u₀.val < b := by
  rw [mem_slotSlice_iff]
  refine ⟨fun ⟨u, hu, hrange, heq⟩ ↦ ?_, fun ⟨rfl, hrange⟩ ↦ ⟨u₀, hu₀, hrange, rfl⟩⟩
  obtain ⟨hs, hu⟩ := slotOutGeomEdge_inj W hu hu₀ (congrArg Prod.fst heq)
  exact ⟨hs.symm, hu ▸ hrange⟩

end DartHelpers

end PaperLib.LineArrangement
