module

public import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringSideCount

import Mathlib.Tactic.FinCases

/-!
# Surface Links and Surface Model Skeleton of Wiring Diagrams

This module establishes the surface link condition `TauCeti.PolygonalComplex.HasSurfaceLink` at
every vertex of `PaperLib.LineArrangement.wiringPolygonalComplex W` and upgrades it to the closed
polygonal surface model `PaperLib.LineArrangement.wiringSurfaceModel W`.

## Main declarations

- `PaperLib.LineArrangement.hasSurfaceLink_wiringPolygonalComplex`: every vertex of
  `wiringPolygonalComplex W` has a finite connected surface link of uniform dart degree `2`.
- `PaperLib.LineArrangement.wiringSurfaceModel`,
  `PaperLib.LineArrangement.wiringSurfaceModel_toPolygonalComplex`: the connected surface model
  cellulating `W`.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open LineArrangement TauCeti

namespace PaperLib.LineArrangement

section VertexLinkHelpers

private lemma list_head_of_eq {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (heq : l₁ = l₂) : l₁.head h₁ = l₂.head h₂ := by
  subst heq; rfl

private lemma list_getLast_of_eq {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (heq : l₁ = l₂) : l₁.getLast h₁ = l₂.getLast h₂ := by
  subst heq; rfl

private lemma list_getElem_congr {α : Type*} {L : List α} {i j : ℕ}
    (hij : i = j) (hi : i < L.length) (hj : j < L.length) : L[i] = L[j] := by
  subst hij; rfl

private lemma list_getElem_of_append_cons {α : Type*} (P Q : List α) (d₁ d₂ : α) :
    (P ++ d₁ :: d₂ :: Q)[P.length]'(by simp) = d₁ ∧
      (P ++ d₁ :: d₂ :: Q)[P.length + 1]'(by simp) = d₂ := by
  refine ⟨?_, ?_⟩
  · simp [List.getElem_append_right]
  · simp [List.getElem_append_right]

private lemma vertexLink_path_of_adj {n : ℕ} (W : WiringDiagram n)
    {x : (wiringPolygonalComplex W).graph.V} (f : WiringFace W)
    {P Q : List (WiringDart W)} {d₁ d₂ : WiringDart W}
    (hface : wiringFaceDarts W f = P ++ d₁ :: d₂ :: Q)
    {a b : ((wiringPolygonalComplex W).vertexLink x).V}
    (ha : a.val = wiringRev W d₁) (hb : b.val = d₂) :
    Nonempty (((wiringPolygonalComplex W).vertexLink x).Path a b) := by
  let C := wiringPolygonalComplex W
  have hlen : P.length + 1 < C.sides f := by
    change P.length + 1 < (wiringFaceDarts W f).length
    rw [hface]
    simp
  have hlen0 : P.length < C.sides f := Nat.lt_of_succ_lt hlen
  let c : C.Corner := ⟨f, ⟨P.length + 1, hlen⟩⟩
  have hside1 : C.side f ⟨P.length, hlen0⟩ = d₁ := by
    change (wiringFaceDarts W f)[P.length]'hlen0 = d₁
    simp only [hface]
    exact (list_getElem_of_append_cons P Q d₁ d₂).1
  have hside2 : C.side f ⟨P.length + 1, hlen⟩ = d₂ := by
    change (wiringFaceDarts W f)[P.length + 1]'hlen = d₂
    simp only [hface]
    exact (list_getElem_of_append_cons P Q d₁ d₂).2
  have hout : C.outgoing c = d₂ := (C.outgoing_def c).trans hside2
  have hin : C.incoming c = d₁ :=
    (C.incoming_mk_of_ne_zero (i := ⟨P.length, hlen0⟩) (j := ⟨P.length + 1, hlen⟩)
      (Nat.succ_ne_zero _) rfl).trans ((C.outgoing_def _).trans hside1)
  have hrev_in : C.graph.rev (C.incoming c) = wiringRev W d₁ := by
    change wiringRev W (C.incoming c) = _
    rw [hin]
  exact (C.nonempty_vertexLink_path_of_corner c (hb.trans hout.symm)
    (ha.trans hrev_in.symm)).map fun p ↦ p.reverse

private lemma vertexLink_path_of_rev_adj {n : ℕ} (W : WiringDiagram n)
    {x : (wiringPolygonalComplex W).graph.V} (f : WiringFace W)
    {A B P Q : List (WiringDart W)} {d₁ d₂ : WiringDart W}
    (hface : wiringFaceDarts W f = A ++ (P ++ d₁ :: d₂ :: Q).reverse.map (wiringRev W) ++ B)
    {a b : ((wiringPolygonalComplex W).vertexLink x).V}
    (ha : a.val = wiringRev W d₁) (hb : b.val = d₂) :
    Nonempty (((wiringPolygonalComplex W).vertexLink x).Path a b) := by
  have hrev_list : (P ++ d₁ :: d₂ :: Q).reverse.map (wiringRev W) =
      Q.reverse.map (wiringRev W) ++ wiringRev W d₂ :: wiringRev W d₁ ::
        P.reverse.map (wiringRev W) := by
    simp [List.reverse_append, List.map_append]
  rw [hrev_list] at hface
  have hface' : wiringFaceDarts W f =
      (A ++ Q.reverse.map (wiringRev W)) ++
        wiringRev W d₂ :: wiringRev W d₁ :: (P.reverse.map (wiringRev W) ++ B) := by
    rw [hface]
    simp [List.append_assoc]
  have hrev_d2 : wiringRev W (wiringRev W d₂) = d₂ := wiringRev_invol W d₂
  exact (vertexLink_path_of_adj W f hface' (a := b) (b := a) (hb.trans hrev_d2.symm) ha).map
    fun p ↦ p.reverse

private lemma vertexLink_path_of_wrap {n : ℕ} (W : WiringDiagram n)
    {x : (wiringPolygonalComplex W).graph.V} (f : WiringFace W)
    {d₁ d₂ : WiringDart W} (hne : wiringFaceDarts W f ≠ [])
    (hhead : (wiringFaceDarts W f).head hne = d₂)
    (hlast : (wiringFaceDarts W f).getLast hne = d₁)
    {a b : ((wiringPolygonalComplex W).vertexLink x).V}
    (ha : a.val = wiringRev W d₁) (hb : b.val = d₂) :
    Nonempty (((wiringPolygonalComplex W).vertexLink x).Path a b) := by
  let C := wiringPolygonalComplex W
  let c : C.Corner := ⟨f, ⟨0, C.sides_pos f⟩⟩
  have hout : C.outgoing c = d₂ := by
    refine (C.outgoing_def c).trans ?_
    change (wiringFaceDarts W f)[0]'(C.sides_pos f) = d₂
    exact (List.head_eq_getElem hne).symm.trans hhead
  have hin : C.incoming c = d₁ := by
    refine (C.incoming_mk_zero (f := f)).trans ?_
    change (wiringFaceDarts W f)[(wiringFaceDarts W f).length - 1]'(Nat.sub_lt (C.sides_pos f)
      Nat.one_pos) = d₁
    exact (List.getLast_eq_getElem hne).symm.trans hlast
  have hrev_in : C.graph.rev (C.incoming c) = wiringRev W d₁ := by
    change wiringRev W (C.incoming c) = _
    rw [hin]
  exact (C.nonempty_vertexLink_path_of_corner c (hb.trans hout.symm)
    (ha.trans hrev_in.symm)).map fun p ↦ p.reverse

private lemma filter_split_of_mem {m : ℕ} :
    ∀ {l : List (Fin m)}, l.Pairwise (fun x y ↦ x.val < y.val) →
      ∀ {t : Fin m}, t ∈ l → ∀ {a b : ℕ}, a ≤ t.val → t.val < b →
        l.filter (fun u ↦ decide (a ≤ u.val ∧ u.val < b)) =
          l.filter (fun u ↦ decide (a ≤ u.val ∧ u.val < t.val)) ++
            t :: l.filter (fun u ↦ decide (t.val + 1 ≤ u.val ∧ u.val < b))
  | [], _, _, ht, _, _, _, _ => by cases ht
  | x :: xs, hp, t, ht, a, b, ha, hb => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hp
    by_cases hxt : x = t
    · subst hxt
      have hleft_nil : xs.filter (fun u ↦ decide (a ≤ u.val ∧ u.val < x.val)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by
          simp only [decide_eq_true_eq, not_and, not_lt]
          intro _
          exact (hx y hy).le
      have hright_eq : xs.filter (fun u ↦ decide (a ≤ u.val ∧ u.val < b)) =
          xs.filter (fun u ↦ decide (x.val + 1 ≤ u.val ∧ u.val < b)) :=
        List.filter_congr fun y hy ↦ by
          have hxy := hx y hy
          simp only [decide_eq_decide]
          exact ⟨fun ⟨_, h2⟩ ↦ ⟨hxy, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
      have hnot_l : ¬ (a ≤ x.val ∧ x.val < x.val) := by omega
      have hnot_r : ¬ (x.val + 1 ≤ x.val ∧ x.val < b) := by omega
      rw [List.filter_cons, List.filter_cons, List.filter_cons,
        decide_eq_true ⟨ha, hb⟩, decide_eq_false hnot_l, decide_eq_false hnot_r]
      simp only [Bool.false_eq_true, ite_true, ite_false,
        hleft_nil, hright_eq, List.nil_append]
    · have ht_xs : t ∈ xs := (List.mem_cons.mp ht).resolve_left (Ne.symm hxt)
      have hxt_lt : x.val < t.val := hx t ht_xs
      have ih := filter_split_of_mem hxs ht_xs ha hb
      by_cases hax : a ≤ x.val
      · have hxb : x.val < b := lt_trans hxt_lt hb
        have hnot : ¬ (t.val + 1 ≤ x.val ∧ x.val < b) := by omega
        rw [List.filter_cons, List.filter_cons, List.filter_cons,
          decide_eq_true ⟨hax, hxb⟩, decide_eq_true ⟨hax, hxt_lt⟩, decide_eq_false hnot]
        simp only [Bool.false_eq_true, ite_true, ite_false,
          ih, List.cons_append]
      · have hnot1 : ¬ (a ≤ x.val ∧ x.val < b) := by omega
        have hnot2 : ¬ (a ≤ x.val ∧ x.val < t.val) := by omega
        have hnot3 : ¬ (t.val + 1 ≤ x.val ∧ x.val < b) := by omega
        rw [List.filter_cons, List.filter_cons, List.filter_cons,
          decide_eq_false hnot1, decide_eq_false hnot2, decide_eq_false hnot3]
        simp only [Bool.false_eq_true, ite_false, ih]

private lemma slotSlice_split {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    {t : Fin W.numEvents} (ht : t ∈ slotEvents W s) {a b : ℕ}
    (ha : a ≤ t.val) (hb : t.val < b) :
    slotSlice W s a b =
      slotSlice W s a t.val ++ slotOutDart W s t :: slotSlice W s (t.val + 1) b := by
  have h := filter_split_of_mem (pairwise_slotEvents W s) ht ha hb
  rw [slotSlice_def, slotSlice_def, slotSlice_def, h, List.map_append, List.map_cons]

private def slotInDart {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    (t : Fin W.numEvents) : WiringDart W :=
  match prevInSlot W t s with
  | none => (.initSeg s, true)
  | some t' => slotOutDart W s t'

private lemma wiringSrc_rev_slotInDart {n : ℕ} (W : WiringDiagram n) {s : Fin n}
    {t : Fin W.numEvents} (ht : t ∈ slotEvents W s) :
    (wiringGraph W).src (wiringRev W (slotInDart W s t)) = Sum.inl t := by
  change (wiringGraph W).tgt (slotInDart W s t) = Sum.inl t
  unfold slotInDart
  cases hprev : prevInSlot W t s with
  | none =>
    have hnone := (prevInSlot_eq_none_iff W t s).mp hprev
    have hfirst : firstEvent W s = t :=
      Fin.ext (le_antisymm (firstEvent_le_of_mem_slotEvents W s ht)
        (hnone _ (firstEvent_mem_slotEvents W s)))
    change wiringSegTgt W (.initSeg s) = Sum.inl t
    rw [wiringSegTgt_initSeg, hfirst]
  | some t' =>
    have hspec := (prevInSlot_eq_some_iff W t s t').mp hprev
    have hnext : nextAfter W t' s = some t := (nextAfter_eq_some_iff W t' s t).mpr
      ⟨ht, hspec.2.1, fun u hu hut ↦ by
        by_contra! hlt
        exact absurd (hspec.2.2 u hu hlt) hut.not_ge⟩
    exact wiringTgt_slotOutDart_of_some W hspec.1 hnext

private lemma cons_initSeg_slotSlice_getLast {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    {t : Fin W.numEvents} (_ht : t ∈ slotEvents W s) :
    (((.initSeg s, true) :: slotSlice W s 0 t.val).getLast (List.cons_ne_nil _ _)) =
      slotInDart W s t := by
  unfold slotInDart
  cases hprev : prevInSlot W t s with
  | none =>
    have hnone := (prevInSlot_eq_none_iff W t s).mp hprev
    have hnil : ((slotEvents W s).filter (fun u ↦ decide (0 ≤ u.val ∧ u.val < t.val))) = [] :=
      List.filter_eq_nil_iff.mpr fun u hu ↦ by
        simp only [decide_eq_true_eq, not_and, not_lt]
        intro _
        exact hnone u hu
    have hslice_nil : slotSlice W s 0 t.val = [] := by
      rw [slotSlice_def, hnil, List.map_nil]
    rw [hslice_nil]
    rfl
  | some t' =>
    have hspec := (prevInSlot_eq_some_iff W t s t').mp hprev
    let lf := (slotEvents W s).filter (fun u ↦ decide (0 ≤ u.val ∧ u.val < t.val))
    have ht'_lf : t' ∈ lf :=
      List.mem_filter.mpr ⟨hspec.1, decide_eq_true ⟨Nat.zero_le _, hspec.2.1⟩⟩
    have hlf_ne : lf ≠ [] := List.ne_nil_of_mem ht'_lf
    have hlast_lf : lf.getLast hlf_ne = t' := by
      have hmem := List.mem_filter.mp (List.getLast_mem hlf_ne)
      rw [decide_eq_true_eq] at hmem
      have h1 : (lf.getLast hlf_ne).val ≤ t'.val := hspec.2.2 _ hmem.1 hmem.2.2
      have h2 : t'.val ≤ (lf.getLast hlf_ne).val :=
        pairwise_le_getLast ((pairwise_slotEvents W s).filter _) hlf_ne ht'_lf
      exact Fin.ext (le_antisymm h1 h2)
    have hslice_ne : slotSlice W s 0 t.val ≠ [] := by
      rw [slotSlice_def]
      exact mt List.map_eq_nil_iff.mp hlf_ne
    rw [List.getLast_cons hslice_ne]
    simp only [slotSlice_def]
    rw [List.getLast_map, hlast_lf]

private lemma slotSlice_mid_getLast {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    {t a : Fin W.numEvents} (ha : a ∈ slotEvents W s) (hlt : a.val < t.val) :
    ∃ hne : slotSlice W s a.val t.val ≠ [],
      (slotSlice W s a.val t.val).getLast hne = slotInDart W s t := by
  have hprev_ne : prevInSlot W t s ≠ none := fun hnone ↦ by
    have := (prevInSlot_eq_none_iff W t s).mp hnone a ha
    omega
  obtain ⟨t', hprev⟩ := Option.ne_none_iff_exists'.mp hprev_ne
  have hspec := (prevInSlot_eq_some_iff W t s t').mp hprev
  have hat' : a.val ≤ t'.val := hspec.2.2 a ha hlt
  let lf := (slotEvents W s).filter (fun u ↦ decide (a.val ≤ u.val ∧ u.val < t.val))
  have ht'_lf : t' ∈ lf :=
    List.mem_filter.mpr ⟨hspec.1, decide_eq_true ⟨hat', hspec.2.1⟩⟩
  have hlf_ne : lf ≠ [] := List.ne_nil_of_mem ht'_lf
  have hslice_ne : slotSlice W s a.val t.val ≠ [] := by
    rw [slotSlice_def]
    exact mt List.map_eq_nil_iff.mp hlf_ne
  have hlast_lf : lf.getLast hlf_ne = t' := by
    have hmem := List.mem_filter.mp (List.getLast_mem hlf_ne)
    rw [decide_eq_true_eq] at hmem
    have h1 : (lf.getLast hlf_ne).val ≤ t'.val := hspec.2.2 _ hmem.1 hmem.2.2
    have h2 : t'.val ≤ (lf.getLast hlf_ne).val :=
      pairwise_le_getLast ((pairwise_slotEvents W s).filter _) hlf_ne ht'_lf
    exact Fin.ext (le_antisymm h1 h2)
  refine ⟨hslice_ne, ?_⟩
  have hget : (slotSlice W s a.val t.val).getLast hslice_ne = slotOutDart W s t' := by
    simp only [slotSlice_def]
    rw [List.getLast_map, hlast_lf]
  rw [hget]
  unfold slotInDart
  rw [hprev]

private lemma slotSlice_head_of_mem {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    {t : Fin W.numEvents} (ht : t ∈ slotEvents W s) {b : ℕ} (hb : t.val < b) :
    ∃ hne : slotSlice W s t.val b ≠ [],
      (slotSlice W s t.val b).head hne = slotOutDart W s t := by
  let lf := (slotEvents W s).filter (fun u ↦ decide (t.val ≤ u.val ∧ u.val < b))
  have ht_lf : t ∈ lf := List.mem_filter.mpr ⟨ht, decide_eq_true ⟨le_rfl, hb⟩⟩
  have hlf_ne : lf ≠ [] := List.ne_nil_of_mem ht_lf
  have hslice_ne : slotSlice W s t.val b ≠ [] := by
    rw [slotSlice_def]
    exact mt List.map_eq_nil_iff.mp hlf_ne
  have hhead_lf : lf.head hlf_ne = t := by
    have hmem := List.mem_filter.mp (List.head_mem hlf_ne)
    rw [decide_eq_true_eq] at hmem
    exact Fin.ext (le_antisymm (pairwise_head_le ((pairwise_slotEvents W s).filter _) hlf_ne ht_lf)
      hmem.2.1)
  refine ⟨hslice_ne, ?_⟩
  simp only [slotSlice_def]
  rw [List.head_map, hhead_lf]

private lemma slotSlice_end_getLast {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    {a : ℕ} (ha : a ≤ (lastEvent W ((W.permAt W.numEvents).symm s)).val) :
    ∃ hne : slotSlice W s a W.numEvents ≠ [],
      (slotSlice W s a W.numEvents).getLast hne =
        slotOutDart W s (lastEvent W ((W.permAt W.numEvents).symm s)) := by
  let q := lastEvent W ((W.permAt W.numEvents).symm s)
  have hq_mem : q ∈ slotEvents W s := by
    have h := lastEvent_mem_slotEvents W ((W.permAt W.numEvents).symm s)
    rwa [Equiv.apply_symm_apply] at h
  let lf := (slotEvents W s).filter (fun u ↦ decide (a ≤ u.val ∧ u.val < W.numEvents))
  have hq_lf : q ∈ lf := List.mem_filter.mpr ⟨hq_mem, decide_eq_true ⟨ha, q.isLt⟩⟩
  have hlf_ne : lf ≠ [] := List.ne_nil_of_mem hq_lf
  have hslice_ne : slotSlice W s a W.numEvents ≠ [] := by
    rw [slotSlice_def]
    exact mt List.map_eq_nil_iff.mp hlf_ne
  have hlast_lf : lf.getLast hlf_ne = q := by
    have hmem := (List.mem_filter.mp (List.getLast_mem hlf_ne)).1
    have hmem' : lf.getLast hlf_ne ∈ slotEvents W (W.permAt W.numEvents
        ((W.permAt W.numEvents).symm s)) := by rwa [Equiv.apply_symm_apply]
    exact Fin.ext (le_antisymm (le_lastEvent_of_mem_slotEvents W _ hmem')
      (pairwise_le_getLast ((pairwise_slotEvents W s).filter _) hlf_ne hq_lf))
  refine ⟨hslice_ne, ?_⟩
  simp only [slotSlice_def]
  rw [List.getLast_map, hlast_lf]

end VertexLinkHelpers

section EventAndSlopeLinkConnectivity

private lemma vertexLink_inl_slotOut_adj {n : ℕ} (W : WiringDiagram n)
    {t : Fin W.numEvents} (j : Fin (n - 1))
    (hgap : t ∈ gapCloseEvents W j)
    {a b : ((wiringPolygonalComplex W).vertexLink (Sum.inl t)).V}
    (ha : a.val = slotOutDart W ⟨j.val + 1, by omega⟩ t)
    (hb : b.val = slotOutDart W ⟨j.val, by omega⟩ t) :
    Nonempty (((wiringPolygonalComplex W).vertexLink (Sum.inl t)).Path a b) := by
  let C := wiringPolygonalComplex W
  have ht_L := mem_slotEvents_of_mem_gapCloseEvents_left W j hgap
  have ht_R := mem_slotEvents_of_mem_gapCloseEvents_right W j hgap
  by_cases hlast : t = lastCloseEvent W j
  · subst hlast
    obtain ⟨hneL, hheadL⟩ :=
      slotSlice_head_of_mem W ⟨j.val, by omega⟩ ht_L (lastCloseEvent W j).isLt
    obtain ⟨hneR, hheadR⟩ :=
      slotSlice_head_of_mem W ⟨j.val + 1, by omega⟩ ht_R (lastCloseEvent W j).isLt
    have hneF : wiringFaceDarts W (.rightGap j) ≠ [] :=
      List.ne_nil_of_length_pos (by have := three_le_wiringFaceDarts_length W (.rightGap j); omega)
    have hheadF : (wiringFaceDarts W (.rightGap j)).head hneF =
        slotOutDart W ⟨j.val, by omega⟩ (lastCloseEvent W j) := by
      have happ : wiringFaceDarts W (.rightGap j) =
          slotSlice W ⟨j.val, by omega⟩ (lastCloseEvent W j).val W.numEvents ++
            ((if W.slope ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩) =
                W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩) then []
              else [(.infSeg (slopeIndex W
                (W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩))), false)]) ++
              (slotSlice W ⟨j.val + 1, by omega⟩ (lastCloseEvent W j).val W.numEvents).reverse.map
                (wiringRev W)) := by
        rw [wiringFaceDarts_rightGap, List.append_assoc]
      simp only [happ, List.head_append_of_ne_nil hneL]
      exact hheadL
    have hlastF : (wiringFaceDarts W (.rightGap j)).getLast hneF =
        wiringRev W (slotOutDart W ⟨j.val + 1, by omega⟩ (lastCloseEvent W j)) := by
      have hrev_ne : (slotSlice W ⟨j.val + 1, by omega⟩
          (lastCloseEvent W j).val W.numEvents).reverse.map (wiringRev W) ≠ [] :=
        mt List.map_eq_nil_iff.mp (List.reverse_ne_nil_iff.mpr hneR)
      have happ : wiringFaceDarts W (.rightGap j) =
          (slotSlice W ⟨j.val, by omega⟩ (lastCloseEvent W j).val W.numEvents ++
            (if W.slope ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩) =
                W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩) then []
              else [(.infSeg (slopeIndex W
                (W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩))), false)])) ++
            (slotSlice W ⟨j.val + 1, by omega⟩ (lastCloseEvent W j).val W.numEvents).reverse.map
              (wiringRev W) := by
        rw [wiringFaceDarts_rightGap]
      simp only [happ, List.getLast_append_of_ne_nil _ hrev_ne, List.getLast_map,
        List.getLast_reverse]
      exact congrArg (wiringRev W) hheadR
    have ha' : a.val = wiringRev W
        (wiringRev W (slotOutDart W ⟨j.val + 1, by omega⟩ (lastCloseEvent W j))) := by
      rw [wiringRev_invol W]; exact ha
    exact vertexLink_path_of_wrap W (.rightGap j) hneF hheadF hlastF ha' hb
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hgap
    have hidx1 : idx + 1 < (gapCloseEvents W j).length := by
      by_contra! hge
      have hidx_eq : idx = (gapCloseEvents W j).length - 1 := by omega
      have : (gapCloseEvents W j)[idx] = lastCloseEvent W j := by
        change _ = (gapCloseEvents W j).getLast (gapCloseEvents_ne_nil W j)
        rw [List.getLast_eq_getElem]
        congr 1
      exact hlast this
    let k : Fin ((gapCloseEvents W j).length - 1) := ⟨idx, by omega⟩
    let c₂ := (gapCloseEvents W j)[idx + 1]'hidx1
    have hlt_c : ((gapCloseEvents W j)[idx]'hidx).val < c₂.val :=
      (List.pairwise_iff_getElem.mp (pairwise_gapCloseEvents W j)) idx (idx + 1) hidx hidx1
        (by omega)
    obtain ⟨hneL, hheadL⟩ := slotSlice_head_of_mem W ⟨j.val, by omega⟩ ht_L hlt_c
    obtain ⟨hneR, hheadR⟩ := slotSlice_head_of_mem W ⟨j.val + 1, by omega⟩ ht_R hlt_c
    have hneF : wiringFaceDarts W (.innerGap j k) ≠ [] :=
      List.ne_nil_of_length_pos
        (by have := three_le_wiringFaceDarts_length W (.innerGap j k); omega)
    have hheadF : (wiringFaceDarts W (.innerGap j k)).head hneF =
        slotOutDart W ⟨j.val, by omega⟩ (gapCloseEvents W j)[idx] := by
      refine (list_head_of_eq hneF (List.append_ne_nil_of_left_ne_nil hneL _)
        (wiringFaceDarts_innerGap W j k)).trans ?_
      dsimp only [k]
      rw [List.head_append_of_ne_nil hneL]
      exact hheadL
    have hlastF : (wiringFaceDarts W (.innerGap j k)).getLast hneF =
        wiringRev W (slotOutDart W ⟨j.val + 1, by omega⟩ (gapCloseEvents W j)[idx]) := by
      have hrev_ne : (slotSlice W ⟨j.val + 1, by omega⟩ ((gapCloseEvents W j)[idx]'hidx).val
          c₂.val).reverse.map (wiringRev W) ≠ [] :=
        mt List.map_eq_nil_iff.mp (List.reverse_ne_nil_iff.mpr hneR)
      refine (list_getLast_of_eq hneF (List.append_ne_nil_of_right_ne_nil _ hrev_ne)
        (wiringFaceDarts_innerGap W j k)).trans ?_
      dsimp only [k]
      rw [List.getLast_append_of_ne_nil _ hrev_ne, List.getLast_map, List.getLast_reverse]
      exact congrArg (wiringRev W) hheadR
    have ha' : a.val = wiringRev W
        (wiringRev W (slotOutDart W ⟨j.val + 1, by omega⟩ (gapCloseEvents W j)[idx])) := by
      rw [wiringRev_invol W]; exact ha
    exact vertexLink_path_of_wrap W (.innerGap j k) hneF hheadF hlastF ha' hb

private lemma vertexLink_inl_slotIn_adj {n : ℕ} (W : WiringDiagram n)
    {t : Fin W.numEvents} (j : Fin (n - 1))
    (hgap : t ∈ gapCloseEvents W j)
    {a b : ((wiringPolygonalComplex W).vertexLink (Sum.inl t)).V}
    (ha : a.val = wiringRev W (slotInDart W ⟨j.val, by omega⟩ t))
    (hb : b.val = wiringRev W (slotInDart W ⟨j.val + 1, by omega⟩ t)) :
    Nonempty (((wiringPolygonalComplex W).vertexLink (Sum.inl t)).Path a b) := by
  have ht_L := mem_slotEvents_of_mem_gapCloseEvents_left W j hgap
  have ht_R := mem_slotEvents_of_mem_gapCloseEvents_right W j hgap
  by_cases hfirst : t = firstCloseEvent W j
  · subst hfirst
    let bot := (.initSeg ⟨j.val, by omega⟩, true) ::
      slotSlice W ⟨j.val, by omega⟩ 0 (firstCloseEvent W j).val
    let top_pre := (.initSeg ⟨j.val + 1, by omega⟩, true) ::
      slotSlice W ⟨j.val + 1, by omega⟩ 0 (firstCloseEvent W j).val
    let bridge : List (WiringDart W) :=
      if W.slope ⟨j.val, by omega⟩ = W.slope ⟨j.val + 1, by omega⟩ then []
      else [(.infSeg (slopeIndex W (W.slope ⟨j.val, by omega⟩)), false)]
    have hlast_bot : bot.getLast (List.cons_ne_nil _ _) =
        slotInDart W ⟨j.val, by omega⟩ (firstCloseEvent W j) :=
      cons_initSeg_slotSlice_getLast W _ ht_L
    have hbot_eq :
        bot = bot.dropLast ++ [slotInDart W ⟨j.val, by omega⟩ (firstCloseEvent W j)] := by
      rw [← hlast_bot]
      exact (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
    have hlast_top : top_pre.getLast (List.cons_ne_nil _ _) =
        slotInDart W ⟨j.val + 1, by omega⟩ (firstCloseEvent W j) :=
      cons_initSeg_slotSlice_getLast W _ ht_R
    have htop_eq : top_pre.reverse.map (wiringRev W) =
        wiringRev W (slotInDart W ⟨j.val + 1, by omega⟩ (firstCloseEvent W j)) ::
          (top_pre.dropLast.reverse.map (wiringRev W)) := by
      have h := List.dropLast_append_getLast (l := top_pre) (List.cons_ne_nil _ _)
      rw [hlast_top] at h
      conv_lhs => rw [← h]
      simp [List.reverse_append]
    have hface : wiringFaceDarts W (.leftGap j) =
        bot.dropLast ++ slotInDart W ⟨j.val, by omega⟩ (firstCloseEvent W j) ::
          wiringRev W (slotInDart W ⟨j.val + 1, by omega⟩ (firstCloseEvent W j)) ::
          (top_pre.dropLast.reverse.map (wiringRev W) ++ bridge) := by
      rw [wiringFaceDarts_leftGap]
      change bot ++ top_pre.reverse.map (wiringRev W) ++ bridge = _
      rw [hbot_eq, htop_eq]
      simp [List.append_assoc]
    exact vertexLink_path_of_adj W (.leftGap j) hface ha hb
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hgap
    have hidx_pos : 0 < idx := by
      by_contra! hz
      have h0 : idx = 0 := by omega
      subst h0
      have : (gapCloseEvents W j)[0] = firstCloseEvent W j := by
        change _ = (gapCloseEvents W j).head (gapCloseEvents_ne_nil W j)
        rw [List.head_eq_getElem]
      exact hfirst this
    let k : Fin ((gapCloseEvents W j).length - 1) := ⟨idx - 1, by omega⟩
    let c₁ := (gapCloseEvents W j)[idx - 1]'(by omega)
    have hlt_c : c₁.val < ((gapCloseEvents W j)[idx]'hidx).val :=
      (List.pairwise_iff_getElem.mp (pairwise_gapCloseEvents W j)) (idx - 1) idx
        (by omega) hidx (by omega)
    have hc₁_L :=
      mem_slotEvents_of_mem_gapCloseEvents_left W j (List.getElem_mem (n := idx - 1) (by omega))
    have hc₁_R :=
      mem_slotEvents_of_mem_gapCloseEvents_right W j (List.getElem_mem (n := idx - 1) (by omega))
    obtain ⟨hneL, hlastL⟩ := slotSlice_mid_getLast W ⟨j.val, by omega⟩ hc₁_L hlt_c
    obtain ⟨hneR, hlastR⟩ := slotSlice_mid_getLast W ⟨j.val + 1, by omega⟩ hc₁_R hlt_c
    let sL := slotSlice W ⟨j.val, by omega⟩ c₁.val (gapCloseEvents W j)[idx].val
    let sR := slotSlice W ⟨j.val + 1, by omega⟩ c₁.val (gapCloseEvents W j)[idx].val
    have hsL_eq :
        sL = sL.dropLast ++ [slotInDart W ⟨j.val, by omega⟩ (gapCloseEvents W j)[idx]] := by
      have h : sL.dropLast ++ [sL.getLast hneL] = sL := List.dropLast_append_getLast hneL
      rw [hlastL] at h
      exact h.symm
    have hsR_eq : sR.reverse.map (wiringRev W) =
        wiringRev W (slotInDart W ⟨j.val + 1, by omega⟩ (gapCloseEvents W j)[idx]) ::
          (sR.dropLast.reverse.map (wiringRev W)) := by
      have h : sR.dropLast ++ [sR.getLast hneR] = sR := List.dropLast_append_getLast hneR
      rw [hlastR] at h
      conv_lhs => rw [← h]
      simp [List.reverse_append]
    have hface : wiringFaceDarts W (.innerGap j k) =
        sL.dropLast ++ slotInDart W ⟨j.val, by omega⟩ (gapCloseEvents W j)[idx] ::
          wiringRev W (slotInDart W ⟨j.val + 1, by omega⟩ (gapCloseEvents W j)[idx]) ::
          sR.dropLast.reverse.map (wiringRev W) := by
      rw [wiringFaceDarts_innerGap]
      have hk1_eq : k.val + 1 = idx := by dsimp [k]; omega
      have hc1_eq : (gapCloseEvents W j)[k.val]'(by omega) = c₁ := rfl
      have hc2_eq : (gapCloseEvents W j)[k.val + 1]'(by omega) =
          (gapCloseEvents W j)[idx]'hidx := list_getElem_congr hk1_eq (by omega) hidx
      change slotSlice W ⟨j.val, by omega⟩ ((gapCloseEvents W j)[k.val]'(by omega)).val
            ((gapCloseEvents W j)[k.val + 1]'(by omega)).val ++
          (slotSlice W ⟨j.val + 1, by omega⟩ ((gapCloseEvents W j)[k.val]'(by omega)).val
            ((gapCloseEvents W j)[k.val + 1]'(by omega)).val).reverse.map (wiringRev W) = _
      have heqL : slotSlice W ⟨j.val, by omega⟩ ((gapCloseEvents W j)[k.val]'(by omega)).val
            ((gapCloseEvents W j)[k.val + 1]'(by omega)).val = sL := by
        dsimp only [sL]; rw [congrArg Fin.val hc1_eq, congrArg Fin.val hc2_eq]
      have heqR : slotSlice W ⟨j.val + 1, by omega⟩ ((gapCloseEvents W j)[k.val]'(by omega)).val
            ((gapCloseEvents W j)[k.val + 1]'(by omega)).val = sR := by
        dsimp only [sR]; rw [congrArg Fin.val hc1_eq, congrArg Fin.val hc2_eq]
      rw [heqL, heqR, hsL_eq, hsR_eq]
      simp [List.append_assoc]
    exact vertexLink_path_of_adj W (.innerGap j k) hface ha hb

private lemma vertexLink_inl_left_bridge {n : ℕ} (W : WiringDiagram n)
    (t : Fin W.numEvents)
    {a b : ((wiringPolygonalComplex W).vertexLink (Sum.inl t)).V}
    (ha : a.val = wiringRev W (slotInDart W ⟨W.leftIdx t, lt_trans (W.lt_idx t)
        (W.rightIdx_lt t)⟩ t))
    (hb : b.val = slotOutDart W ⟨W.leftIdx t, lt_trans (W.lt_idx t) (W.rightIdx_lt t)⟩ t) :
    Nonempty (((wiringPolygonalComplex W).vertexLink (Sum.inl t)).Path a b) := by
  let l := W.leftIdx t
  have hl_lt : l < n := lt_trans (W.lt_idx t) (W.rightIdx_lt t)
  let s : Fin n := ⟨l, hl_lt⟩
  have ht_s : t ∈ slotEvents W s := (mem_slotEvents_iff W s).mpr ⟨le_rfl, (W.lt_idx t).le⟩
  by_cases hl0 : l = 0
  · have hs0 : s = ⟨0, by have := W.two_le; omega⟩ := Fin.ext (by dsimp [s]; omega)
    let L := (.initSeg s, true) :: slotSlice W s 0 t.val
    have hlast_L : L.getLast (List.cons_ne_nil _ _) = slotInDart W s t :=
      cons_initSeg_slotSlice_getLast W s ht_s
    have hL_eq : L = L.dropLast ++ [slotInDart W s t] := by
      rw [← hlast_L]; exact (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
    have hfull : (.initSeg s, true) :: slotSlice W s 0 W.numEvents =
        L.dropLast ++ slotInDart W s t :: slotOutDart W s t ::
          slotSlice W s (t.val + 1) W.numEvents := by
      rw [slotSlice_split W s ht_s (Nat.zero_le _) t.isLt]
      change ((.initSeg s, true) :: slotSlice W s 0 t.val) ++
          slotOutDart W s t :: slotSlice W s (t.val + 1) W.numEvents = _
      change L ++ _ = _
      rw [hL_eq]
      simp [List.append_assoc]
    have hface : wiringFaceDarts W .bottomFace =
        [] ++ (L.dropLast ++ slotInDart W s t :: slotOutDart W s t ::
          slotSlice W s (t.val + 1) W.numEvents).reverse.map (wiringRev W) ++
          [infWrapDart W] := by
      rw [wiringFaceDarts_bottomFace, ← hs0, hfull]
      simp
    exact vertexLink_path_of_rev_adj W .bottomFace hface ha hb
  · let j : Fin (n - 1) := ⟨l - 1, by omega⟩
    have hj_succ : (⟨j.val + 1, by omega⟩ : Fin n) = s := Fin.ext (by dsimp [j, s]; omega)
    have ht_not_gap : t ∉ gapCloseEvents W j := by
      rw [mem_gapCloseEvents_iff]
      intro ⟨h1, _⟩
      dsimp [j, l] at h1
      omega
    by_cases hlt0 : t.val < (firstCloseEvent W j).val
    · let L := (.initSeg s, true) :: slotSlice W s 0 t.val
      have hlast_L : L.getLast (List.cons_ne_nil _ _) = slotInDart W s t :=
        cons_initSeg_slotSlice_getLast W s ht_s
      have hL_eq : L = L.dropLast ++ [slotInDart W s t] := by
        rw [← hlast_L]; exact (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
      have htop_split : (.initSeg ⟨j.val + 1, by omega⟩, true) ::
          slotSlice W ⟨j.val + 1, by omega⟩ 0 (firstCloseEvent W j).val =
          L.dropLast ++ slotInDart W s t :: slotOutDart W s t ::
            slotSlice W s (t.val + 1) (firstCloseEvent W j).val := by
        rw [hj_succ, slotSlice_split W s ht_s (Nat.zero_le _) hlt0]
        change L ++ slotOutDart W s t :: _ = _
        rw [hL_eq]
        simp [List.append_assoc]
      let bot := (.initSeg ⟨j.val, by omega⟩, true) ::
        slotSlice W ⟨j.val, by omega⟩ 0 (firstCloseEvent W j).val
      let bridge : List (WiringDart W) :=
        if W.slope ⟨j.val, by omega⟩ = W.slope ⟨j.val + 1, by omega⟩ then []
        else [(.infSeg (slopeIndex W (W.slope ⟨j.val, by omega⟩)), false)]
      have hface : wiringFaceDarts W (.leftGap j) =
          bot ++ (L.dropLast ++ slotInDart W s t :: slotOutDart W s t ::
            slotSlice W s (t.val + 1) (firstCloseEvent W j).val).reverse.map (wiringRev W) ++
            bridge := by
        rw [wiringFaceDarts_leftGap, ← htop_split]
      exact vertexLink_path_of_rev_adj W (.leftGap j) hface ha hb
    · by_cases hleL : (lastCloseEvent W j).val ≤ t.val
      · have hneL : (lastCloseEvent W j).val < t.val :=
          lt_of_le_of_ne hleL fun heq ↦ ht_not_gap ((Fin.ext heq) ▸ lastCloseEvent_mem W j)
        have hcL_R := mem_slotEvents_of_mem_gapCloseEvents_right W j (lastCloseEvent_mem W j)
        rw [hj_succ] at hcL_R
        obtain ⟨hne_mid, hlast_mid⟩ := slotSlice_mid_getLast W s hcL_R hneL
        let L := slotSlice W s (lastCloseEvent W j).val t.val
        have hL_eq : L = L.dropLast ++ [slotInDart W s t] := by
          have h : L.dropLast ++ [L.getLast hne_mid] = L := List.dropLast_append_getLast hne_mid
          rw [hlast_mid] at h
          exact h.symm
        have htop_split : slotSlice W ⟨j.val + 1, by omega⟩ (lastCloseEvent W j).val W.numEvents =
            L.dropLast ++ slotInDart W s t :: slotOutDart W s t ::
              slotSlice W s (t.val + 1) W.numEvents := by
          rw [hj_succ, slotSlice_split W s ht_s hleL t.isLt]
          change L ++ slotOutDart W s t :: _ = _
          rw [hL_eq]
          simp [List.append_assoc]
        let bot := slotSlice W ⟨j.val, by omega⟩ (lastCloseEvent W j).val W.numEvents
        let bridge : List (WiringDart W) :=
          if W.slope ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩) =
              W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩) then []
          else [(.infSeg (slopeIndex W (W.slope
            ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩))), false)]
        have hface : wiringFaceDarts W (.rightGap j) =
            (bot ++ bridge) ++ (L.dropLast ++ slotInDart W s t :: slotOutDart W s t ::
              slotSlice W s (t.val + 1) W.numEvents).reverse.map (wiringRev W) ++ [] := by
          dsimp only [bot, bridge]
          rw [wiringFaceDarts_rightGap, ← htop_split]
          simp [List.append_assoc]
        exact vertexLink_path_of_rev_adj W (.rightGap j) hface ha hb
      · have hge0 : ((gapCloseEvents W j).head (gapCloseEvents_ne_nil W j)).val ≤ t.val := by
          change (firstCloseEvent W j).val ≤ t.val; omega
        have hltL : t.val < ((gapCloseEvents W j).getLast (gapCloseEvents_ne_nil W j)).val := by
          change t.val < (lastCloseEvent W j).val; omega
        obtain ⟨k, hk, -⟩ := existsUnique_bracket_of_pairwise
          (pairwise_gapCloseEvents W j) (gapCloseEvents_ne_nil W j) hge0 hltL
        have hk_lt : k.val < (gapCloseEvents W j).length := by omega
        have hk1_lt : k.val + 1 < (gapCloseEvents W j).length := by omega
        let c₁ := (gapCloseEvents W j)[k.val]'hk_lt
        let c₂ := (gapCloseEvents W j)[k.val + 1]'hk1_lt
        have hc₁_R := mem_slotEvents_of_mem_gapCloseEvents_right W j (List.getElem_mem hk_lt)
        rw [hj_succ] at hc₁_R
        have hlt1 : c₁.val < t.val := lt_of_le_of_ne hk.1 fun heq ↦
          ht_not_gap ((Fin.ext heq) ▸ List.getElem_mem hk_lt)
        obtain ⟨hne_mid, hlast_mid⟩ := slotSlice_mid_getLast W s hc₁_R hlt1
        let L := slotSlice W s c₁.val t.val
        have hL_eq : L = L.dropLast ++ [slotInDart W s t] := by
          have h : L.dropLast ++ [L.getLast hne_mid] = L := List.dropLast_append_getLast hne_mid
          rw [hlast_mid] at h
          exact h.symm
        have htop_split : slotSlice W ⟨j.val + 1, by omega⟩ c₁.val c₂.val =
            L.dropLast ++ slotInDart W s t :: slotOutDart W s t ::
              slotSlice W s (t.val + 1) c₂.val := by
          dsimp only [c₁, c₂]
          rw [hj_succ, slotSlice_split W s ht_s hk.1 hk.2]
          change L ++ slotOutDart W s t :: _ = _
          rw [hL_eq]
          simp [List.append_assoc]
        have hface : wiringFaceDarts W (.innerGap j k) =
            slotSlice W ⟨j.val, by omega⟩ c₁.val c₂.val ++
              (L.dropLast ++ slotInDart W s t :: slotOutDart W s t ::
                slotSlice W s (t.val + 1) c₂.val).reverse.map (wiringRev W) ++ [] := by
          rw [wiringFaceDarts_innerGap]
          change slotSlice W ⟨j.val, by omega⟩ c₁.val c₂.val ++
            (slotSlice W ⟨j.val + 1, by omega⟩ c₁.val c₂.val).reverse.map (wiringRev W) = _
          rw [← htop_split]
          simp
        exact vertexLink_path_of_rev_adj W (.innerGap j k) hface ha hb

private lemma vertexLink_inl_connected {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents) :
    ((wiringPolygonalComplex W).vertexLink (Sum.inl t)).Connected := by
  let C := wiringPolygonalComplex W
  let l := W.leftIdx t
  have hl_lt : l < n := lt_trans (W.lt_idx t) (W.rightIdx_lt t)
  let s₀ : Fin n := ⟨l, hl_lt⟩
  let a₀ : (C.vertexLink (Sum.inl t)).V :=
    ⟨slotOutDart W s₀ t, by
      change (wiringGraph W).src (slotOutDart W s₀ t) = Sum.inl t
      exact wiringSrc_slotOutDart W ((mem_slotEvents_iff W s₀).mpr ⟨le_rfl, (W.lt_idx t).le⟩)⟩
  refine (SerreGraph.connected_iff _).mpr
    ⟨⟨a₀⟩, SerreGraph.preconnected_of_forall_nonempty_path _ a₀ fun a ↦ ?_⟩
  have hslotOut_reach : ∀ (k : ℕ) (hk : l + k ≤ W.rightIdx t),
      let s : Fin n := ⟨l + k, lt_of_le_of_lt hk (W.rightIdx_lt t)⟩
      let v : (C.vertexLink (Sum.inl t)).V :=
        ⟨slotOutDart W s t, wiringSrc_slotOutDart W
          ((mem_slotEvents_iff W s).mpr ⟨by dsimp [s]; omega, hk⟩)⟩
      Nonempty ((C.vertexLink (Sum.inl t)).Path a₀ v) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨by convert Quiver.Path.nil⟩
    | succ k ih =>
      intro hk
      have hk' : l + k ≤ W.rightIdx t := by omega
      let j : Fin (n - 1) := ⟨l + k, by have := W.rightIdx_lt t; omega⟩
      have hgap : t ∈ gapCloseEvents W j :=
        (mem_gapCloseEvents_iff W j).mpr ⟨by dsimp [j]; omega, hk⟩
      let sPrev : Fin n := ⟨l + k, by have := W.rightIdx_lt t; omega⟩
      let vPrev : (C.vertexLink (Sum.inl t)).V :=
        ⟨slotOutDart W sPrev t, wiringSrc_slotOutDart W
          ((mem_slotEvents_iff W sPrev).mpr ⟨by dsimp [sPrev]; omega, hk'⟩)⟩
      let sNext : Fin n := ⟨l + (k + 1), lt_of_le_of_lt hk (W.rightIdx_lt t)⟩
      let vNext : (C.vertexLink (Sum.inl t)).V :=
        ⟨slotOutDart W sNext t, wiringSrc_slotOutDart W
          ((mem_slotEvents_iff W sNext).mpr ⟨by dsimp [sNext]; omega, hk⟩)⟩
      obtain ⟨p1⟩ := ih hk'
      obtain ⟨p2⟩ := (vertexLink_inl_slotOut_adj W j hgap (a := vNext) (b := vPrev)
        rfl rfl).map fun p ↦ p.reverse
      exact ⟨p1.comp p2⟩
  have hb₀_reach :
      let b₀ : (C.vertexLink (Sum.inl t)).V :=
        ⟨wiringRev W (slotInDart W s₀ t), wiringSrc_rev_slotInDart W
          ((mem_slotEvents_iff W s₀).mpr ⟨le_rfl, (W.lt_idx t).le⟩)⟩
      Nonempty ((C.vertexLink (Sum.inl t)).Path a₀ b₀) := by
    intro b₀
    exact (vertexLink_inl_left_bridge W t (a := b₀) (b := a₀) rfl rfl).map fun p ↦ p.reverse
  have hslotIn_reach : ∀ (k : ℕ) (hk : l + k ≤ W.rightIdx t),
      let s : Fin n := ⟨l + k, lt_of_le_of_lt hk (W.rightIdx_lt t)⟩
      let v : (C.vertexLink (Sum.inl t)).V :=
        ⟨wiringRev W (slotInDart W s t), wiringSrc_rev_slotInDart W
          ((mem_slotEvents_iff W s).mpr ⟨by dsimp [s]; omega, hk⟩)⟩
      Nonempty ((C.vertexLink (Sum.inl t)).Path a₀ v) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact hb₀_reach
    | succ k ih =>
      intro hk
      have hk' : l + k ≤ W.rightIdx t := by omega
      let j : Fin (n - 1) := ⟨l + k, by have := W.rightIdx_lt t; omega⟩
      have hgap : t ∈ gapCloseEvents W j :=
        (mem_gapCloseEvents_iff W j).mpr ⟨by dsimp [j]; omega, hk⟩
      let sPrev : Fin n := ⟨l + k, by have := W.rightIdx_lt t; omega⟩
      let vPrev : (C.vertexLink (Sum.inl t)).V :=
        ⟨wiringRev W (slotInDart W sPrev t), wiringSrc_rev_slotInDart W
          ((mem_slotEvents_iff W sPrev).mpr ⟨by dsimp [sPrev]; omega, hk'⟩)⟩
      let sNext : Fin n := ⟨l + (k + 1), lt_of_le_of_lt hk (W.rightIdx_lt t)⟩
      let vNext : (C.vertexLink (Sum.inl t)).V :=
        ⟨wiringRev W (slotInDart W sNext t), wiringSrc_rev_slotInDart W
          ((mem_slotEvents_iff W sNext).mpr ⟨by dsimp [sNext]; omega, hk⟩)⟩
      obtain ⟨p1⟩ := ih hk'
      obtain ⟨p2⟩ := vertexLink_inl_slotIn_adj W j hgap (a := vPrev) (b := vNext) rfl rfl
      exact ⟨p1.comp p2⟩
  rcases a with ⟨⟨g, b⟩, hg⟩
  have hg' : wiringSrc W (g, b) = Sum.inl t := hg
  cases g with
  | initSeg i =>
    cases b
    · change wiringSegTgt W (.initSeg i) = Sum.inl t at hg'
      rw [wiringSegTgt_initSeg] at hg'
      have hfirst : firstEvent W i = t := Sum.inl.inj hg'
      have hi_ev : W.inEvent t i := hfirst ▸ firstEvent_inEvent W i
      have hp_perm : W.permAt t.val i = i := permAt_le_firstEvent W i hfirst.symm.le
      have hi_range : l ≤ i.val ∧ i.val ≤ W.rightIdx t := by
        have h := (W.inEvent_iff t i).mp hi_ev; rwa [hp_perm] at h
      have hprev : prevInSlot W t i = none := by
        rw [prevInSlot_eq_none_iff]
        exact fun u hu ↦ hfirst ▸ firstEvent_le_of_mem_slotEvents W i hu
      have hd_eq : (WiringGeomEdge.initSeg i, false) = wiringRev W (slotInDart W i t) := by
        unfold slotInDart; rw [hprev, wiringRev_apply]; rfl
      obtain ⟨p⟩ := hslotIn_reach (i.val - l) (by omega)
      have hv : (⟨(WiringGeomEdge.initSeg i, false), hg⟩ : (C.vertexLink (Sum.inl t)).V) =
          ⟨wiringRev W (slotInDart W ⟨l + (i.val - l), by omega⟩ t),
            wiringSrc_rev_slotInDart W
              ((mem_slotEvents_iff W _).mpr ⟨by dsimp; omega, by dsimp; omega⟩)⟩ := by
        apply Subtype.ext
        have hi_eq : (⟨l + (i.val - l), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        dsimp only; rw [hi_eq, ← hd_eq]
      exact ⟨hv ▸ p⟩
    · change wiringSegSrc W (.initSeg i) = Sum.inl t at hg'; cases hg'
  | infSeg k =>
    cases b
    · change wiringSegTgt W (.infSeg k) = Sum.inl t at hg'; cases hg'
    · change wiringSegSrc W (.infSeg k) = Sum.inl t at hg'; cases hg'
  | eventSeg t' i hi =>
    cases b
    · change wiringSegTgt W (.eventSeg t' i hi) = Sum.inl t at hg'
      let s' := W.permAt (t'.val + 1) i
      have ht'_mem := (mem_slotEvents_iff W s').mpr ((inEvent_iff_permAt_succ W t' i).mp hi)
      have hnext_eq : nextAfter W t' s' = some t := by
        cases hnx : nextAfter W t' s' with
        | none =>
          have : wiringSegTgt W (.eventSeg t' i hi) = Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩ := by
            change (match nextAfter W t' s' with | some u => Sum.inl u | none => _) = _
            rw [hnx]
          rw [this] at hg'; cases hg'
        | some t'' =>
          have : wiringSegTgt W (.eventSeg t' i hi) = Sum.inl t'' := by
            change (match nextAfter W t' s' with | some u => Sum.inl u | none => _) = _
            rw [hnx]
          rw [this] at hg'
          exact congrArg some (Sum.inl.inj hg')
      have hstep := permAt_eq_of_nextAfter W ht'_mem hnext_eq
      dsimp only [s'] at hstep
      rw [Equiv.symm_apply_apply] at hstep
      let s₀ := W.permAt t.val i
      have hs₀_eq : s' = s₀ := hstep.1.symm
      have hi_ev : W.inEvent t i := hstep.2.1
      have hs₀_range : l ≤ s₀.val ∧ s₀.val ≤ W.rightIdx t := (W.inEvent_iff t i).mp hi_ev
      have hprev_eq : prevInSlot W t s₀ = some t' := by
        rw [← hs₀_eq]; exact hstep.2.2
      have hslot_eq : slotOutGeomEdge W s₀ t' = .eventSeg t' i hi := by
        have ht'_s₀ : t' ∈ slotEvents W s₀ := hs₀_eq ▸ ht'_mem
        rw [slotOutGeomEdge_of_mem W ht'_s₀]
        have hii : (W.permAt (t'.val + 1)).symm s₀ = i := by
          rw [← hs₀_eq]; exact Equiv.symm_apply_apply _ _
        have hcongr : ∀ {i₁ i₂ : Fin n} (hi₁ : W.inEvent t' i₁) (hi₂ : W.inEvent t' i₂),
            i₁ = i₂ →
            (WiringGeomEdge.eventSeg t' i₁ hi₁ : WiringGeomEdge W) = .eventSeg t' i₂ hi₂ := by
          rintro i₁ _ hi₁ hi₂ rfl; rfl
        exact hcongr _ hi hii
      have hd_eq : (WiringGeomEdge.eventSeg t' i hi, false) =
          wiringRev W (slotInDart W s₀ t) := by
        unfold slotInDart
        rw [hprev_eq]
        dsimp only
        rw [slotOutDart_def, wiringRev_apply, hslot_eq]
        rfl
      obtain ⟨p⟩ := hslotIn_reach (s₀.val - l) (by omega)
      have hv : (⟨(WiringGeomEdge.eventSeg t' i hi, false), hg⟩ :
          (C.vertexLink (Sum.inl t)).V) =
          ⟨wiringRev W (slotInDart W ⟨l + (s₀.val - l), by omega⟩ t),
            wiringSrc_rev_slotInDart W
              ((mem_slotEvents_iff W _).mpr ⟨by dsimp; omega, by dsimp; omega⟩)⟩ := by
        apply Subtype.ext
        have hs_eq : (⟨l + (s₀.val - l), by omega⟩ : Fin n) = s₀ := Fin.ext (by dsimp; omega)
        dsimp only; rw [hs_eq, ← hd_eq]
      exact ⟨hv ▸ p⟩
    · change wiringSegSrc W (.eventSeg t' i hi) = Sum.inl t at hg'
      have ht_eq : t' = t := Sum.inl.inj hg'
      subst ht_eq
      let s := W.permAt (t'.val + 1) i
      have hs_range : l ≤ s.val ∧ s.val ≤ W.rightIdx t' := (inEvent_iff_permAt_succ W t' i).mp hi
      have hs_mem : t' ∈ slotEvents W s := (mem_slotEvents_iff W s).mpr hs_range
      have hslot_eq : slotOutGeomEdge W s t' = .eventSeg t' i hi := by
        rw [slotOutGeomEdge_of_mem W hs_mem]
        have hii : (W.permAt (t'.val + 1)).symm s = i := Equiv.symm_apply_apply _ _
        have hcongr : ∀ {i₁ i₂ : Fin n} (hi₁ : W.inEvent t' i₁) (hi₂ : W.inEvent t' i₂),
            i₁ = i₂ →
            (WiringGeomEdge.eventSeg t' i₁ hi₁ : WiringGeomEdge W) = .eventSeg t' i₂ hi₂ := by
          rintro i₁ _ hi₁ hi₂ rfl; rfl
        exact hcongr _ hi hii
      have hd_eq : (WiringGeomEdge.eventSeg t' i hi, true) = slotOutDart W s t' := by
        rw [slotOutDart_def, hslot_eq]
      obtain ⟨p⟩ := hslotOut_reach (s.val - l) (by omega)
      have hv : (⟨(WiringGeomEdge.eventSeg t' i hi, true), hg⟩ :
          (C.vertexLink (Sum.inl t')).V) =
          ⟨slotOutDart W ⟨l + (s.val - l), by omega⟩ t',
            wiringSrc_slotOutDart W
              ((mem_slotEvents_iff W _).mpr ⟨by dsimp; omega, by dsimp; omega⟩)⟩ := by
        apply Subtype.ext
        have hs_eq : (⟨l + (s.val - l), by omega⟩ : Fin n) = s := Fin.ext (by dsimp; omega)
        dsimp only; rw [hs_eq, ← hd_eq]
      exact ⟨hv ▸ p⟩

private lemma vertexLink_inr_initSeg_step {n : ℕ} (W : WiringDiagram n)
    (p : ↥(Set.range W.slope)) (j : Fin (n - 1))
    (hs1 : W.slope ⟨j.val, by omega⟩ = p.val)
    (hs2 : W.slope ⟨j.val + 1, by omega⟩ = p.val)
    {a b : ((wiringPolygonalComplex W).vertexLink (Sum.inr p)).V}
    (ha : a.val = (.initSeg ⟨j.val, by omega⟩, true))
    (hb : b.val = (.initSeg ⟨j.val + 1, by omega⟩, true)) :
    Nonempty (((wiringPolygonalComplex W).vertexLink (Sum.inr p)).Path a b) := by
  let c₀ := firstCloseEvent W j
  let bot := (.initSeg ⟨j.val, by omega⟩, true) :: slotSlice W ⟨j.val, by omega⟩ 0 c₀.val
  let top := ((.initSeg ⟨j.val + 1, by omega⟩, true) ::
    slotSlice W ⟨j.val + 1, by omega⟩ 0 c₀.val).reverse.map (wiringRev W)
  have hsl : W.slope ⟨j.val, by omega⟩ = W.slope ⟨j.val + 1, by omega⟩ := hs1.trans hs2.symm
  have heq_left : wiringFaceDarts W (.leftGap j) = bot ++ top := by
    rw [wiringFaceDarts_leftGap]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsl h, List.append_nil]
  have hneF : wiringFaceDarts W (.leftGap j) ≠ [] :=
    List.ne_nil_of_length_pos (by have := three_le_wiringFaceDarts_length W (.leftGap j); omega)
  have htop_ne : top ≠ [] := by simp [top]
  have hheadF :
      (wiringFaceDarts W (.leftGap j)).head hneF = (.initSeg ⟨j.val, by omega⟩, true) := by
    refine (list_head_of_eq hneF (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _)
      heq_left).trans ?_
    rw [List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
    rfl
  have hlastF : (wiringFaceDarts W (.leftGap j)).getLast hneF =
      (.initSeg ⟨j.val + 1, by omega⟩, false) := by
    refine (list_getLast_of_eq hneF (List.append_ne_nil_of_right_ne_nil _ htop_ne)
      heq_left).trans ?_
    rw [List.getLast_append_of_ne_nil _ htop_ne]
    simp only [top, List.getLast_map, List.getLast_reverse, List.head_cons, wiringRev_apply,
      Bool.not_true]
  have hb' : b.val = wiringRev W (.initSeg ⟨j.val + 1, by omega⟩, false) := by
    rw [wiringRev_apply, Bool.not_false]; exact hb
  exact (vertexLink_path_of_wrap W (.leftGap j) hneF hheadF hlastF hb' ha).map fun p ↦ p.reverse

private lemma vertexLink_inr_connected {n : ℕ} (W : WiringDiagram n)
    (p : ↥(Set.range W.slope)) :
    ((wiringPolygonalComplex W).vertexLink (Sum.inr p)).Connected := by
  let C := wiringPolygonalComplex W
  let k₀ : Fin (slopeFinset W).card := slopeIndex W p.val
  have hk₀ : slopeFun W k₀ = p := slopeFun_slopeIndex W p.property
  let k₁ : Fin (slopeFinset W).card := (finRotate (slopeFinset W).card).symm k₀
  have hk₁ : slopeFun W (finRotate (slopeFinset W).card k₁) = p := by
    rw [Equiv.apply_symm_apply, hk₀]
  let a₀ : (C.vertexLink (Sum.inr p)).V := ⟨(.infSeg k₀, true), congrArg Sum.inr hk₀⟩
  refine (SerreGraph.connected_iff _).mpr
    ⟨⟨a₀⟩, SerreGraph.preconnected_of_forall_nonempty_path _ a₀ fun a ↦ ?_⟩
  let SL : Finset (Fin n) := Finset.univ.filter (fun i ↦ W.slope i = p.val)
  have hSL_ne : SL.Nonempty := by
    obtain ⟨i, hi⟩ := p.property; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let iMax := SL.max' hSL_ne
  let iMin := SL.min' hSL_ne
  have hiMax_mem : W.slope iMax = p.val := (Finset.mem_filter.mp (Finset.max'_mem SL hSL_ne)).2
  have hiMin_mem : W.slope iMin = p.val := (Finset.mem_filter.mp (Finset.min'_mem SL hSL_ne)).2
  have hiMax_path :
      let vMax : (C.vertexLink (Sum.inr p)).V :=
        ⟨(.initSeg iMax, true), congrArg Sum.inr (Subtype.ext hiMax_mem)⟩
      Nonempty ((C.vertexLink (Sum.inr p)).Path a₀ vMax) := by
    intro vMax
    by_cases him : iMax.val = n - 1
    · have hp_last : p.val = W.slope ⟨n - 1, by have := W.two_le; omega⟩ := by
        have h : iMax = ⟨n - 1, by have := W.two_le; omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hiMax_mem, h]
      have hk_last : k₀ = ⟨(slopeFinset W).card - 1, by have := two_le_slopeCard W; omega⟩ := by
        dsimp [k₀]; rw [hp_last]; exact slopeIndex_last W
      have hneF : wiringFaceDarts W .topFace ≠ [] :=
        List.ne_nil_of_length_pos (by have := three_le_wiringFaceDarts_length W .topFace; omega)
      have hheadF : (wiringFaceDarts W .topFace).head hneF = (.initSeg iMax, true) := by
        have h : iMax = ⟨n - 1, by have := W.two_le; omega⟩ := Fin.ext (by dsimp; omega)
        refine (list_head_of_eq hneF (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _)
          (wiringFaceDarts_topFace W)).trans ?_
        rw [List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons, h]
      have hlastF : (wiringFaceDarts W .topFace).getLast hneF = (.infSeg k₀, false) := by
        refine (list_getLast_of_eq hneF
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          (wiringFaceDarts_topFace W)).trans ?_
        rw [List.getLast_append_singleton, infWrapDart_def, hk_last]
      have ha₀ : a₀.val = wiringRev W (.infSeg k₀, false) := by
        rw [wiringRev_apply, Bool.not_false]
      exact vertexLink_path_of_wrap W .topFace hneF hheadF hlastF ha₀ rfl
    · let j : Fin (n - 1) := ⟨iMax.val, by have := iMax.isLt; omega⟩
      have hne_s : W.slope ⟨j.val, by omega⟩ ≠ W.slope ⟨j.val + 1, by omega⟩ := fun heq ↦ by
        have hmem : (⟨j.val + 1, by omega⟩ : Fin n) ∈ SL :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hiMax_mem⟩
        have hle := Finset.le_max' SL _ hmem
        have hv : j.val + 1 ≤ iMax.val := hle
        dsimp [j] at hv; omega
      have hneF : wiringFaceDarts W (.leftGap j) ≠ [] :=
        List.ne_nil_of_length_pos (by have := three_le_wiringFaceDarts_length W (.leftGap j); omega)
      have hheadF : (wiringFaceDarts W (.leftGap j)).head hneF = (.initSeg iMax, true) := by
        refine (list_head_of_eq hneF
          (List.append_ne_nil_of_left_ne_nil
            (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) _)
          (wiringFaceDarts_leftGap W j)).trans ?_
        rw [List.head_append_of_ne_nil
            (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _),
          List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
      have hlastF : (wiringFaceDarts W (.leftGap j)).getLast hneF = (.infSeg k₀, false) := by
        have heq_list : wiringFaceDarts W (.leftGap j) =
            (((.initSeg ⟨j.val, by omega⟩, true) ::
              slotSlice W ⟨j.val, by omega⟩ 0 (firstCloseEvent W j).val) ++
              (((.initSeg ⟨j.val + 1, by omega⟩, true) ::
                slotSlice W ⟨j.val + 1, by omega⟩ 0 (firstCloseEvent W j).val).reverse.map
                  (wiringRev W))) ++
              [(.infSeg (slopeIndex W (W.slope ⟨j.val, by omega⟩)), false)] := by
          rw [wiringFaceDarts_leftGap]; dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_s]
        refine (list_getLast_of_eq hneF
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          heq_list).trans ?_
        rw [List.getLast_append_singleton]
        change (WiringGeomEdge.infSeg (slopeIndex W (W.slope ⟨j.val, by omega⟩)), false) = _
        have hj_eq : (⟨j.val, by omega⟩ : Fin n) = iMax := Fin.ext rfl
        rw [hj_eq, hiMax_mem]
      have ha₀ : a₀.val = wiringRev W (.infSeg k₀, false) := by
        rw [wiringRev_apply, Bool.not_false]
      exact vertexLink_path_of_wrap W (.leftGap j) hneF hheadF hlastF ha₀ rfl
  have hinit_reach : ∀ (i : Fin n) (hi : W.slope i = p.val),
      let v : (C.vertexLink (Sum.inr p)).V :=
        ⟨(.initSeg i, true), congrArg Sum.inr (Subtype.ext hi)⟩
      Nonempty ((C.vertexLink (Sum.inr p)).Path a₀ v) := by
    intro i hi
    have hle : i.val ≤ iMax.val :=
      Finset.le_max' SL i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hwalk : ∀ (k : ℕ) (hk : i.val + k ≤ iMax.val),
        let u : Fin n := ⟨i.val + k, by omega⟩
        have hu : W.slope u = p.val := le_antisymm
          (hi ▸ W.slope_antitone (Fin.le_def.mpr (Nat.le_add_right i.val k)))
          (hiMax_mem ▸ W.slope_antitone (Fin.le_def.mpr hk))
        let vu : (C.vertexLink (Sum.inr p)).V :=
          ⟨(.initSeg u, true), congrArg Sum.inr (Subtype.ext hu)⟩
        let vi : (C.vertexLink (Sum.inr p)).V :=
          ⟨(.initSeg i, true), congrArg Sum.inr (Subtype.ext hi)⟩
        Nonempty ((C.vertexLink (Sum.inr p)).Path vi vu) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hi0 : (⟨i.val + 0, by omega⟩ : Fin n) = i := Fin.ext rfl
        have hu0 : W.slope ⟨i.val + 0, by omega⟩ = p.val := le_antisymm
          (hi ▸ W.slope_antitone (Fin.le_def.mpr (Nat.le_add_right i.val 0)))
          (hiMax_mem ▸ W.slope_antitone (Fin.le_def.mpr hk))
        have hv : (⟨(.initSeg ⟨i.val + 0, by omega⟩, true),
            congrArg Sum.inr (Subtype.ext hu0)⟩ :
            (C.vertexLink (Sum.inr p)).V) =
            ⟨(.initSeg i, true), congrArg Sum.inr (Subtype.ext hi)⟩ := by
          apply Subtype.ext; dsimp only; rw [hi0]
        exact ⟨hv ▸ Quiver.Path.nil⟩
      | succ k ih =>
        intro hk
        have hk' : i.val + k ≤ iMax.val := by omega
        let uPrev : Fin n := ⟨i.val + k, by omega⟩
        have huPrev : W.slope uPrev = p.val := le_antisymm
          (hi ▸ W.slope_antitone (Fin.le_def.mpr (Nat.le_add_right i.val k)))
          (hiMax_mem ▸ W.slope_antitone (Fin.le_def.mpr hk'))
        let uNext : Fin n := ⟨i.val + (k + 1), by omega⟩
        have huNext : W.slope uNext = p.val := le_antisymm
          (hi ▸ W.slope_antitone (Fin.le_def.mpr (Nat.le_add_right i.val (k + 1))))
          (hiMax_mem ▸ W.slope_antitone (Fin.le_def.mpr hk))
        let j : Fin (n - 1) := ⟨i.val + k, by have := iMax.isLt; omega⟩
        obtain ⟨p1⟩ := ih hk'
        obtain ⟨p2⟩ := vertexLink_inr_initSeg_step W p j
          (by change W.slope uPrev = p.val; exact huPrev)
          (by change W.slope uNext = p.val; exact huNext)
          (a := ⟨(.initSeg uPrev, true), congrArg Sum.inr (Subtype.ext huPrev)⟩)
          (b := ⟨(.initSeg uNext, true), congrArg Sum.inr (Subtype.ext huNext)⟩) rfl rfl
        exact ⟨p1.comp p2⟩
    obtain ⟨p1⟩ := hiMax_path
    obtain ⟨p2⟩ := hwalk d hd.symm.le
    have hmax_eq : (⟨i.val + d, by omega⟩ : Fin n) = iMax := Fin.ext (by dsimp; omega)
    have hud : W.slope ⟨i.val + d, by omega⟩ = p.val := le_antisymm
      (hi ▸ W.slope_antitone (Fin.le_def.mpr (Nat.le_add_right i.val d)))
      (hiMax_mem ▸ W.slope_antitone (Fin.le_def.mpr hd.symm.le))
    have hvi : (⟨(.initSeg iMax, true), congrArg Sum.inr (Subtype.ext hiMax_mem)⟩ :
        (C.vertexLink (Sum.inr p)).V) =
        ⟨(.initSeg ⟨i.val + d, by omega⟩, true), congrArg Sum.inr (Subtype.ext hud)⟩ := by
      apply Subtype.ext; dsimp only; rw [hmax_eq]
    exact ⟨p1.comp (hvi ▸ p2.reverse)⟩
  have hk1_reach :
      let v₁ : (C.vertexLink (Sum.inr p)).V := ⟨(.infSeg k₁, false), congrArg Sum.inr hk₁⟩
      Nonempty ((C.vertexLink (Sum.inr p)).Path a₀ v₁) := by
    intro v₁
    obtain ⟨pInit⟩ := hinit_reach iMin hiMin_mem
    let vMin : (C.vertexLink (Sum.inr p)).V :=
      ⟨(.initSeg iMin, true), congrArg Sum.inr (Subtype.ext hiMin_mem)⟩
    have hv_bridge : Nonempty ((C.vertexLink (Sum.inr p)).Path vMin v₁) := by
      by_cases him0 : iMin.val = 0
      · have hp0 : p.val = W.slope ⟨0, by have := W.two_le; omega⟩ := by
          have h : iMin = ⟨0, by have := W.two_le; omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hiMin_mem, h]
        have hk0_zero : k₀ = ⟨0, by have := two_le_slopeCard W; omega⟩ := by
          dsimp [k₀]; rw [hp0]; exact slopeIndex_zero W
        have hk1_last : k₁ = ⟨(slopeFinset W).card - 1, by
            have := two_le_slopeCard W; omega⟩ := by
          dsimp [k₁]; apply (finRotate (slopeFinset W).card).injective
          rw [Equiv.apply_symm_apply, hk0_zero]
          have hM := two_le_slopeCard W
          apply Fin.ext
          rw [Fin.coe_finRotate_eq_ite,
            ite_eq_left_iff.mpr fun hne ↦ absurd (by dsimp only; omega) hne]
        have hi0 : iMin = ⟨0, by have := W.two_le; omega⟩ := Fin.ext (by dsimp; omega)
        let P := ((slotSlice W ⟨0, by have := W.two_le; omega⟩ 0 W.numEvents).reverse.map
          (wiringRev W))
        have hface : wiringFaceDarts W .bottomFace =
            P ++ (.initSeg iMin, false) :: (.infSeg k₁, false) :: [] := by
          rw [wiringFaceDarts_bottomFace, infWrapDart_def, hk1_last, hi0,
            List.reverse_cons, List.map_append, List.map_singleton, wiringRev_apply,
            Bool.not_true, List.append_assoc]
          rfl
        have hvMin' : vMin.val = wiringRev W (.initSeg iMin, false) := by
          rw [wiringRev_apply, Bool.not_false]
        exact vertexLink_path_of_adj W .bottomFace hface hvMin' rfl
      · let j : Fin (n - 1) := ⟨iMin.val - 1, by omega⟩
        have hj_succ : (⟨j.val + 1, by omega⟩ : Fin n) = iMin := Fin.ext (by dsimp [j]; omega)
        have hne_s : W.slope ⟨j.val, by omega⟩ ≠ W.slope ⟨j.val + 1, by omega⟩ := fun heq ↦ by
          have hmem : (⟨j.val, by omega⟩ : Fin n) ∈ SL :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans (hj_succ ▸ hiMin_mem)⟩
          have hle := Finset.min'_le SL _ hmem
          have hv : iMin.val ≤ j.val := hle
          dsimp [j] at hv; omega
        have hk_rot : slopeIndex W (W.slope ⟨j.val, by omega⟩) = k₁ := by
          apply (finRotate (slopeFinset W).card).injective
          rw [Equiv.apply_symm_apply]
          change finRotate (slopeFinset W).card (slopeIndex W (W.slope ⟨j.val, by omega⟩)) = k₀
          let kL := slopeIndex W (W.slope ⟨j.val, by omega⟩)
          have hp_succ : W.slope ⟨j.val + 1, by omega⟩ = p.val := hj_succ ▸ hiMin_mem
          have hlt_sl : p.val < W.slope ⟨j.val, by omega⟩ :=
            lt_of_le_of_ne (hp_succ ▸ W.slope_antitone (Fin.le_def.mpr (Nat.le_succ j.val)))
              (fun heq ↦ hne_s (heq.symm.trans hp_succ.symm))
          have hlt_k : kL < k₀ := (slopeIndex_lt_iff W ⟨_, rfl⟩ p.property).mpr hlt_sl
          have hsucc : k₀.val = kL.val + 1 := by
            by_contra! hne
            have hgap : kL.val + 1 < k₀.val := by omega
            let km : Fin (slopeFinset W).card := ⟨kL.val + 1, by omega⟩
            have hsm1 : (slopeFun W km).val < W.slope ⟨j.val, by omega⟩ := by
              have hs : (slopeFun W km).val < (slopeFun W kL).val :=
                slopeFun_strictAnti W (by dsimp [km]; exact Nat.lt_succ_self kL.val : kL < km)
              dsimp only [kL] at hs
              rwa [congrArg Subtype.val (slopeFun_slopeIndex W ⟨_, rfl⟩)] at hs
            have hsm2 : p.val < (slopeFun W km).val := by
              have hs : (slopeFun W k₀).val < (slopeFun W km).val :=
                slopeFun_strictAnti W (Fin.lt_def.mpr hgap : km < k₀)
              rwa [congrArg Subtype.val hk₀] at hs
            obtain ⟨u, hu⟩ := (slopeFun W km).property
            rcases le_or_gt u.val j.val with huj | huj
            · have := W.slope_antitone (Fin.le_def.mpr huj : u ≤ ⟨j.val, by omega⟩)
              omega
            · have := W.slope_antitone (Fin.le_def.mpr (by dsimp [j] at huj ⊢; omega) :
                iMin ≤ u)
              rw [hiMin_mem] at this
              omega
          apply Fin.ext
          rw [Fin.coe_finRotate_eq_ite]
          have hlt_len : kL.val + 1 ≠ (slopeFinset W).card := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt_len]
          exact hsucc.symm
        let c₀ := firstCloseEvent W j
        let bot := (.initSeg ⟨j.val, by omega⟩, true) :: slotSlice W ⟨j.val, by omega⟩ 0 c₀.val
        let P := (slotSlice W ⟨j.val + 1, by omega⟩ 0 c₀.val).reverse.map (wiringRev W)
        have htop : ((.initSeg ⟨j.val + 1, by omega⟩, true) ::
            slotSlice W ⟨j.val + 1, by omega⟩ 0 c₀.val).reverse.map (wiringRev W) =
            P ++ [(.initSeg iMin, false)] := by
          dsimp only [P]
          rw [hj_succ, List.reverse_cons, List.map_append, List.map_singleton, wiringRev_apply,
            Bool.not_true]
        have hface : wiringFaceDarts W (.leftGap j) =
            (bot ++ P) ++ (.initSeg iMin, false) :: (.infSeg k₁, false) :: [] := by
          rw [wiringFaceDarts_leftGap]
          change bot ++ ((.initSeg ⟨j.val + 1, by omega⟩, true) ::
              slotSlice W ⟨j.val + 1, by omega⟩ 0 c₀.val).reverse.map (wiringRev W) ++
            (if W.slope ⟨j.val, by omega⟩ = W.slope ⟨j.val + 1, by omega⟩ then []
              else [(.infSeg (slopeIndex W (W.slope ⟨j.val, by omega⟩)), false)]) = _
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_s, hk_rot, htop]
          simp only [List.append_assoc]
          rfl
        have hvMin' : vMin.val = wiringRev W (.initSeg iMin, false) := by
          rw [wiringRev_apply, Bool.not_false]
        exact vertexLink_path_of_adj W (.leftGap j) hface hvMin' rfl
    exact ⟨pInit.comp hv_bridge.some⟩
  let gSlope : Fin n → ℤ := fun q ↦ W.slope ((W.permAt W.numEvents).symm q)
  let SR : Finset (Fin n) := Finset.univ.filter (fun q ↦ gSlope q = p.val)
  have hSR_ne : SR.Nonempty := by
    obtain ⟨i, hi⟩ := p.property
    refine ⟨W.permAt W.numEvents i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp [gSlope]; rw [Equiv.symm_apply_apply]; exact hi
  let qMin := SR.min' hSR_ne
  let qMax := SR.max' hSR_ne
  have hqMin_mem : gSlope qMin = p.val := (Finset.mem_filter.mp (Finset.min'_mem SR hSR_ne)).2
  have hqMax_mem : gSlope qMax = p.val := (Finset.mem_filter.mp (Finset.max'_mem SR hSR_ne)).2
  let lastOutRev : Fin n → WiringDart W := fun q ↦
    wiringRev W (slotOutDart W q (lastEvent W ((W.permAt W.numEvents).symm q)))
  have hperm_last : ∀ i : Fin n,
      W.permAt ((lastEvent W i).val + 1) i = W.permAt W.numEvents i := by
    intro i
    classical
    let T := Finset.univ.filter (fun t : Fin W.numEvents ↦ W.inEvent t i)
    have hT : T.Nonempty :=
      ⟨lastEvent W i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastEvent_inEvent W i⟩⟩
    let tM := T.max' hT
    have htM_ev : W.inEvent tM i := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
    have hnot : ∀ u : Fin W.numEvents,
        tM.val + 1 ≤ u.val → u.val < W.numEvents → ¬ W.inEvent u i := fun u hu1 _ hu_ev ↦ by
      have hle := Finset.le_max' T u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_ev⟩)
      have hv : u.val ≤ tM.val := hle
      omega
    have hperm := permAt_eq_of_forall_not_inEvent W i (Nat.succ_le_of_lt tM.isLt) le_rfl hnot
    have htM_mem : tM ∈ slotEvents W (W.permAt W.numEvents i) := by
      rw [mem_slotEvents_iff, hperm]; exact (inEvent_iff_permAt_succ W tM i).mp htM_ev
    have htM_eq : tM = lastEvent W i := Fin.ext (le_antisymm
      (le_lastEvent_of_mem_slotEvents W i htM_mem)
      (Finset.le_max' T (lastEvent W i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastEvent_inEvent W i⟩)))
    rw [← htM_eq, hperm]
  have hlast_src : ∀ q : Fin n, gSlope q = p.val →
      (wiringGraph W).src (lastOutRev q) = Sum.inr p := by
    intro q hq
    let i := (W.permAt W.numEvents).symm q
    have hq_mem : lastEvent W i ∈ slotEvents W q := by
      have h := lastEvent_mem_slotEvents W i; rwa [Equiv.apply_symm_apply] at h
    have hperm : W.permAt ((lastEvent W i).val + 1) i = q := by
      rw [hperm_last i, Equiv.apply_symm_apply]
    have hnone : nextAfter W (lastEvent W i) q = none := by
      have h := nextAfter_lastEvent W i; rwa [hperm] at h
    change (wiringGraph W).tgt (slotOutDart W q (lastEvent W i)) = Sum.inr p
    rw [wiringTgt_slotOutDart_of_none W hq_mem hnone]
    exact congrArg Sum.inr (Subtype.ext hq)
  have hqMin_reach :
      let vMin : (C.vertexLink (Sum.inr p)).V :=
        ⟨lastOutRev qMin, hlast_src qMin hqMin_mem⟩
      Nonempty ((C.vertexLink (Sum.inr p)).Path a₀ vMin) := by
    intro vMin
    by_cases hqm0 : qMin.val = 0
    · have hq0 : qMin = ⟨0, by have := W.two_le; omega⟩ := Fin.ext (by dsimp; omega)
      have hp_last : p.val = W.slope ⟨n - 1, by have := W.two_le; omega⟩ := by
        rw [← hqMin_mem, hq0]
        exact slope_permAt_end_zero W
      have hk_last : k₀ = ⟨(slopeFinset W).card - 1, by have := two_le_slopeCard W; omega⟩ := by
        dsimp [k₀]; rw [hp_last]; exact slopeIndex_last W
      obtain ⟨hne0, hlast0⟩ :=
        slotSlice_end_getLast W ⟨0, by have := W.two_le; omega⟩ (Nat.zero_le _)
      have hneF : wiringFaceDarts W .bottomFace ≠ [] :=
        List.ne_nil_of_length_pos (by have := three_le_wiringFaceDarts_length W .bottomFace; omega)
      let sl0 := slotSlice W ⟨0, by have := W.two_le; omega⟩ 0 W.numEvents
      let L := (.initSeg ⟨0, by have := W.two_le; omega⟩, true) :: sl0
      have hL_last : L.getLast (List.cons_ne_nil _ _) =
          slotOutDart W ⟨0, by have := W.two_le; omega⟩
            (lastEvent W ((W.permAt W.numEvents).symm ⟨0, by have := W.two_le; omega⟩)) := by
        rw [List.getLast_cons hne0]; exact hlast0
      have hrev_ne : L.reverse.map (wiringRev W) ≠ [] := by simp [L]
      have hheadF : (wiringFaceDarts W .bottomFace).head hneF = lastOutRev qMin := by
        refine (list_head_of_eq hneF (List.append_ne_nil_of_left_ne_nil hrev_ne _)
          (wiringFaceDarts_bottomFace W)).trans ?_
        rw [List.head_append_of_ne_nil hrev_ne, List.head_map, List.head_reverse, hL_last, ← hq0]
      have hlastF : (wiringFaceDarts W .bottomFace).getLast hneF = (.infSeg k₀, false) := by
        refine (list_getLast_of_eq hneF
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          (wiringFaceDarts_bottomFace W)).trans ?_
        rw [List.getLast_append_singleton, infWrapDart_def, hk_last]
      have ha₀ : a₀.val = wiringRev W (.infSeg k₀, false) := by
        rw [wiringRev_apply, Bool.not_false]
      exact vertexLink_path_of_wrap W .bottomFace hneF hheadF hlastF ha₀ rfl
    · let j : Fin (n - 1) := ⟨qMin.val - 1, by omega⟩
      have hj_succ : (⟨j.val + 1, by omega⟩ : Fin n) = qMin := Fin.ext (by dsimp [j]; omega)
      have hne_s : W.slope ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩) ≠
          W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩) := fun heq ↦ by
        have hmem : (⟨j.val, by omega⟩ : Fin n) ∈ SR :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans (hj_succ ▸ hqMin_mem)⟩
        have hle := Finset.min'_le SR _ hmem
        have hv : qMin.val ≤ j.val := hle
        dsimp [j] at hv; omega
      have hcL_R := mem_slotEvents_of_mem_gapCloseEvents_right W j (lastCloseEvent_mem W j)
      have hle_last : (lastCloseEvent W j).val ≤
          (lastEvent W ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩)).val := by
        apply le_lastEvent_of_mem_slotEvents W _
        rwa [Equiv.apply_symm_apply]
      obtain ⟨hneR, hlastR⟩ :=
        slotSlice_end_getLast W ⟨j.val + 1, by omega⟩ hle_last
      let slR := slotSlice W ⟨j.val + 1, by omega⟩ (lastCloseEvent W j).val W.numEvents
      have hslR : slR.reverse.map (wiringRev W) =
          lastOutRev qMin :: (slR.dropLast.reverse.map (wiringRev W)) := by
        have h := List.dropLast_append_getLast hneR
        rw [hlastR] at h
        conv_lhs => dsimp only [slR]; rw [← h]
        rw [List.reverse_append, List.reverse_singleton, List.map_append, List.map_singleton,
          List.singleton_append]
        dsimp only [lastOutRev, slR]
        rw [hj_succ]
      have hk_bridge : slopeIndex W
          (W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩)) = k₀ := by
        have hval : W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩) = p.val :=
          hj_succ ▸ hqMin_mem
        rw [hval]
      have hface : wiringFaceDarts W (.rightGap j) =
          slotSlice W ⟨j.val, by omega⟩ (lastCloseEvent W j).val W.numEvents ++
            (.infSeg k₀, false) :: lastOutRev qMin ::
              (slR.dropLast.reverse.map (wiringRev W)) := by
        rw [wiringFaceDarts_rightGap]
        dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_s, hk_bridge]
        change slotSlice W ⟨j.val, by omega⟩ (lastCloseEvent W j).val W.numEvents ++
          [(.infSeg k₀, false)] ++ slR.reverse.map (wiringRev W) = _
        rw [hslR, List.append_assoc]
        rfl
      have ha₀ : a₀.val = wiringRev W (.infSeg k₀, false) := by
        rw [wiringRev_apply, Bool.not_false]
      exact vertexLink_path_of_adj W (.rightGap j) hface ha₀ rfl
  have hlastOut_step : ∀ (j : Fin (n - 1)),
      gSlope ⟨j.val, by omega⟩ = p.val → gSlope ⟨j.val + 1, by omega⟩ = p.val →
      ∀ {u v : (C.vertexLink (Sum.inr p)).V},
        u.val = lastOutRev ⟨j.val, by omega⟩ → v.val = lastOutRev ⟨j.val + 1, by omega⟩ →
        Nonempty ((C.vertexLink (Sum.inr p)).Path u v) := by
    intro j hs1 hs2 u v hu hv
    have hsl : W.slope ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩) =
        W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩) := hs1.trans hs2.symm
    have hleL : (lastCloseEvent W j).val ≤
        (lastEvent W ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩)).val := by
      apply le_lastEvent_of_mem_slotEvents W _
      rw [Equiv.apply_symm_apply]
      exact mem_slotEvents_of_mem_gapCloseEvents_left W j (lastCloseEvent_mem W j)
    have hleR : (lastCloseEvent W j).val ≤
        (lastEvent W ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩)).val := by
      apply le_lastEvent_of_mem_slotEvents W _
      rw [Equiv.apply_symm_apply]
      exact mem_slotEvents_of_mem_gapCloseEvents_right W j (lastCloseEvent_mem W j)
    obtain ⟨hneL, hlastL⟩ := slotSlice_end_getLast W ⟨j.val, by omega⟩ hleL
    obtain ⟨hneR, hlastR⟩ := slotSlice_end_getLast W ⟨j.val + 1, by omega⟩ hleR
    let slL := slotSlice W ⟨j.val, by omega⟩ (lastCloseEvent W j).val W.numEvents
    let slR := slotSlice W ⟨j.val + 1, by omega⟩ (lastCloseEvent W j).val W.numEvents
    let dL := slotOutDart W ⟨j.val, by omega⟩
      (lastEvent W ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩))
    have hslL : slL = slL.dropLast ++ [dL] := by
      have h := (List.dropLast_append_getLast hneL).symm
      rw [hlastL] at h
      exact h
    have hslR : slR.reverse.map (wiringRev W) =
        lastOutRev ⟨j.val + 1, by omega⟩ :: (slR.dropLast.reverse.map (wiringRev W)) := by
      have h := List.dropLast_append_getLast hneR
      rw [hlastR] at h
      conv_lhs => dsimp only [slR]; rw [← h]
      rw [List.reverse_append, List.reverse_singleton, List.map_append, List.map_singleton,
        List.singleton_append]
    have hface : wiringFaceDarts W (.rightGap j) =
        slL.dropLast ++ dL :: lastOutRev ⟨j.val + 1, by omega⟩ ::
          (slR.dropLast.reverse.map (wiringRev W)) := by
      rw [wiringFaceDarts_rightGap]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsl h, List.append_nil]
      change slL ++ slR.reverse.map (wiringRev W) = _
      conv_lhs => rw [hslL, hslR, List.append_assoc]
      rfl
    exact vertexLink_path_of_adj W (.rightGap j) hface hu hv
  have hlastOut_reach : ∀ (q : Fin n) (hq : gSlope q = p.val),
      let v : (C.vertexLink (Sum.inr p)).V := ⟨lastOutRev q, hlast_src q hq⟩
      Nonempty ((C.vertexLink (Sum.inr p)).Path a₀ v) := by
    intro q hq
    have hle : qMin.val ≤ q.val :=
      Finset.min'_le SR q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hwalk : ∀ (k : ℕ) (hk : qMin.val + k ≤ q.val),
        let u : Fin n := ⟨qMin.val + k, by omega⟩
        have hu : gSlope u = p.val := le_antisymm
          (hq ▸ slope_permAt_end_mono W (Fin.le_def.mpr hk))
          (hqMin_mem ▸ slope_permAt_end_mono W (Fin.le_def.mpr (Nat.le_add_right _ _)))
        let vMin : (C.vertexLink (Sum.inr p)).V := ⟨lastOutRev qMin, hlast_src qMin hqMin_mem⟩
        let vu : (C.vertexLink (Sum.inr p)).V := ⟨lastOutRev u, hlast_src u hu⟩
        Nonempty ((C.vertexLink (Sum.inr p)).Path vMin vu) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hq0 : (⟨qMin.val + 0, by omega⟩ : Fin n) = qMin := Fin.ext rfl
        have hu0 : gSlope ⟨qMin.val + 0, by omega⟩ = p.val := le_antisymm
          (hq ▸ slope_permAt_end_mono W (Fin.le_def.mpr hk))
          (hqMin_mem ▸ slope_permAt_end_mono W (Fin.le_def.mpr (Nat.le_add_right qMin.val 0)))
        have hv : (⟨lastOutRev ⟨qMin.val + 0, by omega⟩, hlast_src _ hu0⟩ :
            (C.vertexLink (Sum.inr p)).V) = ⟨lastOutRev qMin, hlast_src qMin hqMin_mem⟩ := by
          apply Subtype.ext; dsimp only; rw [hq0]
        exact ⟨hv ▸ Quiver.Path.nil⟩
      | succ k ih =>
        intro hk
        have hk' : qMin.val + k ≤ q.val := by omega
        let uPrev : Fin n := ⟨qMin.val + k, by omega⟩
        have huPrev : gSlope uPrev = p.val := le_antisymm
          (hq ▸ slope_permAt_end_mono W (Fin.le_def.mpr hk'))
          (hqMin_mem ▸ slope_permAt_end_mono W (Fin.le_def.mpr (Nat.le_add_right _ _)))
        let uNext : Fin n := ⟨qMin.val + (k + 1), by omega⟩
        have huNext : gSlope uNext = p.val := le_antisymm
          (hq ▸ slope_permAt_end_mono W (Fin.le_def.mpr hk))
          (hqMin_mem ▸ slope_permAt_end_mono W (Fin.le_def.mpr (Nat.le_add_right _ _)))
        let j : Fin (n - 1) := ⟨qMin.val + k, by have := q.isLt; omega⟩
        obtain ⟨p1⟩ := ih hk'
        obtain ⟨p2⟩ := hlastOut_step j
          (by change gSlope uPrev = p.val; exact huPrev)
          (by change gSlope uNext = p.val; exact huNext)
          (u := ⟨lastOutRev uPrev, hlast_src uPrev huPrev⟩)
          (v := ⟨lastOutRev uNext, hlast_src uNext huNext⟩) rfl rfl
        exact ⟨p1.comp p2⟩
    obtain ⟨p1⟩ := hqMin_reach
    obtain ⟨p2⟩ := hwalk d hd.symm.le
    have hq_eq : (⟨qMin.val + d, by omega⟩ : Fin n) = q := Fin.ext (by dsimp; omega)
    have hud : gSlope ⟨qMin.val + d, by omega⟩ = p.val := le_antisymm
      (hq ▸ slope_permAt_end_mono W (Fin.le_def.mpr hd.symm.le))
      (hqMin_mem ▸ slope_permAt_end_mono W (Fin.le_def.mpr (Nat.le_add_right qMin.val d)))
    have hvu : (⟨lastOutRev q, hlast_src q hq⟩ : (C.vertexLink (Sum.inr p)).V) =
        ⟨lastOutRev ⟨qMin.val + d, by omega⟩, hlast_src _ hud⟩ := by
      apply Subtype.ext; dsimp only; rw [hq_eq]
    exact ⟨p1.comp (hvu ▸ p2)⟩
  rcases a with ⟨⟨g, b⟩, hg⟩
  have hg' : wiringSrc W (g, b) = Sum.inr p := hg
  cases g with
  | infSeg k =>
    cases b
    · change wiringSegTgt W (.infSeg k) = Sum.inr p at hg'
      rw [wiringSegTgt_infSeg] at hg'
      have hk_eq : k = k₁ := (finRotate _).injective
        ((slopeFun_eq_iff W).mp ((Sum.inr.inj hg').trans hk₁.symm))
      obtain ⟨p1⟩ := hk1_reach
      have hv : (⟨(WiringGeomEdge.infSeg k, false), hg⟩ : (C.vertexLink (Sum.inr p)).V) =
          ⟨(.infSeg k₁, false), congrArg Sum.inr hk₁⟩ := by
        apply Subtype.ext; dsimp only; rw [hk_eq]
      exact ⟨hv ▸ p1⟩
    · change wiringSegSrc W (.infSeg k) = Sum.inr p at hg'
      rw [wiringSegSrc_infSeg] at hg'
      have hk_eq : k = k₀ := (slopeFun_eq_iff W).mp ((Sum.inr.inj hg').trans hk₀.symm)
      have hv : (⟨(WiringGeomEdge.infSeg k, true), hg⟩ : (C.vertexLink (Sum.inr p)).V) =
          a₀ := by
        apply Subtype.ext; dsimp only [a₀]; rw [hk_eq]
      exact ⟨hv ▸ Quiver.Path.nil⟩
  | initSeg i =>
    cases b
    · change wiringSegTgt W (.initSeg i) = Sum.inr p at hg'; cases hg'
    · change wiringSegSrc W (.initSeg i) = Sum.inr p at hg'
      rw [wiringSegSrc_initSeg] at hg'
      have hi_sl : W.slope i = p.val := congrArg Subtype.val (Sum.inr.inj hg')
      exact hinit_reach i hi_sl
  | eventSeg t i hi =>
    cases b
    · change wiringSegTgt W (.eventSeg t i hi) = Sum.inr p at hg'
      have hnone : nextAfter W t (W.permAt (t.val + 1) i) = none := by
        cases hnx : nextAfter W t (W.permAt (t.val + 1) i) with
        | none => rfl
        | some t' =>
          have : wiringSegTgt W (.eventSeg t i hi) = Sum.inl t' := by
            change (match nextAfter W t (W.permAt (t.val + 1) i) with
              | some u => Sum.inl u | none => _) = _
            rw [hnx]
          rw [this] at hg'; cases hg'
      have ht_last : t = lastEvent W i := (nextAfter_eq_none_iff_eq_lastEvent W hi).mp hnone
      have hi_sl : W.slope i = p.val := by
        have h : wiringSegTgt W (.eventSeg t i hi) = Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩ := by
          change (match nextAfter W t (W.permAt (t.val + 1) i) with
            | some u => Sum.inl u | none => _) = _
          rw [hnone]
        rw [h] at hg'
        exact congrArg Subtype.val (Sum.inr.inj hg')
      let q := W.permAt W.numEvents i
      have hq_sl : gSlope q = p.val := by
        dsimp [gSlope, q]; rw [Equiv.symm_apply_apply]; exact hi_sl
      have hq_mem : lastEvent W i ∈ slotEvents W q := by
        dsimp [q]; exact lastEvent_mem_slotEvents W i
      have hslot_eq : slotOutGeomEdge W q (lastEvent W i) =
          .eventSeg (lastEvent W i) i (lastEvent_inEvent W i) := by
        rw [slotOutGeomEdge_of_mem W hq_mem]
        have hii : (W.permAt ((lastEvent W i).val + 1)).symm q = i := by
          apply (W.permAt ((lastEvent W i).val + 1)).symm_apply_eq.mpr
          exact (hperm_last i).symm
        have hcongr : ∀ {i₁ i₂ : Fin n} (hi₁ : W.inEvent (lastEvent W i) i₁)
            (hi₂ : W.inEvent (lastEvent W i) i₂), i₁ = i₂ →
            (WiringGeomEdge.eventSeg (lastEvent W i) i₁ hi₁ : WiringGeomEdge W) =
              .eventSeg (lastEvent W i) i₂ hi₂ := by
          rintro i₁ _ hi₁ hi₂ rfl; rfl
        exact hcongr _ (lastEvent_inEvent W i) hii
      have hd_eq : (WiringGeomEdge.eventSeg t i hi, false) = lastOutRev q := by
        subst ht_last
        dsimp only [lastOutRev, q]
        rw [Equiv.symm_apply_apply, slotOutDart_def, wiringRev_apply, hslot_eq]; rfl
      obtain ⟨p1⟩ := hlastOut_reach q hq_sl
      have hv : (⟨(WiringGeomEdge.eventSeg t i hi, false), hg⟩ :
          (C.vertexLink (Sum.inr p)).V) = ⟨lastOutRev q, hlast_src q hq_sl⟩ := by
        apply Subtype.ext; exact hd_eq
      exact ⟨hv ▸ p1⟩
    · change wiringSegSrc W (.eventSeg t i hi) = Sum.inr p at hg'; cases hg'

end EventAndSlopeLinkConnectivity

section SurfaceModelDefinition

/-- Every vertex of `wiringPolygonalComplex W` satisfies
`TauCeti.PolygonalComplex.HasSurfaceLink`. -/
theorem hasSurfaceLink_wiringPolygonalComplex {n : ℕ} (W : WiringDiagram n)
    (v : (wiringPolygonalComplex W).graph.V) :
    (wiringPolygonalComplex W).HasSurfaceLink v := by
  have : Finite (wiringPolygonalComplex W).Face := inferInstanceAs (Finite (WiringFace W))
  refine ((wiringPolygonalComplex W).hasSurfaceLink_iff v).2
    ⟨inferInstance, ?_, .inl fun e _ ↦ linkDegree_wiringPolygonalComplex W e⟩
  rcases v with t | p
  · exact vertexLink_inl_connected W t
  · exact vertexLink_inr_connected W p

/-- The closed non-orientable projective polygonal surface model realizing `W : WiringDiagram n`. -/
@[expose] def wiringSurfaceModel {n : ℕ} (W : WiringDiagram n) :
    TauCeti.SurfaceModel.{0, 0, 0} where
  toPolygonalComplex := wiringPolygonalComplex W
  finite_face := inferInstanceAs (Finite (WiringFace W))
  connected := connected_wiringGraph W
  hasSurfaceLink := hasSurfaceLink_wiringPolygonalComplex W

/-- Underlying polygonal complex of `wiringSurfaceModel W`. -/
lemma wiringSurfaceModel_toPolygonalComplex {n : ℕ} (W : WiringDiagram n) :
    (wiringSurfaceModel W).toPolygonalComplex = wiringPolygonalComplex W := rfl

end SurfaceModelDefinition

end PaperLib.LineArrangement
