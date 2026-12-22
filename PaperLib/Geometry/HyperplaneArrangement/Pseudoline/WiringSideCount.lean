module

public import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringPolygonalComplex

/-!
# Face Side Counts and Link Degrees of Wiring Diagram Complexes

This module classifies every face incidence of every dart of
`PaperLib.LineArrangement.wiringGraph W` in `PaperLib.LineArrangement.wiringPolygonalComplex W`,
proving exact face-membership characterizations for initial, event-segment, and infinity darts,
computing `sideCount d` on every dart, and concluding that every dart has `linkDegree = 2` (so the
complex has empty boundary), unconditionally under standard Lean axioms.

## Main definitions

No new public definitions are introduced; all results characterize the face incidences and link
degrees of `PaperLib.LineArrangement.wiringPolygonalComplex W`.

## Main results

- `PaperLib.LineArrangement.mem_wiringFaceDarts_initSeg_true`,
  `PaperLib.LineArrangement.mem_wiringFaceDarts_initSeg_false`: exact face incidence of
  initial-bridge darts.
- `PaperLib.LineArrangement.existsUnique_face_slotOutDart`,
  `PaperLib.LineArrangement.existsUnique_face_revSlotOutDart`: unique face containing each forward
  and reversed event-segment dart.
- `PaperLib.LineArrangement.notMem_wiringFaceDarts_infSeg_true`,
  `PaperLib.LineArrangement.mem_wiringFaceDarts_infWrapDart`,
  `PaperLib.LineArrangement.existsTwo_face_infSeg_false`: infinity darts never appear positively
  and appear in exactly two distinct faces negatively.
- `PaperLib.LineArrangement.sideCount_wiringPolygonalComplex`,
  `PaperLib.LineArrangement.linkDegree_wiringPolygonalComplex`: `sideCount` formula on all darts
  and uniform link degree `2`.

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

section CardinalityHelpers

private lemma sideCount_eq_zero_of_forall_notMem {n : ℕ} (W : WiringDiagram n)
    (d : WiringDart W) (h : ∀ f : WiringFace W, d ∉ wiringFaceDarts W f) :
    (wiringPolygonalComplex W).sideCount d = 0 := by
  rw [sideCount_eq_card_face_mem]
  have : IsEmpty {f : WiringFace W // d ∈ wiringFaceDarts W f} :=
    ⟨fun ⟨f, hf⟩ ↦ h f hf⟩
  exact Nat.card_of_isEmpty

private lemma sideCount_eq_one_of_unique {n : ℕ} (W : WiringDiagram n)
    (d : WiringDart W) (h : ∃! f : WiringFace W, d ∈ wiringFaceDarts W f) :
    (wiringPolygonalComplex W).sideCount d = 1 := by
  rw [sideCount_eq_card_face_mem]
  obtain ⟨f₀, hf₀, huniq⟩ := h
  let eqv : {f : WiringFace W // d ∈ wiringFaceDarts W f} ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨f₀, hf₀⟩, fun ⟨f, hf⟩ ↦ Subtype.ext (huniq f hf).symm, fun _ ↦ rfl⟩
  rw [Nat.card_congr eqv, Nat.card_unique]

private lemma sideCount_eq_two_of_pair {n : ℕ} (W : WiringDiagram n)
    (d : WiringDart W) (f₁ f₂ : WiringFace W) (hne : f₁ ≠ f₂)
    (h : ∀ f : WiringFace W, d ∈ wiringFaceDarts W f ↔ f = f₁ ∨ f = f₂) :
    (wiringPolygonalComplex W).sideCount d = 2 := by
  rw [sideCount_eq_card_face_mem]
  let eqv : {f : WiringFace W // d ∈ wiringFaceDarts W f} ≃ Bool :=
    { toFun := fun f ↦ decide (f.val = f₁)
      invFun := fun
        | true => ⟨f₁, (h f₁).mpr (Or.inl rfl)⟩
        | false => ⟨f₂, (h f₂).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        rcases (h f).mp hf with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun
        | true => by simp
        | false => by simp [hne.symm] }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma mem_revSlotSlice_of_snd_true {n : ℕ} (W : WiringDiagram n)
    {s : Fin n} {a b : ℕ} {d : WiringDart W} (hd : d.2 = true) :
    d ∉ (slotSlice W s a b).reverse.map (wiringRev W) := by
  intro hm
  rw [mem_revMap_wiringRev_iff] at hm
  obtain ⟨u, _, _, heq⟩ := (mem_slotSlice_iff W).mp hm
  have h2 := congrArg Prod.snd heq
  rw [slotOutDart_def, wiringRev_apply] at h2
  dsimp only at h2
  rw [hd] at h2
  cases h2

end CardinalityHelpers

section InitialAndSlotDarts

/-- Exact face characterization for forward initial-bridge darts `(.initSeg s, true)`. -/
theorem mem_wiringFaceDarts_initSeg_true {n : ℕ} (W : WiringDiagram n)
    (s : Fin n) (f : WiringFace W) :
    ((.initSeg s, true) : WiringDart W) ∈ wiringFaceDarts W f ↔
      if hs : s.val < n - 1 then f = .leftGap ⟨s.val, hs⟩ else f = .topFace := by
  have hns : ∀ (s' : Fin n) (a b : ℕ),
      ((.initSeg s, true) : WiringDart W) ∉ slotSlice W s' a b := by
    intro s' a b hm
    obtain ⟨u, hu, _, heq⟩ := (mem_slotSlice_iff W).mp hm
    rw [slotOutDart_def] at heq
    exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_initSeg W hu)
  constructor
  · intro hf
    cases f with
    | topFace =>
      rw [wiringFaceDarts_topFace, List.mem_append, List.mem_cons, List.mem_singleton] at hf
      rcases hf with (h | h) | h
      · have hs : s = ⟨n - 1, by have := W.two_le; omega⟩ := by
          injection h with hg; cases hg; rfl
        have hsv : s.val = n - 1 := by simpa using congrArg Fin.val hs
        split_ifs
        · omega
        · rfl
      · exact absurd h (hns _ _ _)
      · rw [infWrapDart_def] at h; cases h
    | bottomFace =>
      rw [wiringFaceDarts_bottomFace, List.mem_append, List.mem_singleton,
        mem_revMap_wiringRev_iff, wiringRev_apply] at hf
      rcases hf with hm | hm
      · rcases List.mem_cons.mp hm with h | h
        · cases h
        · obtain ⟨u, _, _, heq⟩ := (mem_slotSlice_iff W).mp h
          rw [slotOutDart_def] at heq
          have h2 := congrArg Prod.snd heq; simp at h2
      · rw [infWrapDart_def] at hm; cases hm
    | leftGap j =>
      rw [wiringFaceDarts_leftGap] at hf
      dsimp only at hf
      rcases List.mem_append.mp hf with hbt | hbr
      · rcases List.mem_append.mp hbt with hb | ht
        · rcases List.mem_cons.mp hb with h | h
          · have hs : s.val = j.val := by injection h with hg; cases hg; rfl
            split_ifs
            · exact congrArg WiringFace.leftGap (Fin.ext hs.symm)
            · omega
          · exact absurd h (hns _ _ _)
        · rw [mem_revMap_wiringRev_iff, wiringRev_apply] at ht
          rcases List.mem_cons.mp ht with h | h
          · cases h
          · obtain ⟨u, _, _, heq⟩ := (mem_slotSlice_iff W).mp h
            rw [slotOutDart_def] at heq
            have h2 := congrArg Prod.snd heq; simp at h2
      · split_ifs at hbr
        · simp at hbr
        · simp only [List.mem_singleton] at hbr; cases hbr
    | rightGap j =>
      rw [wiringFaceDarts_rightGap] at hf
      dsimp only at hf
      rcases List.mem_append.mp hf with hbb | ht
      · rcases List.mem_append.mp hbb with hb | hbr
        · exact absurd hb (hns _ _ _)
        · split_ifs at hbr <;> simp at hbr
      · exact absurd ht (mem_revSlotSlice_of_snd_true W rfl)
    | innerGap j k =>
      rw [wiringFaceDarts_innerGap] at hf
      dsimp only at hf
      rcases List.mem_append.mp hf with h1 | h2
      · exact absurd h1 (hns _ _ _)
      · exact absurd h2 (mem_revSlotSlice_of_snd_true W rfl)
  · intro h
    split_ifs at h with hs
    · subst h
      rw [wiringFaceDarts_leftGap]
      dsimp only
      exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    · subst h
      have hs_eq : s = ⟨n - 1, by have := W.two_le; omega⟩ :=
        Fin.ext (by dsimp only; have := s.isLt; omega)
      rw [wiringFaceDarts_topFace, hs_eq]
      exact List.mem_append_left _ List.mem_cons_self

/-- Exact face characterization for reversed initial-bridge darts `(.initSeg s, false)`. -/
theorem mem_wiringFaceDarts_initSeg_false {n : ℕ} (W : WiringDiagram n)
    (s : Fin n) (f : WiringFace W) :
    ((.initSeg s, false) : WiringDart W) ∈ wiringFaceDarts W f ↔
      if hs : 0 < s.val then f = .leftGap ⟨s.val - 1, by omega⟩ else f = .bottomFace := by
  have hns_rev : ∀ (s' : Fin n) (a b : ℕ),
      ((.initSeg s, false) : WiringDart W) ∉ (slotSlice W s' a b).reverse.map (wiringRev W) := by
    intro s' a b hm
    rw [mem_revMap_wiringRev_iff, wiringRev_apply] at hm
    obtain ⟨u, hu, _, heq⟩ := (mem_slotSlice_iff W).mp hm
    rw [slotOutDart_def] at heq
    exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_initSeg W hu)
  have hslice_true : ∀ (s' : Fin n) (a b : ℕ),
      ((.initSeg s, false) : WiringDart W) ∉ slotSlice W s' a b := by
    intro s' a b hm
    obtain ⟨u, _, _, heq⟩ := (mem_slotSlice_iff W).mp hm
    rw [slotOutDart_def] at heq
    have h2 := congrArg Prod.snd heq; simp at h2
  constructor
  · intro hf
    cases f with
    | topFace =>
      rw [wiringFaceDarts_topFace, List.mem_append, List.mem_cons, List.mem_singleton] at hf
      rcases hf with (h | h) | h
      · cases h
      · exact absurd h (hslice_true _ _ _)
      · rw [infWrapDart_def] at h; cases h
    | bottomFace =>
      rw [wiringFaceDarts_bottomFace, List.mem_append, List.mem_singleton,
        mem_revMap_wiringRev_iff, wiringRev_apply] at hf
      rcases hf with hm | hm
      · rcases List.mem_cons.mp hm with h | h
        · have hs0 : s.val = 0 := by injection h with hg; cases hg; rfl
          split_ifs
          · omega
          · rfl
        · obtain ⟨u, hu, _, heq⟩ := (mem_slotSlice_iff W).mp h
          rw [slotOutDart_def] at heq
          exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_initSeg W hu)
      · rw [infWrapDart_def] at hm; cases hm
    | leftGap j =>
      rw [wiringFaceDarts_leftGap] at hf
      dsimp only at hf
      rcases List.mem_append.mp hf with hbt | hbr
      · rcases List.mem_append.mp hbt with hb | ht
        · rcases List.mem_cons.mp hb with h | h
          · cases h
          · exact absurd h (hslice_true _ _ _)
        · rw [mem_revMap_wiringRev_iff, wiringRev_apply] at ht
          rcases List.mem_cons.mp ht with h | h
          · have hs : s.val = j.val + 1 := by injection h with hg; cases hg; rfl
            split_ifs
            · exact congrArg WiringFace.leftGap (Fin.ext (by dsimp only; omega))
            · omega
          · obtain ⟨u, hu, _, heq⟩ := (mem_slotSlice_iff W).mp h
            rw [slotOutDart_def] at heq
            exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_initSeg W hu)
      · split_ifs at hbr
        · simp at hbr
        · simp only [List.mem_singleton] at hbr; cases hbr
    | rightGap j =>
      rw [wiringFaceDarts_rightGap] at hf
      dsimp only at hf
      rcases List.mem_append.mp hf with hbb | ht
      · rcases List.mem_append.mp hbb with hb | hbr
        · exact absurd hb (hslice_true _ _ _)
        · split_ifs at hbr <;> simp at hbr
      · exact absurd ht (hns_rev _ _ _)
    | innerGap j k =>
      rw [wiringFaceDarts_innerGap] at hf
      dsimp only at hf
      rcases List.mem_append.mp hf with h1 | h2
      · exact absurd h1 (hslice_true _ _ _)
      · exact absurd h2 (hns_rev _ _ _)
  · intro h
    split_ifs at h with hs
    · subst h
      rw [wiringFaceDarts_leftGap]
      dsimp only
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [mem_revMap_wiringRev_iff, wiringRev_apply]
      have hj : (⟨(⟨s.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = s :=
        Fin.ext (by dsimp only; omega)
      rw [Bool.not_false, hj]
      exact List.mem_cons_self
    · subst h
      have hs0 : s = ⟨0, by have := W.two_le; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [wiringFaceDarts_bottomFace, hs0]
      refine List.mem_append_left _ ?_
      rw [mem_revMap_wiringRev_iff, wiringRev_apply]
      exact List.mem_cons_self

/-- For every event `u` covering slot `s`, `slotOutDart W s u` lies in a unique face of
`wiringPolygonalComplex W`. -/
theorem existsUnique_face_slotOutDart {n : ℕ} (W : WiringDiagram n) {s : Fin n}
    {u : Fin W.numEvents} (hu : u ∈ slotEvents W s) :
    ∃! f : WiringFace W, slotOutDart W s u ∈ wiringFaceDarts W f := by
  have hslot_snd : (slotOutDart W s u).2 = true := by rw [slotOutDart_def]
  have hbot_rev : ∀ (s' : Fin n) (a b : ℕ),
      slotOutDart W s u ∉
        ((.initSeg s', true) :: slotSlice W s' a b).reverse.map (wiringRev W) := by
    intro s' a b hm
    rw [mem_revMap_wiringRev_iff, slotOutDart_def, wiringRev_apply] at hm
    rcases List.mem_cons.mp hm with h | h
    · have h2 := congrArg Prod.snd h; simp at h2
    · obtain ⟨v, _, _, heq⟩ := (mem_slotSlice_iff W).mp h
      rw [slotOutDart_def] at heq
      have h2 := congrArg Prod.snd heq; simp at h2
  have hmem_face_iff : ∀ f : WiringFace W, slotOutDart W s u ∈ wiringFaceDarts W f ↔ match f with
      | .topFace => s.val = n - 1
      | .bottomFace => False
      | .leftGap j => s.val = j.val ∧ u.val < (firstCloseEvent W j).val
      | .rightGap j => s.val = j.val ∧ (lastCloseEvent W j).val ≤ u.val
      | .innerGap j k => s.val = j.val ∧
          ((gapCloseEvents W j)[k.val]'(by omega)).val ≤ u.val ∧
          u.val < ((gapCloseEvents W j)[k.val + 1]'(by omega)).val := by
    intro f
    cases f with
    | topFace =>
      rw [wiringFaceDarts_topFace, List.mem_append, List.mem_cons, List.mem_singleton,
        slotOutDart_mem_slotSlice_iff W hu]
      refine ⟨fun h ↦ ?_, fun hs ↦ Or.inl (Or.inr ⟨Fin.ext hs, Nat.zero_le _, u.isLt⟩)⟩
      rcases h with (h | h) | h
      · rw [slotOutDart_def] at h
        exact absurd (congrArg Prod.fst h) (slotOutGeomEdge_ne_initSeg W hu)
      · exact congrArg Fin.val h.1
      · rw [slotOutDart_def, infWrapDart_def] at h
        exact absurd (congrArg Prod.fst h) (slotOutGeomEdge_ne_infSeg W hu _)
    | bottomFace =>
      rw [wiringFaceDarts_bottomFace, List.mem_append, List.mem_singleton]
      refine iff_of_false ?_ id
      rintro (h | h)
      · exact absurd h (hbot_rev _ _ _)
      · rw [slotOutDart_def, infWrapDart_def] at h
        exact absurd (congrArg Prod.fst h) (slotOutGeomEdge_ne_infSeg W hu _)
    | leftGap j =>
      rw [wiringFaceDarts_leftGap]
      dsimp only
      refine ⟨fun h ↦ ?_, fun ⟨hs, hlt⟩ ↦ List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ ((slotOutDart_mem_slotSlice_iff W hu 0 _).mpr
          ⟨Fin.ext hs, Nat.zero_le _, hlt⟩)))⟩
      rcases List.mem_append.mp h with hbt | hbr
      · rcases List.mem_append.mp hbt with hb | ht
        · rcases List.mem_cons.mp hb with heq | hsl
          · rw [slotOutDart_def] at heq
            exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_initSeg W hu)
          · rw [slotOutDart_mem_slotSlice_iff W hu] at hsl
            exact ⟨congrArg Fin.val hsl.1, hsl.2.2⟩
        · exact absurd ht (hbot_rev _ _ _)
      · split_ifs at hbr
        · simp at hbr
        · simp only [List.mem_singleton] at hbr; rw [slotOutDart_def] at hbr
          exact absurd (congrArg Prod.fst hbr) (slotOutGeomEdge_ne_infSeg W hu _)
    | rightGap j =>
      rw [wiringFaceDarts_rightGap]
      dsimp only
      refine ⟨fun h ↦ ?_, fun ⟨hs, hge⟩ ↦ List.mem_append_left _ (List.mem_append_left _
        ((slotOutDart_mem_slotSlice_iff W hu _ W.numEvents).mpr
          ⟨Fin.ext hs, hge, u.isLt⟩))⟩
      rcases List.mem_append.mp h with hbb | ht
      · rcases List.mem_append.mp hbb with hb | hbr
        · rw [slotOutDart_mem_slotSlice_iff W hu] at hb
          exact ⟨congrArg Fin.val hb.1, hb.2.1⟩
        · split_ifs at hbr
          · simp at hbr
          · simp only [List.mem_singleton] at hbr; rw [slotOutDart_def] at hbr
            exact absurd (congrArg Prod.fst hbr) (slotOutGeomEdge_ne_infSeg W hu _)
      · exact absurd ht (mem_revSlotSlice_of_snd_true W hslot_snd)
    | innerGap j k =>
      rw [wiringFaceDarts_innerGap]
      dsimp only
      refine ⟨fun h ↦ ?_, fun ⟨hs, h1, h2⟩ ↦ List.mem_append_left _
        ((slotOutDart_mem_slotSlice_iff W hu _ _).mpr ⟨Fin.ext hs, h1, h2⟩)⟩
      rcases List.mem_append.mp h with h1 | h2
      · rw [slotOutDart_mem_slotSlice_iff W hu] at h1
        exact ⟨congrArg Fin.val h1.1, h1.2⟩
      · exact absurd h2 (mem_revSlotSlice_of_snd_true W hslot_snd)
  by_cases hs : s.val < n - 1
  · let j₀ : Fin (n - 1) := ⟨s.val, hs⟩
    by_cases hlt0 : u.val < (firstCloseEvent W j₀).val
    · refine ⟨.leftGap j₀, (hmem_face_iff _).mpr ⟨rfl, hlt0⟩, fun f hf ↦ ?_⟩
      have hf' := (hmem_face_iff f).mp hf
      cases f with
      | topFace => dsimp at hf'; omega
      | bottomFace => exact False.elim hf'
      | leftGap j => exact congrArg WiringFace.leftGap (Fin.ext hf'.1.symm)
      | rightGap j =>
        have hj : j = j₀ := Fin.ext hf'.1.symm; subst hj
        have hle := firstCloseEvent_le_of_mem W j₀ (lastCloseEvent_mem W j₀)
        have : u.val < (firstCloseEvent W j₀).val := hlt0
        have : (lastCloseEvent W j₀).val ≤ u.val := hf'.2
        omega
      | innerGap j k =>
        have hj : j = j₀ := Fin.ext hf'.1.symm; subst hj
        have hk_lt : k.val < (gapCloseEvents W j₀).length := by omega
        have hle := firstCloseEvent_le_of_mem W j₀ (List.getElem_mem hk_lt)
        have : ((gapCloseEvents W j₀)[k.val]'hk_lt).val ≤ u.val := hf'.2.1
        omega
    · by_cases hgeL : (lastCloseEvent W j₀).val ≤ u.val
      · refine ⟨.rightGap j₀, (hmem_face_iff _).mpr ⟨rfl, hgeL⟩, fun f hf ↦ ?_⟩
        have hf' := (hmem_face_iff f).mp hf
        cases f with
        | topFace => dsimp at hf'; omega
        | bottomFace => exact False.elim hf'
        | leftGap j =>
          have hj : j = j₀ := Fin.ext hf'.1.symm; subst hj
          have hle := firstCloseEvent_le_of_mem W j₀ (lastCloseEvent_mem W j₀)
          have : u.val < (firstCloseEvent W j₀).val := hf'.2
          omega
        | rightGap j => exact congrArg WiringFace.rightGap (Fin.ext hf'.1.symm)
        | innerGap j k =>
          have hj : j = j₀ := Fin.ext hf'.1.symm; subst hj
          have hk1 : k.val + 1 < (gapCloseEvents W j₀).length := by omega
          have hle := le_lastCloseEvent_of_mem W j₀ (List.getElem_mem hk1)
          have : u.val < ((gapCloseEvents W j₀)[k.val + 1]'hk1).val := hf'.2.2
          omega
      · have hge0 : ((gapCloseEvents W j₀).head (gapCloseEvents_ne_nil W j₀)).val ≤ u.val := by
          change (firstCloseEvent W j₀).val ≤ u.val; omega
        have hltL : u.val <
            ((gapCloseEvents W j₀).getLast (gapCloseEvents_ne_nil W j₀)).val := by
          change u.val < (lastCloseEvent W j₀).val; omega
        obtain ⟨k₀, hk₀, huniq⟩ := existsUnique_bracket_of_pairwise
          (pairwise_gapCloseEvents W j₀) (gapCloseEvents_ne_nil W j₀) hge0 hltL
        refine ⟨.innerGap j₀ k₀, (hmem_face_iff _).mpr ⟨rfl, hk₀⟩, fun f hf ↦ ?_⟩
        have hf' := (hmem_face_iff f).mp hf
        cases f with
        | topFace => dsimp at hf'; omega
        | bottomFace => exact False.elim hf'
        | leftGap j => have hj : j = j₀ := Fin.ext hf'.1.symm; subst hj; omega
        | rightGap j => have hj : j = j₀ := Fin.ext hf'.1.symm; subst hj; omega
        | innerGap j k =>
          have hj : j = j₀ := Fin.ext hf'.1.symm; subst hj
          exact congrArg (WiringFace.innerGap j₀) (huniq k hf'.2)
  · refine ⟨.topFace, (hmem_face_iff .topFace).mpr (by have := s.isLt; omega), fun f hf ↦ ?_⟩
    have hf' := (hmem_face_iff f).mp hf
    cases f with
    | topFace => rfl
    | bottomFace => exact False.elim hf'
    | leftGap j => have := j.isLt; omega
    | rightGap j => have := j.isLt; omega
    | innerGap j k => have := j.isLt; omega

/-- For every event `u` covering slot `s`, `wiringRev W (slotOutDart W s u)` lies in a unique
face of `wiringPolygonalComplex W`. -/
theorem existsUnique_face_revSlotOutDart {n : ℕ} (W : WiringDiagram n) {s : Fin n}
    {u : Fin W.numEvents} (hu : u ∈ slotEvents W s) :
    ∃! f : WiringFace W, wiringRev W (slotOutDart W s u) ∈ wiringFaceDarts W f := by
  have hinit_true : ∀ (s' : Fin n) (a b : ℕ),
      wiringRev W (slotOutDart W s u) ∉ (.initSeg s', true) :: slotSlice W s' a b := by
    intro s' a b hm
    rw [slotOutDart_def, wiringRev_apply] at hm
    rcases List.mem_cons.mp hm with h | h
    · have h2 := congrArg Prod.snd h; simp at h2
    · obtain ⟨v, _, _, heq⟩ := (mem_slotSlice_iff W).mp h
      rw [slotOutDart_def] at heq
      have h2 := congrArg Prod.snd heq; simp at h2
  have hsl_true : ∀ (s' : Fin n) (a b : ℕ),
      wiringRev W (slotOutDart W s u) ∉ slotSlice W s' a b := by
    intro s' a b hm
    obtain ⟨v, _, _, heq⟩ := (mem_slotSlice_iff W).mp hm
    simp only [slotOutDart_def, wiringRev_apply] at heq
    have h2 := congrArg Prod.snd heq; simp at h2
  have hmem_face_iff : ∀ f : WiringFace W,
      wiringRev W (slotOutDart W s u) ∈ wiringFaceDarts W f ↔ match f with
      | .topFace => False
      | .bottomFace => s.val = 0
      | .leftGap j => s.val = j.val + 1 ∧ u.val < (firstCloseEvent W j).val
      | .rightGap j => s.val = j.val + 1 ∧ (lastCloseEvent W j).val ≤ u.val
      | .innerGap j k => s.val = j.val + 1 ∧
          ((gapCloseEvents W j)[k.val]'(by omega)).val ≤ u.val ∧
          u.val < ((gapCloseEvents W j)[k.val + 1]'(by omega)).val := by
    intro f
    cases f with
    | topFace =>
      rw [wiringFaceDarts_topFace, List.mem_append, List.mem_singleton]
      refine iff_of_false ?_ id
      rintro (h | h)
      · exact absurd h (hinit_true _ _ _)
      · rw [wiringRev_apply, slotOutDart_def, infWrapDart_def] at h
        exact absurd (congrArg Prod.fst h) (slotOutGeomEdge_ne_infSeg W hu _)
    | bottomFace =>
      rw [wiringFaceDarts_bottomFace, List.mem_append, List.mem_singleton,
        mem_revMap_wiringRev_iff, wiringRev_invol W, List.mem_cons,
        slotOutDart_mem_slotSlice_iff W hu]
      refine ⟨fun h ↦ ?_, fun hs ↦ Or.inl (Or.inr ⟨Fin.ext hs, Nat.zero_le _, u.isLt⟩)⟩
      rcases h with (h | h) | h
      · rw [slotOutDart_def] at h
        exact absurd (congrArg Prod.fst h) (slotOutGeomEdge_ne_initSeg W hu)
      · exact congrArg Fin.val h.1
      · rw [wiringRev_apply, slotOutDart_def, infWrapDart_def] at h
        exact absurd (congrArg Prod.fst h) (slotOutGeomEdge_ne_infSeg W hu _)
    | leftGap j =>
      rw [wiringFaceDarts_leftGap]
      dsimp only
      refine ⟨fun h ↦ ?_, fun ⟨hs, hlt⟩ ↦ List.mem_append_left _ (List.mem_append_right _
        ((mem_revMap_wiringRev_iff W _ _).mpr (by
          rw [wiringRev_invol W]
          exact List.mem_cons_of_mem _ ((slotOutDart_mem_slotSlice_iff W hu 0 _).mpr
            ⟨Fin.ext hs, Nat.zero_le _, hlt⟩))))⟩
      rcases List.mem_append.mp h with hbt | hbr
      · rcases List.mem_append.mp hbt with hb | ht
        · exact absurd hb (hinit_true _ _ _)
        · rw [mem_revMap_wiringRev_iff, wiringRev_invol W] at ht
          rcases List.mem_cons.mp ht with heq | hsl
          · rw [slotOutDart_def] at heq
            exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_initSeg W hu)
          · rw [slotOutDart_mem_slotSlice_iff W hu] at hsl
            exact ⟨congrArg Fin.val hsl.1, hsl.2.2⟩
      · split_ifs at hbr
        · simp at hbr
        · simp only [List.mem_singleton] at hbr; rw [wiringRev_apply, slotOutDart_def] at hbr
          exact absurd (congrArg Prod.fst hbr) (slotOutGeomEdge_ne_infSeg W hu _)
    | rightGap j =>
      rw [wiringFaceDarts_rightGap]
      dsimp only
      refine ⟨fun h ↦ ?_, fun ⟨hs, hge⟩ ↦ List.mem_append_right _
        ((mem_revMap_wiringRev_iff W _ _).mpr (by
          rw [wiringRev_invol W]
          exact (slotOutDart_mem_slotSlice_iff W hu _ W.numEvents).mpr
            ⟨Fin.ext hs, hge, u.isLt⟩))⟩
      rcases List.mem_append.mp h with hbb | ht
      · rcases List.mem_append.mp hbb with hb | hbr
        · exact absurd hb (hsl_true _ _ _)
        · split_ifs at hbr
          · simp at hbr
          · simp only [List.mem_singleton] at hbr; rw [wiringRev_apply, slotOutDart_def] at hbr
            exact absurd (congrArg Prod.fst hbr) (slotOutGeomEdge_ne_infSeg W hu _)
      · rw [mem_revMap_wiringRev_iff, wiringRev_invol W, slotOutDart_mem_slotSlice_iff W hu] at ht
        exact ⟨congrArg Fin.val ht.1, ht.2.1⟩
    | innerGap j k =>
      rw [wiringFaceDarts_innerGap]
      dsimp only
      refine ⟨fun h ↦ ?_, fun ⟨hs, h1, h2⟩ ↦ List.mem_append_right _
        ((mem_revMap_wiringRev_iff W _ _).mpr (by
          rw [wiringRev_invol W]
          exact (slotOutDart_mem_slotSlice_iff W hu _ _).mpr ⟨Fin.ext hs, h1, h2⟩))⟩
      rcases List.mem_append.mp h with h1 | h2
      · exact absurd h1 (hsl_true _ _ _)
      · rw [mem_revMap_wiringRev_iff, wiringRev_invol W, slotOutDart_mem_slotSlice_iff W hu] at h2
        exact ⟨congrArg Fin.val h2.1, h2.2⟩
  by_cases hs : 0 < s.val
  · let j₀ : Fin (n - 1) := ⟨s.val - 1, by omega⟩
    have hj_eq : s.val = j₀.val + 1 := by dsimp [j₀]; omega
    by_cases hlt0 : u.val < (firstCloseEvent W j₀).val
    · refine ⟨.leftGap j₀, (hmem_face_iff _).mpr ⟨hj_eq, hlt0⟩, fun f hf ↦ ?_⟩
      have hf' := (hmem_face_iff f).mp hf
      cases f with
      | topFace => exact False.elim hf'
      | bottomFace => dsimp at hf'; omega
      | leftGap j => exact congrArg WiringFace.leftGap (Fin.ext (by omega))
      | rightGap j =>
        have hj : j = j₀ := Fin.ext (by omega); subst hj
        have hle := firstCloseEvent_le_of_mem W j₀ (lastCloseEvent_mem W j₀)
        have : u.val < (firstCloseEvent W j₀).val := hlt0
        have : (lastCloseEvent W j₀).val ≤ u.val := hf'.2
        omega
      | innerGap j k =>
        have hj : j = j₀ := Fin.ext (by omega); subst hj
        have hk_lt : k.val < (gapCloseEvents W j₀).length := by omega
        have hle := firstCloseEvent_le_of_mem W j₀ (List.getElem_mem hk_lt)
        have : ((gapCloseEvents W j₀)[k.val]'hk_lt).val ≤ u.val := hf'.2.1
        omega
    · by_cases hgeL : (lastCloseEvent W j₀).val ≤ u.val
      · refine ⟨.rightGap j₀, (hmem_face_iff _).mpr ⟨hj_eq, hgeL⟩, fun f hf ↦ ?_⟩
        have hf' := (hmem_face_iff f).mp hf
        cases f with
        | topFace => exact False.elim hf'
        | bottomFace => dsimp at hf'; omega
        | leftGap j =>
          have hj : j = j₀ := Fin.ext (by omega); subst hj
          have hle := firstCloseEvent_le_of_mem W j₀ (lastCloseEvent_mem W j₀)
          have : u.val < (firstCloseEvent W j₀).val := hf'.2
          omega
        | rightGap j => exact congrArg WiringFace.rightGap (Fin.ext (by omega))
        | innerGap j k =>
          have hj : j = j₀ := Fin.ext (by omega); subst hj
          have hk1 : k.val + 1 < (gapCloseEvents W j₀).length := by omega
          have hle := le_lastCloseEvent_of_mem W j₀ (List.getElem_mem hk1)
          have : u.val < ((gapCloseEvents W j₀)[k.val + 1]'hk1).val := hf'.2.2
          omega
      · have hge0 : ((gapCloseEvents W j₀).head (gapCloseEvents_ne_nil W j₀)).val ≤ u.val := by
          change (firstCloseEvent W j₀).val ≤ u.val; omega
        have hltL : u.val <
            ((gapCloseEvents W j₀).getLast (gapCloseEvents_ne_nil W j₀)).val := by
          change u.val < (lastCloseEvent W j₀).val; omega
        obtain ⟨k₀, hk₀, huniq⟩ := existsUnique_bracket_of_pairwise
          (pairwise_gapCloseEvents W j₀) (gapCloseEvents_ne_nil W j₀) hge0 hltL
        refine ⟨.innerGap j₀ k₀, (hmem_face_iff _).mpr ⟨hj_eq, hk₀⟩, fun f hf ↦ ?_⟩
        have hf' := (hmem_face_iff f).mp hf
        cases f with
        | topFace => exact False.elim hf'
        | bottomFace => dsimp at hf'; omega
        | leftGap j => have hj : j = j₀ := Fin.ext (by omega); subst hj; omega
        | rightGap j => have hj : j = j₀ := Fin.ext (by omega); subst hj; omega
        | innerGap j k =>
          have hj : j = j₀ := Fin.ext (by omega); subst hj
          exact congrArg (WiringFace.innerGap j₀) (huniq k hf'.2)
  · refine ⟨.bottomFace, (hmem_face_iff .bottomFace).mpr (by omega), fun f hf ↦ ?_⟩
    have hf' := (hmem_face_iff f).mp hf
    cases f with
    | topFace => exact False.elim hf'
    | bottomFace => rfl
    | leftGap j => omega
    | rightGap j => omega
    | innerGap j k => omega

end InitialAndSlotDarts

section InfinityAndSideCount

/-- Forward infinity darts `(.infSeg k, true)` never appear in any face boundary. -/
theorem notMem_wiringFaceDarts_infSeg_true {n : ℕ} (W : WiringDiagram n)
    (k : Fin (slopeFinset W).card) (f : WiringFace W) :
    ((.infSeg k, true) : WiringDart W) ∉ wiringFaceDarts W f := by
  have hns : ∀ (s : Fin n) (a b : ℕ),
      ((.infSeg k, true) : WiringDart W) ∉ slotSlice W s a b := by
    intro s a b hm
    obtain ⟨u, hu, _, heq⟩ := (mem_slotSlice_iff W).mp hm
    rw [slotOutDart_def] at heq
    exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_infSeg W hu k)
  cases f with
  | topFace =>
    rw [wiringFaceDarts_topFace, List.mem_append, List.mem_cons, List.mem_singleton]
    rintro ((h | h) | h)
    · cases h
    · exact absurd h (hns _ _ _)
    · rw [infWrapDart_def] at h; cases h
  | bottomFace =>
    rw [wiringFaceDarts_bottomFace, List.mem_append, List.mem_singleton,
      mem_revMap_wiringRev_iff, wiringRev_apply]
    rintro (h | h)
    · rcases List.mem_cons.mp h with h' | h'
      · cases h'
      · obtain ⟨v, _, _, heq⟩ := (mem_slotSlice_iff W).mp h'
        rw [slotOutDart_def] at heq
        have h2 := congrArg Prod.snd heq; simp at h2
    · rw [infWrapDart_def] at h; cases h
  | leftGap j =>
    rw [wiringFaceDarts_leftGap]; dsimp only
    rintro h
    rcases List.mem_append.mp h with hbt | hbr
    · rcases List.mem_append.mp hbt with hb | ht
      · rcases List.mem_cons.mp hb with heq | hsl
        · cases heq
        · exact absurd hsl (hns _ _ _)
      · rw [mem_revMap_wiringRev_iff, wiringRev_apply] at ht
        rcases List.mem_cons.mp ht with heq | hsl
        · cases heq
        · obtain ⟨v, _, _, heq⟩ := (mem_slotSlice_iff W).mp hsl
          rw [slotOutDart_def] at heq
          have h2 := congrArg Prod.snd heq; simp at h2
    · split_ifs at hbr <;> simp only [List.not_mem_nil, List.mem_singleton] at hbr
      cases hbr
  | rightGap j =>
    rw [wiringFaceDarts_rightGap]; dsimp only
    rintro h
    rcases List.mem_append.mp h with hbb | ht
    · rcases List.mem_append.mp hbb with hb | hbr
      · exact absurd hb (hns _ _ _)
      · split_ifs at hbr <;> simp only [List.not_mem_nil, List.mem_singleton] at hbr
        cases hbr
    · exact absurd ht (mem_revSlotSlice_of_snd_true W rfl)
  | innerGap j k' =>
    rw [wiringFaceDarts_innerGap]; dsimp only
    rintro h
    rcases List.mem_append.mp h with h1 | h2
    · exact absurd h1 (hns _ _ _)
    · exact absurd h2 (mem_revSlotSlice_of_snd_true W rfl)

private lemma infSeg_false_mem_iff {n : ℕ} (W : WiringDiagram n)
    (k : Fin (slopeFinset W).card) (f : WiringFace W) :
    ((.infSeg k, false) : WiringDart W) ∈ wiringFaceDarts W f ↔ match f with
      | .topFace => k.val = (slopeFinset W).card - 1
      | .bottomFace => k.val = (slopeFinset W).card - 1
      | .leftGap j => W.slope ⟨j.val, by omega⟩ ≠ W.slope ⟨j.val + 1, by omega⟩ ∧
          slopeIndex W (W.slope ⟨j.val, by omega⟩) = k
      | .rightGap j =>
          W.slope ((W.permAt W.numEvents).symm ⟨j.val, by omega⟩) ≠
            W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩) ∧
          slopeIndex W (W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩)) = k
      | .innerGap _ _ => False := by
  have hns : ∀ (s : Fin n) (a b : ℕ),
      ((.infSeg k, false) : WiringDart W) ∉ slotSlice W s a b := by
    intro s a b hm
    obtain ⟨v, _, _, heq⟩ := (mem_slotSlice_iff W).mp hm
    rw [slotOutDart_def] at heq
    have h2 := congrArg Prod.snd heq; simp at h2
  have hrev : ∀ (s : Fin n) (a b : ℕ),
      ((.infSeg k, false) : WiringDart W) ∉ (slotSlice W s a b).reverse.map (wiringRev W) := by
    intro s a b hm
    rw [mem_revMap_wiringRev_iff, wiringRev_apply] at hm
    obtain ⟨u, hu, _, heq⟩ := (mem_slotSlice_iff W).mp hm
    rw [slotOutDart_def] at heq
    exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_infSeg W hu k)
  cases f with
  | bottomFace =>
    rw [wiringFaceDarts_bottomFace, List.mem_append, List.mem_singleton, infWrapDart_def,
      mem_revMap_wiringRev_iff, wiringRev_apply]
    refine ⟨fun h ↦ ?_,
      fun hk ↦ Or.inr (congrArg (fun x ↦ (WiringGeomEdge.infSeg x, false))
        (Fin.ext (by dsimp only; exact hk)))⟩
    rcases h with h | h
    · rcases List.mem_cons.mp h with h' | h'
      · cases h'
      · obtain ⟨u, hu, _, heq⟩ := (mem_slotSlice_iff W).mp h'
        rw [slotOutDart_def] at heq
        exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_infSeg W hu k)
    · have hk' : k = ⟨(slopeFinset W).card - 1, by have := two_le_slopeCard W; omega⟩ := by
        injection h with hg; cases hg; rfl
      simpa using congrArg Fin.val hk'
  | topFace =>
    rw [wiringFaceDarts_topFace, List.mem_append, List.mem_cons, List.mem_singleton,
      infWrapDart_def]
    refine ⟨fun h ↦ ?_,
      fun hk ↦ Or.inr (congrArg (fun x ↦ (WiringGeomEdge.infSeg x, false))
        (Fin.ext (by dsimp only; exact hk)))⟩
    rcases h with (h | h) | h
    · cases h
    · exact absurd h (hns _ _ _)
    · have hk' : k = ⟨(slopeFinset W).card - 1, by have := two_le_slopeCard W; omega⟩ := by
        injection h with hg; cases hg; rfl
      simpa using congrArg Fin.val hk'
  | leftGap j =>
    rw [wiringFaceDarts_leftGap]; dsimp only
    constructor
    · intro h
      rcases List.mem_append.mp h with hbt | hbr
      · rcases List.mem_append.mp hbt with hb | ht
        · rcases List.mem_cons.mp hb with heq | hsl
          · cases heq
          · exact absurd hsl (hns _ _ _)
        · rw [mem_revMap_wiringRev_iff, wiringRev_apply] at ht
          rcases List.mem_cons.mp ht with heq | hsl
          · cases heq
          · obtain ⟨u, hu, _, heq⟩ := (mem_slotSlice_iff W).mp hsl
            rw [slotOutDart_def] at heq
            exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_infSeg W hu k)
      · split_ifs at hbr with hsl
        · simp at hbr
        · simp only [List.mem_singleton] at hbr
          exact ⟨hsl, by injection hbr with hg; cases hg; rfl⟩
    · rintro ⟨hsl, rfl⟩
      refine List.mem_append_right _ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsl]
      exact List.mem_singleton.mpr rfl
  | rightGap j =>
    rw [wiringFaceDarts_rightGap]; dsimp only
    constructor
    · intro h
      rcases List.mem_append.mp h with hbb | ht
      · rcases List.mem_append.mp hbb with hb | hbr
        · exact absurd hb (hns _ _ _)
        · split_ifs at hbr with hsl
          · simp at hbr
          · simp only [List.mem_singleton] at hbr
            exact ⟨hsl, by injection hbr with hg; cases hg; rfl⟩
      · exact absurd ht (hrev _ _ _)
    · rintro ⟨hsl, rfl⟩
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsl]
      exact List.mem_singleton.mpr rfl
  | innerGap j k' =>
    rw [wiringFaceDarts_innerGap]; dsimp only
    refine iff_of_false (fun h ↦ ?_) id
    rcases List.mem_append.mp h with h1 | h2
    · exact absurd h1 (hns _ _ _)
    · exact absurd h2 (hrev _ _ _)

/-- The wrap-around infinity dart `infWrapDart W` belongs solely to `topFace` and `bottomFace`. -/
theorem mem_wiringFaceDarts_infWrapDart {n : ℕ} (W : WiringDiagram n) (f : WiringFace W) :
    infWrapDart W ∈ wiringFaceDarts W f ↔ f = .topFace ∨ f = .bottomFace := by
  have hM := two_le_slopeCard W
  let kLast : Fin (slopeFinset W).card := ⟨(slopeFinset W).card - 1, by omega⟩
  rw [infWrapDart_def]
  change ((.infSeg kLast, false) : WiringDart W) ∈ wiringFaceDarts W f ↔ _
  rw [infSeg_false_mem_iff]
  cases f with
  | topFace => simp [kLast]
  | bottomFace => simp [kLast]
  | leftGap j =>
    refine iff_of_false (fun ⟨hsl, hidx⟩ ↦ hsl ?_) (by rintro (h | h) <;> cases h)
    have hval := congrArg (fun x ↦ (slopeFun W x).val) hidx
    rw [congrArg Subtype.val (slopeFun_slopeIndex W ⟨_, rfl⟩)] at hval
    have hlast : W.slope ⟨j.val, by omega⟩ = W.slope ⟨n - 1, by have := W.two_le; omega⟩ :=
      hval.trans (slopeFun_last W)
    have h1 := W.slope_antitone (Fin.le_def.mpr (Nat.le_succ j.val) :
      (⟨j.val, by omega⟩ : Fin n) ≤ ⟨j.val + 1, by omega⟩)
    have h2 := W.slope_antitone (Fin.le_def.mpr (by omega : j.val + 1 ≤ n - 1) :
      (⟨j.val + 1, by omega⟩ : Fin n) ≤ ⟨n - 1, by have := W.two_le; omega⟩)
    omega
  | rightGap j =>
    refine iff_of_false (fun ⟨hsl, hidx⟩ ↦ hsl ?_) (by rintro (h | h) <;> cases h)
    have hval := congrArg (fun x ↦ (slopeFun W x).val) hidx
    rw [congrArg Subtype.val (slopeFun_slopeIndex W ⟨_, rfl⟩)] at hval
    have htop : W.slope ((W.permAt W.numEvents).symm ⟨j.val + 1, by omega⟩) =
        W.slope ⟨n - 1, by have := W.two_le; omega⟩ := hval.trans (slopeFun_last W)
    have h0 := slope_permAt_end_zero W
    have h1 := slope_permAt_end_mono W (Fin.le_def.mpr (Nat.zero_le j.val) :
      (⟨0, by have := W.two_le; omega⟩ : Fin n) ≤ ⟨j.val, by omega⟩)
    have h2 := slope_permAt_end_mono W (Fin.le_def.mpr (Nat.le_succ j.val) :
      (⟨j.val, by omega⟩ : Fin n) ≤ ⟨j.val + 1, by omega⟩)
    dsimp only at h1 h2
    omega
  | innerGap j k => simp

/-- Every reversed infinity dart `(.infSeg k, false)` belongs to exactly two distinct faces of
`wiringPolygonalComplex W`. -/
theorem existsTwo_face_infSeg_false {n : ℕ} (W : WiringDiagram n)
    (k : Fin (slopeFinset W).card) :
    ∃ f₁ f₂ : WiringFace W, f₁ ≠ f₂ ∧
      ∀ f : WiringFace W, ((.infSeg k, false) : WiringDart W) ∈ wiringFaceDarts W f ↔
        f = f₁ ∨ f = f₂ := by
  have hM := two_le_slopeCard W
  by_cases hk : k.val = (slopeFinset W).card - 1
  · have hwrap : ((.infSeg k, false) : WiringDart W) = infWrapDart W := by
      rw [infWrapDart_def]; congr 1; congr 1; exact Fin.ext hk
    refine ⟨.topFace, .bottomFace, by simp, fun f ↦ ?_⟩
    rw [hwrap, mem_wiringFaceDarts_infWrapDart]
  · have hk_lt : k.val < (slopeFinset W).card - 1 := by omega
    let σ : ℤ := (slopeFun W k).val
    have hσ_gt : W.slope ⟨n - 1, by have := W.two_le; omega⟩ < σ := by
      have hs := slopeFun_strictAnti W (Fin.lt_def.mpr hk_lt :
        k < ⟨(slopeFinset W).card - 1, by omega⟩)
      dsimp only [σ] at hs ⊢
      rwa [slopeFun_last W] at hs
    let SL : Finset (Fin n) := Finset.univ.filter (fun i ↦ W.slope i = σ)
    have hSL_ne : SL.Nonempty := by
      obtain ⟨i, hi⟩ := (slopeFun W k).property
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let iMax := SL.max' hSL_ne
    have hiMax_mem : W.slope iMax = σ := (Finset.mem_filter.mp (Finset.max'_mem SL hSL_ne)).2
    have hiMax_lt : iMax.val < n - 1 := by
      have hi := iMax.isLt
      by_contra! hge
      have heq : iMax = ⟨n - 1, by have := W.two_le; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq] at hiMax_mem
      exact absurd (hiMax_mem ▸ hσ_gt) (lt_irrefl _)
    let jL : Fin (n - 1) := ⟨iMax.val, hiMax_lt⟩
    have hjL_spec : W.slope ⟨jL.val, by omega⟩ = σ ∧ W.slope ⟨jL.val + 1, by omega⟩ < σ := by
      refine ⟨hiMax_mem, lt_of_le_of_ne (hiMax_mem ▸ W.slope_antitone (Fin.le_def.mpr
        (Nat.le_succ iMax.val) : iMax ≤ ⟨jL.val + 1, by omega⟩)) fun heq ↦ ?_⟩
      have hmem : (⟨jL.val + 1, by omega⟩ : Fin n) ∈ SL :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      have hle := Finset.le_max' SL _ hmem
      have hv : jL.val + 1 ≤ iMax.val := hle
      dsimp only [jL] at hv; omega
    let g : Fin n → ℤ := fun q ↦ W.slope ((W.permAt W.numEvents).symm q)
    let SR : Finset (Fin n) := Finset.univ.filter (fun q ↦ g q = σ)
    have hSR_ne : SR.Nonempty := by
      obtain ⟨i, hi⟩ := (slopeFun W k).property
      refine ⟨W.permAt W.numEvents i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only [g]; rw [Equiv.symm_apply_apply]; exact hi
    let qMin := SR.min' hSR_ne
    have hqMin_mem : g qMin = σ := (Finset.mem_filter.mp (Finset.min'_mem SR hSR_ne)).2
    have hqMin_pos : 0 < qMin.val := by
      by_contra! hz
      have heq : qMin = ⟨0, by have := W.two_le; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq] at hqMin_mem
      dsimp only [g] at hqMin_mem
      rw [slope_permAt_end_zero W] at hqMin_mem
      exact absurd (hqMin_mem ▸ hσ_gt) (lt_irrefl _)
    let jR : Fin (n - 1) := ⟨qMin.val - 1, by omega⟩
    have hjR_top : (⟨jR.val + 1, by omega⟩ : Fin n) = qMin := Fin.ext (by dsimp [jR]; omega)
    have hjR_spec : g ⟨jR.val, by omega⟩ < σ ∧ g ⟨jR.val + 1, by omega⟩ = σ := by
      refine ⟨lt_of_le_of_ne ?_ fun heq ↦ ?_, hjR_top ▸ hqMin_mem⟩
      · rw [← hqMin_mem]; exact slope_permAt_end_mono W (Fin.le_def.mpr (by dsimp [jR]; omega) :
          (⟨jR.val, by omega⟩ : Fin n) ≤ qMin)
      · have hmem : (⟨jR.val, by omega⟩ : Fin n) ∈ SR :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        have hle := Finset.min'_le SR _ hmem
        have hv : qMin.val ≤ jR.val := hle
        dsimp only [jR] at hv; omega
    refine ⟨.leftGap jL, .rightGap jR, by simp, fun f ↦ ?_⟩
    rw [infSeg_false_mem_iff]
    cases f with
    | topFace => simp [hk]
    | bottomFace => simp [hk]
    | leftGap j =>
      simp only [WiringFace.leftGap.injEq, reduceCtorEq, or_false]
      constructor
      · rintro ⟨hsl, hidx⟩
        have hval := congrArg (fun x ↦ (slopeFun W x).val) hidx
        rw [congrArg Subtype.val (slopeFun_slopeIndex W ⟨_, rfl⟩)] at hval
        change W.slope ⟨j.val, by omega⟩ = σ at hval
        have hle1 : j.val ≤ jL.val := Finset.le_max' SL _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩)
        have hlt_s : W.slope ⟨j.val + 1, by omega⟩ < σ := by
          have hle := W.slope_antitone (Fin.le_def.mpr (Nat.le_succ j.val) :
            (⟨j.val, by omega⟩ : Fin n) ≤ ⟨j.val + 1, by omega⟩)
          exact hval ▸ lt_of_le_of_ne hle hsl.symm
        have hle2 : jL.val ≤ j.val := by
          by_contra! hlt_j
          have hle := W.slope_antitone (Fin.le_def.mpr (by dsimp only [jL] at hlt_j ⊢; omega) :
            (⟨j.val + 1, by omega⟩ : Fin n) ≤ iMax)
          rw [hiMax_mem] at hle
          exact absurd (lt_of_le_of_lt hle hlt_s) (lt_irrefl _)
        exact Fin.ext (le_antisymm hle1 hle2)
      · rintro rfl
        exact ⟨hjL_spec.1.symm ▸ hjL_spec.2.ne', by rw [hjL_spec.1]; exact slopeIndex_slopeFun W k⟩
    | rightGap j =>
      simp only [reduceCtorEq, WiringFace.rightGap.injEq, false_or]
      constructor
      · rintro ⟨hsl, hidx⟩
        have hval := congrArg (fun x ↦ (slopeFun W x).val) hidx
        rw [congrArg Subtype.val (slopeFun_slopeIndex W ⟨_, rfl⟩)] at hval
        change g ⟨j.val + 1, by omega⟩ = σ at hval
        have hle1 : jR.val ≤ j.val := by
          have := Finset.min'_le SR _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩)
          have hv : qMin.val ≤ j.val + 1 := this
          dsimp only [jR]; omega
        have hlt_s : g ⟨j.val, by omega⟩ < σ := by
          have hle := slope_permAt_end_mono W (Fin.le_def.mpr (Nat.le_succ j.val) :
            (⟨j.val, by omega⟩ : Fin n) ≤ ⟨j.val + 1, by omega⟩)
          exact hval ▸ lt_of_le_of_ne hle hsl
        have hle2 : j.val ≤ jR.val := by
          by_contra! hlt_j
          have hle := slope_permAt_end_mono W
            (Fin.le_def.mpr (by dsimp only [jR] at hlt_j ⊢; omega) :
              qMin ≤ ⟨j.val, by omega⟩)
          change g qMin ≤ g ⟨j.val, by omega⟩ at hle
          rw [hqMin_mem] at hle
          exact absurd (lt_of_le_of_lt hle hlt_s) (lt_irrefl _)
        exact Fin.ext (le_antisymm hle2 hle1)
      · rintro rfl
        refine ⟨?_, ?_⟩
        · change g ⟨jR.val, by omega⟩ ≠ g ⟨jR.val + 1, by omega⟩
          rw [hjR_spec.2]
          exact hjR_spec.1.ne
        · change slopeIndex W (g ⟨jR.val + 1, by omega⟩) = k
          rw [hjR_spec.2]
          exact slopeIndex_slopeFun W k
    | innerGap j k' => simp

/-- Exact side count of every dart `(g, b)` in `wiringPolygonalComplex W`. -/
theorem sideCount_wiringPolygonalComplex {n : ℕ} (W : WiringDiagram n)
    (g : WiringGeomEdge W) (b : Bool) :
    (wiringPolygonalComplex W).sideCount (g, b) =
      match g, b with
      | .initSeg _, _ => 1
      | .eventSeg _ _ _, _ => 1
      | .infSeg _, true => 0
      | .infSeg _, false => 2 := by
  cases g with
  | initSeg s =>
    cases b
    · refine sideCount_eq_one_of_unique W (.initSeg s, false) ?_
      by_cases hs : 0 < s.val
      · refine ⟨.leftGap ⟨s.val - 1, by omega⟩, ?_, ?_⟩
        · dsimp only
          rw [mem_wiringFaceDarts_initSeg_false]
          split_ifs
          rfl
        · intro f hf
          rw [mem_wiringFaceDarts_initSeg_false] at hf
          split_ifs at hf
          exact hf
      · refine ⟨.bottomFace, ?_, ?_⟩
        · dsimp only
          rw [mem_wiringFaceDarts_initSeg_false]
          split_ifs
          rfl
        · intro f hf
          rw [mem_wiringFaceDarts_initSeg_false] at hf
          split_ifs at hf
          exact hf
    · refine sideCount_eq_one_of_unique W (.initSeg s, true) ?_
      by_cases hs : s.val < n - 1
      · refine ⟨.leftGap ⟨s.val, hs⟩, ?_, ?_⟩
        · dsimp only
          rw [mem_wiringFaceDarts_initSeg_true]
          split_ifs
          rfl
        · intro f hf
          rw [mem_wiringFaceDarts_initSeg_true] at hf
          split_ifs at hf
          exact hf
      · refine ⟨.topFace, ?_, ?_⟩
        · dsimp only
          rw [mem_wiringFaceDarts_initSeg_true]
          split_ifs
          rfl
        · intro f hf
          rw [mem_wiringFaceDarts_initSeg_true] at hf
          split_ifs at hf
          exact hf
  | eventSeg t i hi =>
    let s := W.permAt (t.val + 1) i
    have hs : t ∈ slotEvents W s :=
      (mem_slotEvents_iff W s).mpr ((inEvent_iff_permAt_succ W t i).mp hi)
    have hii : (W.permAt (t.val + 1)).symm s = i := Equiv.symm_apply_apply _ _
    have hcongr : ∀ {i₁ i₂ : Fin n} (hi₁ : W.inEvent t i₁) (hi₂ : W.inEvent t i₂),
        i₁ = i₂ →
        (WiringGeomEdge.eventSeg t i₁ hi₁ : WiringGeomEdge W) = .eventSeg t i₂ hi₂ := by
      rintro i₁ _ hi₁ hi₂ rfl; rfl
    have hslot_eq : slotOutGeomEdge W s t = .eventSeg t i hi := by
      rw [slotOutGeomEdge_of_mem W hs]
      exact hcongr _ hi hii
    cases b
    · have hex := existsUnique_face_revSlotOutDart W hs
      have hrev : wiringRev W (slotOutDart W s t) = (.eventSeg t i hi, false) := by
        rw [slotOutDart_def, wiringRev_apply, hslot_eq]; rfl
      rw [hrev] at hex
      exact sideCount_eq_one_of_unique W _ hex
    · have hex := existsUnique_face_slotOutDart W hs
      have hd : slotOutDart W s t = (.eventSeg t i hi, true) := by
        rw [slotOutDart_def, hslot_eq]
      rw [hd] at hex
      exact sideCount_eq_one_of_unique W _ hex
  | infSeg k =>
    cases b
    · obtain ⟨f₁, f₂, hne, hf⟩ := existsTwo_face_infSeg_false W k
      exact sideCount_eq_two_of_pair W _ f₁ f₂ hne hf
    · exact sideCount_eq_zero_of_forall_notMem W _ (notMem_wiringFaceDarts_infSeg_true W k)

/-- Every dart of `wiringPolygonalComplex W` has link degree `2`, so the polygonal complex is
closed (empty boundary). -/
theorem linkDegree_wiringPolygonalComplex {n : ℕ} (W : WiringDiagram n)
    (d : (wiringPolygonalComplex W).graph.E) :
    (wiringPolygonalComplex W).linkDegree d = 2 := by
  classical
  have hfinC : Finite (wiringPolygonalComplex W).Corner := by
    change Finite (Σ f : WiringFace W, Fin (wiringFaceDarts W f).length)
    infer_instance
  have hrev_eq : (wiringPolygonalComplex W).graph.rev d = wiringRev W d := rfl
  rw [@PolygonalComplex.linkDegree_eq_sideCount_rev_add_sideCount _ d
    (@Subtype.finite _ hfinC _) (@Subtype.finite _ hfinC _), hrev_eq]
  rcases d with ⟨g, b⟩
  rw [wiringRev_apply]
  cases g <;> cases b <;>
    simp only [Bool.not_true, Bool.not_false, sideCount_wiringPolygonalComplex]

end InfinityAndSideCount

end PaperLib.LineArrangement
