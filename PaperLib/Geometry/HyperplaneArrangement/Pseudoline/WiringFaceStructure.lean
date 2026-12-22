module

public import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringLineCycles

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Face Line Injectivity, Opposite-Corner Involution, and Triangle Vertices

This module proves three structural theorems on the polygonal surface model
`PaperLib.LineArrangement.wiringSurfaceModel W` of any projective wiring diagram
`W : LineArrangement.WiringDiagram n`:

1. Every corner `c` has a canonical opposite corner `oppCorner W c` on a distinct face sharing the
   same underlying geometric edge and unordered endpoint pair.
2. Along every face boundary of `wiringSurfaceModel W`, all boundary darts carry pairwise distinct
   pseudoline indices (`face_geomEdgeLine_inj`), proved via slot-exit monotonicity between
   gap-closing events (`wire_ne_after_slot_exit`, `slotSlice_wire_inj`); consequently, consecutive
   darts at any corner lie on distinct lines (`corner_geomEdgeLine_ne`).
3. Every triangular face (`sides f = 3`) has three pairwise distinct boundary vertices
   (`triangle_vertices_pairwise_ne`).

## Main definitions

- `PaperLib.LineArrangement.oppCorner`: involutive opposite-corner pairing across geometric edges
  of `wiringSurfaceModel W`.

## Main results

- `PaperLib.LineArrangement.oppCorner_oppCorner`, `PaperLib.LineArrangement.oppCorner_face_ne`,
  `PaperLib.LineArrangement.oppCorner_geomEdge`,
  `PaperLib.LineArrangement.oppCorner_endpoints_eq`: involution, distinctness of incident faces,
  edge preservation, and unordered endpoint preservation for `oppCorner`.
- `PaperLib.LineArrangement.wire_ne_after_slot_exit`,
  `PaperLib.LineArrangement.slotSlice_wire_inj`,
  `PaperLib.LineArrangement.face_geomEdgeLine_inj`,
  `PaperLib.LineArrangement.corner_geomEdgeLine_ne`: slot-exit non-return and pairwise distinctness
  of pseudoline indices along every face boundary.
- `PaperLib.LineArrangement.triangle_vertices_pairwise_ne`: every triangular face of
  `wiringSurfaceModel W` has three pairwise distinct boundary vertices, proved unconditionally under
  standard Lean axioms.

## References

- B. Grünbaum, *Arrangements and Spreads*, CBMS Reg. Conf. Ser. Math. 10, AMS, 1972.
- I. N. Shnurnikov, *A $t_k$ inequality for arrangements of pseudolines*, Discrete Comput. Geom. 55
  (2016), 284–296, Section 2.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open LineArrangement TauCeti

namespace PaperLib.LineArrangement

local instance instFiniteSurfaceCorner {n : ℕ} {W : WiringDiagram n} :
    Finite (wiringSurfaceModel W).Corner :=
  inferInstanceAs (Finite (Σ f : WiringFace W, Fin (wiringFaceDarts W f).length))

section OppositeCorner

private lemma sideCount_surfaceModel_eq {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) :
    (wiringSurfaceModel W).sideCount d = (wiringPolygonalComplex W).sideCount d :=
  rfl

private lemma outgoing_mem_wiringFaceDarts {n : ℕ} (W : WiringDiagram n)
    (c : (wiringSurfaceModel W).Corner) :
    (wiringSurfaceModel W).outgoing c ∈ wiringFaceDarts W c.1 := by
  rw [(wiringSurfaceModel W).outgoing_def c]
  exact List.getElem_mem c.2.isLt

private lemma existsUnique_corner_of_sideCount_eq_one {n : ℕ} (W : WiringDiagram n)
    (d : WiringDart W) (h : (wiringPolygonalComplex W).sideCount d = 1) :
    ∃! c : (wiringSurfaceModel W).Corner, (wiringSurfaceModel W).outgoing c = d := by
  have h1 : Nat.card {c : (wiringSurfaceModel W).Corner //
      (wiringSurfaceModel W).outgoing c = d} = 1 := by
    rw [← (wiringSurfaceModel W).sideCount_def d, sideCount_surfaceModel_eq, h]
  obtain ⟨hsub, ⟨c₀, hc₀⟩⟩ := Nat.card_eq_one_iff_unique.mp h1
  refine ⟨c₀, hc₀, fun c hc ↦ congrArg Subtype.val (hsub.elim ⟨c, hc⟩ ⟨c₀, hc₀⟩)⟩

private lemma existsUnique_other_corner_of_sideCount_eq_two {n : ℕ} (W : WiringDiagram n)
    {d : WiringDart W} (h : (wiringPolygonalComplex W).sideCount d = 2)
    (c₀ : (wiringSurfaceModel W).Corner) (hc₀ : (wiringSurfaceModel W).outgoing c₀ = d) :
    ∃! c : (wiringSurfaceModel W).Corner, (wiringSurfaceModel W).outgoing c = d ∧ c ≠ c₀ := by
  classical
  have : Fintype {c : (wiringSurfaceModel W).Corner //
      (wiringSurfaceModel W).outgoing c = d} := Fintype.ofFinite _
  have h2 : Nat.card {c : (wiringSurfaceModel W).Corner //
      (wiringSurfaceModel W).outgoing c = d} = 2 := by
    rw [← (wiringSurfaceModel W).sideCount_def d, sideCount_surfaceModel_eq, h]
  let x₀ : {c : (wiringSurfaceModel W).Corner //
      (wiringSurfaceModel W).outgoing c = d} := ⟨c₀, hc₀⟩
  have hcard_erase : ((Finset.univ : Finset {c : (wiringSurfaceModel W).Corner //
      (wiringSurfaceModel W).outgoing c = d}).erase x₀).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
      ← Nat.card_eq_fintype_card, h2]
  obtain ⟨⟨c₁, hc₁⟩, huniq⟩ := Finset.card_eq_one.mp hcard_erase
  have hc₁_ne : c₁ ≠ c₀ := by
    intro heq
    have hmem' : (⟨c₁, hc₁⟩ : {c // (wiringSurfaceModel W).outgoing c = d}) ∈
        (Finset.univ : Finset {c : (wiringSurfaceModel W).Corner //
          (wiringSurfaceModel W).outgoing c = d}).erase x₀ := by
      rw [huniq]; exact Finset.mem_singleton_self _
    have hne' := (Finset.mem_erase.mp hmem').1
    exact hne' (Subtype.ext heq)
  refine ⟨c₁, ⟨hc₁, hc₁_ne⟩, fun c ⟨hc, hne⟩ ↦ ?_⟩
  have hmem_erase : (⟨c, hc⟩ : {c // (wiringSurfaceModel W).outgoing c = d}) ∈
      (Finset.univ : Finset {c : (wiringSurfaceModel W).Corner //
        (wiringSurfaceModel W).outgoing c = d}).erase x₀ :=
    Finset.mem_erase.mpr ⟨fun hsub ↦ hne (congrArg Subtype.val hsub), Finset.mem_univ _⟩
  rw [huniq, Finset.mem_singleton] at hmem_erase
  exact congrArg Subtype.val hmem_erase

private lemma mem_wiringFaceDarts_bottomFace_snd_false {n : ℕ} (W : WiringDiagram n)
    {d : WiringDart W} (hd : d ∈ wiringFaceDarts W .bottomFace) : d.2 = false := by
  rw [wiringFaceDarts_bottomFace, List.mem_append, List.mem_singleton] at hd
  rcases hd with h | rfl
  · rw [mem_revMap_wiringRev_iff] at h
    rcases List.mem_cons.mp h with heq | hsl
    · have := congrArg Prod.snd heq
      rw [wiringRev_apply] at this
      cases hd2 : d.2 <;> simp_all
    · obtain ⟨u, _, _, heq⟩ := (mem_slotSlice_iff W).mp hsl
      have := congrArg Prod.snd heq
      rw [slotOutDart_def, wiringRev_apply] at this
      cases hd2 : d.2 <;> simp_all
  · rw [infWrapDart_def]

private lemma mem_wiringFaceDarts_topFace_geomEdge_or_snd_true {n : ℕ} (W : WiringDiagram n)
    {d : WiringDart W} (hd : d ∈ wiringFaceDarts W .topFace) :
    d.2 = true ∨ ∃ k, d.1 = .infSeg k := by
  rw [wiringFaceDarts_topFace, List.mem_append, List.mem_cons, List.mem_singleton] at hd
  rcases hd with (rfl | hsl) | rfl
  · exact Or.inl rfl
  · obtain ⟨u, _, _, rfl⟩ := (mem_slotSlice_iff W).mp hsl
    rw [slotOutDart_def]
    exact Or.inl rfl
  · rw [infWrapDart_def]
    exact Or.inr ⟨_, rfl⟩

private lemma slotOutDart_eventSeg_eq {n : ℕ} (W : WiringDiagram n)
    {t : Fin W.numEvents} {i : Fin n} (hi : W.inEvent t i) :
    slotOutGeomEdge W (W.permAt (t.val + 1) i) t = .eventSeg t i hi := by
  let s := W.permAt (t.val + 1) i
  have hs : t ∈ slotEvents W s :=
    (mem_slotEvents_iff W s).mpr ((inEvent_iff_permAt_succ W t i).mp hi)
  rw [slotOutGeomEdge_of_mem W hs]
  have hii : (W.permAt (t.val + 1)).symm s = i := Equiv.symm_apply_apply _ _
  have hcongr : ∀ {i₁ i₂ : Fin n} (hi₁ : W.inEvent t i₁) (hi₂ : W.inEvent t i₂),
      i₁ = i₂ →
      (WiringGeomEdge.eventSeg t i₁ hi₁ : WiringGeomEdge W) = .eventSeg t i₂ hi₂ := by
    rintro i₁ _ hi₁ hi₂ rfl; rfl
  exact hcongr _ hi hii

private lemma slotOutDart_mem_gap_slot_eq {n : ℕ} (W : WiringDiagram n)
    {s : Fin n} {u : Fin W.numEvents} (hu : u ∈ slotEvents W s)
    {f : WiringFace W} (hf : slotOutDart W s u ∈ wiringFaceDarts W f) :
    match f with
    | .topFace => s.val = n - 1
    | .bottomFace => False
    | .leftGap j => s.val = j.val
    | .rightGap j => s.val = j.val
    | .innerGap j _ => s.val = j.val := by
  have hrev_bot : ∀ (s' : Fin n) (a b : ℕ),
      slotOutDart W s u ∉
        ((.initSeg s', true) :: slotSlice W s' a b).reverse.map (wiringRev W) := by
    intro s' a b hm
    rw [mem_revMap_wiringRev_iff, slotOutDart_def, wiringRev_apply] at hm
    rcases List.mem_cons.mp hm with h | h
    · have h2 := congrArg Prod.snd h; simp at h2
    · obtain ⟨v, _, _, heq⟩ := (mem_slotSlice_iff W).mp h
      rw [slotOutDart_def] at heq
      have h2 := congrArg Prod.snd heq; simp at h2
  have hrev_slice : ∀ (s' : Fin n) (a b : ℕ),
      slotOutDart W s u ∉ (slotSlice W s' a b).reverse.map (wiringRev W) := by
    intro s' a b hm
    rw [mem_revMap_wiringRev_iff, slotOutDart_def, wiringRev_apply] at hm
    obtain ⟨v, _, _, heq⟩ := (mem_slotSlice_iff W).mp hm
    rw [slotOutDart_def] at heq
    have h2 := congrArg Prod.snd heq; simp at h2
  cases f with
  | topFace =>
    rw [wiringFaceDarts_topFace, List.mem_append, List.mem_cons, List.mem_singleton,
      slotOutDart_mem_slotSlice_iff W hu] at hf
    rcases hf with (h | h) | h
    · rw [slotOutDart_def] at h
      exact absurd (congrArg Prod.fst h) (slotOutGeomEdge_ne_initSeg W hu)
    · exact congrArg Fin.val h.1
    · rw [slotOutDart_def, infWrapDart_def] at h
      exact absurd (congrArg Prod.fst h) (slotOutGeomEdge_ne_infSeg W hu _)
  | bottomFace =>
    have hf2 := mem_wiringFaceDarts_bottomFace_snd_false W hf
    rw [slotOutDart_def] at hf2
    cases hf2
  | leftGap j =>
    rw [wiringFaceDarts_leftGap] at hf
    dsimp only at hf
    rcases List.mem_append.mp hf with hbt | hbr
    · rcases List.mem_append.mp hbt with hb | ht
      · rcases List.mem_cons.mp hb with heq | hsl
        · rw [slotOutDart_def] at heq
          exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_initSeg W hu)
        · rw [slotOutDart_mem_slotSlice_iff W hu] at hsl
          exact congrArg Fin.val hsl.1
      · exact absurd ht (hrev_bot _ _ _)
    · split_ifs at hbr
      · simp at hbr
      · simp only [List.mem_singleton] at hbr
        rw [slotOutDart_def] at hbr
        exact absurd (congrArg Prod.fst hbr) (slotOutGeomEdge_ne_infSeg W hu _)
  | rightGap j =>
    rw [wiringFaceDarts_rightGap] at hf
    dsimp only at hf
    rcases List.mem_append.mp hf with hbb | ht
    · rcases List.mem_append.mp hbb with hb | hbr
      · rw [slotOutDart_mem_slotSlice_iff W hu] at hb
        exact congrArg Fin.val hb.1
      · split_ifs at hbr
        · simp at hbr
        · simp only [List.mem_singleton] at hbr
          rw [slotOutDart_def] at hbr
          exact absurd (congrArg Prod.fst hbr) (slotOutGeomEdge_ne_infSeg W hu _)
    · exact absurd ht (hrev_slice _ _ _)
  | innerGap j k =>
    rw [wiringFaceDarts_innerGap] at hf
    dsimp only at hf
    rcases List.mem_append.mp hf with h1 | h2
    · rw [slotOutDart_mem_slotSlice_iff W hu] at h1
      exact congrArg Fin.val h1.1
    · exact absurd h2 (hrev_slice _ _ _)

private lemma revSlotOutDart_mem_gap_slot_eq {n : ℕ} (W : WiringDiagram n)
    {s : Fin n} {u : Fin W.numEvents} (hu : u ∈ slotEvents W s)
    {f : WiringFace W} (hf : wiringRev W (slotOutDart W s u) ∈ wiringFaceDarts W f) :
    match f with
    | .topFace => False
    | .bottomFace => s.val = 0
    | .leftGap j => s.val = j.val + 1
    | .rightGap j => s.val = j.val + 1
    | .innerGap j _ => s.val = j.val + 1 := by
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
  cases f with
  | topFace =>
    rcases mem_wiringFaceDarts_topFace_geomEdge_or_snd_true W hf with ht | ⟨k, hk⟩
    · rw [wiringRev_apply, slotOutDart_def] at ht; cases ht
    · rw [wiringRev_apply, slotOutDart_def] at hk
      exact absurd hk (slotOutGeomEdge_ne_infSeg W hu k)
  | bottomFace =>
    rw [wiringFaceDarts_bottomFace, List.mem_append, List.mem_singleton,
      mem_revMap_wiringRev_iff, wiringRev_invol W, List.mem_cons,
      slotOutDart_mem_slotSlice_iff W hu] at hf
    rcases hf with (h | h) | h
    · rw [slotOutDart_def] at h
      exact absurd (congrArg Prod.fst h) (slotOutGeomEdge_ne_initSeg W hu)
    · exact congrArg Fin.val h.1
    · rw [wiringRev_apply, slotOutDart_def, infWrapDart_def] at h
      exact absurd (congrArg Prod.fst h) (slotOutGeomEdge_ne_infSeg W hu _)
  | leftGap j =>
    rw [wiringFaceDarts_leftGap] at hf
    dsimp only at hf
    rcases List.mem_append.mp hf with hbt | hbr
    · rcases List.mem_append.mp hbt with hb | ht
      · exact absurd hb (hinit_true _ _ _)
      · rw [mem_revMap_wiringRev_iff, wiringRev_invol W] at ht
        rcases List.mem_cons.mp ht with heq | hsl
        · rw [slotOutDart_def] at heq
          exact absurd (congrArg Prod.fst heq) (slotOutGeomEdge_ne_initSeg W hu)
        · rw [slotOutDart_mem_slotSlice_iff W hu] at hsl
          exact congrArg Fin.val hsl.1
    · split_ifs at hbr
      · simp at hbr
      · simp only [List.mem_singleton] at hbr
        rw [wiringRev_apply, slotOutDart_def] at hbr
        exact absurd (congrArg Prod.fst hbr) (slotOutGeomEdge_ne_infSeg W hu _)
  | rightGap j =>
    rw [wiringFaceDarts_rightGap] at hf
    dsimp only at hf
    rcases List.mem_append.mp hf with hbb | ht
    · rcases List.mem_append.mp hbb with hb | hbr
      · exact absurd hb (hsl_true _ _ _)
      · split_ifs at hbr
        · simp at hbr
        · simp only [List.mem_singleton] at hbr
          rw [wiringRev_apply, slotOutDart_def] at hbr
          exact absurd (congrArg Prod.fst hbr) (slotOutGeomEdge_ne_infSeg W hu _)
    · rw [mem_revMap_wiringRev_iff, wiringRev_invol W, slotOutDart_mem_slotSlice_iff W hu] at ht
      exact congrArg Fin.val ht.1
  | innerGap j k =>
    rw [wiringFaceDarts_innerGap] at hf
    dsimp only at hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact absurd h1 (hsl_true _ _ _)
    · rw [mem_revMap_wiringRev_iff, wiringRev_invol W, slotOutDart_mem_slotSlice_iff W hu] at h2
      exact congrArg Fin.val h2.1

private lemma face_ne_of_affine_rev {n : ℕ} (W : WiringDiagram n)
    {g : WiringGeomEdge W} (hg : ∀ k, g ≠ .infSeg k) (b : Bool)
    {f₁ f₂ : WiringFace W}
    (hf₁ : (g, b) ∈ wiringFaceDarts W f₁)
    (hf₂ : (g, !b) ∈ wiringFaceDarts W f₂) :
    f₁ ≠ f₂ := by
  intro heq
  subst heq
  cases g with
  | infSeg k => exact hg k rfl
  | initSeg s =>
    have h2 := W.two_le
    cases b
    · rw [Bool.not_false] at hf₂
      rw [mem_wiringFaceDarts_initSeg_false] at hf₁
      rw [mem_wiringFaceDarts_initSeg_true] at hf₂
      split_ifs at hf₁ hf₂ with hs0 hsn
      · have h1 := hf₁.symm.trans hf₂
        have hval := congrArg Fin.val (WiringFace.leftGap.inj h1)
        dsimp at hval; omega
      · subst hf₂; cases hf₁
      · subst hf₁; cases hf₂
      · exfalso; have := s.isLt; omega
    · rw [Bool.not_true] at hf₂
      rw [mem_wiringFaceDarts_initSeg_true] at hf₁
      rw [mem_wiringFaceDarts_initSeg_false] at hf₂
      split_ifs at hf₁ hf₂ with hsn hs0
      · have h1 := hf₁.symm.trans hf₂
        have hval := congrArg Fin.val (WiringFace.leftGap.inj h1)
        dsimp at hval; omega
      · subst hf₂; cases hf₁
      · subst hf₁; cases hf₂
      · exfalso; have := s.isLt; omega
  | eventSeg t i hi =>
    let s := W.permAt (t.val + 1) i
    have hs : t ∈ slotEvents W s :=
      (mem_slotEvents_iff W s).mpr ((inEvent_iff_permAt_succ W t i).mp hi)
    have hslot_eq : slotOutGeomEdge W s t = .eventSeg t i hi := slotOutDart_eventSeg_eq W hi
    have hf_pos : slotOutDart W s t ∈ wiringFaceDarts W f₁ := by
      rw [slotOutDart_def, hslot_eq]
      cases b
      · rw [Bool.not_false] at hf₂; exact hf₂
      · exact hf₁
    have hf_neg : wiringRev W (slotOutDart W s t) ∈ wiringFaceDarts W f₁ := by
      rw [wiringRev_apply, slotOutDart_def, hslot_eq]
      cases b
      · exact hf₁
      · rw [Bool.not_true] at hf₂; exact hf₂
    have h1 := slotOutDart_mem_gap_slot_eq W hs hf_pos
    have h2 := revSlotOutDart_mem_gap_slot_eq W hs hf_neg
    cases f₁ with
    | topFace => exact False.elim h2
    | bottomFace => exact False.elim h1
    | leftGap j => dsimp only at h1 h2; omega
    | rightGap j => dsimp only at h1 h2; omega
    | innerGap j k => dsimp only at h1 h2; omega

private noncomputable def oppCornerAux {n : ℕ} (W : WiringDiagram n)
    (c : (wiringSurfaceModel W).Corner) :
    {c' : (wiringSurfaceModel W).Corner //
      ((wiringSurfaceModel W).outgoing c').1 = ((wiringSurfaceModel W).outgoing c).1 ∧
      c'.1 ≠ c.1 ∧
      ((wiringSurfaceModel W).outgoing c' = (wiringSurfaceModel W).outgoing c ∨
        (wiringSurfaceModel W).outgoing c' =
          (wiringSurfaceModel W).graph.rev ((wiringSurfaceModel W).outgoing c)) ∧
      ((∀ k, ((wiringSurfaceModel W).outgoing c).1 ≠ .infSeg k) →
        (wiringSurfaceModel W).outgoing c' =
          (wiringSurfaceModel W).graph.rev ((wiringSurfaceModel W).outgoing c)) ∧
      ((∃ k, ((wiringSurfaceModel W).outgoing c).1 = .infSeg k) →
        (wiringSurfaceModel W).outgoing c' = (wiringSurfaceModel W).outgoing c ∧ c' ≠ c)} := by
  classical
  rcases hd : (wiringSurfaceModel W).outgoing c with ⟨g, b⟩
  cases g with
  | initSeg s =>
    have hsc : (wiringPolygonalComplex W).sideCount (.initSeg s, !b) = 1 := by
      rw [sideCount_wiringPolygonalComplex]
    let c' := Classical.choose (existsUnique_corner_of_sideCount_eq_one W (.initSeg s, !b) hsc)
    have hc' : (wiringSurfaceModel W).outgoing c' = (.initSeg s, !b) :=
      (Classical.choose_spec
        (existsUnique_corner_of_sideCount_eq_one W (.initSeg s, !b) hsc)).1
    have hf1 : (.initSeg s, b) ∈ wiringFaceDarts W c.1 :=
      hd ▸ outgoing_mem_wiringFaceDarts W c
    have hf2 : (.initSeg s, !b) ∈ wiringFaceDarts W c'.1 :=
      hc' ▸ outgoing_mem_wiringFaceDarts W c'
    have hne : c'.1 ≠ c.1 := (face_ne_of_affine_rev W (by intro k h; cases h) b hf1 hf2).symm
    have hrev_eq : (wiringSurfaceModel W).outgoing c' =
        (wiringSurfaceModel W).graph.rev ((.initSeg s, b) : (wiringSurfaceModel W).graph.E) :=
      hc'
    refine ⟨c', (congrArg (fun d : WiringDart W ↦ d.1) hc').trans rfl,
      hne, Or.inr hrev_eq, fun _ ↦ hrev_eq, fun ⟨_, hk⟩ ↦ ?_⟩
    cases hk
  | eventSeg t i hi =>
    have hsc : (wiringPolygonalComplex W).sideCount (.eventSeg t i hi, !b) = 1 := by
      rw [sideCount_wiringPolygonalComplex]
    let c' :=
      Classical.choose (existsUnique_corner_of_sideCount_eq_one W (.eventSeg t i hi, !b) hsc)
    have hc' : (wiringSurfaceModel W).outgoing c' = (.eventSeg t i hi, !b) :=
      (Classical.choose_spec
        (existsUnique_corner_of_sideCount_eq_one W (.eventSeg t i hi, !b) hsc)).1
    have hf1 : (.eventSeg t i hi, b) ∈ wiringFaceDarts W c.1 :=
      hd ▸ outgoing_mem_wiringFaceDarts W c
    have hf2 : (.eventSeg t i hi, !b) ∈ wiringFaceDarts W c'.1 :=
      hc' ▸ outgoing_mem_wiringFaceDarts W c'
    have hne : c'.1 ≠ c.1 := (face_ne_of_affine_rev W (by intro k h; cases h) b hf1 hf2).symm
    have hrev_eq : (wiringSurfaceModel W).outgoing c' =
        (wiringSurfaceModel W).graph.rev
          ((.eventSeg t i hi, b) : (wiringSurfaceModel W).graph.E) :=
      hc'
    refine ⟨c', (congrArg (fun d : WiringDart W ↦ d.1) hc').trans rfl,
      hne, Or.inr hrev_eq, fun _ ↦ hrev_eq, fun ⟨_, hk⟩ ↦ ?_⟩
    cases hk
  | infSeg k =>
    have hb : b = false := by
      cases b with
      | false => rfl
      | true =>
        exact False.elim (notMem_wiringFaceDarts_infSeg_true W k c.1
          (hd ▸ outgoing_mem_wiringFaceDarts W c))
    subst hb
    have hsc : (wiringPolygonalComplex W).sideCount (.infSeg k, false) = 2 := by
      rw [sideCount_wiringPolygonalComplex]
    let c' :=
      Classical.choose (existsUnique_other_corner_of_sideCount_eq_two W hsc c hd)
    have hc'_spec :=
      (Classical.choose_spec (existsUnique_other_corner_of_sideCount_eq_two W hsc c hd)).1
    have hd_e : (wiringSurfaceModel W).outgoing c =
        ((.infSeg k, false) : (wiringSurfaceModel W).graph.E) := hd
    have hc'_e : (wiringSurfaceModel W).outgoing c' =
        ((.infSeg k, false) : (wiringSurfaceModel W).graph.E) := hc'_spec.1
    have h_out : (wiringSurfaceModel W).outgoing c' = (wiringSurfaceModel W).outgoing c :=
      hc'_e.trans hd_e.symm
    have hc'_ne : c' ≠ c := hc'_spec.2
    have hf_ne : c'.1 ≠ c.1 := by
      intro hface
      have hc_aux : ∀ (x y : (wiringSurfaceModel W).Corner),
          x.1 = y.1 → (wiringSurfaceModel W).outgoing x = (wiringSurfaceModel W).outgoing y →
          x = y := by
        rintro ⟨f, i₁⟩ ⟨f', i₂⟩ rfl hxy
        rw [(wiringSurfaceModel W).outgoing_def, (wiringSurfaceModel W).outgoing_def] at hxy
        dsimp only at hxy
        exact congrArg (Sigma.mk f)
          (Fin.ext ((List.Nodup.getElem_inj_iff (nodup_wiringFaceDarts W f)).mp hxy))
      exact hc'_ne (hc_aux c' c hface h_out)
    refine ⟨c', congrArg (fun d : WiringDart W ↦ d.1) hc'_e, hf_ne, Or.inl hc'_e,
      fun hnot ↦ False.elim (hnot k rfl), fun _ ↦ ⟨hc'_e, hc'_ne⟩⟩

/-- Opposite corner across the shared geometric edge of `c` in `wiringSurfaceModel W`. -/
noncomputable def oppCorner {n : ℕ} (W : WiringDiagram n)
    (c : (wiringSurfaceModel W).Corner) : (wiringSurfaceModel W).Corner :=
  (oppCornerAux W c).val

/-- Applying `oppCorner W` twice recovers the original corner. -/
@[simp]
theorem oppCorner_oppCorner {n : ℕ} (W : WiringDiagram n)
    (c : (wiringSurfaceModel W).Corner) :
    oppCorner W (oppCorner W c) = c := by
  let S := wiringSurfaceModel W
  let c₁ := oppCorner W c
  let c₂ := oppCorner W c₁
  have hspec₁ := (oppCornerAux W c).property
  have hspec₂ := (oppCornerAux W c₁).property
  rcases hg : (S.outgoing c).1 with i | ⟨t, i, hi⟩ | k
  · have hnot : ∀ k', (S.outgoing c).1 ≠ .infSeg k' := fun k' h ↦ by rw [hg] at h; cases h
    have hnot₁ : ∀ k', (S.outgoing c₁).1 ≠ .infSeg k' := fun k' h ↦
      hnot k' (hspec₁.1.symm.trans h)
    have h1 : S.outgoing c₁ = S.graph.rev (S.outgoing c) := hspec₁.2.2.2.1 hnot
    have h2 : S.outgoing c₂ = S.graph.rev (S.outgoing c₁) := hspec₂.2.2.2.1 hnot₁
    have hout : S.outgoing c₂ = S.outgoing c := by
      rw [h2, h1, S.graph.rev_rev]
    have hsc : (wiringPolygonalComplex W).sideCount (S.outgoing c) = 1 := by
      rcases hd : S.outgoing c with ⟨g, b⟩
      rw [hd] at hg; dsimp only at hg; subst hg
      rw [sideCount_wiringPolygonalComplex]
    obtain ⟨u, _, huniq⟩ := existsUnique_corner_of_sideCount_eq_one W (S.outgoing c) hsc
    exact (huniq c₂ hout).trans (huniq c rfl).symm
  · have hnot : ∀ k', (S.outgoing c).1 ≠ .infSeg k' := fun k' h ↦ by rw [hg] at h; cases h
    have hnot₁ : ∀ k', (S.outgoing c₁).1 ≠ .infSeg k' := fun k' h ↦
      hnot k' (hspec₁.1.symm.trans h)
    have h1 : S.outgoing c₁ = S.graph.rev (S.outgoing c) := hspec₁.2.2.2.1 hnot
    have h2 : S.outgoing c₂ = S.graph.rev (S.outgoing c₁) := hspec₂.2.2.2.1 hnot₁
    have hout : S.outgoing c₂ = S.outgoing c := by
      rw [h2, h1, S.graph.rev_rev]
    have hsc : (wiringPolygonalComplex W).sideCount (S.outgoing c) = 1 := by
      rcases hd : S.outgoing c with ⟨g, b⟩
      rw [hd] at hg; dsimp only at hg; subst hg
      rw [sideCount_wiringPolygonalComplex]
    obtain ⟨u, _, huniq⟩ := existsUnique_corner_of_sideCount_eq_one W (S.outgoing c) hsc
    exact (huniq c₂ hout).trans (huniq c rfl).symm
  · have hex : ∃ k', (S.outgoing c).1 = .infSeg k' := ⟨k, hg⟩
    have hex₁ : ∃ k', (S.outgoing c₁).1 = .infSeg k' := ⟨k, hspec₁.1.trans hg⟩
    obtain ⟨h1, hne1⟩ := hspec₁.2.2.2.2 hex
    obtain ⟨h2, hne2⟩ := hspec₂.2.2.2.2 hex₁
    have hb : (S.outgoing c).2 = false := by
      rcases hd : S.outgoing c with ⟨g, b⟩
      rw [hd] at hg; dsimp only at hg; subst hg
      cases b with
      | false => rfl
      | true =>
        exact False.elim (notMem_wiringFaceDarts_infSeg_true W k c.1
          (hd ▸ outgoing_mem_wiringFaceDarts W c))
    have hd_eq : S.outgoing c = (.infSeg k, false) := Prod.ext hg hb
    have hsc : (wiringPolygonalComplex W).sideCount (.infSeg k, false) = 2 := by
      rw [sideCount_wiringPolygonalComplex]
    obtain ⟨u, _, huniq⟩ := existsUnique_other_corner_of_sideCount_eq_two W hsc c₁ (h1.trans hd_eq)
    have hc₂_eq : c₂ = u := huniq c₂ ⟨h2.trans (h1.trans hd_eq), hne2⟩
    have hc_eq : c = u := huniq c ⟨hd_eq, hne1.symm⟩
    exact hc₂_eq.trans hc_eq.symm

/-- The opposite corner `oppCorner W c` always lies in a distinct face from `c`. -/
theorem oppCorner_face_ne {n : ℕ} (W : WiringDiagram n)
    (c : (wiringSurfaceModel W).Corner) :
    (oppCorner W c).1 ≠ c.1 :=
  (oppCornerAux W c).property.2.1

/-- `oppCorner W c` preserves the underlying geometric edge of the outgoing dart. -/
theorem oppCorner_geomEdge {n : ℕ} (W : WiringDiagram n)
    (c : (wiringSurfaceModel W).Corner) :
    ((wiringSurfaceModel W).outgoing (oppCorner W c)).1 =
      ((wiringSurfaceModel W).outgoing c).1 :=
  (oppCornerAux W c).property.1

/-- `oppCorner W c` preserves the unordered endpoint pair `{src (outgoing c), tgt (outgoing c)}`.
-/
theorem oppCorner_endpoints_eq {n : ℕ} (W : WiringDiagram n)
    (c : (wiringSurfaceModel W).Corner) :
    ({(wiringSurfaceModel W).graph.src ((wiringSurfaceModel W).outgoing (oppCorner W c)),
        (wiringSurfaceModel W).graph.tgt ((wiringSurfaceModel W).outgoing (oppCorner W c))} :
        Set W.VertexIndex) =
      {(wiringSurfaceModel W).graph.src ((wiringSurfaceModel W).outgoing c),
        (wiringSurfaceModel W).graph.tgt ((wiringSurfaceModel W).outgoing c)} := by
  rcases (oppCornerAux W c).property.2.2.1 with heq | hrev
  · rw [show (wiringSurfaceModel W).outgoing (oppCorner W c) =
      (wiringSurfaceModel W).outgoing c from heq]
  · have h1 : ((wiringSurfaceModel W).graph.src
        ((wiringSurfaceModel W).outgoing (oppCorner W c)) : W.VertexIndex) =
        (wiringSurfaceModel W).graph.tgt ((wiringSurfaceModel W).outgoing c) := by
      calc (wiringSurfaceModel W).graph.src ((wiringSurfaceModel W).outgoing (oppCorner W c))
          = (wiringSurfaceModel W).graph.src
              ((wiringSurfaceModel W).graph.rev ((wiringSurfaceModel W).outgoing c)) :=
            congrArg (wiringSurfaceModel W).graph.src hrev
        _ = (wiringSurfaceModel W).graph.tgt ((wiringSurfaceModel W).outgoing c) :=
            (wiringSurfaceModel W).graph.src_rev _
    have h2 : ((wiringSurfaceModel W).graph.tgt
        ((wiringSurfaceModel W).outgoing (oppCorner W c)) : W.VertexIndex) =
        (wiringSurfaceModel W).graph.src ((wiringSurfaceModel W).outgoing c) := by
      calc (wiringSurfaceModel W).graph.tgt ((wiringSurfaceModel W).outgoing (oppCorner W c))
          = (wiringSurfaceModel W).graph.tgt
              ((wiringSurfaceModel W).graph.rev ((wiringSurfaceModel W).outgoing c)) :=
            congrArg (wiringSurfaceModel W).graph.tgt hrev
        _ = (wiringSurfaceModel W).graph.src ((wiringSurfaceModel W).outgoing c) :=
            (wiringSurfaceModel W).graph.tgt_rev _
    rw [h1, h2]
    exact Set.pair_comm _ _

end OppositeCorner

section SlotExitAndFaceLineInjectivity

private lemma permAt_gt_after_crossing_aux {n : ℕ} (W : WiringDiagram n)
    {i j : Fin n} (hij : i < j) {t₀ : Fin W.numEvents}
    (huniq : ∀ t : Fin W.numEvents, W.inEvent t i ∧ W.inEvent t j ↔ t = t₀) :
    ∀ k, t₀.val < k → k ≤ W.numEvents → W.permAt k j < W.permAt k i := by
  intro k htk hk
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = t₀.val + 1 + d := ⟨k - (t₀.val + 1), by omega⟩
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [W.permAt_succ_of_lt t₀.isLt, Equiv.trans_apply]
    obtain ⟨hi, hj⟩ := (huniq t₀).mpr rfl
    exact (reverseIntervalPerm_lt_iff_of_both (W.rightIdx_lt t₀) hj hi).mpr
      (W.permAt_lt_before_crossing hij huniq t₀.val le_rfl)
  | succ d ih =>
    have hm : t₀.val + 1 + d < W.numEvents := by omega
    have hstep : t₀.val + 1 + (d + 1) = (t₀.val + 1 + d) + 1 := by omega
    rw [hstep, W.permAt_succ_of_lt hm, Equiv.trans_apply]
    have hnot : ¬ (W.inEvent ⟨t₀.val + 1 + d, hm⟩ j ∧ W.inEvent ⟨t₀.val + 1 + d, hm⟩ i) := by
      rw [and_comm, huniq ⟨t₀.val + 1 + d, hm⟩]
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp at hv
      omega
    exact (reverseIntervalPerm_lt_iff_of_not_both (W.rightIdx_lt ⟨t₀.val + 1 + d, hm⟩) hnot).mpr
      (ih (by omega) (by omega))

private lemma permAt_le_preserved_of_no_cross {n : ℕ} (W : WiringDiagram n)
    {a b : ℕ} (hb : b ≤ W.numEvents) (s : Fin n)
    (hno : ∀ u : Fin W.numEvents, a ≤ u.val → u.val < b →
      ¬ (W.leftIdx u ≤ s.val ∧ s.val + 1 ≤ W.rightIdx u))
    (w : Fin n) {k : ℕ} (hak : a ≤ k) (hkb : k ≤ b) :
    (W.permAt k w).val ≤ s.val ↔ (W.permAt a w).val ≤ s.val := by
  have hwalk : ∀ d : ℕ, a + d ≤ b →
      ((W.permAt (a + d) w).val ≤ s.val ↔ (W.permAt a w).val ≤ s.val) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hk_lt : a + d < W.numEvents := by omega
      have hstep : a + (d + 1) = (a + d) + 1 := by omega
      rw [hstep, W.permAt_succ_of_lt hk_lt, Equiv.trans_apply]
      let u : Fin W.numEvents := ⟨a + d, hk_lt⟩
      have hu := hno u (by dsimp [u]; omega) (by dsimp [u]; omega)
      have hr : W.rightIdx u ≤ s.val ∨ s.val + 1 ≤ W.leftIdx u := by omega
      let p := W.permAt (a + d) w
      have hiff : (reverseIntervalPerm (W.leftIdx u) (W.rightIdx u) (W.rightIdx_lt u) p).val ≤
          s.val ↔ p.val ≤ s.val := by
        by_cases hp : W.leftIdx u ≤ p.val ∧ p.val ≤ W.rightIdx u
        · rw [reverseIntervalPerm_apply_of_mem (W.rightIdx_lt u) hp.1 hp.2]
          rcases hr with hle | hge <;> omega
        · rw [reverseIntervalPerm_apply_of_not_mem (W.rightIdx_lt u) hp]
      exact hiff.trans (ih (by omega))
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = a + d := ⟨k - a, by omega⟩
  exact hwalk d hkb

private lemma le_permAt_preserved_of_no_cross {n : ℕ} (W : WiringDiagram n)
    {a b : ℕ} (hb : b ≤ W.numEvents) (s : Fin n)
    (hno : ∀ u : Fin W.numEvents, a ≤ u.val → u.val < b →
      ¬ (W.leftIdx u + 1 ≤ s.val ∧ s.val ≤ W.rightIdx u))
    (w : Fin n) {k : ℕ} (hak : a ≤ k) (hkb : k ≤ b) :
    s.val ≤ (W.permAt k w).val ↔ s.val ≤ (W.permAt a w).val := by
  have hwalk : ∀ d : ℕ, a + d ≤ b →
      (s.val ≤ (W.permAt (a + d) w).val ↔ s.val ≤ (W.permAt a w).val) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hk_lt : a + d < W.numEvents := by omega
      have hstep : a + (d + 1) = (a + d) + 1 := by omega
      rw [hstep, W.permAt_succ_of_lt hk_lt, Equiv.trans_apply]
      let u : Fin W.numEvents := ⟨a + d, hk_lt⟩
      have hu := hno u (by dsimp [u]; omega) (by dsimp [u]; omega)
      have hr : W.rightIdx u + 1 ≤ s.val ∨ s.val ≤ W.leftIdx u := by omega
      let p := W.permAt (a + d) w
      have hiff : s.val ≤
          (reverseIntervalPerm (W.leftIdx u) (W.rightIdx u) (W.rightIdx_lt u) p).val ↔
          s.val ≤ p.val := by
        by_cases hp : W.leftIdx u ≤ p.val ∧ p.val ≤ W.rightIdx u
        · rw [reverseIntervalPerm_apply_of_mem (W.rightIdx_lt u) hp.1 hp.2]
          rcases hr with hle | hge <;> omega
        · rw [reverseIntervalPerm_apply_of_not_mem (W.rightIdx_lt u) hp]
      exact hiff.trans (ih (by omega))
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = a + d := ⟨k - a, by omega⟩
  exact hwalk d hkb

/-- Slot-exit non-return lemma: if wire `i` enters event `t` at boundary slot `s` (either
`rightIdx t = s` with no event in `(t, b)` bridging `(s, s + 1)`, or `leftIdx t = s` with no
event in `(t, b)` bridging `(s - 1, s)`), then wire `i` never occupies slot `s` at any step `k`
with `t < k ≤ b`. -/
theorem wire_ne_after_slot_exit {n : ℕ} (W : WiringDiagram n)
    {t : Fin W.numEvents} {s i : Fin n} {b : ℕ}
    (hb : b ≤ W.numEvents) (ht : W.permAt t.val i = s)
    (hcase :
      (W.rightIdx t = s.val ∧
        ∀ u : Fin W.numEvents, t.val < u.val → u.val < b →
          ¬ (W.leftIdx u ≤ s.val ∧ s.val + 1 ≤ W.rightIdx u)) ∨
      (W.leftIdx t = s.val ∧
        ∀ u : Fin W.numEvents, t.val < u.val → u.val < b →
          ¬ (W.leftIdx u + 1 ≤ s.val ∧ s.val ≤ W.rightIdx u))) :
    ∀ k : ℕ, t.val < k → k ≤ b → W.permAt k i ≠ s := by
  intro k htk hkb heq
  rcases hcase with ⟨hr, hno⟩ | ⟨hl, hno⟩
  · let w : Fin n := (W.permAt t.val).symm ⟨W.leftIdx t, lt_trans (W.lt_idx t) (W.rightIdx_lt t)⟩
    have hi_ev : W.inEvent t i := by
      rw [W.inEvent_iff, ht]; exact ⟨hr ▸ (W.lt_idx t).le, hr.symm.le⟩
    have hw_ev : W.inEvent t w := by
      rw [W.inEvent_iff, Equiv.apply_symm_apply]; exact ⟨le_rfl, (W.lt_idx t).le⟩
    have hwi_ne : w ≠ i := by
      intro heq_wi
      have hval := congrArg (fun x ↦ (W.permAt t.val x).val) heq_wi
      dsimp only [w] at hval
      rw [Equiv.apply_symm_apply, ht] at hval
      dsimp only at hval
      have := W.lt_idx t
      omega
    have hsl_ne : W.slope w ≠ W.slope i := fun hsl ↦
      hwi_ne (W.parallel_disjoint t w i hsl hw_ev hi_ev)
    obtain ⟨t₀, ht₀, huniq⟩ := W.existsUnique_crossing w i hsl_ne
    have huniq_ev : ∀ u : Fin W.numEvents, W.inEvent u w ∧ W.inEvent u i ↔ u = t₀ :=
      fun u ↦ ⟨fun hu ↦ huniq u hu, fun hu ↦ hu ▸ ht₀⟩
    have ht_eq : t = t₀ := (huniq_ev t).mp ⟨hw_ev, hi_ev⟩
    have huniq' : ∀ u : Fin W.numEvents, W.inEvent u w ∧ W.inEvent u i ↔ u = t := by
      intro u; rw [huniq_ev u, ht_eq]
    have hlt_wi : w < i := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with rfl | hit
      · exact hwi_ne rfl
      · have huniq_rev : ∀ u : Fin W.numEvents, W.inEvent u i ∧ W.inEvent u w ↔ u = t := by
          intro u; rw [and_comm]; exact huniq' u
        have hlt := W.permAt_lt_before_crossing hit huniq_rev t.val le_rfl
        have hval := Fin.lt_def.mp hlt
        dsimp only [w] at hval
        rw [Equiv.apply_symm_apply, ht] at hval
        dsimp only at hval
        have := W.lt_idx t
        omega
    have hgt := permAt_gt_after_crossing_aux W hlt_wi huniq' k htk (hkb.trans hb)
    have hw_succ : (W.permAt (t.val + 1) w).val = s.val := by
      rw [W.permAt_succ_val_of_inEvent hw_ev, Equiv.apply_symm_apply]
      dsimp only
      omega
    have hno' : ∀ u : Fin W.numEvents, t.val + 1 ≤ u.val → u.val < b →
        ¬ (W.leftIdx u ≤ s.val ∧ s.val + 1 ≤ W.rightIdx u) :=
      fun u hu1 hu2 ↦ hno u (by omega) hu2
    have hw_le : (W.permAt k w).val ≤ s.val :=
      (permAt_le_preserved_of_no_cross W hb s hno' w htk hkb).mpr hw_succ.le
    have hk_lt := Fin.lt_def.mp hgt
    rw [heq] at hk_lt
    omega
  · let w : Fin n := (W.permAt t.val).symm ⟨W.rightIdx t, W.rightIdx_lt t⟩
    have hi_ev : W.inEvent t i := by
      rw [W.inEvent_iff, ht]; exact ⟨hl.le, hl ▸ (W.lt_idx t).le⟩
    have hw_ev : W.inEvent t w := by
      rw [W.inEvent_iff, Equiv.apply_symm_apply]; exact ⟨(W.lt_idx t).le, le_rfl⟩
    have hiw_ne : i ≠ w := by
      intro heq_iw
      have hval := congrArg (fun x ↦ (W.permAt t.val x).val) heq_iw
      dsimp only [w] at hval
      rw [Equiv.apply_symm_apply, ht] at hval
      dsimp only at hval
      have := W.lt_idx t
      omega
    have hsl_ne : W.slope i ≠ W.slope w := fun hsl ↦
      hiw_ne (W.parallel_disjoint t i w hsl hi_ev hw_ev)
    obtain ⟨t₀, ht₀, huniq⟩ := W.existsUnique_crossing i w hsl_ne
    have huniq_ev : ∀ u : Fin W.numEvents, W.inEvent u i ∧ W.inEvent u w ↔ u = t₀ :=
      fun u ↦ ⟨fun hu ↦ huniq u hu, fun hu ↦ hu ▸ ht₀⟩
    have ht_eq : t = t₀ := (huniq_ev t).mp ⟨hi_ev, hw_ev⟩
    have huniq' : ∀ u : Fin W.numEvents, W.inEvent u i ∧ W.inEvent u w ↔ u = t := by
      intro u; rw [huniq_ev u, ht_eq]
    have hlt_iw : i < w := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with rfl | hwt
      · exact hiw_ne rfl
      · have huniq_rev : ∀ u : Fin W.numEvents, W.inEvent u w ∧ W.inEvent u i ↔ u = t := by
          intro u; rw [and_comm]; exact huniq' u
        have hlt := W.permAt_lt_before_crossing hwt huniq_rev t.val le_rfl
        have hval := Fin.lt_def.mp hlt
        dsimp only [w] at hval
        rw [Equiv.apply_symm_apply, ht] at hval
        dsimp only at hval
        have := W.lt_idx t
        omega
    have hgt := permAt_gt_after_crossing_aux W hlt_iw huniq' k htk (hkb.trans hb)
    have hw_succ : (W.permAt (t.val + 1) w).val = s.val := by
      rw [W.permAt_succ_val_of_inEvent hw_ev, Equiv.apply_symm_apply]
      dsimp only
      omega
    have hno' : ∀ u : Fin W.numEvents, t.val + 1 ≤ u.val → u.val < b →
        ¬ (W.leftIdx u + 1 ≤ s.val ∧ s.val ≤ W.rightIdx u) :=
      fun u hu1 hu2 ↦ hno u (by omega) hu2
    have hw_ge : s.val ≤ (W.permAt k w).val :=
      (le_permAt_preserved_of_no_cross W hb s hno' w htk hkb).mpr hw_succ.symm.le
    have hk_lt := Fin.lt_def.mp hgt
    rw [heq] at hk_lt
    omega

/-- In any slot slice `slotSlice W s a b` whose strictly interior events `[a + 1, b)` never cross
the relevant gap boundary above (or below) slot `s`, distinct slice events emit distinct wire
indices. -/
theorem slotSlice_wire_inj {n : ℕ} (W : WiringDiagram n)
    {s : Fin n} {a b : ℕ} (hb : b ≤ W.numEvents)
    (hno :
      (∀ u : Fin W.numEvents, a < u.val → u.val < b →
        ¬ (W.leftIdx u ≤ s.val ∧ s.val + 1 ≤ W.rightIdx u)) ∨
      (∀ u : Fin W.numEvents, a < u.val → u.val < b →
        ¬ (W.leftIdx u + 1 ≤ s.val ∧ s.val ≤ W.rightIdx u)))
    {u₁ u₂ : Fin W.numEvents} (hu₁ : u₁ ∈ slotEvents W s) (hu₂ : u₂ ∈ slotEvents W s)
    (h₁ : a ≤ u₁.val ∧ u₁.val < b) (h₂ : a ≤ u₂.val ∧ u₂.val < b)
    (heq : (W.permAt (u₁.val + 1)).symm s = (W.permAt (u₂.val + 1)).symm s) :
    u₁ = u₂ := by
  have hlt_contra : ∀ {x y : Fin W.numEvents},
      x ∈ slotEvents W s → y ∈ slotEvents W s →
      a ≤ x.val → y.val < b → x.val < y.val →
      (W.permAt (x.val + 1)).symm s = (W.permAt (y.val + 1)).symm s → False := by
    intro x y hx hy hax hyb hxy hwire
    have hnex_ne : nextAfter W x s ≠ none := by
      intro hnone
      have := (nextAfter_eq_none_iff W x s).mp hnone y hy
      omega
    obtain ⟨e₀, he₀⟩ := Option.ne_none_iff_exists'.mp hnex_ne
    have he₀_spec := (nextAfter_eq_some_iff W x s e₀).mp he₀
    have he₀_step := permAt_eq_of_nextAfter W hx he₀
    have he₀_le : e₀.val ≤ y.val := he₀_spec.2.2 y hy hxy
    have hae : a < e₀.val := by omega
    have heb : e₀.val < b := by omega
    let i := (W.permAt (x.val + 1)).symm s
    have hpi : W.permAt e₀.val i = s := he₀_step.1
    have he₀_mem := (mem_slotEvents_iff W s).mp he₀_spec.1
    rw [← hpi] at he₀_mem
    have hcase :
        (W.rightIdx e₀ = s.val ∧
          ∀ u : Fin W.numEvents, e₀.val < u.val → u.val < b →
            ¬ (W.leftIdx u ≤ s.val ∧ s.val + 1 ≤ W.rightIdx u)) ∨
        (W.leftIdx e₀ = s.val ∧
          ∀ u : Fin W.numEvents, e₀.val < u.val → u.val < b →
            ¬ (W.leftIdx u + 1 ≤ s.val ∧ s.val ≤ W.rightIdx u)) := by
      rcases hno with hno_hi | hno_lo
      · left
        have := hno_hi e₀ hae heb
        rw [← hpi] at this
        exact ⟨by omega, fun u hu1 hu2 ↦ hno_hi u (by omega) hu2⟩
      · right
        have := hno_lo e₀ hae heb
        rw [← hpi] at this
        exact ⟨by omega, fun u hu1 hu2 ↦ hno_lo u (by omega) hu2⟩
    have hne := wire_ne_after_slot_exit W hb hpi hcase (y.val + 1) (by omega) (by omega)
    have hpy : W.permAt (y.val + 1) i = s := by
      dsimp only [i]
      rw [hwire, Equiv.apply_symm_apply]
    exact hne hpy
  rcases lt_trichotomy u₁.val u₂.val with hlt | heqv | hgt
  · exact False.elim (hlt_contra hu₁ hu₂ h₁.1 h₂.2 hlt heq)
  · exact Fin.ext heqv
  · exact False.elim (hlt_contra hu₂ hu₁ h₂.1 h₁.2 hgt heq.symm)

private lemma nodup_geomEdgeLine_slotSlice {n : ℕ} (W : WiringDiagram n)
    {s : Fin n} {a b : ℕ} (hb : b ≤ W.numEvents)
    (hno :
      (∀ u : Fin W.numEvents, a < u.val → u.val < b →
        ¬ (W.leftIdx u ≤ s.val ∧ s.val + 1 ≤ W.rightIdx u)) ∨
      (∀ u : Fin W.numEvents, a < u.val → u.val < b →
        ¬ (W.leftIdx u + 1 ≤ s.val ∧ s.val ≤ W.rightIdx u))) :
    ((slotSlice W s a b).map (fun d ↦ geomEdgeLine W d.1)).Nodup := by
  rw [slotSlice_def, List.map_map]
  refine List.Nodup.map_on ?_ ((pairwise_slotEvents W s).filter _).nodup
  intro u₁ hu₁ u₂ hu₂ heq
  rw [List.mem_filter, decide_eq_true_eq] at hu₁ hu₂
  dsimp only [Function.comp_def] at heq
  rw [slotOutDart_def, slotOutGeomEdge_of_mem W hu₁.1] at heq
  rw [slotOutDart_def, slotOutGeomEdge_of_mem W hu₂.1] at heq
  rw [geomEdgeLine_eventSeg, geomEdgeLine_eventSeg] at heq
  exact slotSlice_wire_inj W hb hno hu₁.1 hu₂.1 hu₁.2 hu₂.2 (Fin.castSucc_injective n heq)

private lemma notMem_geomEdgeLine_initSeg_slotSlice {n : ℕ} (W : WiringDiagram n)
    {s : Fin n} {b : ℕ} (hb : b ≤ W.numEvents)
    (hno0 :
      (∀ u : Fin W.numEvents, u.val < b →
        ¬ (W.leftIdx u ≤ s.val ∧ s.val + 1 ≤ W.rightIdx u)) ∨
      (∀ u : Fin W.numEvents, u.val < b →
        ¬ (W.leftIdx u + 1 ≤ s.val ∧ s.val ≤ W.rightIdx u))) :
    s.castSucc ∉ (slotSlice W s 0 b).map (fun d ↦ geomEdgeLine W d.1) := by
  intro hm
  rw [List.mem_map] at hm
  obtain ⟨d, hd, hline⟩ := hm
  obtain ⟨u, hu, ⟨_, hub⟩, rfl⟩ := (mem_slotSlice_iff W).mp hd
  rw [slotOutDart_def, slotOutGeomEdge_of_mem W hu, geomEdgeLine_eventSeg] at hline
  have hs_eq : (W.permAt (u.val + 1)).symm s = s := Fin.castSucc_injective n hline
  let e₀ := firstEvent W s
  have he₀_slot := firstEvent_mem_slotEvents W s
  have he₀_le : e₀.val ≤ u.val := firstEvent_le_of_mem_slotEvents W s hu
  have hpi : W.permAt e₀.val s = s := permAt_le_firstEvent W s le_rfl
  have he₀_mem : W.leftIdx e₀ ≤ s.val ∧ s.val ≤ W.rightIdx e₀ :=
    (mem_slotEvents_iff W s).mp he₀_slot
  have hcase :
      (W.rightIdx e₀ = s.val ∧
        ∀ t : Fin W.numEvents, e₀.val < t.val → t.val < b →
          ¬ (W.leftIdx t ≤ s.val ∧ s.val + 1 ≤ W.rightIdx t)) ∨
      (W.leftIdx e₀ = s.val ∧
        ∀ t : Fin W.numEvents, e₀.val < t.val → t.val < b →
          ¬ (W.leftIdx t + 1 ≤ s.val ∧ s.val ≤ W.rightIdx t)) := by
    rcases hno0 with hno_hi | hno_lo
    · left
      have hbad := hno_hi e₀ (by omega)
      exact ⟨by omega, fun t _ ht2 ↦ hno_hi t ht2⟩
    · right
      have hbad := hno_lo e₀ (by omega)
      exact ⟨by omega, fun t _ ht2 ↦ hno_lo t ht2⟩
  have hne := wire_ne_after_slot_exit W hb hpi hcase (u.val + 1) (by omega) (by omega)
  have hpu : W.permAt (u.val + 1) s = s := by
    conv_lhs => rw [← hs_eq]
    exact Equiv.apply_symm_apply _ _
  exact hne hpu

private lemma notMem_geomEdgeLine_inf_of_ne {n : ℕ} (W : WiringDiagram n)
    (L : List (WiringDart W))
    (haff : ∀ d ∈ L, ∃ i : Fin n, geomEdgeLine W d.1 = i.castSucc) :
    Fin.last n ∉ L.map (fun d ↦ geomEdgeLine W d.1) := by
  intro hm
  rw [List.mem_map] at hm
  obtain ⟨d, hd, hline⟩ := hm
  obtain ⟨i, hi⟩ := haff d hd
  exact (Fin.castSucc_lt_last i).ne (hi.symm.trans hline)

private lemma nodup_geomEdgeLine_rev {n : ℕ} (W : WiringDiagram n) (L : List (WiringDart W))
    (h : (L.map (fun d ↦ geomEdgeLine W d.1)).Nodup) :
    ((L.reverse.map (wiringRev W)).map (fun d ↦ geomEdgeLine W d.1)).Nodup := by
  rw [List.map_map]
  have hcomp : (fun d ↦ geomEdgeLine W d.1) ∘ wiringRev W = (fun d ↦ geomEdgeLine W d.1) := by
    funext d; rfl
  rw [hcomp, List.map_reverse]
  exact List.nodup_reverse.mpr h

private lemma geomEdgeLine_mem_permAt_le {n : ℕ} (W : WiringDiagram n)
    {j : Fin (n - 1)} {k₀ b : ℕ} (hb : b ≤ W.numEvents)
    (hno : ∀ u : Fin W.numEvents, k₀ ≤ u.val → u.val < b →
      ¬ (W.leftIdx u ≤ j.val ∧ j.val + 1 ≤ W.rightIdx u))
    {a₀ : ℕ} (ha₀ : k₀ ≤ a₀ + 1)
    {d : WiringDart W} (hd : d ∈ slotSlice W ⟨j.val, by omega⟩ a₀ b) :
    ∃ i : Fin n, geomEdgeLine W d.1 = i.castSucc ∧ (W.permAt k₀ i).val ≤ j.val := by
  obtain ⟨u, hu, ⟨hu1, hu2⟩, rfl⟩ := (mem_slotSlice_iff W).mp hd
  rw [slotOutDart_def, slotOutGeomEdge_of_mem W hu, geomEdgeLine_eventSeg]
  let i := (W.permAt (u.val + 1)).symm ⟨j.val, by omega⟩
  refine ⟨i, rfl, ?_⟩
  have hle : (W.permAt (u.val + 1) i).val ≤ (⟨j.val, by omega⟩ : Fin n).val := by
    dsimp only [i]; rw [Equiv.apply_symm_apply]
  have hpres := (permAt_le_preserved_of_no_cross W hb ⟨j.val, by omega⟩ hno i
    (k := u.val + 1) (by omega) (by omega)).mp hle
  exact hpres

private lemma geomEdgeLine_mem_permAt_gt {n : ℕ} (W : WiringDiagram n)
    {j : Fin (n - 1)} {k₀ b : ℕ} (hb : b ≤ W.numEvents)
    (hno : ∀ u : Fin W.numEvents, k₀ ≤ u.val → u.val < b →
      ¬ (W.leftIdx u ≤ j.val ∧ j.val + 1 ≤ W.rightIdx u))
    {a₀ : ℕ} (ha₀ : k₀ ≤ a₀ + 1)
    {d : WiringDart W} (hd : d ∈ slotSlice W ⟨j.val + 1, by omega⟩ a₀ b) :
    ∃ i : Fin n, geomEdgeLine W d.1 = i.castSucc ∧ j.val < (W.permAt k₀ i).val := by
  obtain ⟨u, hu, ⟨hu1, hu2⟩, rfl⟩ := (mem_slotSlice_iff W).mp hd
  rw [slotOutDart_def, slotOutGeomEdge_of_mem W hu, geomEdgeLine_eventSeg]
  let i := (W.permAt (u.val + 1)).symm ⟨j.val + 1, by omega⟩
  refine ⟨i, rfl, ?_⟩
  have hgt : j.val < (W.permAt (u.val + 1) i).val := by
    dsimp only [i]; rw [Equiv.apply_symm_apply]; dsimp only; omega
  by_contra! hle
  have hle' : (W.permAt k₀ i).val ≤ (⟨j.val, by omega⟩ : Fin n).val := hle
  have hpres := (permAt_le_preserved_of_no_cross W hb ⟨j.val, by omega⟩ hno i
    (k := u.val + 1) (by omega) (by omega)).mpr hle'
  change (W.permAt (u.val + 1) i).val ≤ j.val at hpres
  omega

private lemma nodup_map_geomEdgeLine_wiringFaceDarts {n : ℕ} (W : WiringDiagram n)
    (f : WiringFace W) :
    ((wiringFaceDarts W f).map (fun d ↦ geomEdgeLine W d.1)).Nodup := by
  cases f with
  | topFace =>
    let s : Fin n := ⟨n - 1, by have := W.two_le; omega⟩
    have hno0 : ∀ u : Fin W.numEvents, u.val < W.numEvents →
        ¬ (W.leftIdx u ≤ s.val ∧ s.val + 1 ≤ W.rightIdx u) := fun u _ h ↦ by
      have := W.rightIdx_lt u
      dsimp only [s] at h
      omega
    have hno : ∀ u : Fin W.numEvents, 0 < u.val → u.val < W.numEvents →
        ¬ (W.leftIdx u ≤ s.val ∧ s.val + 1 ≤ W.rightIdx u) := fun u _ hu ↦ hno0 u hu
    let L : List (WiringDart W) := (.initSeg s, true) :: slotSlice W s 0 W.numEvents
    have h1 : (L.map (fun d ↦ geomEdgeLine W d.1)).Nodup := by
      dsimp only [L]; rw [List.map_cons, geomEdgeLine_initSeg]
      exact List.nodup_cons.mpr ⟨notMem_geomEdgeLine_initSeg_slotSlice W le_rfl (Or.inl hno0),
        nodup_geomEdgeLine_slotSlice W le_rfl (Or.inl hno)⟩
    have hnot : Fin.last n ∉ L.map (fun d ↦ geomEdgeLine W d.1) :=
      notMem_geomEdgeLine_inf_of_ne W L fun d hd ↦ by
        rcases List.mem_cons.mp hd with rfl | hsl
        · exact ⟨s, rfl⟩
        · obtain ⟨u, hu, _, rfl⟩ := (mem_slotSlice_iff W).mp hsl
          rw [slotOutDart_def, slotOutGeomEdge_of_mem W hu]
          exact ⟨_, rfl⟩
    rw [wiringFaceDarts_topFace, List.map_append, List.map_singleton]
    refine List.nodup_append.mpr ⟨h1, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst heq
    have hinf : geomEdgeLine W (infWrapDart W).1 = Fin.last n := by rw [infWrapDart_def]; rfl
    rw [hinf] at hx
    exact False.elim (hnot hx)
  | bottomFace =>
    let s : Fin n := ⟨0, by have := W.two_le; omega⟩
    have hno0 : ∀ u : Fin W.numEvents, u.val < W.numEvents →
        ¬ (W.leftIdx u + 1 ≤ s.val ∧ s.val ≤ W.rightIdx u) := fun u _ h ↦ by
      dsimp only [s] at h
      omega
    have hno : ∀ u : Fin W.numEvents, 0 < u.val → u.val < W.numEvents →
        ¬ (W.leftIdx u + 1 ≤ s.val ∧ s.val ≤ W.rightIdx u) := fun u _ hu ↦ hno0 u hu
    let L0 : List (WiringDart W) := (.initSeg s, true) :: slotSlice W s 0 W.numEvents
    have h1 : (L0.map (fun d ↦ geomEdgeLine W d.1)).Nodup := by
      dsimp only [L0]; rw [List.map_cons, geomEdgeLine_initSeg]
      exact List.nodup_cons.mpr ⟨notMem_geomEdgeLine_initSeg_slotSlice W le_rfl (Or.inr hno0),
        nodup_geomEdgeLine_slotSlice W le_rfl (Or.inr hno)⟩
    let L : List (WiringDart W) := L0.reverse.map (wiringRev W)
    have hnot : Fin.last n ∉ L.map (fun d ↦ geomEdgeLine W d.1) :=
      notMem_geomEdgeLine_inf_of_ne W L fun d hd ↦ by
        rw [mem_revMap_wiringRev_iff] at hd
        rcases List.mem_cons.mp hd with heq | hsl
        · have hf : d.1 = .initSeg s := by
            have := congrArg Prod.fst heq
            rw [wiringRev_apply] at this
            exact this
          rw [hf, geomEdgeLine_initSeg]
          exact ⟨s, rfl⟩
        · obtain ⟨u, hu, _, heq⟩ := (mem_slotSlice_iff W).mp hsl
          have hs_eq := slotOutGeomEdge_of_mem W hu
          have hd1 : d.1 = slotOutGeomEdge W s u := by
            have := congrArg Prod.fst heq
            rw [wiringRev_apply, slotOutDart_def] at this
            exact this.symm
          rw [hd1, hs_eq, geomEdgeLine_eventSeg]
          exact ⟨_, rfl⟩
    rw [wiringFaceDarts_bottomFace, List.map_append, List.map_singleton]
    refine List.nodup_append.mpr
      ⟨nodup_geomEdgeLine_rev W _ h1, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst heq
    have hinf : geomEdgeLine W (infWrapDart W).1 = Fin.last n := by rw [infWrapDart_def]; rfl
    rw [hinf] at hx
    exact False.elim (hnot hx)
  | leftGap j =>
    let c₀ := firstCloseEvent W j
    let sL : Fin n := ⟨j.val, by omega⟩
    let sR : Fin n := ⟨j.val + 1, by omega⟩
    have hno : ∀ u : Fin W.numEvents, u.val < c₀.val →
        ¬ (W.leftIdx u ≤ j.val ∧ j.val + 1 ≤ W.rightIdx u) := fun u hu hmem ↦ by
      have hmem_gap : u ∈ gapCloseEvents W j := (mem_gapCloseEvents_iff W j).mpr hmem
      have hle := firstCloseEvent_le_of_mem W j hmem_gap
      change c₀.val ≤ u.val at hle
      omega
    have hnoL0 : ∀ u : Fin W.numEvents, u.val < c₀.val →
        ¬ (W.leftIdx u ≤ sL.val ∧ sL.val + 1 ≤ W.rightIdx u) := hno
    have hnoR0 : ∀ u : Fin W.numEvents, u.val < c₀.val →
        ¬ (W.leftIdx u + 1 ≤ sR.val ∧ sR.val ≤ W.rightIdx u) := fun u hu h ↦
      hno u hu ⟨by dsimp [sR] at h; omega, by dsimp [sR] at h; omega⟩
    let bot : List (WiringDart W) := (.initSeg sL, true) :: slotSlice W sL 0 c₀.val
    let top : List (WiringDart W) :=
      ((.initSeg sR, true) :: slotSlice W sR 0 c₀.val).reverse.map (wiringRev W)
    have hbot_nd : (bot.map (fun d ↦ geomEdgeLine W d.1)).Nodup := by
      dsimp only [bot]; rw [List.map_cons, geomEdgeLine_initSeg]
      exact List.nodup_cons.mpr
        ⟨notMem_geomEdgeLine_initSeg_slotSlice W c₀.isLt.le (Or.inl hnoL0),
          nodup_geomEdgeLine_slotSlice W c₀.isLt.le (Or.inl fun u _ hu ↦ hnoL0 u hu)⟩
    have htop_nd : (top.map (fun d ↦ geomEdgeLine W d.1)).Nodup := by
      refine nodup_geomEdgeLine_rev W _ ?_
      rw [List.map_cons, geomEdgeLine_initSeg]
      exact List.nodup_cons.mpr
        ⟨notMem_geomEdgeLine_initSeg_slotSlice W c₀.isLt.le (Or.inr hnoR0),
          nodup_geomEdgeLine_slotSlice W c₀.isLt.le (Or.inr fun u _ hu ↦ hnoR0 u hu)⟩
    have hbot_le : ∀ x ∈ bot.map (fun d ↦ geomEdgeLine W d.1),
        ∃ i : Fin n, x = i.castSucc ∧ i.val ≤ j.val := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      rcases List.mem_cons.mp hd with rfl | hsl
      · exact ⟨sL, rfl, le_rfl⟩
      · simpa using geomEdgeLine_mem_permAt_le W c₀.isLt.le (fun u _ hu ↦ hno u hu)
          (Nat.zero_le _) hsl
    have htop_gt : ∀ x ∈ top.map (fun d ↦ geomEdgeLine W d.1),
        ∃ i : Fin n, x = i.castSucc ∧ j.val < i.val := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      rw [mem_revMap_wiringRev_iff] at hd
      rcases List.mem_cons.mp hd with heq | hsl
      · have hf : d.1 = .initSeg sR := by
          have := congrArg Prod.fst heq
          rw [wiringRev_apply] at this
          exact this
        rw [hf, geomEdgeLine_initSeg]
        exact ⟨sR, rfl, by dsimp [sR]; omega⟩
      · obtain ⟨i, hi1, hi2⟩ := geomEdgeLine_mem_permAt_gt W c₀.isLt.le (fun u _ hu ↦ hno u hu)
          (Nat.zero_le _) hsl
        refine ⟨i, ?_, by simpa using hi2⟩
        change geomEdgeLine W (wiringRev W d).1 = i.castSucc
        exact hi1
    have hbt_nd : ((bot ++ top).map (fun d ↦ geomEdgeLine W d.1)).Nodup := by
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨hbot_nd, htop_nd, fun x hx1 y hy2 heq ↦ ?_⟩
      subst heq
      obtain ⟨i₁, hi₁, hi₁_le⟩ := hbot_le x hx1
      obtain ⟨i₂, hi₂, hi₂_gt⟩ := htop_gt x hy2
      have := Fin.castSucc_injective n (hi₁.symm.trans hi₂)
      subst this
      omega
    have hnot : Fin.last n ∉ (bot ++ top).map (fun d ↦ geomEdgeLine W d.1) :=
      notMem_geomEdgeLine_inf_of_ne W (bot ++ top) fun d hd ↦ by
        rcases List.mem_append.mp hd with hb | ht
        · obtain ⟨i, hi, _⟩ := hbot_le _ (List.mem_map_of_mem hb)
          exact ⟨i, hi⟩
        · obtain ⟨i, hi, _⟩ := htop_gt _ (List.mem_map_of_mem ht)
          exact ⟨i, hi⟩
    rw [wiringFaceDarts_leftGap]
    dsimp only
    split_ifs with hsl
    · rw [List.append_nil]
      exact hbt_nd
    · rw [List.map_append, List.map_singleton]
      refine List.nodup_append.mpr ⟨hbt_nd, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
      rw [List.mem_singleton] at hy; subst hy; subst heq
      exact False.elim (hnot hx)
  | rightGap j =>
    let cL := lastCloseEvent W j
    let sL : Fin n := ⟨j.val, by omega⟩
    let sR : Fin n := ⟨j.val + 1, by omega⟩
    have hno : ∀ u : Fin W.numEvents, cL.val < u.val → u.val < W.numEvents →
        ¬ (W.leftIdx u ≤ j.val ∧ j.val + 1 ≤ W.rightIdx u) := fun u hu _ hmem ↦ by
      have hmem_gap : u ∈ gapCloseEvents W j := (mem_gapCloseEvents_iff W j).mpr hmem
      have hle := le_lastCloseEvent_of_mem W j hmem_gap
      change u.val ≤ cL.val at hle
      omega
    have hnoL : ∀ u : Fin W.numEvents, cL.val < u.val → u.val < W.numEvents →
        ¬ (W.leftIdx u ≤ sL.val ∧ sL.val + 1 ≤ W.rightIdx u) := hno
    have hnoR : ∀ u : Fin W.numEvents, cL.val < u.val → u.val < W.numEvents →
        ¬ (W.leftIdx u + 1 ≤ sR.val ∧ sR.val ≤ W.rightIdx u) := fun u hu1 hu2 h ↦
      hno u hu1 hu2 ⟨by dsimp [sR] at h; omega, by dsimp [sR] at h; omega⟩
    let bot : List (WiringDart W) := slotSlice W sL cL.val W.numEvents
    let top : List (WiringDart W) :=
      (slotSlice W sR cL.val W.numEvents).reverse.map (wiringRev W)
    have hbot_nd : (bot.map (fun d ↦ geomEdgeLine W d.1)).Nodup :=
      nodup_geomEdgeLine_slotSlice W le_rfl (Or.inl hnoL)
    have htop_nd : (top.map (fun d ↦ geomEdgeLine W d.1)).Nodup :=
      nodup_geomEdgeLine_rev W _ (nodup_geomEdgeLine_slotSlice W le_rfl (Or.inr hnoR))
    have hno' : ∀ u : Fin W.numEvents, cL.val + 1 ≤ u.val → u.val < W.numEvents →
        ¬ (W.leftIdx u ≤ j.val ∧ j.val + 1 ≤ W.rightIdx u) := fun u hu1 hu2 ↦ hno u (by omega) hu2
    have hbot_le : ∀ x ∈ bot.map (fun d ↦ geomEdgeLine W d.1),
        ∃ i : Fin n, x = i.castSucc ∧ (W.permAt (cL.val + 1) i).val ≤ j.val := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      exact geomEdgeLine_mem_permAt_le W le_rfl hno' le_rfl hd
    have htop_gt : ∀ x ∈ top.map (fun d ↦ geomEdgeLine W d.1),
        ∃ i : Fin n, x = i.castSucc ∧ j.val < (W.permAt (cL.val + 1) i).val := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      rw [mem_revMap_wiringRev_iff] at hd
      obtain ⟨i, hi1, hi2⟩ := geomEdgeLine_mem_permAt_gt W le_rfl hno' le_rfl hd
      refine ⟨i, ?_, hi2⟩
      change geomEdgeLine W (wiringRev W d).1 = i.castSucc
      exact hi1
    have hbt_nd : ((bot ++ top).map (fun d ↦ geomEdgeLine W d.1)).Nodup := by
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨hbot_nd, htop_nd, fun x hx1 y hy2 heq ↦ ?_⟩
      subst heq
      obtain ⟨i₁, hi₁, hi₁_le⟩ := hbot_le x hx1
      obtain ⟨i₂, hi₂, hi₂_gt⟩ := htop_gt x hy2
      have := Fin.castSucc_injective n (hi₁.symm.trans hi₂)
      subst this
      omega
    have hnot : Fin.last n ∉ bot.map (fun d ↦ geomEdgeLine W d.1) :=
      notMem_geomEdgeLine_inf_of_ne W bot fun d hd ↦ by
        obtain ⟨i, hi, _⟩ := hbot_le _ (List.mem_map_of_mem hd)
        exact ⟨i, hi⟩
    rw [wiringFaceDarts_rightGap]
    dsimp only
    split_ifs with hsl
    · rw [List.append_nil]
      exact hbt_nd
    · let bridge : List (WiringDart W) :=
        [(WiringGeomEdge.infSeg (slopeIndex W (W.slope ((W.permAt W.numEvents).symm sR))), false)]
      have hbb_nd : ((bot ++ bridge).map (fun d ↦ geomEdgeLine W d.1)).Nodup := by
        dsimp only [bridge]
        rw [List.map_append, List.map_singleton]
        refine List.nodup_append.mpr ⟨hbot_nd, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
        rw [List.mem_singleton] at hy; subst hy; subst heq
        exact False.elim (hnot hx)
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨hbb_nd, htop_nd, fun x hx y hy heq ↦ ?_⟩
      subst heq
      obtain ⟨i₂, hi₂, hi₂_gt⟩ := htop_gt x hy
      rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hx
      rcases hx with hbx | hinf
      · obtain ⟨i₁, hi₁, hi₁_le⟩ := hbot_le x hbx
        have := Fin.castSucc_injective n (hi₁.symm.trans hi₂)
        subst this
        omega
      · exact (Fin.castSucc_lt_last i₂).ne (hi₂.symm.trans hinf)
  | innerGap j k =>
    let h1 : k.val < (gapCloseEvents W j).length := by omega
    let h2 : k.val + 1 < (gapCloseEvents W j).length := by omega
    let c₁ := (gapCloseEvents W j)[k.val]'h1
    let c₂ := (gapCloseEvents W j)[k.val + 1]'h2
    let sL : Fin n := ⟨j.val, by omega⟩
    let sR : Fin n := ⟨j.val + 1, by omega⟩
    have hno : ∀ u : Fin W.numEvents, c₁.val < u.val → u.val < c₂.val →
        ¬ (W.leftIdx u ≤ j.val ∧ j.val + 1 ≤ W.rightIdx u) := fun u hu1 hu2 hmem ↦ by
      have hmem_gap : u ∈ gapCloseEvents W j := (mem_gapCloseEvents_iff W j).mpr hmem
      obtain ⟨m, hm, hmu⟩ := List.mem_iff_getElem.mp hmem_gap
      have hp := List.pairwise_iff_getElem.mp (pairwise_gapCloseEvents W j)
      by_cases hmk : m ≤ k.val
      · have hle : (gapCloseEvents W j)[m].val ≤ c₁.val := by
          rcases eq_or_lt_of_le hmk with rfl | hlt
          · exact le_rfl
          · exact (hp m k.val hm h1 hlt).le
        rw [hmu] at hle; omega
      · have hk1 : k.val + 1 ≤ m := by omega
        have hle : c₂.val ≤ (gapCloseEvents W j)[m].val := by
          rcases eq_or_lt_of_le hk1 with rfl | hlt
          · exact le_rfl
          · exact (hp (k.val + 1) m h2 hm hlt).le
        rw [hmu] at hle; omega
    have hnoL : ∀ u : Fin W.numEvents, c₁.val < u.val → u.val < c₂.val →
        ¬ (W.leftIdx u ≤ sL.val ∧ sL.val + 1 ≤ W.rightIdx u) := hno
    have hnoR : ∀ u : Fin W.numEvents, c₁.val < u.val → u.val < c₂.val →
        ¬ (W.leftIdx u + 1 ≤ sR.val ∧ sR.val ≤ W.rightIdx u) := fun u hu1 hu2 h ↦
      hno u hu1 hu2 ⟨by dsimp [sR] at h; omega, by dsimp [sR] at h; omega⟩
    let bot : List (WiringDart W) := slotSlice W sL c₁.val c₂.val
    let top : List (WiringDart W) :=
      (slotSlice W sR c₁.val c₂.val).reverse.map (wiringRev W)
    have hbot_nd : (bot.map (fun d ↦ geomEdgeLine W d.1)).Nodup :=
      nodup_geomEdgeLine_slotSlice W c₂.isLt.le (Or.inl hnoL)
    have htop_nd : (top.map (fun d ↦ geomEdgeLine W d.1)).Nodup :=
      nodup_geomEdgeLine_rev W _ (nodup_geomEdgeLine_slotSlice W c₂.isLt.le (Or.inr hnoR))
    have hno' : ∀ u : Fin W.numEvents, c₁.val + 1 ≤ u.val → u.val < c₂.val →
        ¬ (W.leftIdx u ≤ j.val ∧ j.val + 1 ≤ W.rightIdx u) := fun u hu1 hu2 ↦ hno u (by omega) hu2
    rw [wiringFaceDarts_innerGap]
    dsimp only
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hbot_nd, htop_nd, fun x hx1 y hy2 heq ↦ ?_⟩
    subst heq
    rw [List.mem_map] at hx1 hy2
    obtain ⟨d₁, hd₁, hline₁⟩ := hx1
    obtain ⟨d₂, hd₂, hline₂⟩ := hy2
    rw [mem_revMap_wiringRev_iff] at hd₂
    obtain ⟨i₁, hi₁, hi₁_le⟩ := geomEdgeLine_mem_permAt_le W c₂.isLt.le hno' le_rfl hd₁
    obtain ⟨i₂, hi₂, hi₂_gt⟩ := geomEdgeLine_mem_permAt_gt W c₂.isLt.le hno' le_rfl hd₂
    have hi₂' : geomEdgeLine W d₂.1 = i₂.castSucc := by
      change geomEdgeLine W (wiringRev W d₂).1 = i₂.castSucc
      exact hi₂
    have := Fin.castSucc_injective n ((hline₁.symm.trans hi₁).symm.trans (hline₂.symm.trans hi₂'))
    subst this
    omega

/-- Along every face `f` of `wiringSurfaceModel W`, all boundary darts carry pairwise distinct
ambient pseudoline indices `geomEdgeLine W`. -/
theorem face_geomEdgeLine_inj {n : ℕ} (W : WiringDiagram n) (f : (wiringSurfaceModel W).Face)
    {i₁ i₂ : Fin ((wiringSurfaceModel W).sides f)}
    (h : geomEdgeLine W ((wiringSurfaceModel W).side f i₁).1 =
      geomEdgeLine W ((wiringSurfaceModel W).side f i₂).1) :
    i₁ = i₂ := by
  have hnd := nodup_map_geomEdgeLine_wiringFaceDarts W f
  have hget :
      ((wiringFaceDarts W f).map (fun d ↦ geomEdgeLine W d.1))[i₁.val]'(by
          rw [List.length_map]; exact i₁.isLt) =
        ((wiringFaceDarts W f).map (fun d ↦ geomEdgeLine W d.1))[i₂.val]'(by
          rw [List.length_map]; exact i₂.isLt) := by
    simp only [List.getElem_map]
    exact h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget)

/-- At every corner `c` of `wiringSurfaceModel W`, the incoming and outgoing boundary darts lie on
distinct pseudolines (`geomEdgeLine W`). -/
theorem corner_geomEdgeLine_ne {n : ℕ} (W : WiringDiagram n)
    (c : (wiringSurfaceModel W).Corner) :
    geomEdgeLine W ((wiringSurfaceModel W).incoming c).1 ≠
      geomEdgeLine W ((wiringSurfaceModel W).outgoing c).1 := by
  intro heq
  rw [(wiringSurfaceModel W).incoming_def c, (wiringSurfaceModel W).outgoing_def c] at heq
  have hrot := face_geomEdgeLine_inj W c.1 heq
  have h3 := three_le_wiringFaceDarts_length W c.1
  have hval := congrArg Fin.val
    (Equiv.symm_apply_eq (finRotate ((wiringSurfaceModel W).sides c.1)) |>.mp hrot)
  have hlen : (wiringSurfaceModel W).sides c.1 = (wiringFaceDarts W c.1).length := rfl
  rw [Fin.coe_finRotate_eq_ite] at hval
  split_ifs at hval <;> omega

end SlotExitAndFaceLineInjectivity

section TriangleVertices

/-- Every triangular face (`sides f = 3`) of `wiringSurfaceModel W` has three pairwise distinct
boundary vertices. -/
theorem triangle_vertices_pairwise_ne {n : ℕ} (W : WiringDiagram n)
    {f : (wiringSurfaceModel W).Face} (hf : (wiringSurfaceModel W).sides f = 3)
    {i₁ i₂ : Fin ((wiringSurfaceModel W).sides f)} (hne : i₁ ≠ i₂) :
    (wiringSurfaceModel W).cornerVertex ⟨f, i₁⟩ ≠
      (wiringSurfaceModel W).cornerVertex ⟨f, i₂⟩ := by
  let S := wiringSurfaceModel W
  have hf' : S.sides f = 3 := hf
  let j₁ : Fin 3 := ⟨i₁.val, by omega⟩
  let j₂ : Fin 3 := ⟨i₂.val, by omega⟩
  have hjne : j₁ ≠ j₂ := by
    intro h
    apply hne
    apply Fin.ext
    simpa [j₁, j₂] using congrArg Fin.val h
  have hstep_aux : ∀ a b : Fin 3, a ≠ b → finRotate 3 a = b ∨ finRotate 3 b = a := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hstep := hstep_aux j₁ j₂ hjne
  have hnext_eq : ∀ {a b : Fin (S.sides f)},
      finRotate 3 ⟨a.val, by have := a.isLt; omega⟩ =
        ⟨b.val, by have := b.isLt; omega⟩ →
      S.cornerVertex ⟨f, a⟩ ≠ S.cornerVertex ⟨f, b⟩ := by
    intro a b hab heqv
    have ha := a.isLt
    have hb := b.isLt
    have : NeZero (S.sides f) := ⟨by omega⟩
    have hrot : finRotate (S.sides f) a = b := by
      apply Fin.ext
      have hval := congrArg Fin.val hab
      rw [Fin.coe_finRotate_eq_ite] at hval
      rw [Fin.coe_finRotate_eq_ite]
      dsimp only at hval
      split_ifs at hval ⊢ <;> omega
    have hns := wiringSrc_ne_wiringTgt W (S.outgoing ⟨f, a⟩)
    apply hns
    change S.graph.src (S.outgoing ⟨f, a⟩) = S.graph.tgt (S.outgoing ⟨f, a⟩)
    rw [S.src_outgoing ⟨f, a⟩, S.tgt_outgoing ⟨f, a⟩, S.nextCorner_def ⟨f, a⟩]
    dsimp only
    rw [hrot, heqv]
  rcases hstep with h12 | h21
  · exact hnext_eq h12
  · exact (hnext_eq h21).symm

end TriangleVertices

end PaperLib.LineArrangement

end
