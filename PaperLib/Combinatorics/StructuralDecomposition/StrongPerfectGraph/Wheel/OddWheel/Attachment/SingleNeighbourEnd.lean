/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.PathConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.CompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.NoBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.SeparatedArcs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.TrackPairs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar

/-!
# One end of the path has one neighbour on the hole

In the setting of the attachment theorem for odd wheels, at least one of the two ends `f₁` and `f_k`
of the attaching path has only one neighbour on the hole. The proof uses two disjoint tracks of the
hole and the result that no clean path joins them.

## Main results

* `single_neighbour_end_of_odd_wheel`: one end has one neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-- Every `Y`-complete edge on `C` has one endpoint in `Z₁` and the other in `Z₂` when `{f₁, fk}`
covers all `Y`-complete vertices and `Z₁, Z₂` have opposite wheel parity. -/
private theorem orient_yComplete_edge {G : SimpleGraph V} {C : List V} {Y Z₁ Z₂ : Set V}
    {f₁ fk : V} {π : V → ℕ}
    (hZ₁C : ∀ z ∈ Z₁, z ∈ C) (hZ₂C : ∀ z ∈ Z₂, z ∈ C)
    (hZ₁ne : Z₁.Nonempty) (hZ₂ne : Z₂.Nonempty)
    (hπ2 : ∀ v, π v < 2)
    (hstep : ∀ z w : V, z ∈ C → w ∈ C → G.Adj z w → (π z ≠ π w ↔ EdgeComplete G Y z w))
    (hπcross : ∀ u ∈ Z₁, ∀ v ∈ Z₂, π u ≠ π v)
    (hall : ∀ w : V, VertexComplete G w Y → ∃ z ∈ ([f₁, fk] : List V), G.Adj w z)
    (hZ₁def : ∀ w, w ∈ Z₁ ↔ w ∈ C ∧ G.Adj f₁ w) (hZ₂def : ∀ w, w ∈ Z₂ ↔ w ∈ C ∧ G.Adj fk w)
    {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hE : EdgeComplete G Y u v) :
    ∃ a b : V, a ∈ Z₁ ∧ b ∈ Z₂ ∧ EdgeComplete G Y a b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  have hclass : ∀ w ∈ C, VertexComplete G w Y → w ∈ Z₁ ∨ w ∈ Z₂ := fun w hwC hwY => by
    obtain ⟨z, hz, hwz⟩ := hall w hwY
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    exact hz.elim (fun h => Or.inl ((hZ₁def w).mpr ⟨hwC, h ▸ hwz.symm⟩))
      (fun h => Or.inr ((hZ₂def w).mpr ⟨hwC, h ▸ hwz.symm⟩))
  have hnoSame : ∀ {a b : V}, ((a ∈ Z₁ ∧ b ∈ Z₁) ∨ (a ∈ Z₂ ∧ b ∈ Z₂)) →
      ¬ EdgeComplete G Y a b := by
    rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩) hE'
    · obtain ⟨w, hw⟩ := hZ₂ne
      have := (hstep a b (hZ₁C a ha) (hZ₁C b hb) hE'.1).mpr hE'
      have := hπcross a ha w hw; have := hπcross b hb w hw
      have := hπ2 a; have := hπ2 b; have := hπ2 w; omega
    · obtain ⟨w, hw⟩ := hZ₁ne
      have := (hstep a b (hZ₂C a ha) (hZ₂C b hb) hE'.1).mpr hE'
      have := hπcross w hw a ha; have := hπcross w hw b hb
      have := hπ2 a; have := hπ2 b; have := hπ2 w; omega
  rcases hclass u huC hE.2.1 with hu₁ | hu₂ <;> rcases hclass v hvC hE.2.2 with hv₁ | hv₂
  · exact absurd hE (hnoSame (Or.inl ⟨hu₁, hv₁⟩))
  · exact ⟨u, v, hu₁, hv₂, hE, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨v, u, hv₁, hu₂, edgeComplete_symm hE, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd hE (hnoSame (Or.inr ⟨hu₂, hv₂⟩))

/-- Attachment and `Y`-completeness facts for a single oriented `Y`-complete edge `[a, b]` with
`a ∈ Z₁` and `b ∈ Z₂`. -/
private theorem yEdge_track_facts {G : SimpleGraph V} {C S : List V} {Y Z₁ Z₂ : Set V}
    {f₁ fk a b : V}
    (hZ₁C : ∀ z ∈ Z₁, z ∈ C) (hZ₂C : ∀ z ∈ Z₂, z ∈ C)
    (hZdisj : ∀ z : V, z ∈ Z₁ → z ∈ Z₂ → False)
    (hSnotC : ∀ z ∈ S, z ∉ C) (hCY : ∀ z ∈ C, z ∉ Y)
    (hSC : ∀ z ∈ S, ∀ u ∈ C, G.Adj z u ↔ (z = f₁ ∧ u ∈ Z₁) ∨ (z = fk ∧ u ∈ Z₂))
    (ha : a ∈ Z₁) (hb : b ∈ Z₂) (hE : EdgeComplete G Y a b) :
    (∀ x ∈ S, x ∉ ([a, b] : List V)) ∧
      (∀ x ∈ S, ∀ y ∈ ([a, b] : List V), G.Adj x y ↔ (x = f₁ ∧ y = a) ∨ (x = fk ∧ y = b)) ∧
      (∀ x ∈ ([a, b] : List V), x ∉ Y) ∧
      {x : V | x ∈ ([a, b] : List V) ∧ VertexComplete G x Y} = {a, b} := by
  have hab : a ≠ b := fun he => hZdisj a ha (he ▸ hb)
  refine ⟨fun x hxS hxQ => ?_, fun x hx y hy => ?_, fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxQ
    rcases hxQ with rfl | rfl
    · exact hSnotC x hxS (hZ₁C x ha)
    · exact hSnotC x hxS (hZ₂C x hb)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · rw [hSC x hx y (hZ₁C y ha)]
      exact ⟨fun h => h.elim (fun ⟨hxf, _⟩ => Or.inl ⟨hxf, rfl⟩)
          (fun ⟨_, h₂⟩ => absurd h₂ (hZdisj y ha)),
        fun h => h.elim (fun ⟨hxf, _⟩ => Or.inl ⟨hxf, ha⟩) (fun ⟨_, he⟩ => absurd he hab)⟩
    · rw [hSC x hx y (hZ₂C y hb)]
      exact ⟨fun h => h.elim (fun ⟨_, h₁⟩ => absurd h₁ (fun h₁ => hZdisj y h₁ hb))
          (fun ⟨hxf, _⟩ => Or.inr ⟨hxf, rfl⟩),
        fun h => h.elim (fun ⟨_, he⟩ => absurd he.symm hab) (fun ⟨hxf, _⟩ => Or.inr ⟨hxf, hb⟩)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hCY x (hZ₁C x ha)
    · exact hCY x (hZ₂C x hb)
  · ext x
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨And.left, fun hx => hx.elim (fun h => ⟨Or.inl h, h ▸ hE.2.1⟩)
      (fun h => ⟨Or.inr h, h ▸ hE.2.2⟩)⟩

/-- When `S` has length two, `{f₁, fk}` covers every `Y`-complete vertex, and `C` has fewer than
four `Y`-complete edges, the two `Y`-complete edges form same-side tracks, giving a contradiction.
-/
private theorem false_of_short_attaching_path_two_yEdges [Finite V] {G : SimpleGraph V}
    (hF6 : InF6 G) {C S : List V} {Y Z₁ Z₂ : Set V} {f₁ fk : V} {π : V → ℕ}
    (hw : IsWheel G C Y)
    (hZ₁C : ∀ z ∈ Z₁, z ∈ C) (hZ₂C : ∀ z ∈ Z₂, z ∈ C)
    (hZdisj : ∀ z : V, z ∈ Z₁ → z ∈ Z₂ → False)
    (hZ₁ne : Z₁.Nonempty) (hZ₂ne : Z₂.Nonempty)
    (hZ₁def : ∀ w, w ∈ Z₁ ↔ w ∈ C ∧ G.Adj f₁ w) (hZ₂def : ∀ w, w ∈ Z₂ ↔ w ∈ C ∧ G.Adj fk w)
    (hS : IsPathFrom G S f₁ fk) (hS2 : 2 ≤ S.length) (hSshort : S.length = 2)
    (hSnotC : ∀ z ∈ S, z ∉ C) (hSnotY : ∀ z ∈ S, z ∉ Y)
    (hSnc : ∀ z ∈ S, ¬ VertexComplete G z Y)
    (hSC : ∀ z ∈ S, ∀ u ∈ C, G.Adj z u ↔ (z = f₁ ∧ u ∈ Z₁) ∨ (z = fk ∧ u ∈ Z₂))
    (hπ2 : ∀ v, π v < 2)
    (hstep : ∀ z w : V, z ∈ C → w ∈ C → G.Adj z w → (π z ≠ π w ↔ EdgeComplete G Y z w))
    (hπcross : ∀ u ∈ Z₁, ∀ v ∈ Z₂, π u ≠ π v)
    (hcompleteCross : ∀ z ∈ Z₁, ∀ w ∈ Z₂, G.Adj z w → VertexComplete G z Y ∧ VertexComplete G w Y)
    (hall : ∀ w : V, VertexComplete G w Y → ∃ z ∈ ([f₁, fk] : List V), G.Adj w z)
    (hfour : ¬ 4 ≤ (listCompleteEdges G Y C).ncard) : False := by
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hF6
  have hC := hw.isHoleList
  have hYanti := hw.anticonnected
  have hCY := hw.notMem
  have horient : ∀ {u v : V}, u ∈ C → v ∈ C → EdgeComplete G Y u v → _ := fun huC hvC hE =>
    orient_yComplete_edge hZ₁C hZ₂C hZ₁ne hZ₂ne hπ2 hstep hπcross hall hZ₁def hZ₂def huC hvC hE
  have htf : ∀ {a b : V}, a ∈ Z₁ → b ∈ Z₂ → EdgeComplete G Y a b → _ := fun ha hb hE =>
    yEdge_track_facts hZ₁C hZ₂C hZdisj hSnotC hCY hSC ha hb hE
  obtain ⟨a, b, c, d, haC, hbC, hcC, hdC, hab, hcd, hac, had, hbc, hbd⟩ := hw.exists_edges
  obtain ⟨q₁, q₂, hq₁, hq₂, hqE, hqo⟩ := horient haC hbC hab
  obtain ⟨r₁, r₂, hr₁, hr₂, hrE, hro⟩ := horient hcC hdC hcd
  have hq₁r₁ : q₁ ≠ r₁ := by
    rcases hqo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq₁r₂ : q₁ ≠ r₂ := by
    rcases hqo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq₂r₁ : q₂ ≠ r₁ := by
    rcases hqo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq₂r₂ : q₂ ≠ r₂ := by
    rcases hqo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hEdgesNe : s(q₁, q₂) ≠ s(r₁, r₂) := fun he => by
    rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hq₁r₁ h1
    · exact hq₁r₂ h1
  have hpairSub : ({s(q₁, q₂), s(r₁, r₂)} : Set (Sym2 V)) ⊆ listCompleteEdges G Y C := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨q₁, hZ₁C q₁ hq₁, q₂, hZ₂C q₂ hq₂, rfl, hqE⟩
    · exact ⟨r₁, hZ₁C r₁ hr₁, r₂, hZ₂C r₂ hr₂, rfl, hrE⟩
  have htwoEq : (listCompleteEdges G Y C).ncard = 2 := by
    have htwo : 2 ≤ (listCompleteEdges G Y C).ncard := by
      have hle := Set.ncard_le_ncard hpairSub (Set.toFinite _)
      rwa [Set.ncard_pair hEdgesNe] at hle
    obtain ⟨m, hm⟩ := even_ncard_yEdges_of_wheel hBerge hw
    have hm' : (listCompleteEdges G Y C).ncard = m + m := hm
    omega
  have hpairEq : ({s(q₁, q₂), s(r₁, r₂)} : Set (Sym2 V)) = listCompleteEdges G Y C :=
    Set.eq_of_subset_of_ncard_le hpairSub (by rw [htwoEq, Set.ncard_pair hEdgesNe])
  have hnoCross : ∀ u ∈ Z₁, ∀ v ∈ Z₂,
      s(u, v) ≠ s(q₁, q₂) → s(u, v) ≠ s(r₁, r₂) → ¬ G.Adj u v := fun u hu v hv hneQ hneR huv => by
    have hE := hcompleteCross u hu v hv huv
    have hm : s(u, v) ∈ ({s(q₁, q₂), s(r₁, r₂)} : Set (Sym2 V)) := by
      rw [hpairEq]; exact ⟨u, hZ₁C u hu, v, hZ₂C v hv, rfl, huv, hE.1, hE.2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact hm.elim hneQ hneR
  have hn12 : ¬ G.Adj q₁ r₂ := hnoCross q₁ hq₁ r₂ hr₂
    (fun he => (Sym2.eq_iff.mp he).elim
      (fun ⟨_, h2⟩ => hq₂r₂ h2.symm) (fun ⟨h1, _⟩ => hqE.1.ne h1))
    (fun he => (Sym2.eq_iff.mp he).elim (fun ⟨h1, _⟩ => hq₁r₁ h1) (fun ⟨h1, _⟩ => hq₁r₂ h1))
  have hn21 : ¬ G.Adj q₂ r₁ := fun ha => hnoCross r₁ hr₁ q₂ hq₂
    (fun he => (Sym2.eq_iff.mp he).elim
      (fun ⟨h1, _⟩ => hq₁r₁ h1.symm) (fun ⟨h1, _⟩ => hq₂r₁ h1.symm))
    (fun he => (Sym2.eq_iff.mp he).elim (fun ⟨_, h2⟩ => hq₂r₂ h2) (fun ⟨h1, _⟩ => hrE.1.ne h1))
    ha.symm
  obtain ⟨hQS, hQatt, hQY, hQpair⟩ := htf hq₁ hq₂ hqE
  obtain ⟨hRS, hRatt, hRY, hRpair⟩ := htf hr₁ hr₂ hrE
  have hQRd : ∀ x ∈ ([q₁, q₂] : List V), x ∉ ([r₁, r₂] : List V) := fun x hx hxR => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hxR
    rcases hx with hx1 | hx2 <;> rcases hxR with hr1 | hr2
    · exact hq₁r₁ (hx1.symm.trans hr1)
    · exact hq₁r₂ (hx1.symm.trans hr2)
    · exact hq₂r₁ (hx2.symm.trans hr1)
    · exact hq₂r₂ (hx2.symm.trans hr2)
  have hQRss : ∀ x ∈ ([q₁, q₂] : List V), ∀ y ∈ ([r₁, r₂] : List V),
      G.Adj x y ↔ (x = q₁ ∧ y = r₁ ∧ G.Adj q₁ r₁) ∨ (x = q₂ ∧ y = r₂ ∧ G.Adj q₂ r₂) := by
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp [hqE.1.ne, hrE.1.ne]
    · simp [hqE.1.ne, hrE.1.ne.symm, hn12]
    · simp [hqE.1.ne.symm, hrE.1.ne, hn21]
    · simp [hqE.1.ne.symm, hrE.1.ne.symm]
  exact same_side_tracks_false hF6 hYanti hS hS2 ⟨isPathList_pair hqE.1, rfl, rfl⟩ (by simp)
    ⟨isPathList_pair hrE.1, rfl, rfl⟩ (by simp) hQS hRS hQRd hQatt hRatt hQRss
    hSnotY hQY hRY hSnc hQpair hqE.1 hRpair hrE.1
    (by rw [hSshort]; exact ⟨2, rfl⟩) (by rw [hSshort]; exact ⟨2, rfl⟩)
    (fun _ _ _ h11 h22 => no_square_on_long_hole hC hw.six_le_length
      (hZ₁C q₁ hq₁) (hZ₂C q₂ hq₂) (hZ₁C r₁ hr₁) (hZ₂C r₂ hr₂)
      hq₁r₂ hq₂r₁ hqE.1 hrE.1 h11 h22)

/-- When `S` has length two and `{f₁, fk}` covers every `Y`-complete vertex, two `Y`-complete edges
on `C` yield either a banister (if there are at least four `Y`-complete edges) or same-side tracks
(if there are only two), giving a contradiction. -/
private theorem false_of_short_attaching_path_covering_YComplete [Finite V] {G : SimpleGraph V}
    (hF6 : InF6 G) {C S : List V} {Y Z₁ Z₂ : Set V} {f₁ fk : V} {π : V → ℕ}
    (hw : IsWheel G C Y) (hp : 0 < C.length)
    (hZ₁C : ∀ z ∈ Z₁, z ∈ C) (hZ₂C : ∀ z ∈ Z₂, z ∈ C)
    (hZdisj : ∀ z : V, z ∈ Z₁ → z ∈ Z₂ → False)
    (hZ₁ne : Z₁.Nonempty) (hZ₂ne : Z₂.Nonempty)
    (hZ₁def : ∀ w, w ∈ Z₁ ↔ w ∈ C ∧ G.Adj f₁ w) (hZ₂def : ∀ w, w ∈ Z₂ ↔ w ∈ C ∧ G.Adj fk w)
    (hS : IsPathFrom G S f₁ fk) (hS2 : 2 ≤ S.length) (hSshort : S.length = 2)
    (hSnotC : ∀ z ∈ S, z ∉ C) (hSnotY : ∀ z ∈ S, z ∉ Y)
    (hSnc : ∀ z ∈ S, ¬ VertexComplete G z Y)
    (hSC : ∀ z ∈ S, ∀ u ∈ C, G.Adj z u ↔ (z = f₁ ∧ u ∈ Z₁) ∨ (z = fk ∧ u ∈ Z₂))
    (hπ2 : ∀ v, π v < 2)
    (hstep : ∀ z w : V, z ∈ C → w ∈ C → G.Adj z w → (π z ≠ π w ↔ EdgeComplete G Y z w))
    (hπcross : ∀ u ∈ Z₁, ∀ v ∈ Z₂, π u ≠ π v)
    (hcompleteCross : ∀ z ∈ Z₁, ∀ w ∈ Z₂, G.Adj z w → VertexComplete G z Y ∧ VertexComplete G w Y)
    (hall : ∀ w : V, VertexComplete G w Y → ∃ z ∈ ([f₁, fk] : List V), G.Adj w z) : False := by
  have hC := hw.isHoleList
  have hYanti := hw.anticonnected
  have hCY := hw.notMem
  by_cases hfour : 4 ≤ (listCompleteEdges G Y C).ncard
  · obtain ⟨a, b, c, d, haC, hbC, hcC, hdC, hab, hcd, hanti⟩ :=
      four_yEdges_give_anticomplete_pair hC hp hw.six_le_length hfour
    obtain ⟨q₁, q₂, hq₁, hq₂, hqE, hqo⟩ := orient_yComplete_edge hZ₁C hZ₂C hZ₁ne hZ₂ne hπ2 hstep
      hπcross hall hZ₁def hZ₂def haC hbC hab
    obtain ⟨r₁, r₂, hr₁, hr₂, hrE, hro⟩ := orient_yComplete_edge hZ₁C hZ₂C hZ₁ne hZ₂ne hπ2 hstep
      hπcross hall hZ₁def hZ₂def hcC hdC hcd
    have hanti' : ∀ x ∈ ([q₁, q₂] : List V), ∀ y ∈ ([r₁, r₂] : List V), ¬ G.Adj x y :=
      fun x hx y hy => by
      refine hanti x ?_ y ?_
      · rcases hqo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx.symm
      · rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hy
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; exact hy.symm
    obtain ⟨hQS, hQatt, hQY, hQpair⟩ :=
      yEdge_track_facts hZ₁C hZ₂C hZdisj hSnotC hCY hSC hq₁ hq₂ hqE
    obtain ⟨hRS, hRatt, hRY, hRpair⟩ :=
      yEdge_track_facts hZ₁C hZ₂C hZdisj hSnotC hCY hSC hr₁ hr₂ hrE
    have hQRd : ∀ x ∈ ([q₁, q₂] : List V), x ∉ ([r₁, r₂] : List V) := fun x hxQ hxR => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxQ hxR
      rcases hxQ with hx1 | hx2 <;> rcases hxR with hr1 | hr2
      · exact hanti' q₂ (by simp) r₁ (by simp) (by rw [← hx1.symm.trans hr1]; exact hqE.1.symm)
      · exact hanti' q₂ (by simp) r₂ (by simp) (by rw [← hx1.symm.trans hr2]; exact hqE.1.symm)
      · exact hanti' q₁ (by simp) r₁ (by simp) (by rw [← hx2.symm.trans hr1]; exact hqE.1)
      · exact hanti' q₁ (by simp) r₂ (by simp) (by rw [← hx2.symm.trans hr2]; exact hqE.1)
    exact no_banister hF6 hYanti hS hS2 ⟨isPathList_pair hqE.1, rfl, rfl⟩ (by simp)
      ⟨isPathList_pair hrE.1, rfl, rfl⟩ (by simp) hQS hRS hQRd hQatt hRatt hanti'
      hSnotY hQY hRY hSnc hQpair hqE.1 hRpair hrE.1
  · exact false_of_short_attaching_path_two_yEdges hF6 hw hZ₁C hZ₂C hZdisj hZ₁ne hZ₂ne hZ₁def
      hZ₂def hS hS2 hSshort hSnotC hSnotY hSnc hSC hπ2 hstep hπcross hcompleteCross hall hfour

/-- Extracts the interior slice `S` of `P` from `f₁` to `fk` and its rim-adjacency characterization
under the single-neighbour contradiction hypotheses. -/
private theorem attaching_slice_setup [Finite V] {G : SimpleGraph V} {C P : List V} {Y F : Set V}
    {x₁ x₂ f₁ fk : V} (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk)
    (hX₁eq : rimAttachments G C (F \ {fk}) = {u : V | u ∈ C ∧ G.Adj f₁ u})
    (hX₂eq : rimAttachments G C (F \ {f₁}) = {u : V | u ∈ C ∧ G.Adj fk u})
    (hcross : ∀ z ∈ rimAttachments G C (F \ {fk}), ∀ w ∈ rimAttachments G C (F \ {f₁}),
      OppositeWheelParity G C Y z w)
    (hZ₁ne : {u : V | u ∈ C ∧ G.Adj f₁ u}.ncard ≠ 1)
    (hZ₂ne : {u : V | u ∈ C ∧ G.Adj fk u}.ncard ≠ 1) :
    let Z₁ : Set V := {u : V | u ∈ C ∧ G.Adj f₁ u}
    let Z₂ : Set V := {u : V | u ∈ C ∧ G.Adj fk u}
    let S : List V := (P.drop 1).take (P.length - 2 - 1 + 1)
    (∀ z : V, z ∈ Z₁ → z ∈ Z₂ → False) ∧ Z₁.Nonempty ∧ Z₂.Nonempty ∧
      2 ≤ Z₁.ncard ∧ 2 ≤ Z₂.ncard ∧
      IsPathFrom G S f₁ fk ∧ 2 ≤ S.length ∧
      (∀ z ∈ S, z ∉ C) ∧ (∀ z ∈ S, z ∉ Y) ∧ (∀ z ∈ S, ¬ VertexComplete G z Y) ∧
      (∀ z ∈ S, ∀ u ∈ C, G.Adj z u ↔ (z = f₁ ∧ u ∈ Z₁) ∨ (z = fk ∧ u ∈ Z₂)) := by
  intro Z₁ Z₂ S
  have hX₁Z₁ : rimAttachments G C (F \ {fk}) = Z₁ := hX₁eq
  have hX₂Z₂ : rimAttachments G C (F \ {f₁}) = Z₂ := hX₂eq
  have hZdisj : ∀ z : V, z ∈ Z₁ → z ∈ Z₂ → False := fun z hz₁ hz₂ =>
    (hcross z (hX₁Z₁.symm ▸ hz₁) z (hX₂Z₂.symm ▸ hz₂)).ne rfl
  have hZ₁nonempty : Z₁.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ z ∈ rimAttachments G C F, z ∈ rimAttachments G C (F \ {f₁}) := fun z hz =>
      (h.rimAttachments_eq_union ▸ hz).elim (fun hz₁ => False.elim (by
        have : z ∈ Z₁ := hX₁Z₁ ▸ hz₁; rw [hne] at this; exact this)) id
    have hx₁ := hall x₁ h.x₁_mem_rimAttachments
    have hx₂ := hall x₂ h.x₂_mem_rimAttachments
    exact h.not_hasOppositeParityPair_and_hasNonadjacentPair₂
      ⟨⟨x₁, hx₁, x₂, hx₂, h.oppositeWheelParity⟩,
        ⟨x₁, hx₁, x₂, hx₂, h.oppositeWheelParity.ne, h.not_adj⟩⟩
  have hZ₂nonempty : Z₂.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ z ∈ rimAttachments G C F, z ∈ rimAttachments G C (F \ {fk}) := fun z hz =>
      (h.rimAttachments_eq_union ▸ hz).elim id (fun hz₂ => False.elim (by
        have : z ∈ Z₂ := hX₂Z₂ ▸ hz₂; rw [hne] at this; exact this))
    have hx₁ := hall x₁ h.x₁_mem_rimAttachments
    have hx₂ := hall x₂ h.x₂_mem_rimAttachments
    exact h.not_hasOppositeParityPair_and_hasNonadjacentPair₁
      ⟨⟨x₁, hx₁, x₂, hx₂, h.oppositeWheelParity⟩,
        ⟨x₁, hx₁, x₂, hx₂, h.oppositeWheelParity.ne, h.not_adj⟩⟩
  have hZ₁two : 2 ≤ Z₁.ncard := by
    have := (Set.ncard_pos (Set.toFinite Z₁)).mpr hZ₁nonempty
    have hn : Z₁.ncard ≠ 1 := hZ₁ne
    omega
  have hZ₂two : 2 ≤ Z₂.ncard := by
    have := (Set.ncard_pos (Set.toFinite Z₂)).mpr hZ₂nonempty
    have hn : Z₂.ncard ≠ 1 := hZ₂ne
    omega
  have hPlen : 4 ≤ P.length := h.four_le_length
  have hS : IsPathFrom G S f₁ fk := by
    have hS' := isPathFrom_slice h.isPathFrom.1 (by omega : 1 < P.length - 2) (by omega)
    rwa [AttachmentPathConfig.getElem_one h, AttachmentPathConfig.getElem_length_sub_two h] at hS'
  have hSlen : S.length = P.length - 2 := by
    dsimp only [S]
    rw [length_slice P (by omega) (by omega)]; omega
  have hSmemF : ∀ z ∈ S, z ∈ F := fun z hz => by
    obtain ⟨t, ht, ht1, ht2, rfl⟩ := (mem_slice_iff P (by omega) (by omega)).mp hz
    rw [h.eq_interior]
    exact getElem_mem_interior h.isPathFrom.1 ht (by omega) (by omega)
  have hSC : ∀ z ∈ S, ∀ u ∈ C, G.Adj z u ↔ (z = f₁ ∧ u ∈ Z₁) ∨ (z = fk ∧ u ∈ Z₂) := by
    intro z hz u hu
    refine ⟨fun hzu => ?_, by rintro (⟨rfl, hu⟩ | ⟨rfl, hu⟩) <;> exact hu.2⟩
    by_cases hz₁ : z = f₁
    · exact Or.inl ⟨hz₁, by subst z; exact ⟨hu, hzu⟩⟩
    · have hu₂ : u ∈ Z₂ := by rw [← hX₂Z₂]; exact ⟨hu, z, ⟨hSmemF z hz, hz₁⟩, hzu.symm⟩
      refine Or.inr ⟨?_, hu₂⟩
      by_contra hzk
      exact hZdisj u (by rw [← hX₁Z₁]; exact ⟨hu, z, ⟨hSmemF z hz, hzk⟩, hzu.symm⟩) hu₂
  exact ⟨hZdisj, hZ₁nonempty, hZ₂nonempty, hZ₁two, hZ₂two, hS, by omega,
    fun z hz => h.notMem_C z (hSmemF z hz), fun z hz => h.notMem_Y z (hSmemF z hz),
    fun z hz => h.not_vertexComplete z (hSmemF z hz), hSC⟩

/-- In the configuration of the attachment theorem for odd wheels, suppose the attachments of `F \
{f_k}` on the hole are the neighbours of `f₁`, the attachments of `F \ {f₁}` are the neighbours of
`f_k`, and every pair of such attachments has opposite wheel parity. Then `f₁` or `f_k` has exactly
one neighbour on the hole. -/
theorem single_neighbour_end_of_odd_wheel [Finite V] (G : SimpleGraph V) : SingleNeighbourEnd
    G := by
  intro C Y F P x₁ x₂ f₁ fk h hX₁eq hX₂eq hcross
  by_contra hcon
  push Not at hcon
  obtain ⟨hZ₁ne, hZ₂ne⟩ := hcon
  let Z₁ : Set V := {u : V | u ∈ C ∧ G.Adj f₁ u}
  let Z₂ : Set V := {u : V | u ∈ C ∧ G.Adj fk u}
  have hZ₁C : ∀ z ∈ Z₁, z ∈ C := fun _ hz => hz.1
  have hZ₂C : ∀ z ∈ Z₂, z ∈ C := fun _ hz => hz.1
  let S : List V := (P.drop 1).take (P.length - 2 - 1 + 1)
  obtain ⟨hZdisj, hZ₁nonempty, hZ₂nonempty, hZ₁two, hZ₂two, hS, hS2, hSnotC, hSnotY, hSnc, hSC⟩ :=
    attaching_slice_setup h hX₁eq hX₂eq hcross hZ₁ne hZ₂ne
  have hC : IsHoleList G C := h.isWheel.isHoleList
  have hp : 0 < C.length := by have := hC.1; omega
  obtain ⟨b, s, b', s', hs, hs', hsep₁, hsep₂⟩ :=
    exists_two_transitionArcs hC hp hZ₁C hZ₂C hZdisj hZ₁two hZ₂two
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := h.inF6
  have hYanti : AnticonnectedSet G Y := h.isWheel.anticonnected
  have hCY : ∀ z ∈ C, z ∉ Y := h.isWheel.notMem
  have hcycEven : Even (cycCount G Y C C.length) := even_cycCount_of_wheel hBerge h.isWheel
  obtain ⟨π, hπ2, hπ⟩ := exists_parity_function hC hcycEven
  have hstep : ∀ z w : V, z ∈ C → w ∈ C → G.Adj z w → (π z ≠ π w ↔ EdgeComplete G Y z w) :=
    fun z w hz hw hzw => parity_step hC hcycEven hπ hz hw hzw
  have hopp : ∀ z ∈ Z₁, ∀ w ∈ Z₂, OppositeWheelParity G C Y z w := fun z hz w hw =>
    hcross z (hX₁eq.symm ▸ hz) w (hX₂eq.symm ▸ hw)
  have hπcross : ∀ u ∈ Z₁, ∀ v ∈ Z₂, π u ≠ π v := fun u hu v hv he =>
    (hopp u hu v hv).not_same
      ((hπ u v (hopp u hu v hv).left_mem (hopp u hu v hv).right_mem (hopp u hu v hv).ne).mpr he)
  have hcompleteCross : ∀ z ∈ Z₁, ∀ w ∈ Z₂, G.Adj z w →
      VertexComplete G z Y ∧ VertexComplete G w Y := fun z hz w hw hzw =>
    ((hstep z w (hopp z hz w hw).left_mem (hopp z hz w hw).right_mem hzw).mp
      (hπcross z hz w hw)).2
  obtain ⟨Q, q₁, q₂, c, d, hQlen, hQpath, hq₁Z, hq₂Z, _, hSQdisj, hSQ, hQY, hQc,
      hcd, hcdadj, hQeven, hQorient⟩ := transition_data hC hp hBerge hYanti hCY hπ2 hπ hstep
    hS hS2 hSnotC hSnotY hSnc hSC hZdisj hopp hs
  obtain ⟨R, r₁, r₂, e, g, hRlen, hRpath, hr₁Z, hr₂Z, _, hSRdisj, hSR, hRY, hRc,
      heg, hegadj, hReven, hRorient⟩ := transition_data hC hp hBerge hYanti hCY hπ2 hπ hstep
    hS hS2 hSnotC hSnotY hSnc hSC hZdisj hopp hs'
  have hs1 : 1 ≤ s := hs.1
  have hs'1 : 1 ≤ s' := hs'.1
  have hQ2 : 2 ≤ Q.length := by rw [hQlen]; omega
  have hR2 : 2 ≤ R.length := by rw [hRlen]; omega
  have hQRnat := separated_arcs_adj_iff hC hp hs.2.1 hsep₁ hsep₂
  have hdisjNat := separated_arcs_disjoint hC hp hs.2.1 hsep₁ hsep₂
  have hshortNat := separated_short_not_both hC hp h.isWheel.six_le_length hsep₁ hsep₂
  have hfinal : S.length = 2 →
      (∀ w : V, VertexComplete G w Y → ∃ z ∈ ([f₁, fk] : List V), G.Adj w z) → False :=
    fun hSshort hall => false_of_short_attaching_path_covering_YComplete h.inF6 h.isWheel hp
      hZ₁C hZ₂C hZdisj hZ₁nonempty hZ₂nonempty (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      hS hS2 hSshort hSnotC hSnotY hSnc hSC hπ2 hstep hπcross hcompleteCross hall
  rcases hQorient with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hRorient with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact opposite_tracks_false h.inF6 hYanti hS hS2 hQpath hQ2 hRpath hR2
      hSQdisj hSRdisj hdisjNat hSQ hSR (fun x hx y hy => (hQRnat x hx y hy).trans or_comm)
      hSnotY hQY hRY hSnc hQc hcdadj hRc hegadj hQeven hReven
      (fun ha => hcompleteCross _ hq₁Z _ hr₂Z ha)
      (fun ha => (hcompleteCross _ hr₁Z _ hq₂Z ha.symm).symm)
      (fun hQl hRl ho hi => hshortNat (by omega) (by omega) hi ho) hfinal
  · exact same_side_tracks_false h.inF6 hYanti hS hS2 hQpath hQ2 hRpath hR2
      hSQdisj hSRdisj (fun x hx hxR => hdisjNat x hx (List.mem_reverse.mp hxR))
      hSQ hSR (fun x hx y hy => (hQRnat x hx y (List.mem_reverse.mp hy)).trans or_comm)
      hSnotY hQY hRY hSnc hQc hcdadj hRc hegadj hQeven hReven
      (fun hQl hRl _ ho hi => hshortNat (by omega) (by omega) hi ho)
  · exact same_side_tracks_false h.inF6 hYanti hS hS2 hQpath hQ2 hRpath hR2
      hSQdisj hSRdisj (fun x hx hxR => hdisjNat x (List.mem_reverse.mp hx) hxR)
      hSQ hSR (fun x hx y hy => hQRnat x (List.mem_reverse.mp hx) y hy)
      hSnotY hQY hRY hSnc hQc hcdadj hRc hegadj hQeven hReven
      (fun hQl hRl _ hi ho => hshortNat (by omega) (by omega) hi ho)
  · exact opposite_tracks_false h.inF6 hYanti hS hS2 hQpath hQ2 hRpath hR2
      hSQdisj hSRdisj
      (fun x hx hxR => hdisjNat x (List.mem_reverse.mp hx) (List.mem_reverse.mp hxR))
      hSQ hSR (fun x hx y hy => hQRnat x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy))
      hSnotY hQY hRY hSnc hQc hcdadj hRc hegadj hQeven hReven
      (fun ha => hcompleteCross _ hq₁Z _ hr₂Z ha)
      (fun ha => (hcompleteCross _ hr₁Z _ hq₂Z ha.symm).symm)
      (fun hQl hRl hi ho => hshortNat (by omega) (by omega) hi ho) hfinal

end PaperLib.PerfectGraph
