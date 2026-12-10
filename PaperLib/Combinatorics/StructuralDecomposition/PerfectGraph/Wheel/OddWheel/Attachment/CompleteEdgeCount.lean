/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Attachment.CyclicPositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityCount
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.EdgeParity.EdgeIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Counting complete edges on the new holes

Let `(C, Y)` be a wheel in a graph in `F₆`, and let `F` be a connected set off `C` and `Y` with no
`Y`-complete vertex, whose attachments on `C` include two vertices of opposite wheel parity and two
nonadjacent vertices. The attachment theorem for odd wheels says that then some vertex of `F`
enlarges the hub, or some vertex of `F` has a special set of rim neighbours, or a path through `F`
joins the ends of three consecutive `Y`-complete rim vertices. In the main case `F` is the interior
of a path `x₁-f₁-⋯-f_k-x₂` with `k ≥ 2`, where `x₁, x₂` are nonadjacent rim vertices of opposite
wheel parity. Let `X₁` be the set of rim attachments of `F \ {f_k}` and `X₂` that of `F \ {f₁}`.
Several steps of the proof build a hole from the path `f₁-⋯-f_k` and an arc of the rim. When the
ends of the arc have opposite wheel parity, the hole has an odd number of `Y`-complete edges, so by
the parity result for holes it has exactly one, and just two `Y`-complete vertices. This file proves
this step once. It also finds a second `Y`-complete rim vertex of a given parity, and rules out a
short odd path between `Y`-complete vertices.

## Main results

* `hole_unique_completeEdge`: one complete edge on the hole
* `exists_same_parity_yComplete`: a second complete vertex
* `false_of_odd_complete_ends_path`: no such odd path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-! ### `π` versus `EdgeComplete` on a rim edge -/

/-- For a wheel with an even number of `Y`-complete rim edges and a parity function `π` for wheel
parity, two adjacent rim vertices have different values of `π` exactly when the edge between them is
`Y`-complete. -/
theorem parity_step {G : SimpleGraph V} {C : List V} {Y : Set V} (hC : IsHoleList G C)
    (heven : Even (cycCount G Y C C.length)) {π : V → ℕ}
    (hπ : ∀ x y : V, x ∈ C → y ∈ C → x ≠ y → (SameWheelParity G C Y x y ↔ π x = π y))
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hadj : G.Adj x y) :
    (π x ≠ π y ↔ EdgeComplete G Y x y) := by
  constructor
  · intro hne
    have hnsame : ¬ SameWheelParity G C Y x y := fun hs => hne ((hπ x y hx hy hadj.ne).mp hs)
    have hxc : VertexComplete G x Y := by
      by_contra hcon
      exact hnsame (sameWheelParity_of_adj_of_not_complete hC heven hx hy
        hadj hcon)
    have hyc : VertexComplete G y Y := by
      by_contra hcon
      exact hnsame (sameWheelParity_symm
        (sameWheelParity_of_adj_of_not_complete hC heven hy hx hadj.symm
          hcon))
    exact ⟨hadj, hxc, hyc⟩
  · intro hE hpe
    exact not_sameWheelParity_of_edgeComplete hC heven hx hy hE
      ((hπ x y hx hy hadj.ne).mpr hpe)

/-! ### The `Y`-complete edges of `S ++ Q.reverse` -/

/-- A hole (or any list) of the form `S ++ Q.reverse` in which **no vertex of `S` is
`Y`-complete** has exactly the `Y`-complete edges of `Q`: every `Y`-complete edge has both ends
`Y`-complete, hence both ends in `Q`. -/
private theorem yEdges_append_reverse [Finite V] {G : SimpleGraph V} {Y : Set V}
    {S Q : List V} (hS : ∀ z ∈ S, ¬ VertexComplete G z Y) :
    yEdges G Y (S ++ Q.reverse) = yEdges G Y Q := by
  classical
  have := Fintype.ofFinite V
  ext e
  simp only [yEdges, Set.mem_ofPred_eq, List.mem_append, List.mem_reverse]
  constructor
  · rintro ⟨u, hu, v, hv, rfl, hE⟩
    have hu' : u ∈ Q := by
      rcases hu with h | h
      · exact absurd hE.2.1 (hS u h)
      · exact h
    have hv' : v ∈ Q := by
      rcases hv with h | h
      · exact absurd hE.2.2 (hS v h)
      · exact h
    exact ⟨u, hu', v, hv', rfl, hE⟩
  · rintro ⟨u, hu, v, hv, rfl, hE⟩
    exact ⟨u, Or.inr hu, v, Or.inr hv, rfl, hE⟩

/-! ### The `Y`-complete edges of an arc of the rim, counted by index -/

/-- The `Y`-complete edges of the arc `p_{b+1}-⋯-p_{b+L}` of the rim are its `Y`-complete
consecutive pairs, indexed by `t < L - 1`. -/
private theorem arc_yEdges_ncard [Finite V] {G : SimpleGraph V} {D : List V}
    (hD : IsHoleList G D) (hpos : 0 < D.length) (Y : Set V) {b L : ℕ}
    (hL1 : 1 ≤ L) (hL2 : L + 1 ≤ D.length) :
    (yEdges G Y (cycArc D hpos b L)).ncard
      = ((Finset.range (L - 1)).filter
          (fun t => EdgeComplete G Y (cyc D hpos (b + t)) (cyc D hpos (b + (t + 1))))).card := by
  have := Fintype.ofFinite V
  classical
  have hlen : (cycArc D hpos b L).length = L := cycArc_length hpos b L
  have hadjstep : ∀ t : ℕ, t + 1 < L →
      G.Adj (cyc D hpos (b + t)) (cyc D hpos (b + (t + 1))) := by
    intro t ht
    refine (cyc_adj hD hpos (b + t) (b + (t + 1))).mpr (Or.inl ?_)
    rw [Nat.add_assoc]
  rw [ncard_yEdges_eq_ncard_completeEdgeIndices (cycArc_isPathList hD hpos hL1 hL2)]
  have hset : completeEdgeIndices G Y (cycArc D hpos b L)
      = ↑((Finset.range (L - 1)).filter
          (fun t => EdgeComplete G Y (cyc D hpos (b + t)) (cyc D hpos (b + (t + 1))))) := by
    ext t
    simp only [completeEdgeIndices, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨ht, h1, h2⟩
      rw [hlen] at ht
      rw [cycArc_getElem] at h1 h2
      exact ⟨by omega, hadjstep t ht, h1, h2⟩
    · rintro ⟨ht, hE⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [cycArc_getElem]; exact hE.2.1
      · rw [cycArc_getElem]; exact hE.2.2
  rw [hset, Set.ncard_coe_finset]

/-- **An arc of the rim whose ends have different wheel-parity carries an odd number of
`Y`-complete edges.** -/
private theorem odd_yEdges_of_arc [Finite V] {G : SimpleGraph V} {D : List V}
    (hD : IsHoleList G D) (hpos : 0 < D.length) {Y : Set V} {π : V → ℕ}
    (hπ2 : ∀ x : V, π x < 2)
    (hstep : ∀ x y : V, x ∈ D → y ∈ D → G.Adj x y → (π x ≠ π y ↔ EdgeComplete G Y x y))
    {b s : ℕ} (hs1 : 1 ≤ s) (hs2 : s + 2 ≤ D.length)
    (hπne : π (cyc D hpos b) ≠ π (cyc D hpos (b + s))) :
    Odd (yEdges G Y (cycArc D hpos b (s + 1))).ncard := by
  have := Fintype.ofFinite V
  classical
  have hcount := arc_yEdges_ncard hD hpos Y (b := b) (L := s + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hcount
  have htel := parity_telescope (G := G) (C := D) (Y := Y) (π := π) hπ2 hstep
      (fun t => cyc D hpos (b + t)) 0 s (by omega)
      (fun t _ _ => cyc_mem hpos _)
      (fun t _ ht => (cyc_adj hD hpos (b + t) (b + (t + 1))).mpr (Or.inl (by rw [Nat.add_assoc])))
  simp only [Nat.add_zero] at htel
  rw [← Finset.range_eq_Ico] at htel
  have h1 := hπ2 (cyc D hpos b)
  have h2 := hπ2 (cyc D hpos (b + s))
  rw [Nat.odd_iff, hcount]
  omega

/-! ### Holes with an odd number of complete edges -/

/-- A hole with an odd number of `Y`-complete edges has exactly one `Y`-complete edge and
exactly two `Y`-complete vertices, which are adjacent. -/
private theorem exactly_one_yEdge_of_odd [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {Y : Set V} (hY : AnticonnectedSet G Y) {H : List V}
    (hH : IsHoleList G H) (hHY : ∀ w ∈ H, w ∉ Y)
    (hodd : Odd (yEdges G Y H).ncard) :
    (yEdges G Y H).ncard = 1 ∧
      ∃ c d : V, {w : V | w ∈ H ∧ VertexComplete G w Y} = {c, d} ∧ c ≠ d ∧ G.Adj c d := by
  classical
  have := Fintype.ofFinite V
  have h23 := (completeEdge_parity G hBerge Y hY H
      hHY).2 hH
  rw [Nat.odd_iff] at hodd
  rcases h23 with heven | ⟨c, d, hset, hcd, hadj⟩
  · exfalso
    obtain ⟨m, hm⟩ := heven
    simp only [yEdges] at hodd hm
    omega
  · have hle := yEdges_ncard_le_one_of_pair (G := G) (Y := Y) (C := H) hset
    exact ⟨by omega, c, d, hset, hcd, hadj⟩

/-! ### Unique complete edge on a combined hole -/

/-- Let `G` be Berge, `Y` anticonnected off `C`, and `π` a parity function such that an edge of `C`
is `Y`-complete exactly when its ends have different values. Let `S` be a path off `Y` with no
`Y`-complete vertex, and suppose `S` followed by the reversed arc at positions `b, …, b + s` is a
hole, where the ends of the arc have different values of `π`. Then this hole has even length,
exactly one `Y`-complete edge, and exactly two `Y`-complete vertices, which are adjacent. -/
theorem hole_unique_completeEdge [Finite V] {G : SimpleGraph V} {C : List V}
    (hC : IsHoleList G C) (hpos : 0 < C.length) {Y : Set V}
    (hBerge : IsBerge G) (hYanti : AnticonnectedSet G Y) (hCY : ∀ w ∈ C, w ∉ Y)
    {π : V → ℕ} (hπ2 : ∀ z : V, π z < 2)
    (hstep : ∀ z w : V, z ∈ C → w ∈ C → G.Adj z w → (π z ≠ π w ↔ EdgeComplete G Y z w))
    {b s : ℕ} (hs1 : 1 ≤ s) (hs2 : s + 2 ≤ C.length)
    {S : List V} (hSY : ∀ z ∈ S, z ∉ Y) (hSnc : ∀ z ∈ S, ¬ VertexComplete G z Y)
    (hπne : π (cyc C hpos b) ≠ π (cyc C hpos (b + s)))
    (hH : IsHoleList G (S ++ (cycArc C hpos b (s + 1)).reverse)) :
    Even (S.length + s + 1) ∧
      (yEdges G Y (S ++ (cycArc C hpos b (s + 1)).reverse)).ncard = 1 ∧
      ∃ c d : V,
        {w : V | w ∈ (S ++ (cycArc C hpos b (s + 1)).reverse) ∧ VertexComplete G w Y} = {c, d} ∧
          c ≠ d ∧ G.Adj c d := by
  have := Fintype.ofFinite V
  classical
  have hlen : (S ++ (cycArc C hpos b (s + 1)).reverse).length = S.length + (s + 1) := by
    rw [List.length_append, List.length_reverse, cycArc_length]
  have hHY : ∀ w ∈ (S ++ (cycArc C hpos b (s + 1)).reverse), w ∉ Y := by
    intro w hw
    rcases List.mem_append.mp hw with hw' | hw'
    · exact hSY w hw'
    · rw [List.mem_reverse] at hw'
      obtain ⟨t, ht, hte⟩ := (mem_cycArc hpos).mp hw'
      exact hCY w (by rw [← hte]; exact cyc_mem hpos _)
  have hodd : Odd (yEdges G Y (S ++ (cycArc C hpos b (s + 1)).reverse)).ncard := by
    rw [yEdges_append_reverse hSnc]
    exact odd_yEdges_of_arc hC hpos hπ2 hstep hs1 hs2 hπne
  obtain ⟨h1, h2⟩ := exactly_one_yEdge_of_odd hBerge hYanti hH hHY hodd
  refine ⟨?_, h1, h2⟩
  have heven := hBerge.even_of_isHoleList hH
  simp only [holeLength, hlen] at heven
  obtain ⟨m, hm⟩ := heven
  exact ⟨m, by omega⟩

/-! ### Second complete vertex of the same parity -/

/-- For a wheel `(C, Y)` in a Berge graph and any vertex `p`, some `Y`-complete rim vertex `w ≠ p`
has the same wheel parity as `p`. The wheel has two disjoint `Y`-complete edges, and each
contributes one vertex of each parity. -/
theorem exists_same_parity_yComplete [Finite V] {G : SimpleGraph V}
    {C : List V} {Y : Set V}
    (hBerge : IsBerge G) (hw : IsWheel G C Y) {π : V → ℕ} (hπ2 : ∀ z : V, π z < 2)
    (hπ : ∀ a b : V, a ∈ C → b ∈ C → a ≠ b → (SameWheelParity G C Y a b ↔ π a = π b))
    {p : V} :
    ∃ w : V, w ∈ C ∧ VertexComplete G w Y ∧ w ≠ p ∧ π w = π p := by
  classical
  have := Fintype.ofFinite V
  have hC : IsHoleList G C := hw.isHoleList
  have heven : Even (cycCount G Y C C.length) :=
    even_cycCount_of_wheel hBerge hw
  obtain ⟨a, b, c, d, haC, hbC, hcC, hdC, hab, hcd, hac, had, hbc, hbd⟩ := hw.exists_edges
  have hπab : π a ≠ π b := (parity_step hC heven hπ haC hbC hab.1).mpr hab
  have hπcd : π c ≠ π d := (parity_step hC heven hπ hcC hdC hcd.1).mpr hcd
  have hu : ∃ u : V, (u = a ∨ u = b) ∧ π u = π p := by
    by_cases hpa : π a = π p
    · exact ⟨a, Or.inl rfl, hpa⟩
    · refine ⟨b, Or.inr rfl, ?_⟩
      have h1 := hπ2 a; have h2 := hπ2 b; have h3 := hπ2 p; omega
  have hv : ∃ v : V, (v = c ∨ v = d) ∧ π v = π p := by
    by_cases hpc : π c = π p
    · exact ⟨c, Or.inl rfl, hpc⟩
    · refine ⟨d, Or.inr rfl, ?_⟩
      have h1 := hπ2 c; have h2 := hπ2 d; have h3 := hπ2 p; omega
  obtain ⟨u, hu1, hu2⟩ := hu
  obtain ⟨v, hv1, hv2⟩ := hv
  have huC : u ∈ C := by rcases hu1 with rfl | rfl; exacts [haC, hbC]
  have hvC : v ∈ C := by rcases hv1 with rfl | rfl; exacts [hcC, hdC]
  have huY : VertexComplete G u Y := by rcases hu1 with rfl | rfl; exacts [hab.2.1, hab.2.2]
  have hvY : VertexComplete G v Y := by rcases hv1 with rfl | rfl; exacts [hcd.2.1, hcd.2.2]
  have huv : u ≠ v := by
    rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl <;> assumption
  by_cases hup : u = p
  · exact ⟨v, hvC, hvY, by rw [← hup]; exact fun he => huv he.symm, hv2⟩
  · exact ⟨u, huC, huY, hup, hu2⟩

/-! ### Ruling out an odd path between complete vertices -/

/-- Let `G` be in `F₆` and `(C, Y)` a wheel. Let `W` be an odd path off `Y` from a `Y`-complete
vertex `p₁` to a `Y`-complete vertex `x`, with no `Y`-complete interior vertex. Suppose two distinct
interior vertices `f₁` and `f_k` are such that `p₁` is the only rim neighbour of `f₁` and every rim
neighbour of `f_k` has parity opposite to `p₁`. Then we get a contradiction. The path has length
three by the theorem on short odd paths, and then no other `Y`-complete rim vertex can share the
parity of `p₁`. -/
theorem false_of_odd_complete_ends_path [Finite V] {G : SimpleGraph V}
    (hG : InF6 G) {C : List V} {Y : Set V} (hw : IsWheel G C Y)
    {π : V → ℕ} (hπ2 : ∀ z : V, π z < 2)
    (hπ : ∀ a b : V, a ∈ C → b ∈ C → a ≠ b → (SameWheelParity G C Y a b ↔ π a = π b))
    {W : List V} {p₁ x f₁ fk : V}
    (hW : IsPathFrom G W p₁ x) (hodd : Odd (pathLength W))
    (hp₁Y : VertexComplete G p₁ Y) (hxY : VertexComplete G x Y)
    (hintnc : ∀ z ∈ interior W, ¬ VertexComplete G z Y)
    (hWY : ∀ z ∈ W, z ∉ Y)
    (hf₁ : f₁ ∈ interior W) (hfk : fk ∈ interior W) (hne : f₁ ≠ fk)
    (hnbr₁ : ∀ u : V, u ∈ C → G.Adj f₁ u → u = p₁)
    (hnbrk : ∀ u : V, u ∈ C → G.Adj fk u → π u ≠ π p₁) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨_, _, _, hYanti, _, _⟩ := hw
  have h0 : 0 < (interior W).length := List.length_pos_of_mem hf₁
  rw [length_interior] at h0
  have hlen3 : 3 ≤ W.length := by omega
  have hW0 : (W[0]'(by omega)) = p₁ := getElem_zero_of_head? hW.2.1 (by omega)
  have hWl : (W[W.length - 1]'(by omega)) = x := getElem_last_of_getLast? hW.2.2
    (by omega)
  -- `W` has no `Y`-complete edge because only its ends are `Y`-complete and they are nonadjacent.
  have hends : ∀ z : V, z ∈ W → VertexComplete G z Y → z = p₁ ∨ z = x := by
    intro z hzW hzY
    by_contra hcon
    push Not at hcon
    exact hintnc z ((mem_interior_iff_of_pathFrom hW).mpr ⟨hzW, hcon.1, hcon.2⟩) hzY
  have hnoedge : ¬ ∃ u ∈ W, ∃ v ∈ W, EdgeComplete G Y u v := by
    rintro ⟨u, huW, v, hvW, hadj, huY, hvY⟩
    have hpx : G.Adj p₁ x := by
      rcases hends u huW huY with rfl | rfl <;> rcases hends v hvW hvY with rfl | rfl
      · exact absurd rfl hadj.ne
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hadj.ne
    rw [← hW0, ← hWl] at hpx
    exact path_ends_not_adj hW.1 hlen3 hpx
  have hXP : Y ⊆ {v : V | v ∈ W}ᶜ := fun y hy hmem => hWY y hmem hy
  rcases complete_edge_or_short_of_odd_path G hG.1 W p₁ x hW hodd Y hXP
      hYanti
    hp₁Y hxY with hedge | ⟨-, c, d, hcd, -⟩
  · exact hnoedge hedge
  have hcover : ∀ z : V, z ∈ interior W → z = f₁ ∨ z = fk := by
    have hf₁' : f₁ = c ∨ f₁ = d := by
      have := hf₁; rw [hcd] at this; simpa using this
    have hfk' : fk = c ∨ fk = d := by
      have := hfk; rw [hcd] at this; simpa using this
    intro z hz
    rw [hcd] at hz
    have hz' : z = c ∨ z = d := by simpa using hz
    rcases hf₁' with rfl | rfl <;> rcases hfk' with rfl | rfl <;>
      rcases hz' with rfl | rfl <;> tauto
  -- Every `Y`-complete vertex is adjacent to an interior vertex of `W`, hence to `f₁` or `fk`.
  have h22 := exists_interior_adj_of_vertexComplete G hBerge Y hYanti W p₁ x hW
      hWY
    hodd hp₁Y hxY hnoedge
  -- Pick another `Y`-complete rim vertex with the same wheel parity as `p₁` for a contradiction.
  obtain ⟨w, hwC, hwY, hwne, hwπ⟩ :=
    exists_same_parity_yComplete (p := p₁) hBerge hw hπ2 hπ
  obtain ⟨z, hzint, hzadj⟩ := h22 w hwY
  rcases hcover z hzint with rfl | rfl
  · exact hwne (hnbr₁ w hwC hzadj.symm)
  · exact hnbrk w hwC hzadj.symm hwπ

end PaperLib.PerfectGraph
