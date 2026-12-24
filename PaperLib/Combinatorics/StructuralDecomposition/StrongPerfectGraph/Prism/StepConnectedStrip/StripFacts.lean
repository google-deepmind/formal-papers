/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import Mathlib.Tactic.TypeStar

/-!
# Facts about strips and paths

This file collects small facts used for step-connected strips: connected sets and anticomponents,
rungs, indices along paths, and a banister through a connected set.

## Main results

* `exists_nonneighbour_in_B`: every vertex of `A` misses part of `B`
* `exists_banister_through_connected_set`: a banister through `F`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### Connectivity bookkeeping -/

/-- A connected set has an edge leaving any nonempty proper subset. -/
theorem exists_cross_edge {G : SimpleGraph V} {T S : Set V}
    (hT : ConnectedSet G T) (hST : S ⊆ T) {s t : V} (hs : s ∈ S) (ht : t ∈ T) (hts : t ∉ S) :
    ∃ x, x ∈ T ∧ x ∉ S ∧ ∃ y ∈ S, G.Adj x y := by
  classical
  obtain ⟨p⟩ := hT ⟨s, hST hs⟩ ⟨t, ht⟩
  obtain ⟨d, -, hd1, hd2⟩ :=
    p.exists_boundary_dart {u : ↥T | (u : V) ∈ S} hs hts
  exact ⟨(d.snd : V), d.snd.property, hd2, (d.fst : V), hd1, d.adj.symm⟩

/-- An anticonnected subset of `N` is contained in an anticomponent of `N`. -/
theorem exists_anticomponent_superset [Finite V] {G : SimpleGraph V} {N Q : Set V}
    (hQN : Q ⊆ N) (hQ : AnticonnectedSet G Q) {q : V} (hq : q ∈ Q) :
    ∃ N₁ : Set V, IsComponent Gᶜ N N₁ ∧ Q ⊆ N₁ ∧ q ∈ N₁ := by
  obtain ⟨N₁, hN₁, hqN₁⟩ := exists_isComponent_mem Gᶜ N (hQN hq)
  have hconn : ConnectedSet Gᶜ (Q ∪ N₁) :=
    connectedSet_union hQ hN₁.2.1 (Or.inl ⟨q, hq, hqN₁⟩)
  have heq : Q ∪ N₁ = N₁ :=
    hN₁.2.2 (Q ∪ N₁) Set.subset_union_right (Set.union_subset hQN hN₁.1) hconn
  exact ⟨N₁, hN₁, fun x hx => heq ▸ Or.inl hx, hqN₁⟩

/-- Every vertex of a rung lies in `A ∪ B ∪ C`. -/
theorem IsRungOfStrip.mem_strip {G : SimpleGraph V} {A C B : Set V} {a b : V} {p : List V}
    (h : IsRungOfStrip G A C B a p b) : ∀ w ∈ p, w ∈ A ∪ B ∪ C := by
  intro w hw
  by_cases hwa : w = a
  · exact Or.inl (Or.inl (by rw [hwa]; exact h.left_mem))
  by_cases hwb : w = b
  · exact Or.inl (Or.inr (by rw [hwb]; exact h.right_mem))
  · exact Or.inr (h.interior_mem w
      ((mem_interior_iff_of_pathFrom h.isPathFrom).mpr ⟨hw, hwa, hwb⟩))

/-- In a step-connected strip, every vertex of `A` has a nonneighbour in `B`. It is the left end of
a rung of some step, and the right end of the other rung of that step is not adjacent to it. -/
theorem exists_nonneighbour_in_B {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {a : V} (ha : a ∈ A) : ∃ b ∈ B, ¬ G.Adj a b := by
  obtain ⟨⟨hdAB, -, -⟩, -, -, hinstep, -⟩ := hS
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hmem⟩ := hinstep a (Or.inl (Or.inl ha))
  obtain ⟨hr₁, hr₂, -, hcross⟩ := hstep
  have hne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := by
    intro x hx y hy hxy
    exact Set.disjoint_left.mp hdAB hx (hxy ▸ hy)
  rcases hmem with hmem | hmem
  · -- `a` is a vertex of `R₁` lying in `A`, hence `a = a₁`
    refine ⟨b₂, hr₂.right_mem, ?_⟩
    intro hadj
    rcases (hcross a hmem b₂ (isPathFrom_ends_mem hr₂.isPathFrom).2).mp hadj
        with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hne a₂ hr₂.left_mem b₂ hr₂.right_mem h2.symm
    · exact hne a ha b₁ hr₁.right_mem h1
  · refine ⟨b₁, hr₁.right_mem, ?_⟩
    intro hadj
    rcases (hcross b₁ (isPathFrom_ends_mem hr₁.isPathFrom).2 a hmem).mp hadj.symm with
      ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hne a₁ hr₁.left_mem b₁ hr₁.right_mem h1.symm
    · exact hne a ha b₂ hr₂.right_mem h2

/-- Interior membership, indexed. -/
theorem mem_interior_iff_index {G : SimpleGraph V} {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) {x : V} :
    x ∈ interior p ↔ ∃ (k : ℕ) (hk : k < p.length), 1 ≤ k ∧ k + 2 ≤ p.length ∧
      (p[k]'hk) = x := by
  have hpos : 0 < p.length := path_length_pos hp.1
  have h0 : p[0]'hpos = u := getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = w := getElem_last_of_getLast? hp.2.2 hpos
  constructor
  · intro hx
    rw [mem_interior_iff_of_pathFrom hp] at hx
    obtain ⟨hxm, hxu, hxw⟩ := hx
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxm
    refine ⟨k, hk, ?_, ?_, hkx⟩
    · by_contra hc
      refine hxu ?_
      rw [← hkx, ← h0]
      exact getElem_eq_of_index_eq p (by omega) hk hpos
    · by_contra hc
      refine hxw ?_
      rw [← hkx, ← hl]
      exact getElem_eq_of_index_eq p (by omega) hk (by omega)
  · rintro ⟨k, hk, h1, h2, rfl⟩
    exact getElem_mem_interior hp.1 hk h1 h2

/-- In an induced path `u-P-w` with at least three vertices, `u` is adjacent to exactly one interior
vertex, the first one, and `w` to exactly one, the last one. -/
theorem adj_interior_ends_of_isPathFrom {G : SimpleGraph V} {p : List V} {u w a b : V}
    (hp : IsPathFrom G p u w) (h3 : 3 ≤ p.length)
    (hint : IsPathFrom G (interior p) a b) :
    G.Adj u a ∧ G.Adj w b ∧ (∀ z ∈ interior p, G.Adj u z → z = a) ∧
      (∀ z ∈ interior p, G.Adj w z → z = b) := by
  have hpos : 0 < p.length := by omega
  have hstd := isPathFrom_interior hp.1 h3
  have ha : a = p[1]'(by omega) := Option.some_injective _ (hint.2.1.symm.trans hstd.2.1)
  have hb : b = p[p.length - 2]'(by omega) :=
    Option.some_injective _ (hint.2.2.symm.trans hstd.2.2)
  have h0 : p[0]'hpos = u := getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = w := getElem_last_of_getLast? hp.2.2 hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha, ← h0]
    exact path_adj_succ hp.1 (by omega)
  · have hadj := path_adj_succ hp.1 (i := p.length - 2) (by omega)
    have he : p[p.length - 2 + 1]'(by omega) = p[p.length - 1]'(by omega) :=
      getElem_eq_of_index_eq p (by omega) _ _
    rw [hb, ← hl, ← he]
    exact hadj.symm
  · intro z hz hadj
    rw [mem_interior_iff_index hp] at hz
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := hz
    rw [← h0] at hadj
    rcases (hp.1.adj_iff hpos hk).mp hadj with h | h
    · rw [ha]
      exact getElem_eq_of_index_eq p (by omega) hk (by omega)
    · exact absurd h (by omega)
  · intro z hz hadj
    rw [mem_interior_iff_index hp] at hz
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := hz
    rw [← hl] at hadj
    rcases (hp.1.adj_iff (by omega) hk).mp hadj with h | h
    · exact absurd h (by omega)
    · rw [hb]
      exact getElem_eq_of_index_eq p (by omega) hk (by omega)

/-- Let `P` be a path whose ends lie outside the strip and differ from `z`, and whose interior lies
in a set `F` outside the strip not containing `z`. Then no vertex of `P` lies in `A ∪ B ∪ C` or
equals `z`. -/
theorem path_not_mem_strip_union_singleton {G : SimpleGraph V} {A C B F : Set V} {x y z : V} {P :
    List V}
    (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hP : IsPathFrom G P x y)
    (hPint : ∀ w ∈ interior P, w ∈ F)
    (hxS : x ∉ A ∪ B ∪ C) (hyS : y ∉ A ∪ B ∪ C)
    (hxz : x ≠ z) (hyz : y ≠ z) (hzF : z ∉ F) :
    ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({z} : Set V) := by
  intro w hw hcon
  by_cases hwx : w = x
  · rcases hcon with hc | hc
    · exact hxS (hwx ▸ hc)
    · exact hxz (hwx ▸ (Set.mem_singleton_iff.mp hc))
  by_cases hwy : w = y
  · rcases hcon with hc | hc
    · exact hyS (hwy ▸ hc)
    · exact hyz (hwy ▸ (Set.mem_singleton_iff.mp hc))
  · have hwF : w ∈ F :=
      hPint w ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, hwx, hwy⟩)
    rcases hcon with hc | hc
    · exact hFout w hwF hc
    · exact hzF ((Set.mem_singleton_iff.mp hc) ▸ hwF)

/-- The tail of a rung `a`-`P`-`b` lies in `B ∪ C` and is connected. -/
theorem rung_tail {G : SimpleGraph V} {A C B : Set V} {a b : V} {P : List V}
    (hAB : Disjoint A B)
    (hr : IsRungOfStrip G A C B a P b) :
    (∀ w ∈ P.tail, w ∈ B ∪ C) ∧ ConnectedSet G {v : V | v ∈ P.tail} ∧
      b ∈ P.tail ∧ (∀ w ∈ P, w ≠ a → w ∈ P.tail) := by
  obtain ⟨hP, haA, hbB, _, _, hCint⟩ := hr
  have ⟨⟨hne, hnd, _⟩, hhead, hlast⟩ := hP
  have hanot : a ∉ P.tail := head_notMem_tail_of_nodup hnd hhead
  have hmemP : ∀ w, w ∈ P.tail → w ∈ P := fun w hw => (List.tail_sublist P).subset hw
  have hsplit : ∀ w ∈ P, w ≠ a → w ∈ P.tail := by
    intro w hw hwa
    have hcons : P.head hne :: P.tail = P := List.cons_head_tail hne
    have hh : P.head hne = a := by
      have := List.head?_eq_some_head hne
      rw [hhead] at this
      exact (Option.some_injective _ this).symm
    rw [← hcons, hh] at hw
    rcases List.mem_cons.mp hw with h | h
    · exact absurd h hwa
    · exact h
  have hbtail : b ∈ P.tail := by
    refine hsplit b (List.mem_of_mem_getLast? hlast) ?_
    intro hba
    exact (Set.disjoint_left.mp hAB haA) (hba ▸ hbB)
  have hsub : ∀ w ∈ P.tail, w ∈ B ∪ C := by
    intro w hw
    by_cases hwb : w = b
    · exact Or.inl (hwb ▸ hbB)
    · refine Or.inr (hCint w ?_)
      refine (mem_interior_iff_of_pathFrom hP).mpr ⟨hmemP w hw, ?_, hwb⟩
      intro h; exact hanot (h ▸ hw)
  refine ⟨hsub, ?_, hbtail, hsplit⟩
  have htail : IsPathList G P.tail := by
    have hlen : 1 < P.length := by
      have hpos : 0 < P.tail.length := List.length_pos_of_mem hbtail
      rw [List.length_tail] at hpos
      omega
    have hd := isPathList_drop hP.1 (k := 1) hlen
    simpa only [List.drop_one] using hd
  exact connectedSet_setOf_mem_of_isPathList htail

/-- In a step-connected strip, `B ∪ C` is connected. Every vertex of `C` lies on a rung whose tail
reaches `B`, and `B` is connected inside `B ∪ C` by the second step-connectedness condition. -/
theorem StepConnected.connectedSet_union_right_middle {G : SimpleGraph V} {A C B : Set V}
    (h : StepConnected G A C B) :
    ConnectedSet G (B ∪ C) := by
  obtain ⟨⟨hAB, hAC, hBC⟩, ⟨hAne, hBne⟩, hrung, hstep, hpart⟩ := h
  obtain ⟨b0, hb0⟩ := hBne
  have hb0S : b0 ∈ B ∪ C := Or.inl hb0
  -- (a) every vertex of `B` reaches `b0` inside `B ∪ C`
  have hBreach : ∀ (b : V) (hb : b ∈ B),
      (G.induce (B ∪ C)).Reachable ⟨b, Or.inl hb⟩ ⟨b0, hb0S⟩ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b1, hb1B, hb1n⟩ := hcon
    set X : Set V := {x : V | x ∈ B ∧ ∀ hx : x ∈ B ∪ C,
      (G.induce (B ∪ C)).Reachable ⟨x, hx⟩ ⟨b0, hb0S⟩} with hXdef
    have hXB : X ⊆ B := fun x hx => hx.1
    have hb0X : b0 ∈ X := ⟨hb0, fun _ => SimpleGraph.Reachable.refl _⟩
    have hb1Y : b1 ∈ B \ X := ⟨hb1B, fun hc => hb1n (hc.2 (Or.inl hb1B))⟩
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, h1, h2⟩ :=
      hpart X (B \ X) (Or.inr (Set.union_sdiff_cancel hXB))
        (Set.disjoint_left.mpr fun x hx hx' => hx'.2 hx) ⟨b0, hb0X⟩ ⟨b1, hb1Y⟩
    obtain ⟨hr1, hr2, -, hadjst⟩ := hs
    have ha₁A : a₁ ∈ A := hr1.left_mem
    have hb₁B : b₁ ∈ B := hr1.right_mem
    have ha₂A : a₂ ∈ A := hr2.left_mem
    have hb₂B : b₂ ∈ B := hr2.right_mem
    have hb₁X : b₁ ∈ X := by
      rcases h1 with hh | hh
      · exact absurd (hXB hh) (Set.disjoint_left.mp hAB ha₁A)
      · exact hh
    have hb₂Y : b₂ ∈ B \ X := by
      rcases h2 with hh | hh
      · exact absurd hh.1 (Set.disjoint_left.mp hAB ha₂A)
      · exact hh
    have hb₁mem : b₁ ∈ R₁ := List.mem_of_mem_getLast? hr1.isPathFrom.2.2
    have hb₂mem : b₂ ∈ R₂ := List.mem_of_mem_getLast? hr2.isPathFrom.2.2
    have hedge : G.Adj b₁ b₂ := (hadjst b₁ hb₁mem b₂ hb₂mem).mpr (Or.inr ⟨rfl, rfl⟩)
    refine hb₂Y.2 ⟨hb₂B, fun hx => ?_⟩
    have hstep' : (G.induce (B ∪ C)).Adj ⟨b₂, hx⟩ ⟨b₁, Or.inl hb₁B⟩ := hedge.symm
    exact hstep'.reachable.trans (hb₁X.2 (Or.inl hb₁B))
  -- (b) every vertex of `B ∪ C` reaches `b0`
  have key : ∀ (x : V) (hx : x ∈ B ∪ C),
      (G.induce (B ∪ C)).Reachable ⟨x, hx⟩ ⟨b0, hb0S⟩ := by
    intro x hx
    rcases hx with hxB | hxC
    · exact hBreach x hxB
    · obtain ⟨a', P, b', hr, hmem⟩ := hrung x (Or.inr hxC)
      obtain ⟨hsub, hconn, hbtail, hsplit⟩ := rung_tail hAB hr
      have hxa : x ≠ a' := by
        intro hh
        exact (Set.disjoint_left.mp hAC hr.left_mem) (hh ▸ hxC)
      have hxtail : x ∈ P.tail := hsplit x hmem hxa
      have hreach : (G.induce {v : V | v ∈ P.tail}).Reachable ⟨x, hxtail⟩ ⟨b', hbtail⟩ :=
        hconn ⟨x, hxtail⟩ ⟨b', hbtail⟩
      have hmono := reachable_induce_mono (G := G) (S := {v : V | v ∈ P.tail}) (X := B ∪ C)
        (fun w hw => hsub w hw) hxtail hbtail hreach
      exact hmono.trans (hBreach b' hr.right_mem)
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  exact (key u hu).trans (key v hv).symm

/-- If `F` has no neighbour in the strip, then a vertex with a neighbour in the strip is not in `F`.
-/
theorem not_mem_of_adj_strip {G : SimpleGraph V} {A C B F : Set V}
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C)) {x y : V} (hy : y ∈ A ∪ B ∪ C)
    (hadj : G.Adj x y) : x ∉ F := fun hx => hFanti hx hy hadj

/-- Let `F` be a connected set outside the strip and anticomplete to it. If a left star `a₀` and a
right star `b₀` each have a neighbour in `F`, and `A` and `B` are nonempty, then there is a banister
from `a₀` to `b₀` with interior in `F`. -/
theorem exists_banister_through_connected_set {G : SimpleGraph V} {A C B F : Set V} {a₀ b₀ : V}
    (hFout : ∀ v ∈ F, v ∉ A ∪ B ∪ C)
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C)) (hFconn : ConnectedSet G F)
    (hLS : IsLeftStar G A C B a₀) (hRS : IsRightStar G A C B b₀)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (ha₀F : ∃ f ∈ F, G.Adj a₀ f) (hb₀F : ∃ f ∈ F, G.Adj b₀ f) :
    ∃ R₀ : List V, IsBanister G A C B a₀ R₀ b₀ ∧ (∀ w ∈ interior R₀, w ∈ F) := by
  obtain ⟨x, hx⟩ := hAne
  obtain ⟨y, hy⟩ := hBne
  have ha₀ : a₀ ∉ F := not_mem_of_adj_strip hFanti (Or.inl (Or.inl hx)) (hLS.complete x hx)
  have hb₀ : b₀ ∉ F := not_mem_of_adj_strip hFanti (Or.inl (Or.inr hy)) (hRS.complete y hy)
  obtain ⟨p, hp, hint⟩ :=
    exists_path_interior_in hFconn ha₀F hb₀F
  refine ⟨p, ⟨hp, ?_, hLS, hRS, ?_⟩, hint⟩
  · intro w hw
    by_cases hwa : w = a₀
    · exact hwa ▸ hLS.notMem
    by_cases hwb : w = b₀
    · exact hwb ▸ hRS.notMem
    · exact hFout w
        (hint w ((mem_interior_iff_of_pathFrom hp).mpr ⟨hw, hwa, hwb⟩))
  · intro w hw z hz
    exact hFanti (hint w hw) hz
end PaperLib.PerfectGraph
