/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Connectivity facts for strips

This file proves three routine facts used in the region analysis: `B ∪ C` is connected, every vertex
of `A` has a neighbour in `B ∪ C`, and no vertex outside a component has a neighbour in it.

## Main results

* `connectedSet_far_side`: `B ∪ C` is connected
* `exists_far_neighbour_of_mem_left`: every vertex of `A` sees `B ∪ C`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A singleton is connected. -/
theorem connectedSet_singleton (G : SimpleGraph V) (v : V) :
    ConnectedSet G ({v} : Set V) := by
  intro a b
  exact (Subtype.ext (a.2.trans b.2.symm) ▸ SimpleGraph.Reachable.refl a)

/-- The vertex set of a path is connected. -/
theorem connectedSet_vertices_of_isPathList :
    ∀ p : List V, IsPathList G p → ConnectedSet G {v : V | v ∈ p} := by
  intro p
  induction p with
  | nil => intro h; exact absurd rfl h.1
  | cons a q ih =>
    intro h
    rcases eq_or_ne q [] with rfl | hq
    · have he : {v : V | v ∈ [a]} = ({a} : Set V) := by ext x; simp
      rw [he]
      exact connectedSet_singleton G a
    · have hqlen : 0 < q.length := List.length_pos_of_ne_nil hq
      have hq' : IsPathList G q := by
        have hd := isPathList_drop h (k := 1) (by simp only [List.length_cons]; omega)
        simpa only [List.drop_succ_cons, List.drop_zero] using hd
      have hadj : G.Adj a (q[0]'hqlen) := by
        have := path_adj_succ h (i := 0) (by simp only [List.length_cons]; omega)
        simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using this
      have he : {v : V | v ∈ a :: q} = {v : V | v ∈ q} ∪ ({a} : Set V) := by
        ext x; simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union,
          Set.mem_singleton_iff]; tauto
      rw [he]
      exact connectedSet_union_singleton (ih hq')
        ⟨q[0]'hqlen, List.getElem_mem hqlen, hadj⟩

/-- A walk of `G|X` lifts to `G|Y` whenever `X ⊆ Y`. -/
private theorem reachable_mono {X Y : Set V} (hXY : X ⊆ Y) {x y : V} (hx : x ∈ X) (hy : y ∈ X)
    (hr : (G.induce X).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    (G.induce Y).Reachable ⟨x, hXY hx⟩ ⟨y, hXY hy⟩ := by
  obtain ⟨w⟩ := hr
  exact ⟨SimpleGraph.Walk.map
    (⟨fun z => ⟨z.1, hXY z.2⟩, fun {_ _} hab => hab⟩ : (G.induce X) →g (G.induce Y)) w⟩

/-- The head of a repetition-free list does not occur in its tail. -/
private theorem head_not_mem_tail {p : List V} (hnd : p.Nodup) (hne : p ≠ [])
    {a : V} (ha : p.head? = some a) : a ∉ p.tail := by
  have hh : p.head hne = a := by
    have := List.head?_eq_some_head hne
    rw [ha] at this
    exact (Option.some_injective _ this).symm
  have hcons : p.head hne :: p.tail = p := List.cons_head_tail hne
  rw [← hcons] at hnd
  have := (List.nodup_cons.mp hnd).1
  rwa [hh] at this

/-- The tail of a rung `a`-`P`-`b` lies in `B ∪ C` and is connected. -/
private theorem rung_tail {A C B : Set V} {a b : V} {P : List V}
    (hAB : Disjoint A B)
    (hr : IsRungOfStrip G A C B a P b) :
    (∀ w ∈ P.tail, w ∈ B ∪ C) ∧ ConnectedSet G {v : V | v ∈ P.tail} ∧
      b ∈ P.tail ∧ (∀ w ∈ P, w ≠ a → w ∈ P.tail) := by
  obtain ⟨hP, haA, hbB, _, _, hCint⟩ := hr
  have ⟨⟨hne, hnd, _⟩, hhead, hlast⟩ := hP
  have hanot : a ∉ P.tail := head_not_mem_tail hnd hne hhead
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
    refine hsplit b (mem_of_getLast?_eq_some hlast) ?_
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
  exact connectedSet_vertices_of_isPathList P.tail htail

/-- In a step-connected strip, every vertex of `A` has a neighbour in `B ∪ C`. The rung through it
reaches `B` with interior in `C`. -/
theorem exists_far_neighbour_of_mem_left {A C B : Set V} (h : StepConnected G A C B) :
    ∀ a ∈ A, ∃ x ∈ B ∪ C, G.Adj a x := by
  obtain ⟨⟨hAB, _, _⟩, -, hrung, -, -⟩ := h
  intro a ha
  obtain ⟨a', P, b', hr, hmem⟩ := hrung a (Or.inl (Or.inl ha))
  have haa : a = a' := hr.eq_left a hmem ha
  subst haa
  obtain ⟨hsub, -, hbtail, hsplit⟩ := rung_tail hAB hr
  have hP := hr.isPathFrom
  have hlen : 2 ≤ P.length := by
    have hpos : 0 < P.tail.length := List.length_pos_of_mem hbtail
    rw [List.length_tail] at hpos
    omega
  have hadj : G.Adj (P[0]'(by omega)) (P[1]'(by omega)) :=
    path_adj_succ hP.1 (i := 0) (by omega)
  have h0 : P[0]'(by omega) = a := getElem_zero_of_head? hP.2.1 (by omega)
  refine ⟨P[1]'(by omega), hsub _ ?_, by rw [← h0]; exact hadj⟩
  refine hsplit _ (List.getElem_mem (by omega)) ?_
  intro hcon
  have := path_ne_of_ne_index hP.1 (i := 1) (j := 0) (by omega) (by omega) (by omega)
  exact this (by rw [hcon, h0])

/-- In a step-connected strip, `B ∪ C` is connected. Every vertex of `C` lies on a rung whose tail
reaches `B`, and `B` is connected inside `B ∪ C` by the second step-connectedness condition. -/
theorem connectedSet_far_side {A C B : Set V} (h : StepConnected G A C B) :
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
    have hb₁mem : b₁ ∈ R₁ := mem_of_getLast?_eq_some hr1.isPathFrom.2.2
    have hb₂mem : b₂ ∈ R₂ := mem_of_getLast?_eq_some hr2.isPathFrom.2.2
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
      have hmono := reachable_mono (G := G) (X := {v : V | v ∈ P.tail}) (Y := B ∪ C)
        (fun w hw => hsub w hw) hxtail hbtail hreach
      exact hmono.trans (hBreach b' hr.right_mem)
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  exact (key u hu).trans (key v hv).symm

/-- No vertex of `S` outside a component `F` of `S` has a neighbour in `F`. -/
theorem component_no_outside_neighbour [Finite V] {S F : Set V}
    (hF : IsComponent G S F) {v : V} (hvS : v ∈ S) (hvF : v ∉ F) :
    ∀ f ∈ F, ¬ G.Adj v f := by
  have := Fintype.ofFinite V
  intro f hf hadj
  have hconn : ConnectedSet G (F ∪ {v}) :=
    connectedSet_union_singleton hF.2.1 ⟨f, hf, hadj⟩
  have := hF.2.2 (F ∪ {v}) Set.subset_union_left
    (Set.union_subset hF.1 (Set.singleton_subset_iff.mpr hvS)) hconn
  exact hvF (this ▸ (Or.inr rfl : v ∈ F ∪ {v}))

end PaperLib.PerfectGraph
