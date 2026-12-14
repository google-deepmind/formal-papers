/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A six-vertex subdivision of `K₄` is degenerate

A bipartite subdivision of `K₄` needs at least six vertices, since each triangle of `K₄` must have a
subdivided edge. With six vertices, two edges of `K₄` are subdivided once each, and they must be
disjoint so that every triangle becomes an even cycle. This file shows that such a subdivision is a
degenerate appearance.

## Main results

* `degenerateAppearance_of_six_vertices`: the degenerate case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- In a 6-vertex bipartite graph with four branch-vertices, no three branch-vertices share a
colour. -/
private theorem no_three_same_color_of_six_vertices {W : Type*} [Fintype W] (H : SimpleGraph W)
    (color : H.Coloring (Fin 2)) (hcard : Fintype.card W = 6)
    (x y z q : W) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hbranch' : branchVertices H = ({x, y, z, q} : Set W))
    (hcxy : color x = color y) (hcxz : color x = color z) : False := by
  classical
  let A : Set W := {x, y, z}
  have hAcard : A.ncard = 3 := by simp [A, hxy, hxz, hyz]
  have hxbranch : x ∈ branchVertices H := by rw [hbranch']; simp
  have hybranch : y ∈ branchVertices H := by rw [hbranch']; simp
  have hzbranch : z ∈ branchVertices H := by rw [hbranch']; simp
  have hdisj (r : W) (hcr : color r = color x) : Disjoint A (H.neighborSet r) := by
    rw [Set.disjoint_left]
    intro w hwA hwr
    have hcw : color w = color x := by
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hwA
      rcases hwA with rfl | rfl | rfl
      · exact rfl
      · exact hcxy.symm
      · exact hcxz.symm
    exact color.valid hwr (hcr.trans hcw.symm)
  have neighbor_eq_three (r : W) (hcr : color r = color x)
      (hrbranch : r ∈ branchVertices H) : (H.neighborSet r).ncard = 3 := by
    have hr3 : 3 ≤ (H.neighborSet r).ncard := mem_branchVertices_iff.mp hrbranch
    have hu : (A ∪ H.neighborSet r).ncard ≤ (Set.univ : Set W).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard,
      Set.ncard_union_eq (hdisj r hcr) (Set.toFinite _) (Set.toFinite _), hAcard] at hu
    omega
  have union_eq_univ (r : W) (hcr : color r = color x)
      (hrbranch : r ∈ branchVertices H) : A ∪ H.neighborSet r = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard,
      Set.ncard_union_eq (hdisj r hcr) (Set.toFinite _) (Set.toFinite _), hAcard,
      neighbor_eq_three r hcr hrbranch]
  have hNx : (H.neighborSet x).ncard = 3 := neighbor_eq_three x rfl hxbranch
  have hNxq : H.neighborSet x ⊆ ({q} : Set W) := by
    intro w hw
    have hwA : w ∉ A := fun hwA => Set.disjoint_left.mp (hdisj x rfl) hwA hw
    have hwy : H.Adj y w := by
      have hu := union_eq_univ y hcxy.symm hybranch
      have : w ∈ A ∪ H.neighborSet y := by rw [hu]; simp
      exact this.resolve_left hwA
    have hwz : H.Adj z w := by
      have hu := union_eq_univ z hcxz.symm hzbranch
      have : w ∈ A ∪ H.neighborSet z := by rw [hu]; simp
      exact this.resolve_left hwA
    have hwbranch : w ∈ branchVertices H := by
      rw [mem_branchVertices_iff]
      have hsub : ({x, y, z} : Set W) ⊆ H.neighborSet w := by
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · exact hw.symm
        · exact hwy.symm
        · exact hwz.symm
      rw [← hAcard]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hbranch'] at hwbranch
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwbranch
    rcases hwbranch with rfl | rfl | rfl | hq
    · exact absurd hwA (by simp [A])
    · exact absurd hwA (by simp [A])
    · exact absurd hwA (by simp [A])
    · exact hq
  have hle : (H.neighborSet x).ncard ≤ ({q} : Set W).ncard :=
    Set.ncard_le_ncard hNxq (Set.toFinite _)
  simp only [Set.ncard_singleton] at hle
  omega

/-- In a 6-vertex bipartite graph, any two oppositely coloured branch-vertices are adjacent. -/
private theorem adj_of_opposite_color_of_six_vertices {W : Type*} [Fintype W] (H : SimpleGraph W)
    (color : H.Coloring (Fin 2)) (hcard : Fintype.card W = 6) {x y : W}
    (hx : x ∈ branchVertices H) (hy : y ∈ branchVertices H) (hxy : color x ≠ color y) :
    H.Adj x y := by
  classical
  let S : Set W := {w | color w = color x}
  let T : Set W := {w | color w ≠ color x}
  have hyT : y ∈ T := fun heq => hxy heq.symm
  have hdisj : Disjoint S T := by rw [Set.disjoint_left]; simp [S, T]
  have hST : S ∪ T = Set.univ := by
    ext w
    by_cases hw : color w = color x <;> simp [S, T, hw]
  have hNxT : H.neighborSet x ⊆ T := fun _ hw => color.valid hw.symm
  have hNyS : H.neighborSet y ⊆ S := by
    intro w hw
    have hp := color.valid hw
    simp only [S, Set.mem_ofPred_eq, Fin.ext_iff] at hxy hp ⊢
    omega
  have hT3 : 3 ≤ T.ncard :=
    le_trans (mem_branchVertices_iff.mp hx) (Set.ncard_le_ncard hNxT (Set.toFinite _))
  have hS3 : 3 ≤ S.ncard :=
    le_trans (mem_branchVertices_iff.mp hy) (Set.ncard_le_ncard hNyS (Set.toFinite _))
  have hsum : S.ncard + T.ncard = 6 := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hST,
      Set.ncard_univ, Nat.card_eq_fintype_card, hcard]
  have hTcard : T.ncard = 3 := by omega
  have heq : H.neighborSet x = T := by
    apply Set.eq_of_subset_of_ncard_le hNxT
    rw [hTcard]
    exact mem_branchVertices_iff.mp hx
  exact (SimpleGraph.mem_neighborSet H x y).mp (heq ▸ hyT)

/-- A 6-vertex bipartite graph with four branch-vertices has a degenerate `K₄` appearance. -/
private theorem bipartite_six_four_branches_cycle
    {W : Type*} [Fintype W] (H : SimpleGraph W)
    (a b c d : W) (hnd : [a, b, c, d].Nodup)
    (hbranch : branchVertices H = ({a, b, c, d} : Set W))
    (hbip : H.IsBipartite) (hcard : Fintype.card W = 6) :
    DegenerateK4Appearance H := by
  classical
  obtain ⟨color⟩ := hbip
  have hab : a ≠ b := by rintro rfl; simp at hnd
  have hac : a ≠ c := by rintro rfl; simp at hnd
  have had : a ≠ d := by rintro rfl; simp at hnd
  have hbc : b ≠ c := by rintro rfl; simp at hnd
  have hbd : b ≠ d := by rintro rfl; simp at hnd
  have hcd : c ≠ d := by rintro rfl; simp at hnd
  have hb_abdc : branchVertices H = ({a, b, d, c} : Set W) := by
    rw [hbranch]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hb_acdb : branchVertices H = ({a, c, d, b} : Set W) := by
    rw [hbranch]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hb_bcda : branchVertices H = ({b, c, d, a} : Set W) := by
    rw [hbranch]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have ntabc : ¬ (color a = color b ∧ color a = color c) :=
    fun h => no_three_same_color_of_six_vertices H color hcard a b c d hab hac hbc hbranch h.1 h.2
  have ntabd : ¬ (color a = color b ∧ color a = color d) :=
    fun h => no_three_same_color_of_six_vertices H color hcard a b d c hab had hbd hb_abdc h.1 h.2
  have ntacd : ¬ (color a = color c ∧ color a = color d) :=
    fun h => no_three_same_color_of_six_vertices H color hcard a c d b hac had hcd hb_acdb h.1 h.2
  have ntbcd : ¬ (color b = color c ∧ color b = color d) :=
    fun h => no_three_same_color_of_six_vertices H color hcard b c d a hbc hbd hcd hb_bcda h.1 h.2
  have hcases :
      (color a = color b ∧ color c = color d ∧ color a ≠ color c) ∨
      (color a = color c ∧ color b = color d ∧ color a ≠ color b) ∨
      (color a = color d ∧ color b = color c ∧ color a ≠ color b) := by
    simp only [Fin.ext_iff] at ntabc ntabd ntacd ntbcd ⊢
    omega
  have mkCycle : ∀ p q r s : W, [p, q, r, s].Nodup →
      branchVertices H ⊆ {p, q, r, s} →
      p ∈ branchVertices H → q ∈ branchVertices H → r ∈ branchVertices H → s ∈ branchVertices H →
      color p = color r → color q = color s → color p ≠ color q → DegenerateK4Appearance H := by
    intro p q r s hnd' hsub hp hq hr hs hpr hqs hpq
    exact ⟨p, q, r, s, hnd',
      adj_of_opposite_color_of_six_vertices H color hcard hp hq hpq,
      adj_of_opposite_color_of_six_vertices H color hcard hq hr (by simpa [hpr] using hpq.symm),
      adj_of_opposite_color_of_six_vertices H color hcard hr hs (by simpa [hpr, hqs] using hpq),
      adj_of_opposite_color_of_six_vertices H color hcard hs hp (by simpa [hqs] using hpq.symm),
      hsub⟩
  have ha : a ∈ branchVertices H := hbranch ▸ by simp
  have hb : b ∈ branchVertices H := hbranch ▸ by simp
  have hc : c ∈ branchVertices H := hbranch ▸ by simp
  have hd : d ∈ branchVertices H := hbranch ▸ by simp
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact mkCycle a c b d (by simp [hab, hac, had, hbc, hbd, hcd, Ne.symm])
      (by rw [hbranch]; intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
          rcases hw with rfl | rfl | rfl | rfl <;> simp)
      ha hc hb hd h1 h2 h3
  · exact mkCycle a b c d hnd (by rw [hbranch]) ha hb hc hd h1 h2 h3
  · exact mkCycle a b d c (by simp [hab, hac, had, hbc, hbd, hcd, Ne.symm])
      (by rw [hbranch]; intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
          rcases hw with rfl | rfl | rfl | rfl <;> simp)
      ha hb hd hc h1 h2 h3

/-- If `J` is isomorphic to `K₄` and `H` is a bipartite subdivision of `J` with exactly six
vertices, then `(J, H)` is a degenerate appearance. -/
theorem degenerateAppearance_of_six_vertices
    {U W : Type*} [Finite U] [Finite W]
    (J : SimpleGraph U) (H : SimpleGraph W)
    (hJ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (hH : IsBipartiteSubdivision J H)
    (hcard : Nat.card W = 6) :
    DegenerateAppearance J H := by
  have := Fintype.ofFinite W
  have := Fintype.ofFinite U
  classical
  obtain ⟨e⟩ := hJ
  obtain ⟨⟨ι, T, hι, htrack, hlen, hrev, hdisjint, hnew, hcover, hedges⟩, hbip⟩ := hH
  have hconn : IsKConnected J 3 :=
    isKConnected_of_iso e.symm k4_three_connected
  have hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hconn
  have hrange : Set.range ι = branchVertices H := by
    apply Set.Subset.antisymm
    · exact range_subset_branchVertices hι htrack hlen hdisjint hnew hdeg
    · exact branchVertices_subset_range htrack hrev hdisjint hcover hedges
  let a := ι (e.symm 0)
  let b := ι (e.symm 1)
  let c := ι (e.symm 2)
  let d := ι (e.symm 3)
  have hnd : [a, b, c, d].Nodup := by
    have hfin : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
    simpa [a, b, c, d] using hfin.map (hι.comp e.symm.injective)
  have hrange' : Set.range ι = ({a, b, c, d} : Set W) := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨i, rfl⟩ := e.symm.surjective u
      fin_cases i <;> simp [a, b, c, d]
    · intro hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨e.symm 0, rfl⟩
      · exact ⟨e.symm 1, rfl⟩
      · exact ⟨e.symm 2, rfl⟩
      · exact ⟨e.symm 3, rfl⟩
  refine Or.inl ⟨⟨e⟩, bipartite_six_four_branches_cycle H a b c d hnd ?_ hbip
    (Nat.card_eq_fintype_card.symm.trans hcard)⟩
  rw [← hrange, hrange']

end PaperLib.PerfectGraph
