/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndsFromVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.NonlocalPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.AnyVertexType
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.BranchEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.NonlocalPairTransfer
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.DifferentTraversals
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.FromBranchOutcome
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A broad choice has a traversal, without distinct ends

This file proves that every broad choice of rungs has a traversal, without assuming that the two
ends `f₁` and `fn` of the path with vertex set `F` are distinct. The file on unique traversals uses
this result and adds uniqueness when the ends are distinct. The broad choice gives two attachments
in strips of edges with no common end, which are not local, so the result on paths with nonlocal
attachments applies to the line graph formed by the choice. Its first outcome would give a
nondegenerate appearance of a `J`-enlargement, which the hypothesis excludes. In its branch outcome,
the branch belongs to an edge `ij`, and the path is all of `F` by minimality. The first subcase is
excluded by broadness, and the other three give the conditions of a traversal.

## Main results

* `exists_traversal_of_broadChoice`: a broad choice has a traversal

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*}

/-- Two vertices lying in the strips of two disjoint edges of `J` form a non-local pair. -/
private theorem pair_not_local {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
    {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {a b c d : U} (hab : J.Adj a b) (hcd : J.Adj c d) (hnd : [a, b, c, d].Nodup)
    {x y : V} (hx : x ∈ S a b) (hy : y ∈ S c d) :
    ¬ LocalForStripSystem J S N ({x, y} : Set V) := by
  classical
  have hedge : s(a, b) ≠ s(c, d) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> simp at hnd
  rintro (⟨w, hw⟩ | ⟨u, v, huv, hsub⟩)
  · have hxw : x ∈ N w := hw (by simp)
    have hyw : y ∈ N w := hw (by simp)
    have hwab : w = a ∨ w = b := by
      by_contra hc
      push Not at hc
      have h0 : x ∈ S a b ∩ N w := ⟨hx, hxw⟩
      rw [strip_inter_N_eq_empty hSN hab hc.1 hc.2] at h0
      exact h0
    have hwcd : w = c ∨ w = d := by
      by_contra hc
      push Not at hc
      have h0 : y ∈ S c d ∩ N w := ⟨hy, hyw⟩
      rw [strip_inter_N_eq_empty hSN hcd hc.1 hc.2] at h0
      exact h0
    rcases hwab with rfl | rfl <;> rcases hwcd with h | h <;> subst h <;> simp at hnd
  · exact hedge ((edge_eq_of_mem_strips hSN huv hab (hsub (by simp))
        hx).symm.trans
      (edge_eq_of_mem_strips hSN huv hcd (hsub (by simp)) hy))

/-- In a 3-connected graph every vertex has a neighbour outside any prescribed pair. -/
private theorem exists_adj_ne₂ [Finite U] {J : SimpleGraph U} (hJ : IsKConnected J 3) (a b c : U) :
    ∃ w : U, J.Adj a w ∧ w ≠ b ∧ w ≠ c := by
  have := Fintype.ofFinite U
  classical
  have h3 : 3 ≤ (J.neighborSet a).ncard :=
    three_le_degree_of_three_connected J hJ a
  by_contra hcon
  push Not at hcon
  have hsub : J.neighborSet a ⊆ ({b, c} : Set U) := by
    intro w hw
    by_cases hb : w = b
    · exact Or.inl hb
    · exact Or.inr (hcon w hw hb)
  have hle : (J.neighborSet a).ncard ≤ ({b, c} : Set U).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have : ({b, c} : Set U).ncard ≤ 2 := by
    refine le_trans (Set.ncard_insert_le _ _) ?_
    simp [Set.ncard_singleton]
  omega

/-- Off the rung `R i j`, the path `Q` attaches in one of two shapes: its ends see the two end sets,
or its first end sees `Nc b1` and its second end sees a vertex of the rung other than `r1`. -/
private theorem attachment_shapes_off_rung {V U : Type*} [Finite V] [Finite U] {G : SimpleGraph V}
    {R : U → U → List V} {n : ℕ} {K : Set V} {Nc : Fin n → Set V} {Q : List V} {p1 p2 : V}
    (hQ : IsPathFrom G Q p1 p2) {b1 b2 : Fin n} {Rline : List V} {r1 r2 : V}
    (hcases : ((∀ x ∈ Nc b1 \ {r1}, G.Adj p1 x) ∧ (∃ x ∈ {y : V | y ∈ Rline} \ {r1}, G.Adj p2 x) ∧
      ∀ x ∈ Q, ∀ y ∈ K, y ≠ r1 → G.Adj x y → x = p1 ∧ y ∈ Nc b1 \ {r1} ∨ x = p2 ∧ y ∈ {z :
      V | z ∈ Rline} \ {r1}) ∨ (∀ x ∈ Nc b1 \ {r1}, G.Adj p1 x) ∧ (∀ x ∈ Nc b2 \ {r2},
      G.Adj p2 x) ∧ (∀ x ∈ Q, ∀ y ∈ K, G.Adj x y → x = p1 ∧ y ∈ Nc b1 \ {r1} ∨ x = p2 ∧
      y ∈ Nc b2 \ {r2} ∨ x = p1 ∧ y = r1 ∨ x = p2 ∧ y = r2) ∧ (Even (pathLength Q) ↔
      Even (pathLength Rline)) ∨ p1 = p2 ∧ (∀ x ∈ (Nc b1 ∪ Nc b2) \ {r1, r2}, G.Adj p1 x) ∧
      (∀ y ∈ K, G.Adj p1 y → y ∈ Nc b1 ∪ Nc b2 ∪ {z : V | z ∈ Rline}) ∧ Even (pathLength Rline) ∨
      r1 = r2 ∧ (∀ x ∈ Nc b1 \ {r1}, G.Adj p1 x) ∧ (∀ x ∈ Nc b2 \ {r2}, G.Adj p2 x) ∧ (∀ x ∈ Q,
      ∀ y ∈ K, y ≠ r1 → G.Adj x y → x = p1 ∧ y ∈ Nc b1 \ {r1} ∨ x = p2 ∧ y ∈ Nc b2 \ {r2}) ∧
      Even (pathLength Q)) {i j : U} (hRlineEq : {x : V | x ∈ Rline} = {x : V | x ∈ R i j})
    (hnr1 : ∀ y ∉ R i j, y ≠ r1) (hnr2 : ∀ y ∉ R i j, y ≠ r2) :
    ((∀ x ∈ Nc b1, x ∉ R i j → G.Adj p1 x) ∧ (∀ x ∈ Nc b2, x ∉ R i j → G.Adj p2 x) ∧ ∀ x ∈ Q,
      ∀ y ∈ K, y ∉ R i j → G.Adj x y → x = p1 ∧ y ∈ Nc b1 ∨ x = p2 ∧ y ∈ Nc b2) ∨ (∀ x ∈ Nc b1,
      x ∉ R i j → G.Adj p1 x) ∧ (∃ z ∈ R i j, z ≠ r1 ∧ G.Adj p2 z) ∧ ∀ x ∈ Q, ∀ y ∈ K,
      y ≠ r1 → G.Adj x y → x = p1 ∧ y ∈ Nc b1 ∨ x = p2 ∧ y ∈ R i j := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  rcases hcases with hA | hB | hC | ⟨-, hDp1, hDp2, hDQ, -⟩
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · intro x hx hxn
      exact hA.1 x ⟨hx, hnr1 x hxn⟩
    · obtain ⟨z, hz, hadj⟩ := hA.2.1
      have hzR : z ∈ R i j := by
        have hz1 : z ∈ {y : V | y ∈ Rline} := hz.1
        rw [hRlineEq] at hz1
        exact hz1
      exact ⟨z, hzR, hz.2, hadj⟩
    · intro x hxQ y hyK hyr hadj
      rcases hA.2.2 x hxQ y hyK hyr hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2.1⟩
      · refine Or.inr ⟨h1, ?_⟩
        have h3 : y ∈ {z : V | z ∈ Rline} := h2.1
        rw [hRlineEq] at h3
        exact h3
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · intro x hx hxn
      exact hB.1 x ⟨hx, hnr1 x hxn⟩
    · intro x hx hxn
      exact hB.2.1 x ⟨hx, hnr2 x hxn⟩
    · intro x hxQ y hyK hyn hadj
      rcases hB.2.2.1 x hxQ y hyK hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2.1⟩
      · exact Or.inr ⟨h1, h2.1⟩
      · exact absurd h2 (hnr1 y hyn)
      · exact absurd h2 (hnr2 y hyn)
  · have hQsingle : ∀ z ∈ Q, z = p1 :=
      eq_of_mem_of_ends_eq hQ hC.1
    refine Or.inl ⟨?_, ?_, ?_⟩
    · intro x hx hxn
      refine hC.2.1 x ⟨Or.inl hx, ?_⟩
      rintro (hc | hc)
      · exact hnr1 x hxn hc
      · exact hnr2 x hxn hc
    · intro x hx hxn
      rw [← hC.1]
      refine hC.2.1 x ⟨Or.inr hx, ?_⟩
      rintro (hc | hc)
      · exact hnr1 x hxn hc
      · exact hnr2 x hxn hc
    · intro x hxQ y hyK hyn hadj
      have hxp : x = p1 := hQsingle x hxQ
      rw [hxp] at hadj
      rcases hC.2.2.1 y hyK hadj with h | h
      · rcases h with h | h
        · exact Or.inl ⟨hxp, h⟩
        · refine Or.inr ⟨?_, h⟩
          rw [hxp, hC.1]
      · exfalso
        refine hyn ?_
        have h3 : y ∈ {z : V | z ∈ Rline} := h
        rw [hRlineEq] at h3
        exact h3
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · intro x hx hxn
      exact hDp1 x ⟨hx, hnr1 x hxn⟩
    · intro x hx hxn
      exact hDp2 x ⟨hx, hnr2 x hxn⟩
    · intro x hxQ y hyK hyn hadj
      rcases hDQ x hxQ y hyK (hnr1 y hyn) hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2.1⟩
      · exact Or.inr ⟨h1, h2.1⟩

/-- The second attachment shape, where the second end of `Q` sees a vertex of the rung `R i j` other
than `r1`, contradicts broadness. So this case is impossible. -/
private theorem false_of_second_end_on_rung {V U : Type*} [Finite V] [Finite U] {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {F : Set V} {f₁ fn : V} {R : U → U → List V} {e1 e2 e3 e4 : U} (hE1 : J.Adj e1 e2)
    (hE2 : J.Adj e3 e4) (hnd4 : [e1, e2, e3, e4].Nodup) {x1 : V}
    (hx1X : x1 ∈ attachments G F (stripSystemVertices J S)) (hx1R : x1 ∈ R e1 e2) {x2 : V}
    (hx2X : x2 ∈ attachments G F (stripSystemVertices J S)) (hx2R : x2 ∈ R e3 e4)
    (hRfam : ∀ (u v : U), J.Adj u v → IsUVRung G J S N u v (R u v)) {n : ℕ} {K : Set V}
    (hmemK : ∀ (a b : U), J.Adj a b → ∀ z ∈ R a b, z ∈ K) (hx1S : x1 ∈ S e1 e2)
    (hx2S : x2 ∈ S e3 e4) {Nc : Fin n → Set V} {Q : List V} {p1 p2 : V} {b1 : Fin n}
    {Rline : List V} {r1 r2 : V} {i j : U} (hij : J.Adj i j) (hNc1 : Nc b1 ⊆ N i)
    (hhead1 : ∀ (w : U), J.Adj i w → ∃ r ∈ R i w, r ∈ N i ∧ r ∈ Nc b1)
    (hRlineEq : {x : V | x ∈ Rline} = {x : V | x ∈ R i j}) (hr1ij : r1 ∈ R i j) (hr2ij : r2 ∈ R i j)
    (huniq1 : ∀ z ∈ R i j, z ∈ N i → z = r1) (huniq2 : ∀ z ∈ R i j, z ∈ N j → z = r2)
    (hnotij : ∀ (a b : U), J.Adj a b → s(a, b) ≠ s(i, j) → ∀ z ∈ R a b, z ∉ R i j)
    (hQfromPair : ∀ (y1 y2 : V), y1 ∈ stripSystemVertices J S → y2 ∈ stripSystemVertices J S →
      (∃ f ∈ {z : V | z ∈ Q}, G.Adj y1 f) → (∃ f ∈ {z : V | z ∈ Q},
      G.Adj y2 f) → ¬LocalForStripSystem J S N {y1, y2} → {z : V | z ∈ Q} = F)
    (hnr1 : ∀ y ∉ R i j, y ≠ r1) (hnr2 : ∀ y ∉ R i j, y ≠ r2)
    (hA1 : ∀ x ∈ Nc b1, x ∉ R i j → G.Adj p1 x) {w : U} (hiw : J.Adj i w) (hwj : w ≠ j) {w' : U}
    (hw'i : w' ≠ i) (hw'w : w' ≠ w) {s1 : V} (hs1R : s1 ∈ R i w) (hs1N : s1 ∈ N i) {s2 : V}
    (hiwne : s(i, w) ≠ s(i, j)) (hjw'ne : s(j, w') ≠ s(i, j)) (hs1nij : s1 ∉ R i j)
    (hs2nij : s2 ∉ R i j) (hs1S : s1 ∈ S i w) (hs1V : s1 ∈ stripSystemVertices J S)
    (hp1Q : p1 ∈ {z : V | z ∈ Q}) (hp2Q : p2 ∈ {z : V | z ∈ Q}) (hs1adj : G.Adj s1 p1)
    (hex : ∃ z ∈ R i j, z ≠ r1 ∧ G.Adj p2 z)
    (hedgesA : ∀ x ∈ Q, ∀ y ∈ K, y ≠ r1 → G.Adj x y → x = p1 ∧ y ∈ Nc b1 ∨ x = p2 ∧ y ∈ R i j) :
    ∃ (p : U) (q : U), IsTraversal G J N F f₁ fn R p q := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  -- this shape contradicts broadness
  exfalso
  obtain ⟨z, hzij, hzr1, hzadj⟩ := hex
  have hzS : z ∈ S i j := rung_subset_strip (hRfam i j hij) z hzij
  have hzV : z ∈ stripSystemVertices J S :=
    strip_subset_vertices hij hzS
  have hnl : ¬ LocalForStripSystem J S N ({s1, z} : Set V) := by
    rintro (⟨c, hc⟩ | ⟨u, v, huv, hc⟩)
    · have hs1c : s1 ∈ N c := hc (by simp)
      have hzc : z ∈ N c := hc (by simp)
      have hciw : c = i ∨ c = w := by
        by_contra hcon
        push Not at hcon
        have h0 : s1 ∈ S i w ∩ N c := ⟨hs1S, hs1c⟩
        rw [strip_inter_N_eq_empty hSN hiw hcon.1 hcon.2] at h0
        exact h0
      have hcij : c = i ∨ c = j := by
        by_contra hcon
        push Not at hcon
        have h0 : z ∈ S i j ∩ N c := ⟨hzS, hzc⟩
        rw [strip_inter_N_eq_empty hSN hij hcon.1 hcon.2] at h0
        exact h0
      rcases hciw with rfl | rfl
      · exact hzr1 (huniq1 z hzij hzc)
      · rcases hcij with h | h
        · exact hiw.ne h.symm
        · exact hwj h
    · exact hiwne ((edge_eq_of_mem_strips hSN huv hiw
        (hc (by simp)) hs1S).symm.trans
        (edge_eq_of_mem_strips hSN huv hij (hc (by simp)) hzS))
  have hQeqF : {z : V | z ∈ Q} = F :=
    hQfromPair s1 z hs1V hzV ⟨p1, hp1Q, hs1adj⟩ ⟨p2, hp2Q, hzadj.symm⟩ hnl
  -- every attachment of `F` in `K` lies in `N_i ∪ S_ij`
  have hall : ∀ (a b : U), J.Adj a b →
      ∀ y : V, y ∈ R a b → y ∈ attachments G F (stripSystemVertices J S) → i = a ∨ i = b := by
    intro a b hab y hyR hyX
    obtain ⟨-, f, hfF, hadj⟩ := hyX
    have hyS : y ∈ S a b := rung_subset_strip (hRfam a b hab) y hyR
    have hfQ : f ∈ Q := by
      rw [← hQeqF] at hfF
      exact hfF
    have hcase : y ∈ N i ∨ y ∈ S i j := by
      by_cases hyr : y = r1
      · refine Or.inr ?_
        rw [hyr]
        exact rung_subset_strip (hRfam i j hij) r1 hr1ij
      · rcases hedgesA f hfQ y (hmemK a b hab y hyR) hyr hadj.symm with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact Or.inl (hNc1 h2)
        · exact Or.inr (rung_subset_strip (hRfam i j hij) y h2)
    rcases hcase with h | h
    · by_contra hcon
      push Not at hcon
      have h0 : y ∈ S a b ∩ N i := ⟨hyS, h⟩
      rw [strip_inter_N_eq_empty hSN hab hcon.1 hcon.2] at h0
      exact h0
    · rcases Sym2.eq_iff.mp
        (edge_eq_of_mem_strips hSN hab hij hyS h) with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
  have h1 := hall e1 e2 hE1 x1 hx1R hx1X
  have h2 := hall e3 e4 hE2 x2 hx2R hx2X
  rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> subst h <;> simp at hnd4

/-- From the surviving symmetric attachment outcome off the rung `R i j`, builds a traversal of
`R` along either `(i, j)` or `(j, i)`. -/
private theorem exists_traversal_of_surviving_branch [Finite V] [Finite U]
    {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) {F : Set V}
    {P Q : List V} {f₁ fn p1 p2 : V}
    (hP : IsPathFrom G P f₁ fn) (hPF : F = {x : V | x ∈ P}) (hQ : IsPathFrom G Q p1 p2)
    (hp1F : p1 ∈ F) (hp2F : p2 ∈ F)
    {R : U → U → List V} (hRfam : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    {i j w w' : U} (hij : J.Adj i j) (hiw : J.Adj i w) (hwj : w ≠ j)
    (hjw' : J.Adj j w') (hw'i : w' ≠ i) (hw'w : w' ≠ w)
    {Nc1 Nc2 : Set V} (hNc1 : Nc1 ⊆ N i) (hNc2 : Nc2 ⊆ N j)
    (hhead1 : ∀ k : U, J.Adj i k → ∃ x : V, x ∈ R i k ∧ x ∈ N i ∧ x ∈ Nc1)
    (hhead2 : ∀ k : U, J.Adj j k → ∃ x : V, x ∈ R j k ∧ x ∈ N j ∧ x ∈ Nc2)
    {s1 s2 : V} (hs1S : s1 ∈ S i w) (hs2S : s2 ∈ S j w')
    (hs1V : s1 ∈ stripSystemVertices J S) (hs2V : s2 ∈ stripSystemVertices J S)
    (hs2Nc : s2 ∈ Nc2) (hs2nij : s2 ∉ R i j) (hs1adj : G.Adj s1 p1)
    (hQfromPair : ∀ y1 y2 : V, y1 ∈ stripSystemVertices J S → y2 ∈ stripSystemVertices J S →
      (∃ f ∈ ({z : V | z ∈ Q} : Set V), G.Adj y1 f) →
      (∃ f ∈ ({z : V | z ∈ Q} : Set V), G.Adj y2 f) →
      ¬ LocalForStripSystem J S N ({y1, y2} : Set V) → {z : V | z ∈ Q} = F)
    (hU1 : ∀ x ∈ Nc1, x ∉ R i j → G.Adj p1 x) (hU2 : ∀ x ∈ Nc2, x ∉ R i j → G.Adj p2 x)
    (hU3 : ∀ x ∈ Q, ∀ y ∈ (⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b}),
      y ∉ R i j → G.Adj x y → (x = p1 ∧ y ∈ Nc1) ∨ (x = p2 ∧ y ∈ Nc2)) :
    ∃ p q : U, IsTraversal G J N F f₁ fn R p q := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hp1Q : p1 ∈ ({z : V | z ∈ Q} : Set V) := List.mem_of_mem_head? hQ.2.1
  have hp2Q : p2 ∈ ({z : V | z ∈ Q} : Set V) := List.mem_of_getLast? hQ.2.2
  have hs2adj : G.Adj s2 p2 := (hU2 s2 hs2Nc hs2nij).symm
  have hnd : [i, w, j, w'].Nodup := by
    have h1 : i ≠ w := hiw.ne
    have h2 : i ≠ j := hij.ne
    have h3 : i ≠ w' := fun h => hw'i h.symm
    have h4 : w ≠ j := hwj
    have h5 : w ≠ w' := fun h => hw'w h.symm
    have h6 : j ≠ w' := hjw'.ne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or]
    tauto
  have hQeqF : {z : V | z ∈ Q} = F :=
    hQfromPair s1 s2 hs1V hs2V ⟨p1, hp1Q, hs1adj⟩ ⟨p2, hp2Q, hs2adj⟩
      (pair_not_local hSN hiw hjw' hnd hs1S hs2S)
  have hFQ : F = {z : V | z ∈ Q} := hQeqF.symm
  have hPQ : ∀ v : V, v ∈ P ↔ v ∈ Q := by
    intro v
    constructor
    · intro hv
      have hvF : v ∈ F := by rw [hPF]; exact hv
      rwa [← hQeqF] at hvF
    · intro hv
      have hvF : v ∈ F := by rw [← hQeqF]; exact hv
      rwa [hPF] at hvF
  rcases ends_eq_of_vertex_set_eq hP hQ hPQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨i, j, ?_⟩
    rw [← h1, ← h2]
    exact isTraversal_of_branch_conditions
      hSN hRfam hFQ hp1F hp2F hij hNc1 hNc2 hhead1 hU1 hU3 hhead2 hU2
  · refine ⟨j, i, ?_⟩
    rw [← h2, ← h1]
    refine isTraversal_of_branch_conditions
      hSN hRfam hFQ hp2F hp1F hij.symm hNc2 hNc1 hhead2 ?_ ?_ hhead1 ?_
    · intro x hx hxn
      exact hU2 x hx (by rw [hRsymm i j hij, List.mem_reverse] at hxn; exact hxn)
    · intro x hxQ y hyK hyn hadj
      rcases hU3 x hxQ y hyK
        (by rw [hRsymm i j hij, List.mem_reverse] at hyn; exact hyn) hadj with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro x hx hxn
      exact hU1 x hx (by rw [hRsymm i j hij, List.mem_reverse] at hxn; exact hxn)

/-- From a broad choice of rungs `R`, extracts the line-graph appearance `(H, phi)` and the
branch attachment outcome for `F` (ruling out the enlargement alternative). -/
private theorem exists_branch_outcome_of_broadChoice [Finite V] [Finite U]
    {G : SimpleGraph V} (hG : IsBerge G) {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    {F : Set V} (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) (hFconn : ConnectedSet G F)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v} →
        FormsLineGraph G J S N R H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    {R : U → U → List V}
    (hBroad : BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : FormsLineGraph G J S N R H)
      (phi : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b}))
      (Q : List V) (p1 p2 : V) (b1 b2 : Fin n) (q : List (Fin n)) (Rline : List V) (r1 r2 : V),
      IsPathFrom G Q p1 p2 ∧ (∀ z ∈ Q, z ∈ F) ∧
      b1 ∈ branchVertices H ∧ b2 ∈ branchVertices H ∧
      IsBranch H q ∧ IsTrackFrom H q b1 b2 ∧
      {x : V | x ∈ Rline} =
        {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
          e ∈ trackEdges q ∧ x = (↑(phi ⟨e, he⟩) : V)} ∧
      {z : V | ∃ (f : Sym2 (Fin n)) (hf : f ∈ H.edgeSet),
          f ∈ incidentEdges H b1 ∧ z = (↑(phi ⟨f, hf⟩) : V)} ∩ {x : V | x ∈ Rline} = {r1} ∧
      {z : V | ∃ (f : Sym2 (Fin n)) (hf : f ∈ H.edgeSet),
          f ∈ incidentEdges H b2 ∧ z = (↑(phi ⟨f, hf⟩) : V)} ∩ {x : V | x ∈ Rline} = {r2} ∧
      let Nc : Fin n → Set V := fun c =>
        {z : V | ∃ (f : Sym2 (Fin n)) (hf : f ∈ H.edgeSet),
          f ∈ incidentEdges H c ∧ z = (↑(phi ⟨f, hf⟩) : V)}
      let K : Set V := ⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b}
      (((∀ x ∈ Nc b1 \ {r1}, G.Adj p1 x) ∧
        (∃ x ∈ {y : V | y ∈ Rline} \ {r1}, G.Adj p2 x) ∧
        (∀ x ∈ Q, ∀ y ∈ K, y ≠ r1 → G.Adj x y →
          (x = p1 ∧ y ∈ Nc b1 \ {r1}) ∨ (x = p2 ∧ y ∈ {z : V | z ∈ Rline} \ {r1}))) ∨
       ((∀ x ∈ Nc b1 \ {r1}, G.Adj p1 x) ∧ (∀ x ∈ Nc b2 \ {r2}, G.Adj p2 x) ∧
        (∀ x ∈ Q, ∀ y ∈ K, G.Adj x y →
          (x = p1 ∧ y ∈ Nc b1 \ {r1}) ∨ (x = p2 ∧ y ∈ Nc b2 \ {r2}) ∨
          (x = p1 ∧ y = r1) ∨ (x = p2 ∧ y = r2)) ∧
        (Even (pathLength Q) ↔ Even (pathLength Rline))) ∨
       (p1 = p2 ∧ (∀ x ∈ (Nc b1 ∪ Nc b2) \ {r1, r2}, G.Adj p1 x) ∧
        (∀ y ∈ K, G.Adj p1 y → y ∈ Nc b1 ∪ Nc b2 ∪ {z : V | z ∈ Rline}) ∧
        Even (pathLength Rline)) ∨
       (r1 = r2 ∧ (∀ x ∈ Nc b1 \ {r1}, G.Adj p1 x) ∧ (∀ x ∈ Nc b2 \ {r2}, G.Adj p2 x) ∧
        (∀ x ∈ Q, ∀ y ∈ K, y ≠ r1 → G.Adj x y →
          (x = p1 ∧ y ∈ Nc b1 \ {r1}) ∨ (x = p2 ∧ y ∈ Nc b2 \ {r2})) ∧
        Even (pathLength Q))) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  obtain ⟨hRchoice, e1, e2, e3, e4, hE1, hE2, hnd4, ⟨x1, hx1X, hx1R⟩, ⟨x2, hx2X, hx2R⟩⟩ := hBroad
  have hRfam := hRchoice.1
  have hRsymm := hRchoice.2
  obtain ⟨n, H, hForms⟩ := exists_formsLineGraph_of_rungs G hG J hJ S N hSN R hRfam hRsymm
  obtain ⟨phi⟩ := hForms.2.2
  let K : Set V := ⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b}
  have hphiK : H.lineGraph ≃g G.induce K := phi
  have hmemK : ∀ (a b : U), J.Adj a b → ∀ z : V, z ∈ R a b → z ∈ K := fun a b hab z hz => by
    simp only [K, Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨a, b, hab, hz⟩
  have hpair : ¬ LocalForStripSystem J S N ({x1, x2} : Set V) :=
    pair_not_local hSN hE1 hE2 hnd4
      (rung_subset_strip (hRfam e1 e2 hE1) x1 hx1R) (rung_subset_strip (hRfam e3 e4 hE2) x2 hx2R)
  obtain ⟨ee, ee', hee, hee', hphie, hphie', hepair⟩ :=
    exists_nonlocal_preimage_pair
      G J hJ S N hSN H R hForms hphiK e1 e2 e3 e4 hE1 hE2 x1 x2 hx1R hx2R hpair
  have hnotlocal : ¬ LocalForLineGraph H
      {f : Sym2 (Fin n) | ∃ hf : f ∈ H.edgeSet,
        (↑(hphiK ⟨f, hf⟩) : V) ∈ attachments G F K} :=
    attachmentEdges_not_local_of_pair G H K F hphiK ee ee' hee hee'
      (by rw [hphie]; exact ⟨hmemK e1 e2 hE1 x1 hx1R, hx1X.2⟩)
      (by rw [hphie']; exact ⟨hmemK e3 e4 hE2 x2 hx2R, hx2X.2⟩) hepair
  have hFK : F ⊆ Kᶜ := fun z hzF hzK =>
    (hFcompl hzF) (rungUnion_subset_stripSystemVertices G J S N R hRfam hzK)
  have hclaim := hallNotSat n H R K hphiK rfl hForms
  let Nc : Fin n → Set V := fun c =>
    {z : V | ∃ (f : Sym2 (Fin n)) (hf : f ∈ H.edgeSet),
      f ∈ incidentEdges H c ∧ z = (↑(hphiK ⟨f, hf⟩) : V)}
  obtain ⟨Q, p1, p2, hQ, hQF, hout⟩ :=
    exists_path_of_nonlocal_attachments_of_fintype
      G hG J hJ n H K hForms.2.1 hphiK Nc (fun _ => rfl) F hFK hFconn hnotlocal
      (fun y hy hmajor => hclaim.1 y hy hmajor.2)
  rcases hout with ⟨c1, c2, hnb, hc1, hc2, hattach⟩ | hbranch
  · exact absurd (exists_enlargement_of_nonlocal_attachment_path G hG J hJ n H K hForms.2 hphiK Nc
      (fun _ => rfl) Q p1 p2 hQ (fun z hzQ => hFK (hQF z hzQ)) c1 c2 hnb hc1 hc2 hattach hclaim.2)
      hnoenl
  · obtain ⟨b1, b2, q, Rline, r1, r2, hb1, hb2, hqb, hqfrom, _, hRimage, hr1, hr2, hcases⟩ :=
      hbranch
    exact ⟨n, H, hForms, hphiK, Q, p1, p2, b1, b2, q, Rline, r1, r2,
      hQ, hQF, hb1, hb2, hqb, hqfrom, hRimage, hr1, hr2, hcases⟩

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and suppose
no `J`-enlargement has a nondegenerate appearance in `G`. Let `F` be a connected set outside the
system such that every connected subset of `F` whose attachments are not local equals `F`. Suppose
also that for every choice of rungs forming a line graph `L(H)`, the neighbours of no vertex of `F`
saturate `L(H)`, and `L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Suppose `F` is the vertex
set of a path from `f₁` to `fn`. Then every broad choice of rungs has a traversal. -/
theorem exists_traversal_of_broadChoice [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (F : Set V) (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ)
    (hFconn : ConnectedSet G F)
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v} →
        FormsLineGraph G J S N R H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (P : List V) (f₁ fn : V) (hP : IsPathFrom G P f₁ fn)
    (hPF : F = {x : V | x ∈ P}) (R : U → U → List V)
    (hBroad : BroadChoice G J S N
      (attachments G F (stripSystemVertices J S)) R) :
    ∃ p q : U, IsTraversal G J N F f₁ fn R p q := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  obtain ⟨hRchoice, e1, e2, e3, e4, hE1, hE2, hnd4, ⟨x1, hx1X, hx1R⟩, ⟨x2, hx2X, hx2R⟩⟩ := id hBroad
  have hRfam := hRchoice.1
  have hRsymm := hRchoice.2
  let K : Set V := ⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b}
  have hmemK : ∀ (a b : U), J.Adj a b → ∀ z : V, z ∈ R a b → z ∈ K := fun a b hab z hz => by
    simp only [K, Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨a, b, hab, hz⟩
  have hx1S : x1 ∈ S e1 e2 := rung_subset_strip (hRfam e1 e2 hE1) x1 hx1R
  have hx2S : x2 ∈ S e3 e4 := rung_subset_strip (hRfam e3 e4 hE2) x2 hx2R
  obtain ⟨n, H, hForms, hphiK, Q, p1, p2, b1, b2, q, Rline, r1, r2,
    hQ, hQF, hb1, hb2, hqb, hqfrom, hRimage, hr1, hr2, hcases⟩ :=
    exists_branch_outcome_of_broadChoice hG hJ hSN hnoenl hFcompl hFconn hallNotSat hBroad
  let Nc : Fin n → Set V := fun c =>
    {z : V | ∃ (f : Sym2 (Fin n)) (hf : f ∈ H.edgeSet),
      f ∈ incidentEdges H c ∧ z = (↑(hphiK ⟨f, hf⟩) : V)}
  obtain ⟨i, j, hij, hNc1, hNc2, hhead1, hhead2, hRlineEq⟩ :=
    exists_edge_of_branch_outcome
      G J hJ S N hSN H R hForms hRsymm hphiK Nc (fun _ => rfl)
      b1 b2 q Rline r1 r2 hb1 hb2 hqb hqfrom hRimage hr1 hr2
  have hr1mem : r1 ∈ Nc b1 ∧ r1 ∈ {x : V | x ∈ Rline} := by
    have : r1 ∈ Nc b1 ∩ {x : V | x ∈ Rline} := by rw [hr1]; rfl
    exact this
  have hr2mem : r2 ∈ Nc b2 ∧ r2 ∈ {x : V | x ∈ Rline} := by
    have : r2 ∈ Nc b2 ∩ {x : V | x ∈ Rline} := by rw [hr2]; rfl
    exact this
  have hr1ij : r1 ∈ R i j := by rw [hRlineEq] at hr1mem; exact hr1mem.2
  have hr2ij : r2 ∈ R i j := by rw [hRlineEq] at hr2mem; exact hr2mem.2
  have hp1F : p1 ∈ F := hQF p1 (List.mem_of_mem_head? hQ.2.1)
  have hp2F : p2 ∈ F := hQF p2 (List.mem_of_getLast? hQ.2.2)
  have huniq1 : ∀ z ∈ R i j, z ∈ N i → z = r1 := fun z hz hzN =>
    eq_of_mem_rung_inter_N (hRfam i j hij) hz hzN hr1ij (hNc1 hr1mem.1)
  have huniq2 : ∀ z ∈ R i j, z ∈ N j → z = r2 := fun z hz hzN =>
    eq_of_mem_rung_inter_N (hRfam j i hij.symm)
      (by rw [hRsymm i j hij, List.mem_reverse]; exact hz) hzN
      (by rw [hRsymm i j hij, List.mem_reverse]; exact hr2ij) (hNc2 hr2mem.1)
  have hnotij : ∀ (a b : U), J.Adj a b → s(a, b) ≠ s(i, j) → ∀ z : V, z ∈ R a b →
      z ∉ R i j := fun a b hab hne z hz hzij =>
    hne (edge_eq_of_mem_strips hSN hab hij
      (rung_subset_strip (hRfam a b hab) z hz) (rung_subset_strip (hRfam i j hij) z hzij))
  have hQfromPair : ∀ y1 y2 : V, y1 ∈ stripSystemVertices J S → y2 ∈ stripSystemVertices J S →
      (∃ f ∈ ({z : V | z ∈ Q} : Set V), G.Adj y1 f) →
      (∃ f ∈ ({z : V | z ∈ Q} : Set V), G.Adj y2 f) →
      ¬ LocalForStripSystem J S N ({y1, y2} : Set V) → {z : V | z ∈ Q} = F := by
    intro y1 y2 hy1 hy2 ha1 ha2 hnl
    refine hFmin {z : V | z ∈ Q} (fun z hz => hQF z hz) (connectedSet_of_isPathList hQ.1) ?_
    intro hlocal
    have hm1 : y1 ∈ attachments G {z : V | z ∈ Q} (stripSystemVertices J S) := ⟨hy1, ha1⟩
    have hm2 : y2 ∈ attachments G {z : V | z ∈ Q} (stripSystemVertices J S) := ⟨hy2, ha2⟩
    refine hnl ?_
    rcases hlocal with ⟨w, hw⟩ | ⟨u, v, huv, hw⟩
    · exact Or.inl ⟨w, by rintro z (rfl | rfl); exacts [hw hm1, hw hm2]⟩
    · exact Or.inr ⟨u, v, huv, by rintro z (rfl | rfl); exacts [hw hm1, hw hm2]⟩
  have hnr1 : ∀ y : V, y ∉ R i j → y ≠ r1 := fun y hy hc => hy (hc ▸ hr1ij)
  have hnr2 : ∀ y : V, y ∉ R i j → y ≠ r2 := fun y hy hc => hy (hc ▸ hr2ij)
  have hsplit := attachment_shapes_off_rung (K := K) (Nc := Nc) hQ hcases hRlineEq hnr1 hnr2
  have hA1 : ∀ x ∈ Nc b1, x ∉ R i j → G.Adj p1 x := hsplit.elim (fun h => h.1) (fun h => h.1)
  obtain ⟨w, hiw, hwj⟩ := exists_adj_ne hJ i j
  obtain ⟨w', hjw', hw'i, hw'w⟩ := exists_adj_ne₂ hJ j i w
  obtain ⟨s1, hs1R, hs1N, hs1Nc⟩ := hhead1 w hiw
  obtain ⟨s2, hs2R, hs2N, hs2Nc⟩ := hhead2 w' hjw'
  have hiwne : s(i, w) ≠ s(i, j) := fun h =>
    (Sym2.eq_iff.mp h).elim (fun ⟨_, h2⟩ => hwj h2) (fun ⟨h1, _⟩ => hij.ne h1)
  have hjw'ne : s(j, w') ≠ s(i, j) := fun h =>
    (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ => hij.ne h1.symm) (fun ⟨_, h2⟩ => hw'i h2)
  have hs1nij : s1 ∉ R i j := hnotij i w hiw hiwne s1 hs1R
  have hs2nij : s2 ∉ R i j := hnotij j w' hjw' hjw'ne s2 hs2R
  have hs1S : s1 ∈ S i w := rung_subset_strip (hRfam i w hiw) s1 hs1R
  have hs2S : s2 ∈ S j w' := rung_subset_strip (hRfam j w' hjw') s2 hs2R
  have hs1V : s1 ∈ stripSystemVertices J S := strip_subset_vertices hiw hs1S
  have hs2V : s2 ∈ stripSystemVertices J S := strip_subset_vertices hjw' hs2S
  have hp1Q : p1 ∈ ({z : V | z ∈ Q} : Set V) := List.mem_of_mem_head? hQ.head?_eq
  have hp2Q : p2 ∈ ({z : V | z ∈ Q} : Set V) := List.mem_of_getLast? hQ.getLast?_eq
  have hs1adj : G.Adj s1 p1 := (hA1 s1 hs1Nc hs1nij).symm
  rcases hsplit with ⟨hU1, hU2, hU3⟩ | ⟨-, hex, hedgesA⟩
  · exact exists_traversal_of_surviving_branch hSN hP hPF hQ hp1F hp2F hRfam hRsymm hij hiw hwj
      hjw' hw'i hw'w hNc1 hNc2 hhead1 hhead2 hs1S hs2S hs1V hs2V hs2Nc hs2nij hs1adj hQfromPair
      hU1 hU2 hU3
  · exact false_of_second_end_on_rung hSN hE1 hE2 hnd4 hx1X hx1R hx2X hx2R hRfam hmemK hx1S hx2S hij
      hNc1 hhead1 hRlineEq hr1ij hr2ij huniq1 huniq2 hnotij hQfromPair hnr1 hnr2 hA1 hiw hwj hw'i
      hw'w hs1R hs1N hiwne hjw'ne hs1nij hs2nij hs1S hs1V hp1Q hp2Q hs1adj hex hedgesA

end PaperLib.PerfectGraph
