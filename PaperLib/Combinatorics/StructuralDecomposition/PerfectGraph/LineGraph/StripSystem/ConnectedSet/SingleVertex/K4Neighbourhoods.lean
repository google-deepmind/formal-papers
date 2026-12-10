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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.DisjointTraversals
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.ReplaceOneRung
import Mathlib.Tactic.TypeStar

/-!
# Different traversals force `K₄`, without distinct ends

This file proves, for the case where the ends `f₁` and `fn` of the path may be equal, that two
choices of rungs with traversals on different edges force `J` to be `K₄`. Let the traversals be `hi`
and `jk`. For any choice of rungs with a traversal, every strip that meets the attachments of `F`
belongs to an edge meeting the traversal edge, and every edge with exactly one end on the traversal
edge has its strip meeting the attachments. Comparing the two choices shows that `h, i, j, k` are
distinct and that each of them is adjacent exactly to the other three.

## Main results

* `k4_neighbourhoods`: `J` is `K₄` on the two traversal edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*}

/-- The case of `meets_traversal` where `j` is an end of the new traversal `(i₂, j₂)` but `i` is
not. Then every neighbour of `i` in `J` is `i₂` or `j₂`. This is impossible, since `J` is
3-connected. -/
private theorem false_of_i_not_traversal_end {V U : Type*} [Finite V] [Finite U] {G : SimpleGraph V}
    {J : SimpleGraph U} (hJ : IsKConnected J 3) {N : U → Set V} {F : Set V} {f₁ fn : V} {i j : U}
    {R₂ : U → U → List V} {i₂ j₂ : U} (htrav₂ : IsTraversal G J N F f₁ fn R₂ i₂ j₂)
    (hi₂j₂ : J.Adj i₂ j₂)
    (hb1 : ∀ (w : U), w ≠ j → J.Adj i w → ∃ r ∈ R₂ i w, r ∈ N i ∧ UniqueEdgeBetween G {z :
      V | z ∈ R₂ i w} F r f₁) (hiT : ¬(i = i₂ ∨ i = j₂)) (hjT : j = i₂ ∨ j = j₂) :
    False := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  push Not at hiT
  refine not_two_neighbours hJ i i₂ j₂ ?_
  intro w hiw
  by_cases hwj : w = j
  · rcases hjT with h | h
    · exact Or.inl (hwj.trans h)
    · exact Or.inr (hwj.trans h)
  · obtain ⟨r, -, -, hu⟩ := hb1 w hwj hiw
    by_contra hw2
    push Not at hw2
    have hiwne : i ≠ w := hiw.ne
    have hi₂j₂ne : i₂ ≠ j₂ := hi₂j₂.ne
    have hnd3 : [i, w, i₂, j₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        and_true, not_or]
      have ha := hiT.1
      have hb := hiT.2
      have hc := hw2.1
      have hd := hw2.2
      tauto
    exact htrav₂.2.2.2 i w hiw hnd3 hu.1 hu.2.1 hu.2.2.1

/-- The case of `meets_traversal` where `i` is an end of the new traversal `(i₂, j₂)` but `j` is
not. Then every neighbour of `j` in `J` is `i₂` or `j₂`. This is impossible, since `J` is
3-connected. -/
private theorem false_of_j_not_traversal_end {V U : Type*} [Finite V] [Finite U] {G : SimpleGraph V}
    {J : SimpleGraph U} (hJ : IsKConnected J 3) {N : U → Set V} {F : Set V} {f₁ fn : V} {i j : U}
    {R₂ : U → U → List V} {i₂ j₂ : U} (htrav₂ : IsTraversal G J N F f₁ fn R₂ i₂ j₂)
    (hi₂j₂ : J.Adj i₂ j₂)
    (hb2 : ∀ (w : U), w ≠ i → J.Adj j w → ∃ r ∈ R₂ j w, r ∈ N j ∧ UniqueEdgeBetween G {z :
      V | z ∈ R₂ j w} F r fn) (hiT : i = i₂ ∨ i = j₂) (hjT : ¬(j = i₂ ∨ j = j₂)) :
    False := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  push Not at hjT
  refine not_two_neighbours hJ j i₂ j₂ ?_
  intro w hjw
  by_cases hwi : w = i
  · rcases hiT with h | h
    · exact Or.inl (hwi.trans h)
    · exact Or.inr (hwi.trans h)
  · obtain ⟨r, -, -, hu⟩ := hb2 w hwi hjw
    by_contra hw2
    push Not at hw2
    have hjwne : j ≠ w := hjw.ne
    have hi₂j₂ne : i₂ ≠ j₂ := hi₂j₂.ne
    have hnd3 : [j, w, i₂, j₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        and_true, not_or]
      have ha := hjT.1
      have hb := hjT.2
      have hc := hw2.1
      have hd := hw2.2
      tauto
    exact htrav₂.2.2.2 j w hjw hnd3 hu.1 hu.2.1 hu.2.2.1

private theorem meets_traversal [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (F : Set V) (f₁ fn : V)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (Rc : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ Rc a b} →
        FormsLineGraph G J S N Rc H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (hbroadUnique : ∀ Rc : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc →
      ∃ p q : U, IsTraversal G J N F f₁ fn Rc p q)
    (hallBroad : ∀ Rc : U → U → List V, RungChoice G J S N Rc →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc)
    (R : U → U → List V) (hR : RungChoice G J S N R) (i j : U)
    (htrav : IsTraversal G J N F f₁ fn R i j)
    {u v : U} (huv : J.Adj u v)
    (hK : (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty) :
    u = i ∨ u = j ∨ v = i ∨ v = j := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hui, huj, hvi, hvj⟩ := hcon
  have hij : J.Adj i j := htrav.1
  have hijne : i ≠ j := hij.ne
  have huvne : u ≠ v := huv.ne
  have hnd : [u, v, i, j].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or]
    tauto
  obtain ⟨x, hxX, hxS⟩ := hK
  obtain ⟨L, hL, hxL⟩ := exists_uvRung_of_mem_strip hSN huv hxS
  obtain ⟨R₂, hR₂, hR₂uv, hR₂eq⟩ :=
    exists_rung_choice_replacing hSN R hR huv hL
  obtain ⟨i₂, j₂, htrav₂⟩ := hbroadUnique R₂ (hallBroad R₂ hR₂)
  have hi₂j₂ : J.Adj i₂ j₂ := htrav₂.1
  have hedgeI : ∀ w : U, J.Adj i w → s(i, w) ≠ s(u, v) := by
    intro w hiw h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hui h1.symm
    · exact hvi h1.symm
  have hedgeJ : ∀ w : U, J.Adj j w → s(j, w) ≠ s(u, v) := by
    intro w hjw h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact huj h1.symm
    · exact hvj h1.symm
  have hb1 : ∀ w : U, w ≠ j → J.Adj i w →
      ∃ r : V, r ∈ R₂ i w ∧ r ∈ N i ∧ UniqueEdgeBetween G {z : V | z ∈ R₂ i w} F r f₁ := by
    intro w hw hiw
    rw [hR₂eq i w hiw (hedgeI w hiw)]
    exact htrav.2.1 w hw hiw
  have hb2 : ∀ w : U, w ≠ i → J.Adj j w →
      ∃ r : V, r ∈ R₂ j w ∧ r ∈ N j ∧ UniqueEdgeBetween G {z : V | z ∈ R₂ j w} F r fn := by
    intro w hw hjw
    rw [hR₂eq j w hjw (hedgeJ w hjw)]
    exact htrav.2.2.1 w hw hjw
  obtain ⟨-, f, hfF, hxf⟩ := hxX
  have hmemx : x ∈ {z : V | z ∈ R₂ u v} := by
    rw [hR₂uv]
    exact hxL
  by_cases hiT : i = i₂ ∨ i = j₂
  · by_cases hjT : j = i₂ ∨ j = j₂
    · have hcases : (i₂ = i ∧ j₂ = j) ∨ (i₂ = j ∧ j₂ = i) := by
        rcases hiT with h | h
        · rcases hjT with h' | h'
          · exact absurd (h.trans h'.symm) hijne
          · exact Or.inl ⟨h.symm, h'.symm⟩
        · rcases hjT with h' | h'
          · exact Or.inr ⟨h'.symm, h.symm⟩
          · exact absurd (h.trans h'.symm) hijne
      have hnd2 : [u, v, i₂, j₂].Nodup := by
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;>
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            and_true, not_or] <;> tauto
      exact htrav₂.2.2.2 u v huv hnd2 hmemx hfF hxf
    · exact false_of_j_not_traversal_end hJ htrav₂ hi₂j₂ hb2 hiT hjT
  · by_cases hjT : j = i₂ ∨ j = j₂
    · exact false_of_i_not_traversal_end hJ htrav₂ hi₂j₂ hb1 hiT hjT
    · push Not at hiT hjT
      have hi₂j₂ne : i₂ ≠ j₂ := hi₂j₂.ne
      have hnd3 : [i, j, i₂, j₂].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          and_true, not_or]
        have ha := hiT.1
        have hb := hiT.2
        have hc := hjT.1
        have hd := hjT.2
        tauto
      exact false_of_disjoint_traversals G hG J hJ S N hSN F f₁ fn
        hallNotSat R₂ hR₂ i j i₂ j₂ hnd3 hb1 hb2 htrav₂

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Let `F` be a
set outside the system such that every connected subset of `F` whose attachments are not local
equals `F`. Suppose also that for every choice of rungs forming a line graph `L(H)`, the neighbours
of no vertex of `F` saturate `L(H)`, and `L(H)` is nondegenerate if `J` is isomorphic to `K₄`.
Suppose every broad choice of rungs has a traversal and every choice of rungs is broad. Let `R` have
traversal `hi` and `R'` have traversal `jk`, where `hi` and `jk` are different edges. Then `h, i, j,
k` are distinct, and each of them is adjacent in `J` exactly to the other three. -/
theorem k4_neighbourhoods [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (F : Set V) (f₁ fn : V) (hf₁ : f₁ ∈ F) (hfn : fn ∈ F)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (Rc : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ Rc a b} →
        FormsLineGraph G J S N Rc H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (hbroadUnique : ∀ Rc : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc →
      ∃ p q : U, IsTraversal G J N F f₁ fn Rc p q)
    (hallBroad : ∀ Rc : U → U → List V, RungChoice G J S N Rc →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc)
    {R R' : U → U → List V} {h i j k : U}
    (hR : RungChoice G J S N R) (hR' : RungChoice G J S N R')
    (htrav : IsTraversal G J N F f₁ fn R h i)
    (htrav' : IsTraversal G J N F f₁ fn R' j k)
    (hne : s(h, i) ≠ s(j, k)) :
    [h, i, j, k].Nodup ∧
      (∀ w : U, J.Adj h w ↔ (w = i ∨ w = j ∨ w = k)) ∧
      (∀ w : U, J.Adj i w ↔ (w = h ∨ w = j ∨ w = k)) ∧
      (∀ w : U, J.Adj j w ↔ (w = h ∨ w = i ∨ w = k)) ∧
      (∀ w : U, J.Adj k w ↔ (w = h ∨ w = i ∨ w = j)) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hhi : J.Adj h i := htrav.1
  have hjk : J.Adj j k := htrav'.1
  have hmeet : ∀ w : U, w ≠ i → J.Adj h w → (w = j ∨ w = k ∨ h = j ∨ h = k) := by
    intro w hw hhw
    rcases meets_traversal G hG J hJ S N hSN F f₁ fn hallNotSat hbroadUnique hallBroad
      R' hR' j k htrav'
      hhw (attachment_at_traversal_end hR.1 hf₁ htrav hw hhw) with hc | hc | hc | hc
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hc))
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  have hmeet' : ∀ w : U, w ≠ h → J.Adj i w → (w = j ∨ w = k ∨ i = j ∨ i = k) := by
    intro w hw hiw
    obtain ⟨r, hrR, hrN, -, -, hadj, -⟩ := htrav.2.2.1 w hw hiw
    have hrS : r ∈ S i w := rung_subset_strip (hR.1 i w hiw) r hrR
    have hKne : (attachments G F (stripSystemVertices J S) ∩ S i w).Nonempty :=
      ⟨r, ⟨strip_subset_vertices hiw hrS, fn, hfn, hadj⟩, hrS⟩
    rcases meets_traversal G hG J hJ S N hSN F f₁ fn hallNotSat hbroadUnique hallBroad
      R' hR' j k htrav'
      hiw hKne with hc | hc | hc | hc
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hc))
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  have hmeetj : ∀ w : U, w ≠ k → J.Adj j w → (w = h ∨ w = i ∨ j = h ∨ j = i) := by
    intro w hw hjw
    rcases meets_traversal G hG J hJ S N hSN F f₁ fn hallNotSat hbroadUnique hallBroad
      R hR h i htrav
      hjw (attachment_at_traversal_end hR'.1 hf₁ htrav' hw hjw) with hc | hc | hc | hc
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hc))
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  have hmeetk : ∀ w : U, w ≠ j → J.Adj k w → (w = h ∨ w = i ∨ k = h ∨ k = i) := by
    intro w hw hkw
    obtain ⟨r, hrR, hrN, -, -, hadj, -⟩ := htrav'.2.2.1 w hw hkw
    have hrS : r ∈ S k w := rung_subset_strip (hR'.1 k w hkw) r hrR
    have hKne : (attachments G F (stripSystemVertices J S) ∩ S k w).Nonempty :=
      ⟨r, ⟨strip_subset_vertices hkw hrS, fn, hfn, hadj⟩, hrS⟩
    rcases meets_traversal G hG J hJ S N hSN F f₁ fn hallNotSat hbroadUnique hallBroad
      R hR h i htrav
      hkw hKne with hc | hc | hc | hc
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hc))
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  exact k4_of_edges_meet hJ hhi hjk hne hmeet hmeet' hmeetj hmeetk

end PaperLib.PerfectGraph
