/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.DisjointTraversals
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.SymmetricRungChoice
import Mathlib.Tactic.TypeStar

/-!
# Changing a choice of rungs on one edge

This file gives two facts behind the step that makes a choice of rungs optimal. First, a symmetric
choice of rungs can be changed on one edge to any given rung there, keeping all other rungs. Second,
for any choice of rungs with traversal `ij`, no strip of an edge with no end in `{i, j}` meets the
attachments `X` of `F`. If one did, change the choice on that edge to a rung through a vertex of
`X`. The new choice still satisfies the first two conditions of a traversal at `ij`, and it is
broad, so it has a traversal. That traversal is not `ij`, since then the new rung would have no
neighbours in `F`. An edge with one end in `{i, j}` would leave that end with only two neighbours.
An edge with no end in `{i, j}` is excluded by the file on disjoint traversals.

## Main results

* `exists_rung_choice_replacing`: changing one rung
* `attachment_edges_meet_traversal`: strips meeting `X` meet the traversal
* `attachment_at_traversal_end`: strips of edges at a traversal end meet `X`
* `k4_of_traversals_meet`: two different traversals force `J` to be `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*}

/-- Let `R` be a symmetric choice of rungs, let `uv` be an edge of `J`, and let `L` be a `uv`-rung.
Then there is a symmetric choice of rungs `R₂` with `R₂ u v = L` that agrees with `R` on every edge
other than `uv`. -/
theorem exists_rung_choice_replacing [Finite U] {G : SimpleGraph V} {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    (R : U → U → List V) (hR : RungChoice G J S N R)
    {u v : U} (huv : J.Adj u v) {L : List V} (hL : IsUVRung G J S N u v L) :
    ∃ R₂ : U → U → List V, RungChoice G J S N R₂ ∧ R₂ u v = L ∧
      ∀ a b : U, J.Adj a b → s(a, b) ≠ s(u, v) → R₂ a b = R a b := by
  classical
  set C : U → U → List V :=
    fun a b => if a = u ∧ b = v then L else if a = v ∧ b = u then L.reverse else R a b with hC
  have huvne : u ≠ v := huv.ne
  have hCrung : ∀ a b : U, J.Adj a b → IsUVRung G J S N a b (C a b) := by
    intro a b hab
    by_cases h1 : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := h1
      simpa [hC] using hL
    · by_cases h2 : a = v ∧ b = u
      · obtain ⟨rfl, rfl⟩ := h2
        have : C a b = L.reverse := by simp [hC, huvne.symm]
        rw [this]
        exact isUVRung_reverse hSN hL
      · have : C a b = R a b := by simp [hC, h1, h2]
        rw [this]
        exact hR.1 a b hab
  obtain ⟨R₂, hfam, hsym, hchoice⟩ :=
    exists_symmetric_rung_family_of_choice hSN C hCrung
  refine ⟨R₂, ⟨hfam, hsym⟩, ?_, ?_⟩
  · have hCuv : C u v = L := by simp [hC]
    have hCvu : C v u = L.reverse := by simp [hC, huvne.symm, huvne]
    rcases hchoice u v huv with h | h
    · rw [h, hCuv]
    · rw [h, hCvu, List.reverse_reverse]
  · intro a b hab hne
    have h1 : ¬ (a = u ∧ b = v) := by
      rintro ⟨rfl, rfl⟩; exact hne rfl
    have h2 : ¬ (a = v ∧ b = u) := by
      rintro ⟨rfl, rfl⟩; exact hne (Sym2.eq_swap)
    have h3 : ¬ (b = u ∧ a = v) := by
      rintro ⟨rfl, rfl⟩; exact h2 ⟨rfl, rfl⟩
    have h4 : ¬ (b = v ∧ a = u) := by
      rintro ⟨rfl, rfl⟩; exact h1 ⟨rfl, rfl⟩
    have hCab : C a b = R a b := by simp [hC, h1, h2]
    have hCba : C b a = R b a := by simp [hC, h3, h4]
    rcases hchoice a b hab with h | h
    · rw [h, hCab]
    · rw [h, hCba, hR.2 a b hab, List.reverse_reverse]

/-- If `hi` is a traversal and `hw` is another edge at `h`, then the strip of `hw` meets the
attachments of `F`. The first condition of a traversal puts the end in `N h` of the chosen
`hw`-rung next to `f₁`. -/
theorem attachment_at_traversal_end {G : SimpleGraph V} {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V}
    {R : U → U → List V} (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    {F : Set V} {f₁ fn : V} (hf₁ : f₁ ∈ F) {h i : U}
    (htrav : IsTraversal G J N F f₁ fn R h i)
    {w : U} (hw : w ≠ i) (hhw : J.Adj h w) :
    (attachments G F (stripSystemVertices J S) ∩ S h w).Nonempty := by
  obtain ⟨r, hrR, hrN, -, -, hadj, -⟩ := htrav.2.1 w hw hhw
  have hrS : r ∈ S h w := rung_subset_strip (hR h w hhw) r hrR
  exact ⟨r, ⟨strip_subset_vertices hhw hrS, f₁, hf₁, hadj⟩, hrS⟩

/-- Let `R` and `R'` be choices of rungs with traversals `hi` and `jk`, where `hi` and `jk` are
different edges of a 3-connected graph `J`. Suppose every edge of `J` whose strip meets the
attachments of `F` has an end in `{h, i}`, and also has an end in `{j, k}`. Then `h, i, j, k` are
distinct, and each of them is adjacent in `J` exactly to the other three. -/
theorem k4_of_traversals_meet [Finite U] {G : SimpleGraph V} {J : SimpleGraph U}
    (hJ : IsKConnected J 3) {S : U → U → Set V} {N : U → Set V}
    {F : Set V} {f₁ fn : V} (hf₁ : f₁ ∈ F) (hfn : fn ∈ F)
    {R R' : U → U → List V} {h i j k : U}
    (hR : RungChoice G J S N R) (hR' : RungChoice G J S N R')
    (htrav : IsTraversal G J N F f₁ fn R h i) (htrav' : IsTraversal G J N F f₁ fn R' j k)
    (hne : s(h, i) ≠ s(j, k))
    (hmeet : ∀ u v : U, J.Adj u v →
      (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty →
      u = h ∨ u = i ∨ v = h ∨ v = i)
    (hmeet' : ∀ u v : U, J.Adj u v →
      (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty →
      u = j ∨ u = k ∨ v = j ∨ v = k) :
    [h, i, j, k].Nodup ∧
      (∀ w : U, J.Adj h w ↔ (w = i ∨ w = j ∨ w = k)) ∧
      (∀ w : U, J.Adj i w ↔ (w = h ∨ w = j ∨ w = k)) ∧
      (∀ w : U, J.Adj j w ↔ (w = h ∨ w = i ∨ w = k)) ∧
      (∀ w : U, J.Adj k w ↔ (w = h ∨ w = i ∨ w = j)) := by
  -- every other edge at an end of a traversal has a strip that meets the attachments of `F`
  have hend : ∀ {T : U → U → List V} {a b c d : U}, RungChoice G J S N T →
      IsTraversal G J N F f₁ fn T a b →
      (∀ u v : U, J.Adj u v → (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty →
        u = c ∨ u = d ∨ v = c ∨ v = d) →
      (∀ w : U, w ≠ b → J.Adj a w → (w = c ∨ w = d ∨ a = c ∨ a = d)) ∧
        ∀ w : U, w ≠ a → J.Adj b w → (w = c ∨ w = d ∨ b = c ∨ b = d) := by
    intro T a b c d hT htr hm
    refine ⟨fun w hw haw => ?_, fun w hw hbw => ?_⟩
    · have := hm a w haw (attachment_at_traversal_end hT.1 hf₁ htr hw haw)
      tauto
    · obtain ⟨r, hrR, -, -, -, hadj, -⟩ := htr.2.2.1 w hw hbw
      have hrS : r ∈ S b w := rung_subset_strip (hT.1 b w hbw) r hrR
      have := hm b w hbw ⟨r, ⟨strip_subset_vertices hbw hrS, fn, hfn, hadj⟩, hrS⟩
      tauto
  obtain ⟨h1, h2⟩ := hend hR htrav hmeet'
  obtain ⟨h3, h4⟩ := hend hR' htrav' hmeet
  exact k4_of_edges_meet hJ htrav.1 htrav'.1 hne h1 h2 h3 h4

/-- The case of `attachment_edges_meet_traversal` where `j` is an end of the new traversal
`(i₂, j₂)` but `i` is not. Then every neighbour of `i` in `J` is `i₂` or `j₂`. This is impossible,
since `J` is 3-connected. -/
theorem false_of_left_not_traversal_end {V U : Type*} [Finite U] {G : SimpleGraph V}
    {J : SimpleGraph U} (hJ : IsKConnected J 3) {N : U → Set V} {F : Set V} {f₁ fn : V} {i j : U}
    {R₂ : U → U → List V} {i₂ j₂ : U} (htrav₂ : IsTraversal G J N F f₁ fn R₂ i₂ j₂)
    (hi₂j₂ : J.Adj i₂ j₂)
    (hb1 : ∀ (w : U), w ≠ j → J.Adj i w → ∃ r ∈ R₂ i w, r ∈ N i ∧ UniqueEdgeBetween G {z :
      V | z ∈ R₂ i w} F r f₁) (hiT : ¬(i = i₂ ∨ i = j₂)) (hjT : j = i₂ ∨ j = j₂) :
    False := by
  -- symmetrically, `i` is left with two neighbours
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

/-- The case of `attachment_edges_meet_traversal` where `i` is an end of the new traversal
`(i₂, j₂)` but `j` is not. Then every neighbour of `j` in `J` is `i₂` or `j₂`. This is impossible,
since `J` is 3-connected. -/
theorem false_of_right_not_traversal_end {V U : Type*} [Finite U] {G : SimpleGraph V}
    {J : SimpleGraph U} (hJ : IsKConnected J 3) {N : U → Set V} {F : Set V} {f₁ fn : V} {i j : U}
    {R₂ : U → U → List V} {i₂ j₂ : U} (htrav₂ : IsTraversal G J N F f₁ fn R₂ i₂ j₂)
    (hi₂j₂ : J.Adj i₂ j₂)
    (hb2 : ∀ (w : U), w ≠ i → J.Adj j w → ∃ r ∈ R₂ j w, r ∈ N j ∧ UniqueEdgeBetween G {z :
      V | z ∈ R₂ j w} F r fn) (hiT : i = i₂ ∨ i = j₂) (hjT : ¬(j = i₂ ∨ j = j₂)) :
    False := by
  -- `i` is an end of the new traversal but `j` is not: `j` is left with two neighbours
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

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Suppose that
for every choice of rungs forming `L(H)`, the neighbours of no vertex of `F` saturate `L(H)`, and
`L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Suppose also that every broad choice of rungs
has exactly one traversal and every choice of rungs is broad. Let `R` be a choice of rungs with
traversal `ij`. If the strip of an edge `uv` meets the attachments of `F`, then `uv` has an end in
`{i, j}`. -/
theorem attachment_edges_meet_traversal [Finite V] [Finite U]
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
  -- change the choice on the edge `uv` so that its rung passes through an attachment
  obtain ⟨x, hxX, hxS⟩ := hK
  obtain ⟨L, hL, hxL⟩ := IsJStripSystem.exists_rung hSN _ _ huv _ hxS
  obtain ⟨R₂, hR₂, hR₂uv, hR₂eq⟩ := exists_rung_choice_replacing hSN R hR huv hL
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
  -- the new rung on `uv` is not anticomplete to `F`
  obtain ⟨-, f, hfF, hxf⟩ := hxX
  have hmemx : x ∈ {z : V | z ∈ R₂ u v} := by
    rw [hR₂uv]
    exact hxL
  by_cases hiT : i = i₂ ∨ i = j₂
  · by_cases hjT : j = i₂ ∨ j = j₂
    · -- the new traversal is `ij` again, and its third bullet kills the new rung
      have hcases : (i₂ = i ∧ j₂ = j) ∨ (i₂ = j ∧ j₂ = i) := by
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
    · exact false_of_right_not_traversal_end hJ htrav₂ hi₂j₂ hb2 hiT hjT
  · by_cases hjT : j = i₂ ∨ j = j₂
    · exact false_of_left_not_traversal_end hJ htrav₂ hi₂j₂ hb1 hiT hjT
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

end PaperLib.PerfectGraph
