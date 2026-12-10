/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndsFromVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.SingleVertex.DifferentTraversals
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.SingleVertex.TraversalExists
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.EveryChoiceBroad
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.ReplaceOneRung
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.EnlargeStrip
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The minimal set has two distinct path ends

Let `F` be the minimal set in the proof of the attachment theorem for strip systems, and let it be
the vertex set of a path from `f₁` to `fn`. This file shows that `f₁ ≠ fn`. The ordered form of a
traversal only makes sense once this is known, so it is proved before the steps on traversals.
Suppose `f₁ = fn`, so that `F` is a single vertex. Weaker forms of the steps on traversals still
hold: every broad choice has some traversal, and every choice is broad. Fix a broad choice with
traversal `ij`. If every choice of rungs has `ij` as its traversal, then the conditions of a
traversal, read on many choices, show that `f₁` can be added to `N i`, `N j` and `S i j`, against
maximality. Otherwise two choices have different traversals, and the files on a single vertex give
an odd hole.

## Main results

* `path_ends_distinct`: the two ends differ

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Every vertex of `S_ij ∪ F` lies on a rung of the enlarged strip system. A rung of `S_ij` stays a
rung, since it misses `F`. The vertex `f₁` is a rung by itself, since it lies in `N_i` and `N_j` of
the enlarged system. -/
private theorem mem_rung_of_enlarged_strip {V U : Type*} [Finite V] [Finite U] {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {F : Set V} (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) {P : List V} {f₁ fn : V}
    (hP : IsPathFrom G P f₁ fn) (hfeq : f₁ = fn) (hf₁F : f₁ ∈ F) (hFsingle : F = {f₁})
    (hbroadUnique : ∀ (R : U → U → List V),
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R → ∃ (p : U) (q :
      U), IsTraversal G J N F f₁ fn R p q) {R₀ : U → U → List V} {i j : U}
    (htrav₀ : IsTraversal G J N F f₁ fn R₀ i j) (hij : J.Adj i j)
    (hswap : ∀ (R : U → U → List V) (p q : U), IsTraversal G J N F f₁ fn R p q →
      IsTraversal G J N F f₁ fn R q p)
    (hsame : ∀ (R : U → U → List V), RungChoice G J S N R → ∀ (p q : U),
      IsTraversal G J N F f₁ fn R p q → s(p, q) = s(i, j))
    (hkey : ∀ (u v : U), J.Adj u v → ∀ (L : List V), IsUVRung G J S N u v L → ∃ (R₂ : U → U →
      List V), R₂ u v = L ∧ IsTraversal G J N F f₁ fn R₂ i j)
    (hA : ∀ (u v : U), J.Adj u v → [u, v, i, j].Nodup → ∀ y ∈ S u v, ¬G.Adj y f₁)
    (hB : ∀ (w : U), w ≠ j → J.Adj i w → ∀ y ∈ S i w, G.Adj y f₁ → y ∈ N i)
    (hC : ∀ (w : U), w ≠ i → J.Adj j w → ∀ y ∈ S j w, G.Adj y f₁ → y ∈ N j)
    (hD : ∀ (w : U), w ≠ j → J.Adj i w → ∀ y ∈ N i ∩ S i w, G.Adj f₁ y)
    (hE : ∀ (w : U), w ≠ i → J.Adj j w → ∀ y ∈ N j ∩ S j w, G.Adj f₁ y) (hfmem : ∀ f ∈ F, f = f₁) :
    ∀ x ∈ S i j ∪ F, ∃ (R : List V), IsUVRung G J (fun (a b : U) => {z : V | z ∈ S a b ∨ s(a,
      b) = s(i, j) ∧ z ∈ F}) (fun (a : U) => {z : V | z ∈ N a ∨ (a = i ∨ a = j) ∧ z ∈ F}) i j R ∧
      x ∈ R := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  -- every vertex of `S_ij ∪ F` is on a rung of the enlarged system
  -- old rungs stay rungs
  have hlift : ∀ L : List V, IsUVRung G J S N i j L →
      IsUVRung G J
        (fun a b => {z : V | z ∈ S a b ∨ (s(a, b) = s(i, j) ∧ z ∈ F)})
        (fun a => {z : V | z ∈ N a ∨ ((a = i ∨ a = j) ∧ z ∈ F)}) i j L := by
    rintro L ⟨-, s, t, hpath, hsub, hsN, htN⟩
    have hnotF : ∀ z ∈ L, z ∉ F := by
      intro z hz hzF
      exact (hFcompl hzF) (strip_subset_vertices hij (hsub z hz))
    refine ⟨hij, s, t, hpath, ?_, ?_, ?_⟩
    · intro z hz
      exact Or.inl (hsub z hz)
    · intro z hz
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact (hsN z hz).mp h
        · exact absurd h (hnotF z hz)
      · intro h
        exact Or.inl ((hsN z hz).mpr h)
    · intro z hz
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact (htN z hz).mp h
        · exact absurd h (hnotF z hz)
      · intro h
        exact Or.inl ((htN z hz).mpr h)
  rintro x (hx | hx)
  · obtain ⟨L, hL, hxL⟩ := exists_uvRung_of_mem_strip hSN hij hx
    exact ⟨L, hlift L hL, hxL⟩
  · have hxe : x = f₁ := hfmem x hx
    subst hxe
    refine ⟨[x], ⟨hij, x, x, ⟨isPathList_singleton G x, rfl, rfl⟩, ?_, ?_, ?_⟩,
      List.mem_singleton_self x⟩
    · intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      exact Or.inr ⟨rfl, hx⟩
    · intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      exact ⟨fun _ => rfl, fun _ => Or.inr ⟨Or.inl rfl, hx⟩⟩
    · intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      exact ⟨fun _ => rfl, fun _ => Or.inr ⟨Or.inr rfl, hx⟩⟩

/-- An attachment of `f₁` on a strip other than `S_ij` lies in `N_i` or in `N_j`. On a strip at `i`
or at `j` this is given, and a strip at neither `i` nor `j` has no neighbour of `f₁`. -/
private theorem attachments_mem_of_enlarged_strip {V U : Type*} [Finite V] [Finite U]
    {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N)
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateStripSystem G J S N ∧ ¬∃ (n :
      ℕ) (H : SimpleGraph (Fin n)) (K' : Set V) (φ :
      H.lineGraph ≃g SimpleGraph.induce K' G), IsAppearance G J H K' ∧
      IsOvershadowedAppearance G H K' φ) {F : Set V}
    (hdisjActive : ∃ (u : U) (v : U) (u' : U) (v' : U), J.Adj u v ∧ J.Adj u' v' ∧ [u, v,
      u', v'].Nodup ∧ (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty ∧
      (attachments G F (stripSystemVertices J S) ∩ S u' v').Nonempty) {P : List V} {f₁ fn : V}
    (hP : IsPathFrom G P f₁ fn) (hfeq : f₁ = fn) (hf₁F : f₁ ∈ F) (hFsingle : F = {f₁})
    (hbroadUnique : ∀ (R : U → U → List V),
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R → ∃ (p : U) (q :
      U), IsTraversal G J N F f₁ fn R p q) {R₀ : U → U → List V} {i j : U}
    (htrav₀ : IsTraversal G J N F f₁ fn R₀ i j) (hij : J.Adj i j)
    (hswap : ∀ (R : U → U → List V) (p q : U), IsTraversal G J N F f₁ fn R p q →
      IsTraversal G J N F f₁ fn R q p)
    (hsame : ∀ (R : U → U → List V), RungChoice G J S N R → ∀ (p q : U),
      IsTraversal G J N F f₁ fn R p q → s(p, q) = s(i, j))
    (hkey : ∀ (u v : U), J.Adj u v → ∀ (L : List V), IsUVRung G J S N u v L → ∃ (R₂ : U → U →
      List V), R₂ u v = L ∧ IsTraversal G J N F f₁ fn R₂ i j)
    (hA : ∀ (u v : U), J.Adj u v → [u, v, i, j].Nodup → ∀ y ∈ S u v, ¬G.Adj y f₁)
    (hB : ∀ (w : U), w ≠ j → J.Adj i w → ∀ y ∈ S i w, G.Adj y f₁ → y ∈ N i)
    (hC : ∀ (w : U), w ≠ i → J.Adj j w → ∀ y ∈ S j w, G.Adj y f₁ → y ∈ N j)
    (hD : ∀ (w : U), w ≠ j → J.Adj i w → ∀ y ∈ N i ∩ S i w, G.Adj f₁ y)
    (hE : ∀ (w : U), w ≠ i → J.Adj j w → ∀ y ∈ N j ∩ S j w, G.Adj f₁ y) (hfmem : ∀ f ∈ F, f = f₁) :
    ∀ f ∈ F, ∀ (w x : U), J.Adj w x → s(w, x) ≠ s(i, j) → ∀ y ∈ S w x, G.Adj f y → f ∈ F ∧
      y ∈ N i ∨ f ∈ F ∧ y ∈ N j := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  -- the attachments of `f₁` outside `S_ij` lie in `N_i ∪ N_j`
  intro f hfF w x hwx hne y hyS hadj
  have hfe : f = f₁ := hfmem f hfF
  subst hfe
  have hadj' : G.Adj y f := hadj.symm
  by_cases hwi : w = i
  · subst hwi
    have hxj : x ≠ j := by rintro rfl; exact hne rfl
    exact Or.inl ⟨hfF, hB x hxj hwx y hyS hadj'⟩
  by_cases hwj : w = j
  · subst hwj
    have hxi : x ≠ i := by rintro rfl; exact hne Sym2.eq_swap
    exact Or.inr ⟨hfF, hC x hxi hwx y hyS hadj'⟩
  by_cases hxi : x = i
  · subst hxi
    rw [strip_symm hSN hwx] at hyS
    exact Or.inl ⟨hfF, hB w hwj hwx.symm y hyS hadj'⟩
  by_cases hxj : x = j
  · subst hxj
    rw [strip_symm hSN hwx] at hyS
    exact Or.inr ⟨hfF, hC w hwi hwx.symm y hyS hadj'⟩
  · exfalso
    have hnd : [w, x, i, j].Nodup := by
      have hwx' : w ≠ x := hwx.ne
      have hijne : i ≠ j := hij.ne
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        and_true, not_or]
      tauto
    exact hA w x hwx hnd y hyS hadj'

/-- The last step of the case of `path_ends_distinct` where every choice of rungs has traversal edge
`ij`. Adding `F` to the strip `S_ij` and to `N_i` and `N_j` gives a larger strip system, which
contradicts the maximality of `S`. -/
private theorem false_of_enlarged_strip {V U : Type*} [Finite V] [Finite U] {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N)
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateStripSystem G J S N ∧ ¬∃ (n :
      ℕ) (H : SimpleGraph (Fin n)) (K' : Set V) (φ :
      H.lineGraph ≃g SimpleGraph.induce K' G), IsAppearance G J H K' ∧
      IsOvershadowedAppearance G H K' φ) {F : Set V} (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ)
    (hFne : F.Nonempty)
    (hdisjActive : ∃ (u : U) (v : U) (u' : U) (v' : U), J.Adj u v ∧ J.Adj u' v' ∧ [u, v,
      u', v'].Nodup ∧ (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty ∧
      (attachments G F (stripSystemVertices J S) ∩ S u' v').Nonempty) {P : List V} {f₁ fn : V}
    (hP : IsPathFrom G P f₁ fn) (hfeq : f₁ = fn) (hf₁F : f₁ ∈ F) (hFsingle : F = {f₁})
    (hbroadUnique : ∀ (R : U → U → List V),
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R → ∃ (p : U) (q :
      U), IsTraversal G J N F f₁ fn R p q) {R₀ : U → U → List V} {i j : U}
    (htrav₀ : IsTraversal G J N F f₁ fn R₀ i j) (hij : J.Adj i j)
    (hswap : ∀ (R : U → U → List V) (p q : U), IsTraversal G J N F f₁ fn R p q →
      IsTraversal G J N F f₁ fn R q p)
    (hsame : ∀ (R : U → U → List V), RungChoice G J S N R → ∀ (p q : U),
      IsTraversal G J N F f₁ fn R p q → s(p, q) = s(i, j))
    (hkey : ∀ (u v : U), J.Adj u v → ∀ (L : List V), IsUVRung G J S N u v L → ∃ (R₂ : U → U →
      List V), R₂ u v = L ∧ IsTraversal G J N F f₁ fn R₂ i j)
    (hA : ∀ (u v : U), J.Adj u v → [u, v, i, j].Nodup → ∀ y ∈ S u v, ¬G.Adj y f₁)
    (hB : ∀ (w : U), w ≠ j → J.Adj i w → ∀ y ∈ S i w, G.Adj y f₁ → y ∈ N i)
    (hC : ∀ (w : U), w ≠ i → J.Adj j w → ∀ y ∈ S j w, G.Adj y f₁ → y ∈ N j)
    (hD : ∀ (w : U), w ≠ j → J.Adj i w → ∀ y ∈ N i ∩ S i w, G.Adj f₁ y)
    (hE : ∀ (w : U), w ≠ i → J.Adj j w → ∀ y ∈ N j ∩ S j w, G.Adj f₁ y) :
    False := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  -- ## The enlarged strip system
  have hFdisj : Disjoint F (stripSystemVertices J S) :=
    Set.disjoint_left.mpr fun z hz hz' => (hFcompl hz) hz'
  have hfmem : ∀ f : V, f ∈ F → f = f₁ := by
    intro f hf; rw [hFsingle] at hf; exact hf
  refine false_of_enlarge_strip_by_set
    G J S N hSN hmax i j hij F hFne hFdisj F F subset_rfl subset_rfl
    (fun a b => {z : V | z ∈ S a b ∨ (s(a, b) = s(i, j) ∧ z ∈ F)})
    (fun a => {z : V | z ∈ N a ∨ ((a = i ∨ a = j) ∧ z ∈ F)})
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `S'_ij = S_ij ∪ F`
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, true_and]
  · -- `S'_ji = S_ij ∪ F`
    have hs : S j i = S i j := (strip_symm hSN hij).symm
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Sym2.eq_swap, true_and, hs]
  · -- every other strip is unchanged
    intro x y hxy hne
    ext z
    simp only [Set.mem_ofPred_eq, hne, false_and, or_false]
  · -- `N'_i = N_i ∪ F`
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, true_or, true_and]
  · -- `N'_j = N_j ∪ F`
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, or_true, true_and]
  · -- every other neighbourhood is unchanged
    intro w hwi hwj
    ext z
    simp only [Set.mem_ofPred_eq, hwi, hwj, or_self, false_and, or_false]
  · exact attachments_mem_of_enlarged_strip hSN hK₄ hdisjActive hP hfeq hf₁F hFsingle hbroadUnique
      htrav₀ hij hswap hsame hkey hA hB hC hD hE hfmem
  · -- `f₁` is complete to `N_i ∩ S_iw` for `w ≠ j`
    intro w hiw hwj p hp y hy
    have hpe : p = f₁ := hfmem p hp
    subst hpe
    exact hD w hwj hiw y hy
  · -- `f₁` is complete to `N_j ∩ S_jw` for `w ≠ i`
    intro w hjw hwi p hp y hy
    have hpe : p = f₁ := hfmem p hp
    subst hpe
    exact hE w hwi hjw y hy
  · exact mem_rung_of_enlarged_strip hSN hFcompl hP hfeq hf₁F hFsingle hbroadUnique htrav₀ hij
      hswap hsame hkey hA hB hC hD hE hfmem

/-- The case of `path_ends_distinct` where every choice of rungs has traversal edge `ij`. Each rung
of a strip can be put into a choice of rungs with traversal `(i, j)`. So no strip of an edge
disjoint from `ij` has a neighbour of `f₁`, the attachments of `f₁` on the other strips at `i` and
`j` lie in `N_i` and `N_j`, and `f₁` is complete to the rest of `N_i` and `N_j`. Then the strip
system can be enlarged, which is impossible. -/
private theorem false_of_same_traversal_edge {V U : Type*} [Finite V] [Finite U] {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N)
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateStripSystem G J S N ∧ ¬∃ (n :
      ℕ) (H : SimpleGraph (Fin n)) (K' : Set V) (φ :
      H.lineGraph ≃g SimpleGraph.induce K' G), IsAppearance G J H K' ∧
      IsOvershadowedAppearance G H K' φ) {F : Set V} (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ)
    (hFne : F.Nonempty)
    (hdisjActive : ∃ (u : U) (v : U) (u' : U) (v' : U), J.Adj u v ∧ J.Adj u' v' ∧ [u, v,
      u', v'].Nodup ∧ (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty ∧
      (attachments G F (stripSystemVertices J S) ∩ S u' v').Nonempty) {P : List V} {f₁ fn : V}
    (hP : IsPathFrom G P f₁ fn) (hfeq : f₁ = fn) (hf₁F : f₁ ∈ F) (hFsingle : F = {f₁})
    (hfnF : fn ∈ F)
    (hbroadUnique : ∀ (R : U → U → List V),
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R → ∃ (p : U) (q :
      U), IsTraversal G J N F f₁ fn R p q) {R₀ : U → U → List V}
    (hR₀broad : BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R₀)
    (hallBroad : ∀ (R : U → U → List V), RungChoice G J S N R →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R) {i j : U}
    (htrav₀ : IsTraversal G J N F f₁ fn R₀ i j) (hij : J.Adj i j)
    (hswap : ∀ (R : U → U → List V) (p q : U), IsTraversal G J N F f₁ fn R p q →
      IsTraversal G J N F f₁ fn R q p)
    (hsame : ∀ (R : U → U → List V), RungChoice G J S N R → ∀ (p q : U),
      IsTraversal G J N F f₁ fn R p q → s(p, q) = s(i, j)) :
    False := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  -- ## Every choice has traversal edge `ij`: enlarge the strip system
  -- a choice of rungs taking a prescribed rung on one edge, with traversal `(i,j)`
  have hkey : ∀ (u v : U), J.Adj u v → ∀ L : List V, IsUVRung G J S N u v L →
      ∃ R₂ : U → U → List V, R₂ u v = L ∧ IsTraversal G J N F f₁ fn R₂ i j := by
    intro u v huv L hL
    obtain ⟨R₂, hR₂, hR₂uv, -⟩ :=
      exists_rung_choice_replacing
        hSN R₀ hR₀broad.1 huv hL
    obtain ⟨p, q, htrav₂⟩ := hbroadUnique R₂ (hallBroad R₂ hR₂)
    have hpq := hsame R₂ hR₂ p q htrav₂
    rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨R₂, hR₂uv, htrav₂⟩
    · exact ⟨R₂, hR₂uv, hswap R₂ _ _ htrav₂⟩
  -- (A) no strip of an edge disjoint from `ij` has a neighbour of `f₁`
  have hA : ∀ (u v : U), J.Adj u v → [u, v, i, j].Nodup → ∀ y ∈ S u v, ¬ G.Adj y f₁ := by
    intro u v huv hnd y hy hadj
    obtain ⟨L, hL, hyL⟩ := exists_uvRung_of_mem_strip hSN huv hy
    obtain ⟨R₂, hR₂uv, htrav₂⟩ := hkey u v huv L hL
    refine htrav₂.2.2.2 u v huv hnd ?_ hf₁F hadj
    rw [hR₂uv]; exact hyL
  -- (B) an attachment on a strip at `i` other than `S_ij` lies in `N_i`
  have hB : ∀ w : U, w ≠ j → J.Adj i w → ∀ y ∈ S i w, G.Adj y f₁ → y ∈ N i := by
    intro w hw hiw y hy hadj
    obtain ⟨L, hL, hyL⟩ := exists_uvRung_of_mem_strip hSN hiw hy
    obtain ⟨R₂, hR₂uv, htrav₂⟩ := hkey i w hiw L hL
    obtain ⟨r, -, hrN, hu⟩ := htrav₂.2.1 w hw hiw
    have hyR : y ∈ {x : V | x ∈ R₂ i w} := by
      rw [hR₂uv]; exact hyL
    have hyr : y = r := (hu.2.2.2 y hyR f₁ hf₁F hadj).1
    rw [hyr]; exact hrN
  -- (C) the same at `j`
  have hC : ∀ w : U, w ≠ i → J.Adj j w → ∀ y ∈ S j w, G.Adj y f₁ → y ∈ N j := by
    intro w hw hjw y hy hadj
    obtain ⟨L, hL, hyL⟩ := exists_uvRung_of_mem_strip hSN hjw hy
    obtain ⟨R₂, hR₂uv, htrav₂⟩ := hkey j w hjw L hL
    obtain ⟨r, -, hrN, hu⟩ := htrav₂.2.2.1 w hw hjw
    have hyR : y ∈ {x : V | x ∈ R₂ j w} := by
      rw [hR₂uv]; exact hyL
    have hyr : y = r := (hu.2.2.2 y hyR fn hfnF (by rw [← hfeq]; exact hadj)).1
    rw [hyr]; exact hrN
  -- (D) `f₁` is complete to `N_i \ S_ij`
  have hD : ∀ w : U, w ≠ j → J.Adj i w → ∀ y ∈ N i ∩ S i w, G.Adj f₁ y := by
    intro w hw hiw y hy
    obtain ⟨L, hL, hyL⟩ := exists_uvRung_of_mem_strip hSN hiw hy.2
    obtain ⟨R₂, hR₂uv, htrav₂⟩ := hkey i w hiw L hL
    obtain ⟨r, hrR, hrN, hu⟩ := htrav₂.2.1 w hw hiw
    have hrL : r ∈ L := by rw [← hR₂uv]; exact hrR
    obtain ⟨-, s, t, -, -, hsN, -⟩ := hL
    have h1 : y = s := (hsN y hyL).mp hy.1
    have h2 : r = s := (hsN r hrL).mp hrN
    have hyr : y = r := by rw [h1, h2]
    rw [hyr]
    exact hu.2.2.1.symm
  -- (E) the same at `j`
  have hE : ∀ w : U, w ≠ i → J.Adj j w → ∀ y ∈ N j ∩ S j w, G.Adj f₁ y := by
    intro w hw hjw y hy
    obtain ⟨L, hL, hyL⟩ := exists_uvRung_of_mem_strip hSN hjw hy.2
    obtain ⟨R₂, hR₂uv, htrav₂⟩ := hkey j w hjw L hL
    obtain ⟨r, hrR, hrN, hu⟩ := htrav₂.2.2.1 w hw hjw
    have hrL : r ∈ L := by rw [← hR₂uv]; exact hrR
    obtain ⟨-, s, t, -, -, hsN, -⟩ := hL
    have h1 : y = s := (hsN y hyL).mp hy.1
    have h2 : r = s := (hsN r hrL).mp hrN
    have hyr : y = r := by rw [h1, h2]
    rw [hyr, hfeq]
    exact hu.2.2.1.symm
  exact false_of_enlarged_strip hSN hmax hK₄ hFcompl hFne hdisjActive hP hfeq hf₁F hFsingle
    hbroadUnique htrav₀ hij hswap hsame hkey hA hB hC hD hE

/-- Let `(S, N)` be a maximal `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and
suppose no `J`-enlargement has a nondegenerate appearance in `G`. If `J` is isomorphic to `K₄`,
suppose the system is nondegenerate and no appearance of `J` in `G` is overshadowed. Let `F` be a
nonempty connected set outside the system with no major vertex, whose attachments are not local, and
suppose every connected subset of `F` whose attachments are not local equals `F`. Suppose also that
for every choice of rungs forming a line graph `L(H)`, the neighbours of no vertex of `F` saturate
`L(H)`, and `L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Suppose two edges of `J` with four
distinct ends have strips meeting the attachments of `F`. If `F` is the vertex set of a path from
`f₁` to `fn`, then `f₁ ≠ fn`. -/
theorem path_ends_distinct {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateStripSystem G J S N ∧
      ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V) (φ : H.lineGraph ≃g G.induce K'),
          IsAppearance G J H K' ∧ IsOvershadowedAppearance G H K' φ)
    (F : Set V) (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) (hFne : F.Nonempty)
    (hFconn : ConnectedSet G F)
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
        (φ : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v} →
        FormsLineGraph G J S N R H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (hdisjActive : ∃ u v u' v' : U, J.Adj u v ∧ J.Adj u' v' ∧ [u, v, u', v'].Nodup ∧
      (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty ∧
      (attachments G F (stripSystemVertices J S) ∩ S u' v').Nonempty)
    (P : List V) (f₁ fn : V) (hP : IsPathFrom G P f₁ fn) (hPF : F = {x : V | x ∈ P}) :
    f₁ ≠ fn := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  intro hfeq
  -- ## `n = 1`: the path is the single vertex `f₁`
  have hf₁F : f₁ ∈ F := by
    rw [hPF]; exact List.mem_of_mem_head? hP.head?_eq
  have hFsingle : F = ({f₁} : Set V) := by
    rw [hPF]
    ext z
    constructor
    · intro hz
      exact eq_of_mem_of_ends_eq hP hfeq z hz
    · rintro rfl
      rw [← hPF]; exact hf₁F
  have hfnF : fn ∈ F := by rw [← hfeq]; exact hf₁F
  -- Unique traversals and broad choices, in the unordered form.
  have hbroadUnique : ∀ R : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R →
      ∃ p q : U, IsTraversal G J N F f₁ fn R p q := by
    intro R hBroad
    exact exists_traversal_of_broadChoice
      G hG J hJ S N hSN hnoenl F hFcompl hFconn hFmin hallNotSat P f₁ fn hP hPF R hBroad
  obtain ⟨R₀, hR₀broad⟩ :=
    exists_broad_choice hSN
      (attachments G F (stripSystemVertices J S)) hdisjActive
  have hallBroad : ∀ R : U → U → List V, RungChoice G J S N R →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R :=
    broadChoice_of_rungChoice_of_exists_traversal
      G J hJ S N F f₁ fn hf₁F hfnF ⟨R₀, hR₀broad⟩ hbroadUnique
  obtain ⟨i, j, htrav₀⟩ := hbroadUnique R₀ hR₀broad
  have hij : J.Adj i j := htrav₀.1
  -- with `f₁ = f_n` a traversal may be read in either direction
  have hswap : ∀ (R : U → U → List V) (p q : U),
      IsTraversal G J N F f₁ fn R p q → IsTraversal G J N F f₁ fn R q p := by
    intro R p q h
    refine ⟨h.1.symm, ?_, ?_, ?_⟩
    · intro w hw hqw
      rw [hfeq]
      exact h.2.2.1 w hw hqw
    · intro w hw hpw
      rw [← hfeq]
      exact h.2.1 w hw hpw
    · intro u v huv hnd2
      refine h.2.2.2 u v huv ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        and_true, not_or] at hnd2 ⊢
      tauto
  by_cases hsame : ∀ R : U → U → List V, RungChoice G J S N R →
      ∀ p q : U, IsTraversal G J N F f₁ fn R p q → s(p, q) = s(i, j)
  · exact false_of_same_traversal_edge hSN hmax hK₄ hFcompl hFne hdisjActive hP hfeq hf₁F hFsingle
      hfnF hbroadUnique hR₀broad hallBroad htrav₀ hij hswap hsame
  · push Not at hsame
    obtain ⟨R, hR, p, q, htrav, hne⟩ := hsame
    exact false_of_hasDifferentTraversals_of_ends_eq
      G hG J hJ S N hSN hK₄ F hFcompl hallNotSat P f₁ fn hP hPF hfeq hbroadUnique hallBroad
      ⟨R₀, R, i, j, p, q, hR₀broad.1, hR, htrav₀, htrav, Ne.symm hne⟩

end PaperLib.PerfectGraph
