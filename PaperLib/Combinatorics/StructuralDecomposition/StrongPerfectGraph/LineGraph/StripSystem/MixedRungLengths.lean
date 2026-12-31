/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.EnlargeStrip
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungParity
import Mathlib.Tactic.TypeStar

/-!
# A strip with rungs of mixed length

Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. This file states
that if some strip has a rung of length zero and a rung of positive length, then some appearance of
`J` in `G` is overshadowed. The vertex `y` of the zero rung lies in both end sets of the strip
`S u v`. By the result on rung parity, the other rung is even, so it has length at least two. Choose
rungs that form a line graph `L(H)` and use this longer rung on `uv`. Its branch in `H` has odd
length at least three. By the axioms of a strip system, `y` is adjacent to all vertices of `N u`
outside `S u v`. Only one chosen vertex of `N u` lies in `S u v`, the first vertex of the longer
rung. So `y` misses at most one edge at the end of the branch for `u`, and the same holds for `v`.

A strip gets such rungs when a path outside the system attaches to the ends of a rung of length zero
in the same way as the rung itself. Adding this path to the strip gives a larger strip system.

## Main results

* `exists_overshadowed_of_mixed_rungs`: an overshadowed appearance
* `exists_overshadowed_of_path_beside_zero_rung`: the case of a path beside a rung of length zero

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let a choice of rungs `R` give the vertices of a subgraph isomorphic to `L(H)` through `φ`, and
let `d` be a vertex of `H` whose edges are all sent into `N a`. If `y` lies in `N a ∩ S a b` for an
edge `ab` of `J`, then `y` is adjacent to the images of all but at most one edge at `d`. -/
private theorem subsingleton_nonadjacent_edges {V U W : Type*} {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {R : U → U → List V} (hR : RungChoice G J S N R) {H : SimpleGraph W}
    {φ : H.lineGraph ≃g G.induce (rungUnion J R)} {a b : U} (hab : J.Adj a b) {d : W}
    (hd : ∀ e : H.edgeSet, d ∈ (e : Sym2 W) → (φ e : V) ∈ N a) {y : V} (hy : y ∈ N a ∩ S a b) :
    (H.incidenceSet d \ edgePreimage φ (G.neighborSet y)).Subsingleton := by
  obtain ⟨s, -, -, -, hs⟩ := (hR.isUVRung a b hab).exists_head
  -- an edge at `d` whose image is not adjacent to `y` is sent to the first vertex of `R a b`
  have key : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), d ∈ e → ¬ G.Adj y (φ ⟨e, he⟩) →
      (φ ⟨e, he⟩ : V) = s := by
    intro e he hde hnadj
    have hxN := hd ⟨e, he⟩ hde
    obtain ⟨w, haw, hxw⟩ := hSN.mem_Nuv_of_mem_N hxN
    have hbw : b = w := by
      by_contra hne
      exact hnadj (hSN.stripSystemNuv_complete hab haw hne hy hxw)
    subst hbw
    exact hs _ (hR.mem_of_mem_strip hSN (φ ⟨e, he⟩).property hab hxw.2) hxN
  rintro e ⟨⟨he, hde⟩, hey⟩ f ⟨⟨hf, hdf⟩, hfy⟩
  exact edge_eq_of_apply_eq φ he hf ((key e he hde fun h => hey ⟨he, h⟩).trans
    (key f hf hdf fun h => hfy ⟨hf, h⟩).symm)

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. If for some
edge `uv` of `J` one `uv`-rung has length zero and another `uv`-rung has positive length, then some
appearance of `J` in `G` is overshadowed. This is statement 8.2 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem exists_overshadowed_of_mixed_rungs {V U : Type*} [Finite U] {G : SimpleGraph V}
    (hG : IsBerge G) {J : SimpleGraph U} (hJ : J.IsVertexConnected 3) {S : U → U → Set V}
    {N : U → Set V} (hSN : IsJStripSystem G J S N) {u v : U} {R₀ R₁ : List V}
    (hR₀ : IsUVRung G J S N u v R₀) (hR₀len : pathLength R₀ = 0) (hR₁ : IsUVRung G J S N u v R₁)
    (hR₁len : 1 ≤ pathLength R₁) : HasOvershadowedAppearance G J := by
  obtain ⟨huv, hstrip, s, t, hpath, hNu, hNv⟩ := id hR₀
  have hst : s = t := by
    by_contra h
    have := hpath.one_le_pathLength_of_ends_ne h
    omega
  have hsR : s ∈ R₀ := hpath.ends_mem.1
  have hyS : s ∈ S u v := hstrip s hsR
  have hyS' : s ∈ S v u := by
    rw [← hSN.symm u v huv]
    exact hyS
  have hev : Even (pathLength R₁) :=
    (even_pathLength_iff_of_isUVRung hG hJ hSN hR₀ hR₁).mp (by
        rw [hR₀len]; exact ⟨0, rfl⟩)
  -- change any choice of rungs so that it uses the longer rung on `uv`
  obtain ⟨_, hchoice, -⟩ := hSN.exists_rungChoice_meeting ∅
  obtain ⟨R, hR, hRuv, -⟩ := hSN.exists_rungChoice_replacing hchoice hR₁
  obtain ⟨n, H, hForms⟩ := exists_formsLineGraph_of_rungs G hG J hJ S N hSN hR
  obtain ⟨φ⟩ := hForms.isAppearance.nonempty_iso
  obtain ⟨ι, B, hB⟩ := exists_branch_dictionary hJ hSN hForms φ
  have hlen : pathLength (B u v) = pathLength R₁ + 1 := by rw [hB.pathLength_eq huv, hRuv]
  have hge : 3 ≤ pathLength (B u v) := by
    obtain ⟨k, hk⟩ := hev
    omega
  have hodd : Odd (pathLength (B u v)) := by
    rw [hlen]
    exact hev.add_one
  refine ⟨n, H, _, φ, hForms.isAppearance, B u v, ι u, ι v, s, hB.isBranch huv, hB.isTrackFrom huv,
    hodd, hge, ?_, ?_⟩
  · exact subsingleton_nonadjacent_edges hSN hR huv (fun e => (hB.mem_iff u e).mp)
      ⟨(hNu s hsR).mpr rfl, hyS⟩
  · exact subsingleton_nonadjacent_edges hSN hR huv.symm (fun e => (hB.mem_iff v e).mp)
      ⟨(hNv s hsR).mpr hst, hyS'⟩

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and let some
`uv`-rung have length zero. Let `P` be a path outside the system with different ends `p₁` and `p₂`,
whose only edges to the strips other than `S u v` join `p₁` to all vertices in `N u` and `p₂` to all
vertices in `N v`. Then some appearance of `J` in `G` is overshadowed, since adding `P` to the strip
`S u v` gives a strip system in which `P` is a `uv`-rung of positive length. -/
theorem exists_overshadowed_of_path_beside_zero_rung {V U : Type*} [Finite U]
    {G : SimpleGraph V} (hG : IsBerge G) {J : SimpleGraph U} (hJ : J.IsVertexConnected 3)
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N) {u v : U} {R P : List V}
    (hR : IsUVRung G J S N u v R) (hR0 : pathLength R = 0) {p₁ p₂ : V} (hP : IsPathFrom G P p₁ p₂)
    (hne : p₁ ≠ p₂) (hPS : ∀ x ∈ P, x ∉ stripSystemVertices J S)
    (hadj : ∀ x ∈ P, ∀ a b : U, J.Adj a b → s(a, b) ≠ s(u, v) → ∀ y ∈ S a b,
      (G.Adj x y ↔ (x = p₁ ∧ y ∈ N u) ∨ (x = p₂ ∧ y ∈ N v))) :
    HasOvershadowedAppearance G J := by
  have huv := hR.adj
  obtain ⟨hp₁, hp₂⟩ := hP.ends_mem
  let A : U → Set V := fun w => {x | (w = u ∧ x = p₁) ∨ (w = v ∧ x = p₂)}
  have hAu : ∀ x ∈ P, (x ∈ N u ∪ A u ↔ x = p₁) := fun x hx =>
    ⟨fun h => h.elim (fun h => absurd (hSN.N_subset_vertices u h) (hPS x hx)) fun h =>
      h.elim And.right fun h => absurd h.1 huv.ne, fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
  have hAv : ∀ x ∈ P, (x ∈ N v ∪ A v ↔ x = p₂) := fun x hx =>
    ⟨fun h => h.elim (fun h => absurd (hSN.N_subset_vertices v h) (hPS x hx)) fun h =>
      h.elim (fun h => absurd h.1 huv.ne') And.right, fun h => Or.inr (Or.inr ⟨rfl, h⟩)⟩
  have hA : ∀ w, ∀ f ∈ A w, f ∈ {x | x ∈ P} ∧ (w = u ∨ w = v) := by
    rintro w f (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨hp₁, Or.inl rfl⟩, ⟨hp₂, Or.inr rfl⟩]
  have hsys := hSN.largerStrip huv (F := {x | x ∈ P}) hPS hA
    (fun x hx a b hab hne y hy => (hadj x hx a b hab hne y hy).trans ⟨fun h => h.elim
      (fun h => ⟨u, Or.inl ⟨rfl, h.1⟩, h.2⟩) fun h => ⟨v, Or.inr ⟨rfl, h.1⟩, h.2⟩, by
        rintro ⟨w, ⟨rfl, h⟩ | ⟨rfl, h⟩, hy⟩
        exacts [Or.inl ⟨h, hy⟩, Or.inr ⟨h, hy⟩]⟩)
    fun f hf => ⟨P, p₁, p₂, hP, fun x hx => Or.inr hx, hAu, hAv, hf⟩
  exact exists_overshadowed_of_mixed_rungs hG hJ hsys
    (isUVRung_largerStrip (F := {x | x ∈ P}) hPS (fun w f hf => (hA w f hf).1) hR) hR0
    ⟨huv, fun x hx => Or.inr ⟨hx, rfl⟩, p₁, p₂, hP, hAu, hAv⟩ (hP.one_le_pathLength_of_ends_ne hne)

end PaperLib.PerfectGraph
