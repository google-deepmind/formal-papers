/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.NonlocalAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Paths with nonlocal attachments for `J` on any finite type

The result on paths with nonlocal attachments is stated for a graph `J` on `Fin m`. The proof about
connected sets and strip systems applies it to a graph `J` on any finite type. This file moves the
result along a bijection with `Fin m`. Being a subdivision is kept when the subdivided graph is
replaced by an isomorphic one, by renaming the map on vertices and the tracks. Being 3-connected is
kept as well.

## Main results

* `isSubdivision_of_iso_base`: subdivisions of isomorphic graphs
* `exists_path_of_nonlocal_attachments_of_fintype`: the result for `J` on any finite type

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If `H` is a subdivision of `J` and `J` is isomorphic to `J'`, then `H` is a subdivision of `J'`.
-/
theorem isSubdivision_of_iso_base {U U' W : Type*} {J : SimpleGraph U} {J' : SimpleGraph U'}
    {H : SimpleGraph W} (e : J ≃g J') (h : IsSubdivision J H) : IsSubdivision J' H := by
  obtain ⟨ι, T, hinj, htrack, hlen, hrev, hdisj, hnotrange, hcover, hedges⟩ := h
  have hadj : ∀ a b : U', J'.Adj a b → J.Adj (e.symm a) (e.symm b) := by
    intro a b hab
    exact e.symm.map_rel_iff.mpr hab
  have hsymminj : Function.Injective (fun a : U' => e.symm a) := EquivLike.injective e.symm
  have hsym2 : ∀ a b c d : U', s(a, b) ≠ s(c, d) →
      s(e.symm a, e.symm b) ≠ s(e.symm c, e.symm d) := by
    intro a b c d hne heq
    refine hne ?_
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hsymminj h1, hsymminj h2]
    · rw [Sym2.eq_swap, hsymminj h1, hsymminj h2]
  refine ⟨fun a => ι (e.symm a), fun a b => T (e.symm a) (e.symm b), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact fun a b hab => hsymminj (hinj hab)
  · exact fun a b hab => htrack _ _ (hadj a b hab)
  · exact fun a b hab => hlen _ _ (hadj a b hab)
  · exact fun a b hab => hrev _ _ (hadj a b hab)
  · exact fun a b c d hab hcd hne =>
      hdisj _ _ _ _ (hadj a b hab) (hadj c d hcd) (hsym2 a b c d hne)
  · intro a b hab w hw hmem
    refine hnotrange _ _ (hadj a b hab) w hw ?_
    obtain ⟨a', ha'⟩ := hmem
    exact ⟨e.symm a', ha'⟩
  · intro w
    rcases hcover w with ⟨u, hu⟩ | ⟨u, v, huv, hw⟩
    · exact Or.inl ⟨e u, by simpa using hu⟩
    · exact Or.inr ⟨e u, e v, by simpa using e.map_rel_iff.mpr huv, by simpa using hw⟩
  · rw [hedges]
    ext f
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨u, v, huv, hf⟩
      exact ⟨e u, e v, e.map_rel_iff.mpr huv, by simpa using hf⟩
    · rintro ⟨a, b, hab, hf⟩
      exact ⟨e.symm a, e.symm b, hadj a b hab, hf⟩

/-- The result on paths with nonlocal attachments, for a 3-connected graph `J` on any finite type.
Let `G` be Berge, let `H` on `Fin n` be a bipartite subdivision of `J`, and let `φ` be an
isomorphism from `L(H)` to the subgraph induced on `K`. Let `N c` be the set of images of the edges
at `c`. Let `F` be a connected set outside `K` whose attachments are not local for `L(H)` and which
has no vertex major for `L(H)`. Then there is a path of `F` from `p₁` to `p₂` with one of the
following. Either `p₁` and `p₂` are complete to `N c₁` and `N c₂` for vertices `c₁` and `c₂` of `H`
on no common branch, with no other edges from the path to `K`. Or there is a branch from `b₁` to
`b₂`, carrying a path `R` of `G`, for which one of the four subcases of the branch outcome holds. -/
theorem exists_path_of_nonlocal_attachments_of_fintype {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (N : Fin n → Set V)
    (hN : ∀ c : Fin n, N c =
      {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (F : Set V) (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hnotlocal : ¬ LocalForLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G F K})
    (hnomajor : ∀ x ∈ F, ¬ MajorForLineGraph G H K φ x) :
    ∃ (P : List V) (p₁ p₂ : V), IsPathFrom G P p₁ p₂ ∧ (∀ x ∈ P, x ∈ F) ∧
      ((∃ c₁ c₂ : Fin n,
          (¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) ∧
          (∀ x ∈ N c₁, G.Adj p₁ x) ∧ (∀ x ∈ N c₂, G.Adj p₂ x) ∧
          (∀ x ∈ P, ∀ y ∈ K, G.Adj x y → (x = p₁ ∧ y ∈ N c₁) ∨ (x = p₂ ∧ y ∈ N c₂))) ∨
       (∃ (b₁ b₂ : Fin n) (q : List (Fin n)) (R : List V) (r₁ r₂ : V),
          b₁ ∈ branchVertices H ∧ b₂ ∈ branchVertices H ∧
          IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
          IsPathList G R ∧
          {x : V | x ∈ R} =
            {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
              e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V)} ∧
          N b₁ ∩ {x : V | x ∈ R} = {r₁} ∧ N b₂ ∩ {x : V | x ∈ R} = {r₂} ∧
          (((∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧
            (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
              (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
           ((∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N b₂ \ {r₂}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
              (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N b₂ \ {r₂}) ∨
              (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
            (Even (pathLength P) ↔ Even (pathLength R))) ∨
           (p₁ = p₂ ∧ (∀ x ∈ (N b₁ ∪ N b₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
            (∀ y ∈ K, G.Adj p₁ y → y ∈ N b₁ ∪ N b₂ ∪ {z : V | z ∈ R}) ∧
            Even (pathLength R)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N b₂ \ {r₂}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
              (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N b₂ \ {r₂})) ∧
            Even (pathLength P))))) := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  obtain ⟨J', ⟨e⟩⟩ := exists_iso_fin J
  exact exists_path_of_nonlocal_attachments G hG (Nat.card U) J'
    (isKConnected_of_iso e hJ) n H K
    ⟨isSubdivision_of_iso_base e hsub.1, hsub.2⟩ φ N hN F hFK hFconn hnotlocal hnomajor

end PaperLib.PerfectGraph
