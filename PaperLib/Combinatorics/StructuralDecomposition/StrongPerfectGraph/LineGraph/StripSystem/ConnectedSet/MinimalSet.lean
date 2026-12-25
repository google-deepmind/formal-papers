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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.NondegenerateChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Saturation.MajorOrEnlargement
import Mathlib.Tactic.TypeStar

/-!
# A minimal connected set with nonlocal attachments

The proof of the attachment theorem for strip systems assumes, for a contradiction, that the
attachments of a connected set `F` are not local. It then replaces `F` by a smallest connected
subset whose attachments are not local. This file collects the hypotheses on this subset in one
structure and proves that the subset exists. Two of its properties need an argument. No vertex of
`F` saturates a choice of rungs, since by the saturation theorem for strip systems such a vertex
would be major. And if `J` is `K₄`, then every choice of rungs is nondegenerate, by the result on
choices of rungs in a nondegenerate system.

The file also gives two consequences of the minimality. A connected subset of `F` with two
attachments that do not form a local pair is all of `F`. And if `F` is the vertex set of a path, and
the last vertex of the path has a neighbour `b`, then a vertex `a` such that `{a, b}` is not local
can only be adjacent to the first vertex of the path.

## Main definitions

* `MinimalNonlocalSet`: a minimal connected set with nonlocal attachments

## Main results

* `exists_minimalNonlocalSet`: such a set exists when the attachment theorem fails
* `MinimalNonlocalSet.eq_of_not_local_pair`: a connected subset with a nonlocal pair is everything
* `MinimalNonlocalSet.eq_first_of_adj`: neighbours on a path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*}

/-- The setting for the proof of the attachment theorem. The pair `(S, N)` is a maximal `J`-strip
system in a Berge graph `G`, where `J` is 3-connected, and no `J`-enlargement has a nondegenerate
appearance in `G`. The set `F` is nonempty, connected and outside the system, its attachments are
not local, and it is minimal with these properties. For every choice of rungs forming a line graph
`L(H)`, the neighbours of no vertex of `F` saturate `L(H)`, and `L(H)` is nondegenerate if `J` is
`K₄`. In a finite graph no set has all these properties, by `MinimalNonlocalSet.false`. The
structure only holds the assumptions of a proof by contradiction. -/
structure MinimalNonlocalSet (G : SimpleGraph V) (J : SimpleGraph U) (S : U → U → Set V)
    (N : U → Set V) (F : Set V) : Prop where
  /-- The graph `G` is Berge. -/
  isBerge : IsBerge G
  /-- The graph `J` is 3-connected. -/
  isVertexConnected : J.IsVertexConnected 3
  /-- The pair `(S, N)` is a `J`-strip system. -/
  isJStripSystem : IsJStripSystem G J S N
  /-- The strip system is maximal. -/
  maximal : MaximalStripSystem G J S N
  /-- No `J`-enlargement has a nondegenerate appearance in `G`. -/
  not_enlargement : ¬ HasNondegenerateEnlargement G J
  /-- The set `F` is outside the system. -/
  subset_compl : F ⊆ (stripSystemVertices J S)ᶜ
  /-- The set `F` is not empty. -/
  nonempty : F.Nonempty
  /-- The set `F` is connected. -/
  connectedSet : ConnectedSet G F
  /-- The attachments of `F` are not local. -/
  not_local : ¬ LocalForStripSystem J S N (attachments G F (stripSystemVertices J S))
  /-- A connected subset of `F` whose attachments are not local is equal to `F`. -/
  minimal : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
    ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F
  /-- The neighbours of a vertex of `F` do not saturate any choice of rungs. -/
  not_saturates : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V)
    (φ : H.lineGraph ≃g G.induce (rungUnion J R)), FormsLineGraph G J S N R H →
      ∀ y ∈ F, ¬ SaturatesLineGraph H (edgePreimage φ (G.neighborSet y))
  /-- If `J` is `K₄`, then every choice of rungs is nondegenerate. -/
  nondegenerate : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V),
    FormsLineGraph G J S N R H → Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateAppearance J H

/-- Let `(S, N)` be a maximal `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and
suppose no `J`-enlargement has a nondegenerate appearance in `G`. If `J` is isomorphic to `K₄`,
suppose the system is nondegenerate and no appearance of `J` in `G` is overshadowed. Let `F` be a
connected set outside the system with no vertex major for it. If the attachments of `F` are not
local, then some set satisfies `MinimalNonlocalSet`. -/
theorem exists_minimalNonlocalSet [Finite V] [Finite U] {G : SimpleGraph V} (hG : IsBerge G)
    {J : SimpleGraph U} (hJ : J.IsVertexConnected 3) {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) (hmax : MaximalStripSystem G J S N)
    (hnoenl : ¬ HasNondegenerateEnlargement G J)
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateStripSystem G J S N ∧ ¬ HasOvershadowedAppearance G J)
    {F : Set V} (hF : F ⊆ (stripSystemVertices J S)ᶜ) (hFconn : ConnectedSet G F)
    (hFmajor : ∀ f ∈ F, ¬ MajorForStripSystem G J S N f)
    (hFlocal : ¬ LocalForStripSystem J S N (attachments G F (stripSystemVertices J S))) :
    ∃ F₀ : Set V, MinimalNonlocalSet G J S N F₀ := by
  obtain ⟨F₀, hF₀F, hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun F' : Set V => ConnectedSet G F' ∧
      ¬ LocalForStripSystem J S N (attachments G F' (stripSystemVertices J S))) F ⟨hFconn, hFlocal⟩
  obtain ⟨hF₀conn, hF₀local⟩ := hmin.prop
  refine ⟨F₀, ⟨hG, hJ, hSN, hmax, hnoenl, hF₀F.trans hF, ?_, hF₀conn, hF₀local, ?_, ?_, ?_⟩⟩
  · -- the attachments of the empty set are local
    by_contra hempty
    obtain rfl : F₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    obtain ⟨u⟩ := hJ.nonempty
    exact hF₀local (Or.inl ⟨u, fun _ ⟨_, f, hf, _⟩ => (Set.notMem_empty f hf).elim⟩)
  · exact fun F₁ h₁ h₂ h₃ => hmin.eq_of_subset ⟨h₂, h₃⟩ h₁
  · intro n H R φ hForms y hy hsat
    have hyV : y ∉ stripSystemVertices J S := hF (hF₀F hy)
    rcases saturatesStripSystem_or_enlargement_or_overshadowed hG hJ hSN
      (fun hJ₄ => (hK₄ hJ₄).1) hyV hForms φ hsat with hS | henl | ⟨hJ₄, hover⟩
    · exact hFmajor y (hF₀F hy) ⟨hyV, hS.inter_vertices⟩
    · exact hnoenl henl
    · exact (hK₄ hJ₄).2 hover
  · exact fun n H R hForms hJ₄ => nondegenerateAppearance_of_formsLineGraph hG hJ hSN
      (hK₄ hJ₄).1 (hK₄ hJ₄).2 hForms

namespace MinimalNonlocalSet

variable {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} {F : Set V}

/-- If a connected subset of `F` has two attachments that do not form a local pair, then it is equal
to `F`. -/
theorem eq_of_not_local_pair (h : MinimalNonlocalSet G J S N F) {F₁ : Set V} (hF₁ : F₁ ⊆ F)
    (hconn : ConnectedSet G F₁) {x y : V} (hx : x ∈ attachments G F₁ (stripSystemVertices J S))
    (hy : y ∈ attachments G F₁ (stripSystemVertices J S))
    (hxy : ¬ LocalForStripSystem J S N ({x, y} : Set V)) : F₁ = F :=
  h.minimal F₁ hF₁ hconn fun hlocal =>
    hxy (hlocal.mono (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)))

/-- Let `F` be the vertex set of a path from `p` to `q`. Let `a` and `b` be vertices of the strip
system that do not form a local pair, and let `b` be adjacent to `q`. Then `p` is the only possible
neighbour of `a` in `F`. If `a` had another neighbour, then removing `p` from `F` would leave a
connected set with the attachments `a` and `b`. -/
theorem eq_first_of_adj (h : MinimalNonlocalSet G J S N F) {P : List V} {p q : V}
    (hP : IsPathFrom G P p q) (hPF : {z : V | z ∈ P} = F) {a b : V}
    (ha : a ∈ stripSystemVertices J S) (hb : b ∈ stripSystemVertices J S)
    (hab : ¬ LocalForStripSystem J S N ({a, b} : Set V)) (hbq : G.Adj b q) {f : V} (hf : f ∈ F)
    (haf : G.Adj a f) : f = p := by
  by_contra hfp
  subst hPF
  obtain ⟨hp, hq⟩ := hP.ends_mem
  have hqp : q ≠ p := fun e => hfp (hP.eq_of_mem_of_ends_eq e.symm f hf)
  have heq := h.eq_of_not_local_pair Set.sdiff_subset hP.connectedSet_sdiff_first
    ⟨ha, f, ⟨hf, hfp⟩, haf⟩ ⟨hb, q, ⟨hq, hqp⟩, hbq⟩ hab
  exact (heq.superset hp).2 rfl

end MinimalNonlocalSet

end PaperLib.PerfectGraph
