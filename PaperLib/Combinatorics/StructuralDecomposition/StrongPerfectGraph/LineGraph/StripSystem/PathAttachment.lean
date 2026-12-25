/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.NonlocalPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungOfBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.NonlocalAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.Incidence
import Mathlib.Tactic.TypeStar

/-!
# Paths with nonlocal attachments to a choice of rungs

Let `(S, N)` be a `J`-strip system in a Berge graph, with `J` 3-connected, and let `R` be a choice
of rungs. The rungs form a line graph `L(H)`, so the results on sets with nonlocal attachments to a
line graph apply. This file states them for the rungs, so that `H` does not occur any more. Let `F`
be a connected set off the rungs whose attachments on the rungs are not local, such that no vertex
of `F` sees all but at most one vertex of the rungs in each set `N u`. Then there are two cases. In
the first case an enlargement of `J` appears in `G`. In the second case there are an edge `ij` of
`J` and a path in `F` that attaches to the rung `R i j` and to the rungs next to it in one of four
ways.

The two ends of the edge `ij` come from a branch of `H`. This branch joins two branch-vertices,
which belong to vertices `i` and `j` of `J`, and its edges are the vertices of the rung `R i j`.

## Main results

* `BranchAlternatives.first_or_off_rung`: two cases instead of the four ways
* `exists_enlargement_or_path_beside_rung`: the enlargement or the path beside a rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {R : U → U → List V} {F : Set V}

/-- Let a path `P` from `p₁` to `p₂` attach to a branch in one of the four ways of
`BranchAlternatives`, and let `R` be the path of the branch. In the first way, `p₂` has a neighbour
on `R` other than `r₁`. In each of the other three ways, the edges between `P` and the vertices of
`K` off `R` join `p₁` to all these vertices in `N₁`, and `p₂` to all these vertices in `N₂`. -/
theorem BranchAlternatives.first_or_off_rung {K N₁ N₂ : Set V} {P Q : List V} {p₁ p₂ r₁ r₂ : V}
    (h : BranchAlternatives G K N₁ N₂ Q r₁ r₂ P p₁ p₂) (hP : IsPathFrom G P p₁ p₂) (hr₁ : r₁ ∈ Q)
    (hr₂ : r₂ ∈ Q) :
    ((∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) ∧ (∃ x ∈ {y | y ∈ Q} \ {r₁}, G.Adj p₂ x) ∧
      ∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
        (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ {z | z ∈ Q} \ {r₁})) ∨
    ((∀ z ∈ N₁, z ∉ Q → G.Adj p₁ z) ∧ (∀ z ∈ N₂, z ∉ Q → G.Adj p₂ z) ∧
      ∀ x ∈ P, ∀ z ∈ K, z ∉ Q → G.Adj x z → (x = p₁ ∧ z ∈ N₁) ∨ (x = p₂ ∧ z ∈ N₂)) := by
  have h₁ : ∀ {z}, z ∉ Q → z ≠ r₁ := fun hz h => hz (h ▸ hr₁)
  have h₂ : ∀ {z}, z ∉ Q → z ≠ r₂ := fun hz h => hz (h ▸ hr₂)
  rcases h with h | ⟨hN₁, hN₂, hno, -⟩ | ⟨rfl, hN, hno, -⟩ | ⟨-, hN₁, hN₂, hno, -⟩
  · exact Or.inl h
  · refine Or.inr ⟨fun z hz hzQ => hN₁ z ⟨hz, h₁ hzQ⟩, fun z hz hzQ => hN₂ z ⟨hz, h₂ hzQ⟩,
      fun x hx z hz hzQ hxz => ?_⟩
    rcases hno x hx z hz hxz with h | h | h | h
    exacts [Or.inl ⟨h.1, h.2.1⟩, Or.inr ⟨h.1, h.2.1⟩, absurd h.2 (h₁ hzQ), absurd h.2 (h₂ hzQ)]
  · have h₁₂ : ∀ {z}, z ∉ Q → z ∉ ({r₁, r₂} : Set V) := fun hz h => h.elim (h₁ hz) (h₂ hz)
    refine Or.inr ⟨fun z hz hzQ => hN z ⟨Or.inl hz, h₁₂ hzQ⟩,
      fun z hz hzQ => hN z ⟨Or.inr hz, h₁₂ hzQ⟩, fun x hx z hz hzQ hxz => ?_⟩
    have hxp : x = p₁ := hP.eq_of_mem_of_ends_eq rfl x hx
    rw [hxp] at hxz
    rcases hno z hz hxz with (h | h) | h
    exacts [Or.inl ⟨hxp, h⟩, Or.inr ⟨hxp, h⟩, absurd h hzQ]
  · refine Or.inr ⟨fun z hz hzQ => hN₁ z ⟨hz, h₁ hzQ⟩, fun z hz hzQ => hN₂ z ⟨hz, h₂ hzQ⟩,
      fun x hx z hz hzQ hxz => ?_⟩
    exact (hno x hx z hz (h₁ hzQ) hxz).imp (And.imp_right And.left) (And.imp_right And.left)

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and let `K`
be the set of vertices on the chosen rungs `R`. Let `F` be a connected set off `K` whose attachments
in `K` are not local, such that no vertex of `F` sees all but at most one vertex of each `N u ∩ K`.
Then one of two cases holds. In the first case some enlargement of `J` appears in `G`. This
appearance is nondegenerate, unless `J` is `K₄` and the rungs form a degenerate appearance. In the
second case, for some edge `ij` of `J` with rung `R i j` from `r₁` to `r₂`, a path of `G` in `F`
attaches to `R i j` and to `N i ∩ K` and `N j ∩ K` in one of the four ways of `BranchAlternatives`.
-/
theorem exists_enlargement_or_path_beside_rung [Finite V] [Finite U] (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hSN : IsJStripSystem G J S N) (hR : RungChoice G J S N R)
    (hFK : F ⊆ (rungUnion J R)ᶜ) (hF : ConnectedSet G F)
    (hloc : ¬ LocalForStripSystem J S N (attachments G F (rungUnion J R)))
    (hmajor : ∀ f ∈ F, ¬ ∀ u, ((N u ∩ rungUnion J R) \ G.neighborSet f).Subsingleton) :
    (∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V), IsAppearance G J' H' K' ∧
        ((∀ (n : ℕ) (H : SimpleGraph (Fin n)), FormsLineGraph G J S N R H →
          Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H) →
          NondegenerateAppearance J' H')) ∨
    ∃ i j, J.Adj i j ∧ ∃ (P : List V) (p₁ p₂ r₁ r₂ : V), IsPathFrom G P p₁ p₂ ∧ (∀ x ∈ P, x ∈ F) ∧
      IsPathFrom G (R i j) r₁ r₂ ∧ (∀ x ∈ R i j, (x ∈ N i ↔ x = r₁)) ∧
      (∀ x ∈ R i j, (x ∈ N j ↔ x = r₂)) ∧
      BranchAlternatives G (rungUnion J R) (N i ∩ rungUnion J R) (N j ∩ rungUnion J R) (R i j)
        r₁ r₂ P p₁ p₂ := by
  obtain ⟨n, H, hForms⟩ := exists_formsLineGraph_of_rungs G hG J hJ S N hSN hR
  obtain ⟨φ⟩ := hForms.isAppearance.nonempty_iso
  obtain ⟨P, p₁, p₂, hP, hPF, hout⟩ :=
    exists_path_of_nonlocal_attachments hG hJ hForms.isAppearance.isBipartiteSubdivision φ hFK hF
      (fun h => hloc ((localForLineGraph_iff_localForStripSystem hJ hSN hForms φ
        fun x (hx : x ∈ attachments G F _) => hx.1).mp h))
      fun f hf h => hmajor f hf ((saturatesLineGraph_iff_subsingleton hJ hSN hForms φ _).mp h.2)
  rcases hout with ⟨c₁, c₂, hnb, hc₁, hc₂, hattach⟩ |
    ⟨b₁, b₂, q, L, r₁, r₂, hb₁, hb₂, hq, hqfrom, hL, hLq, hr₁, hr₂, hcases⟩
  · obtain ⟨m, J', henl, n', H', K', happ', hnd⟩ := exists_enlargement_of_nonlocal_attachment_path
      G hG J hJ H _ hForms.isAppearance φ P p₁ p₂ hP (fun z hz => hFK (hPF z hz)) c₁ c₂ hnb hc₁
        hc₂ hattach
    exact Or.inl ⟨m, J', henl, n', H', K', happ', fun h => hnd (h n H hForms)⟩
  -- the ends of the branch are vertices `i` and `j` of `J`, and its rung is `R i j`
  obtain ⟨i, j, hij, hi, hj, hqR, -⟩ := exists_rung_of_branch hJ hSN hForms φ hq hqfrom
  rw [vertexStar_eq_inter hi] at hr₁ hcases
  rw [vertexStar_eq_inter hj] at hr₂ hcases
  obtain ⟨⟨hr₁N, -⟩, hr₁L⟩ := hr₁.superset (Set.mem_singleton r₁)
  obtain ⟨⟨hr₂N, -⟩, hr₂L⟩ := hr₂.superset (Set.mem_singleton r₂)
  have hLR : {z | z ∈ L} = {z | z ∈ R i j} := hLq.trans hqR
  obtain ⟨s, t, hst, hs, ht⟩ := (hR.isUVRung i j hij).exists_isPathFrom
  obtain rfl := (hs r₁ (hLR.subset hr₁L)).mp hr₁N
  obtain rfl := (ht r₂ (hLR.subset hr₂L)).mp hr₂N
  have hlen : pathLength L = pathLength (R i j) := congrArg (· - 1)
    ((List.perm_ext_iff_of_nodup hL.nodup hst.nodup).mpr (Set.ext_iff.mp hLR)).length_eq
  refine Or.inr ⟨i, j, hij, P, p₁, p₂, r₁, r₂, hP, hPF, hst, hs, ht, ?_⟩
  simpa only [BranchAlternatives, hLR, hlen] using hcases

end PaperLib.PerfectGraph
