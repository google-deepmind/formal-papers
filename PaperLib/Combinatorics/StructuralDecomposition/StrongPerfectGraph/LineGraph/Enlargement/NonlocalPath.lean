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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.AddTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.BranchExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SingleVertexCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import Mathlib.Tactic.TypeStar

/-!
# An enlargement from a nonlocal attachment path

Let `L(H)` be an appearance of a 3-connected graph `J` in a Berge graph `G`, and let `P` be a path
outside it whose ends are complete to the edges of `H` at two vertices `c₁` and `c₂` that lie on no
common branch. Suppose there are no other edges between `P` and `L(H)`. This file shows that some
enlargement `J'` of `J` appears in `G`. The appearance is nondegenerate, unless `J` is `K₄` and
`L(H)` is degenerate.

## Main results

* `exists_enlargement_of_nonlocal_attachment_path`: the enlargement
* `exists_enlargement_of_vertex_on_two_stars`: the case of a path with one vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge, `J` 3-connected, and `L(H)` an appearance of `J` in `G` with vertex set `K`.
Let `P` be a path off `K` whose only attachments in `K` are the edges of `H` at `c₁`, all adjacent
to the end `p₁`, and the edges at `c₂`, all adjacent to the end `p₂`, where `c₁` and `c₂` lie on no
common branch. Then some enlargement `J'` of `J` appears in `G`. This appearance is nondegenerate,
unless `J` is `K₄` and `L(H)` is degenerate. -/
theorem exists_enlargement_of_nonlocal_attachment_path {V U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U)
    (hJ : J.IsVertexConnected 3) (H : SimpleGraph W) (K : Set V)
    (happ : IsAppearance G J H K) (φ : H.lineGraph ≃g G.induce K)
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂) (hPK : ∀ x ∈ P, x ∉ K)
    (c₁ c₂ : W) (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (h₁ : ∀ x ∈ vertexStar φ c₁, G.Adj p₁ x)
    (h₂ : ∀ x ∈ vertexStar φ c₂, G.Adj p₂ x)
    (hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ y ∈ vertexStar φ c₁) ∨
      (x = p₂ ∧ y ∈ vertexStar φ c₂)) :
    ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V), IsAppearance G J' H' K' ∧
        ((Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H) →
          NondegenerateAppearance J' H') := by
  have hsub := happ.isBipartiteSubdivision
  have hc := (hsub.1.cyclicallyThreeConnected hJ).ne_and_not_adj_of_no_common_branch hnb
  obtain ⟨n, D, ρ, q, ψ, hext, -⟩ := exists_branchExtension_lineGraph_iso φ hP hPK hc.1 hc.2
    fun x hx e => by
      refine ⟨fun hxe => ?_, ?_⟩
      · simpa only [apply_mem_vertexStar_iff e.property] using hno x hx _ (φ e).property hxe
      · rintro (⟨rfl, he⟩ | ⟨rfl, he⟩)
        exacts [h₁ _ ((apply_mem_vertexStar_iff e.property).mpr he),
          h₂ _ ((apply_mem_vertexStar_iff e.property).mpr he)]
  obtain ⟨m, J', henl, hD⟩ := exists_enlargement_of_branchExtension hJ hsub.1 hnb hext
  exact ⟨m, J', henl, n, D, _,
    ⟨⟨hD, isBipartite_of_branchExtension hG hJ hsub hnb hext ψ⟩, ⟨ψ⟩⟩,
    nondegenerate_of_branchExtension hJ hsub.1 hext henl⟩

/-- Let `G` be Berge, `J` 3-connected, and `L(H)` an appearance of `J` in `G` with vertex set `K`.
Let `y` be a vertex off `K`, and suppose that the edges of `H` sent to neighbours of `y` are exactly
the edges at `c₁` or `c₂`, where `c₁` and `c₂` lie on no common branch. Suppose the appearance is
nondegenerate if `J` is isomorphic to `K₄`. Then some `J`-enlargement has a nondegenerate appearance
in `G`. -/
theorem exists_enlargement_of_vertex_on_two_stars {V U W : Type*} [Finite U] [Finite W]
    {G : SimpleGraph V} (hG : IsBerge G) {J : SimpleGraph U}
    (hJ : J.IsVertexConnected 3) {H : SimpleGraph W} {K : Set V}
    (happ : IsAppearance G J H K) (φ : H.lineGraph ≃g G.induce K) {y : V} (hyK : y ∉ K)
    {c₁ c₂ : W} (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (hstars : edgePreimage φ (G.neighborSet y) = H.incidenceSet c₁ ∪ H.incidenceSet c₂)
    (hnd : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H) :
    HasNondegenerateEnlargement G J := by
  obtain ⟨h₁, h₂, hno⟩ := adj_singleton_of_two_stars hstars
  obtain ⟨m, J', henl, n, H', K', happ', hnd'⟩ :=
    exists_enlargement_of_nonlocal_attachment_path G hG J hJ H K happ φ [y] y y
      (isPathFrom_singleton G y) (fun x hx => List.mem_singleton.mp hx ▸ hyK) c₁ c₂ hnb h₁ h₂ hno
  exact ⟨m, J', henl, n, H', K', happ', hnd' hnd⟩

end PaperLib.PerfectGraph
