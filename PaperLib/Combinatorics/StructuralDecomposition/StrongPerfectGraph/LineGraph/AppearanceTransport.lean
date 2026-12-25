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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import Mathlib.Tactic.TypeStar

/-!
# Moving an appearance along an isomorphism

This file transports bipartite subdivisions and appearances along an isomorphism `H ≃g H'`. In
particular an appearance with a subdivision on any finite type gives one with a subdivision on a
type `Fin n`, which is the form used in the definition of `Appears`. The file also shows that a
subgraph of `H` has its line graph inside the line graph of `H`.

## Main results

* `exists_lineGraph_iso_induce_of_subgraph`: line graphs of subgraphs
* `IsBipartiteSubdivision.map`: bipartite subdivisions transport along an isomorphism of the
  subdivision
* `IsAppearance.exists_fin_nondegenerateAppearance`: a nondegenerate appearance with a subdivision
  on `Fin n`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {α β V U : Type*}

/-- A graph isomorphic to a degenerate appearance of `K₄` is one too. -/
private theorem degenerateK4Appearance_of_iso {Vx Wx : Type*} {A : SimpleGraph Vx}
    {B : SimpleGraph Wx} (ψ : A ≃g B) (h : DegenerateK4Appearance A) :
    DegenerateK4Appearance B := by
  obtain ⟨a, b, c, d, hnd, h1, h2, h3, h4, hbr⟩ := h
  refine ⟨ψ a, ψ b, ψ c, ψ d, by simpa using hnd.map ψ.injective, ψ.map_adj_iff.mpr h1,
    ψ.map_adj_iff.mpr h2, ψ.map_adj_iff.mpr h3, ψ.map_adj_iff.mpr h4, ?_⟩
  rw [branchVertices_image_of_iso ψ]
  simpa [Set.image_insert_eq] using Set.image_mono hbr

/-- If the line graph of `H` is isomorphic to `G` restricted to `K`, then for every subgraph `S` of
`H` there is `K' ⊆ K` such that the line graph of `S` is isomorphic to `G` restricted to `K'`. -/
theorem exists_lineGraph_iso_induce_of_subgraph {Vx W : Type*} {G : SimpleGraph Vx}
    {H : SimpleGraph W} {K : Set Vx} (φ : H.lineGraph ≃g G.induce K) (S : H.Subgraph) :
    ∃ K' : Set Vx, K' ⊆ K ∧ Nonempty (S.coe.lineGraph ≃g G.induce K') := by
  let f : S.coe.lineGraph ↪g G :=
    (S.coeCopy.toLineGraphEmbedding.trans φ.toEmbedding).trans (SimpleGraph.Embedding.induce K)
  refine ⟨Set.range f, ?_, ⟨f.isoInduceRange⟩⟩
  rintro _ ⟨e, rfl⟩
  exact (φ _).property

/-- If `H` is a bipartite subdivision of `J` and `H ≃g H'`, then `H'` is a bipartite subdivision of
`J`. -/
theorem IsBipartiteSubdivision.map {J : SimpleGraph U} {H : SimpleGraph α}
    {H' : SimpleGraph β} (ψ : H ≃g H') (h : IsBipartiteSubdivision J H) :
    IsBipartiteSubdivision J H' :=
  ⟨h.1.of_iso ψ, SimpleGraph.Colorable.of_hom ψ.symm.toHom h.2⟩

/-- An appearance of `J` in `G` with subdivision `H` gives an appearance with any graph `H'`
isomorphic to `H`, on the same vertex set `K`. -/
private theorem isAppearance_map {J : SimpleGraph U} {H : SimpleGraph α} {H' : SimpleGraph β}
    (ψ : H ≃g H') {G : SimpleGraph V} {K : Set V} (happ : IsAppearance G J H K) :
    IsAppearance G J H' K :=
  ⟨happ.isBipartiteSubdivision.map ψ, happ.nonempty_iso.map ψ.lineGraph.symm.trans⟩

/-- If the appearance of `J` given by `H` is not degenerate and `H'` is isomorphic to `H`, then the
appearance given by `H'` is not degenerate either. -/
private theorem nondegenerateAppearance_map {J : SimpleGraph U} {H : SimpleGraph α}
    {H' : SimpleGraph β} (ψ : H ≃g H') (h : NondegenerateAppearance J H) :
    NondegenerateAppearance J H' := by
  rintro (⟨hk4, hd⟩ | ⟨hnk4, hk33, ⟨e⟩⟩)
  · exact h (Or.inl ⟨hk4, degenerateK4Appearance_of_iso ψ.symm hd⟩)
  · exact h (Or.inr ⟨hnk4, hk33, ⟨ψ.trans e⟩⟩)

/-- A nondegenerate appearance with a subdivision on any finite type gives one with a subdivision on
a type `Fin n`. -/
theorem IsAppearance.exists_fin_nondegenerateAppearance [Finite α] {G : SimpleGraph V}
    {J : SimpleGraph U} {H : SimpleGraph α} {K : Set V} (happ : IsAppearance G J H K)
    (hnd : NondegenerateAppearance J H) :
    ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G J H' K' ∧ NondegenerateAppearance J H' := by
  let ψ := SimpleGraph.Iso.map (Finite.equivFin α) H
  exact ⟨_, _, K, isAppearance_map ψ happ, nondegenerateAppearance_map ψ hnd⟩

end PaperLib.PerfectGraph
