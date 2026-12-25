/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.DegenerateAppearances.StriationPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import Mathlib.Tactic.TypeStar

/-!
# A resolving vertex with a nonneighbour on a strip

Let `(S, T)` be a maximal striation, and let the other vertices be partitioned into the set `M` of
vertices with local neighbours and the set `N` of vertices that resolve the striation. Suppose a
vertex of `N` is not adjacent to a vertex `u` of the strip `Sᵢ`. This file shows that `G` then
admits a balanced skew partition. Let `N₁` be the anticomponent of `N` that contains the vertex of
`N`, and let `X` be the set of vertices complete to `N₁`. This set resolves the striation. Let `U`
be the component of the complement of `X ∪ N` that contains `u`. Then `U` has no neighbours in the
other strips. So `N₁` and the vertices of `X` with a neighbour in `U` form a cutset, and some vertex
of `X` in another strip lies outside it.

## Main results

* `MaximalStriationPartition.balancedSkewPartition_of_nonneighbour`: the balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {m n : ℕ} {S : Fin m → StripTriple V}
  {T : Fin n → StripTriple V} {M N : Set V}

namespace MaximalStriationPartition

/-- Let `X` resolve the striation, let `u` be a vertex of the strip `Sᵢ`, and let `U` be a component
of the complement of `X ∪ N` that contains `u`. Then `U` has no neighbours in the other strips. -/
private theorem anticomplete_of_component [Finite V] (h : MaximalStriationPartition G S T M N)
    {X : Set V} (hX : ResolvesStriation G S T X) {i : Fin m} {u : V} (hu : u ∈ (S i).vertices)
    {U : Set V} (hU : IsComponent G (X ∪ N)ᶜ U) (huU : u ∈ U) {k : Fin m} (hki : k ≠ i) :
    G.IsAntiCompleteBetween U (S k).vertices := by
  have hL := h.toIsStriation
  -- every vertex of `U` lies in `Sᵢ` or in a component of `M` with an attachment in `Sᵢ \ X`
  let Good : V → Prop := fun v => v ∈ (S i).vertices ∨
    ∃ F, IsComponent G M F ∧ v ∈ F ∧ ∃ a ∈ (S i).vertices, a ∉ X ∧ ∃ f ∈ F, G.Adj a f
  have key : ∀ x ∉ X, Good x → ∀ y, G.Adj x y → (∀ k, y ∈ (S k).vertices → k = i) ∧
      (∀ j, y ∈ (T j).vertices → y ∈ X) ∧ (y ∈ M → Good y) := by
    rintro x hxX (hx | ⟨F, hF, hxF, a, ha, haX, f, hf, haf⟩) y hxy
    · refine ⟨fun k hy => ?_, fun j hy => ?_, fun hy => ?_⟩
      · by_contra hki
        exact hL.anticomplete_strips hki hy hx hxy.symm
      · exact (hX.mem_or_mem (Set.mem_iUnion_of_mem i hx) (Set.mem_iUnion_of_mem j hy)
          hxy).resolve_left hxX
      · obtain ⟨F, hF, hyF⟩ := exists_isComponent_mem G M hy
        exact Or.inr ⟨F, hF, hyF, x, hx, hxX, y, hyF, hxy⟩
    · have hloc := h.localForStriation_attachments hF
      have haF : a ∈ attachments G F (striationVertices S T) :=
        ⟨strip_subset_striationVertices S T i ha, f, hf, haf⟩
      refine ⟨fun k hy => ?_, fun j hy => ?_, fun hy => ?_⟩
      · exact hloc.eq_of_nonempty
          ⟨y, ⟨strip_subset_striationVertices S T k hy, x, hxF, hxy.symm⟩, hy⟩ ⟨a, haF, ha⟩
      · have hay : G.Adj a y := hloc.isCompleteBetween ⟨haF, Set.mem_iUnion_of_mem i ha⟩
          ⟨⟨antistrip_subset_striationVertices S T j hy, x, hxF, hxy.symm⟩,
            Set.mem_iUnion_of_mem j hy⟩
        exact (hX.mem_or_mem (Set.mem_iUnion_of_mem i ha) (Set.mem_iUnion_of_mem j hy)
          hay).resolve_left haX
      · exact Or.inr ⟨F, hF, hF.mem_of_adj hxF hy hxy, a, ha, haX, f, hf, haf⟩
  have hgood : ∀ v ∈ U, Good v := fun v hv =>
    ((hU.connectedSet.reachableIn subset_rfl huU hv).mem_of_closed (C := {v | v ∈ U ∧ Good v})
      (fun x hx y hy hxy => by
        obtain ⟨hS, hT, hM⟩ := key x (fun hxX => hU.subset hx.1 (Or.inl hxX)) hx.2 y hxy
        refine ⟨hy, ?_⟩
        by_cases hyL : y ∈ striationVertices S T
        · rcases hyL with hyL | hyL <;> obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hyL
          · exact Or.inl (by rw [← hS k hk]; exact hk)
          · exact (hU.subset hy (Or.inl (hT k hk))).elim
        · exact hM ((h.mem_or_mem hyL).resolve_right fun hyN => hU.subset hy (Or.inr hyN)))
      ⟨huU, Or.inl hu⟩).2
  exact fun v hv y hy hvy =>
    hki ((key v (fun hvX => hU.subset hv (Or.inl hvX)) (hgood v hv) y hvy).1 k hy)

/-- Let the vertices off a maximal striation be partitioned into `M` and `N` as in
`MaximalStriationPartition`. If some vertex of `N` is not adjacent to some vertex of a strip, then
`G` admits a balanced skew partition. -/
theorem balancedSkewPartition_of_nonneighbour [Finite V] (h : MaximalStriationPartition G S T M N)
    {f : V} (hf : f ∈ N) {i : Fin m} {u : V} (hu : u ∈ (S i).vertices) (hfu : ¬ G.Adj f u) :
    AdmitsBalancedSkewPartition G := by
  have hL := h.toIsStriation
  obtain ⟨N₁, hN₁, hfN₁⟩ : ∃ N₁, IsAnticomponent G N N₁ ∧ f ∈ N₁ := exists_isComponent_mem Gᶜ N hf
  obtain ⟨X, hXdef⟩ : ∃ X, X = {v | VertexComplete G v N₁} := ⟨_, rfl⟩
  have hX : ResolvesStriation G S T X := by
    rw [hXdef]
    exact h.resolvesStriation_vertexComplete hN₁
  have hXN₁ : ∀ v ∈ X, VertexComplete G v N₁ := fun v hv => hXdef.subset hv
  have hNX : ∀ v ∈ N, v ∈ N₁ ∨ v ∈ X := fun v hv => or_iff_not_imp_left.mpr fun hv₁ =>
    hXdef.superset (hN₁.vertexComplete_of_notMem hv hv₁)
  obtain ⟨U, hU, huU⟩ := exists_isComponent_mem G (X ∪ N)ᶜ (v := u) fun hu' =>
    hu'.elim (fun huX => hfu (hXN₁ u huX f hfN₁).symm)
      fun huN => h.notMem_of_mem_right huN (strip_subset_striationVertices S T i hu)
  -- a neighbour of `U` outside `U` lies in `X` or in `N₁`
  have hnbr : ∀ x ∈ U, ∀ v, G.Adj x v → v ∉ U → v ∈ X ∨ v ∈ N₁ := by
    intro x hx v hxv hvU
    by_contra! hv
    exact hvU (hU.mem_of_adj hx (fun hv' => hv'.elim hv.1 fun hvN =>
      (hNX v hvN).elim hv.2 hv.1) hxv)
  -- some vertex of `X` on a rung through `u` has a neighbour in `U`
  have hY : {v | v ∈ X ∧ ∃ x ∈ U, G.Adj x v}.Nonempty := by
    obtain ⟨P, hP, huP⟩ := (hL.isStrip i).exists_isSRung_mem hu
    obtain ⟨y, hyP, hyX⟩ := hX.exists_mem i hP
    obtain ⟨x, -, hx, v, hvP, hvU, hxv⟩ :=
      (hP.connectedSet.reachableIn subset_rfl huP hyP).exists_adj_of_mem_of_notMem huU
        fun hyU => hU.subset hyU (Or.inl hyX)
    exact ⟨v, (hnbr x hx v hxv hvU).resolve_right fun hv => h.notMem_of_mem_right (hN₁.subset hv)
      (hP.mem_striationVertices_left hvP), x, hx, hxv⟩
  -- a vertex `q` of `X` in another strip has no neighbour in `U`
  obtain ⟨k, hik⟩ := hL.exists_ne_strip i
  obtain ⟨P, hP⟩ := (hL.isStrip k).exists_isSRung
  obtain ⟨q, hqP, hqX⟩ := hX.exists_mem k hP
  have hq : q ∉ N₁ ∪ {v | v ∈ X ∧ ∃ x ∈ U, G.Adj x v} := by
    rintro (hq | ⟨-, x, hx, hxq⟩)
    · exact h.notMem_of_mem_right (hN₁.subset hq) (hP.mem_striationVertices_left hqP)
    · exact h.anticomplete_of_component hX hu hU huU hik.symm hx
        (hP.mem_vertices hqP) hxq
  refine balancedSkewPartition_of_cutset h.isBerge ⟨f, hfN₁⟩ hY ⟨u, huU⟩
    (Set.disjoint_left.mpr fun v hv hvU => hU.subset hvU (Or.inr (hN₁.subset hv)))
    (Set.disjoint_left.mpr fun v hv hvU => hU.subset hvU (Or.inl hv.1))
    ⟨q, fun hq' => hq'.elim hq fun hqU => hU.subset hqU (Or.inl hqX)⟩
    (fun x hx y hy => (hXN₁ y hy.1 x hx).symm) (fun x hx v hxv => ?_)
    (Or.inr (Or.inl ⟨q, hq, Or.inl (hXN₁ q hqX)⟩))
  by_cases hvU : v ∈ U
  · exact Or.inr hvU
  · exact Or.inl ((hnbr x hx v hxv hvU).symm.imp_right fun hvX => ⟨hvX, x, hx, hxv⟩)

end MaximalStriationPartition

end PaperLib.PerfectGraph
