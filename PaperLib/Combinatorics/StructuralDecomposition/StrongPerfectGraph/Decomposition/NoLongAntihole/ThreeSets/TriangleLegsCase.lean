/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.Shapes
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CommonNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ReflectionAntihole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import Mathlib.Tactic.TypeStar

/-!
# Three complete sets and a triangle with legs

Let `G` be in `F₁₁`, and let `X₁, X₂, X₃` be anticonnected sets that are pairwise complete. Suppose
a set `F` disjoint from them is a triangle with legs for the sets of `Xᵢ`-complete vertices: three
disjoint paths run from the unique `Xᵢ`-complete vertex `vᵢ` of `F` to `uᵢ`, and the only edges
between different paths are the edges of the triangle `{u₁, u₂, u₃}`. This file shows that this
cannot happen. For each `i`, the vertices of the triangle other than `uᵢ` have a common nonneighbour
`xᵢ` in `Xᵢ`. The vertices `x₁, x₂, x₃` together with the legs without the triangle form a connected
set that catches the triangle, while no vertex of this set has two neighbours in the triangle. This
contradicts the result on sets that catch a triangle.

## Main results

* `false_of_triangleLegs`: a triangle with legs cannot occur

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X : Fin 3 → Set V} {F : Set V} {v u : Fin 3 → V}
  {P : Fin 3 → List V}

/-- For each `i`, some vertex of `X i` is nonadjacent to the two triangle vertices `u j` with
`j ≠ i`. If every leg is a single vertex, then the set `X 1 ∪ {u 0} ∪ X 2` is anticonnected and
complete to `X 0`, but each of its vertices sees `u 1` or `u 2`, which is impossible. So some leg
`P a` has positive length. Then no triangle vertex is `X a`-complete, and `v a` is not adjacent to
the triangle vertices other than `u a`. So the antipaths through `X i` can be compared with
antipaths through `X a` if `i ≠ a`, and with antipaths through `{v a}` if `i = a`. -/
private theorem exists_nonneighbour_of_triangleLegs (hG : InF11 G)
    (hXa : ∀ i, AnticonnectedSet G (X i)) (hXc : ∀ i j, i ≠ j → G.IsCompleteBetween (X i) (X j))
    (hFX : ∀ w ∈ F, ∀ i, w ∉ X i)
    (hF : IsTriangleLegs G F (fun i => {w | VertexComplete G w (X i)}) v u P) (i : Fin 3) :
    ∃ x ∈ X i, ∀ j, j ≠ i → ¬ G.Adj (u j) x := by
  obtain ⟨hv, hvF, hP, hPF, hne, hadj⟩ := hF
  have hvP := fun i => (hP i).ends_mem.1
  have huP := fun i => (hP i).ends_mem.2
  have huu : ∀ i j, i ≠ j → G.Adj (u i) (u j) := fun i j hij =>
    (hadj i j hij _ (huP i) _ (huP j)).mpr ⟨rfl, rfl⟩
  have huX : ∀ i j, i ≠ j → ¬ VertexComplete G (u i) (X j) := fun i j hij h =>
    hne i j hij _ (huP i) _ (hvP j) (hvF j _ (hPF i _ (huP i)) h)
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ u a := by
    by_contra! hvu
    have hu : ∀ i, VertexComplete G (u i) (X i) := fun i => hvu i ▸ hv i
    obtain ⟨x, hx, hux⟩ := not_vertexComplete_iff.mp (huX 0 2 (by decide))
    have hY : AnticonnectedSet G (X 1 ∪ {u 0} ∪ X 2) :=
      ConnectedSet.union ((hXa 1).union_singleton (huX 0 1 (by decide))) (hXa 2)
        (Or.inr ⟨u 0, Or.inr rfl, x, hx, fun h => hFX _ (hPF 0 _ (huP 0)) 2 (h ▸ hx), hux⟩)
    obtain ⟨y, (hy | rfl) | hy, h₁, h₂⟩ := exists_common_nonneighbour hG hY (hXa 0) (by
        rintro w ((hw | rfl) | hw) z hz
        exacts [hXc 1 0 (by decide) hw hz, hu 0 z hz, hXc 2 0 (by decide) hw hz])
      (huu 1 2 (by decide)) (fun h => huX 1 2 (by decide) fun z hz => h z (Or.inr hz))
      (fun h => huX 2 1 (by decide) fun z hz => h z (Or.inl (Or.inl hz)))
      (huX 1 0 (by decide)) (huX 2 0 (by decide))
    exacts [h₁ (hu 1 y hy), h₁ (huu 1 0 (by decide)), h₂ (hu 2 y hy)]
  have huXa : ∀ j, ¬ VertexComplete G (u j) (X a) := fun j => by
    by_cases hja : j = a
    · exact fun h => ha (hja ▸ (hvF a _ (hPF j _ (huP j)) h).symm)
    · exact huX j a hja
  obtain ⟨j, k, hj, hk, hjk⟩ := fin3_exists_others i
  obtain ⟨Z, hZ, hXZ, hjZ, hkZ⟩ : ∃ Z, AnticonnectedSet G Z ∧ G.IsCompleteBetween (X i) Z ∧
      ¬ VertexComplete G (u j) Z ∧ ¬ VertexComplete G (u k) Z := by
    by_cases hia : i = a
    · subst hia
      have hvu : ∀ l, l ≠ i → ¬ VertexComplete G (u l) {v i} := fun l hl h =>
        ha ((hadj l i hl _ (huP l) _ (hvP i)).mp (h _ rfl)).2
      exact ⟨{v i}, anticonnectedSet_singleton _, fun x hx w hw => hw ▸ (hv i x hx).symm,
        hvu j hj.symm, hvu k hk.symm⟩
    · exact ⟨X a, hXa a, hXc i a hia, huXa j, huXa k⟩
  obtain ⟨x, hx, hjx, hkx⟩ :=
    exists_common_nonneighbour hG (hXa i) hZ hXZ (huu j k hjk) (huX j i hj.symm) (huX k i hk.symm)
      hjZ hkZ
  refine ⟨x, hx, fun l hl => ?_⟩
  rcases (by omega : l = j ∨ l = k) with rfl | rfl
  exacts [hjx, hkx]

/-- Let `G` be in `F₁₁`, and let `X 0, X 1, X 2` be anticonnected and pairwise complete. Then no set
`F` disjoint from them is a triangle with legs for the sets of `X i`-complete vertices. -/
theorem false_of_triangleLegs [Finite V] (hG : InF11 G) (hXa : ∀ i, AnticonnectedSet G (X i))
    (hXc : ∀ i j, i ≠ j → G.IsCompleteBetween (X i) (X j)) (hFX : ∀ w ∈ F, ∀ i, w ∉ X i)
    (hF : IsTriangleLegs G F (fun i => {w | VertexComplete G w (X i)}) v u P) : False := by
  choose x hxX hxu using exists_nonneighbour_of_triangleLegs hG hXa hXc hFX hF
  obtain ⟨hv, -, hP, hPF, hne, hadj⟩ := hF
  have hvP := fun i => (hP i).ends_mem.1
  have huP := fun i => (hP i).ends_mem.2
  have huu : ∀ i j, i ≠ j → G.Adj (u i) (u j) := fun i j hij =>
    (hadj i j hij _ (huP i) _ (huP j)).mpr ⟨rfl, rfl⟩
  -- the leg `P i` without `u i`, together with `x i`
  let L : Fin 3 → Set V := fun i => {x i} ∪ ({w | w ∈ P i} \ {u i})
  have hxL : ∀ i, x i ∈ L i := fun i => Or.inl rfl
  have hL : ∀ i, ConnectedSet G (L i) := by
    refine fun i => (connectedSet_singleton G _).union_of_adj (hP i).connectedSet_sdiff_last ?_
    rintro ⟨w, hw, hwu⟩
    refine ⟨x i, rfl, v i, ⟨hvP i, fun h : v i = u i => hwu ?_⟩, (hv i _ (hxX i)).symm⟩
    have hPi : P i = [u i] := (h ▸ hP i).eq_singleton_of_self
    exact List.mem_singleton.mp (hPi ▸ hw)
  have huL : ∀ i j, u i ∉ L j := by
    rintro i j (h | ⟨h, hij⟩)
    · exact hFX _ (hPF i _ (huP i)) j ((h : u i = x j) ▸ hxX j)
    · exact hne i j (fun h => hij (h ▸ rfl)) _ (huP i) _ h rfl
  have hadjL : ∀ i j, i ≠ j → ∀ w ∈ L j, ¬ G.Adj (u i) w := by
    rintro i j hij w (rfl | ⟨hw, hwu⟩)
    · exact hxu j i hij
    · exact fun h => hwu ((hadj i j hij _ (huP i) w hw).mp h).2
  have hnbr : ∀ i, ∃ w ∈ L i, G.Adj (u i) w := by
    intro i
    by_cases h : v i = u i
    · exact ⟨x i, hxL i, h ▸ hv i _ (hxX i)⟩
    · obtain ⟨w, hw, hadj⟩ := (hP i).isPathList.exists_adj_mem
        ((hP i).two_le_length_of_ends_ne h) (huP i)
      exact ⟨w, Or.inr ⟨hw, hadj.ne'⟩, hadj⟩
  -- the union of the sets `L i` catches the triangle
  have hmem : ∀ w, w ∈ L 0 ∪ L 1 ∪ L 2 ↔ ∃ i, w ∈ L i := fun w => by
    simp [Fin.exists_fin_succ, or_assoc]
  have hconn : ConnectedSet G (L 0 ∪ L 1 ∪ L 2) :=
    ConnectedSet.union ((hL 0).union (hL 1) (Or.inr ⟨x 0, hxL 0, x 1, hxL 1,
      hXc 0 1 (by decide) (hxX 0) (hxX 1)⟩)) (hL 2) (Or.inr ⟨x 0, Or.inl (hxL 0), x 2, hxL 2,
        hXc 0 2 (by decide) (hxX 0) (hxX 2)⟩)
  have hnotMem : ∀ i, u i ∉ L 0 ∪ L 1 ∪ L 2 := fun i h =>
    ((hmem _).mp h).elim fun j => huL i j
  have hnbr' : ∀ i, ∃ w ∈ L 0 ∪ L 1 ∪ L 2, G.Adj (u i) w := fun i =>
    (hnbr i).imp fun w hw => ⟨(hmem w).mpr ⟨i, hw.1⟩, hw.2⟩
  have hcatch : Catches G (L 0 ∪ L 1 ∪ L 2) {u 0, u 1, u 2} :=
    catches_of_adj (huu 0 1 (by decide)) (huu 0 2 (by decide)) (huu 1 2 (by decide)) hconn
      (hnotMem 0) (hnotMem 1) (hnotMem 2) (hnbr' 0) (hnbr' 1) (hnbr' 2)
  rcases reflection_or_two_neighbours_of_catches hG.toInF7 hcatch with
    ⟨b₁, -, b₂, -, b₃, -, hrefl⟩ | ⟨f, hf, h⟩
  · simpa using hG.length_eq_four hrefl.isAntiholeList
  · obtain ⟨j, hj⟩ := (hmem f).mp hf
    have hfj : ∀ i, G.Adj (u i) f → i = j := fun i h =>
      by_contra fun hij => hadjL i j hij f hj h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      exact absurd ((hfj _ h).trans (hfj _ h').symm) (by decide)

end PaperLib.PerfectGraph
