/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OneSidedStrip
import Mathlib.Tactic.TypeStar

/-!
# The vertex before the last one

Let `P` be a path from `p₁` to `pₙ` such that `p₁` is `X`-complete and `pₙ` is the only `Y`-complete
vertex. Take an antipath from `pₙ` to a vertex of `Y` with interior in `X`. Then the vertex before
`pₙ` is not adjacent to the first interior vertex `x` of the antipath. The proof uses only the set
`A` of the vertices of the antipath after `pₙ` together with `Y`. This set is anticonnected, and `x`
is the only vertex of `A` not adjacent to `pₙ`. So the result is stated for such a set `A`.

## Main results

* `IsMixedEndsPath.not_adj_penultimate`: the vertex before `pₙ` is not adjacent to `x`
* `IsMixedEndsPath.not_vertexComplete_penultimate`: if `pₙ` is not `X`-complete, then the vertex
  before `pₙ` is not `X`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z : V} {X Y : Set V} {P : List V} {p₁ pₙ : V}

/-- Let `G` be in `F₇`, and let `A` be an anticonnected set with `Y ⊆ A ⊆ X ∪ Y`. If `x ∈ A ∩ X` is
the only vertex of `A` not adjacent to `pₙ`, then the vertex before `pₙ` is not adjacent to `x`.
Otherwise the path `pₙ₋₁-z-pₙ-x` of the complement and the sets `A` and `{p₁, …, pₙ₋₂}` contradict
statement 17.3 in the complement. This is statement 17.4 of Chudnovsky, Robertson, Seymour and
Thomas (2006). There `A` consists of `Y` and the interior of an antipath from `pₙ` through `X` to
`Y`. -/
theorem IsMixedEndsPath.not_adj_penultimate (h : IsMixedEndsPath G z X Y P p₁ pₙ) (hG : InF7 G)
    {A : Set V} (hA : AnticonnectedSet G A) (hYA : Y ⊆ A) (hAXY : A ⊆ X ∪ Y) {x : V} (hxA : x ∈ A)
    (hxX : x ∈ X) (hpx : ¬ G.Adj pₙ x) (honly : ∀ v ∈ A, ¬ G.Adj pₙ v → v = x) :
    ¬ G.Adj (P[P.length - 2]'(Nat.sub_lt (pos_of_gt h.two_lt_length) two_pos)) x := by
  intro hadj
  have hP := h.isPathFrom.isPathList
  have h3 := h.two_lt_length
  have hmem : P[P.length - 2] ∈ P := List.getElem_mem _
  have hsucc : P.length - 2 + 1 = P.length - 1 := by omega
  obtain ⟨y, hyY, hy⟩ := not_vertexComplete_iff.mp
    (mt (h.vertexComplete_right_getElem_iff (show P.length - 2 < P.length by omega)).mp (by omega))
  -- The vertices of `P` before the last two.
  have hT : ∀ v ∈ P.take (P.length - 2), ∃ (i : ℕ) (hi : i < P.length), i < P.length - 2 ∧
      P[i] = v := fun v hv => by
    obtain ⟨i, hi, hiv⟩ := mem_take_iff_exists_getElem.mp hv
    exact ⟨i, hi, hiv⟩
  have hTmem : ∀ (i : ℕ) (hi : i < P.length), i < P.length - 2 → P[i] ∈ P.take (P.length - 2) :=
    fun i hi hi' => mem_take_iff_exists_getElem.mpr ⟨i, hi, hi', rfl⟩
  obtain ⟨v, hv, hvA⟩ := exists_vertex_anticomplete_of_attached hG.compl (A := A)
    (Y := {v | v ∈ P.take (P.length - 2)}) (a := P[P.length - 2]) (a₀ := z) (b₀ := pₙ) (b := x) hA
    (IsPathList.connectedSet_setOf_mem (hP.take (by omega))).anticonnectedSet_compl
    ⟨fun he => h.hub_notMem (he ▸ hmem), fun hz => h.hub_not_adj _ hmem hz.symm⟩
    ⟨fun he => h.hub_notMem (he ▸ h.last_mem), h.hub_not_adj _ h.last_mem⟩
    (fun hc => hc.2 (h.isPathFrom.adj_penultimate (by omega)).symm)
    ⟨y, hYA hyY, h.ne_of_mem hmem (Or.inr hyY), hy⟩
    (fun hz => (h.hub_vertexComplete z (hAXY hz)).ne rfl)
    (fun v hv hc => hc.2 (h.hub_vertexComplete v (hAXY hv))) hxA
    ⟨h.ne_of_mem h.last_mem (Or.inl hxX), hpx⟩ (fun v hv hc => honly v hv hc.2)
    (fun hc => hc.2 hadj)
    (fun v hv => ⟨fun he => h.hub_notMem (he ▸ List.mem_of_mem_take hv),
      h.hub_not_adj v (List.mem_of_mem_take hv)⟩)
    (fun v hv => by
      obtain ⟨i, hi, hi', rfl⟩ := hT v hv
      rw [← h.isPathFrom.getElem_last]
      exact ⟨hP.ne_of_ne_index _ hi (by omega),
        hP.not_adj_of_gap _ hi (by omega) (by omega)⟩)
    (fun hc => (hc _ (hTmem (P.length - 3) (by omega) (by omega))).2
      ((hP.adj_iff _ _).mpr (Or.inr (by omega))))
    (fun hc => (hc _ (hTmem 0 (by omega) (by omega))).2 (by
      rw [h.isPathFrom.getElem_zero]; exact (h.vertexComplete_first x hxX).symm))
  -- The vertex `v` is `Y`-complete, but `pₙ` is the only such vertex.
  obtain ⟨i, hi, hi', rfl⟩ := hT v hv
  have := (h.vertexComplete_right_getElem_iff hi).mp fun y hy => by
    by_contra hn
    exact hvA y (hYA hy) ⟨h.ne_of_mem (List.getElem_mem hi) (Or.inr hy), hn⟩
  omega

/-- Let `G` be in `F₇`, and let `X ∪ Y` be anticonnected. If `pₙ` is not `X`-complete, then the
vertex before `pₙ` is not `X`-complete. -/
theorem IsMixedEndsPath.not_vertexComplete_penultimate (h : IsMixedEndsPath G z X Y P p₁ pₙ)
    (hG : InF7 G) (hXY : AnticonnectedSet G (X ∪ Y)) (hpₙ : ¬ VertexComplete G pₙ X) :
    ¬ VertexComplete G (P[P.length - 2]'(Nat.sub_lt (pos_of_gt h.two_lt_length) two_pos)) X := by
  obtain ⟨x, hxX, hx⟩ := not_vertexComplete_iff.mp hpₙ
  obtain ⟨y₀, hy₀⟩ := h.right_nonempty
  -- An antipath from `pₙ` that stops at its first vertex `y` in `Y`.
  obtain ⟨y, ⟨-, hyY⟩, q, hq, -, hqmem, hqY⟩ := hXY.exists_path_to_first_target (B := Y)
    ⟨x, Or.inl hxX, h.ne_of_mem h.last_mem (Or.inl hxX), hx⟩ ⟨y₀, Or.inr hy₀, hy₀⟩
    fun hp => h.notMem h.last_mem (Or.inr hp)
  obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hq.ne_nil
  obtain rfl : u = pₙ := Option.some.inj hq.head?_eq
  have hy : y ∈ r := (List.mem_cons.mp hq.ends_mem.2).resolve_left fun he =>
    h.notMem h.last_mem (Or.inr (he ▸ hyY))
  obtain ⟨w, r, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hy)
  have hnd := hq.nodup
  have huw : ¬ G.Adj u w := (hq.isPathList.adj_succ (i := 0) (by simp)).2
  have hsub : ∀ v ∈ w :: r, v ∈ X ∪ Y := fun v hv => hqmem v (List.mem_cons_of_mem _ hv) fun he =>
    (List.nodup_cons.mp hnd).1 (he ▸ hv)
  have hwX : w ∈ X := (hsub w List.mem_cons_self).resolve_right fun hw =>
    huw (h.vertexComplete_last w hw)
  refine fun hc => h.not_adj_penultimate hG (A := {v | v ∈ w :: r} ∪ Y)
    (ConnectedSet.union (IsPathList.connectedSet_setOf_mem
      (hq.isPathList.tail (by simp))) h.right_anticonnected (Or.inl ⟨y, hy, hyY⟩))
    Set.subset_union_right (Set.union_subset hsub Set.subset_union_right)
    (Or.inl List.mem_cons_self) hwX huw (fun v hv huv => ?_) (hc w hwX)
  rcases hv with hv | hv
  · exact (List.mem_cons.mp hv).resolve_right fun hv =>
      huv (IsAntipathList.adj_of_cons_cons hq.isPathList hv)
  · exact (huv (h.vertexComplete_last v hv)).elim

end PaperLib.PerfectGraph
