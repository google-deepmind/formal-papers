/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.OppositeRimNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.FirstNeighbourHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# The second vertex of a tail

Let `(C, Y)` be an optimal wheel with no kite, and let `T` be a tail for a rim vertex `z` that
starts `z-y`. For a wheel system with hub `Y ∪ {y}` and height `t + 1`, the vertex `y` has a
neighbour in `A_t ∪ {x_{t+1}}`. The proof assumes otherwise. Let `w` be the first vertex of `T` with
a neighbour in `A_t`. By the previous files, `w` or `x_{t+1}` is adjacent to every `Y`-complete
vertex of `A_t`, so to both ends of a `Y`-complete rim edge. Then this vertex has too many rim
neighbours.

## Main results

* `exists_adj_second_tail_vertex`: `y` has a neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {z y : V} {x : ℕ → V}
  {R : List V} {t : ℕ}

/-- Let `z-y-R` be a path to a vertex `e ∈ A` with a neighbour in `A`, where `z` and `y` have no
neighbour in `A`. Let `w` be the first vertex of the path with a neighbour in `A`, and let `u` be
the part between `y` and `w`. Then `w` is not in `A` and is not adjacent to `z`, and `y`, `w` and
the vertices of `u` are internal vertices of the path. -/
private theorem exists_first_adj {A : Set V} {e : V} (hP : IsPathFrom G (z :: y :: R) z e)
    (hzA : VertexAnticomplete G z A) (hyA : VertexAnticomplete G y A) (heA : e ∈ A)
    (he : ∃ a ∈ A, G.Adj e a) :
    ∃ u w, IsPathFrom G (z :: y :: (u ++ [w])) z w ∧ w ∉ A ∧ ¬ G.Adj z w ∧
      (∃ a ∈ A, G.Adj w a) ∧ (∀ v ∈ u, VertexAnticomplete G v A) ∧
      ∀ v ∈ y :: (u ++ [w]), v ∈ interior (z :: y :: R) := by
  have heR : e ∈ R := by
    have hmem := hP.ends_mem.2
    simp only [List.mem_cons] at hmem
    obtain ⟨v, hv, hev⟩ := he
    rcases hmem with rfl | rfl | hmem
    exacts [(hzA v hv hev).elim, (hyA v hv hev).elim, hmem]
  obtain ⟨u, w, r, rfl, hwa, hu⟩ := exists_split_first (Q := fun v => ∃ a ∈ A, G.Adj v a)
    ⟨e, heR, he⟩
  have hQ : IsPathFrom G (z :: y :: (u ++ [w])) z w :=
    (IsPathFrom.of_append_cons (L := z :: y :: u) hP).1
  have hno : ∀ v ∈ z :: y :: (u ++ [w]), v ≠ w → VertexAnticomplete G v A := fun v hv hvw a ha => by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, hvw] at hv
    rcases hv with rfl | rfl | hv
    exacts [hzA a ha, hyA a ha, fun hva => hu v hv ⟨a, ha, hva⟩]
  obtain ⟨y', -, hz, hadj⟩ := hQ.exists_of_cons (by simp)
  have hyw : y ≠ w := by rintro rfl; exact absurd hQ.nodup (by simp)
  have hzw : ¬ G.Adj z w := fun hzw => hyw (((hadj y (by simp)).mp
    (hQ.isPathList.adj_succ (i := 0) (by simp))).trans ((hadj w (by simp)).mp hzw).symm)
  -- The vertex before `w` has no neighbour in `A`, so `w` is not in `A`.
  have hwA : w ∉ A := fun hw => by
    obtain ⟨v, hv, hwv⟩ := hQ.isPathList.connectedSet_setOf_mem.exists_adj (u := w) (w := z)
      (by simp) (by simp) fun hwz => hz (by simp [hwz])
    exact hno v hv hwv.ne' w hw hwv.symm
  refine ⟨u, w, hQ, hwA, hzw, hwa, fun v hv a ha hva => hu v hv ⟨a, ha, hva⟩, fun v hv =>
    hP.mem_interior_iff.mpr ⟨?_, fun hvz => hz (hvz ▸ hv), ?_⟩⟩
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv ⊢
    tauto
  · rintro rfl
    obtain ⟨a, ha, hva⟩ := he
    by_cases hvw : v = w
    exacts [hwA (hvw ▸ heA), hno v (List.mem_cons_of_mem _ hv) hvw a ha hva]

/-- In the setting of `exists_adj_second_tail_vertex`, suppose `y` has no neighbour in
`A_t ∪ {x_{t+1}}`. Let `w` be the first vertex of the tail with a neighbour in `A_t`. Then the part
of the tail up to `w` satisfies `IsTailSegment`. The vertex `w` is not the end of the tail, because
the end is in `A_t`. -/
private theorem exists_isTailSegment (hT : IsTail G C Y z (x 0) (x 1) (z :: y :: R))
    (hhub : IsHubForWheelSystem G z ({v | v ∈ C} \ {z, x 0, x 1}) x (t + 1) (Y ∪ {y}))
    (hy : VertexAnticomplete G y
      (wheelSystemA G z ({v | v ∈ C} \ {z, x 0, x 1}) x t ∪ {x (t + 1)})) :
    1 ≤ t ∧ ∃ u w, w ∈ interior (z :: y :: R) ∧
      IsTailSegment G Y (wheelSystemA G z ({v | v ∈ C} \ {z, x 0, x 1}) x t) (wheelSystemX x t) z y
        (x (t + 1)) u w := by
  have hws := hhub.isWheelSystem
  have hC := hT.isWheel.isHoleList
  have hframe := hT.isRimNeighbours.isFrame_rim hC (Nat.le_of_succ_le hT.isWheel.six_le_length)
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun ht => by
    subst ht
    obtain ⟨y', R', hTeq, -, hy1⟩ := hT.exists_second
    obtain ⟨rfl, -⟩ : y = y' ∧ R = R' := by simpa using hTeq
    exact hhub.not_vertexComplete_last (vertexComplete_union_singleton.mpr
      ⟨hT.vertexComplete _ (by simp), hy1.symm⟩)
  have hsub := hws.subset_wheelSystemA_of_one_le hframe ht
  set A := wheelSystemA G z ({v | v ∈ C} \ {z, x 0, x 1}) x t with hA
  have hAconn : ConnectedSet G A := connectedSet_wheelSystemA hframe.nonempty
  obtain ⟨a, ha, b, hb, hab⟩ := hT.exists_edge
  obtain ⟨e, he, hP⟩ := hT.exists_end
  have hzA : VertexAnticomplete G z A := fun v hv => wheelSystemA_no_nbr hv
  -- The end `e` of the tail is in `A`, so it has a neighbour in `A`.
  have heA : ∃ v ∈ A, G.Adj e v := by
    by_cases hea : e = a
    · exact ⟨b, hsub hb, hea ▸ hab.1⟩
    · exact hAconn.exists_adj (hsub he) (hsub ha) hea
  obtain ⟨u, w, hQ, hwA, hzw, hwa, hu, hint⟩ := exists_first_adj hP hzA
    (fun a ha => hy a (Or.inl ha)) (hsub he) heA
  have hcompl : G.IsCompleteBetween (wheelSystemX x t) (Y ∪ {y}) := by
    rintro v ⟨i, hi, rfl⟩ w hw
    exact hhub.vertexComplete_lt i (Nat.lt_succ_of_le hi) w hw
  refine ⟨ht, u, w, hint w (by simp),
    { anticonnected_left := hws.anticonnectedSet_wheelSystemX t (Nat.le_succ t)
      anticonnected_right := hT.isWheel.anticonnected
      isCompleteBetween := fun _ hv _ hw => hcompl hv (Or.inl hw)
      connectedSet := hAconn
      exists_edge := ⟨a, hsub ha, b, hsub hb, hab⟩
      not_vertexComplete := fun v hv => wheelSystemA_no_complete hv
      not_vertexComplete_next := hws.not_vertexComplete (t + 1) (Nat.le_add_left 1 t) le_rfl
      exists_adj := ?_
      vertexComplete_start := ?_
      not_adj_start := hzA
      vertexComplete_second := fun v hv => (hcompl hv (Or.inr rfl)).symm
      not_adj_second := hy
      isPathFrom := hQ
      not_vertexComplete_hub := fun v hv => (hT.interior_notMem v (hint v hv)).2
      vertexComplete_last := hws.vertexComplete_of_nbr_of_notMem hframe ht hzw hwA hwa
      exists_adj_last := hwa
      not_adj_of_mem := hu }⟩
  · rw [← wheelSystemX_succ]
    rintro v ⟨i, hi, rfl⟩
    exact hws.exists_nbr_wheelSystemA hframe hi ht hi
  · rw [← wheelSystemX_succ]
    exact vertexComplete_union.mpr ⟨hws.vertexComplete_z_wheelSystemX le_rfl,
      hT.vertexComplete z (by simp)⟩

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel with no kite, and let `z-y-⋯` be a tail for
the rim vertex `z`, whose rim neighbours are `x₀` and `x₁`. Let `A₀` be the rim without `z, x₀, x₁`,
and let `x` be a wheel system for the frame `(z, A₀)` with hub `Y ∪ {y}` and height `t + 1`. Then
`y` has a neighbour in `A_t ∪ {x_{t+1}}`. This is statement 22.4 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem exists_adj_second_tail_vertex [Finite V] (hG : InF8 G) (hopt : OptimalWheel G C Y)
    (hnokite : ¬ ∃ v, IsKite G C Y v) (hT : IsTail G C Y z (x 0) (x 1) (z :: y :: R))
    (hhub : IsHubForWheelSystem G z ({v | v ∈ C} \ {z, x 0, x 1}) x (t + 1) (Y ∪ {y})) :
    ∃ a ∈ wheelSystemA G z ({v | v ∈ C} \ {z, x 0, x 1}) x t ∪ {x (t + 1)}, G.Adj y a := by
  by_contra! hy
  obtain ⟨ht, u, w, hw, h⟩ := exists_isTailSegment hT hhub hy
  have hws := hhub.isWheelSystem
  have hC := hT.isWheel.isHoleList
  have hframe := hT.isRimNeighbours.isFrame_rim hC (Nat.le_of_succ_le hT.isWheel.six_le_length)
  have hsub := hws.subset_wheelSystemA_of_one_le hframe ht
  obtain ⟨a, ha, b, hb, hab⟩ := hT.exists_edge
  rcases h.adj_last_or_adj_next hG with hwA | ⟨hqY, hqA⟩
  · -- The vertex `w` has the four rim neighbours `x₀`, `x₁`, `a` and `b`.
    have hx := fun i (hi : i ≤ t) => h.vertexComplete_last (x i) (self_mem_wheelSystemX x hi)
    have hwC : w ∉ C := fun hwC => h.not_vertexComplete w (hsub ⟨hwC, by
      have := hT.ne_of_mem w (interior_subset hw)
      have := (h.start_ne_and_not_adj (v := w) (by simp)).1
      simp_all [Ne.symm]⟩) h.vertexComplete_last
    obtain ⟨hwY, hwY'⟩ := hT.interior_notMem w hw
    have hwa := hwA a (hsub ha) hab.2.1
    have hwb := hwA b (hsub hb) hab.2.2
    obtain ⟨p, q, r, -, -, -, hmem⟩ := exists_isRimNeighbours_of_opposite hG.toInF6 hopt hnokite
      ⟨hT.isWheel.oppositeWheelParity_of_edgeComplete hG.isBerge ha.1 hb.1 hab, hwC, hwY, hwY', hwa,
        hwb⟩
    refine false_of_four_distinct_in_three
      (hmem _ hT.isRimNeighbours.left_mem (hx 0 (Nat.zero_le t))).2
      (hmem _ hT.isRimNeighbours.right_mem (hx 1 ht)).2 (hmem a ha.1 hwa).2 (hmem b hb.1 hwb).2
      hT.isRimNeighbours.ne ?_ ?_ ?_ ?_ hab.1.ne
    all_goals rintro rfl
    exacts [ha.2 (by simp), hb.2 (by simp), ha.2 (by simp), hb.2 (by simp)]
  · -- The vertex `x_{t+1}` has the rim neighbours `a`, `b` and `z`, and `z` misses `a` and `b`.
    have hqC : x (t + 1) ∉ C := fun hqC => (hws.notMem_and_ne (t + 1) le_rfl).1 ⟨hqC, by
      simp [hws.ne_z (t + 1) le_rfl, hws.term_ne le_rfl (Nat.zero_le _) (Nat.succ_ne_zero t),
        hws.term_ne le_rfl hws.one_le (by omega : t + 1 ≠ 1)]⟩
    exact (adj_or_adj_of_edgeComplete hG.toInF6 hopt hnokite hqC
      (fun hq => hhub.term_notMem le_rfl (Or.inl hq)) hqY ha.1 hb.1 hab (hqA a (hsub ha) hab.2.1)
      (hqA b (hsub hb) hab.2.2) hT.isRimNeighbours.mem h.adj_start_next.symm
      (fun hza => ha.2 (Or.inl hza.symm)) fun hzb => hb.2 (Or.inl hzb.symm)).2.elim
      (hframe.not_adj a ha) (hframe.not_adj b hb)

end PaperLib.PerfectGraph
