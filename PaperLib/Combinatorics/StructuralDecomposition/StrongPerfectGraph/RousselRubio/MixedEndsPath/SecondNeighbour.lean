/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.AntipathLayout
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.AntipathOverConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.EvenPrefix
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.MissedVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.HoleAntiholeMeet
import Mathlib.Tactic.TypeStar

/-!
# A second neighbour of the first vertex of the antipath

Let `X`, `Y`, `P` be an optimal counterexample to statement 17.5, with the antipath
`x₁-⋯-xₛ-y₁-⋯-yₜ`, and let `W` be the set of the vertices of the antipath strictly between `x₁` and
the first vertex `y` not adjacent to `p₁`. Then `x₁` has a neighbour on the path other than `p₁`.

Suppose it has no other neighbour. The antipath from `x₁` through `W` and `y` to `p₁` is odd, and
the `W`-complete vertices of the path are its first two vertices. Let `p_d` be the first neighbour
of `y`. The hole `x₁-p₁-⋯-p_d-y-x₁` and the antihole `p₂-x₁-⋯-y-p₂` share three vertices, so
`W = {x₂}`. Then the paths `p₁-x₁`, `x₂-z` and `p₂-⋯-p_d-y` form a long prism, which a graph in
`F₆` does not contain.

## Main results

* `OptimalEvenEdgePath.exists_second_adj_first`: the second neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {X Y : Set V} {P : List V} {p₁ pₙ : V}
  {x₁ x₂ y : V} {l m r : List V}

namespace OptimalEvenEdgePath

/-- The antipath from `x₁` through `W` and `y`, followed by `p₁`, is an antipath from `x₁` to `p₁`.
-/
private theorem exists_antipath_first (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) :
    ∃ S, IsAntipathFrom G S x₁ p₁ ∧ (∀ v ∈ interior S, v ∈ x₂ :: (l ++ m) ∨ v = y) ∧
      pathLength S = (l ++ m).length + 3 := by
  obtain ⟨hS, hSint, hSlen⟩ := L.isAntipathFrom.concat_of_vertexComplete
    (X := {v | v ∈ x₂ :: (l ++ m)}) (fun v hv => by rwa [IsAntipathLayout.interior_eq] at hv)
    (h.vertexComplete_first x₁ L.first_mem)
    ((h.first_vertexComplete_before L).mono fun _ => List.mem_cons_of_mem _)
    (h.ne_of_mem h.first_mem (Or.inr L.missed_mem)) L.not_adj
  refine ⟨_, hS, hSint, ?_⟩
  rw [hSlen]
  simp only [pathLength, List.length_cons, List.length_append, List.length_nil]
  omega

/-- The hub `z` is adjacent to every vertex of `W` and to `y`. -/
private theorem hub_adj_between (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {v : V} (hv : v ∈ x₂ :: (l ++ m) ∨ v = y) :
    G.Adj z v :=
  h.hub_vertexComplete v
    (hv.elim (fun hv => L.subset_union hv) fun he => Or.inr (he ▸ L.missed_mem))

/-- If the vertex at position `j ≥ t` is `W`-complete, then every vertex of `W`, and also `y`, has a
neighbour on the path from position `t` on. For `y` this is `pₙ`. -/
private theorem exists_adj_drop (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {t j : ℕ} (htj : t ≤ j) (hj : j < P.length)
    (hc : VertexComplete G P[j] {v | v ∈ x₂ :: (l ++ m)}) {v : V}
    (hv : v ∈ x₂ :: (l ++ m) ∨ v = y) : ∃ a ∈ P.drop t, G.Adj v a := by
  rcases hv with hv | rfl
  · exact ⟨_, mem_drop_iff_exists_le_getElem.mpr ⟨j, hj, htj, rfl⟩, (hc v hv).symm⟩
  · exact ⟨pₙ, mem_drop_iff_exists_le_getElem.mpr ⟨P.length - 1, by omega, by omega,
      h.isPathFrom.getElem_last⟩, (h.vertexComplete_last v L.missed_mem).symm⟩

variable [Finite V]

/-- If `p₁` is the only neighbour of `x₁` on the path, then `W` has an odd number of vertices.
Otherwise the antipath from `x₁` to `p₁` would be even, and the rest of the path would show that it
has only one interior vertex. -/
private theorem even_length_between (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r)
    (honly : ∀ (k : ℕ) (hk : k < P.length), 0 < k → ¬ G.Adj x₁ P[k]) : Even (l ++ m).length := by
  by_contra hodd
  have hP := h.isPathFrom.isPathList
  have h3 := h.two_lt_length
  obtain ⟨S, hS, hSint, hSlen⟩ := h.exists_antipath_first L
  obtain ⟨i, hi, -, -, hc⟩ := h.exists_completeEdge_after L (k := 0) (by omega)
    (h.isPathFrom.getElem_zero.symm ▸ (h.vertexComplete_first x₁ L.first_mem).symm)
  obtain ⟨c, -, rfl, -⟩ := exists_middle_vertex_of_even_antipath h.inF7.toInF5
    (IsPathList.connectedSet_setOf_mem (hP.drop (by omega : 1 < P.length))) hS
    (X := {v | v ∈ interior S}) (fun _ hv => hv)
    (hSlen ▸ (Nat.not_even_iff_odd.mp hodd).add_odd (by decide : Odd 3))
    (h.hub_vertexComplete_left x₁ L.first_mem) (fun v hv => h.hub_adj_between L (hSint v hv))
    (h.hub_not_adj p₁ h.first_mem) (fun v hv => by
      obtain ⟨t, ht, h1t, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hv
      exact honly t ht h1t)
    (fun v hv => h.hub_not_adj v (List.mem_of_mem_drop hv))
    ⟨P[1], mem_drop_iff_exists_le_getElem.mpr ⟨1, by omega, le_rfl, rfl⟩,
      h.isPathFrom.getElem_zero ▸ hP.adj_succ (i := 0) (by omega)⟩
    fun v hv => h.exists_adj_drop L (by omega) hi hc (hSint v hv)
  simp only [pathLength, List.length_cons, List.length_nil] at hSlen
  omega

/-- If `p₁` is the only neighbour of `x₁` on the path, then the `W`-complete vertices of the path
are its first two vertices. A later one would give `x₁` or `p₁` a neighbour after the second vertex,
because the antipath from `x₁` to `p₁` is odd. -/
private theorem vertexComplete_between_iff (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r)
    (honly : ∀ (k : ℕ) (hk : k < P.length), 0 < k → ¬ G.Adj x₁ P[k]) {j : ℕ} (hj : j < P.length) :
    VertexComplete G P[j] {v | v ∈ x₂ :: (l ++ m)} ↔ j ≤ 1 := by
  have hP := h.isPathFrom.isPathList
  have h3 := h.two_lt_length
  have hx₁p₁ := (h.vertexComplete_first x₁ L.first_mem).symm
  have hle : ∀ (j : ℕ) (hj : j < P.length), VertexComplete G P[j] {v | v ∈ x₂ :: (l ++ m)} →
      j ≤ 1 := by
    intro j hj hc
    by_contra! hj2
    obtain ⟨S, hS, hSint, hSlen⟩ := h.exists_antipath_first L
    rcases exists_adj_end_of_odd_antipath h.inF7.isBerge
      (hP.drop h3).connectedSet_setOf_mem
      (fun hz => h.hub_notMem (List.mem_of_mem_drop hz))
      (fun v hv => h.hub_not_adj v (List.mem_of_mem_drop hv)) hS
      (hSlen ▸ (h.even_length_between L honly).add_odd (by decide : Odd 3)) hx₁p₁
      (fun v hv => h.exists_adj_drop L hj2 hj hc (hSint v hv))
      (fun v hv => h.hub_adj_between L (hSint v hv)) with
      ⟨v, hv, hadj⟩ | ⟨v, hv, hadj⟩ <;>
      obtain ⟨i, hi, h2i, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hv
    · exact honly i hi (by omega) hadj
    · rw [← h.isPathFrom.getElem_zero] at hadj
      exact hP.not_adj_of_gap _ hi (by omega) (by omega) hadj
  refine ⟨hle j hj, fun hj1 => ?_⟩
  obtain ⟨i, hi, -, hc, hc'⟩ := h.exists_completeEdge_after L (k := 0) (by omega)
    (h.isPathFrom.getElem_zero.symm ▸ hx₁p₁)
  obtain rfl : i = 0 := by
    have := hle _ hi hc'
    omega
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp hj1
  exacts [hc, hc']

/-- If `p₁` is the only neighbour of `x₁` on the path, then `x₂` is the only vertex of `W`. The hole
`x₁-p₁-⋯-p_d-y-x₁` and the antihole `p₂-x₁-⋯-y-p₂` share the vertices `x₁`, `y` and `p₂`, so the
antihole has length four. -/
private theorem between_eq_nil (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r)
    (honly : ∀ (k : ℕ) (hk : k < P.length), 0 < k → ¬ G.Adj x₁ P[k]) : l ++ m = [] := by
  have h3 := h.two_lt_length
  have hx₁y : G.Adj x₁ y := L.first_adj (by simp)
  have hne₁ : P[1] ≠ x₁ := h.ne_of_mem (List.getElem_mem _) (Or.inl L.first_mem)
  have hne₂ : P[1] ≠ y := h.ne_of_mem (List.getElem_mem _) (Or.inr L.missed_mem)
  obtain ⟨d, hd, hd2, hR⟩ := h.exists_path_to_missed L
  have hC : IsHoleList G (x₁ :: (P.take (d + 1) ++ [y])) := by
    refine hR.isHoleList_cons ?_ (h.vertexComplete_first x₁ L.first_mem).symm hx₁y
      (fun hx => ?_) fun v hv => ?_
    · simp only [pathLength, List.length_append, List.length_take, List.length_singleton]
      omega
    · exact (List.mem_append.mp hx).elim
        (fun hx => h.notMem (List.mem_of_mem_take hx) (Or.inl L.first_mem))
        fun hx => hx₁y.ne (List.mem_singleton.mp hx)
    · obtain ⟨hv, hv₁, hvy⟩ := hR.mem_interior_iff.mp hv
      obtain ⟨t, ht, -, rfl⟩ := mem_take_succ_iff_exists_getElem.mp
        ((List.mem_append.mp hv).resolve_right (hvy ∘ List.mem_singleton.mp))
      exact honly t ht (Nat.pos_of_ne_zero (mt (h.isPathFrom.getElem_eq_first_iff ht).mpr hv₁))
  have hD : IsAntiholeList G (P[1] :: x₁ :: (x₂ :: (l ++ m) ++ [y])) := by
    refine L.isAntipathFrom.isPathFrom.isHoleList_cons ?_
      ⟨hne₁, fun hadj => honly 1 _ one_pos hadj.symm⟩ ⟨hne₂, h.second_not_adj_missed L⟩ ?_ ?_
    · simp only [pathLength, List.length_cons, List.length_append]
      omega
    · rw [← List.cons_append]
      exact fun hx => (List.mem_append.mp hx).elim
        (fun hx => h.notMem (List.getElem_mem _) (L.before_subset hx))
        fun hx => hne₂ (List.mem_singleton.mp hx)
    · intro v hv hc
      rw [IsAntipathLayout.interior_eq] at hv
      exact hc.2 ((h.vertexComplete_between_iff L honly _).mpr le_rfl v hv)
  have := length_antihole_le_four_of_three_shared h.inF7.toInF6 hC
    (by simp only [List.length_cons, List.length_append, List.length_take]; omega) hD
    (a := x₁) (b := y) (c := P[1]) hx₁y.ne hne₁.symm hne₂.symm ⟨List.mem_cons_self, by simp⟩
    ⟨by simp, by simp⟩ ⟨List.mem_cons_of_mem _ (List.mem_append_left _
      (mem_take_succ_iff_exists_getElem.mpr ⟨1, by omega, by omega, rfl⟩)), List.mem_cons_self⟩
  refine List.length_eq_zero_iff.mp ?_
  simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
  omega

/-- In an optimal counterexample, the vertex `x₁` has a neighbour on the path other than `p₁`. Let
`W` be the set of the vertices of the antipath strictly between `x₁` and the first vertex `y` not
adjacent to `p₁`. If there were no such neighbour, then `W = {x₂}`, and the paths `p₁-x₁`, `x₂-z`
and `p₂-⋯-p_d-y` would form a long prism. This is step (5) in the proof of statement 17.5. -/
theorem exists_second_adj_first (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) :
    ∃ (k : ℕ) (hk : k < P.length), 0 < k ∧ G.Adj x₁ P[k] := by
  by_contra! honly
  have hP := h.isPathFrom.isPathList
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp (h.between_eq_nil L honly)
  have hx₂ : ∀ (t : ℕ) (ht : t < P.length), G.Adj x₂ P[t] ↔ t ≤ 1 := fun t ht => by
    rw [← h.vertexComplete_between_iff L honly ht, G.adj_comm]
    simp [VertexComplete]
  have hx₁p₁ := (h.vertexComplete_first x₁ L.first_mem).symm
  have hx₂p₁ := (h.vertexComplete_first x₂ L.second_mem).symm
  have hx₁y : G.Adj x₁ y := L.first_adj (by simp)
  have hx₂y : ¬ G.Adj x₂ y := (L.isAntipathList.isPathList.adj_succ (i := 1) (by simp)).2
  have hx₁x₂ := L.first_not_adj
  have hzx₁ := h.hub_vertexComplete_left x₁ L.first_mem
  have hzx₂ := h.hub_vertexComplete_left x₂ L.second_mem
  have hzy := h.hub_vertexComplete_right y L.missed_mem
  have hzp₁ := h.hub_not_adj p₁ h.first_mem
  have hp₁y : ¬ G.Adj p₁ y := L.not_adj
  have hy : ∀ (t : ℕ) (ht : t < P.length), P[t] ≠ y := fun t ht =>
    h.ne_of_mem (List.getElem_mem ht) (Or.inr L.missed_mem)
  obtain ⟨d, hd, hd2, hR⟩ := h.exists_path_to_missed L
  -- the third path of the prism
  have hR2 : 2 ≤ (P.take (d + 1) ++ [y]).length := by
    rw [List.length_append, List.length_take, List.length_singleton]
    omega
  have hR' := hR.tail hR2
  rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take] at hR'
  have hRmem : ∀ v ∈ (P.take (d + 1) ++ [y]).tail,
      v = y ∨ ∃ (t : ℕ) (ht : t < P.length), 1 ≤ t ∧ P[t] = v := fun v hv => by
    obtain ⟨hv, hv₁⟩ := hR.mem_tail_iff.mp hv
    refine (List.mem_append.mp hv).symm.imp List.mem_singleton.mp fun hv => ?_
    obtain ⟨t, ht, -, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hv
    exact ⟨t, ht, Nat.pos_of_ne_zero (mt (h.isPathFrom.getElem_eq_first_iff ht).mpr hv₁), rfl⟩
  refine h.inF7.not_isLongPrism ⟨_, _, _, isPrism_of_paths hx₁p₁.ne.symm hzx₂.ne.symm
    (hy 1 (by omega)) (isPathFrom_pair hx₁p₁.symm) (isPathFrom_pair hzx₂.symm) hR' ?_ ?_ ?_, 2, ?_⟩
  · simp only [JoinedAtEnds, List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) v (rfl | rfl)
    · simp [hx₂p₁.symm]
    · simp [mt G.adj_symm hzp₁, hzx₂.ne, hx₁p₁.ne.symm]
    · simp [hx₁x₂, hzx₂.ne.symm, hx₁p₁.ne]
    · simp [hzx₁.symm]
  · simp only [JoinedAtEnds, List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) v hv <;> rcases hRmem v hv with rfl | ⟨t, ht, h1t, rfl⟩
    · simp [hp₁y, (hy 1 _).symm, hx₁p₁.ne.symm]
    · rw [or_iff_left fun hc => hx₁p₁.ne hc.1.symm, and_iff_right rfl, hP.nodup.getElem_inj_iff]
      nth_rw 1 [← h.isPathFrom.getElem_zero]
      rw [hP.adj_iff (by omega) ht]
      omega
    · simp [hx₁y]
    · simp [honly t ht h1t, hx₁p₁.ne, hy t ht]
  · simp only [JoinedAtEnds, List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) v hv <;> rcases hRmem v hv with rfl | ⟨t, ht, h1t, rfl⟩
    · simp [hx₂y, (hy 1 _).symm, hzx₂.ne.symm]
    · rw [or_iff_left fun hc => hzx₂.ne hc.1.symm, and_iff_right rfl, hP.nodup.getElem_inj_iff,
        hx₂ t ht]
      omega
    · simp [hzy]
    · simp [h.hub_not_adj _ (List.getElem_mem ht), hzx₂.ne, hy t ht]
  · simp only [Matrix.cons_val]
    rw [pathLength, List.length_tail, List.length_append, List.length_take, List.length_singleton]
    omega

end OptimalEvenEdgePath

end PaperLib.PerfectGraph
