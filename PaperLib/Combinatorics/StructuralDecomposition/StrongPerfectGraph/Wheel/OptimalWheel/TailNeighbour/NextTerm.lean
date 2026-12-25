/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.TailSegment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.AntipathOverConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.CompleteEndsPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompletePair
import Mathlib.Tactic.TypeStar

/-!
# The next term of the wheel system

Let `z-y-u-w` be the first part of a tail, as in `IsTailSegment`, and let `q = x_{t+1}` be the next
term of the wheel system. Suppose `u` has an odd number of vertices, so `q` has a neighbour in `u`.
This file proves that `q` is not `Y`-complete, since the path from `z` through `u` and `A` to a
`Y`-complete vertex would give a pseudowheel. If some vertex of `u` is `X`-complete, then paths from
`q` to an `X`-complete vertex of `u` and to a `Y`-complete vertex of `A` are odd. Together they form
an even path, so both have length one, and then `q` is adjacent to every `Y`-complete vertex of `A`.

## Main results

* `IsTailSegment.not_vertexComplete_next_right`: `q` is not `Y`-complete
* `IsTailSegment.vertexComplete_head`: if `q` is adjacent to the first vertex of `u`, then this
  vertex is `X`-complete
* `IsTailSegment.adj_next_of_vertexComplete`: if some vertex of `u` is `X`-complete, then `q` is
  adjacent to every `Y`-complete vertex of `A`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

namespace IsTailSegment

variable {V : Type*} [Finite V] {G : SimpleGraph V} {Y A X : Set V} {z y q w : V} {u : List V}

/-- Let `G` be in the class `F₈`. If `u` has an odd number of vertices, then `q` is not
`Y`-complete. Suppose it is, and let `P` be the odd path from `w` to a `Y`-complete vertex of `A`.
Then the path `z-y-u-P` has `Y`-complete ends, and only `z` is complete to `X ∪ {q}`. So some vertex
of `X ∪ {q}` has no neighbour on `y-u`. This is impossible, because `y` is `X`-complete and `q` has
a neighbour in `u`. -/
theorem not_vertexComplete_next_right (h : IsTailSegment G Y A X z y q u w) (hG : InF8 G)
    (hu : Odd u.length) : ¬ VertexComplete G q Y := by
  intro hqY
  obtain ⟨v₀, hv₀, hqv₀⟩ := h.exists_adj_next hG hu
  obtain ⟨p, hpA, hpY, P, hP, hPodd, hPA, hPY⟩ := h.exists_path_last hG
  have hQ := h.isPathFrom_append hP hPA
  have hPlen := hP.isPathList.length_eq_pathLength_add_one
  have hPpos := hPodd.pos
  have hupos := hu.pos
  have hcompl : G.IsCompleteBetween Y (X ∪ {q}) := by
    rintro v hv v' (hv' | rfl)
    exacts [(h.isCompleteBetween hv' hv).symm, (hqY v hv).symm]
  have hmem : ∀ v ∈ z :: y :: (u ++ P), v = z ∨ v = y ∨ v ∈ u ∨ v ∈ P := by simp
  -- Only `y` is adjacent to `z`, which is complete to `X ∪ {q} ∪ Y`. So the path misses this set.
  have hzQ : ∀ v ∈ z :: y :: (u ++ P), G.Adj z v → v = y := fun v hv hzv =>
    hQ.eq_of_adj_head hv hzv (by simp) h.adj_start_second
  have hends : IsCompleteEndsPath G Y (X ∪ {q}) (z :: y :: (u ++ P)) z p :=
    { disjoint := Set.disjoint_left.mpr fun v hv hv' => G.irrefl (hcompl hv hv')
      left_nonempty := Set.ne_empty_iff_nonempty.mp fun hY =>
        h.not_vertexComplete_hub y (by simp) (by simp [hY, VertexComplete])
      right_nonempty := ⟨q, Or.inr rfl⟩
      left_anticonnected := h.anticonnected_right
      right_anticonnected :=
        h.anticonnected_left.union_singleton h.not_vertexComplete_next
      isCompleteBetween := hcompl
      isPathFrom := hQ
      five_le_length := by simp only [List.length_cons, List.length_append]; omega
      notMem := fun v hv => by
        refine ⟨fun hvY => ?_, fun hvX => ?_⟩
        · obtain rfl := hzQ v hv (h.vertexComplete_start v (Or.inr hvY))
          exact h.not_adj_second q (Or.inr rfl) (hqY v hvY).symm
        · obtain rfl := hzQ v hv (h.vertexComplete_start v (Or.inl hvX))
          exact hvX.elim (fun hvX => G.irrefl (h.vertexComplete_second v hvX)) h.second_ne_next
      vertexComplete_left_iff := fun v hv => by
        refine ⟨fun hvY => ?_, ?_⟩
        · rcases hmem v hv with hv | rfl | hv | hv
          · exact Or.inl hv
          · exact (h.not_vertexComplete_hub v (by simp) hvY).elim
          · exact (h.not_vertexComplete_hub v (by simp [hv]) hvY).elim
          · exact Or.inr ((hPY v hv).mp hvY)
        · rintro (rfl | rfl)
          exacts [h.vertexComplete_start_right, hpY] }
  obtain ⟨v, hv, hno⟩ := hends.exists_not_adj_tail hG
    (h.vertexComplete_start.mono Set.subset_union_left)
    (fun hy => h.not_adj_second q (Or.inr rfl) (hy q (Or.inr rfl)))
    fun hp => h.not_vertexComplete p hpA (hp.mono Set.subset_union_left)
  rcases hv with hv | rfl
  · exact hno y (by simp) (fun he => h.notMem_of_vertexComplete h.vertexComplete_second (he ▸ hpA))
      (h.vertexComplete_second v hv).symm
  · exact hno v₀ (by simp [hv₀]) (fun he => h.notMem_of_mem hv₀ (he ▸ hpA)) hqv₀

/-- Let `W` and `W'` be anticonnected sets that are complete to each other, where `z` is
`W`-complete and `y` is complete to `W` or to `W'`. Let `R` be a path of positive even length from
`q` to a `W`-complete vertex `r`. Suppose no other vertex of `R` is complete to `W` or `W'`, and no
vertex of `R` other than `q` is equal or adjacent to `z`. Then the odd path `z-R` has length three,
and `y` is adjacent to one of its internal vertices. -/
private theorem pathLength_eq_two_of_even (h : IsTailSegment G Y A X z y q u w) (hG : InF8 G)
    {W W' : Set V} (hW : AnticonnectedSet G W) (hW' : AnticonnectedSet G W')
    (hWW' : G.IsCompleteBetween W W') (hzW : VertexComplete G z W)
    (hy : VertexComplete G y W ∨ VertexComplete G y W') {R : List V} {r : V}
    (hR : IsPathFrom G R q r) (hpos : 0 < pathLength R) (heven : ¬ Odd (pathLength R))
    (hrW : VertexComplete G r W) (hzR : ∀ v ∈ R, v ≠ q → z ≠ v ∧ ¬ G.Adj z v)
    (hRW : ∀ v ∈ R, v ≠ r → ¬ VertexComplete G v W ∧ ¬ VertexComplete G v W') :
    pathLength R = 2 ∧ ∃ v ∈ R, v ≠ r ∧ G.Adj y v := by
  have hzR' := h.isPathFrom_start_cons hR hzR
  have hlen : pathLength (z :: R) = pathLength R + 1 := by
    rw [pathLength_cons, hR.isPathList.length_eq_pathLength_add_one]
  have hint : ∀ v ∈ interior (z :: R), v ∈ R ∧ v ≠ r := fun v hv => by
    obtain ⟨hv, hvz, hvr⟩ := hzR'.mem_interior_iff.mp hv
    exact ⟨(List.mem_cons.mp hv).resolve_left hvz, hvr⟩
  obtain ⟨h3, hadj⟩ := length_three_of_odd_path_of_complete_pair hG.toInF5 hW hW' hWW' hzR'
    (hlen ▸ (Nat.not_odd_iff_even.mp heven).add_one) (by omega) hzW hrW
    fun v hv => hRW v (hint v hv).1 (hint v hv).2
  obtain ⟨v, hv, hyv⟩ := hadj y hy
  exact ⟨by omega, v, (hint v hv).1, (hint v hv).2, hyv⟩

/-- There is a path `R` of odd length from `q` to a `Y`-complete vertex `r` of `A`. The other
vertices of `R` are in `A`, and none of them is `Y`-complete. If `R` had even length, then `z-R`
would be an odd path with `Y`-complete ends, and the `X`-complete vertex `y` would be adjacent to
one of its internal vertices. -/
private theorem exists_path_next (h : IsTailSegment G Y A X z y q u w) (hG : InF8 G)
    (hu : Odd u.length) :
    ∃ r ∈ A, VertexComplete G r Y ∧ ∃ R, IsPathFrom G R q r ∧ Odd (pathLength R) ∧
      (∀ v ∈ R, v ≠ q → v ∈ A) ∧ ∀ v ∈ R, VertexComplete G v Y ↔ v = r := by
  have hqY := h.not_vertexComplete_next_right hG hu
  obtain ⟨a, ha, b, -, hab⟩ := h.exists_edge
  obtain ⟨r, ⟨hrA, hrY⟩, R, hR, hRpos, hRA, hRY⟩ := h.connectedSet.exists_path_to_first_target
    (B := {v | VertexComplete G v Y}) (h.exists_adj q (Or.inr rfl)) ⟨a, ha, hab.2.1⟩
    hqY
  refine ⟨r, hrA, hrY, R, hR, by_contra fun heven => ?_, hRA, hRY⟩
  obtain ⟨-, v, hv, -, hyv⟩ := h.pathLength_eq_two_of_even hG h.anticonnected_right
    h.anticonnected_left (fun _ hv _ hv' => (h.isCompleteBetween hv' hv).symm)
    h.vertexComplete_start_right (Or.inr h.vertexComplete_second) hR hRpos heven hrY
    (fun v hv hvq => ⟨fun hzv => h.notMem_of_vertexComplete h.vertexComplete_start_left
      (hzv ▸ hRA v hv hvq), h.not_adj_start v (hRA v hv hvq)⟩) fun v hv hvr =>
      ⟨fun hvY => hvr ((hRY v hv).mp hvY), fun hvX => by
        by_cases hvq : v = q
        exacts [h.not_vertexComplete_next (hvq ▸ hvX), h.not_vertexComplete v (hRA v hv hvq) hvX]⟩
  exact h.not_adj_second v (or_iff_not_imp_right.mpr (hRA v hv)) hyv

/-- Let `G` be in the class `F₈`. If `q` is adjacent to the first vertex `u₁` of `u`, then `u₁` is
`X`-complete. Otherwise there is an antipath `L` from `u₁` to `q` with interior in `X`. The antipath
`z-y-L` has length at least four, and its ends have no neighbour in the connected set of `A` and the
vertices after `u₁`, so it is even. Then the antipath `y-L` is odd. Its ends have no neighbour in
`A`, so `z` misses one of its internal vertices, which is impossible. -/
theorem vertexComplete_head {u₁ : V} (h : IsTailSegment G Y A X z y q (u₁ :: u) w) (hG : InF8 G)
    (hq : G.Adj q u₁) : VertexComplete G u₁ X := by
  by_contra hu₁
  obtain ⟨L, hL, hLX⟩ :=
    h.anticonnected_left.exists_antipath_interior_in hu₁ h.not_vertexComplete_next
  have hLlen := hL.three_le_length_of_adj hq.symm
  have hyu₁ : G.Adj y u₁ := (h.adj_second_iff (by simp)).mpr rfl
  obtain ⟨hK, hKX, hKlen⟩ := hL.concat_of_vertexComplete hLX hyu₁
    h.vertexComplete_second h.second_ne_next (h.not_adj_second q (Or.inr rfl))
  have hzu₁ := h.start_ne_and_not_adj (v := u₁) (by simp)
  obtain ⟨hM, hMX, hMlen⟩ := hK.reverse.concat_of_vertexComplete (X := X ∪ {q}) (fun v hv => hKX v
    (mem_interior_reverse.mp hv)) h.adj_start_second (h.vertexComplete_start.mono
    Set.subset_union_left) hzu₁.1 hzu₁.2
  have hP : IsPathFrom G (u₁ :: (u ++ [w])) u₁ w := by
    simpa using h.isPathFrom_second.tail (by simp)
  have hu₁P : u₁ ∉ u ++ [w] := (List.nodup_cons.mp hP.nodup).1
  -- The set `B` of `A` and the vertices after `u₁` is connected and misses `z` and `y`.
  have hB : ConnectedSet G (A ∪ {v | v ∈ u ++ [w]}) := by
    obtain ⟨a, ha, hwa⟩ := h.exists_adj_last
    refine h.connectedSet.union (IsPathList.connectedSet_setOf_mem
      (hP.isPathList.tail (by simp))) (Or.inr ⟨a, ha, w, by simp, hwa.symm⟩)
  have hyB : ∀ v ∈ A ∪ {v | v ∈ u ++ [w]}, ¬ G.Adj y v := by
    rintro v (hv | hv) hyv
    · exact h.not_adj_second v (Or.inl hv) hyv
    · exact hu₁P ((h.adj_second_iff (List.mem_cons_of_mem _ hv)).mp hyv ▸ hv)
  have hzB : ∀ v ∈ A ∪ {v | v ∈ u ++ [w]}, ¬ G.Adj z v := by
    rintro v (hv | hv)
    exacts [h.not_adj_start v hv, (h.start_ne_and_not_adj (List.mem_cons_of_mem _ hv)).2]
  have hMeven : ¬ Odd (pathLength ((L ++ [y]).reverse ++ [z])) := fun hodd => by
    have h3 := antipath_length_three_of_odd hG.toInF5 hB hM hodd h.adj_start_second.symm hyB hzB
      fun v hv => ?_
    · rw [hMlen, pathLength_reverse, hKlen] at h3
      simp only [pathLength] at h3
      omega
    · rcases hMX v hv with hv | rfl
      · obtain ⟨a, ha, hva⟩ := h.exists_adj v hv
        exact ⟨a, Or.inl ha, hva⟩
      · obtain ⟨v', hv', hadj⟩ := hP.isPathList.connectedSet_setOf_mem.exists_adj (u := v) (w := w)
          (by simp) (by simp) (fun he => hu₁P (by simp [he]))
        exact ⟨v', Or.inr ((List.mem_cons.mp hv').resolve_left hadj.ne'), hadj⟩
  rw [hMlen, pathLength_reverse, Nat.odd_add_one, not_not] at hMeven
  rcases exists_adj_end_of_odd_antipath hG.isBerge h.connectedSet
    (h.notMem_of_vertexComplete h.vertexComplete_start_left) h.not_adj_start hK hMeven hyu₁.symm
    (fun v hv => h.exists_adj v (hKX v hv))
    (fun v hv => h.vertexComplete_start v (Or.inl (hKX v hv)))
    with ⟨a, ha, hadj⟩ | ⟨a, ha, hadj⟩
  exacts [h.not_adj_of_mem u₁ (by simp) a ha hadj, h.not_adj_second a (Or.inl ha) hadj]

/-- Suppose `u` has an odd number of vertices and some vertex of `u` is `X`-complete. Then there is
a path `S` of odd length from `q` to an `X`-complete vertex `s` of `u`. The other vertices of `S`
are in `u`, and none of them is `X`-complete. If `S` had even length, then it would be `q-v-s` for
the first vertex `v` of `u`, and `v` would be `X`-complete. -/
private theorem exists_path_middle (h : IsTailSegment G Y A X z y q u w) (hG : InF8 G)
    (hu : Odd u.length) (hX : ∃ v ∈ u, VertexComplete G v X) :
    ∃ s ∈ u, VertexComplete G s X ∧ ∃ S, IsPathFrom G S q s ∧ Odd (pathLength S) ∧
      (∀ v ∈ S, v ≠ q → v ∈ u) ∧ ∀ v ∈ S, VertexComplete G v X ↔ v = s := by
  obtain ⟨u₁, u', rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hu.pos)
  obtain ⟨s, ⟨hsu, hsX⟩, S, hS, hSpos, hSu, hSX⟩ := ConnectedSet.exists_path_to_first_target
    (B := {v | VertexComplete G v X}) (h.connectedSet_middle (by simp))
    (h.exists_adj_next hG hu) hX h.not_vertexComplete_next
  refine ⟨s, hsu, hsX, S, hS, by_contra fun heven => ?_, hSu, hSX⟩
  obtain ⟨h2, v, hv, hvs, hyv⟩ := h.pathLength_eq_two_of_even hG h.anticonnected_left
    h.anticonnected_right h.isCompleteBetween h.vertexComplete_start_left
    (Or.inl h.vertexComplete_second) hS hSpos heven hsX
    (fun v hv hvq => h.start_ne_and_not_adj (List.mem_append_left _ (hSu v hv hvq))) fun v hv hvs =>
      ⟨fun hvX => hvs ((hSX v hv).mp hvX), fun hvY => by
        by_cases hvq : v = q
        · exact h.not_vertexComplete_next_right hG hu (hvq ▸ hvY)
        · exact h.not_vertexComplete_hub v
            (List.mem_cons_of_mem _ (List.mem_append_left _ (hSu v hv hvq))) hvY⟩
  have hvq : v ≠ q := fun he => h.not_adj_second v (Or.inr he) hyv
  obtain ⟨d, rfl, hqd, -⟩ := hS.exists_eq_triple_of_length_two h2
  obtain rfl : v = d := by simpa [hvq, hvs] using hv
  obtain rfl := (h.adj_second_iff (List.mem_append_left _ (hSu v hv hvq))).mp hyv
  exact hvs ((hSX v hv).mp (h.vertexComplete_head hG hqd))

/-- Let `G` be in the class `F₈`. Suppose `u` has an odd number of vertices and some vertex of `u`
is `X`-complete. Then `q` is adjacent to every `Y`-complete vertex of `A`. -/
theorem adj_next_of_vertexComplete (h : IsTailSegment G Y A X z y q u w) (hG : InF8 G)
    (hu : Odd u.length) (hX : ∃ v ∈ u, VertexComplete G v X) :
    ∀ a ∈ A, VertexComplete G a Y → G.Adj q a := by
  have hqY := h.not_vertexComplete_next_right hG hu
  obtain ⟨s, hsu, hsX, S, hS, hSodd, hSu, hSX⟩ := h.exists_path_middle hG hu hX
  obtain ⟨r, hrA, hrY, R, hR, hRodd, hRA, hRY⟩ := h.exists_path_next hG hu
  -- The path `s-⋯-q-⋯-r` is even, so it is `s-q-r`.
  have hW : IsPathFrom G (S.reverse ++ R.tail) s r := by
    refine hS.reverse.append_tail hR (fun v hv hvR => by_contra fun hvq =>
      h.notMem_of_mem (hSu v (List.mem_reverse.mp hv) hvq) (hRA v hvR hvq))
      fun v hv hvq v' hv' hvq' => h.not_adj_of_mem v (hSu v (List.mem_reverse.mp hv) hvq) v'
        (hRA v' hv' hvq')
  have hWmem : ∀ v ∈ S.reverse ++ R.tail, v ∈ S ∨ v ∈ R := fun v hv =>
    (List.mem_append.mp hv).imp List.mem_reverse.mp List.mem_of_mem_tail
  have hWlen : pathLength (S.reverse ++ R.tail) = pathLength S + pathLength R := by
    have := hS.isPathList.length_eq_pathLength_add_one
    have := hR.isPathList.length_eq_pathLength_add_one
    simp only [pathLength, List.length_append, List.length_reverse, List.length_tail] at *
    omega
  have hWX : ∀ v ∈ S.reverse ++ R.tail, VertexComplete G v X ↔ v = s := fun v hv => by
    refine ⟨fun hvX => ?_, fun he => he ▸ hsX⟩
    rcases hWmem v hv with hv | hv
    · exact (hSX v hv).mp hvX
    by_cases hvq : v = q
    exacts [(h.not_vertexComplete_next (hvq ▸ hvX)).elim,
      (h.not_vertexComplete v (hRA v hv hvq) hvX).elim]
  have hWY : ∀ v ∈ S.reverse ++ R.tail, VertexComplete G v Y ↔ v = r := fun v hv => by
    refine ⟨fun hvY => ?_, fun he => he ▸ hrY⟩
    rcases hWmem v hv with hv | hv
    · by_cases hvq : v = q
      exacts [(hqY (hvq ▸ hvY)).elim, (h.not_vertexComplete_hub v
        (List.mem_cons_of_mem _ (List.mem_append_left _ (hSu v hv hvq))) hvY).elim]
    · exact (hRY v hv).mp hvY
  obtain ⟨h2, c, hc, Q, L, ⟨hQ, hQX⟩, ⟨hL, hLY⟩, hxor⟩ := length_two_and_antipaths_of_even_path
    hG.toInF5 h.anticonnected_left h.anticonnected_right h.isCompleteBetween hW
    (hWlen ▸ hSodd.add_odd hRodd) (hWlen ▸ Nat.add_pos_left hSodd.pos _) hWX hWY
  have hSpos := hSodd.pos
  have hRpos := hRodd.pos
  obtain rfl := hS.eq_pair_of_length_one (by omega)
  obtain rfl := hR.eq_pair_of_length_one (by omega)
  obtain rfl : q = c := by simpa using hc
  have hqs := hS.adj_ends_iff.mpr rfl
  have hqr := hR.adj_ends_iff.mpr rfl
  -- The antipath through `X` from `q` to `r` is even, since `y` misses both ends. So the antipath
  -- through `Y` from `s` to `q` is odd, and every `Y`-complete vertex is adjacent to `s` or `q`.
  have hQeven := even_pathLength_of_witness hG.isBerge hqr h.vertexComplete_second
    (h.not_adj_second q (Or.inr rfl)) (h.not_adj_second r (Or.inl hrA)) hQ hQX
  have hLodd := (hxor.resolve_left fun hx => Nat.not_even_iff_odd.mpr hx.1 hQeven).1
  exact fun a ha haY => by_contra fun hqa => Nat.not_even_iff_odd.mpr hLodd
    (even_pathLength_of_witness hG.isBerge hqs.symm haY
      (fun has => h.not_adj_of_mem s hsu a ha has.symm)
      (fun haq => hqa haq.symm) hL hLY)

end IsTailSegment

end PaperLib.PerfectGraph
