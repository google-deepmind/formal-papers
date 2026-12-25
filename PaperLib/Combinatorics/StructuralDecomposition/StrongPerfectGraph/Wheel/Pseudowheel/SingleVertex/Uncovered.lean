/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompleteRange
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CoveringSubpath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompletePair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Shortcut
import Mathlib.Tactic.TypeStar

/-!
# A vertex without a covering subpath

Let `(X, Y, P)` be an optimal pseudowheel in the class `F₇`, where `P` runs from `p₁` to `pₙ`. Let
`v` be a vertex outside it that is not `Y`-complete, and suppose that the neighbours of `v` on `P`
do not have a covering subpath. The next files show that there is no such vertex. This file collects
the hypotheses and proves the first step.

Let the `Y`-complete vertices of `P` other than `p₁` be between the positions `i` and `j`. The first
step is that `v` has a neighbour strictly between them. Suppose it does not. If `v` has neighbours
on both sides, then it closes a hole that contains all `Y`-complete edges of `P`, which is
impossible. So all neighbours are up to position `i`, and then `v` is `X`-complete. Let `k` be the
position of the last neighbour. The path from `v` through position `k` to `pₙ` has `X`-complete
ends, so it is even. The path from `v` through position `k` to position `i` is odd, since one of its
ends is the only `X`-complete vertex and the other one the only `Y`-complete vertex. The two lengths
differ by a number with the wrong parity.

It follows that some path `Q` runs from `v` to a `Y`-complete vertex `q`, where all vertices except
`v` are strictly between the positions `i` and `j`, and no vertex except `q` is `Y`-complete.

## Main definitions

* `IsUncoveredVertex`: a vertex without a covering subpath
* `IsPathToComplete`: the path `Q`

## Main results

* `IsUncoveredVertex.exists_adj_between`: the neighbour of `v`
* `IsUncoveredVertex.exists_isPathToComplete`: the path `Q` exists
* `IsUncoveredVertex.isPathFrom_take_append_of_isPathToComplete`: the path that leaves `P` at the
  first neighbour of `v` and follows `Q`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {P Q : List V} {p₁ pₙ v q : V} {i j a : ℕ}

/-- The graph `G` is in `F₇` and `(X, Y, P)` is an optimal pseudowheel whose range of complete
positions is from `i` to `j`. The vertex `v` is not in `X`, `Y` or `P`, is not `Y`-complete, and has
no covering subpath. The structure collects the hypotheses of the proof that there is no such
vertex. -/
structure IsUncoveredVertex (G : SimpleGraph V) (X Y : Set V) (P : List V) (p₁ pₙ v : V)
    (i j : ℕ) : Prop extends OptimalPseudowheel G X Y P p₁ pₙ, IsCompleteRange G Y P i j where
  /-- The graph is in `F₇`. -/
  inF7 : InF7 G
  /-- The vertex `v` is not in `X`. -/
  vertex_notMem_left : v ∉ X
  /-- The vertex `v` is not in `Y`. -/
  vertex_notMem_right : v ∉ Y
  /-- The vertex `v` is not on `P`. -/
  vertex_notMem_path : v ∉ P
  /-- The vertex `v` is not `Y`-complete. -/
  not_vertexComplete : ¬ VertexComplete G v Y
  /-- The vertex `v` has no covering subpath. -/
  not_hasCoveringSubpath : ¬ HasCoveringSubpath G X Y P {v}

/-- The list `Q` is a path from `v` to `q`, where `q` is its only `Y`-complete vertex and all
vertices except `v` are vertices of `P` strictly between the positions `i` and `j`. The structure
collects what the proof that there is no uncovered vertex uses about `Q`. -/
structure IsPathToComplete (G : SimpleGraph V) (Y : Set V) (P : List V) (i j : ℕ) (Q : List V)
    (v q : V) : Prop where
  /-- The list is a path from `v` to `q`. -/
  isPathFrom : IsPathFrom G Q v q
  /-- The only `Y`-complete vertex is `q`. -/
  vertexComplete_iff : ∀ u ∈ Q, VertexComplete G u Y ↔ u = q
  /-- The other vertices are strictly between positions `i` and `j` of `P`. -/
  exists_getElem : ∀ u ∈ Q, u ≠ v → ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ P[t] = u

namespace IsUncoveredVertex

/-- The vertex `v` has a neighbour before some `Y`-complete vertex of `P`. It also has a neighbour
after that vertex, or `v` is `X`-complete and has a neighbour other than `p₁`. -/
theorem exists_adj (h : IsUncoveredVertex G X Y P p₁ pₙ v i j) :
    ∃ m ∈ positions P (G.Adj v), ∃ s ∈ positions P (VertexComplete G · Y), m < s ∧
      ((∃ k ∈ positions P (G.Adj v), s < k) ∨
        VertexComplete G v X ∧ ∃ k ∈ positions P (G.Adj v), 0 < k) := by
  simpa only [Set.mem_singleton_iff, exists_eq_left] using
    exists_adj_of_not_hasCoveringSubpath h.not_hasCoveringSubpath h.isPathList.ne_nil

/-- Suppose `v` has no neighbour strictly between the positions `i` and `j`, and it has a neighbour
up to position `i`. Then all its neighbours are up to position `i`. Otherwise `v` closes a hole
through the whole range. -/
private theorem le_of_not_adj_between [Finite V] (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hno : ∀ t ∈ positions P (G.Adj v), t ≤ i ∨ j ≤ t) {m : ℕ} (hm : m ∈ positions P (G.Adj v))
    (hmi : m ≤ i) : ∀ t ∈ positions P (G.Adj v), t ≤ i := by
  intro k hk
  by_contra hki
  -- Take the last neighbour up to position `i` and the first one from position `j` on.
  obtain ⟨b, ⟨hb, hbi⟩, hbmax⟩ : ∃ b, IsGreatest (positions P (G.Adj v) ∩ Set.Iic i) b :=
    (bddAbove_Iic.mono Set.inter_subset_right).exists_isGreatest_of_nonempty ⟨m, hm, hmi⟩
  obtain ⟨a, ⟨ha, hja⟩, hamin⟩ : ∃ a, IsLeast (positions P (G.Adj v) ∩ Set.Ici j) a :=
    ⟨_, isLeast_csInf ⟨k, hk, (hno k hk).resolve_left hki⟩⟩
  refine h.false_of_path_around h.inF7 h.toIsCompleteRange hbi hja ha.fst
    (isPathFrom_singleton G v) (fun u hu => List.mem_singleton.mp hu ▸ h.vertex_notMem_path)
    (fun u hu => List.mem_singleton.mp hu ▸ h.not_vertexComplete) fun u hu t ht hbt hta => ?_
  obtain rfl := List.mem_singleton.mp hu
  simp only [true_and]
  refine ⟨fun hadj => (hno t ⟨ht, hadj⟩).imp
    (fun hti => le_antisymm (hbmax ⟨⟨ht, hadj⟩, hti⟩) hbt)
    fun hjt => le_antisymm hta (hamin ⟨⟨ht, hadj⟩, hjt⟩), ?_⟩
  rintro (rfl | rfl)
  exacts [hb.snd, ha.snd]

/-- Suppose `v` is `X`-complete and its last neighbour is at position `k > 0`. Then `i < k`.
Otherwise the path from `v` through position `k` to `pₙ` is even and the path from `v` through
position `k` to position `i` is odd, but the numbers `i` and `n - 1` are even. -/
private theorem lt_of_vertexComplete_left [Finite V] (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hvX : VertexComplete G v X) {k : ℕ} (hk : IsGreatest (positions P (G.Adj v)) k)
    (hk0 : 0 < k) : i < k := by
  by_contra! hki
  have hP := h.isPathList
  have hn := h.succ_lt_length
  have hij := h.add_three_le
  have hne : ∀ (t : ℕ) (ht : t < P.length), P[t] ≠ v := fun t ht =>
    ne_of_mem_of_not_mem (List.getElem_mem ht) h.vertex_notMem_path
  -- the path from `v` through position `k` to `pₙ` is even, because both ends are `X`-complete
  have hpath : IsPathFrom G (v :: P.drop k) v pₙ :=
    h.isPathFrom.append_drop_of_isGreatest h.vertex_notMem_path hk
      (isPathFrom_singleton G v) fun _ hu => Or.inl (List.mem_singleton.mp hu)
  have heven := even_pathLength_of_complete_ends h.inF7.toInF5 hpath
    (by simp only [pathLength, List.length_cons, List.length_drop]; omega) h.left_anticonnected
    (hpath.not_vertexComplete_interior_of_only_ends fun u hu huX =>
      (List.mem_cons.mp hu).imp_right fun hu =>
        (h.vertexComplete_left_iff_of_mem_drop hk0 hu).mp huX) hvX h.vertexComplete_left_last
  -- the path from `v` through position `k` to position `i`
  have hpath' : IsPathFrom G (v :: (P.drop k).take (i - k + 1)) v P[i] := by
    have hlen : i - k + 1 < (v :: P.drop k).length := by
      rw [List.length_cons, List.length_drop]
      omega
    have hlast : (v :: P.drop k)[i - k + 1] = P[i] := by
      rw [List.getElem_cons_succ, List.getElem_drop]
      exact getElem_congr_idx (Nat.add_sub_cancel' hki)
    exact hlast ▸ hpath.take_succ hlen
  have hmem : ∀ u ∈ v :: (P.drop k).take (i - k + 1), u = v ∨
      ∃ (t : ℕ) (ht : t < P.length), k ≤ t ∧ t ≤ i ∧ P[t] = u := fun u hu =>
    (List.mem_cons.mp hu).imp_right (mem_slice_iff P hki (by omega)).mp
  -- its ends are its only `X`-complete and its only `Y`-complete vertex, so its length is odd
  have hodd := odd_pathLength_of_complete_pair h.inF7.isBerge h.left_anticonnected
    h.right_anticonnected h.isCompleteBetween hpath' (hne i (by omega)).symm (fun u hu => by
      rcases hmem u hu with rfl | ⟨t, ht, h1, h2, rfl⟩
      · exact iff_of_true hvX rfl
      · refine iff_of_false ((h.vertexComplete_left_getElem_iff ht).not.mpr ?_) (hne t ht)
        omega) (fun u hu => by
      rcases hmem u hu with rfl | ⟨t, ht, h1, h2, rfl⟩
      · exact iff_of_false h.not_vertexComplete (hne i (by omega)).symm
      · rw [hP.nodup.getElem_inj_iff]
        refine ⟨fun hY => ?_, fun he => ?_⟩
        · have := h.eq_zero_or_mem t ⟨ht, hY⟩
          omega
        · subst he
          exact h.vertexComplete_left) h.vertexComplete_left_last (fun u hu hne' => by
      obtain ⟨t, ht, h1, h2, rfl⟩ := (hmem u hu).resolve_left hne'
      rw [h.isPathFrom.adj_last_iff ht]
      omega) h.vertexComplete_right fun u hu _ hadj => by
      rcases hmem u hu with rfl | ⟨t, ht, h1, h2, rfl⟩
      · have := hk.2 ⟨_, hadj.symm⟩
        omega
      · exact hP.not_adj_of_gap (by omega) ht (by omega) (by omega) hadj
  -- the numbers `n - 1` and `i` are even, so the two parities contradict each other
  have hPeven := h.even_pathLength h.inF7.toInF5
  have hieven := h.even_left
  simp only [pathLength, List.length_cons, List.length_drop, length_slice P hki (by omega),
    Nat.even_iff, Nat.odd_iff] at heven hodd hPeven hieven
  omega

/-- The vertex `v` has a neighbour on `P` strictly between the positions `i` and `j`. -/
theorem exists_adj_between [Finite V] (h : IsUncoveredVertex G X Y P p₁ pₙ v i j) :
    ∃ t ∈ positions P (G.Adj v), i < t ∧ t < j := by
  by_contra! hno
  have hi2 := h.two_le
  have hij := h.add_three_le
  obtain ⟨m, hm, s, hs, hms, hcase⟩ := h.exists_adj
  have hsr := h.eq_zero_or_mem s hs
  have hle := h.le_of_not_adj_between (fun t ht => (le_or_gt t i).imp_right (hno t ht)) hm
    (not_lt.mp fun him => (hno m hm him).not_gt (by omega))
  obtain ⟨hvX, r, hr, hr0⟩ := hcase.resolve_left fun ⟨k, hk, hsk⟩ => by
    have := hle k hk
    omega
  obtain ⟨k, hk⟩ := exists_isGreatest_positions ⟨_, List.getElem_mem hr.fst, hr.snd⟩
  exact (h.lt_of_vertexComplete_left hvX hk (hr0.trans_le (hk.2 hr))).not_ge (hle k hk.1)

/-- There is a path `Q` from `v` to a `Y`-complete vertex `q` whose other vertices are not
`Y`-complete, and whose vertices except `v` are on `P` strictly between the positions `i` and
`j`. -/
theorem exists_isPathToComplete [Finite V] (h : IsUncoveredVertex G X Y P p₁ pₙ v i j) :
    ∃ (Q : List V) (q : V), IsPathToComplete G Y P i j Q v q := by
  obtain ⟨t, ⟨ht, hvt⟩, hit, htj⟩ := h.exists_adj_between
  obtain ⟨s, hs, his, hsj, -, hsY⟩ := h.exists_odd_between
  have hij := h.add_three_le
  have hj := h.succ_lt_length
  have hmem : ∀ u, u ∈ (P.drop (i + 1)).take (j - 1 - (i + 1) + 1) ↔
      ∃ (r : ℕ) (hr : r < P.length), i + 1 ≤ r ∧ r ≤ j - 1 ∧ P[r] = u := fun u =>
    mem_slice_iff P (by omega) (by omega)
  obtain ⟨q, -, Q, hQ, -, hQA, hQY⟩ := ConnectedSet.exists_path_to_first_target
    (B := {u | VertexComplete G u Y}) (h.isPathList.isPathFrom_slice (by omega)
    (by omega)).isPathList.connectedSet_setOf_mem ⟨P[t],
    (hmem _).mpr ⟨t, ht, by omega, by omega, rfl⟩, hvt⟩ ⟨P[s],
    (hmem _).mpr ⟨s, hs, by omega, by omega, rfl⟩, hsY⟩ h.not_vertexComplete
  refine ⟨Q, q, hQ, hQY, fun u hu hne => ?_⟩
  obtain ⟨r, hr, h1, h2, he⟩ := (hmem u).mp (hQA u hu hne)
  exact ⟨r, hr, by omega, by omega, he⟩

/-- The path `Q` ends at a vertex other than `v`. -/
theorem ne_of_isPathToComplete (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hQ : IsPathToComplete G Y P i j Q v q) : v ≠ q := by
  rintro rfl
  exact h.not_vertexComplete
    ((hQ.vertexComplete_iff v hQ.isPathFrom.ends_mem.1).mpr rfl)

/-- Suppose the first neighbour of `v` on `P` is at position `a < i`. Then `p₁-⋯-pₐ-Q` is a path.
None of its internal vertices is `Y`-complete, and each of them is a vertex of `P` at a position
from `1` to `a` or a vertex of `Q` other than `q`. -/
theorem isPathFrom_take_append_of_isPathToComplete (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (ha : IsLeast (positions P (G.Adj v)) a) (hai : a < i)
    (hQ : IsPathToComplete G Y P i j Q v q) :
    IsPathFrom G (P.take (a + 1) ++ Q) p₁ q ∧
      pathLength (P.take (a + 1) ++ Q) = a + 1 + pathLength Q ∧
      ∀ u ∈ interior (P.take (a + 1) ++ Q), ¬ VertexComplete G u Y ∧
        ((∃ (t : ℕ) (ht : t < P.length), 0 < t ∧ t ≤ a ∧ P[t] = u) ∨ u ∈ Q ∧ u ≠ q) := by
  have hpath := h.isPathFrom.take_append_of_isLeast h.vertex_notMem_path ha hQ.isPathFrom
    fun u hu => or_iff_not_imp_left.mpr fun huv => by
      obtain ⟨t, ht, hit, -, he⟩ := hQ.exists_getElem u hu huv
      exact ⟨t, ht, by omega, he⟩
  refine ⟨hpath, pathLength_take_append (lt_length_of_mem_positions ha.1) hQ.isPathFrom.ne_nil,
    fun u hu => ?_⟩
  have hu := h.isPathFrom.mem_interior_take_append hpath hu
  refine ⟨?_, hu⟩
  rcases hu with ⟨t, ht, ht0, hta, rfl⟩ | ⟨hu, hne⟩
  · intro hY
    have := h.eq_zero_or_mem t ⟨ht, hY⟩
    omega
  · exact (hQ.vertexComplete_iff u hu).not.mpr hne

end IsUncoveredVertex

end PaperLib.PerfectGraph
