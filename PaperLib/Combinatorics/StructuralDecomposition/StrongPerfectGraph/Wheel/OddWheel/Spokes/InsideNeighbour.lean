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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Spokes.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CrossedCycle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.EvenPathOnHole
import Mathlib.Tactic.TypeStar

/-!
# No neighbour inside the rest of the rim

Let `A`, `B` and `R` be the three paths of a hole as in `SpokeRim`. This file shows that `v` has no
neighbour inside `R`.

Otherwise some path inside `R` is a third spoke. Then the results on two spokes show that `A ++ B`
has only the three vertices `a, d, b`, and that every `Y`-complete vertex is adjacent to `v` or `b`.
So every `Y`-complete vertex of `R` other than its first one is adjacent to `v`. The parity results
then show that the first two vertices of `R` are `Y`-complete. So the edge `vb` joins the edge `ad`
to the edge of these two vertices. This contradicts the result on two complete edges and a crossing
path.

## Main results

* `SpokeRim.odd_length_before`: the parity of the position of the first `Y`-complete neighbour of
  `v` on `R`
* `SpokeRim.not_adj_interior`: the vertex `v` has no neighbour inside `R`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (step (1) in the proof of 16.1)
-/

public section

namespace PaperLib.PerfectGraph

namespace SpokeRim

variable {V : Type*} [Finite V] {G : SimpleGraph V} {Y : Set V} {A B N R X Z : List V}
  {a b c d q r s v w z z₂ : V}

/-- Let `G` be in the class `F₆`. Suppose that `a` is `Y`-complete, and let `z` be the first vertex
of `R` that is `Y`-complete and adjacent to `v`. If `z` is not the last vertex of `R`, then `R` has
an odd number of vertices before `z`. This holds since the path of the hole from `a` to `z` has even
length. -/
theorem odd_length_before (h : SpokeRim G Y v A B (X ++ z :: Z) a b a d) (hG : InF6 G)
    (hZ : Z ≠ []) (hz : VertexComplete G z Y) (hvz : G.Adj v z)
    (hX : ∀ w ∈ X, VertexComplete G w Y → ¬ G.Adj v w) : Odd X.length := by
  have hC := h.isHoleList
  rw [show A ++ B ++ (X ++ z :: Z) = (A ++ B ++ (X ++ [z])) ++ Z by simp] at hC
  have hP : IsPathFrom G (A ++ B ++ (X ++ [z])) a z :=
    ⟨hC.isPathList_of_append (by simp) hZ, by simp [h.left.isPathFrom.head?_eq], by simp⟩
  have hlen : pathLength (A ++ B ++ (X ++ [z])) = A.length + B.length + X.length := by
    rw [pathLength, List.length_append, List.length_append, List.length_append,
      List.length_singleton]
    omega
  have hB2 : 2 ≤ B.length := h.isPathFrom_right.two_le_length_of_ends_ne h.ne_right
  have := even_pathLength_of_complete_ends_on_hole hG hC
    (h.anticonnected.union_singleton h.not_complete) hP
    (fun w hw => List.mem_append_left Z hw) (by omega)
    (vertexComplete_union_singleton.mpr ⟨h.left.complete, h.left.adj.symm⟩)
    (vertexComplete_union_singleton.mpr ⟨hz, hvz.symm⟩) fun w hw hwY => ?_
  · have h1 := h.odd_left
    have h2 := h.even_right
    rw [hlen] at this
    grind
  · obtain ⟨hwY, hwv⟩ := vertexComplete_union_singleton.mp hwY
    obtain ⟨hw, hwa, hwz⟩ := hP.mem_interior_iff.mp hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (hw | hw) | hw | hw
    · exact hwa ((h.left.adj_iff w hw).mp hwv.symm)
    · rw [← List.mem_reverse] at hw
      exact h.ne_right (((h.right.vertexComplete_iff w hw).mp hwY).symm.trans
        ((h.right.adj_iff w hw).mp hwv.symm))
    · exact hX w hw hwY hwv.symm
    · exact hwz hw

/-- If `v` has a neighbour inside `R`, then `A` has the only vertex `a`, `B` has the vertices `d`
and `b`, and every `Y`-complete vertex is adjacent to `v` or to `b`. -/
private theorem adj_of_adj_interior (h : SpokeRim G Y v A B R a b c d) (hG : InF6 G)
    (hw₀ : w ∈ interior R) (hvw₀ : G.Adj v w) :
    c = a ∧ B = [d, b] ∧ ∀ u, VertexComplete G u Y → G.Adj u v ∨ G.Adj u b := by
  obtain ⟨r, s, hR⟩ := h.exists_isPathFrom
  obtain ⟨w₁, hw₁, hw₁Y⟩ := h.exists_complete
  -- a path inside `R` between a neighbour of `v` and a complete vertex contains a third spoke `Q`
  obtain ⟨Q, q, u, hQ, hQR⟩ : ∃ Q q u, IsSpoke G Y v Q q u ∧ ∀ w ∈ Q, w ∈ interior R := by
    have h3 : 3 ≤ R.length := by
      have := List.length_pos_of_mem hw₀
      rw [length_interior] at this
      omega
    obtain ⟨P, hP, hPR, -⟩ := (hR.isPathList.isPathFrom_interior h3).exists_subpath hw₀ hw₁
    obtain ⟨Q, q, u, hQ, hQP, h1, h2⟩ := hP.exists_subpath_between (L := G.Adj v)
      (R := fun w => VertexComplete G w Y) hvw₀ hw₁Y
    exact ⟨Q, q, u, ⟨hQ, h1, h2⟩, fun w hw => hPR w (hQP w hw)⟩
  have hno : ∀ w ∈ A ++ B, ∀ w' ∈ Q, w ≠ w' ∧ ¬ G.Adj w w' := fun w hw w' hw' => by
    obtain ⟨hw', hr, hs⟩ := hR.mem_interior_iff.mp (hQR w' hw')
    simpa [hr, hs] using h.adj_append_rest hR hw hw'
  -- the number of vertices of `Q` is odd, so `B` and `Q` have three vertices together
  have h1 := h.left.even_length_add hG.isBerge h.anticonnected h.not_complete hQ
    (fun w hw => hno w (List.mem_append_left B hw)) h.right.complete h.not_adj_right
    (fun w hw hdw => ((h.adj_left_right hw h.first_mem_right).2.mp hdw.symm).1)
    fun w hw hdw => ((hno d (List.mem_append_right A h.first_mem_right) w hw).2 hdw).elim
  obtain ⟨h3, h4⟩ := h.right.length_add_eq_three hG.toInF5 h.anticonnected h.not_complete hQ
    (fun w hw => hno w (List.mem_append_right A (List.mem_reverse.mp hw))) (by
      have h2 := h.odd_left
      have h3 := h.even_right
      rw [List.length_reverse]
      grind)
  rw [List.length_reverse] at h3
  have hB2 : 2 ≤ B.length := h.isPathFrom_right.two_le_length_of_ends_ne h.ne_right
  have hQ1 := hQ.length_pos
  obtain rfl : B = [d, b] :=
    h.isPathFrom_right.eq_pair_of_length_one (by rw [pathLength]; omega)
  obtain ⟨rfl, rfl⟩ := hQ.eq_singleton (by omega)
  have hcov : ∀ u, VertexComplete G u Y → G.Adj u v ∨ G.Adj u b := fun u hu => by
    rcases h4 u hu with huv | ⟨w, hw, hne, huw⟩ | ⟨w, hw, hne, -⟩
    · exact Or.inl huv
    · rcases (by simpa using hw : w = b ∨ w = d) with rfl | rfl
      exacts [Or.inr huw, (hne rfl).elim]
    · exact (hne (List.mem_singleton.mp hw)).elim
  exact ⟨(h.left.adj_iff c h.last_mem_left).mp ((hcov c h.left.complete).resolve_right fun hcb =>
      h.ne_right ((h.adj_left_right h.last_mem_left h.last_mem_right).2.mp hcb).2.symm).symm, rfl,
    hcov⟩

/-- Suppose that `a` is `Y`-complete, and that every `Y`-complete vertex is adjacent to `v` or to
`b`. Then the first two vertices of `R` are `Y`-complete, and only the second one is adjacent to
`v`. -/
private theorem exists_first_two (h : SpokeRim G Y v A B R a b a d) (hG : InF6 G)
    (hcov : ∀ u, VertexComplete G u Y → G.Adj u v ∨ G.Adj u b) :
    ∃ z z₂ N, R = z :: z₂ :: N ∧ N ≠ [] ∧ (VertexComplete G z Y ∧ ¬ G.Adj v z) ∧
      VertexComplete G z₂ Y ∧ G.Adj v z₂ := by
  obtain ⟨r, s, hR⟩ := h.exists_isPathFrom
  obtain ⟨q, hqR, hq⟩ := h.exists_complete
  -- a complete vertex of `R` that is not adjacent to `v` is the first vertex
  have hcovR : ∀ w ∈ R, VertexComplete G w Y → ¬ G.Adj v w → w = r := fun w hw hwY hvw =>
    (h.adj_last_right_iff hR hw).mp ((hcov w hwY).resolve_left fun h => hvw h.symm).symm
  obtain ⟨X, z, Z, rfl, hz, hX⟩ := exists_split_first (Q := fun w => VertexComplete G w Y)
    ⟨q, interior_subset hqR, hq⟩
  have hvz : ¬ G.Adj v z := fun hvz => Nat.not_odd_iff_even.mpr
    (h.even_length_before hG.isBerge hz hX) (h.odd_length_before hG (h.ne_nil_after hX) hz hvz
      fun w hw hwY => (hX w hw hwY).elim)
  obtain rfl := hcovR z (by simp) hz hvz
  obtain rfl : X = [] := by
    cases X with
    | nil => rfl
    | cons x X =>
      obtain rfl : x = z := by simpa using hR.head?_eq
      exact absurd hR.nodup (by simp)
  -- the next complete vertex `z₂` is adjacent to `v`, and it is the second vertex of `R`
  have hqz : q ≠ z := (hR.mem_interior_iff.mp hqR).2.1
  obtain ⟨M, z₂, N, rfl, hz₂, hM⟩ := exists_split_first (Q := fun w => VertexComplete G w Y)
    ⟨q, (List.mem_cons.mp (interior_subset hqR)).resolve_left hqz, hq⟩
  have hzM : z ∉ M ++ z₂ :: N := (List.nodup_cons.mp hR.nodup).1
  have hvz₂ : G.Adj v z₂ := by_contra fun hvz₂ =>
    hzM (hcovR z₂ (by simp) hz₂ hvz₂ ▸ by simp)
  have hN : N ≠ [] := IsPathFrom.ne_nil_of_mem_interior (L := z :: M) hR hqR (by
    rw [List.mem_cons, not_or]
    exact ⟨hqz, fun hqM => hM q hqM hq⟩)
  have hodd := h.odd_length_before (X := z :: M) hG hN hz₂ hvz₂ (by
    simpa [hvz] using fun w hw hwY => (hM w hw hwY).elim)
  obtain rfl : M = [] := by
    by_contra hne
    have hlen : pathLength (z :: M ++ [z₂]) = (z :: M).length := by simp [pathLength]
    have hP : IsPathFrom G (z :: M ++ [z₂]) z z₂ :=
      (IsPathFrom.of_append_cons (L := z :: M) hR).1
    refine Nat.not_even_iff_odd.mpr hodd (hlen ▸ even_pathLength_of_no_interior_adj hG.isBerge hP
      ?_ h.anticonnected (fun w hw => hM w ?_) hz hz₂ h.left.complete
      fun w hw => h.not_adj_left_before (X := z :: M) hN h.first_mem_left (interior_subset hw))
    · have := List.length_pos_iff.mpr hne
      rw [hlen, List.length_cons]
      omega
    · rwa [List.cons_append, interior_cons_append_singleton] at hw
  exact ⟨z, z₂, N, rfl, hN, ⟨hz, hvz⟩, hz₂, hvz₂⟩

/-- In a graph of the class `F₆`, the vertex `v` has no neighbour inside `R`. -/
theorem not_adj_interior (h : SpokeRim G Y v A B R a b c d) (hG : InF6 G) :
    ∀ w ∈ interior R, ¬ G.Adj v w := by
  intro w hw hvw
  obtain ⟨rfl, rfl, hcov⟩ := h.adj_of_adj_interior hG hw hvw
  obtain ⟨z, z₂, N, rfl, hN, ⟨hz, hvz⟩, hz₂, hvz₂⟩ := h.exists_first_two hG hcov
  obtain ⟨r, s, hR⟩ := h.exists_isPathFrom
  obtain rfl : z = r := by simpa using hR.head?_eq
  -- so the edge `vb` joins the complete edge `cd` to the complete edge `z₂z`
  have hzz₂ : G.Adj z z₂ := hR.isPathList.adj_succ (i := 0) (by simp)
  have hbz : G.Adj b z := (h.adj_last_right_iff hR (by simp)).mpr rfl
  have hbz₂ : ¬ G.Adj b z₂ := fun hbz₂ =>
    hzz₂.ne ((h.adj_last_right_iff hR (by simp)).mp hbz₂).symm
  have hcR : ∀ w ∈ [z] ++ [z₂], ¬ G.Adj c w := fun w hw =>
    h.not_adj_left_before (X := [z]) hN h.last_mem_left hw
  have hcd : G.Adj c d := (h.adj_left_right h.last_mem_left h.first_mem_right).2.mpr ⟨rfl, rfl⟩
  have hbc : ¬ G.Adj b c := fun hbc => h.ne_right
    ((h.adj_left_right h.last_mem_left h.last_mem_right).2.mp hbc.symm).2.symm
  have hbd : G.Adj b d := (h.isPathFrom_right.isPathList.adj_succ (i := 0) (by simp)).symm
  have hvd : ¬ G.Adj v d := fun hvd => h.not_adj_right hvd.symm
  have hcross : CrossedCycle G [v, b] [c, d] [z₂, z] v b c d z₂ z := by
    refine ⟨isPathFrom_pair h.right.adj, isPathFrom_pair hcd, isPathFrom_pair hzz₂.symm,
      h.right.adj.ne, by simp, by simp, ?_, ?_, ?_⟩ <;>
      simp only [JoinedAtEnds, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
    · simp [h.left.adj, hvd, hbc, hbd, h.right.adj.ne, h.right.adj.ne.symm, hcd.ne, hcd.ne.symm]
    · simp [hvz₂, hvz, hbz₂, hbz, h.right.adj.ne, h.right.adj.ne.symm, hzz₂.ne, hzz₂.ne.symm]
    · exact ⟨⟨hcR z₂ (by simp), hcR z (by simp)⟩, h.not_adj_first_right (by simp),
        h.not_adj_first_right (by simp)⟩
  have hpair : ∀ {x y}, VertexComplete G x Y → VertexComplete G y Y →
      {w | w ∈ [x, y] ∧ VertexComplete G w Y} = {x, y} := fun hx hy => by
    ext w
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro (rfl | rfl)
    exacts [hx, hy]
  obtain ⟨w, hw, hwY⟩ := crossing_path_hits_yComplete hG hcross h.anticonnected
    (hpair h.left.complete h.right.complete) hcd (hpair hz₂ hz) hzz₂.symm
  rcases (by simpa using hw : w = v ∨ w = b) with rfl | rfl
  exacts [h.not_complete hwY, h.not_complete_right hwY]

end SpokeRim

end PaperLib.PerfectGraph
