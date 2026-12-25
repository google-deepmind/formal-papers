/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.TwoTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.SixTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# A cross track gives `K₃,₃`

Let `P` and `Q` be disjoint tracks with at least three vertices each whose ends are joined by four
edges. Suppose that every subdivision of `K₄` in the graph is degenerate, and that some track from
`P` to `Q` uses none of the four edges. This file finds `K₃,₃` in the graph.

Some piece `R` of this track runs from a vertex `x` of `P` to a vertex `y` of `Q` and meets `P` and
`Q` only in `x` and `y`. After reading `P` and `Q` backwards if needed, `x` is not the last vertex
of `P`, and `y` is not the last vertex of `Q`. Then `R`, the two parts of `P`, the two parts of `Q`
and three of the four edges form a second subdivision of `K₄`, with `x`, `y` and the last vertices
of `P` and `Q` as branch-vertices. It is degenerate, so one of any two of its tracks at the same
branch-vertex is a single edge. It follows that `R` is a single edge and `x` and `y` are next to the
last vertices. The same argument from the other ends shows that `P` and `Q` have three vertices
each.

## Main results

* `exists_k33_of_cross_track`: the six vertices of `K₃,₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {R A B C D : List W} {p₁ p₂ q₁ q₂ x y : W}

/-- Suppose every subdivision of `K₄` in `H` is degenerate. Let `P` and `Q` be tracks whose ends are
joined by four edges, let `x` split `P` into `A` and `B`, and let `y` split `Q` into `C` and `D`.
Let `R` be a track from `x` to `y` with no internal vertex on `P` or `Q` that does not use the edge
between the first vertices of `P` and `Q`. If `B` and `D` are nonempty, then each of them has only
one vertex, and `R` is a single edge. -/
private theorem length_eq_one_of_cross_track
    (hdeg : ∀ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe →
      DegenerateK4Appearance S.coe)
    (h : EndsJoined H (A ++ x :: B) (C ++ y :: D) p₁ p₂ q₁ q₂) (hR : IsTrackFrom H R x y)
    (hRP : (interior R).Disjoint (A ++ x :: B)) (hRQ : (interior R).Disjoint (C ++ y :: D))
    (hB : B ≠ []) (hD : D ≠ []) (hE : s(p₁, q₁) ∉ trackEdges R) :
    B.length = 1 ∧ D.length = 1 ∧ R.length = 2 := by
  -- split off the last vertices
  obtain ⟨B, rfl⟩ : ∃ B', B = B' ++ [p₂] := List.getLast?_eq_some_iff.mp (by
    simpa [List.getLast?_cons, List.getLast?_eq_some_getLast hB] using h.left.getLast?_eq)
  obtain ⟨D, rfl⟩ : ∃ D', D = D' ++ [q₂] := List.getLast?_eq_some_iff.mp (by
    simpa [List.getLast?_cons, List.getLast?_eq_some_getLast hD] using h.right.getLast?_eq)
  obtain ⟨T, hS, h01, h02, h03, h12, h13, -⟩ := exists_k4_subdivWitness_of_six_tracks hR
    h.left.split.2
    (h.left.split.1.reverse.concat h.adj₁₂ fun hq =>
      h.disjoint (a := q₂) (by simp at hq ⊢; tauto) (by simp))
    (h.right.split.1.reverse.concat h.adj₂₁.symm fun hp =>
      h.disjoint (a := p₂) (by simp) (by simp at hp ⊢; tauto))
    h.right.split.2 (isTrackFrom_pair h.adj₂₂) (by
      -- the lists together have the vertices of `P`, of `Q` and of the interior of `R`
      classical
      refine (List.Perm.nodup_iff (List.perm_iff_count.mpr fun z => ?_)).mp
        (List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨h.left.nodup, h.right.nodup, h.disjoint⟩,
          interior_nodup hR.nodup, List.disjoint_append_left.mpr ⟨hRP.symm, hRQ.symm⟩⟩)
      simp only [List.reverse_append, List.reverse_singleton, List.cons_append,
        interior_cons_append_singleton, interior_pair, List.flatten_cons, List.flatten_nil,
        List.count_append, List.count_cons, List.count_reverse, List.count_nil]
      omega)
  -- of two tracks at the same branch-vertex, one is a single edge
  have hpair := fun u v w huv huw hvw => hS.length_eq_two_or_length_eq_two
    (hdeg _ hS.isSubdivision_subgraph) (u := u) (v := v) (w := w) huv huw hvw
  have k₁ := hpair 0 1 2 (by decide) (by decide) (by decide)
  have k₂ := hpair 0 1 3 (by decide) (by decide) (by decide)
  have k₃ := hpair 0 2 3 (by decide) (by decide) (by decide)
  have k₄ := hpair 1 2 3 (by decide) (by decide) (by decide)
  have k₅ := hpair 2 0 1 (by decide) (by decide) (by decide)
  have k₆ := hpair 3 0 1 (by decide) (by decide) (by decide)
  rw [hS.rev 0 2 (by decide), hS.rev 1 2 (by decide)] at k₅
  rw [hS.rev 0 3 (by decide), hS.rev 1 3 (by decide)] at k₆
  have hP := h.left_len
  have hQ := h.right_len
  simp only [h01, h02, h03, h12, h13, List.length_reverse, List.length_append, List.length_cons,
    List.length_nil] at k₁ k₂ k₃ k₄ k₅ k₆ hP hQ ⊢
  -- if `B` or `D` has more vertices, then `R` is the edge between the first vertices
  by_contra hne
  have hA : A.length = 0 := by omega
  have hC : C.length = 0 := by omega
  obtain rfl := List.length_eq_zero_iff.mp hA
  obtain rfl := List.length_eq_zero_iff.mp hC
  obtain rfl : x = p₁ := Option.some.inj h.left.head?_eq
  obtain rfl : y = q₁ := Option.some.inj h.right.head?_eq
  rw [hR.trackEdges_eq_singleton_of_length_one (by rw [pathLength]; omega)] at hE
  exact hE rfl

/-- Let `P`, `Q` and `R` be as in `length_eq_one_of_cross_track`, and let `R` use none of the four
edges between the ends of `P` and `Q`. Then `P` and `Q` have three vertices each, and `x` and `y`
are adjacent. So `H` has `K₃,₃` as a subgraph, and its two sides consist of `y` with the ends of `P`
and of `x` with the ends of `Q`. -/
private theorem exists_k33_of_clean_cross_track
    (hdeg : ∀ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe →
      DegenerateK4Appearance S.coe)
    (h : EndsJoined H (A ++ x :: B) (C ++ y :: D) p₁ p₂ q₁ q₂) (hR : IsTrackFrom H R x y)
    (hRP : (interior R).Disjoint (A ++ x :: B)) (hRQ : (interior R).Disjoint (C ++ y :: D))
    (hB : B ≠ []) (hD : D ≠ [])
    (hE : ∀ p ∈ ({p₁, p₂} : Set W), ∀ q ∈ ({q₁, q₂} : Set W), s(p, q) ∉ trackEdges R) :
    ∃ a b : Fin 3 → W, Function.Injective a ∧ Function.Injective b ∧ ∀ i j, H.Adj (a i) (b j) := by
  obtain ⟨hB1, hD1, hRlen⟩ :=
    length_eq_one_of_cross_track hdeg h hR hRP hRQ hB hD (hE _ (by simp) _ (by simp))
  have hP := h.left_len
  have hQ := h.right_len
  simp only [List.length_append, List.length_cons, hB1, hD1] at hP hQ
  -- the same from the other ends
  have h' := h.reverse_left.reverse_right
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at h'
  obtain ⟨hA1, hC1, -⟩ := length_eq_one_of_cross_track hdeg h' hR
    (fun _ hr hp => hRP hr (by simp at hp ⊢; tauto))
    (fun _ hr hq => hRQ hr (by simp at hq ⊢; tauto))
    (by rintro h0; simp at h0; simp [h0] at hP) (by rintro h0; simp at h0; simp [h0] at hQ)
    (hE _ (by simp) _ (by simp))
  rw [List.length_reverse] at hA1 hC1
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hA1
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hB1
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hC1
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hD1
  obtain rfl : a = p₁ := Option.some.inj h.left.head?_eq
  obtain rfl : b = p₂ := Option.some.inj h.left.getLast?_eq
  obtain rfl : c = q₁ := Option.some.inj h.right.head?_eq
  obtain rfl : d = q₂ := Option.some.inj h.right.getLast?_eq
  have hxy : H.Adj x y := hR.isTrackList.trackEdges_subset_edgeSet (by
    rw [hR.trackEdges_eq_singleton_of_length_one (by rw [pathLength]; omega)]
    exact rfl)
  have hnd : [a, x, b, c, y, d].Nodup :=
    List.nodup_append'.mpr ⟨h.left.nodup, h.right.nodup, h.disjoint⟩
  have hax : H.Adj a x := h.left.isTrackList.adj 0 (by simp)
  have hxb : H.Adj x b := h.left.isTrackList.adj 1 (by simp)
  have hcy : H.Adj c y := h.right.isTrackList.adj 0 (by simp)
  have hyd : H.Adj y d := h.right.isTrackList.adj 1 (by simp)
  refine ⟨![a, b, y], ![x, c, d], List.nodup_ofFn.mp (hnd.sublist (by simp)),
    List.nodup_ofFn.mp (hnd.sublist (by simp)), fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  exacts [hax, h.adj₁₁, h.adj₁₂, hxb.symm, h.adj₂₁, h.adj₂₂, hxy.symm, hcy.symm, hyd]

/-- Read `P` backwards if needed so that a given vertex `v` of `P` is not its last vertex. -/
private theorem EndsJoined.exists_split {P Q : List W} (h : EndsJoined H P Q p₁ p₂ q₁ q₂) {v : W}
    (hv : v ∈ P) : ∃ A B a b, B ≠ [] ∧ EndsJoined H (A ++ v :: B) Q a b q₁ q₂ ∧
      ({a, b} : Set W) = {p₁, p₂} ∧ ∀ w ∈ A ++ v :: B, w ∈ P := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hv
  rcases eq_or_ne B [] with rfl | hB
  · have hA := h.left_len
    exact ⟨[], A.reverse, p₂, p₁, by rintro h0; simp_all, by simpa using h.reverse_left,
      Set.pair_comm _ _, by simp +contextual⟩
  · exact ⟨A, B, p₁, p₂, hB, h, rfl, fun _ => id⟩

/-- Let `P` and `Q` be disjoint tracks with at least three vertices each whose ends are joined by
four edges. Suppose that every subdivision of `K₄` in `H` is degenerate, and that some track from a
vertex of `P` to a vertex of `Q` uses none of the four edges. Then `H` has `K₃,₃` as a subgraph,
with sides `a 0, a 1, a 2` and `b 0, b 1, b 2`. -/
theorem exists_k33_of_cross_track {P Q : List W}
    (hdeg : ∀ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe →
      DegenerateK4Appearance S.coe)
    (h : EndsJoined H P Q p₁ p₂ q₁ q₂) (hR : IsTrackFrom H R x y) (hx : x ∈ P) (hy : y ∈ Q)
    (hE : ∀ p ∈ ({p₁, p₂} : Set W), ∀ q ∈ ({q₁, q₂} : Set W), s(p, q) ∉ trackEdges R) :
    ∃ a b : Fin 3 → W, Function.Injective a ∧ Function.Injective b ∧ ∀ i j, H.Adj (a i) (b j) := by
  -- cut `R` down to a track that meets `P` and `Q` only in its ends
  obtain ⟨i, j, hij, hj, hiP, hjQ, hclean⟩ := exists_slice_between (A := {v | v ∈ P})
    (B := {v | v ∈ Q}) hR.head?_eq hR.getLast?_eq hx hy
    (Set.disjoint_left.mpr fun _ hp hq => h.disjoint hp hq)
  have hR' := hR.isTrackList.isTrackFrom_slice hj hij.le
  have hE' := fun p hp q hq hs => hE p hp q hq (trackEdges_slice_subset R hj hij.le hs)
  obtain ⟨A, B, a₁, a₂, hB, h₁, ha, hP⟩ := h.exists_split hiP
  obtain ⟨C, D, c₁, c₂, hD, h₂, hc, hQ⟩ := h₁.symm.exists_split hjQ
  exact exists_k33_of_clean_cross_track hdeg h₂.symm hR'
    (fun v hv hvP => (hclean v hv).1 (hP v hvP)) (fun v hv hvQ => (hclean v hv).2 (hQ v hvQ)) hB hD
    (ha ▸ hc ▸ hE')

end PaperLib.PerfectGraph
