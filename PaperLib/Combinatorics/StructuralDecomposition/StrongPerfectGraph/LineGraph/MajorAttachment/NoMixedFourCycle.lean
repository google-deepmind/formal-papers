/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteExtraEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No mixed four-cycle in the odd case

When the antipath `Q` is odd, this file rules out a four-cycle of `H` through a branch-vertex whose
edges lie in `X₁`, `X₂`, `X`, `X` in order. Such a cycle would complete `Q` to an odd antihole.

## Main results

* `no_mixed_four_cycle_of_odd_antipath`: no four-cycle of branch-vertices mixes the two kinds of
  edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- A five-element list with the four consecutive edges present and the six non-consecutive
pairs absent is a path. -/
private theorem isPathList_five {G : SimpleGraph V} {a b c d e : V}
    (hnd : [a, b, c, d, e].Nodup)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (n1 : ¬ G.Adj a c) (n2 : ¬ G.Adj a d) (n3 : ¬ G.Adj a e)
    (n4 : ¬ G.Adj b d) (n5 : ¬ G.Adj b e) (n6 : ¬ G.Adj c e) :
    IsPathList G [a, b, c, d, e] := by
  have key : ∀ i j : ℕ, i < 5 → j < 5 →
      ∀ (hi : i < [a, b, c, d, e].length) (hj : j < [a, b, c, d, e].length),
        (G.Adj ([a, b, c, d, e][i]'hi) ([a, b, c, d, e][j]'hj) ↔ (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi5 hj5
    interval_cases i <;> interval_cases j <;> intro hi hj <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
    first
      | exact iff_of_false G.irrefl (by decide)
      | exact iff_of_true h1 (by decide)
      | exact iff_of_true h2 (by decide)
      | exact iff_of_true h3 (by decide)
      | exact iff_of_true h4 (by decide)
      | exact iff_of_true h1.symm (by decide)
      | exact iff_of_true h2.symm (by decide)
      | exact iff_of_true h3.symm (by decide)
      | exact iff_of_true h4.symm (by decide)
      | exact iff_of_false n1 (by decide)
      | exact iff_of_false n2 (by decide)
      | exact iff_of_false n3 (by decide)
      | exact iff_of_false n4 (by decide)
      | exact iff_of_false n5 (by decide)
      | exact iff_of_false n6 (by decide)
      | exact iff_of_false (fun h => n1 h.symm) (by decide)
      | exact iff_of_false (fun h => n2 h.symm) (by decide)
      | exact iff_of_false (fun h => n3 h.symm) (by decide)
      | exact iff_of_false (fun h => n4 h.symm) (by decide)
      | exact iff_of_false (fun h => n5 h.symm) (by decide)
      | exact iff_of_false (fun h => n6 h.symm) (by decide)
  exact ⟨by simp, hnd, fun i j hi hj => key i j (by simpa using hi) (by simpa using hj) hi hj⟩

/-- Nodupness of a five-element list from the ten pairwise inequalities. -/
private theorem nodup_five {a b c d e : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    not_or, and_true]
  tauto

/-- Two unordered pairs are distinct if an endpoint of the first avoids both of the second. -/
private theorem sym2_ne_of_not_mem {α : Type*} {a b c d : α}
    (h : (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d)) : s(a, b) ≠ s(c, d) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 rfl
    · exact h2 rfl
  · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 rfl
    · exact h1 rfl

/-- Two edges of `H` with pairwise distinct endpoints map to nonadjacent vertices in `G`. -/
private theorem not_adj_of_disjoint_edges {n : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    {K : Set V} (φ : H.lineGraph ≃g G.induce K)
    {a b c d : Fin n} (hab : s(a, b) ∈ H.edgeSet) (hcd : s(c, d) ∈ H.edgeSet)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ¬ G.Adj (↑(φ ⟨s(a, b), hab⟩) : V) (↑(φ ⟨s(c, d), hcd⟩) : V) := by
  intro hcon
  obtain ⟨-, z, hz, hz'⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (φ.map_adj_iff.mp hcon)
  simp only [Sym2.mem_iff] at hz hz'
  rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
  · exact hac rfl
  · exact had rfl
  · exact hbc rfl
  · exact hbd rfl

/-- Two distinct edges of `H` sharing an endpoint map to adjacent vertices in `G`. -/
private theorem adj_of_common_endpoint {n : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    {K : Set V} (φ : H.lineGraph ≃g G.induce K)
    {e e' : Sym2 (Fin n)} (he : e ∈ H.edgeSet) (he' : e' ∈ H.edgeSet)
    (hne : e ≠ e') {z : Fin n} (hz : z ∈ e) (hz' : z ∈ e') :
    G.Adj (↑(φ ⟨e, he⟩) : V) (↑(φ ⟨e', he'⟩) : V) :=
  φ.map_adj_iff.mpr (SimpleGraph.lineGraph_adj_iff_exists.mpr
    ⟨fun h => hne (congrArg Subtype.val h), z, hz, hz'⟩)

/-- An edge in `extraEdges` for `y` maps to a vertex nonadjacent to `y`. -/
private theorem not_adj_of_mem_extraEdges {n : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    {K : Set V} {φ : H.lineGraph ≃g G.induce K} {Y : Set V} {y : V} {e : Sym2 (Fin n)}
    (he : e ∈ extraEdges G H K φ Y y) :
    ¬ G.Adj (↑(φ ⟨e, he.1.1⟩) : V) y := by
  obtain ⟨⟨heE, hc⟩, hn⟩ := he
  intro hadj
  refine hn ⟨heE, fun z hz => ?_⟩
  by_cases hzy : z = y
  · exact hzy ▸ hadj
  · exact hc z ⟨hz, by simpa using hzy⟩

/-- At a branch-vertex `v` of a four-cycle `u-v-w-x` in a bipartite graph, there is a neighbour
`t` of `v` outside `{u, w, x}`. -/
private theorem exists_third_neighbour_outside_cycle {n : ℕ} {H : SimpleGraph (Fin n)}
    (hHbip : H.IsBipartite) {u v w x : Fin n}
    (ha₁ : H.Adj u v) (ha₄ : H.Adj x u) (hbv : v ∈ branchVertices H) :
    ∃ t : Fin n, H.Adj v t ∧ t ≠ u ∧ t ≠ w ∧ t ≠ x := by
  have hdeg : 3 ≤ (H.neighborSet v).ncard := mem_branchVertices_iff.mp hbv
  have hext : ∃ t : Fin n, H.Adj v t ∧ t ≠ u ∧ t ≠ w := by
    by_contra hcon
    push Not at hcon
    have hsub : H.neighborSet v ⊆ ({u, w} : Set (Fin n)) := by
      intro z hz
      rcases eq_or_ne z u with rfl | hzu
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (by simpa using hcon z hz hzu)
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : ({u, w} : Set (Fin n)).ncard ≤ 2 := by
      simpa using Set.ncard_insert_le u ({w} : Set (Fin n))
    omega
  obtain ⟨t, hvt, htu, htw⟩ := hext
  have htx : t ≠ x := by
    obtain ⟨col⟩ := hHbip
    intro hcon
    have e1 : (col u).val ≠ (col v).val := fun h => col.valid ha₁ (Fin.ext h)
    have e4 : (col x).val ≠ (col u).val := fun h => col.valid ha₄ (Fin.ext h)
    have e5 : (col v).val ≠ (col t).val := fun h => col.valid hvt (Fin.ext h)
    have e6 : (col t).val = (col x).val := by rw [hcon]
    have b1 := (col u).isLt; have b2 := (col v).isLt
    have b3 := (col t).isLt; have b4 := (col x).isLt
    omega
  exact ⟨t, hvt, htu, htw, htx⟩

/-- A third edge at branch-vertex `v`, distinct from edges in `X₁` and `X₂`, belongs to `X`. -/
private theorem third_edge_mem_completeEdges {n : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    {K Y : Set V} {φ : H.lineGraph ≃g G.induce K} {y₁ y₂ : V} {u v w t : Fin n}
    (hbv : v ∈ branchVertices H) (he₁ : s(u, v) ∈ H.edgeSet) (he₂ : s(v, w) ∈ H.edgeSet)
    (heF : s(v, t) ∈ H.edgeSet) (hFne₁ : s(v, t) ≠ s(u, v)) (hFne₂ : s(v, t) ≠ s(v, w))
    (hX₁ : s(u, v) ∈ extraEdges G H K φ Y y₁) (hX₂ : s(v, w) ∈ extraEdges G H K φ Y y₂)
    (hd₁ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₁))
    (hd₂ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₂))
    (hd₁₂ : Disjoint (extraEdges G H K φ Y y₁) (extraEdges G H K φ Y y₂))
    (hsat₁ : SaturatesLineGraph H (completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₁))
    (hsat₂ : SaturatesLineGraph H (completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₂)) :
    s(v, t) ∈ completeEdges G H K φ Y := by
  have hincF : s(v, t) ∈ incidentEdges H v := ⟨heF, by simp⟩
  have hinc₁ : s(u, v) ∈ incidentEdges H v := ⟨he₁, by simp⟩
  have hinc₂ : s(v, w) ∈ incidentEdges H v := ⟨he₂, by simp⟩
  have hFX₁ : s(v, t) ∈ completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₁ := by
    by_contra hcon
    refine hFne₂ (hsat₁ v hbv ⟨hincF, hcon⟩ ⟨hinc₂, ?_⟩)
    simp only [Set.mem_union, not_or]
    exact ⟨Set.disjoint_right.mp hd₂ hX₂, fun h => Set.disjoint_left.mp hd₁₂ h hX₂⟩
  have hFX₂ : s(v, t) ∈ completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₂ := by
    by_contra hcon
    refine hFne₁ (hsat₂ v hbv ⟨hincF, hcon⟩ ⟨hinc₁, ?_⟩)
    simp only [Set.mem_union, not_or]
    exact ⟨Set.disjoint_right.mp hd₁ hX₁, Set.disjoint_left.mp hd₁₂ hX₁⟩
  rcases hFX₁ with h | h
  · exact h
  · rcases hFX₂ with h' | h'
    · exact h'
    · exact absurd h' (Set.disjoint_left.mp hd₁₂ h)

/-- The images of `s(v, w), s(x, u), s(v, t), s(w, x), s(u, v)` form an induced five-vertex
antipath in `G`. -/
private theorem isPathFrom_five_antipath {n : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    {K : Set V} (φ : H.lineGraph ≃g G.induce K) {u v w x t : Fin n}
    (huv : u ≠ v) (hvw : v ≠ w) (hwx : w ≠ x) (hxu : x ≠ u) (huw : u ≠ w) (hvx : v ≠ x)
    (hvt : v ≠ t) (htu : t ≠ u) (htw : t ≠ w) (htx : t ≠ x)
    (he₁ : s(u, v) ∈ H.edgeSet) (he₂ : s(v, w) ∈ H.edgeSet)
    (he₃ : s(w, x) ∈ H.edgeSet) (he₄ : s(x, u) ∈ H.edgeSet) (heF : s(v, t) ∈ H.edgeSet) :
    IsPathFrom Gᶜ
      [(↑(φ ⟨s(v, w), he₂⟩) : V), (↑(φ ⟨s(x, u), he₄⟩) : V), (↑(φ ⟨s(v, t), heF⟩) : V),
        (↑(φ ⟨s(w, x), he₃⟩) : V), (↑(φ ⟨s(u, v), he₁⟩) : V)]
      (↑(φ ⟨s(v, w), he₂⟩) : V) (↑(φ ⟨s(u, v), he₁⟩) : V) := by
  have hFne₂ : s(v, t) ≠ s(v, w) := sym2_ne_of_not_mem (Or.inr ⟨hvt.symm, htw⟩)
  have hFne₁ : s(v, t) ≠ s(u, v) := sym2_ne_of_not_mem (Or.inr ⟨htu, hvt.symm⟩)
  have hFne₃ : s(v, t) ≠ s(w, x) := sym2_ne_of_not_mem (Or.inl ⟨hvw, hvx⟩)
  have hFne₄ : s(v, t) ≠ s(x, u) := sym2_ne_of_not_mem (Or.inl ⟨hvx, huv.symm⟩)
  have hne₂₄ : s(v, w) ≠ s(x, u) := sym2_ne_of_not_mem (Or.inl ⟨hvx, huv.symm⟩)
  have hne₂₃ : s(v, w) ≠ s(w, x) := sym2_ne_of_not_mem (Or.inl ⟨hvw, hvx⟩)
  have hne₂₁ : s(v, w) ≠ s(u, v) := sym2_ne_of_not_mem (Or.inr ⟨huw.symm, hvw.symm⟩)
  have hne₄₃ : s(x, u) ≠ s(w, x) := sym2_ne_of_not_mem (Or.inr ⟨huw, hxu.symm⟩)
  have hne₄₁ : s(x, u) ≠ s(u, v) := sym2_ne_of_not_mem (Or.inl ⟨hxu, hvx.symm⟩)
  have hne₃₁ : s(w, x) ≠ s(u, v) := sym2_ne_of_not_mem (Or.inl ⟨huw.symm, hvw.symm⟩)
  have hφne : ∀ (e e' : Sym2 (Fin n)) (he : e ∈ H.edgeSet) (he' : e' ∈ H.edgeSet),
      e ≠ e' → (↑(φ ⟨e, he⟩) : V) ≠ (↑(φ ⟨e', he'⟩) : V) :=
    fun _ _ _ _ hne h => hne (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext h)))
  have d24 := hφne _ _ he₂ he₄ hne₂₄
  have d2f := hφne _ _ he₂ heF hFne₂.symm
  have d23 := hφne _ _ he₂ he₃ hne₂₃
  have d21 := hφne _ _ he₂ he₁ hne₂₁
  have d4f := hφne _ _ he₄ heF hFne₄.symm
  have d43 := hφne _ _ he₄ he₃ hne₄₃
  have d41 := hφne _ _ he₄ he₁ hne₄₁
  have df3 := hφne _ _ heF he₃ hFne₃
  have df1 := hφne _ _ heF he₁ hFne₁
  have d31 := hφne _ _ he₃ he₁ hne₃₁
  refine ⟨isPathList_five (nodup_five d24 d2f d23 d21 d4f d43 d41 df3 df1 d31)
    ⟨d24, not_adj_of_disjoint_edges φ he₂ he₄ hvx huv.symm hwx huw.symm⟩
    ⟨d4f, not_adj_of_disjoint_edges φ he₄ heF hvx.symm htx.symm huv htu.symm⟩
    ⟨df3, not_adj_of_disjoint_edges φ heF he₃ hvw hvx htw htx⟩
    ⟨d31, not_adj_of_disjoint_edges φ he₃ he₁ huw.symm hvw.symm hxu hvx.symm⟩
    (fun h => h.2 (adj_of_common_endpoint φ he₂ heF hFne₂.symm
      (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v t)))
    (fun h => h.2 (adj_of_common_endpoint φ he₂ he₃ hne₂₃
      (Sym2.mem_mk_right v w) (Sym2.mem_mk_left w x)))
    (fun h => h.2 (adj_of_common_endpoint φ he₂ he₁ hne₂₁
      (Sym2.mem_mk_left v w) (Sym2.mem_mk_right u v)))
    (fun h => h.2 (adj_of_common_endpoint φ he₄ he₃ hne₄₃
      (Sym2.mem_mk_left x u) (Sym2.mem_mk_right w x)))
    (fun h => h.2 (adj_of_common_endpoint φ he₄ he₁ hne₄₁
      (Sym2.mem_mk_right x u) (Sym2.mem_mk_left u v)))
    (fun h => h.2 (adj_of_common_endpoint φ heF he₁ hFne₁
      (Sym2.mem_mk_left v t) (Sym2.mem_mk_right u v))), rfl, rfl⟩

/-- Complementary edges between `Q` and `[z₂, z₄, zf, z₃, z₁]` are precisely `y₂-z₂` and `y₁-z₁`. -/
private theorem cross_compl_adj_five_iff {G : SimpleGraph V} {Y : Set V} {Q : List V}
    {y₁ y₂ z₁ z₂ z₃ z₄ zf : V} (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y)
    (hc₁ : ∀ x ∈ Y \ {y₁}, G.Adj z₁ x) (hc₂ : ∀ x ∈ Y \ {y₂}, G.Adj z₂ x)
    (hc₃ : ∀ x ∈ Y, G.Adj z₃ x) (hc₄ : ∀ x ∈ Y, G.Adj z₄ x) (hcF : ∀ x ∈ Y, G.Adj zf x)
    (hnadj₁ : ¬ G.Adj z₁ y₁) (hnadj₂ : ¬ G.Adj z₂ y₂)
    (hz₁ny₁ : z₁ ≠ y₁) (hz₂ny₂ : z₂ ≠ y₂)
    (hnd5 : [z₂, z₄, zf, z₃, z₁].Nodup) :
    ∀ q ∈ Q, ∀ y ∈ [z₂, z₄, zf, z₃, z₁],
      (Gᶜ.Adj q y ↔ (q = y₂ ∧ y = z₂) ∨ (q = y₁ ∧ y = z₁)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5
  obtain ⟨⟨d24, d2f, d23, d21⟩, ⟨-, -, d41⟩, ⟨-, df1⟩, d31, -⟩ := hnd5
  intro q hq y hymem
  have hqY : q ∈ Y := (hQY q).mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hymem
  rcases hymem with rfl | rfl | rfl | rfl | rfl
  · by_cases hqy₂ : q = y₂
    · subst hqy₂
      exact iff_of_true ⟨hz₂ny₂.symm, fun h => hnadj₂ h.symm⟩ (Or.inl ⟨rfl, rfl⟩)
    · refine iff_of_false (fun hcon => hcon.2 (hc₂ q ⟨hqY, by simpa using hqy₂⟩).symm) ?_
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact hqy₂ h
      · exact d21 h
  · refine iff_of_false (fun hcon => hcon.2 (hc₄ q hqY).symm) ?_
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact d24 h.symm
    · exact d41 h
  · refine iff_of_false (fun hcon => hcon.2 (hcF q hqY).symm) ?_
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact d2f h.symm
    · exact df1 h
  · refine iff_of_false (fun hcon => hcon.2 (hc₃ q hqY).symm) ?_
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact d23 h.symm
    · exact d31 h
  · by_cases hqy₁ : q = y₁
    · subst hqy₁
      exact iff_of_true ⟨hz₁ny₁.symm, fun h => hnadj₁ h.symm⟩ (Or.inr ⟨rfl, rfl⟩)
    · refine iff_of_false (fun hcon => hcon.2 (hc₁ q ⟨hqY, by simpa using hqy₁⟩).symm) ?_
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact d21 h.symm
      · exact hqy₁ h

/-- If `Q` is odd, there is no four-cycle of `H` with edges `h₁, h₂, h₃, h₄` in order such that `h₁`
and `h₂` meet at a branch-vertex, `h₁ ∈ X₁`, `h₂ ∈ X₂`, and `h₃, h₄ ∈ X`. -/
theorem no_mixed_four_cycle_of_odd_antipath
    (G : SimpleGraph V) (hG : IsBerge G)
    {n : ℕ} (H : SimpleGraph (Fin n)) (hHbip : H.IsBipartite)
    (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQodd : Odd (pathLength Q))
    (u v w x : Fin n) (hnd : [u, v, w, x].Nodup)
    (ha₁ : H.Adj u v) (ha₂ : H.Adj v w) (ha₃ : H.Adj w x) (ha₄ : H.Adj x u)
    (hbv : v ∈ branchVertices H)
    (hX₁ : s(u, v) ∈ extraEdges G H K φ Y y₁)
    (hX₂ : s(v, w) ∈ extraEdges G H K φ Y y₂)
    (hX₃ : s(w, x) ∈ completeEdges G H K φ Y)
    (hX₄ : s(x, u) ∈ completeEdges G H K φ Y) :
    False := by
  obtain ⟨-, -, -, hd₁, hd₂, hd₁₂, hsat₁, hsat₂⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨huv, huw, -⟩, ⟨hvw, hvx⟩, -, -⟩ := hnd
  have hwx : w ≠ x := ha₃.ne
  have hxu : x ≠ u := ha₄.ne
  obtain ⟨t, hvt, htu, htw, htx⟩ := exists_third_neighbour_outside_cycle hHbip ha₁ ha₄ hbv
  have he₁ : s(u, v) ∈ H.edgeSet := H.mem_edgeSet.mpr ha₁
  have he₂ : s(v, w) ∈ H.edgeSet := H.mem_edgeSet.mpr ha₂
  have heF : s(v, t) ∈ H.edgeSet := H.mem_edgeSet.mpr hvt
  have hFne₂ : s(v, t) ≠ s(v, w) := sym2_ne_of_not_mem (Or.inr ⟨hvt.ne.symm, htw⟩)
  have hFne₁ : s(v, t) ≠ s(u, v) := sym2_ne_of_not_mem (Or.inr ⟨htu, hvt.ne.symm⟩)
  have hFX : s(v, t) ∈ completeEdges G H K φ Y :=
    third_edge_mem_completeEdges hbv he₁ he₂ heF hFne₁ hFne₂ hX₁ hX₂ hd₁ hd₂ hd₁₂ hsat₁ hsat₂
  have he₁' : s(u, v) ∈ H.edgeSet := hX₁.1.1
  have hc₁ : ∀ z ∈ Y \ {y₁}, G.Adj (↑(φ ⟨s(u, v), he₁'⟩) : V) z := hX₁.1.2
  have he₂' : s(v, w) ∈ H.edgeSet := hX₂.1.1
  have hc₂ : ∀ z ∈ Y \ {y₂}, G.Adj (↑(φ ⟨s(v, w), he₂'⟩) : V) z := hX₂.1.2
  obtain ⟨he₃', hc₃⟩ := hX₃
  obtain ⟨he₄', hc₄⟩ := hX₄
  obtain ⟨heF', hcF⟩ := hFX
  set z₁ : V := (↑(φ ⟨s(u, v), he₁'⟩) : V)
  set z₂ : V := (↑(φ ⟨s(v, w), he₂'⟩) : V)
  set z₃ : V := (↑(φ ⟨s(w, x), he₃'⟩) : V)
  set z₄ : V := (↑(φ ⟨s(x, u), he₄'⟩) : V)
  set zf : V := (↑(φ ⟨s(v, t), heF'⟩) : V)
  have hnadj₁ : ¬ G.Adj z₁ y₁ := not_adj_of_mem_extraEdges hX₁
  have hnadj₂ : ¬ G.Adj z₂ y₂ := not_adj_of_mem_extraEdges hX₂
  have hy₁Y : y₁ ∈ Y := (hQY y₁).mp (List.mem_of_mem_head? hQ.head?_eq)
  have hy₂Y : y₂ ∈ Y := (hQY y₂).mp (List.mem_of_mem_getLast? hQ.getLast?_eq)
  have hz₁ny₁ : z₁ ≠ y₁ := fun h => (hYmajor y₁ hy₁Y).1 (h ▸ (φ ⟨s(u, v), he₁'⟩).2)
  have hz₂ny₂ : z₂ ≠ y₂ := fun h => (hYmajor y₂ hy₂Y).1 (h ▸ (φ ⟨s(v, w), he₂'⟩).2)
  have hRpath : IsPathFrom Gᶜ [z₂, z₄, zf, z₃, z₁] z₂ z₁ :=
    isPathFrom_five_antipath φ huv hvw hwx hxu huw hvx hvt.ne htu htw htx he₁' he₂' he₃' he₄' heF'
  have hdisjQ : ∀ q ∈ Q, q ∉ [z₂, z₄, zf, z₃, z₁] := by
    intro q hq hmem
    have hqY : q ∈ Y := (hQY q).mp hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact G.irrefl (hc₂ z₂ ⟨hqY, by simpa using hz₂ny₂⟩)
    · exact G.irrefl (hc₄ z₄ hqY)
    · exact G.irrefl (hcF zf hqY)
    · exact G.irrefl (hc₃ z₃ hqY)
    · exact G.irrefl (hc₁ z₁ ⟨hqY, by simpa using hz₁ny₁⟩)
  have hcross := cross_compl_adj_five_iff hQY hc₁ hc₂ hc₃ hc₄ hcF hnadj₁ hnadj₂
    hz₁ny₁ hz₂ny₂ hRpath.nodup
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne_nil
  have hhole : IsHoleList Gᶜ (Q ++ [z₂, z₄, zf, z₃, z₁]) :=
    glue_hole hQ hRpath hdisjQ hcross (by simp only [List.length_cons, List.length_nil]; omega)
  have heven := hG.even_of_isHoleList_compl hhole
  simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at heven
  rw [Nat.even_iff] at heven
  rw [pathLength, Nat.odd_iff] at hQodd
  omega

end PaperLib.PerfectGraph
