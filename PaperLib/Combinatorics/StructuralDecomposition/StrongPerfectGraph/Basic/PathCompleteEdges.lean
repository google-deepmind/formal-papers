/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Complete edges of a list of vertices

An edge is `X`-complete when both its ends are adjacent to all of `X`. The `X`-complete edges of a
path can be counted in two ways: as unordered pairs of vertices of the path, or as positions `i`
such that the edge from the `i`-th to the `(i + 1)`-st vertex is `X`-complete. This file defines
both sets and shows that they have the same size.

## Main definitions

* `listCompleteEdges`: the `X`-complete edges with both ends on a list
* `edgeCompleteIndices`: the positions of the `X`-complete edges along a list

## Main results

* `listCompleteEdges_subset`: only the ends of the `X`-complete edges matter
* `listCompleteEdges_congr`: two lists with the same `X`-complete vertices have the same edges
* `listCompleteEdges_cons`: a first vertex that is not `X`-complete does not matter
* `IsPathList.ncard_edgeCompleteIndices`: on a path, the two sets have the same size
* `IsPathList.ncard_listCompleteEdges_split`, `IsPathList.ncard_listCompleteEdges_append`: cutting a
  path at a vertex splits its complete edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {l l' P : List V}

/-! ### The edges as unordered pairs -/

/-- The set of `X`-complete edges with both ends on the list `l`. -/
@[expose] def listCompleteEdges (G : SimpleGraph V) (X : Set V) (l : List V) : Set (Sym2 V) :=
  {e | ∃ u ∈ l, ∃ v ∈ l, e = s(u, v) ∧ EdgeComplete G X u v}

/-- If every end of an `X`-complete edge of `l` is on `l'`, then every `X`-complete edge of `l` is
an `X`-complete edge of `l'`. -/
theorem listCompleteEdges_subset (h : ∀ u ∈ l, ∀ v ∈ l, EdgeComplete G X u v → u ∈ l') :
    listCompleteEdges G X l ⊆ listCompleteEdges G X l' := by
  rintro _ ⟨u, hu, v, hv, rfl, hE⟩
  exact ⟨u, h u hu v hv hE, v, h v hv u hu hE.symm, rfl, hE⟩

/-- Two lists with the same `X`-complete vertices have the same `X`-complete edges. -/
theorem listCompleteEdges_congr (h : ∀ u, VertexComplete G u X → (u ∈ l ↔ u ∈ l')) :
    listCompleteEdges G X l = listCompleteEdges G X l' :=
  (listCompleteEdges_subset fun u hu _ _ hE => (h u hE.2.1).mp hu).antisymm
    (listCompleteEdges_subset fun u hu _ _ hE => (h u hE.2.1).mpr hu)

/-- A list without `X`-complete edges has an empty set of `X`-complete edges. -/
theorem listCompleteEdges_eq_empty (h : ∀ u ∈ l, ∀ v ∈ l, ¬ EdgeComplete G X u v) :
    listCompleteEdges G X l = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨u, hu, v, hv, -, hE⟩
  exact h u hu v hv hE

/-- If `a` and `b` are the only `X`-complete vertices of a list, then `ab` is its only possible
`X`-complete edge. -/
theorem listCompleteEdges_subset_singleton {a b : V}
    (h : ∀ w ∈ l, VertexComplete G w X → w = a ∨ w = b) :
    listCompleteEdges G X l ⊆ {s(a, b)} := by
  rintro _ ⟨u, hu, v, hv, rfl, hE⟩
  rcases h u hu hE.2.1 with rfl | rfl <;> rcases h v hv hE.2.2 with rfl | rfl
  · exact absurd hE.1 (G.irrefl)
  · rfl
  · exact Sym2.eq_swap
  · exact absurd hE.1 (G.irrefl)

/-- Adding a vertex that is not `X`-complete to a list does not change its `X`-complete edges. -/
theorem listCompleteEdges_cons {v : V} (hv : ¬ VertexComplete G v X) :
    listCompleteEdges G X (v :: l) = listCompleteEdges G X l :=
  listCompleteEdges_congr fun _ hx => List.mem_cons.trans (or_iff_right fun he => hv (he ▸ hx))

/-- If the only `X`-complete vertices of a list are two nonadjacent vertices `a` and `b`, then the
list has no `X`-complete edge. This includes the case `a = b` of a single `X`-complete vertex. -/
theorem listCompleteEdges_eq_empty_of_not_adj {a b : V}
    (h : ∀ w ∈ l, VertexComplete G w X → w = a ∨ w = b) (hab : ¬ G.Adj a b) :
    listCompleteEdges G X l = ∅ :=
  listCompleteEdges_eq_empty fun u hu v hv hE =>
    no_completeEdge_of_not_adj h hab ⟨u, hu, v, hv, hE⟩

/-- If every `X`-complete vertex of `l` has position at most `m`, then every `X`-complete edge of
`l` is an edge of its first `m + 1` vertices. -/
theorem listCompleteEdges_eq_take_of_last {m : ℕ}
    (hm : m ∈ upperBounds (positions l (VertexComplete G · X))) :
    listCompleteEdges G X l = listCompleteEdges G X (l.take (m + 1)) := by
  refine listCompleteEdges_congr fun u huX => ⟨fun hu => ?_, List.mem_of_mem_take⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  exact mem_take_succ_iff_exists_getElem.mpr ⟨i, hi, hm ⟨hi, huX⟩, rfl⟩

/-- The set of `X`-complete edges of a list is finite. -/
theorem finite_listCompleteEdges : (listCompleteEdges G X l).Finite :=
  ((List.finite_toSet l).image2 (fun u v => s(u, v)) (List.finite_toSet l)).subset fun _ h =>
    let ⟨u, hu, v, hv, he, _⟩ := h
    ⟨u, hu, v, hv, he.symm⟩

/-- Adding a first vertex `u` before the first vertex `w` of a path changes the parity of the number
of `X`-complete edges exactly when the edge `uw` is `X`-complete. -/
theorem IsPathList.even_ncard_listCompleteEdges_cons_cons {u w : V}
    (hP : IsPathList G (u :: w :: l)) : Even (listCompleteEdges G X (u :: w :: l)).ncard ↔
      (Even (listCompleteEdges G X (w :: l)).ncard ↔ ¬ EdgeComplete G X u w) := by
  have hu : u ∉ w :: l := (List.nodup_cons.mp hP.nodup).1
  have hadj : ∀ x ∈ w :: l, G.Adj u x → x = w := fun x hx hux =>
    (List.mem_cons.mp hx).resolve_right fun hxl => ((isPathList_cons_cons_iff.mp hP).2.1 x hxl).2
    hux
  have hunion : listCompleteEdges G X (u :: w :: l) =
      {e | e = s(u, w) ∧ EdgeComplete G X u w} ∪ listCompleteEdges G X (w :: l) := by
    refine Set.Subset.antisymm ?_ (Set.union_subset ?_
      (listCompleteEdges_subset fun x hx _ _ _ => List.mem_cons_of_mem _ hx))
    · rintro _ ⟨x, hx, y, hy, rfl, hE⟩
      rcases List.mem_cons.mp hx with rfl | hxl <;> rcases List.mem_cons.mp hy with rfl | hyl
      · exact (G.irrefl hE.1).elim
      · obtain rfl := hadj y hyl hE.1
        exact Or.inl ⟨rfl, hE⟩
      · obtain rfl := hadj x hxl hE.1.symm
        exact Or.inl ⟨Sym2.eq_swap, hE.symm⟩
      · exact Or.inr ⟨x, hxl, y, hyl, rfl, hE⟩
    · rintro _ ⟨rfl, h⟩
      exact ⟨u, by simp, w, by simp, rfl, h⟩
  have hnot : s(u, w) ∉ listCompleteEdges G X (w :: l) := by
    rintro ⟨x, hx, y, hy, he, -⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hu hx, hu hy]
  rw [hunion]
  by_cases h : EdgeComplete G X u w
  · simp only [h, and_true, Set.ofPred_eq_eq_singleton, Set.singleton_union, not_true, iff_false,
      Set.ncard_insert_of_notMem hnot finite_listCompleteEdges, Nat.even_add_one]
  · simp only [h, and_false, Set.ofPred_false, Set.empty_union, not_false_eq_true, iff_true]

/-- A list with at most one `X`-complete vertex `a` has no `X`-complete edge. -/
theorem listCompleteEdges_eq_empty_of_unique {a : V}
    (h : ∀ w ∈ l, VertexComplete G w X → w = a) : listCompleteEdges G X l = ∅ :=
  listCompleteEdges_eq_empty_of_not_adj (fun w hw hc => Or.inl (h w hw hc)) (G.irrefl (v := a))

/-! ### The edges as positions -/

/-- The set of positions `i` such that the edge from `P[i]` to `P[i + 1]` is `X`-complete. -/
@[expose] def edgeCompleteIndices (G : SimpleGraph V) (X : Set V) (P : List V) : Set ℕ :=
  {i | ∃ h : i + 1 < P.length, EdgeComplete G X P[i] P[i + 1]}

/-- A position of an `X`-complete edge is not the last position. -/
theorem edgeCompleteIndices_lt {i : ℕ} (h : i ∈ edgeCompleteIndices G X P) : i + 1 < P.length :=
  h.1

/-- On a path, the edge at position `i` is `X`-complete exactly when both its ends are. -/
theorem IsPathList.mem_edgeCompleteIndices_iff {i : ℕ} (hP : IsPathList G P)
    (hi : i + 1 < P.length) : i ∈ edgeCompleteIndices G X P ↔
      VertexComplete G (P[i]'(Nat.lt_of_succ_lt hi)) X ∧ VertexComplete G (P[i + 1]'hi) X :=
  ⟨fun h => h.2.2, fun h => ⟨hi, hP.adj_succ hi, h⟩⟩

/-- A larger set has fewer complete edges. -/
theorem edgeCompleteIndices_anti (h : X ⊆ Y) :
    edgeCompleteIndices G Y P ⊆ edgeCompleteIndices G X P :=
  fun _ ⟨hi, hadj, h1, h2⟩ => ⟨hi, hadj, fun x hx => h1 x (h hx), fun x hx => h2 x (h hx)⟩

/-- The set of positions of `X`-complete edges is finite. -/
theorem finite_edgeCompleteIndices : (edgeCompleteIndices G X P).Finite :=
  (Set.finite_Iio P.length).subset fun _ hi => Nat.lt_of_succ_lt (edgeCompleteIndices_lt hi)

/-- On a path, sending the position `i` to the edge from `P[i]` to `P[i + 1]` is a bijection from
the positions of `X`-complete edges to the `X`-complete edges. So the two sets have the same size.
-/
theorem IsPathList.ncard_edgeCompleteIndices (hP : IsPathList G P) :
    (edgeCompleteIndices G X P).ncard = (listCompleteEdges G X P).ncard := by
  refine Set.ncard_congr (fun i h => s(P[i]'(Nat.lt_of_succ_lt h.1), P[i + 1]'h.1)) ?_ ?_ ?_
  · exact fun i h => ⟨_, List.getElem_mem _, _, List.getElem_mem _, rfl, h.2⟩
  · intro i j hi hj hij
    rcases Sym2.eq_iff.mp hij with ⟨h, -⟩ | ⟨h₁, h₂⟩
    · exact hP.nodup.getElem_inj_iff.mp h
    · have := hP.nodup.getElem_inj_iff.mp h₁
      have := hP.nodup.getElem_inj_iff.mp h₂
      omega
  · rintro _ ⟨u, hu, v, hv, rfl, hE⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    rcases (hP.adj_iff hi hj).mp hE.1 with rfl | rfl
    · exact ⟨i, ⟨hj, hE⟩, rfl⟩
    · exact ⟨j, ⟨hi, hE.symm⟩, Sym2.eq_swap⟩

/-- Cutting a list `P` at position `j` splits the positions of its `X`-complete edges into those of
`P.take (j + 1)` and those of `P.drop j`. -/
theorem ncard_edgeCompleteIndices_split {j : ℕ} (hj : j < P.length) :
    (edgeCompleteIndices G X P).ncard =
      (edgeCompleteIndices G X (P.take (j + 1))).ncard +
        (edgeCompleteIndices G X (P.drop j)).ncard := by
  have hunion : edgeCompleteIndices G X P = edgeCompleteIndices G X (P.take (j + 1)) ∪
      (fun i => j + i) '' edgeCompleteIndices G X (P.drop j) := by
    ext i
    constructor
    · rintro ⟨hi, hE⟩
      by_cases hij : i < j
      · exact Or.inl ⟨by rw [List.length_take]; omega, by simpa only [List.getElem_take] using hE⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hij)
        exact Or.inr ⟨k, ⟨by rw [List.length_drop]; omega,
          by simpa only [List.getElem_drop, ← Nat.add_assoc] using hE⟩, rfl⟩
    · rintro (⟨hi, hE⟩ | ⟨k, ⟨hk, hE⟩, rfl⟩)
      · have := List.length_take_le' (j + 1) P
        exact ⟨by omega, by simpa only [List.getElem_take] using hE⟩
      · have hk' := hk
        rw [List.length_drop] at hk'
        exact ⟨show j + k + 1 < P.length by omega,
          by simpa only [List.getElem_drop, ← Nat.add_assoc] using hE⟩
  have hdisj : Disjoint (edgeCompleteIndices G X (P.take (j + 1)))
      ((fun i => j + i) '' edgeCompleteIndices G X (P.drop j)) := by
    rw [Set.disjoint_left]
    rintro _ hi ⟨k, -, rfl⟩
    have : j + k + 1 < (P.take (j + 1)).length := edgeCompleteIndices_lt hi
    rw [List.length_take] at this
    omega
  rw [hunion, Set.ncard_union_eq hdisj finite_edgeCompleteIndices
      (finite_edgeCompleteIndices.image _),
    Set.ncard_image_of_injective _ (add_right_injective j)]

/-- Cutting a path `P` at the vertex at position `j` splits its `X`-complete edges into those of the
part up to that vertex and those of the part from it on. -/
theorem IsPathList.ncard_listCompleteEdges_split (hP : IsPathList G P) {j : ℕ} (hj : j < P.length) :
    (listCompleteEdges G X P).ncard =
      (listCompleteEdges G X (P.take (j + 1))).ncard +
        (listCompleteEdges G X (P.drop j)).ncard := by
  rw [← hP.ncard_edgeCompleteIndices, ← (hP.take j.succ_pos).ncard_edgeCompleteIndices,
    ← (hP.drop hj).ncard_edgeCompleteIndices, ncard_edgeCompleteIndices_split hj]

/-- Cutting a path at a vertex `v` splits its `X`-complete edges into those of the two parts. -/
theorem IsPathList.ncard_listCompleteEdges_append {v : V} (hP : IsPathList G (l ++ v :: l')) :
    (listCompleteEdges G X (l ++ v :: l')).ncard =
      (listCompleteEdges G X (l ++ [v])).ncard + (listCompleteEdges G X (v :: l')).ncard := by
  rw [hP.ncard_listCompleteEdges_split (j := l.length) (by simp), List.drop_left,
    List.take_length_add_append]
  rfl

end PaperLib.PerfectGraph
