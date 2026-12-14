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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInsideConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteExtraEdges
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A minimal set is an antipath

This file shows that a minimal anticonnected set of major vertices whose complete edges do not
saturate `L(H)` is the vertex set of an antipath. The two ends of this antipath are the vertices
`y₁` and `y₂` of the major attachment theorem.

## Main results

* `exists_antipath_of_minimal_major_set`: a minimal set is the vertex set of an antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The first vertex of a list, read off from `head?`. -/
private theorem getElem_zero_of_head?' {V : Type*} {q : List V} {u : V} (h : q.head? = some u)
    (hq : 0 < q.length) : q[0]'hq = u := by
  cases q with
  | nil => simp at hq
  | cons a t => simpa using h

/-- The last vertex of a list, read off from `getLast?`. -/
private theorem getElem_last_of_getLast?' {V : Type*} {q : List V} {w : V}
    (h : q.getLast? = some w) (hq : 0 < q.length) : q[q.length - 1]'(by omega) = w := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
  simpa using h

/-- A path between two **adjacent** (hence distinct) vertices has at least three vertices:
a two-vertex path would make its ends adjacent, and a one-vertex path would identify them. -/
private theorem three_le_length {V : Type*} {G : SimpleGraph V} {q : List V} {u w : V}
    (hq : IsPathFrom G q u w) (hne : u ≠ w) (hnadj : ¬ G.Adj u w) : 3 ≤ q.length := by
  obtain ⟨hp, hh, hl⟩ := hq
  rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact absurd (hh ▸ hl ▸ rfl) hne
  · simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl
    exact absurd (by
        simpa using (hp.adj_iff (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl)) hnadj
  · simp

/-- Two distinct edges `e, f` incident to the same branch vertex that are not `Y`-complete yield an
antipath of length at least `3` whose interior lies in `Y` and fails to saturate `L(H)`. -/
private theorem exists_antipath_interior_notsat
    {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
    {Y : Set V} (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    {v : Fin n} (hv : v ∈ branchVertices H)
    {e f : Sym2 (Fin n)} (heE : e ∈ H.edgeSet) (hve : v ∈ e)
    (heX : e ∉ completeEdges G H K φ Y)
    (hfE : f ∈ H.edgeSet) (hvf : v ∈ f)
    (hfX : f ∉ completeEdges G H K φ Y) (hef : e ≠ f) :
    ∃ q : List V, IsPathFrom Gᶜ q (↑(φ ⟨e, heE⟩) : V) (↑(φ ⟨f, hfE⟩) : V) ∧
      3 ≤ q.length ∧ (∀ x ∈ interior q, x ∈ Y) ∧
      ¬ SaturatesLineGraph H (completeEdges G H K φ {x : V | x ∈ interior q}) := by
  classical
  set u : V := (↑(φ ⟨e, heE⟩) : V)
  set w : V := (↑(φ ⟨f, hfE⟩) : V)
  have hadjuw : G.Adj u w := by
    have hlg : H.lineGraph.Adj ⟨e, heE⟩ ⟨f, hfE⟩ := by
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      exact ⟨fun hcon => hef (congrArg Subtype.val hcon), v, hve, hvf⟩
    exact φ.map_rel_iff.mpr hlg
  have huY : u ∉ Y := fun hc => (hYmajor u hc).1 (φ ⟨e, heE⟩).2
  have hwY : w ∉ Y := fun hc => (hYmajor w hc).1 (φ ⟨f, hfE⟩).2
  have hunc : ∃ a ∈ Y, Gᶜ.Adj u a := by
    by_contra hc
    refine heX ⟨heE, fun x hx => ?_⟩
    by_contra hadj
    exact hc ⟨x, hx, (G.compl_adj u x).mpr ⟨by rintro rfl; exact huY hx, hadj⟩⟩
  have hwnc : ∃ a ∈ Y, Gᶜ.Adj w a := by
    by_contra hc
    refine hfX ⟨hfE, fun x hx => ?_⟩
    by_contra hadj
    exact hc ⟨x, hx, (G.compl_adj w x).mpr ⟨by rintro rfl; exact hwY hx, hadj⟩⟩
  obtain ⟨q, hq, hqint⟩ := exists_path_interior_subset (G := Gᶜ) hYanti hunc hwnc
  have hpos : 0 < q.length := List.length_pos_iff.mpr hq.ne_nil
  have hu0 : q[0]'hpos = u := getElem_zero_of_head?' hq.head?_eq hpos
  have hwl : q[q.length - 1]'(by omega) = w := getElem_last_of_getLast?' hq.getLast?_eq hpos
  have h3 : 3 ≤ q.length :=
    three_le_length (G := Gᶜ) hq hadjuw.ne (fun hcon => ((G.compl_adj u w).mp hcon).2 hadjuw)
  have hintpath := isPathFrom_interior (G := Gᶜ) hq.isPathList h3
  have hq1mem : (q[1]'(by omega)) ∈ ({x : V | x ∈ interior q} : Set V) :=
    List.mem_of_mem_head? hintpath.head?_eq
  have hq2mem : (q[q.length - 2]'(by omega)) ∈ ({x : V | x ∈ interior q} : Set V) :=
    List.mem_of_mem_getLast? hintpath.getLast?_eq
  have hnadj1 : ¬ G.Adj u (q[1]'(by omega)) := by
    have hadj : Gᶜ.Adj (q[0]'hpos) (q[1]'(by omega)) :=
      (hq.adj_iff (i := 0) (j := 1) hpos (by omega)).mpr (Or.inl rfl)
    rw [hu0] at hadj
    exact ((G.compl_adj _ _).mp hadj).2
  have hnadj2 : ¬ G.Adj w (q[q.length - 2]'(by omega)) := by
    have hadj : Gᶜ.Adj (q[q.length - 2]'(by omega)) (q[q.length - 1]'(by omega)) :=
      (hq.adj_iff (i := q.length - 2)
          (j := q.length - 1) (by omega) (by omega)).mpr (Or.inl (by omega))
    rw [hwl] at hadj
    exact fun hcon => ((G.compl_adj _ _).mp hadj).2 hcon.symm
  refine ⟨q, hq, h3, hqint, fun hsat => hef (hsat v hv ⟨⟨heE, hve⟩, ?_⟩ ⟨⟨hfE, hvf⟩, ?_⟩)⟩
  · intro h; obtain ⟨_, hc⟩ := h; exact hnadj1 (hc _ hq1mem)
  · intro h; obtain ⟨_, hc⟩ := h; exact hnadj2 (hc _ hq2mem)

/-- A minimal anticonnected set `Y` of major vertices whose complete edges do not saturate `L(H)` is
the vertex set of an antipath with two distinct ends. -/
theorem exists_antipath_of_minimal_major_set
    {V : Type*} (G : SimpleGraph V)
    {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hnotsat : ¬ SaturatesLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, VertexComplete G (↑(φ ⟨e, he⟩) : V) Y})
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
          VertexComplete G (↑(φ ⟨e, he⟩) : V) Y₁}) :
    ∃ (y₁ y₂ : V) (Q : List V),
      IsAntipathFrom G Q y₁ y₂ ∧ (∀ v : V, v ∈ Q ↔ v ∈ Y) ∧ y₁ ≠ y₂ := by
  classical
  replace hnotsat : ¬ SaturatesLineGraph H (completeEdges G H K φ Y) := hnotsat
  replace hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁) := hmin
  have hnotsingleton : ∀ y : V, Y ≠ ({y} : Set V) := by
    intro y hYy
    have hyY : y ∈ Y := by rw [hYy]; rfl
    obtain ⟨-, hsat⟩ := hYmajor y hyY
    apply hnotsat
    have hEq : completeEdges G H K φ Y
        = {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, G.Adj y (↑(φ ⟨e, he⟩) : V)} := by
      rw [hYy]; ext e
      exact ⟨fun ⟨he, hc⟩ => ⟨he, (G.adj_comm _ _).mp (hc y rfl)⟩,
        fun ⟨he, hadj⟩ => ⟨he, by rintro x rfl; exact (G.adj_comm _ _).mp hadj⟩⟩
    rw [hEq]; exact hsat
  have hex : ∃ v ∈ branchVertices H,
      (incidentEdges H v \ completeEdges G H K φ Y).Nontrivial := by
    by_contra hc; apply hnotsat; intro v hv
    rw [← Set.not_nontrivial_iff]; exact fun hnt => hc ⟨v, hv, hnt⟩
  obtain ⟨v, hv, e, ⟨⟨heE, hve⟩, heX⟩, f, ⟨⟨hfE, hvf⟩, hfX⟩, hef⟩ := hex
  obtain ⟨q, hq, h3, hqint, hnotsat'⟩ :=
    exists_antipath_interior_notsat hYanti hYmajor hv heE hve heX hfE hvf hfX hef
  have hintpath := isPathFrom_interior (G := Gᶜ) hq.isPathList h3
  have hY'sub : {x : V | x ∈ interior q} ⊆ Y := fun x hx => hqint x hx
  have hY'anti : AnticonnectedSet G {x : V | x ∈ interior q} :=
    connectedSet_setOf_mem_of_isPathList (G := Gᶜ) hintpath.isPathList
  have hY'eq : {x : V | x ∈ interior q} = Y := by
    by_contra hne'
    exact hnotsat' (hmin _ (Set.ssubset_iff_subset_ne.mpr ⟨hY'sub, hne'⟩) hY'anti)
  have h4 : 4 ≤ q.length := by
    by_contra hc
    have hlen1 : (interior q).length = 1 := by rw [length_interior]; omega
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hlen1
    apply hnotsingleton z
    rw [← hY'eq, hz]; ext x; simp
  refine ⟨q[1]'(by omega), q[q.length - 2]'(by omega), interior q, hintpath, ?_, ?_⟩
  · intro x; rw [← hY'eq]; exact Iff.rfl
  · exact path_ne_of_ne_index hq.isPathList (by omega) (by omega) (by omega)

end PaperLib.PerfectGraph
