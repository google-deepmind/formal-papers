/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OneSidedStrip.AnticompleteVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteRimVertices.RimFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SecondHubCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermNonadjacent
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A hole through the third term

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem fails for `Y`.
Let `P` be a path from `x₀` to `x₁` with interior in `A` and at least three vertices, such that `x₂`
is `Y₀`-complete or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete interior
vertices. Let `f ∉ P` be the only neighbour of `x₂` in `A`, with `A \ {f}` connected. Let `f₁ ≠ f`
be the only neighbour of `x₁` in `A`, let `Q` be a path from `f` to `f₁` inside `A`, and suppose
`z-x₂-Q-x₁-z` is a hole. This file shows that `z` is not `Y₀`-complete, `x₂` is `Y₀`-complete, and
`x₂` is not adjacent to `y`. It first unpacks a leap for a hole into the neighbours of its two
vertices.

## Main results

* `third_term_complete_of_hole`: the three facts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Unpacking a leap for a hole -/

omit [Fintype V] [DecidableEq V] in
/-- Extract the third rim neighbour of each vertex of a leap for a hole, without naming the
rotation. -/
private theorem leap_pair {G : SimpleGraph V} {C : List V} {u v a b : V}
    (hleap : IsLeapForHole G C u v a b) (ha : a ∉ C) (hb : b ∉ C) :
    ∃ s t : V,
      s ∈ C ∧ G.Adj v s ∧ s ≠ u ∧ s ≠ v ∧
      t ∈ C ∧ G.Adj u t ∧ t ≠ u ∧ t ≠ v ∧
      (∀ w ∈ C, G.Adj a w → w = u ∨ w = v ∨ w = s) ∧
      (∀ w ∈ C, G.Adj b w → w = u ∨ w = v ∨ w = t) ∧
      a ≠ b ∧ ¬ G.Adj a b := by
  obtain ⟨hC, i, hhd, hlst, hpath, _, hab, hnadj, hA, hB⟩ := hleap
  have hrlen : (C.rotate i).length = C.length := List.length_rotate ..
  have hn4 : 4 ≤ (C.rotate i).length := by rw [hrlen]; exact hC.1
  have hr0 : (C.rotate i)[0]'(by omega) = v := getElem_zero_of_head? hhd (by omega)
  have hrn : (C.rotate i)[(C.rotate i).length - 1]'(by omega) = u :=
    getElem_last_of_getLast? hlst (by omega)
  have huC : u ∈ C := List.mem_rotate.mp (by rw [← hrn]; exact List.getElem_mem _)
  have hvC : v ∈ C := List.mem_rotate.mp (by rw [← hr0]; exact List.getElem_mem _)
  have hau : a ≠ u := fun h => ha (h ▸ huC)
  have hav : a ≠ v := fun h => ha (h ▸ hvC)
  have hbu : b ≠ u := fun h => hb (h ▸ huC)
  have hbv : b ≠ v := fun h => hb (h ▸ hvC)
  have hdel : ∀ (c w : V), c ≠ u → c ≠ v → ((G.deleteEdges {s(u, v)}).Adj c w ↔ G.Adj c w) :=
    fun c w hcu hcv => by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hcu h1
      · exact hcv h1
  have hnbr : ∀ (c : V) (k : ℕ) (hk : k < (C.rotate i).length), c ≠ u → c ≠ v →
      (∀ j (hj : j < (C.rotate i).length),
        (G.deleteEdges {s(u, v)}).Adj c (C.rotate i)[j] ↔
          j = 0 ∨ j = k ∨ j = (C.rotate i).length - 1) →
      ∀ w ∈ C, G.Adj c w → w = u ∨ w = v ∨ w = (C.rotate i)[k]'hk := by
    intro c k hk hcu hcv hAdj w hw hadj
    obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem (List.mem_rotate.mpr hw)
    have hiff := hAdj j hj
    rw [hjw] at hiff
    rcases hiff.mp ((hdel c w hcu hcv).mpr hadj) with rfl | rfl | rfl
    · exact Or.inr (Or.inl (by rw [← hjw, ← hr0]))
    · exact Or.inr (Or.inr (by rw [← hjw]))
    · exact Or.inl (by rw [← hjw, ← hrn])
  refine ⟨(C.rotate i)[1]'(by omega), (C.rotate i)[(C.rotate i).length - 2]'(by omega),
    List.mem_rotate.mp (List.getElem_mem _),
    by rw [← hr0]
       exact (SimpleGraph.deleteEdges_adj.mp (path_adj_succ hpath (i := 0) (by omega))).1,
    fun hcon => path_ne_of_ne_index hpath (by omega) (by omega) (by omega) (hrn ▸ hcon),
    fun hcon => path_ne_of_ne_index hpath (by omega) (by omega) (by omega) (hr0 ▸ hcon),
    List.mem_rotate.mp (List.getElem_mem _), ?_,
    fun hcon => path_ne_of_ne_index hpath (by omega) (by omega) (by omega) (hrn ▸ hcon),
    fun hcon => path_ne_of_ne_index hpath (by omega) (by omega) (by omega) (hr0 ▸ hcon),
    hnbr a 1 (by omega) hau hav hA, hnbr b _ (by omega) hbu hbv hB,
    hab, fun hcon => hnadj ((hdel a b hau hav).mpr hcon)⟩
  have h' := (SimpleGraph.deleteEdges_adj.mp
    (path_adj_succ hpath (i := (C.rotate i).length - 2) (by omega))).1
  rw [getElem_congr_idx (C.rotate i) (a := (C.rotate i).length - 2 + 1)
    (b := (C.rotate i).length - 1) (by omega) (by omega) (by omega), hrn] at h'
  exact h'.symm

omit [Fintype V] [DecidableEq V] in
/-- A singleton is anticonnected. -/
private theorem anticonnected_singleton {G : SimpleGraph V} (v : V) :
    AnticonnectedSet G ({v} : Set V) := fun p q =>
  Subtype.ext (p.2.trans q.2.symm) ▸ SimpleGraph.Reachable.refl p

omit [DecidableEq V] [Fintype V] in
/-- The wheel center `z` does not belong to any subset of `A₁`. -/
private theorem z_notMem_of_subset_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) :
    z ∉ A := fun h => not_vertexComplete_of_mem_wheelSystemA _ (hAsub h) <| by
  rw [wheelSystemX_one_eq_pair]
  rintro w (rfl | rfl)
  · exact hws.adj 0 (by omega)
  · exact hws.adj 1 (by omega)

omit [DecidableEq V] [Fintype V] in
/-- No vertex of the hub `Y` belongs to any subset of `A₁`. -/
private theorem hub_notMem_of_subset_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) {w : V} (hw : w ∈ Y) :
    w ∉ A := fun h => not_vertexComplete_of_mem_wheelSystemA _ (hAsub h) <| by
  rw [wheelSystemX_one_eq_pair]
  rintro v (rfl | rfl)
  · exact (hHyp.complete_x0 w hw).symm
  · exact (hHyp.complete_x1 w hw).symm

omit [DecidableEq V] [Fintype V] in
/-- A strip `(A ∪ {x 2}, W)` with `z` and `x 1` complete to `W` and `x 2`, `f₁` not `W`-complete
contains a vertex of `W` anticomplete to `A`. -/
private theorem exists_anticomplete_in_A_of_strip_hub [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1) (hAconn : ConnectedSet G A)
    {f : V} (hfA : f ∈ A) (hfadj : G.Adj (x 2) f)
    {f₁ : V} (hf₁A : f₁ ∈ A) (hf₁adj : G.Adj (x 1) f₁)
    (hf₁uniq : ∀ a ∈ A, G.Adj (x 1) a → a = f₁)
    (hx2x1 : ¬ G.Adj (x 2) (x 1)) (hx2f₁ : ¬ G.Adj (x 2) f₁)
    {W : Set V} (hWanti : AnticonnectedSet G W)
    (hdisjW : ∀ w ∈ W, w ∉ A ∧ w ≠ z ∧ w ≠ x 1 ∧ w ≠ x 2)
    (hzW : VertexComplete G z W) (hx1W : VertexComplete G (x 1) W)
    (hx2W : ¬ VertexComplete G (x 2) W) (hf₁W : ¬ VertexComplete G f₁ W) :
    ∃ w₀ ∈ W, ∀ a ∈ A, ¬ G.Adj w₀ a := by
  have := Fintype.ofFinite V
  classical
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzAdjA : ∀ w ∈ A, ¬ G.Adj z w := fun w hw => wheelSystemA_no_z _ (hAsub hw)
  have hx2A : x 2 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hzx 2 (by omega))
  have hx1A : x 1 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hzx 1 (by omega))
  have hzAmem : z ∉ A := z_notMem_of_subset_A1 hws hAsub
  have hx2nex1 : x 2 ≠ x 1 := fun h => by have := hws.inj 2 (by omega) 1 (by omega) h; omega
  have hFconn : ConnectedSet G (A ∪ ({x 2} : Set V)) :=
    connectedSet_union_singleton hAconn ⟨f, hfA, hfadj⟩
  have hFdiff : (A ∪ ({x 2} : Set V)) \ {x 2} = A := by
    ext w; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ => h.resolve_right hne, fun h => ⟨Or.inl h, fun hw => hx2A (hw ▸ h)⟩⟩
  have hp4 : IsPathFrom G (x 2 :: ([z, x 1] ++ [f₁])) (x 2) f₁ := by
    refine isPathFrom_cons_concat ⟨isPathList_pair (hzx 1 (by omega)), rfl, rfl⟩
      (hzx 2 (by omega)).symm hf₁adj.symm hx2f₁ (fun h => hx2A (h ▸ hf₁A)) ?_ ?_ ?_ ?_
    · intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact hmem.elim (fun h => (hzx 2 (by omega)).ne h.symm) hx2nex1
    · intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact hmem.elim (fun h => hzAmem (h ▸ hf₁A)) (fun h => hx1A (h ▸ hf₁A))
    · intro w hw hwz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      exact hw.elim (fun h => absurd h hwz) (fun h => h ▸ hx2x1)
    · intro w hw hw1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      exact hw.elim (fun h hc => hzAdjA f₁ hf₁A (h ▸ hc.symm)) (fun h => absurd h hw1)
  have hdisjFW : Disjoint (A ∪ ({x 2} : Set V)) W := Set.disjoint_left.mpr fun w hw hwW =>
    hw.elim (hdisjW w hwW).1 (fun h => (hdisjW w hwW).2.2.2 (Set.mem_singleton_iff.mp h))
  have ha₀F : {g ∈ A ∪ ({x 2} : Set V) | G.Adj z g} = ({x 2} : Set V) :=
    setOf_adj_eq_singleton_iff.mpr ⟨Or.inr rfl, hzx 2 (by omega), fun w hw hadj =>
      hw.elim (fun h => absurd hadj (hzAdjA w h)) id⟩
  have hb₀F : {g ∈ A ∪ ({x 2} : Set V) | G.Adj (x 1) g} = ({f₁} : Set V) :=
    setOf_adj_eq_singleton_iff.mpr ⟨Or.inl hf₁A, hf₁adj, fun w hw hadj =>
      hw.elim (fun h => hf₁uniq w h hadj)
        (fun h => absurd (Set.mem_singleton_iff.mp h ▸ hadj).symm hx2x1)⟩
  have hzFW : z ∉ (A ∪ ({x 2} : Set V)) ∪ W := fun h => h.elim
    (fun h1 => h1.elim hzAmem (fun h2 => (hzx 2 (by omega)).ne (Set.mem_singleton_iff.mp h2)))
    (fun h2 => (hdisjW z h2).2.1 rfl)
  have hx1FW : x 1 ∉ (A ∪ ({x 2} : Set V)) ∪ W := fun h => h.elim
    (fun h1 => h1.elim hx1A (fun h2 => hx2nex1 (Set.mem_singleton_iff.mp h2).symm))
    (fun h2 => (hdisjW (x 1) h2).2.2.1 rfl)
  obtain ⟨w₀, hw₀W, hw₀anti⟩ :=
    exists_anticomplete_of_strip G hG (A ∪ ({x 2} : Set V)) W
      hdisjFW hFconn hWanti z (x 1) (x 2) f₁ hzFW hx1FW
      (Or.inr rfl) (Or.inl hf₁A) hp4.1 hzW hx1W hx2W hf₁W ha₀F hb₀F (by rw [hFdiff]; exact hAconn)
  rw [hFdiff] at hw₀anti
  exact ⟨w₀, hw₀W, hw₀anti⟩

omit [DecidableEq V] [Fintype V] in
/-- If no vertex of `A` is `Y \ {y}`-complete, then `x 2` is `Y \ {y}`-complete and nonadjacent
to `y`. -/
private theorem third_term_complete_of_no_complete_in_A [Finite V] {G : SimpleGraph V}
    (hG : InF7 G) {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    (hnoY0 : ∀ a ∈ A, ¬ VertexComplete G a (Y \ {y})) :
    VertexComplete G (x 2) (Y \ {y}) ∧ ¬ G.Adj (x 2) y := by
  have := Fintype.ofFinite V
  classical
  have hx01 : ¬ G.Adj (x 0) (x 1) := x0_not_adj_x1 hws
  rcases third_term_complete_or_rim_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A
      hA with h | ⟨-, P', hP', hP'int, hcard⟩
  · exact h
  · exfalso
    have hne : ({e : Sym2 V | ∃ u ∈ P', ∃ v ∈ P', e = s(u, v) ∧
        EdgeComplete G (Y \ {y}) u v}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨_, u, hu, v, hv, _, hadjuv, hcu, hcv⟩ := hne
    have hkey : ∀ w ∈ P', VertexComplete G w (Y \ {y}) → w = x 0 ∨ w = x 1 := by
      intro w hw hwc
      by_contra hcon
      rw [not_or] at hcon
      exact hnoY0 w (hP'int w ((mem_interior_iff_of_pathFrom hP').mpr ⟨hw, hcon.1, hcon.2⟩)) hwc
    rcases hkey u hu hcu with h | h <;> rcases hkey v hv hcv with h' | h'
    · exact hadjuv.ne (h.trans h'.symm)
    · rw [h, h'] at hadjuv; exact hx01 hadjuv
    · rw [h, h'] at hadjuv; exact hx01 hadjuv.symm
    · exact hadjuv.ne (h.trans h'.symm)

omit [DecidableEq V] [Fintype V] in
/-- A hole `z :: x 2 :: (Q ++ [x 1])` with `z` complete to `Y` and no `Y \ {y}`-complete vertex
in `A` has a leap `{a, b} ⊆ Y` across `z-x 1` (since no hat in `Y` can avoid both `f₁` and `x 2`).
-/
private theorem exists_leap_pair_on_third_term_hole [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {f : V} {f₁ : V} (hf₁A : f₁ ∈ A)
    {Q : List V} (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A) (hQlen2 : 2 ≤ Q.length)
    (hC₁ : IsHoleList G (z :: x 2 :: (Q ++ [x 1])))
    {y : V} (hzY : VertexComplete G z Y)
    (hnoY0 : ∀ a ∈ A, ¬ VertexComplete G a (Y \ {y}))
    (hx2Y0 : VertexComplete G (x 2) (Y \ {y})) (hyf₁ : G.Adj f₁ y) :
    ∃ a ∈ Y, ∃ b ∈ Y, a ∉ z :: x 2 :: (Q ++ [x 1]) ∧ b ∉ z :: x 2 :: (Q ++ [x 1]) ∧
      (IsLeapForHole G (z :: x 2 :: (Q ++ [x 1])) z (x 1) a b ∨
        IsLeapForHole G (z :: x 2 :: (Q ++ [x 1])) (x 1) z a b) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, hYanti, _, hYx1, hYx2, _⟩ := hHyp
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hx1A : x 1 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hzx 1 (by omega))
  have hx2nex1 : x 2 ≠ x 1 := fun h => by have := hws.inj 2 (by omega) 1 (by omega) h; omega
  have hmemC₁ : ∀ w ∈ (z :: x 2 :: (Q ++ [x 1])), w = z ∨ w = x 2 ∨ w ∈ Q ∨ w = x 1 := by
    intro w hw; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw; tauto
  have hx2C₁ : x 2 ∈ (z :: x 2 :: (Q ++ [x 1])) := List.mem_cons_of_mem _ List.mem_cons_self
  have hx1C₁ : x 1 ∈ (z :: x 2 :: (Q ++ [x 1])) :=
    List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hf₁C₁ : f₁ ∈ (z :: x 2 :: (Q ++ [x 1])) :=
    List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_of_getLast?_eq_some hQ.2.2)))
  have hC₁len : 4 < holeLength (z :: x 2 :: (Q ++ [x 1])) := by
    simp only [holeLength, List.length_cons, List.length_append, List.length_nil]; omega
  have honly : ∀ w ∈ (z :: x 2 :: (Q ++ [x 1])), VertexComplete G w Y → w = z ∨ w = x 1 := by
    intro w hw hwc
    rcases hmemC₁ w hw with h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hwc) hYx2
    · exact absurd (fun v hv => hwc v hv.1) (hnoY0 w (hQA w h))
    · exact Or.inr h
  have hcX : ∀ w ∈ (z :: x 2 :: (Q ++ [x 1])), w ∉ Y := fun w hw hwY => by
    have ⟨hwz, _, hw1, hw2⟩ := hYsub w hwY
    rcases hmemC₁ w hw with h | h | h | h
    · exact hwz h
    · exact hw2 h
    · exact hub_notMem_of_subset_A1 hHyp hAsub hwY (hQA w h)
    · exact hw1 h
  rcases hat_or_leap_of_complete_edge G hBerge Y hYanti (z :: x 2 :: (Q ++ [x 1])) hC₁ hcX
      hC₁len z (x 1) List.mem_cons_self hx1C₁ (hzx 1 (by omega)) hzY hYx1 honly with
    ⟨h, hhY, _, _, _, _, _, _, hhatNo⟩ | ⟨a, haY, b, hbY, hleap⟩
  · exfalso
    by_cases hhy : h = y
    · exact hhatNo f₁ hf₁C₁ (fun hc => z_notMem_of_subset_A1 hws hAsub (hc ▸ hf₁A))
        (fun hc => hx1A (hc ▸ hf₁A)) (hhy ▸ hyf₁.symm)
    · exact hhatNo (x 2) hx2C₁ (fun hc => (hzx 2 (by omega)).ne hc.symm) hx2nex1
        (hx2Y0 h ⟨hhY, by simpa only [Set.mem_singleton_iff] using hhy⟩).symm
  · exact ⟨a, haY, b, hbY, fun h => hcX a h haY, fun h => hcX b h hbY, hleap⟩

omit [DecidableEq V] [Fintype V] in
/-- A hole `z :: x 2 :: (Q ++ [x 1])` with `z` complete to `Y` and no `Y \ {y}`-complete vertex
in `A` gives a leap vertex `d ∈ Y \ {y}` nonadjacent to `y` and anticomplete to `Q`, while `f₁` is
the only neighbour of `y` in `Q`. -/
private theorem exists_leap_vertex_on_third_term_hole [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {f : V} {f₁ : V} (hf₁A : f₁ ∈ A) (hf₁uniq : ∀ a ∈ A, G.Adj (x 1) a → a = f₁)
    (hx2x1 : ¬ G.Adj (x 2) (x 1))
    {Q : List V} (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A) (hQlen2 : 2 ≤ Q.length)
    (hC₁ : IsHoleList G (z :: x 2 :: (Q ++ [x 1])))
    {y : V} (hzY : VertexComplete G z Y)
    (hnoY0 : ∀ a ∈ A, ¬ VertexComplete G a (Y \ {y}))
    (hx2Y0 : VertexComplete G (x 2) (Y \ {y})) (hyf₁ : G.Adj f₁ y) :
    ∃ d ∈ Y \ {y}, ¬ G.Adj y d ∧
      (∀ w ∈ Q, G.Adj y w → w = f₁) ∧ (∀ w ∈ Q, ¬ G.Adj d w) := by
  have := Fintype.ofFinite V
  classical
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hx2A : x 2 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hzx 2 (by omega))
  have hx1A : x 1 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hzx 1 (by omega))
  have hzAmem : z ∉ A := z_notMem_of_subset_A1 hws hAsub
  have hx2nex1 : x 2 ≠ x 1 := fun h => by have := hws.inj 2 (by omega) 1 (by omega) h; omega
  have hmemC₁ : ∀ w ∈ (z :: x 2 :: (Q ++ [x 1])), w = z ∨ w = x 2 ∨ w ∈ Q ∨ w = x 1 := by
    intro w hw; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw; tauto
  have hnbrz : ∀ w ∈ (z :: x 2 :: (Q ++ [x 1])), G.Adj z w → w = x 2 ∨ w = x 1 := by
    intro w hw hadj
    rcases hmemC₁ w hw with h | h | h | h
    · exact absurd (h ▸ hadj) G.irrefl
    · exact Or.inl h
    · exact absurd hadj (wheelSystemA_no_z _ (hAsub (hQA w h)))
    · exact Or.inr h
  have hnbrx1 : ∀ w ∈ (z :: x 2 :: (Q ++ [x 1])), G.Adj (x 1) w → w = f₁ ∨ w = z :=
    fun w hw hadj => by
      rcases hmemC₁ w hw with h | h | h | h
      · exact Or.inr h
      · exact absurd (h ▸ hadj) (fun hc => hx2x1 hc.symm)
      · exact Or.inl (hf₁uniq w (hQA w h) hadj)
      · exact absurd (h ▸ hadj) G.irrefl
  obtain ⟨a, haY, b, hbY, haC₁, hbC₁, hleap⟩ :=
    exists_leap_pair_on_third_term_hole hBerge hws hHyp hAsub hf₁A hQ hQA hQlen2 hC₁
      hzY hnoY0 hx2Y0 hyf₁
  obtain ⟨c, d, hcY, hdY, hcd, hncd, hcnbr, hdnbr⟩ :
      ∃ c d : V, c ∈ Y ∧ d ∈ Y ∧ c ≠ d ∧ ¬ G.Adj c d ∧
        (∀ w ∈ (z :: x 2 :: (Q ++ [x 1])), G.Adj c w → w = z ∨ w = x 1 ∨ w = f₁) ∧
        (∀ w ∈ (z :: x 2 :: (Q ++ [x 1])), G.Adj d w → w = z ∨ w = x 1 ∨ w = x 2) := by
    rcases hleap with hl | hl
    · obtain ⟨s, t, hsC, hvs, hsu, -, htC, hut, -, htv, hAn, hBn, hab, hnab⟩ :=
        leap_pair hl haC₁ hbC₁
      have hs : s = f₁ := (hnbrx1 s hsC hvs).resolve_right hsu
      have ht : t = x 2 := (hnbrz t htC hut).resolve_right htv
      exact ⟨a, b, haY, hbY, hab, hnab,
        fun w hw hadj => (hAn w hw hadj).imp_right (fun h => h.imp_right (·.trans hs)),
        fun w hw hadj => (hBn w hw hadj).imp_right (fun h => h.imp_right (·.trans ht))⟩
    · obtain ⟨s, t, hsC, hvs, hsu, -, htC, hut, -, htv, hAn, hBn, hab, hnab⟩ :=
        leap_pair hl haC₁ hbC₁
      have hs : s = x 2 := (hnbrz s hsC hvs).resolve_right hsu
      have ht : t = f₁ := (hnbrx1 t htC hut).resolve_right htv
      exact ⟨b, a, hbY, haY, hab.symm, fun hc => hnab hc.symm,
        fun w hw hadj => (hBn w hw hadj).elim (Or.inr ∘ Or.inl)
          (fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inr (h2.trans ht)))),
        fun w hw hadj => (hAn w hw hadj).elim (Or.inr ∘ Or.inl)
          (fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inr (h2.trans hs))))⟩
  have hcy : c = y := by
    by_contra hcne
    rcases hcnbr (x 2) (List.mem_cons_of_mem _ List.mem_cons_self)
        (hx2Y0 c ⟨hcY, by simpa only [Set.mem_singleton_iff] using hcne⟩).symm with h | h | h
    · exact (hzx 2 (by omega)).ne h.symm
    · exact hx2nex1 h
    · exact hx2A (h ▸ hf₁A)
  have hdney : d ≠ y := fun h => hcd (hcy.trans h.symm)
  refine ⟨d, ⟨hdY, by simpa only [Set.mem_singleton_iff] using hdney⟩, hcy ▸ hncd, ?_, ?_⟩
  · intro w hw hadj
    have hwC₁ : w ∈ z :: x 2 :: (Q ++ [x 1]) :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
    rcases hcnbr w hwC₁ (hcy.symm ▸ hadj) with h | h | h
    · exact absurd (h ▸ hQA w hw) hzAmem
    · exact absurd (h ▸ hQA w hw) hx1A
    · exact h
  · intro w hw hadj
    have hwC₁ : w ∈ z :: x 2 :: (Q ++ [x 1]) :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
    rcases hdnbr w hwC₁ hadj with h | h | h
    · exact hzAmem (h ▸ hQA w hw)
    · exact hx1A (h ▸ hQA w hw)
    · exact hx2A (h ▸ hQA w hw)

omit [DecidableEq V] [Fintype V] in
/-- Combining `y`, `Q.reverse`, `x 2`, and `d` gives an induced odd path from `y` to `d`. -/
private theorem isPathFrom_y_Qrev_x2_d [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {f : V} (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    {f₁ : V} {Q : List V} (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A)
    (hC₁ : IsHoleList G (z :: x 2 :: (Q ++ [x 1])))
    {y : V} (hyY : y ∈ Y) (hyf₁ : G.Adj f₁ y) (hx2ny : ¬ G.Adj (x 2) y)
    {d : V} (hdY : d ∈ Y) (hdney : d ≠ y) (hydny : ¬ G.Adj y d) (hdx2 : G.Adj d (x 2))
    (hynbr : ∀ w ∈ Q, G.Adj y w → w = f₁) (hdnbrQ : ∀ w ∈ Q, ¬ G.Adj d w) :
    IsPathFrom G (y :: ((Q.reverse ++ [x 2]) ++ [d])) y d ∧
    Odd (pathLength (y :: ((Q.reverse ++ [x 2]) ++ [d]))) := by
  have hx2A : x 2 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hws.adj 2 (by omega))
  have hR1 : IsPathFrom G (Q.reverse ++ [x 2]) f₁ (x 2) :=
    isPathFrom_concat (isPathFrom_reverse hQ) hfadj
      (fun h => hx2A (hQA _ (List.mem_reverse.mp h)))
      (fun w hw hwf hadj => hwf (hfuniq w (hQA w (List.mem_reverse.mp hw)) hadj))
  have hdR1 : d ∉ Q.reverse ++ [x 2] := fun h => (List.mem_append.mp h).elim
    (fun h1 => hub_notMem_of_subset_A1 hHyp hAsub hdY (hQA _ (List.mem_reverse.mp h1)))
    (fun h2 => (hHyp.1 d hdY).2.2.2 (List.mem_singleton.mp h2))
  have hR2 : IsPathFrom G ((Q.reverse ++ [x 2]) ++ [d]) f₁ d :=
    isPathFrom_concat hR1 hdx2 hdR1 fun w hw hw2 hadj => (List.mem_append.mp hw).elim
      (fun h1 => hdnbrQ w (List.mem_reverse.mp h1) hadj) (fun h2 => hw2 (List.mem_singleton.mp h2))
  have hyR2 : y ∉ (Q.reverse ++ [x 2]) ++ [d] := fun h => (List.mem_append.mp h).elim
    (fun h1 => (List.mem_append.mp h1).elim
      (fun h2 => hub_notMem_of_subset_A1 hHyp hAsub hyY (hQA _ (List.mem_reverse.mp h2)))
      (fun h2 => (hHyp.1 y hyY).2.2.2 (List.mem_singleton.mp h2)))
    (fun h1 => hdney (List.mem_singleton.mp h1).symm)
  have hpathfin : IsPathFrom G (y :: ((Q.reverse ++ [x 2]) ++ [d])) y d :=
    isPathFrom_cons hR2 hyf₁.symm hyR2 fun w hw hwf₁ hadj => (List.mem_append.mp hw).elim
      (fun h1 => (List.mem_append.mp h1).elim
        (fun h2 => hwf₁ (hynbr w (List.mem_reverse.mp h2) hadj))
        (fun h2 => hx2ny (List.mem_singleton.mp h2 ▸ hadj).symm))
      (fun h1 => hydny (List.mem_singleton.mp h1 ▸ hadj))
  refine ⟨hpathfin, ?_⟩
  obtain ⟨m, hm⟩ := hBerge.even_of_isHoleList hC₁
  simp only [holeLength, pathLength, List.length_cons, List.length_append, List.length_nil,
    List.length_reverse] at hm ⊢
  exact ⟨m - 1, by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- A leap vertex `d ∈ Y \ {y}` nonadjacent to `y` and anticomplete to `Q` forms an odd path from
`y` to `d` through `Q.reverse` and `x 2`, contradicting `InF5 G` with `{x 0, x 1}`. -/
private theorem false_of_odd_path_y_to_d [Finite V] {G : SimpleGraph V} (hInF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {f : V} (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    {f₁ : V} (hx2x0 : ¬ G.Adj (x 2) (x 0))
    {Q : List V} (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A) (hQlen2 : 2 ≤ Q.length)
    (hC₁ : IsHoleList G (z :: x 2 :: (Q ++ [x 1])))
    {y : V} (hyY : y ∈ Y) (hyf₁ : G.Adj f₁ y) (hx2ny : ¬ G.Adj (x 2) y)
    {d : V} (hdY : d ∈ Y) (hdney : d ≠ y) (hydny : ¬ G.Adj y d) (hdx2 : G.Adj d (x 2))
    (hynbr : ∀ w ∈ Q, G.Adj y w → w = f₁) (hdnbrQ : ∀ w ∈ Q, ¬ G.Adj d w) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hx0A : x 0 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hzx 0 (by omega))
  have hx1A : x 1 ∉ A := fun h => wheelSystemA_no_z _ (hAsub h) (hzx 1 (by omega))
  have ⟨_, hyx0, hyx1, _⟩ := hYsub y hyY
  have ⟨_, hdx0, hdx1, _⟩ := hYsub d hdY
  have hx2nex1 : x 2 ≠ x 1 := fun h => by have := hws.inj 2 (by omega) 1 (by omega) h; omega
  have hx2nex0 : x 2 ≠ x 0 := fun h => by have := hws.inj 2 (by omega) 0 (by omega) h; omega
  have hx1nex0 : x 1 ≠ x 0 := fun h => by have := hws.inj 1 (by omega) 0 (by omega) h; omega
  obtain ⟨hpathfin, hpathodd⟩ := isPathFrom_y_Qrev_x2_d hInF5.isBerge hws hHyp hAsub hfadj hfuniq
    hQ hQA hC₁ hyY hyf₁ hx2ny hdY hdney hydny hdx2 hynbr hdnbrQ
  have hplenfin : pathLength (y :: ((Q.reverse ++ [x 2]) ++ [d])) = Q.length + 2 := by
    rw [pathLength.eq_1]
    simp only [List.length_cons, List.length_append, List.length_nil, List.length_reverse]; omega
  have hmemfin : ∀ w ∈ (y :: ((Q.reverse ++ [x 2]) ++ [d])),
      w = y ∨ w ∈ Q ∨ w = x 2 ∨ w = d := fun w hw => by
    rcases List.mem_cons.mp hw with h | h
    · exact Or.inl h
    rcases List.mem_append.mp h with h | h
    · exact (List.mem_append.mp h).elim (fun h1 => Or.inr (Or.inl (List.mem_reverse.mp h1)))
        (fun h2 => Or.inr (Or.inr (Or.inl (List.mem_singleton.mp h2))))
    · exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mp h)))
  have hX01 : AnticonnectedSet G ({x 0, x 1} : Set V) := by
    have hset : ({x 0, x 1} : Set V) = ({x 0} : Set V) ∪ {x 1} := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    rw [hset]
    refine connectedSet_union_singleton (anticonnected_singleton (G := G) (x 0)) ⟨x 0, rfl, ?_⟩
    rw [SimpleGraph.compl_adj]; exact ⟨hx1nex0, fun h => x0_not_adj_x1 hws h.symm⟩
  have hXP : ({x 0, x 1} : Set V) ⊆ {v : V | v ∈ y :: ((Q.reverse ++ [x 2]) ++ [d])}ᶜ := by
    intro w hw hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> rcases hmemfin _ hmem with h | h | h | h
    · exact hyx0 h.symm
    · exact hx0A (hQA _ h)
    · exact hx2nex0 h.symm
    · exact hdx0 h.symm
    · exact hyx1 h.symm
    · exact hx1A (hQA _ h)
    · exact hx2nex1 h.symm
    · exact hdx1 h.symm
  have hcomp : ∀ u ∈ Y, VertexComplete G u ({x 0, x 1} : Set V) := fun u hu w hw => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact (hYx0 u hu).symm
    · exact (hYx1 u hu).symm
  rcases complete_edge_or_short_of_odd_path G hInF5 (y :: ((Q.reverse ++ [x 2]) ++ [d])) y d
      hpathfin hpathodd ({x 0, x 1} : Set V) hXP hX01 (hcomp y hyY) (hcomp d hdY) with
    ⟨u, hu, v, hv, hedge⟩ | ⟨hl3, -⟩
  · have hends : ∀ w ∈ (y :: ((Q.reverse ++ [x 2]) ++ [d])),
        VertexComplete G w ({x 0, x 1} : Set V) → w = y ∨ w = d := fun w hw hwc => by
      rcases hmemfin w hw with h | h | h | h
      · exact Or.inl h
      · exact (not_vertexComplete_of_mem_wheelSystemA _ (hAsub (hQA w h))
          (by rw [wheelSystemX_one_eq_pair]; exact hwc)).elim
      · exact absurd (h ▸ hwc (x 0) (Set.mem_insert _ _)) hx2x0
      · exact Or.inr h
    rcases hends u hu hedge.2.1 with rfl | rfl <;> rcases hends v hv hedge.2.2 with rfl | rfl
    · exact G.irrefl hedge.1
    · exact hydny hedge.1
    · exact hydny hedge.1.symm
    · exact G.irrefl hedge.1
  · rw [hplenfin] at hl3; omega

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P` be a path from `x₀` to `x₁` with interior in `A` and at least three vertices,
such that `x₂` is `Y₀`-complete or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete
interior vertices. Let `f ∉ P` be the only neighbour of `x₂` in `A`, with `A \ {f}` connected. Let
`f₁ ≠ f` be the only neighbour of `x₁` in `A`, let `Q` be a path from `f` to `f₁` inside `A`, and
suppose `z-x₂-Q-x₁-z` is a hole. Then `z` is not `Y₀`-complete, `x₂` is `Y₀`-complete, and `x₂` is
not adjacent to `y`. -/
theorem third_term_complete_of_hole [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ :
    Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (P : List V) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hchoice : VertexComplete G (x 2) (Y \ {y}) ∨
      (IsWheel G (z :: P) (Y \ {y}) ∧
        ∃ c ∈ interior P, ∃ d ∈ interior P, c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})))
    (f : V) (hfA : f ∈ A) (hfC : f ∉ P)
    (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    (f₁ : V) (hf₁A : f₁ ∈ A) (hf₁adj : G.Adj (x 1) f₁)
    (hf₁uniq : ∀ a ∈ A, G.Adj (x 1) a → a = f₁)
    (hff₁ : f ≠ f₁)
    (Q : List V) (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A)
    (hC₁ : IsHoleList G (z :: x 2 :: (Q ++ [x 1]))) :
    ¬ VertexComplete G z (Y \ {y}) ∧
      VertexComplete G (x 2) (Y \ {y}) ∧ ¬ G.Adj (x 2) y := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hInF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hInF5
  have ⟨hYsub, hYanti, hYx0, hYx1, hYx2, _⟩ := hHyp
  have ⟨hAsub, hAconn, _, _, _, _, ⟨ay, hayA, hyay⟩⟩ := hA
  have hYA : ∀ w ∈ Y, w ∉ A := by
    intro w hw h
    refine not_vertexComplete_of_mem_wheelSystemA _ (hAsub h) ?_
    rw [wheelSystemX_one_eq_pair]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact (hYx0 w hw).symm
    · exact (hYx1 w hw).symm
  obtain ⟨hx2x0, hx2x1⟩ := not_adj_third_term_first_two G hG z A₀ hframe x hws Y hHyp ih y hyY hyz
    hY0 A hA hAmin hcex P hP hPint hPlen hchoice f hfA hfC hfadj hfuniq
  have hQpos : 0 < Q.length := path_length_pos hQ.1
  have hQ0f : Q[0]'hQpos = f := getElem_zero_of_head? hQ.2.1 hQpos
  have hQlastf₁ : Q[Q.length - 1]'(by omega) = f₁ :=
    getElem_last_of_getLast? hQ.2.2 hQpos
  have hQlen2 : 2 ≤ Q.length := by
    by_contra hc
    refine hff₁ ?_
    rw [← hQ0f, ← hQlastf₁]
    exact getElem_congr_idx Q hQpos (by omega) (by omega)
  have hx2f₁ : ¬ G.Adj (x 2) f₁ := fun h => hff₁ (hfuniq f₁ hf₁A h).symm
  have hznot : ¬ VertexComplete G z (Y \ {y}) := by
    intro hzY0
    have hzY : VertexComplete G z Y := by
      intro w hw
      by_cases hwy : w = y
      · rw [hwy]; exact hyz.symm
      · exact hzY0 w ⟨hw, by simpa using hwy⟩
    -- Since `f₁` is the last interior vertex of `P`, `f₁` is not `Y`-complete.
    have hn2 : P.length - 2 < P.length := by omega
    have hn1 : P.length - 1 < P.length := by omega
    have hP0 : P[0]'(by omega) = x 0 := getElem_zero_of_head? hP.2.1 (by omega)
    have hPn : P[P.length - 1]'hn1 = x 1 := getElem_last_of_getLast? hP.2.2 (by omega)
    have hadjn : G.Adj (P[P.length - 2]'hn2) (P[P.length - 1]'hn1) := by
      have h := path_adj_succ hP.1 (i := P.length - 2) (by omega)
      have hidx : P[P.length - 2 + 1]'(by omega) = P[P.length - 1]'hn1 :=
        getElem_congr_idx _ _ _ (by omega)
      rwa [hidx] at h
    have hpnint : (P[P.length - 2]'hn2) ∈ interior P := by
      rw [mem_interior_iff_of_pathFrom hP]
      refine ⟨List.getElem_mem _, ?_, ?_⟩
      · rw [← hP0]; exact path_ne_of_ne_index hP.1 hn2 (by omega) (by omega)
      · rw [← hPn]; exact path_ne_of_ne_index hP.1 hn2 hn1 (by omega)
    have hpnf₁ : (P[P.length - 2]'hn2) = f₁ :=
      hf₁uniq _ (hPint _ hpnint) (by rw [← hPn]; exact hadjn.symm)
    have ⟨_, hrim, _⟩ := rim_path_complete_vertices G hG z A₀ x hws Y hHyp ih y hyY hyz hY0
      A hA hcex P hP hPint hPlen
    have hf₁notY : ¬ VertexComplete G f₁ Y := by
      intro hc
      refine hrim hzY (P.length - 2) (by omega) ⟨path_adj_succ hP.1 (by omega), hpnf₁.symm ▸ hc, ?_⟩
      have hidx : P[P.length - 2 + 1]'(by omega) = P[P.length - 1]'hn1 :=
        getElem_congr_idx _ _ _ (by omega)
      rw [hidx, hPn]
      exact hYx1
    -- Apply the strip lemma to `Y` to find `w₀ ∈ Y \ {y}` anticomplete to `A`.
    obtain ⟨w₀, hw₀Y, hw₀anti⟩ := exists_anticomplete_in_A_of_strip_hub hG hws hAsub hAconn
      hfA hfadj hf₁A hf₁adj hf₁uniq hx2x1 hx2f₁ hYanti
      (fun w hw => let ⟨h1, _, h3, h4⟩ := hYsub w hw; ⟨hYA w hw, h1, h3, h4⟩)
      hzY hYx1 hYx2 hf₁notY
    have hw₀ney : w₀ ≠ y := fun h => hw₀anti ay hayA (h ▸ hyay)
    have hw₀Y0 : w₀ ∈ Y \ {y} := ⟨hw₀Y, by simpa using hw₀ney⟩
    have hnoY0 : ∀ a ∈ A, ¬ VertexComplete G a (Y \ {y}) := fun a haA hac =>
      hw₀anti a haA (hac w₀ hw₀Y0).symm
    obtain ⟨hx2Y0, hx2ny⟩ := third_term_complete_of_no_complete_in_A hG hframe hws hHyp ih
      hyY hyz hY0 hA hnoY0
    -- Apply the strip lemma to `{y}` to deduce `G.Adj f₁ y`.
    have hyf₁ : G.Adj f₁ y := by
      by_contra hnadj
      have ⟨hyz', _, hyx1, hyx2⟩ := hYsub y hyY
      obtain ⟨w₁, hw₁, hw₁anti⟩ := exists_anticomplete_in_A_of_strip_hub hG hws hAsub hAconn
        hfA hfadj hf₁A hf₁adj hf₁uniq hx2x1 hx2f₁ (anticonnected_singleton y)
        (fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact ⟨hYA y hyY, hyz', hyx1, hyx2⟩)
        (fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact hyz.symm)
        (fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact hYx1 y hyY)
        (fun hc => hx2ny (hc y rfl)) (fun hc => hnadj (hc y rfl))
      rw [Set.mem_singleton_iff.mp hw₁] at hw₁anti
      exact hw₁anti ay hayA hyay
    -- A leap on `C₁` gives `d ∈ Y \ {y}` and an odd path `y-f₁-Q-f-x₂-d`.
    obtain ⟨d, hdY0, hydny, hynbr, hdnbrQ⟩ :=
      exists_leap_vertex_on_third_term_hole hBerge hws hHyp hAsub hf₁A hf₁uniq hx2x1
        hQ hQA hQlen2 hC₁ hzY hnoY0 hx2Y0 hyf₁
    exact false_of_odd_path_y_to_d hInF5 hws hHyp hAsub hfadj hfuniq hx2x0
      hQ hQA hQlen2 hC₁ hyY hyf₁ hx2ny hdY0.1 hdY0.2 hydny (hx2Y0 d hdY0).symm hynbr hdnbrQ
  -- Deduce the remaining two conclusions from `z` not being `Y \ {y}`-complete.
  rcases third_term_complete_or_rim_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
      with ⟨h1, h2⟩ | ⟨hzY, -⟩
  · exact ⟨hznot, h1, h2⟩
  · exact absurd (fun w hw => hzY w hw.1) hznot

end PaperLib.PerfectGraph
