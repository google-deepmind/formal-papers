/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.MaximalSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.OddBanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.CompleteVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.NotLooseOddPath
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Adjacent stars that miss `Q`

This file starts the proof that no edge joins two stars that both miss part of `Q`. Such stars are
joined by an odd antipath through `Q`. Each of them has a neighbour in the interior of the banister.
The middle class `C` is empty, so every rung is an edge.

## Main results

* `odd_antipath_of_adj_stars`: the antipath is odd
* `C_eq_empty_of_adj_stars`: the middle class is empty
* `rung_is_edge`: every rung is an edge
* `exists_interior_neighbour_of_leftStar`: the left star sees the banister interior
* `exists_interior_neighbour_of_rightStar`: the right star sees the banister interior

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-! ## Generic bookkeeping -/

/-- A path whose two ends are adjacent has length `1`. -/
private theorem pathLength_one_of_ends_adj {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hadj : G.Adj a b) : pathLength p = 1 := by
  have hpos : 0 < p.length := path_length_pos hp.isPathList
  have h0 : p[0]'hpos = a := getElem_zero_of_head? hp.head?_eq hpos
  have hl : p[p.length - 1]'(by omega) = b := getElem_last_of_getLast? hp.getLast?_eq hpos
  have hkey := (path_adj_iff hp.isPathList hpos (by omega : p.length - 1 < p.length)).mp
    (by rw [h0, hl]; exact hadj)
  have := pathLength.eq_1 p
  omega

/-- Every vertex of a rung lies in `A ∪ B ∪ C`. -/
theorem rung_vertex_mem_strip {G : SimpleGraph V} {A C B : Set V} {a b : V} {R : List V}
    (hrung : IsRungOfStrip G A C B a R b) : ∀ w ∈ R, w ∈ A ∪ B ∪ C := by
  classical
  intro w hw
  by_cases hwa : w = a
  · exact Or.inl (Or.inl (hwa ▸ hrung.left_mem))
  by_cases hwb : w = b
  · exact Or.inl (Or.inr (hwb ▸ hrung.right_mem))
  · exact Or.inr (hrung.interior_mem w
      ((mem_interior_iff_of_pathFrom hrung.isPathFrom).mpr ⟨hw, hwa, hwb⟩))

/-! ## The antipath `u-q₁-⋯-q_k-v` -/

/-- If `Q` is anticonnected and `u` and `v` each have a nonneighbour in `Q`, then there is an
antipath from `u` to `v` with interior in `Q`. Here `u` and `v` may lie in `Q`. -/
theorem exists_antipath_through {G : SimpleGraph V} {Q : Set V} (hQ : AnticonnectedSet G Q)
    {u v : V} (hu : ∃ x ∈ Q, ¬ G.Adj u x) (hv : ∃ x ∈ Q, ¬ G.Adj v x) :
    ∃ q : List V, IsAntipathFrom G q u v ∧ ∀ z ∈ interior q, z ∈ Q := by
  classical
  have key : ∀ (P : Set V) (w : V), ConnectedSet Gᶜ P → (∃ x ∈ P, ¬ G.Adj w x) →
      ConnectedSet Gᶜ (P ∪ {w}) := by
    intro P w hP hw
    by_cases hwP : w ∈ P
    · have hPw : P ∪ {w} = P := by
        ext y
        simp only [Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro (hy | rfl); · exact hy
          · exact hwP
        · exact Or.inl
      rw [hPw]; exact hP
    · obtain ⟨x, hxP, hwx⟩ := hw
      refine connectedSet_union_singleton hP ⟨x, hxP, ?_⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨fun he => hwP (he ▸ hxP), hwx⟩
  have h1 : ConnectedSet Gᶜ (Q ∪ {u}) := key Q u hQ hu
  have h2 : ConnectedSet Gᶜ ((Q ∪ {u}) ∪ {v}) := by
    refine key _ v h1 ?_
    obtain ⟨x, hxQ, hvx⟩ := hv
    exact ⟨x, Or.inl hxQ, hvx⟩
  obtain ⟨q, hq, hqmem⟩ := exists_isPathFrom_of_connected (G := Gᶜ) h2 (Or.inl (Or.inr rfl))
    (Or.inr rfl)
  refine ⟨q, hq, ?_⟩
  intro z hz
  rw [mem_interior_iff_of_pathFrom hq] at hz
  obtain ⟨hzq, hzu, hzv⟩ := hz
  rcases hqmem z hzq with h | h
  · rcases h with h | h
    · exact h
    · exact absurd h hzu
  · exact absurd h hzv

/-! ## The parity of the antipath -/

/-- In the setting for a 2-breaker, let `u` be a left star and `v` a right star that are adjacent.
Then every antipath from `u` to `v` with interior in `Q` has odd length. Together with a step it
would otherwise close an odd antihole. -/
theorem odd_antipath_of_adj_stars [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ :
    List V}
    {Q : Set V}
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {u v : V} (huv : G.Adj u v)
    (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    {q : List V} (hq : IsAntipathFrom G q u v) (hqint : ∀ z ∈ interior q, z ∈ Q) :
    Odd (pathLength q) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨a, haA⟩ := h.strip_stepConnected.nonempty.1
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, -⟩ :=
    h.strip_stepConnected.exists_step a (Or.inl (Or.inl haA))
  have hABd : Disjoint A B := h.strip_stepConnected.disjoint.1
  have ha₁A : a₁ ∈ A := hstep.rung₁.left_mem
  have hb₁B : b₁ ∈ B := hstep.rung₁.right_mem
  have ha₂A : a₂ ∈ A := hstep.rung₂.left_mem
  have hb₂B : b₂ ∈ B := hstep.rung₂.right_mem
  have ha₁R₁ : a₁ ∈ R₁ := (isPathFrom_ends_mem hstep.rung₁.isPathFrom).1
  have hb₂R₂ : b₂ ∈ R₂ := (isPathFrom_ends_mem hstep.rung₂.isPathFrom).2
  have ha₁b₁ : a₁ ≠ b₁ := fun he => Set.disjoint_left.mp hABd ha₁A (he ▸ hb₁B)
  have ha₂b₂ : a₂ ≠ b₂ := fun he => Set.disjoint_left.mp hABd ha₂A (he ▸ hb₂B)
  have ha₁b₂ne : a₁ ≠ b₂ := fun he => Set.disjoint_left.mp hABd ha₁A (he ▸ hb₂B)
  -- the two rungs of a step meet only in the stepped edges, so `a₁` and `b₂` are nonadjacent
  have ha₁b₂ : ¬ G.Adj a₁ b₂ := by
    intro hadj
    rcases (hstep.adj_iff a₁ ha₁R₁ b₂ hb₂R₂).mp hadj with ⟨-, he⟩ | ⟨he, -⟩
    · exact ha₂b₂ he.symm
    · exact ha₁b₁ he
  have ha₁Q : VertexComplete G a₁ Q := vertexComplete_of_mem_end_classes h a₁ (Or.inl ha₁A)
  have hb₂Q : VertexComplete G b₂ Q := vertexComplete_of_mem_end_classes h b₂ (Or.inr hb₂B)
  -- `u` is `A`-complete and anticomplete to `B ∪ C`; `v` is `B`-complete and anticomplete
  -- to `A ∪ C`
  have hua₁ : G.Adj u a₁ := hu.complete a₁ ha₁A
  have hvb₂ : G.Adj v b₂ := hv.complete b₂ hb₂B
  have hub₂ : ¬ G.Adj u b₂ := hu.anticomplete b₂ (Or.inl hb₂B)
  have hva₁ : ¬ G.Adj v a₁ := hv.anticomplete a₁ (Or.inl ha₁A)
  have huS : u ∉ A ∪ B ∪ C := hu.notMem
  have hvS : v ∉ A ∪ B ∪ C := hv.notMem
  have ha₁u : a₁ ≠ u := fun he => huS (he ▸ Or.inl (Or.inl ha₁A))
  have ha₁v : a₁ ≠ v := fun he => hvS (he ▸ Or.inl (Or.inl ha₁A))
  have hb₂u : b₂ ≠ u := fun he => huS (he ▸ Or.inl (Or.inr hb₂B))
  have hb₂v : b₂ ≠ v := fun he => hvS (he ▸ Or.inl (Or.inr hb₂B))
  have ha₁Qnot : a₁ ∉ Q := h.not_mem_Q_of_mem_strip a₁ (Or.inl (Or.inl ha₁A))
  have hb₂Qnot : b₂ ∉ Q := h.not_mem_Q_of_mem_strip b₂ (Or.inl (Or.inr hb₂B))
  have ha₁q : a₁ ∉ q := by
    intro hm
    exact ha₁Qnot (hqint a₁ ((mem_interior_iff_of_pathFrom hq).mpr ⟨hm, ha₁u, ha₁v⟩))
  have hb₂q : b₂ ∉ q := by
    intro hm
    exact hb₂Qnot (hqint b₂ ((mem_interior_iff_of_pathFrom hq).mpr ⟨hm, hb₂u, hb₂v⟩))
  have hq3 : 3 ≤ q.length := three_le_length_of_antipath hq huv
  -- `a₁-b₂-u-q₁-⋯-q_k-v-a₁` is a hole of `Gᶜ`
  have hhole : IsHoleList Gᶜ (q ++ [a₁, b₂]) := by
    refine hole_of_path_add_edge (G := Gᶜ) hq (by omega) ?_ ?_ ?_ ?_ ?_ ha₁q hb₂q ?_
    · exact ⟨ha₁b₂ne, ha₁b₂⟩
    · exact ⟨fun he => ha₁v he.symm, fun hadj => hva₁ hadj⟩
    · exact ⟨fun he => hb₂u he.symm, fun hadj => hub₂ hadj⟩
    · exact fun hcadj => hcadj.2 hua₁
    · exact fun hcadj => hcadj.2 hvb₂
    · intro x hx hxu hxv
      have hxQ : x ∈ Q :=
        hqint x ((mem_interior_iff_of_pathFrom hq).mpr ⟨hx, hxu, hxv⟩)
      exact ⟨fun hcadj => hcadj.2 (ha₁Q x hxQ).symm, fun hcadj => hcadj.2 (hb₂Q x hxQ).symm⟩
  have heven := h.berge.even_of_isHoleList_compl hhole
  have hlen : holeLength (q ++ [a₁, b₂]) = pathLength q + 3 :=
    holeLength_add_edge a₁ b₂ (by omega)
  rw [hlen] at heven
  have := pathLength.eq_1 q
  rw [Nat.even_iff] at heven
  rw [Nat.odd_iff]
  omega

/-! ## Every `Q`-complete vertex sees `u` or `v` -/

/-- Every `Q`-complete vertex sees `u` or `v` when `u` and `v` are adjacent stars missing `Q`. -/
private theorem Qcomplete_adj_u_or_v [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V}
    {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {u v : V} (huv : G.Adj u v)
    (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (hunc : ¬ VertexComplete G u Q) (hvnc : ¬ VertexComplete G v Q)
    (w : V) (hw : VertexComplete G w Q) : G.Adj w u ∨ G.Adj w v := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hwu, hwv⟩ := hcon
  have hunQ : ∃ x ∈ Q, ¬ G.Adj u x := by
    by_contra hno
    push Not at hno
    exact hunc hno
  have hvnQ : ∃ x ∈ Q, ¬ G.Adj v x := by
    by_contra hno
    push Not at hno
    exact hvnc hno
  obtain ⟨q, hq, hqint⟩ := exists_antipath_through h.anticonnectedSet_Q hunQ hvnQ
  have hodd : Odd (pathLength q) := odd_antipath_of_adj_stars h huv hu hv hq hqint
  -- `w` is `Q`-complete and misses both ends, so `w-u-q-v-w` is an antihole and `q` is even
  have hwneu : w ≠ u := by
    rintro rfl; exact hunc hw
  have hwnev : w ≠ v := by
    rintro rfl; exact hvnc hw
  have heven : Even (pathLength q) :=
    even_pathLength_of_witness h.berge huv hw hwu hwv hwneu hwnev hq hqint
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- No vertex of `C` is `Q`-complete when adjacent left and right stars both miss `Q`. -/
private theorem no_Qcomplete_in_C [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V}
    {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {u v : V} (huv : G.Adj u v)
    (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (hunc : ¬ VertexComplete G u Q) (hvnc : ¬ VertexComplete G v Q) :
    ∀ w ∈ C, ¬ VertexComplete G w Q := by
  classical
  have := Fintype.ofFinite V
  intro w hwC hwQ
  rcases Qcomplete_adj_u_or_v h huv hu hv hunc hvnc w hwQ with hadj | hadj
  · exact hu.anticomplete w (Or.inr hwC) hadj.symm
  · exact hv.anticomplete w (Or.inr hwC) hadj.symm

/-! ## Every rung has length one, and `C = ∅` -/

/-- If no vertex of `C` is `Q`-complete, then the first rung of every step has length one. -/
private theorem rung_len_one [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V}
    {Q : Set V}
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) (hCnc : ∀ w ∈ C, ¬ VertexComplete G w Q)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    pathLength R₁ = 1 := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, hoddR₁, -⟩ :=
    formPrism_odd_of_step_banister G A C B a₀ b₀ a₁ b₁ a₂ b₂
      R₀ R₁ R₂ h.staircase hstep h.berge h.noPrism
  have hrung₁ := hstep.rung₁
  have hrung₂ := hstep.rung₂
  have hR₁path : IsPathFrom G R₁ a₁ b₁ := hrung₁.isPathFrom
  have ha₁A : a₁ ∈ A := hrung₁.left_mem
  have hb₁B : b₁ ∈ B := hrung₁.right_mem
  have ha₂A : a₂ ∈ A := hrung₂.left_mem
  have ha₂R₂ : a₂ ∈ R₂ := (isPathFrom_ends_mem hrung₂.isPathFrom).1
  have hR₁Q : ∀ x ∈ R₁, x ∉ Q :=
    fun x hx => h.not_mem_Q_of_mem_strip x (rung_vertex_mem_strip hrung₁ x hx)
  -- the interior of `R₁` lies in `C`, so no internal vertex is `Q`-complete
  have hncint : ∀ x ∈ R₁, x ≠ a₁ → x ≠ b₁ → ¬ VertexComplete G x Q := by
    intro x hx hxa hxb
    exact hCnc x (hrung₁.interior_mem x
      ((mem_interior_iff_of_pathFrom hR₁path).mpr ⟨hx, hxa, hxb⟩))
  by_contra hne
  have hnoedge : ¬ ∃ x ∈ R₁, ∃ y ∈ R₁, EdgeComplete G Q x y := by
    rintro ⟨x, hx, y, hy, hadj, hxc, hyc⟩
    have hx' : x = a₁ ∨ x = b₁ := by
      by_contra hc
      push Not at hc
      exact hncint x hx hc.1 hc.2 hxc
    have hy' : y = a₁ ∨ y = b₁ := by
      by_contra hc
      push Not at hc
      exact hncint y hy hc.1 hc.2 hyc
    have hab : G.Adj a₁ b₁ := by
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd hadj (G.irrefl)
      · exact hadj
      · exact hadj.symm
      · exact absurd hadj (G.irrefl)
    exact hne (pathLength_one_of_ends_adj hR₁path hab)
  obtain ⟨x, hxint, hadj⟩ :=
    exists_interior_adj_of_vertexComplete G h.berge Q h.anticonnectedSet_Q R₁ a₁ b₁ hR₁path hR₁Q
      hoddR₁ (vertexComplete_of_mem_end_classes h a₁ (Or.inl ha₁A))
          (vertexComplete_of_mem_end_classes h b₁ (Or.inr hb₁B))
      hnoedge a₂ (vertexComplete_of_mem_end_classes h a₂ (Or.inl ha₂A))
  obtain ⟨hxR₁, hxa, hxb⟩ := (mem_interior_iff_of_pathFrom hR₁path).mp hxint
  rcases (hstep.adj_iff x hxR₁ a₂ ha₂R₂).mp hadj.symm with ⟨he, -⟩ | ⟨he, -⟩
  · exact hxa he
  · exact hxb he

/-- If no vertex of `C` is `Q`-complete, then `C` is empty. -/
private theorem C_eq_empty [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    {Q : Set V}
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) (hCnc : ∀ w ∈ C, ¬ VertexComplete G w Q) :
    C = ∅ := by
  have := Fintype.ofFinite V
  classical
  have hACd : Disjoint A C := h.strip_stepConnected.disjoint.2.1
  have hBCd : Disjoint B C := h.strip_stepConnected.disjoint.2.2
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hwC
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hmem⟩ :=
    h.strip_stepConnected.exists_step w (Or.inr hwC)
  rcases hmem with hw | hw
  · have hlen : pathLength R₁ = 1 := rung_len_one h hCnc hstep
    rcases mem_of_pathLength_one hstep.rung₁.isPathFrom hlen w hw with rfl | rfl
    · exact Set.disjoint_left.mp hACd hstep.rung₁.left_mem hwC
    · exact Set.disjoint_left.mp hBCd hstep.rung₁.right_mem hwC
  · have hlen : pathLength R₂ = 1 := rung_len_one h hCnc (isStep_symm hstep)
    rcases mem_of_pathLength_one hstep.rung₂.isPathFrom hlen w hw with rfl | rfl
    · exact Set.disjoint_left.mp hACd hstep.rung₂.left_mem hwC
    · exact Set.disjoint_left.mp hBCd hstep.rung₂.right_mem hwC

/-- In the setting for a 2-breaker, if a left star and a right star are adjacent and neither is
complete to `Q`, then `C` is empty. -/
theorem C_eq_empty_of_adj_stars [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ :
    List V}
    {Q : Set V}
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {u v : V} (huv : G.Adj u v)
    (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (hunc : ¬ VertexComplete G u Q) (hvnc : ¬ VertexComplete G v Q) :
    C = ∅ :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  C_eq_empty h (no_Qcomplete_in_C h huv hu hv hunc hvnc)

/-! ## Strong maximality in the complement

A strongly maximal staircase is maximal, and either `C` is nonempty or no staircase of the
complement properly contains its vertex set. Once `C = ∅` is known, the second case applies, and
this is used to finish with a staircase of the complement. -/

/-- With `C = ∅`, strong maximality of `K` says outright that no staircase of `Gᶜ` properly
contains `V(S)`. -/
theorem no_compl_staircase [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) (hC : C = ∅) :
    ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R' : List V) (b₀' : V),
        IsStaircase Gᶜ A' C' B' a₀' R' b₀' ∧ (A ∪ B ∪ C) ⊂ (A' ∪ B' ∪ C') := by
  classical
  have := Fintype.ofFinite V
  rcases h.staircase_stronglyMaximal.2 with hne | hno
  · exact absurd (hC ▸ hne) (by simp)
  · exact hno

/-- If `C` is empty, every rung with distinct ends is a single edge. -/
theorem rung_is_edge {G : SimpleGraph V} {A C B : Set V} {a b : V} {R : List V}
    (hrung : IsRungOfStrip G A C B a R b) (hC : C = ∅) (hab : a ≠ b) :
    G.Adj a b ∧ R = [a, b] := by
  have hint : ∀ w ∈ interior R, w ∈ C := hrung.interior_mem
  have hpos : 0 < R.length := path_length_pos hrung.isPathFrom.isPathList
  have hlen : pathLength R = 1 := by
    by_contra hne
    have hlen2 : 2 ≤ R.length := by
      rcases Nat.lt_or_ge R.length 2 with h1 | h1
      · exfalso
        have := pathLength.eq_1 R
        have hR1 : R.length = 1 := by omega
        have ha : R[0]'hpos = a := getElem_zero_of_head? hrung.isPathFrom.head?_eq hpos
        have hb : R[R.length - 1]'(by omega) = b :=
          getElem_last_of_getLast? hrung.isPathFrom.getLast?_eq hpos
        refine hab ?_
        rw [← ha, ← hb]
        congr 1
        omega
      · exact h1
    have hplen : pathLength R = R.length - 1 := pathLength.eq_1 R
    have h1 : 1 < R.length := by omega
    exact absurd (hC ▸ hint (R[1]'h1)
      (getElem_mem_interior hrung.isPathFrom.isPathList h1 (by omega) (by omega)))
      (Set.notMem_empty _)
  have hR2 : R.length = 2 := by have := pathLength.eq_1 R; omega
  obtain ⟨c, d, hcd⟩ := length_eq_two hR2
  subst hcd
  have ha : c = a := by simpa using hrung.isPathFrom.head?_eq
  have hb : d = b := by simpa using hrung.isPathFrom.getLast?_eq
  subst ha; subst hb
  exact ⟨by simpa using path_adj_succ hrung.isPathFrom.isPathList (i := 0) (by simp), rfl⟩

/-! ## `u` has a neighbour in the interior of the banister -/

/-- `Q ∪ {v}` is anticonnected as soon as `v` has a nonneighbour in the anticonnected `Q`
(no `v ∉ Q` side condition: if `v ∈ Q` the union is `Q`). -/
private theorem anticonn_union_singleton {G : SimpleGraph V} {Q : Set V} (hQ : AnticonnectedSet G Q)
    {v : V} (hv : ∃ x ∈ Q, ¬ G.Adj v x) : AnticonnectedSet G (Q ∪ {v}) := by
  classical
  by_cases hvQ : v ∈ Q
  · have hQv : Q ∪ {v} = Q := by
      ext y
      simp only [Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (hy | rfl)
        · exact hy
        · exact hvQ
      · exact Or.inl
    rw [hQv]; exact hQ
  · obtain ⟨x, hxQ, hvx⟩ := hv
    refine connectedSet_union_singleton hQ ⟨x, hxQ, ?_⟩
    rw [SimpleGraph.compl_adj]
    exact ⟨fun he => hvQ (he ▸ hxQ), hvx⟩

/-- Extending a banister prefix `a₀-⋯-s` by an edge rung `b₁-a₁` gives an induced path
`b₁-a₁-a₀-⋯-s` of odd length when `iS` is odd. -/
private theorem isPathFrom_rung_banister_prefix [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {iS : ℕ} (hiS : iS < R₀.length) (hiS0 : 0 < iS) (hiSlast : iS < R₀.length - 1)
    (hoddS : Odd iS) {a₁ b₁ : V} (ha₁A : a₁ ∈ A) (hb₁B : b₁ ∈ B) (ha₁b₁ : G.Adj a₁ b₁) :
    let SS := (R₀.drop 0).take (iS - 0 + 1)
    IsPathFrom G (b₁ :: a₁ :: SS) b₁ (R₀[iS]'hiS) ∧
      Odd (pathLength (b₁ :: a₁ :: SS)) ∧
      (∀ x ∈ SS, ∃ (k : ℕ) (hk : k < R₀.length), k ≤ iS ∧ (R₀[k]'hk) = x) := by
  have := Fintype.ofFinite V
  classical
  intro SS
  have hSSlen : SS.length = iS - 0 + 1 := length_slice R₀ (by omega) hiS
  have hSSpath : IsPathFrom G SS a₀ (R₀[iS]'hiS) := by
    have hx := isPathFrom_slice h.isPathList_banister hiS0 hiS
    rwa [h.getElem_zero] at hx
  have hSSmem : ∀ x ∈ SS, ∃ (k : ℕ) (hk : k < R₀.length), k ≤ iS ∧ (R₀[k]'hk) = x := by
    intro x hx
    obtain ⟨k, hk, -, hki, hkx⟩ := (mem_slice_iff R₀ (by omega) hiS).mp hx
    exact ⟨k, hk, hki, hkx⟩
  have hSSsub : ∀ x ∈ SS, x ∈ R₀ := fun x hx => by
    obtain ⟨k, hk, -, hkx⟩ := hSSmem x hx; exact hkx ▸ List.getElem_mem hk
  have ha₁SS : a₁ ∉ SS := fun hm =>
    h.not_mem_banister_of_mem_strip a₁ (Or.inl (Or.inl ha₁A)) (hSSsub a₁ hm)
  have hP1 : IsPathFrom G (a₁ :: SS) a₁ (R₀[iS]'hiS) :=
    isPathFrom_cons hSSpath (h.isLeftStar_a₀.complete a₁ ha₁A).symm ha₁SS fun x hx hxa₀ hadj => by
      obtain ⟨k, hk, -, hkx⟩ := hSSmem x hx
      subst hkx
      have hk0 := (h.adj_mem_A_iff ha₁A k hk).mp hadj
      subst hk0
      exact hxa₀ h.getElem_zero
  have hb₁P1 : b₁ ∉ (a₁ :: SS) := fun hm => (List.mem_cons.mp hm).elim
    (fun he => ha₁b₁.ne he.symm)
    (fun hm' => h.not_mem_banister_of_mem_strip b₁ (Or.inl (Or.inr hb₁B)) (hSSsub b₁ hm'))
  have hP2 : IsPathFrom G (b₁ :: a₁ :: SS) b₁ (R₀[iS]'hiS) :=
    isPathFrom_cons hP1 ha₁b₁.symm hb₁P1 fun x hx hxa₁ hadj => by
      rcases List.mem_cons.mp hx with he | hx'
      · exact hxa₁ he
      · obtain ⟨k, hk, hki, hkx⟩ := hSSmem x hx'
        have := (h.adj_mem_B_iff hb₁B k hk).mp (hkx ▸ hadj)
        omega
  have hP2odd : Odd (pathLength (b₁ :: a₁ :: SS)) := by
    have := pathLength.eq_1 (b₁ :: a₁ :: SS)
    have : (b₁ :: a₁ :: SS).length = iS + 3 := by simp only [List.length_cons]; omega
    obtain ⟨m, hm⟩ := hoddS
    exact ⟨m + 1, by omega⟩
  exact ⟨hP2, hP2odd, hSSmem⟩

/-- In the setting for a 2-breaker, let `u` be a left star and `v` a right star, adjacent and
neither complete to `Q`. Then `u` has a neighbour in the interior of the banister. Otherwise a path
through `a₀` and a step would contradict the Roussel–Rubio lemma. -/
theorem exists_interior_neighbour_of_leftStar [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V}
    {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {u v : V}
    (huv : G.Adj u v) (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (hunc : ¬ VertexComplete G u Q) (hvnc : ¬ VertexComplete G v Q) :
    ∃ z ∈ interior R₀, G.Adj u z := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon
  push Not at hcon
  have hCempty : C = ∅ := C_eq_empty_of_adj_stars h huv hu hv hunc hvnc
  obtain ⟨iS, iT, hiS, hiT, hiS0, hiTlast, hlt, hsQ, htQ, hminS, hmaxT, hoddS, _⟩ :=
    exists_first_last_complete_of_twoBreakerSetup h
  set s : V := R₀[iS]'hiS with hsdef
  set t : V := R₀[iT]'hiT with htdef
  have hsint : s ∈ interior R₀ :=
    getElem_mem_interior h.isPathList_banister hiS (by omega) (by omega)
  have htint : t ∈ interior R₀ :=
    getElem_mem_interior h.isPathList_banister hiT (by omega) (by omega)
  have hsv : G.Adj s v := (Qcomplete_adj_u_or_v h huv hu hv hunc hvnc s hsQ).resolve_left
    fun hadj => hcon s hsint hadj.symm
  have htv : G.Adj t v := (Qcomplete_adj_u_or_v h huv hu hv hunc hvnc t htQ).resolve_left
    fun hadj => hcon t htint hadj.symm
  obtain ⟨bne, hbneB⟩ := h.strip_stepConnected.nonempty.2
  have hvR₀ : v ∉ R₀ := fun hmem => by
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hmem
    have h1 := (path_adj_iff h.isPathList_banister hj hiS).mp (hjv ▸ hsv.symm)
    have h2 := (path_adj_iff h.isPathList_banister hj hiT).mp (hjv ▸ htv.symm)
    exact h.interior_anticomplete_strip
      (hjv ▸ getElem_mem_interior h.isPathList_banister hj (by omega) (by omega))
      (Or.inl (Or.inr hbneB)) (hv.complete bne hbneB)
  obtain ⟨aA, haA⟩ := h.strip_stepConnected.nonempty.1
  obtain ⟨a₁, R₁, b₁, hrung, -⟩ := h.strip_stepConnected.exists_rung aA (Or.inl (Or.inl haA))
  have ha₁A : a₁ ∈ A := hrung.left_mem
  have hb₁B : b₁ ∈ B := hrung.right_mem
  have ha₁b₁ : G.Adj a₁ b₁ := (rung_is_edge hrung hCempty
    (fun he => Set.disjoint_left.mp h.strip_stepConnected.disjoint.1 ha₁A (he ▸ hb₁B))).1
  set SS : List V := (R₀.drop 0).take (iS - 0 + 1)
  obtain ⟨hP2, hP2odd, hSSmem⟩ :=
    isPathFrom_rung_banister_prefix h hiS hiS0 (by omega) hoddS ha₁A hb₁B ha₁b₁
  have hSSsub : ∀ x ∈ SS, x ∈ R₀ := fun x hx => by
    obtain ⟨k, hk, -, hkx⟩ := hSSmem x hx; exact hkx ▸ List.getElem_mem hk
  have hvnQex : ∃ x ∈ Q, ¬ G.Adj v x := by by_contra hno; push Not at hno; exact hvnc hno
  have hQ₀ : AnticonnectedSet G (Q ∪ {v}) := anticonn_union_singleton h.anticonnectedSet_Q hvnQex
  have hcompl : ∀ w : V, VertexComplete G w Q → G.Adj w v → VertexComplete G w (Q ∪ {v}) :=
    fun w hwQ hwv x hx => hx.elim (hwQ x) fun hxv => (Set.mem_singleton_iff.mp hxv) ▸ hwv
  have hP2Q : ∀ w ∈ (b₁ :: a₁ :: SS), w ∉ Q ∪ {v} := by
    rintro w hw (hq | hq)
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact h.not_mem_Q_of_mem_strip w (Or.inl (Or.inr hb₁B)) hq
      · rcases List.mem_cons.mp hw' with rfl | hw''
        · exact h.not_mem_Q_of_mem_strip w (Or.inl (Or.inl ha₁A)) hq
        · exact h.not_mem_Q_of_mem_banister w (hSSsub w hw'') hq
    · rw [Set.mem_singleton_iff.mp hq] at hw
      rcases List.mem_cons.mp hw with he | hw'
      · exact hv.notMem (he ▸ Or.inl (Or.inr hb₁B))
      · rcases List.mem_cons.mp hw' with he | hw''
        · exact hv.notMem (he ▸ Or.inl (Or.inl ha₁A))
        · exact hvR₀ (hSSsub v hw'')
  have honly : ∀ w ∈ (b₁ :: a₁ :: SS), VertexComplete G w (Q ∪ {v}) → w = b₁ ∨ w = s := by
    intro w hw hwc
    rcases List.mem_cons.mp hw with he | hw'
    · exact Or.inl he
    rcases List.mem_cons.mp hw' with he | hw''
    · exact absurd (hwc v (Or.inr rfl))
        (he ▸ fun hadj => hv.anticomplete a₁ (Or.inl ha₁A) hadj.symm)
    · obtain ⟨k, hk, hki, hkx⟩ := hSSmem w hw''
      rcases Nat.lt_or_ge k iS with hklt | hkge
      · exact absurd (fun x hx => hwc x (Or.inl hx)) (hkx ▸ hminS k hk hklt)
      · exact Or.inr (by rw [← hkx, hsdef]; congr 1; omega)
  have hnoedge : ¬ ∃ x ∈ (b₁ :: a₁ :: SS), ∃ y ∈ (b₁ :: a₁ :: SS),
      EdgeComplete G (Q ∪ {v}) x y := by
    rintro ⟨x, hx, y, hy, hadj, hxc, hyc⟩
    have hbs : ¬ G.Adj b₁ s := fun hadj' =>
      h.interior_anticomplete_strip hsint (Or.inl (Or.inr hb₁B)) hadj'.symm
    rcases honly x hx hxc with rfl | rfl <;> rcases honly y hy hyc with rfl | rfl
    · exact G.irrefl hadj
    · exact hbs hadj
    · exact hbs hadj.symm
    · exact G.irrefl hadj
  obtain ⟨w, hwint, hwadj⟩ :=
    exists_interior_adj_of_vertexComplete G h.berge (Q ∪ {v}) hQ₀ (b₁ :: a₁ :: SS) b₁ s hP2 hP2Q
      hP2odd (hcompl b₁ (vertexComplete_of_mem_end_classes h b₁ (Or.inr hb₁B))
        (hv.complete b₁ hb₁B).symm) (hcompl s hsQ hsv) hnoedge t (hcompl t htQ htv)
  obtain ⟨hwP2, hwb₁, hws⟩ := (mem_interior_iff_of_pathFrom hP2).mp hwint
  rcases List.mem_cons.mp hwP2 with he | hw'
  · exact hwb₁ he
  rcases List.mem_cons.mp hw' with he | hw''
  · have := (h.adj_mem_A_iff ha₁A iT hiT).mp (by rw [← htdef]; rw [he] at hwadj; exact hwadj.symm)
    omega
  · obtain ⟨k, hk, hki, hkx⟩ := hSSmem w hw''
    have hkne : k ≠ iS := fun he => hws (by rw [← hkx]; congr 1)
    have := (path_adj_iff h.isPathList_banister hiT hk).mp (hkx ▸ hwadj)
    omega

/-- In the same situation, `v` has a neighbour in the interior of the banister. This follows from
the result for `u` by exchanging the two ends of the strip. -/
theorem exists_interior_neighbour_of_rightStar [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V}
    {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {u v : V}
    (huv : G.Adj u v) (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (hunc : ¬ VertexComplete G u Q) (hvnc : ¬ VertexComplete G v Q) :
    ∃ z ∈ interior R₀, G.Adj v z := by
  classical
  have := Fintype.ofFinite V
  have hUnion : B ∪ A ∪ C = A ∪ B ∪ C := by rw [Set.union_comm B A]
  have hv' : IsLeftStar G B C A v := ⟨hUnion ▸ hv.notMem, hv.complete, hv.anticomplete⟩
  have hu' : IsRightStar G B C A u := ⟨hUnion ▸ hu.notMem, hu.complete, hu.anticomplete⟩
  obtain ⟨z, hz, hadj⟩ :=
    exists_interior_neighbour_of_leftStar (TwoBreakerSetup.swap h) huv.symm hv' hu' hvnc hunc
  exact ⟨z, mem_interior_reverse.mp hz, hadj⟩

end PaperLib.PerfectGraph
