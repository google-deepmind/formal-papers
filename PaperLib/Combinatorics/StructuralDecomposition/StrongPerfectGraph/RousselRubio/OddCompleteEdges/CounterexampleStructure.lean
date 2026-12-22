/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.OptimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AnticompleteComponents
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.BlockAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.DeletableVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.EvenCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.SeveralNeighbours
import Mathlib.Tactic.TypeStar

/-!
# The structure of an optimal counterexample

This file states the main intermediate results about an optimal counterexample. Two deletable
vertices of `X` force `X ∩ Y = ∅` and a unique vertex of `X` with a nonneighbour in `Y`. The sets
`X` and `Y` then form one antipath. Every interval between neighbours of `x₁` has an even number of
`W`-complete edges, and `x₁` has a neighbour on the path other than `p₁`.

## Main definitions

* `completePathEdges`: the complete edges on a path
* `TwoDeletableOutcome`: the conclusion for two deletable vertices
* `AntipathBlocks`: the antipath through `X` and then `Y`
* `FirstMissContext`: the first vertex of `Y` missed by `p₁`
* `firstMissSet`: the set `W`
* `EvenCompleteEdgesOnIntervals`: the even count on intervals
* `LastNeighborContext`: the last neighbour of `x₁` on the path

## Main results

* `twoDeletableOutcome_of_optimal`: two deletable vertices
* `nonempty_antipathBlocks`: the antipath blocks exist
* `evenCompleteEdgesOnIntervals_of_optimal`: the even count
* `last_neighbour_index_pos`: `x₁` has a later neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A vertex has a nonneighbour in a set. -/
private def HasNonneighborIn (G : SimpleGraph V) (v : V) (Y : Set V) : Prop :=
  ∃ y ∈ Y, ¬ G.Adj v y

/-- The set of complete edges counted on a path list. -/
@[expose] def completePathEdges (G : SimpleGraph V) (X : Set V) (p : List V) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p,
    e = s(u, v) ∧ EdgeComplete G X u v}

/-- For any two distinct `x₁, x₂ ∈ X` such that `X \ {xᵢ}` is anticonnected for both, `X` and `Y`
are disjoint and one of `x₁, x₂` is the only vertex of `X` with a nonneighbour in `Y`. -/
def TwoDeletableOutcome {G : SimpleGraph V} {z : V} (c : EvenEdgeCounterexample G z) : Prop :=
  ∀ x₁ ∈ c.X, ∀ x₂ ∈ c.X, x₁ ≠ x₂ →
    AnticonnectedSet G (c.X \ {x₁}) →
    AnticonnectedSet G (c.X \ {x₂}) →
    Disjoint c.X c.Y ∧
      ((∀ x ∈ c.X, (HasNonneighborIn G x c.Y ↔ x = x₁)) ∨
       (∀ x ∈ c.X, (HasNonneighborIn G x c.Y ↔ x = x₂)))

/-- Two anticonnected sets whose union is not anticonnected are disjoint and complete to each other.
-/
private theorem disjoint_complete_of_not_anticonnected_union
    (G : SimpleGraph V) (A B : Set V)
    (hA : AnticonnectedSet G A) (hB : AnticonnectedSet G B)
    (hAB : ¬ AnticonnectedSet G (A ∪ B)) :
    Disjoint A B ∧ G.IsCompleteBetween A B := by
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    apply hAB
    exact connectedSet_union hA hB
      (Or.inl ⟨x, hxA, hxB⟩)
  refine ⟨hdisj, ?_⟩
  intro a ha b hb
  by_contra hnab
  apply hAB
  apply connectedSet_union hA hB
  right
  refine ⟨a, ha, b, hb, ?_⟩
  rw [SimpleGraph.compl_adj]
  exact ⟨fun hab => Set.disjoint_left.mp hdisj ha (hab ▸ hb), hnab⟩

/-- If removing `xᵢ` disconnects `X ∪ Y` in the complement, then `X` and `Y` are disjoint and `xᵢ`
is the unique vertex of `X` with a nonneighbour in `Y`. -/
private theorem disjoint_and_unique_nonneighbor_of_bad_union [Finite V]
    (G : SimpleGraph V) {z : V} (c : EvenEdgeCounterexample G z)
    (xᵢ : V) (hxᵢ : xᵢ ∈ c.X)
    (hdel : AnticonnectedSet G (c.X \ {xᵢ}))
    (hbad : ¬ AnticonnectedSet G ((c.X \ {xᵢ}) ∪ c.Y)) :
    Disjoint c.X c.Y ∧
      ∀ x ∈ c.X, (HasNonneighborIn G x c.Y ↔ x = xᵢ) := by
  classical
  obtain ⟨hdelY, hcompDel⟩ :=
    disjoint_complete_of_not_anticonnected_union G (c.X \ {xᵢ}) c.Y
      hdel c.anticonnectedSet_Y hbad
  have hYne : c.Y.Nonempty := by
    by_contra hneY
    have hYempty : c.Y = ∅ := Set.not_nonempty_iff_eq_empty.mp hneY
    have hp₁mem : c.core.p₁ ∈ c.core.p := List.mem_of_mem_head? c.core.isPathFrom.head?_eq
    have hpₙmem : c.core.pₙ ∈ c.core.p := List.mem_of_mem_getLast? c.core.isPathFrom.getLast?_eq
    have hp₁Y : VertexComplete G c.core.p₁ c.Y := by
      simp [hYempty, VertexComplete]
    have hp₁eq := (c.core.vertexComplete_Y_iff c.core.p₁ hp₁mem).mp hp₁Y
    exact (isPathFrom_ends_ne c.core.isPathFrom
      (Nat.le_of_lt c.core.one_lt_pathLength)) hp₁eq
  have hxᵢY : xᵢ ∉ c.Y := by
    intro hxY
    apply hbad
    have heq : (c.X \ {xᵢ}) ∪ c.Y = c.X ∪ c.Y := by
      ext x
      constructor
      · rintro (hx | hy)
        · exact Or.inl hx.1
        · exact Or.inr hy
      · rintro (hx | hy)
        · by_cases hxi : x = xᵢ
          · exact Or.inr (hxi ▸ hxY)
          · exact Or.inl ⟨hx, hxi⟩
        · exact Or.inr hy
    rw [heq]
    exact c.anticonnectedSet_union
  have hXYdisj : Disjoint c.X c.Y := by
    rw [Set.disjoint_left]
    intro x hxX hxY
    by_cases hxi : x = xᵢ
    · exact hxᵢY (hxi ▸ hxY)
    · exact Set.disjoint_left.mp hdelY ⟨hxX, hxi⟩ hxY
  have hXne : c.X.Nonempty := ⟨xᵢ, hxᵢ⟩
  have hxᵢNotComplete : ¬ VertexComplete G xᵢ c.Y := by
    intro hxᵢComp
    have hXYcomp : G.IsCompleteBetween c.X c.Y := by
      intro x hxX
      by_cases hxi : x = xᵢ
      · rw [hxi]; exact hxᵢComp
      · exact hcompDel ⟨hxX, hxi⟩
    have hanti : Gᶜ.IsAntiCompleteBetween c.X c.Y := by
      intro x hxX y hyY hadj
      rw [SimpleGraph.compl_adj] at hadj
      exact hadj.2 (hXYcomp hxX hyY)
    exact (not_connectedSet_union_and_components_of_anticomplete
      Gᶜ c.X c.Y hXYdisj hXne hYne hanti).1 c.anticonnectedSet_union
  have hxᵢMiss : HasNonneighborIn G xᵢ c.Y := by
    by_contra hnone
    apply hxᵢNotComplete
    intro y hyY
    by_contra hxy
    exact hnone ⟨y, hyY, hxy⟩
  refine ⟨hXYdisj, ?_⟩
  intro x hxX
  constructor
  · rintro ⟨y, hyY, hxy⟩
    by_contra hxi
    exact hxy (hcompDel ⟨hxX, hxi⟩ hyY)
  · rintro rfl
    exact hxᵢMiss

/-- Removing one of the two non-cut vertices gives an odd complete-edge count.
Otherwise it would be a counterexample with the same path and a smaller union,
or with the same union and smaller total side size. -/
private theorem odd_edges_after_delete [Finite V]
    (G : SimpleGraph V) {z : V} (c : EvenEdgeCounterexample G z)
    (hopt : IsOptimalCounterexample c) (x : V) (hxX : x ∈ c.X)
    (hdel : AnticonnectedSet G (c.X \ {x}))
    (hunion : AnticonnectedSet G ((c.X \ {x}) ∪ c.Y)) :
    Odd (completePathEdges G (c.X \ {x}) c.core.p).ncard := by
  classical
  by_contra hnotOdd
  have heven : Even (completePathEdges G (c.X \ {x}) c.core.p).ncard :=
    Nat.not_odd_iff_even.mp hnotOdd
  let dcore : EvenEdgePathConfig G (c.X \ {x}) c.Y z :=
    { p := c.core.p
      p₁ := c.core.p₁
      pₙ := c.core.pₙ
      isPathFrom := c.core.isPathFrom
      odd_pathLength := c.core.odd_pathLength
      one_lt_pathLength := c.core.one_lt_pathLength
      notMem_X := fun w hw hx => c.core.notMem_X w hw hx.1
      notMem_Y := c.core.notMem_Y
      vertexComplete_p₁ := fun y hy => c.core.vertexComplete_p₁ y hy.1
      vertexComplete_Y_iff := c.core.vertexComplete_Y_iff
      z_notMem := c.core.z_notMem
      vertexAnticomplete_z := c.core.vertexAnticomplete_z
      even_ncard := by simpa [completePathEdges] using heven }
  let d : EvenEdgeCounterexample G z :=
    { X := c.X \ {x}
      Y := c.Y
      core := dcore
      anticonnectedSet_X := hdel
      anticonnectedSet_Y := c.anticonnectedSet_Y
      anticonnectedSet_union := hunion
      z_notMem_union := by
        rintro (hx | hy)
        · exact c.z_notMem_union (Or.inl hx.1)
        · exact c.z_notMem_union (Or.inr hy)
      vertexComplete_z := by
        rintro y (hy | hy)
        · exact c.vertexComplete_z y (Or.inl hy.1)
        · exact c.vertexComplete_z y (Or.inr hy) }
  have hsub : d.X ∪ d.Y ⊆ c.X ∪ c.Y := by
    rintro y (hy | hy)
    · exact Or.inl hy.1
    · exact Or.inr hy
  by_cases heq : (d.X ∪ d.Y).ncard = (c.X ∪ c.Y).ncard
  · apply hopt.2.2 d
    · rfl
    · exact heq
    · have hdiff : (c.X \ {x}).ncard = c.X.ncard - 1 :=
        Set.ncard_sdiff_singleton_of_mem hxX
      have hpos : 0 < c.X.ncard := (Set.ncard_pos (Set.toFinite c.X)).mpr ⟨x, hxX⟩
      dsimp [d]
      rw [hdiff]
      omega
  · apply hopt.2.1 d rfl
    exact Set.ncard_lt_ncard
      (Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => heq (congrArg Set.ncard h)⟩)
      (Set.toFinite _)

/-- Two deletable vertices both keeping the union anticonnected contradict
`false_of_two_deletable_vertices`. -/
private theorem disjoint_and_unique_nonneighbor_of_two_deletable [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c)
    (hfirst : ∀ w ∈ c.core.p,
      (VertexComplete G w c.X ↔ w = c.core.p₁))
    (x₁ x₂ : V) (hx₁ : x₁ ∈ c.X) (hx₂ : x₂ ∈ c.X)
    (hne : x₁ ≠ x₂)
    (hdel₁ : AnticonnectedSet G (c.X \ {x₁}))
    (hdel₂ : AnticonnectedSet G (c.X \ {x₂}))
    (hunion₁ : AnticonnectedSet G ((c.X \ {x₁}) ∪ c.Y))
    (hunion₂ : AnticonnectedSet G ((c.X \ {x₂}) ∪ c.Y))
    (hodd₁ : Odd (completePathEdges G (c.X \ {x₁}) c.core.p).ncard)
    (hodd₂ : Odd (completePathEdges G (c.X \ {x₂}) c.core.p).ncard) :
    Disjoint c.X c.Y ∧
      ((∀ x ∈ c.X, (HasNonneighborIn G x c.Y ↔ x = x₁)) ∨
       (∀ x ∈ c.X, (HasNonneighborIn G x c.Y ↔ x = x₂))) := by
  classical
  exact (false_of_two_deletable_vertices G hG z c hopt hfirst
    x₁ x₂ hx₁ hx₂ hne hdel₁ hdel₂ hunion₁ hunion₂ hodd₁ hodd₂).elim

/-- Let `G` be in `F₇`, and let `c` be an optimal counterexample to the odd edge count theorem, with
path `P = p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. Then `TwoDeletableOutcome` holds for `c`. -/
theorem twoDeletableOutcome_of_optimal [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c)
    (hfirst : ∀ w ∈ c.core.p,
      (VertexComplete G w c.X ↔ w = c.core.p₁)) :
    TwoDeletableOutcome c := by
  classical
  intro x₁ hx₁ x₂ hx₂ hne hdel₁ hdel₂
  by_cases hunion₁ : AnticonnectedSet G ((c.X \ {x₁}) ∪ c.Y)
  · by_cases hunion₂ : AnticonnectedSet G ((c.X \ {x₂}) ∪ c.Y)
    · have hodd₁ := odd_edges_after_delete G c hopt x₁ hx₁ hdel₁ hunion₁
      have hodd₂ := odd_edges_after_delete G c hopt x₂ hx₂ hdel₂ hunion₂
      exact disjoint_and_unique_nonneighbor_of_two_deletable G hG z c hopt hfirst x₁ x₂ hx₁ hx₂ hne
        hdel₁ hdel₂ hunion₁ hunion₂ hodd₁ hodd₂
    · obtain ⟨hdisj, huniq⟩ :=
        disjoint_and_unique_nonneighbor_of_bad_union G c x₂ hx₂ hdel₂ hunion₂
      exact ⟨hdisj, Or.inr huniq⟩
  · obtain ⟨hdisj, huniq⟩ :=
      disjoint_and_unique_nonneighbor_of_bad_union G c x₁ hx₁ hdel₁ hunion₁
    exact ⟨hdisj, Or.inl huniq⟩

/-- An antipath `qX ++ qY` from `x₁` to `y_t` where `qX` lists exactly `X`, `qY` lists exactly `Y`,
and both have more than one vertex. -/
@[ext] structure AntipathBlocks (G : SimpleGraph V) (X Y : Set V) where
  /-- The first block of the antipath, listing the vertices of `X` in order. -/
  qX : List V
  /-- The second block of the antipath, listing the vertices of `Y` in order. -/
  qY : List V
  /-- The starting vertex of the antipath, at the head of `qX`. -/
  x₁ : V
  /-- The ending vertex of the antipath, at the end of `qY`. -/
  yₜ : V
  /-- The block `qX` has more than one vertex. -/
  one_lt_length_qX : 1 < qX.length
  /-- The block `qY` has more than one vertex. -/
  one_lt_length_qY : 1 < qY.length
  /-- The block `qX` starts at `x₁`. -/
  head?_qX_eq : qX.head? = some x₁
  /-- The block `qY` ends at `yₜ`. -/
  getLast?_qY_eq : qY.getLast? = some yₜ
  /-- The list `qX ++ qY` is an antipath from `x₁` to `yₜ`. -/
  isAntipathFrom : IsAntipathFrom G (qX ++ qY) x₁ yₜ
  /-- The block `qX` lists exactly the vertices of `X`. -/
  mem_qX_iff : ∀ x : V, x ∈ qX ↔ x ∈ X
  /-- The block `qY` lists exactly the vertices of `Y`. -/
  mem_qY_iff : ∀ y : V, y ∈ qY ↔ y ∈ Y

/-- Packages the antipath blocks from `exists_antipath_blocks`. -/
private theorem nonempty_antipathBlocks_of_twoDeletableOutcome [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z)
    (hfirst : ∀ w ∈ c.core.p,
      (VertexComplete G w c.X ↔ w = c.core.p₁))
    (htwoDel : TwoDeletableOutcome c)
    (hswapFirst : ∀ w ∈ (swapCounterexample G z c hfirst).core.p,
      (VertexComplete G w (swapCounterexample G z c hfirst).X ↔
        w = (swapCounterexample G z c hfirst).core.p₁))
    (hswapTwoDel : TwoDeletableOutcome (swapCounterexample G z c hfirst)) :
    Nonempty (AntipathBlocks G c.X c.Y) := by
  classical
  obtain ⟨p, q, a, b, hp, hq, hh, ht, hanti, hX, hY⟩ :=
    exists_antipath_blocks G hG z c hfirst hswapFirst htwoDel hswapTwoDel
  exact ⟨⟨p, q, a, b, hp, hq, hh, ht, hanti, hX, hY⟩⟩

/-- Let `G` be in `F₇`, and let `c` be an optimal counterexample to the odd edge count theorem, with
path `P = p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. If `TwoDeletableOutcome` holds, then the antipath blocks exist. The
result is used on both sides, since reversing the path and exchanging `X` and `Y` gives another
optimal counterexample. -/
theorem nonempty_antipathBlocks [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c)
    (hfirst : ∀ w ∈ c.core.p,
      (VertexComplete G w c.X ↔ w = c.core.p₁))
    (htwoDel : TwoDeletableOutcome c) :
    Nonempty (AntipathBlocks G c.X c.Y) := by
  classical
  let cs := swapCounterexample G z c hfirst
  have hsopt : IsOptimalCounterexample cs := isOptimalCounterexample_swap G z c hopt hfirst
  have hsfirst := first_unique_of_optimal G hG z cs hsopt
  have hsTwoDel := twoDeletableOutcome_of_optimal G hG z cs hsopt hsfirst
  exact nonempty_antipathBlocks_of_twoDeletableOutcome G hG z c hfirst htwoDel
    hsfirst hsTwoDel

/-- The first vertex `y_{t₀}` in the second block missed by `p₁`.  Indices in
this structure are zero-based. -/
@[ext] structure FirstMissContext {G : SimpleGraph V} {X Y : Set V}
    (p₁ : V) (b : AntipathBlocks G X Y) where
  /-- The zero-based index in `b.qY` of the first vertex of `Y` nonadjacent to `p₁`. -/
  t₀ : ℕ
  /-- The index `t₀` is a valid index of `b.qY`. -/
  t₀_lt_length : t₀ < b.qY.length
  /-- The vertex of `b.qY` at index `t₀` is not adjacent to `p₁`. -/
  not_adj_getElem_t₀ : ¬ G.Adj p₁ (b.qY[t₀]'t₀_lt_length)
  /-- Every vertex of `b.qY` before index `t₀` is adjacent to `p₁`. -/
  adj_getElem_of_lt : ∀ j (hj : j < t₀),
    G.Adj p₁ (b.qY[j]'(lt_trans hj t₀_lt_length))

/-- The set `W = (X \ {x₁}) ∪ {y₁, …, y_{t₀-1}}`. -/
@[expose] def firstMissSet {G : SimpleGraph V} {X Y : Set V} {p₁ : V}
    (b : AntipathBlocks G X Y) (t : FirstMissContext p₁ b) : Set V :=
  (X \ {b.x₁}) ∪ {y : V | y ∈ b.qY.take t.t₀}

/-- Some vertex of `Y` is not adjacent to `p₁`, so the first such vertex of the second block exists.
-/
theorem exists_first_miss
    (G : SimpleGraph V) {z : V} (c : EvenEdgeCounterexample G z)
    (b : AntipathBlocks G c.X c.Y) :
    Nonempty (FirstMissContext c.core.p₁ b) := by
  classical
  have hp₁mem : c.core.p₁ ∈ c.core.p := List.mem_of_mem_head? c.core.isPathFrom.head?_eq
  have hpₙmem : c.core.pₙ ∈ c.core.p := List.mem_of_mem_getLast? c.core.isPathFrom.getLast?_eq
  have hp₁nepₙ : c.core.p₁ ≠ c.core.pₙ :=
    isPathFrom_ends_ne c.core.isPathFrom (Nat.le_of_lt c.core.one_lt_pathLength)
  have hp₁notY : ¬ VertexComplete G c.core.p₁ c.Y := by
    intro hcomp
    exact hp₁nepₙ ((c.core.vertexComplete_Y_iff c.core.p₁ hp₁mem).mp hcomp)
  have hexY : ∃ y ∈ c.Y, ¬ G.Adj c.core.p₁ y := by
    by_contra hnone
    apply hp₁notY
    intro y hy
    by_contra hnadj
    exact hnone ⟨y, hy, hnadj⟩
  obtain ⟨y, hyY, hmiss⟩ := hexY
  have hyq : y ∈ b.qY := (b.mem_qY_iff y).mpr hyY
  obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hyq
  let Bad : ℕ → Prop := fun k => ∃ hk : k < b.qY.length,
    ¬ G.Adj c.core.p₁ (b.qY[k]'hk)
  have hexBad : ∃ k, Bad k := ⟨j, hj, hjy ▸ hmiss⟩
  let t₀ := Nat.find hexBad
  obtain ⟨ht₀, ht₀miss⟩ := Nat.find_spec hexBad
  refine ⟨⟨t₀, ht₀, ht₀miss, ?_⟩⟩
  intro k hk
  by_contra hkmiss
  have hle : t₀ ≤ k := Nat.find_min' hexBad ⟨lt_trans hk ht₀, hkmiss⟩
  omega

/-- For all indices `a < d` of the path such that `x₁` sees `p[a]` and `p[d]`, the interval from `a`
to `d` has an even number of `W`-complete edges. -/
@[expose] def EvenCompleteEdgesOnIntervals {G : SimpleGraph V} {z : V}
    (c : EvenEdgeCounterexample G z) (b : AntipathBlocks G c.X c.Y)
    (t : FirstMissContext c.core.p₁ b) : Prop :=
  ∀ a d (had : a < d) (hd : d < c.core.p.length),
    G.Adj b.x₁ (c.core.p[a]'(lt_trans had hd)) →
    G.Adj b.x₁ (c.core.p[d]'hd) →
    Even (completePathEdges G (firstMissSet b t)
      ((c.core.p.drop a).take (d - a + 1))).ncard

/-- Let `G` be in `F₇`, and let `c` be an optimal counterexample to the odd edge count theorem, with
path `P = p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. Then `EvenCompleteEdgesOnIntervals` holds. -/
theorem evenCompleteEdgesOnIntervals_of_optimal [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c)
    (hfirst : ∀ w ∈ c.core.p,
      (VertexComplete G w c.X ↔ w = c.core.p₁))
    (b : AntipathBlocks G c.X c.Y)
    (t : FirstMissContext c.core.p₁ b) :
    EvenCompleteEdgesOnIntervals c b t := by
  classical
  let s : FirstMissBlocks c :=
    ⟨b.qX, b.qY, b.x₁, b.yₜ, b.one_lt_length_qX, b.one_lt_length_qY, b.head?_qX_eq,
      b.getLast?_qY_eq, b.isAntipathFrom, b.mem_qX_iff, b.mem_qY_iff, t.t₀, t.t₀_lt_length,
      t.not_adj_getElem_t₀, t.adj_getElem_of_lt⟩
  exact even_completeEdges_between_neighbours hG s hopt hfirst

/-- The maximum-indexed neighbour of `x₁` on `P`. -/
@[ext] structure LastNeighborContext {G : SimpleGraph V} {X Y : Set V} {z : V}
    (c : EvenEdgeCounterexample G z) (b : AntipathBlocks G X Y) where
  /-- The maximum zero-based index in `c.core.p` of a neighbour of `b.x₁`. -/
  h : ℕ
  /-- The index `h` is a valid index of the path. -/
  h_lt_length : h < c.core.p.length
  /-- The vertex of the path at index `h` is adjacent to `b.x₁`. -/
  adj_getElem_h : G.Adj b.x₁ (c.core.p[h]'h_lt_length)
  /-- No vertex of the path after index `h` is adjacent to `b.x₁`. -/
  le_h_of_adj : ∀ j (hj : j < c.core.p.length),
    G.Adj b.x₁ (c.core.p[j]'hj) → j ≤ h

/-- The vertex `x₁` has a neighbour on the path, so a last one exists. -/
theorem exists_last_neighbor
    (G : SimpleGraph V) {z : V} (c : EvenEdgeCounterexample G z)
    (b : AntipathBlocks G c.X c.Y) :
    Nonempty (LastNeighborContext c b) := by
  classical
  have hp₁mem : c.core.p₁ ∈ c.core.p := List.mem_of_mem_head? c.core.isPathFrom.head?_eq
  have hx₁q : b.x₁ ∈ b.qX := List.mem_of_mem_head? b.head?_qX_eq
  have hx₁X : b.x₁ ∈ c.X := (b.mem_qX_iff b.x₁).mp hx₁q
  have hp₁x₁ : G.Adj c.core.p₁ b.x₁ := c.core.vertexComplete_p₁ b.x₁ hx₁X
  have hpos : 0 < c.core.p.length := path_length_pos c.core.isPathFrom.isPathList
  have hp0 : c.core.p[0]'hpos = c.core.p₁ := getElem_zero_of_head? c.core.isPathFrom.head?_eq hpos
  let S : Finset (Fin c.core.p.length) :=
    Finset.univ.filter (fun j => G.Adj b.x₁ c.core.p[j.val])
  have hSne : S.Nonempty := by
    refine ⟨⟨0, hpos⟩, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hp0]
    exact hp₁x₁.symm
  obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S (fun k => k.val) hSne
  refine ⟨⟨j.val, j.isLt, ?_, ?_⟩⟩
  · exact (Finset.mem_filter.mp hjS).2
  · intro k hk hadj
    exact hjmax ⟨k, hk⟩ (by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hadj)

/-- Let `G` be in `F₇`, and let `c` be an optimal counterexample to the odd edge count theorem, with
path `P = p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. If `h` is the index of the last neighbour of `x₁` on `P`, then `h > 0`.
-/
theorem last_neighbour_index_pos [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c)
    (hfirst : ∀ w ∈ c.core.p,
      (VertexComplete G w c.X ↔ w = c.core.p₁))
    (b : AntipathBlocks G c.X c.Y)
    (t : FirstMissContext c.core.p₁ b)
    (last : LastNeighborContext c b) :
    0 < last.h := by
  classical
  by_contra hn
  have hh : last.h = 0 := by omega
  let s : FirstMissBlocks c :=
    ⟨b.qX, b.qY, b.x₁, b.yₜ, b.one_lt_length_qX, b.one_lt_length_qY, b.head?_qX_eq,
      b.getLast?_qY_eq, b.isAntipathFrom, b.mem_qX_iff, b.mem_qY_iff, t.t₀, t.t₀_lt_length,
      t.not_adj_getElem_t₀, t.adj_getElem_of_lt⟩
  apply not_unique_neighbor hG s hopt hfirst
  intro v hv hadj
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hk0 : k = 0 := by have := last.le_h_of_adj k hk hadj; omega
  subst k
  exact getElem_zero_of_head? c.core.isPathFrom.head?_eq hk

end PaperLib.PerfectGraph
