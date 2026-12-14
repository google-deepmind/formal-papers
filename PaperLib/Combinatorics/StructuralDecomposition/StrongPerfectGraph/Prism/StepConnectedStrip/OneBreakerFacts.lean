/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.CompleteOrLeftStar
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.LeftStarCriterion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Facts for the 1-breaker theorem

This file proves the facts used in the proof that a 1-breaker gives a balanced skew partition. It
covers exchanging the two ends of the strip, small facts on connected sets and paths, and the main
intermediate results: some anticomponent contains a star, a vertex outside is complete to `B`, and
the edges between the two end classes are forced.

## Main results

* `oneBreaker_swap`: exchanging the ends of a 1-breaker
* `exists_star_mem_anticomponent`: an anticomponent contains a star
* `vertexComplete_B_of_not_star`: a vertex that is not a star is `B`-complete
* `complete_cross_pairs_of_antipath_end`: the forced edges between `A` and `B`
* `exists_adj_mem_B_of_not_leftStar`: the antipath end sees `B`
* `false_of_antipath_hook`: the final contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ## Basic facts

These are routine facts used in the proof: the exchange of left and right, the connectivity of
`B ∪ C`, and banisters through `F`. -/

variable {V : Type*}

/-! ### The left-right exchange -/

/-- A 1-breaker of `(A, C, B)` is a 1-breaker of `(B, C, A)` once the two conditions on stars are
given in their right-star form: some right star seeing `F` is complete to `Q`, and no vertex of `Q`
is a right star. -/
theorem oneBreaker_swap {G : SimpleGraph V} {A C B F Q : Set V}
    (h : IsOneBreaker G A C B F Q)
    (hRS : ∃ w : V, IsRightStar G A C B w ∧ (∃ f ∈ F, G.Adj w f) ∧
      VertexComplete G w Q)
    (hnoRS : ∀ q ∈ Q, ¬ IsRightStar G A C B q) : IsOneBreaker G B C A F Q := by
  obtain ⟨hSC, ⟨hFout, hFconn, hFanti, ⟨u, hu, hufF⟩, ⟨w, hw, hwfF⟩⟩,
    ⟨hQout, hQanti⟩, ⟨hA, hB⟩, hQnbr, -, -⟩ := h
  obtain ⟨z, hz, hzf, hzQ⟩ := hRS
  refine ⟨stepConnected_swap hSC,
    ⟨fun v hv => by rw [union3_comm B A C]; exact hFout v hv, hFconn,
      fun x hx => by rw [union3_comm B A C]; exact hFanti hx,
      ⟨w, isRightStar_swap.mp hw, hwfF⟩, ⟨u, isLeftStar_swap.mp hu,
          hufF⟩⟩,
    ⟨fun q hq => by rw [union3_comm B A C]; exact hQout q hq, hQanti⟩,
    ⟨hB, hA⟩, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨(hQnbr q hq).1, by
      obtain ⟨x, hx, hadj⟩ := (hQnbr q hq).2
      exact ⟨x, by rw [union3_comm B A C]; exact hx, hadj⟩⟩
  · exact ⟨z, isRightStar_swap.mp hz, hzf, hzQ⟩
  · intro q hq hcon
    exact hnoRS q hq (isRightStar_swap.mpr hcon)

/-! ### Connectivity bookkeeping -/

/-- A connected set has an edge leaving any nonempty proper subset. -/
theorem exists_edge_leaving_subset {G : SimpleGraph V} {T S : Set V}
    (hT : ConnectedSet G T) (hST : S ⊆ T) {s t : V} (hs : s ∈ S) (ht : t ∈ T) (hts : t ∉ S) :
    ∃ x, x ∈ T ∧ x ∉ S ∧ ∃ y ∈ S, G.Adj x y := by
  classical
  obtain ⟨p⟩ := hT ⟨s, hST hs⟩ ⟨t, ht⟩
  obtain ⟨d, -, hd1, hd2⟩ :=
    p.exists_boundary_dart {u : ↥T | (u : V) ∈ S} hs hts
  exact ⟨(d.snd : V), d.snd.2, hd2, (d.fst : V), hd1, d.adj.symm⟩

/-- An anticonnected subset of `N` is contained in an anticomponent of `N`. -/
theorem exists_anticomponent_superset [Finite V] {G : SimpleGraph V} {N Q : Set V}
    (hQN : Q ⊆ N) (hQ : AnticonnectedSet G Q) {q : V} (hq : q ∈ Q) :
    ∃ N₁ : Set V, IsComponent Gᶜ N N₁ ∧ Q ⊆ N₁ ∧ q ∈ N₁ := by
  obtain ⟨N₁, hN₁, hqN₁⟩ := exists_isComponent_mem Gᶜ N (hQN hq)
  have hconn : ConnectedSet Gᶜ (Q ∪ N₁) :=
    connectedSet_union hQ hN₁.2.1 (Or.inl ⟨q, hq, hqN₁⟩)
  have heq : Q ∪ N₁ = N₁ :=
    hN₁.2.2 (Q ∪ N₁) Set.subset_union_right (Set.union_subset hQN hN₁.1) hconn
  exact ⟨N₁, hN₁, fun x hx => heq ▸ Or.inl hx, hqN₁⟩

/-- In a step-connected strip, every vertex of `A` has a nonneighbour in `B`. It is the left end of
a rung of some step, and the right end of the other rung is not adjacent to it. -/
theorem exists_nonadj_mem_B_of_mem_A {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {a : V} (ha : a ∈ A) : ∃ b ∈ B, ¬ G.Adj a b := by
  obtain ⟨⟨hdAB, -, -⟩, -, -, hinstep, -⟩ := hS
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hmem⟩ := hinstep a (Or.inl (Or.inl ha))
  obtain ⟨hr₁, hr₂, -, hcross⟩ := hstep
  have hne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := by
    intro x hx y hy hxy
    exact Set.disjoint_left.mp hdAB hx (hxy ▸ hy)
  rcases hmem with hmem | hmem
  · -- `a` is a vertex of `R₁` lying in `A`, hence `a = a₁`
    refine ⟨b₂, hr₂.right_mem, ?_⟩
    intro hadj
    rcases (hcross a hmem b₂ (isPathFrom_ends_mem hr₂.isPathFrom).2).mp hadj
        with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hne a₂ hr₂.left_mem b₂ hr₂.right_mem h2.symm
    · exact hne a ha b₁ hr₁.right_mem h1
  · refine ⟨b₁, hr₁.right_mem, ?_⟩
    intro hadj
    rcases (hcross b₁ (isPathFrom_ends_mem hr₁.isPathFrom).2 a hmem).mp hadj.symm with
      ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hne a₁ hr₁.left_mem b₁ hr₁.right_mem h1.symm
    · exact hne a ha b₂ hr₂.right_mem h2

/-- Two entries of a list at equal indices are equal. -/
theorem getElem_congr_index {alpha : Type*} (l : List alpha) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- A list of three distinct vertices with the two consecutive edges present and the end pair absent
is a path. -/
theorem isPathList_three_of_adj {G : SimpleGraph V} {a b c : V}
    (hnd : [a, b, c].Nodup) (h1 : G.Adj a b) (h2 : G.Adj b c) (n1 : ¬ G.Adj a c) :
    IsPathList G [a, b, c] := by
  have key : ∀ i j : ℕ, i < 3 → j < 3 →
      ∀ (hi : i < [a, b, c].length) (hj : j < [a, b, c].length),
        (G.Adj ([a, b, c][i]'hi) ([a, b, c][j]'hj) ↔ (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi3 hj3
    interval_cases i <;> interval_cases j <;> intro hi hj <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
    first
      | exact iff_of_false G.irrefl (by decide)
      | exact iff_of_true h1 (by decide)
      | exact iff_of_true h2 (by decide)
      | exact iff_of_true h1.symm (by decide)
      | exact iff_of_true h2.symm (by decide)
      | exact iff_of_false n1 (by decide)
      | exact iff_of_false (fun h => n1 h.symm) (by decide)
  exact ⟨by simp, hnd, fun i j hi hj => key i j (by simpa using hi) (by simpa using hj) hi hj⟩

/-- Interior membership, indexed. -/
private theorem mem_interior_iff_index' {G : SimpleGraph V} {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) {x : V} :
    x ∈ interior p ↔ ∃ (k : ℕ) (hk : k < p.length), 1 ≤ k ∧ k + 2 ≤ p.length ∧
      (p[k]'hk) = x := by
  have hpos : 0 < p.length := path_length_pos hp.1
  have h0 : p[0]'hpos = u := getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = w := getElem_last_of_getLast? hp.2.2 hpos
  constructor
  · intro hx
    rw [mem_interior_iff_of_pathFrom hp] at hx
    obtain ⟨hxm, hxu, hxw⟩ := hx
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxm
    refine ⟨k, hk, ?_, ?_, hkx⟩
    · by_contra hc
      refine hxu ?_
      rw [← hkx, ← h0]
      exact getElem_congr_index p hk hpos (by omega)
    · by_contra hc
      refine hxw ?_
      rw [← hkx, ← hl]
      exact getElem_congr_index p hk (by omega) (by omega)
  · rintro ⟨k, hk, h1, h2, rfl⟩
    exact getElem_mem_interior hp.1 hk h1 h2

/-- In an induced path `u-P-w` with at least three vertices, `u` is adjacent to exactly one interior
vertex, the first one, and `w` to exactly one, the last one. -/
theorem adj_interior_ends_of_isPathFrom {G : SimpleGraph V} {p : List V} {u w a b : V}
    (hp : IsPathFrom G p u w) (h3 : 3 ≤ p.length)
    (hint : IsPathFrom G (interior p) a b) :
    G.Adj u a ∧ G.Adj w b ∧ (∀ z ∈ interior p, G.Adj u z → z = a) ∧
      (∀ z ∈ interior p, G.Adj w z → z = b) := by
  have hpos : 0 < p.length := by omega
  have hstd := isPathFrom_interior hp.1 h3
  have ha : a = p[1]'(by omega) := Option.some_injective _ (hint.2.1.symm.trans hstd.2.1)
  have hb : b = p[p.length - 2]'(by omega) :=
    Option.some_injective _ (hint.2.2.symm.trans hstd.2.2)
  have h0 : p[0]'hpos = u := getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = w := getElem_last_of_getLast? hp.2.2 hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha, ← h0]
    exact path_adj_succ hp.1 (show 0 + 1 < p.length by omega)
  · have hadj := path_adj_succ hp.1 (show p.length - 2 + 1 < p.length by omega)
    have he : p[p.length - 2 + 1]'(show p.length - 2 + 1 < p.length by omega)
        = p[p.length - 1]'(by omega) := getElem_congr_index p _ _ (by omega)
    rw [hb, ← hl, ← he]
    exact hadj.symm
  · intro z hz hadj
    rw [mem_interior_iff_index' hp] at hz
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := hz
    rw [← h0] at hadj
    rcases (hp.1.adj_iff hpos hk).mp hadj with h | h
    · rw [ha]
      exact getElem_congr_index p hk (by omega) (by omega)
    · exact absurd h (by omega)
  · intro z hz hadj
    rw [mem_interior_iff_index' hp] at hz
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := hz
    rw [← hl] at hadj
    rcases (hp.1.adj_iff (show p.length - 1 < p.length by omega) hk).mp hadj
      with h | h
    · exact absurd h (by omega)
    · rw [hb]
      exact getElem_congr_index p hk (by omega) (by omega)

/-- The routine avoidance bookkeeping for a path built through `F`: its ends lie outside
`V(S)` and differ from the excluded star `z`, and its interior lies in `F`. -/
private theorem path_avoid {G : SimpleGraph V} {A C B F : Set V} {x y z : V} {P : List V}
    (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hP : IsPathFrom G P x y)
    (hPint : ∀ w ∈ interior P, w ∈ F)
    (hxS : x ∉ A ∪ B ∪ C) (hyS : y ∉ A ∪ B ∪ C)
    (hxz : x ≠ z) (hyz : y ≠ z) (hzF : z ∉ F) :
    ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({z} : Set V) := by
  intro w hw hcon
  by_cases hwx : w = x
  · rcases hcon with hc | hc
    · exact hxS (hwx ▸ hc)
    · exact hxz (hwx ▸ (Set.mem_singleton_iff.mp hc))
  by_cases hwy : w = y
  · rcases hcon with hc | hc
    · exact hyS (hwy ▸ hc)
    · exact hyz (hwy ▸ (Set.mem_singleton_iff.mp hc))
  · have hwF : w ∈ F :=
      hPint w ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, hwx, hwy⟩)
    rcases hcon with hc | hc
    · exact hFout w hwF hc
    · exact hzF ((Set.mem_singleton_iff.mp hc) ▸ hwF)

/-- A path with two distinct ends has at least two vertices. -/
theorem two_le_length_of_isPathFrom_ne {G : SimpleGraph V} {P : List V} {x y : V}
    (hP : IsPathFrom G P x y) (hxy : x ≠ y) : 2 ≤ P.length := by
  have h0 : 0 < P.length := path_length_pos hP.1
  by_contra hcon
  have hone : P.length = 1 := by omega
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hone
  have h1 : c = x := by simpa using hP.2.1
  have h2 : c = y := by simpa using hP.2.2
  exact hxy (h1.symm.trans h2)

/-- A rung with its `A`-end removed: a path inside `B ∪ C` containing the `B`-end. -/
private theorem rung_tail {G : SimpleGraph V} {A C B : Set V} {a b : V} {p : List V}
    (hdAB : Disjoint A B) (h : IsRungOfStrip G A C B a p b) :
    ∃ t : List V, p = a :: t ∧ IsPathList G t ∧ (∀ w ∈ t, w ∈ B ∪ C) ∧ b ∈ t := by
  have hne : a ≠ b := fun hc => Set.disjoint_left.mp hdAB h.left_mem (hc ▸ h.right_mem)
  have hlen : 2 ≤ p.length := two_le_length_of_isPathFrom_ne h.isPathFrom hne
  obtain ⟨c, t, hct⟩ : ∃ c t, p = c :: t := by
    cases p with
    | nil => simp at hlen
    | cons c t => exact ⟨c, t, rfl⟩
  have hca : c = a := by rw [hct] at h; simpa using h.isPathFrom.2.1
  subst hca
  refine ⟨t, hct, ?_, ?_, ?_⟩
  · have := isPathList_drop h.isPathFrom.1 (k := 1) (by omega)
    rwa [hct, List.drop_one, List.tail_cons] at this
  · intro w hw
    have hwp : w ∈ p := by rw [hct]; exact List.mem_cons_of_mem _ hw
    have hnodup : (c :: t).Nodup := by rw [← hct]; exact h.isPathFrom.1.nodup
    have hwc : w ≠ c := by
      rintro rfl
      exact (List.nodup_cons.mp hnodup).1 hw
    rcases rung_mem_strip h w hwp with (hA | hB) | hC
    · exact absurd (h.eq_left w hwp hA) hwc
    · exact Or.inl hB
    · exact Or.inr hC
  · have hbp : b ∈ p := (isPathFrom_ends_mem h.isPathFrom).2
    rw [hct] at hbp
    rcases List.mem_cons.mp hbp with hb | hb
    · exact absurd hb.symm hne
    · exact hb

/-- In a step-connected strip, `B ∪ C` is connected.

The component of `B ∪ C` containing a fixed vertex of `B` contains all of `B`, because every
partition of `B` is crossed by a step. It then contains all of `C`, because each vertex of `C` lies
on a rung, and the rung without its end in `A` is a connected subset of `B ∪ C` meeting `B`. -/
private theorem bc_connected [Finite V] {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) : ConnectedSet G (B ∪ C) := by
  obtain ⟨⟨hdAB, hdAC, hdBC⟩, ⟨hAne, hBne⟩, hrung, -, hpart⟩ := hS
  obtain ⟨bstar, hbstar⟩ := hBne
  obtain ⟨K, hK, hbK⟩ :=
    exists_isComponent_mem G (B ∪ C) (Or.inl hbstar : bstar ∈ B ∪ C)
  -- absorbing a vertex of `B ∪ C` with a neighbour in `K`
  have absorb : ∀ x ∈ B ∪ C, (∃ y ∈ K, G.Adj x y) → x ∈ K := by
    intro x hx hxy
    have hcon : ConnectedSet G (K ∪ {x}) :=
      connectedSet_union_singleton hK.2.1 hxy
    have := hK.2.2 (K ∪ {x}) Set.subset_union_left
      (Set.union_subset hK.1 (Set.singleton_subset_iff.mpr hx)) hcon
    exact this ▸ (Or.inr rfl : x ∈ K ∪ {x})
  -- absorbing a connected subset of `B ∪ C` meeting `K`
  have absorbSet : ∀ S : Set V, S ⊆ B ∪ C → ConnectedSet G S → (S ∩ K).Nonempty → S ⊆ K := by
    intro S hSsub hScon hmeet
    have hcon : ConnectedSet G (K ∪ S) :=
      connectedSet_union hK.2.1 hScon
        (Or.inl (by obtain ⟨z, hzS, hzK⟩ := hmeet; exact ⟨z, hzK, hzS⟩))
    have := hK.2.2 (K ∪ S) Set.subset_union_left (Set.union_subset hK.1 hSsub) hcon
    exact fun z hz => this ▸ (Or.inr hz : z ∈ K ∪ S)
  -- (i) `B ⊆ K`
  have hBK : B ⊆ K := by
    by_contra hcon
    obtain ⟨t, htB, htK⟩ := Set.not_subset.mp hcon
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, h1, h2⟩ :=
      hpart (B ∩ K) (B \ K) (Or.inr (by
          ext x
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
          constructor
          · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
          · intro hx; by_cases h : x ∈ K
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, h⟩))
        (Set.disjoint_left.mpr (fun x hx hx' => hx'.2 hx.2))
        ⟨bstar, hbstar, hbK⟩ ⟨t, htB, htK⟩
    obtain ⟨hr₁, hr₂, -, hcross⟩ := hstep
    have hAB : ∀ x ∈ A, x ∉ B := fun x hx => Set.disjoint_left.mp hdAB hx
    have hb₁ : b₁ ∈ B ∩ K := by
      rcases h1 with h1 | h1
      · exact absurd h1.1 (hAB a₁ hr₁.left_mem)
      · exact h1
    have hb₂ : b₂ ∈ B \ K := by
      rcases h2 with h2 | h2
      · exact absurd h2.1 (hAB a₂ hr₂.left_mem)
      · exact h2
    refine hb₂.2 (absorb b₂ (Or.inl hb₂.1) ⟨b₁, hb₁.2, ?_⟩)
    exact ((hcross b₁ (isPathFrom_ends_mem hr₁.isPathFrom).2 b₂
      (isPathFrom_ends_mem hr₂.isPathFrom).2).mpr (Or.inr ⟨rfl, rfl⟩)).symm
  -- (ii) `C ⊆ K`
  have hCK : C ⊆ K := by
    intro v hv
    obtain ⟨a, p, b, hr, hvp⟩ := hrung v (Or.inr hv)
    obtain ⟨t, hpt, htpath, htBC, hbt⟩ := rung_tail hdAB hr
    have hvt : v ∈ t := by
      rw [hpt] at hvp
      rcases List.mem_cons.mp hvp with h | h
      · exact absurd (h ▸ hr.left_mem) (Set.disjoint_right.mp hdAC hv)
      · exact h
    refine absorbSet {w : V | w ∈ t} htBC
      (connectedSet_setOf_mem_of_isPathList htpath)
      ⟨b, hbt, hBK hr.right_mem⟩ hvt
  have hKeq : K = B ∪ C := Set.Subset.antisymm hK.1 (Set.union_subset hBK hCK)
  rw [← hKeq]
  exact hK.2.1

/-- If `F` has no neighbour in the strip, a vertex with a neighbour in the strip is not in `F`. -/
theorem not_mem_set_of_adj_strip {G : SimpleGraph V} {A C B F : Set V}
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C)) {x y : V} (hy : y ∈ A ∪ B ∪ C)
    (hadj : G.Adj x y) : x ∉ F := fun hx => hFanti hx hy hadj

/-- Let `F` be a connected set outside the strip and anticomplete to it. If a left star `a₀` and a
right star `b₀` each have a neighbour in `F`, and `A` and `B` are nonempty, then there is a banister
from `a₀` to `b₀` with interior in `F`. -/
theorem exists_banister_with_interior_in {G : SimpleGraph V} {A C B F : Set V} {a₀ b₀ : V}
    (hFout : ∀ v ∈ F, v ∉ A ∪ B ∪ C)
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C)) (hFconn : ConnectedSet G F)
    (hLS : IsLeftStar G A C B a₀) (hRS : IsRightStar G A C B b₀)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (ha₀F : ∃ f ∈ F, G.Adj a₀ f) (hb₀F : ∃ f ∈ F, G.Adj b₀ f) :
    ∃ R₀ : List V, IsBanister G A C B a₀ R₀ b₀ ∧ (∀ w ∈ interior R₀, w ∈ F) := by
  obtain ⟨x, hx⟩ := hAne
  obtain ⟨y, hy⟩ := hBne
  have ha₀ : a₀ ∉ F := not_mem_set_of_adj_strip hFanti (Or.inl (Or.inl hx)) (hLS.complete x hx)
  have hb₀ : b₀ ∉ F := not_mem_set_of_adj_strip hFanti (Or.inl (Or.inr hy)) (hRS.complete y hy)
  obtain ⟨p, hp, hint⟩ :=
    exists_path_interior_in hFconn ha₀F hb₀F
  refine ⟨p, ⟨hp, ?_, hLS, hRS, ?_⟩, hint⟩
  · intro w hw
    by_cases hwa : w = a₀
    · exact hwa ▸ hLS.notMem
    by_cases hwb : w = b₀
    · exact hwb ▸ hRS.notMem
    · exact hFout w
        (hint w ((mem_interior_iff_of_pathFrom hp).mpr ⟨hw, hwa, hwb⟩))
  · intro w hw z hz
    exact hFanti (hint w hw) hz

section CoreHelpers

variable {V : Type*}

/-- In `exists_star_mem_anticomponent`, suppose `N₁` contains no left star and misses `u₀`. Then
every vertex of `N₁` has a neighbour in `B`. Otherwise a path through `F` to `w₀` makes it a left
star. -/
private theorem exists_adj_B_of_no_leftStar [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4nd : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    {A C B F N₁ : Set V} {u₀ w₀ : V} {R₀ : List V} (hSC : StepConnected G A C B)
    (hFout : ∀ v ∈ F, v ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (hu₀nF : u₀ ∉ F) (hw₀RS : IsRightStar G A C B w₀) (hw₀F : ∃ f ∈ F, G.Adj w₀ f)
    (hban : IsBanister G A C B u₀ R₀ w₀) (hu₀nw₀ : u₀ ≠ w₀)
    (hN₁sub : N₁ ⊆ {x : V | x ∉ F ∧ ∃ f ∈ F, G.Adj x f})
    (hNseesS : ∀ x ∈ {x : V | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}, ∃ y ∈ A ∪ B ∪ C, G.Adj x y)
    (hnoLS₁ : ∀ s ∈ N₁, ¬ IsLeftStar G A C B s) (hu₀N₁ : u₀ ∉ N₁) :
    ∀ x ∈ N₁, ∃ b ∈ B, G.Adj x b := by
  obtain ⟨-, ⟨-, hBne⟩, -⟩ := id hSC
  intro x hx
  by_contra hcb
  push Not at hcb
  have hxN := hN₁sub hx
  have hxS : x ∉ A ∪ B ∪ C := by
    intro hxS
    obtain ⟨f, hf, hadj⟩ := hxN.2
    exact hFanti hf hxS hadj.symm
  have hxu₀ : x ≠ u₀ := fun hc => hu₀N₁ (hc ▸ hx)
  have hw₀nF : w₀ ∉ F := by
    obtain ⟨y, hy⟩ := hBne
    exact not_mem_set_of_adj_strip hFanti (Or.inl (Or.inr hy)) (hw₀RS.complete y hy)
  obtain ⟨P, hP, hPint⟩ :=
    exists_path_interior_in hFconn hxN.2 hw₀F
  refine hnoLS₁ x hx (isLeftStar_of_path_to_right_end G hG hK4nd A C B hSC u₀ w₀ R₀ hban x hxS ?_
      hcb P hP
    (path_avoid hFout hP hPint hxS hw₀RS.notMem hxu₀ hu₀nw₀.symm hu₀nF) ?_)
  · obtain ⟨y, hy, hadj⟩ := hNseesS x hxN
    rcases hy with (hyA | hyB) | hyC
    · exact ⟨y, Or.inl hyA, hadj⟩
    · exact absurd hadj (hcb y hyB)
    · exact ⟨y, Or.inr hyC, hadj⟩
  · intro w hw y hy
    exact hFanti (hPint w hw) hy

/-- Let `G` be Berge with no nondegenerate appearance of `K₄`, let `(A, C, B)` be a step-connected
strip with a 1-breaker given by `F` and `Q`, and let `u₀-R₀-w₀` be a banister through `F`. Let `N₁`
be an anticomponent of the set of vertices outside `F` with a neighbour in `F`, containing a vertex
of `Q`, and suppose every such vertex has a neighbour in the strip. Then `N₁` contains a left star
or a right star. -/
theorem exists_star_mem_anticomponent [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4nd : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hno : ¬ AdmitsBalancedSkewPartition G)
    {A C B F N₁ : Set V} {u₀ w₀ q₀ : V} {R₀ : List V}
    (hSC : StepConnected G A C B)
    (hFout : ∀ v ∈ F, v ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hu₀F : ∃ f ∈ F, G.Adj u₀ f)
    (hw₀RS : IsRightStar G A C B w₀) (hw₀F : ∃ f ∈ F, G.Adj w₀ f)
    (hban : IsBanister G A C B u₀ R₀ w₀)
    (hN₁ : IsComponent Gᶜ {x : V | x ∉ F ∧ ∃ f ∈ F, G.Adj x f} N₁) (hq₀N₁ : q₀ ∈ N₁)
    (hNseesS : ∀ x ∈ {x : V | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}, ∃ y ∈ A ∪ B ∪ C, G.Adj x y) :
    ∃ s ∈ N₁, IsLeftStar G A C B s ∨ IsRightStar G A C B s := by
  classical
  obtain ⟨-, ⟨hAne, hBne⟩, -⟩ := id hSC
  obtain ⟨aq, haqA⟩ := hAne
  set N : Set V := {x : V | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}
  have hNnotS : ∀ x ∈ N, x ∉ A ∪ B ∪ C := by
    intro x hx hxS
    obtain ⟨f, hf, hadj⟩ := hx.2
    exact hFanti hf hxS hadj.symm
  have hu₀N : u₀ ∈ N :=
    ⟨not_mem_set_of_adj_strip hFanti (Or.inl (Or.inl haqA)) (hu₀LS.complete aq haqA), hu₀F⟩
  have hu₀nw₀ : u₀ ≠ w₀ := fun hc =>
      hw₀RS.anticomplete aq (Or.inl haqA) (hc ▸ hu₀LS.complete aq haqA)
  have hN₁complete : ∀ x ∈ N, x ∉ N₁ → ∀ y ∈ N₁, G.Adj x y := by
    intro x hxN hxN₁ y hyN₁
    obtain ⟨M, hM, hxM⟩ := exists_isComponent_mem Gᶜ N hxN
    have hMne : M ≠ N₁ := fun hc => hxN₁ (hc ▸ hxM)
    have hanti := anticomplete_of_isComponent Gᶜ hM hN₁ hMne hxM hyN₁
    have hxy : x ≠ y := fun hc => hxN₁ (hc ▸ hyN₁)
    by_contra hadj
    exact hanti ((SimpleGraph.compl_adj G x y).mpr ⟨hxy, hadj⟩)
  by_contra hcon
  push Not at hcon
  have hnoLS₁ : ∀ s ∈ N₁, ¬ IsLeftStar G A C B s := fun s hs => (hcon s hs).1
  have hu₀N₁ : u₀ ∉ N₁ := fun hc => (hcon u₀ hc).1 hu₀LS
  have hBCsub : B ∪ C ⊆ A ∪ B ∪ C := by
    rintro x (hx | hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  set N₂ : Set V := N \ N₁ with hN₂def
  set Yp : Set V := (F ∪ N)ᶜ with hYpdef
  have hSY : A ∪ B ∪ C ⊆ Yp := by
    intro x hx
    simp only [hYpdef, Set.mem_compl_iff, Set.mem_union, not_or]
    exact ⟨fun hc => hFout x hc hx, fun hc => hNnotS x hc hx⟩
  have hFY : G.IsAntiCompleteBetween F Yp := by
    intro f hf y hy hadj
    simp only [hYpdef, Set.mem_compl_iff, Set.mem_union, not_or] at hy
    exact hy.2 ⟨hy.1, f, hf, hadj.symm⟩
  have hFne : F.Nonempty := by obtain ⟨f, hf, -⟩ := hu₀F; exact ⟨f, hf⟩
  have hN₁ne : N₁.Nonempty := ⟨q₀, hq₀N₁⟩
  have hN₂ne : N₂.Nonempty := ⟨u₀, hu₀N, hu₀N₁⟩
  have hYne : Yp.Nonempty := ⟨aq, hSY (Or.inl (Or.inl haqA))⟩
  have hN₁B : ∀ x ∈ N₁, ∃ b ∈ B, G.Adj x b :=
    exists_adj_B_of_no_leftStar hG hK4nd hSC hFout hFconn hFanti hu₀N.1 hw₀RS hw₀F hban
      hu₀nw₀ hN₁.1 hNseesS hnoLS₁ hu₀N₁
  have hdisjBCN₁ : Disjoint (B ∪ C) N₁ := by
    rw [Set.disjoint_left]
    rintro x hx hxN₁
    rcases hx with hxB | hxC
    · exact hNnotS x (hN₁.1 hxN₁) (Or.inl (Or.inr hxB))
    · exact hNnotS x (hN₁.1 hxN₁) (Or.inr hxC)
  have hbalBC : Balanced G (B ∪ C) N₁ := by
    refine balanced_of_complete_anticomplete_vertex G hG (B ∪ C) N₁ u₀
        ?_ ?_ ?_
    · rintro (hc | hc)
      · exact hu₀LS.notMem (hBCsub hc)
      · exact hu₀N₁ hc
    · exact fun y hy => hN₁complete u₀ hu₀N hu₀N₁ y hy
    · exact hu₀LS.anticomplete
  have hbalF : Balanced G F N₁ := by
    refine (balanced_transfer G hG (B ∪ C) N₁ hbalBC F
        ?_).1
      (bc_connected hSC) ?_ ?_
    · intro f hf hcon
      rcases hcon with hc | hc
      · exact hFout f hf (hBCsub hc)
      · exact (hN₁.1 hc).1 hf
    · intro b hb
      obtain ⟨y, hy, hadj⟩ := hN₁B b hb
      exact ⟨y, Or.inl hy, hadj⟩
    · intro x hx f hf hadj
      exact hFanti hf (hBCsub hx) hadj.symm
  refine hno (balancedSkewPartition_of_four_sets G hG N₂ N₁ F Yp
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hN₂ne hN₁ne hFne hYne hFY ?_
    (Or.inr (Or.inr hbalF)))
  · ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, hN₂def, hYpdef, Set.mem_sdiff,
      Set.mem_compl_iff, not_or]
    by_cases hxF : x ∈ F
    · exact Or.inl (Or.inr hxF)
    by_cases hxN : x ∈ N
    · by_cases hxN₁ : x ∈ N₁
      · exact Or.inl (Or.inl (Or.inr hxN₁))
      · exact Or.inl (Or.inl (Or.inl ⟨hxN, hxN₁⟩))
    · exact Or.inr ⟨hxF, hxN⟩
  · exact Set.disjoint_left.mpr fun x hx hx' => hx.2 hx'
  · exact Set.disjoint_left.mpr fun x hx hx' => hx.1.1 hx'
  · exact Set.disjoint_left.mpr fun x hx hx' => hx' (Or.inr hx.1)
  · exact Set.disjoint_left.mpr fun x hx hx' => (hN₁.1 hx).1 hx'
  · exact Set.disjoint_left.mpr fun x hx hx' => hx' (Or.inr (hN₁.1 hx))
  · exact Set.disjoint_left.mpr fun x hx hx' => hx' (Or.inl hx)
  · exact fun x hx y hy => hN₁complete x hx.1 hx.2 y hy

/-- Let the 1-breaker given by `F` and `Q` have `|F| + |Q|` as large as possible. If `v` is outside
`F`, the strip and `Q`, sees both `F` and the strip, is not a left star, and `Q ∪ {v}` is
anticonnected, then `v` is not adjacent to any left star with a neighbour in `F`. -/
theorem not_adj_leftStar_of_maximal_oneBreaker [Finite V] {G : SimpleGraph V}
    {A C B F Q : Set V} {v : V} (hbr : IsOneBreaker G A C B F Q)
    (hmax : ∀ F' Q' : Set V, IsOneBreaker G A C B F' Q' →
      F'.ncard + Q'.ncard ≤ F.ncard + Q.ncard)
    (hvF : v ∉ F) (hvS : v ∉ A ∪ B ∪ C) (hvFnbr : ∃ f ∈ F, G.Adj v f)
    (hvSnbr : ∃ y ∈ A ∪ B ∪ C, G.Adj v y) (hvQ : v ∉ Q) (hvnotLS : ¬ IsLeftStar G A C B v)
    (hQvanti : AnticonnectedSet G (Q ∪ {v}))
    (hLSQ : ∀ u : V, IsLeftStar G A C B u → (∃ f ∈ F, G.Adj u f) → VertexComplete G u Q) :
    ∀ u : V, IsLeftStar G A C B u → (∃ f ∈ F, G.Adj u f) → ¬ G.Adj u v := by
  obtain ⟨hSC, hFblk, ⟨hQout, -⟩, ⟨hAnb, hBnb⟩, hQnbr, -, hQnoLS⟩ := id hbr
  have hQvcard : (Q ∪ ({v} : Set V)).ncard = Q.ncard + 1 := by
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hvQ Q.toFinite]
  intro u hu huF hadj
  have hbr' : IsOneBreaker G A C B F (Q ∪ {v}) := by
    refine ⟨hSC, hFblk, ⟨?_, hQvanti⟩, ⟨?_, ?_⟩, ?_, ⟨u, hu, huF, ?_⟩, ?_⟩
    · intro q hq
      rcases hq with hq | hq
      · exact hQout q hq
      · rw [show q = v from hq]
        rintro (hc | hc)
        · exact hvS hc
        · exact hvF hc
    · obtain ⟨a, ha, q, hq, hnq⟩ := hAnb
      exact ⟨a, ha, q, Or.inl hq, hnq⟩
    · obtain ⟨b, hb, q, hq, hnq⟩ := hBnb
      exact ⟨b, hb, q, Or.inl hq, hnq⟩
    · intro q hq
      rcases hq with hq | hq
      · exact hQnbr q hq
      · rw [show q = v from hq]
        exact ⟨hvFnbr, hvSnbr⟩
    · intro q hq
      rcases hq with hq | hq
      · exact hLSQ u hu huF q hq
      · rw [show q = v from hq]
        exact hadj
    · intro q hq
      rcases hq with hq | hq
      · exact hQnoLS q hq
      · rw [show q = v from hq]
        exact hvnotLS
  have hle := hmax F (Q ∪ {v}) hbr'
  rw [hQvcard] at hle
  omega

/-- Let `G` be Berge with no appearance of `K₄`, let `(A, C, B)` be a step-connected strip with a
1-breaker given by `F` and `Q`, and let `u₀-R₀-w₀` be a banister through `F`. If `v` is outside the
strip, has neighbours in `F` and in the strip, is neither a left star nor a right star, and is not
adjacent to `w₀`, then `v` is complete to `B`. -/
theorem vertexComplete_B_of_not_star [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    {A C B F : Set V} {u₀ w₀ v : V} {R₀ : List V}
    (hSC : StepConnected G A C B) (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hu₀F : ∃ f ∈ F, G.Adj u₀ f)
    (hw₀RS : IsRightStar G A C B w₀) (hw₀F : ∃ f ∈ F, G.Adj w₀ f)
    (hban : IsBanister G A C B u₀ R₀ w₀)
    (hvS : v ∉ A ∪ B ∪ C) (hvFnbr : ∃ f ∈ F, G.Adj v f)
    (hvSnbr : ∃ y ∈ A ∪ B ∪ C, G.Adj v y)
    (hvnotLS : ¬ IsLeftStar G A C B v) (hvnotRS : ¬ IsRightStar G A C B v)
    (hvnw₀ : ¬ G.Adj w₀ v) : VertexComplete G v B := by
  obtain ⟨-, ⟨hAne, hBne⟩, -⟩ := id hSC
  obtain ⟨xa, hxa⟩ := hAne
  obtain ⟨xb, hxb⟩ := hBne
  have hu₀nF : u₀ ∉ F := not_mem_set_of_adj_strip hFanti (Or.inl (Or.inl hxa)) (hu₀LS.complete
      xa hxa)
  have hw₀nF : w₀ ∉ F := not_mem_set_of_adj_strip hFanti (Or.inl (Or.inr hxb)) (hw₀RS.complete
      xb hxb)
  have hu₀nw₀ : u₀ ≠ w₀ := fun hc => hw₀RS.anticomplete xa (Or.inl hxa) (hc ▸ hu₀LS.complete xa hxa)
  have hvnew₀ : v ≠ w₀ := fun hc => hvnotRS (hc ▸ hw₀RS)
  have hvneu₀ : v ≠ u₀ := fun hc => hvnotLS (hc ▸ hu₀LS)
  obtain ⟨PA, hPA, hPAint⟩ :=
    exists_path_interior_in hFconn hvFnbr hu₀F
  obtain ⟨PB, hPB, hPBint⟩ :=
    exists_path_interior_in hFconn hvFnbr hw₀F
  have hPAavoid := path_avoid hFout hPA hPAint hvS hu₀LS.notMem hvnew₀ hu₀nw₀ hw₀nF
  have hPBavoid := path_avoid hFout hPB hPBint hvS hw₀RS.notMem hvneu₀ hu₀nw₀.symm hu₀nF
  have hPQint : G.IsAntiCompleteBetween
      ({w : V | w ∈ interior PA} ∪ {w : V | w ∈ interior PB}) (A ∪ B ∪ C) := by
    intro x hx y hy
    rcases hx with hx | hx
    · exact hFanti (hPAint x hx) hy
    · exact hFanti (hPBint x hx) hy
  rcases vertexComplete_B_or_isLeftStar_of_paths G hG hK4 A C B hSC u₀ w₀ R₀ hban v hvS hvSnbr
      (fun hc => hvnw₀ hc.symm) PA PB hPA hPAavoid hPB hPBavoid hPQint with h | h
  · exact h
  · exact absurd h hvnotLS

/-- Glue the antipath `pq` from `v` to `q_k` to the path `y-z-st` of `Gᶜ`. In `Gᶜ`, the only
edges between them are `q_k y` and `v st`. -/
private theorem compl_adj_cross_iff {G : SimpleGraph V} {Q : Set V} {v qk : V} {pq : List V}
    (hpqFrom : IsAntipathFrom G pq v qk) (hvneqk : v ≠ qk) (hqkQ : qk ∈ Q)
    (hintQ : ∀ z ∈ interior pq, z ∈ Q) {st y z : V} (hypq : y ∉ pq)
    (hstQ : ∀ q ∈ Q, G.Adj st q) (hvy : G.Adj v y) (hvz : G.Adj v z) (hvst : ¬ G.Adj v st)
    (hvnst : v ≠ st) (hqky : ¬ G.Adj qk y) (hqkz : G.Adj qk z)
    (hinty : ∀ w ∈ interior pq, G.Adj w y) (hintz : ∀ w ∈ interior pq, G.Adj w z)
    (hyst : y ≠ st) (hzst : z ≠ st) (hyz : y ≠ z) :
    ∀ x ∈ pq, ∀ w ∈ [y, z, st], (Gᶜ.Adj x w ↔ (x = qk ∧ w = y) ∨ (x = v ∧ w = st)) := by
  intro x hx w hw
  have hwcase : w = y ∨ w = z ∨ w = st := by simpa using hw
  have hxcase : x = v ∨ x = qk ∨ x ∈ interior pq := by
    by_cases h1 : x = v
    · exact Or.inl h1
    by_cases h2 : x = qk
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ((mem_interior_iff_of_pathFrom hpqFrom).mpr ⟨hx, h1, h2⟩))
  have hnotG : ∀ p1 p2 : V, G.Adj p1 p2 → ¬ Gᶜ.Adj p1 p2 :=
    fun p1 p2 h hc => ((SimpleGraph.compl_adj G p1 p2).mp hc).2 h
  rcases hxcase with rfl | rfl | hxint
  · rcases hwcase with rfl | rfl | rfl
    · exact iff_of_false (hnotG _ _ hvy)
        (by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [hvneqk h, hyst h])
    · exact iff_of_false (hnotG _ _ hvz)
        (by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [hvneqk h, hzst h])
    · exact iff_of_true ((SimpleGraph.compl_adj G _ _).mpr ⟨hvnst, hvst⟩) (Or.inr ⟨rfl, rfl⟩)
  · rcases hwcase with rfl | rfl | rfl
    · exact iff_of_true ((SimpleGraph.compl_adj G _ _).mpr
        ⟨fun hc => hypq (hc ▸ (isPathFrom_ends_mem hpqFrom).2), hqky⟩)
        (Or.inl ⟨rfl, rfl⟩)
    · exact iff_of_false (hnotG _ _ hqkz)
        (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [hyz h.symm, hvneqk h.symm])
    · exact iff_of_false (hnotG _ _ (hstQ _ hqkQ).symm)
        (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [hyst h.symm, hvneqk h.symm])
  · have hxv : x ≠ v := ((mem_interior_iff_of_pathFrom hpqFrom).mp hxint).2.1
    have hxqk : x ≠ qk := ((mem_interior_iff_of_pathFrom hpqFrom).mp hxint).2.2
    rcases hwcase with rfl | rfl | rfl
    · exact iff_of_false (hnotG _ _ (hinty x hxint))
        (by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [hxqk h, hxv h])
    · exact iff_of_false (hnotG _ _ (hintz x hxint))
        (by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [hxqk h, hxv h])
    · exact iff_of_false (hnotG _ _ (hstQ x (hintQ x hxint)).symm)
        (by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [hxqk h, hxv h])

/-- Let `G` be Berge, and let `v-⋯-q_k` be an antipath with at least two vertices and an even number
of vertices, avoiding the strip, with the stars `u₀` and `w₀` complete to `Q` and not adjacent to
`v`. Then for `a ∈ A` and `b ∈ B`, if `q_k` sees exactly one of `a` and `b`, then `a` and `b` are
adjacent. -/
theorem complete_cross_pairs_of_antipath_end {G : SimpleGraph V} (hG : IsBerge G)
    {A C B Q : Set V} {u₀ w₀ v qk : V} {pq : List V}
    (hdAB : Disjoint A B) (hpqFrom : IsAntipathFrom G pq v qk) (hpqlen2 : 2 ≤ pq.length)
    (hvneqk : v ≠ qk) (hqkQ : qk ∈ Q) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x)
    (hintQ : ∀ z ∈ interior pq, z ∈ Q)
    (hintAB : ∀ z ∈ interior pq, ∀ x ∈ A ∪ B, G.Adj z x)
    (hSnotpq : ∀ y ∈ A ∪ B ∪ C, y ∉ pq) (hpqEven : Even pq.length)
    (hu₀LS : IsLeftStar G A C B u₀) (hw₀RS : IsRightStar G A C B w₀)
    (hu₀notpq : u₀ ∉ pq) (hw₀notpq : w₀ ∉ pq)
    (hu₀Q : ∀ q ∈ Q, G.Adj u₀ q) (hw₀Q : ∀ q ∈ Q, G.Adj w₀ q)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hvneu₀ : v ≠ u₀) (hvnew₀ : v ≠ w₀) :
    (∀ a ∈ A, G.Adj qk a → ∀ b ∈ B, ¬ G.Adj qk b → G.Adj a b) ∧
      (∀ a ∈ A, ¬ G.Adj qk a → ∀ b ∈ B, G.Adj qk b → G.Adj a b) := by
  refine ⟨?_, ?_⟩
  · intro a haA hqka b hbB hqkb
    by_contra hnab
    have hbw₀ : b ≠ w₀ := fun hc => hw₀RS.notMem (Or.inl (Or.inr (hc ▸ hbB)))
    have haw₀ : a ≠ w₀ := fun hc => hw₀RS.notMem (Or.inl (Or.inl (hc ▸ haA)))
    have hba : b ≠ a := fun hc => Set.disjoint_left.mp hdAB haA (hc ▸ hbB)
    have hR : IsPathFrom Gᶜ [b, a, w₀] b w₀ := by
      refine ⟨isPathList_three_of_adj (by simp [hba, hbw₀, haw₀]) ?_ ?_ ?_, rfl, by simp⟩
      · exact (SimpleGraph.compl_adj G b a).mpr ⟨hba, fun hc => hnab hc.symm⟩
      · exact (SimpleGraph.compl_adj G a w₀).mpr
          ⟨haw₀, fun hc => hw₀RS.anticomplete a (Or.inl haA) hc.symm⟩
      · exact fun hc => ((SimpleGraph.compl_adj G b w₀).mp hc).2 (hw₀RS.complete b hbB).symm
    have hhole : IsHoleList Gᶜ (pq ++ [b, a, w₀]) := by
      refine glue_hole (G := Gᶜ) hpqFrom hR ?_ ?_
        (by simp only [List.length_cons, List.length_nil]; omega)
      · intro x hx hcon
        have : x = b ∨ x = a ∨ x = w₀ := by simpa using hcon
        rcases this with rfl | rfl | rfl
        · exact hSnotpq x (Or.inl (Or.inr hbB)) hx
        · exact hSnotpq x (Or.inl (Or.inl haA)) hx
        · exact hw₀notpq hx
      · exact compl_adj_cross_iff hpqFrom hvneqk hqkQ hintQ (hSnotpq b (Or.inl (Or.inr hbB)))
          hw₀Q (hvAB b (Or.inr hbB)) (hvAB a (Or.inl haA))
          (fun hc => hvnw₀ hc.symm) hvnew₀ hqkb hqka
          (fun w hw => hintAB w hw b (Or.inr hbB)) (fun w hw => hintAB w hw a (Or.inl haA))
          hbw₀ haw₀ hba
    have hev := hG.even_of_isHoleList_compl hhole
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev
    rw [Nat.even_iff] at hev
    rw [Nat.even_iff] at hpqEven
    omega
  · intro a haA hqka b hbB hqkb
    by_contra hnab
    have hbu₀ : b ≠ u₀ := fun hc => hu₀LS.notMem (Or.inl (Or.inr (hc ▸ hbB)))
    have hau₀ : a ≠ u₀ := fun hc => hu₀LS.notMem (Or.inl (Or.inl (hc ▸ haA)))
    have hab : a ≠ b := fun hc => Set.disjoint_left.mp hdAB haA (hc ▸ hbB)
    have hR : IsPathFrom Gᶜ [a, b, u₀] a u₀ := by
      refine ⟨isPathList_three_of_adj (by simp [hab, hbu₀, hau₀]) ?_ ?_ ?_, rfl, by simp⟩
      · exact (SimpleGraph.compl_adj G a b).mpr ⟨hab, hnab⟩
      · exact (SimpleGraph.compl_adj G b u₀).mpr
          ⟨hbu₀, fun hc => hu₀LS.anticomplete b (Or.inl hbB) hc.symm⟩
      · exact fun hc => ((SimpleGraph.compl_adj G a u₀).mp hc).2 (hu₀LS.complete a haA).symm
    have hhole : IsHoleList Gᶜ (pq ++ [a, b, u₀]) := by
      refine glue_hole (G := Gᶜ) hpqFrom hR ?_ ?_
        (by simp only [List.length_cons, List.length_nil]; omega)
      · intro x hx hcon
        have : x = a ∨ x = b ∨ x = u₀ := by simpa using hcon
        rcases this with rfl | rfl | rfl
        · exact hSnotpq x (Or.inl (Or.inl haA)) hx
        · exact hSnotpq x (Or.inl (Or.inr hbB)) hx
        · exact hu₀notpq hx
      · exact compl_adj_cross_iff hpqFrom hvneqk hqkQ hintQ (hSnotpq a (Or.inl (Or.inl haA)))
          hu₀Q (hvAB a (Or.inl haA)) (hvAB b (Or.inr hbB))
          (fun hc => hvnu₀ hc.symm) hvneu₀ hqka hqkb
          (fun w hw => hintAB w hw a (Or.inl haA)) (fun w hw => hintAB w hw b (Or.inr hbB))
          hau₀ hbu₀ hab
    have hev := hG.even_of_isHoleList_compl hhole
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev
    rw [Nat.even_iff] at hev
    rw [Nat.even_iff] at hpqEven
    omega

/-- Let `G` be Berge with no nondegenerate appearance of `K₄`, let `(A, C, B)` be a step-connected
strip with a 1-breaker given by `F` and `Q`, and let `u₀-R₀-w₀` be a banister through `F`. If `q_k`
is outside the strip, has neighbours in `F` and in the strip, and is not a left star, then `q_k`
has a neighbour in `B`. -/
theorem exists_adj_mem_B_of_not_leftStar [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4nd : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    {A C B F : Set V} {u₀ w₀ qk : V} {R₀ : List V}
    (hSC : StepConnected G A C B) (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hw₀RS : IsRightStar G A C B w₀)
    (hw₀F : ∃ f ∈ F, G.Adj w₀ f) (hban : IsBanister G A C B u₀ R₀ w₀)
    (hqkS : qk ∉ A ∪ B ∪ C) (hqkFnbr : ∃ f ∈ F, G.Adj qk f)
    (hqkSnbr : ∃ y ∈ A ∪ B ∪ C, G.Adj qk y) (hqknoLS : ¬ IsLeftStar G A C B qk) :
    ∃ b ∈ B, G.Adj qk b := by
  obtain ⟨-, ⟨hAne, hBne⟩, -⟩ := id hSC
  obtain ⟨xa, hxa⟩ := hAne
  obtain ⟨xb, hxb⟩ := hBne
  have hu₀nF : u₀ ∉ F := not_mem_set_of_adj_strip hFanti (Or.inl (Or.inl hxa)) (hu₀LS.complete
      xa hxa)
  have hw₀nF : w₀ ∉ F := not_mem_set_of_adj_strip hFanti (Or.inl (Or.inr hxb)) (hw₀RS.complete
      xb hxb)
  have hu₀nw₀ : u₀ ≠ w₀ := fun hc => hw₀RS.anticomplete xa (Or.inl hxa) (hc ▸ hu₀LS.complete xa hxa)
  have hqkneu₀ : qk ≠ u₀ := fun hc => hqknoLS (hc ▸ hu₀LS)
  obtain ⟨PQB, hPQB, hPQBint⟩ :=
    exists_path_interior_in hFconn hqkFnbr hw₀F
  by_contra hcon
  have hcon' : VertexAnticomplete G qk B := fun b hb hadj => hcon ⟨b, hb, hadj⟩
  refine hqknoLS (isLeftStar_of_path_to_right_end G hG hK4nd A C B hSC u₀ w₀ R₀ hban qk hqkS
      ?_ hcon'
    PQB hPQB (path_avoid hFout hPQB hPQBint hqkS hw₀RS.notMem hqkneu₀ hu₀nw₀.symm hu₀nF) ?_)
  · obtain ⟨y, hy, hadjy⟩ := hqkSnbr
    rcases hy with (hyA | hyB) | hyC
    · exact ⟨y, Or.inl hyA, hadjy⟩
    · exact absurd hadjy (hcon' y hyB)
    · exact ⟨y, Or.inr hyC, hadjy⟩
  · exact fun x hx y hy => hFanti (hPQBint x hx) hy

/-- Every vertex of a path from `u` to `w` is `u`, `w` or an interior vertex. -/
private theorem eq_or_eq_or_mem_interior {G : SimpleGraph V} {P : List V} {u w x : V}
    (hP : IsPathFrom G P u w) (hx : x ∈ P) : x = u ∨ x = w ∨ x ∈ interior P := by
  by_cases h1 : x = u
  · exact Or.inl h1
  by_cases h2 : x = w
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ((mem_interior_iff_of_pathFrom hP).mpr ⟨hx, h1, h2⟩))

/-- Let `u₀` be a left-star and `w₀` a right-star of a strip, and let `v` be a vertex outside the
strip, complete to `A ∪ B` and adjacent to neither `u₀` nor `w₀`. If `a₁ ∈ A` is not adjacent to
`bb₂ ∈ B`, then `u₀` and `w₀` are not adjacent: otherwise `v-a₁-u₀-w₀-bb₂-v` is a hole of length
five. -/
private theorem not_adj_stars_of_common_anti {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {u₀ w₀ v a₁ bb₂ : V} (hdAB : Disjoint A B)
    (hu₀LS : IsLeftStar G A C B u₀) (hw₀RS : IsRightStar G A C B w₀) (hu₀nw₀ : u₀ ≠ w₀)
    (hvS : v ∉ A ∪ B ∪ C) (hvneu₀ : v ≠ u₀) (hvnew₀ : v ≠ w₀)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x)
    (ha₁A : a₁ ∈ A) (hb₂B : bb₂ ∈ B) (hna₁b₂ : ¬ G.Adj a₁ bb₂) : ¬ G.Adj u₀ w₀ := by
  have ha₁S : a₁ ∈ A ∪ B ∪ C := Or.inl (Or.inl ha₁A)
  have hb₂S : bb₂ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₂B)
  intro hadj
  have hne1 : a₁ ≠ u₀ := fun hc => hu₀LS.notMem (hc ▸ ha₁S)
  have hne2 : a₁ ≠ w₀ := fun hc => hw₀RS.notMem (hc ▸ ha₁S)
  have hne3 : a₁ ≠ bb₂ := fun h => Set.disjoint_left.mp hdAB ha₁A (h ▸ hb₂B)
  have hne4 : bb₂ ≠ u₀ := fun hc => hu₀LS.notMem (hc ▸ hb₂S)
  have hne5 : bb₂ ≠ w₀ := fun hc => hw₀RS.notMem (hc ▸ hb₂S)
  have hpath : IsPathList G [a₁, u₀, w₀, bb₂] := by
    refine isPathList_four
      (by simp [hne1, hne2, hne3, hu₀nw₀, Ne.symm hne4, Ne.symm hne5])
      (hu₀LS.complete a₁ ha₁A).symm hadj (hw₀RS.complete bb₂ hb₂B)
      (fun hc => hw₀RS.anticomplete a₁ (Or.inl ha₁A) hc.symm) hna₁b₂
      (hu₀LS.anticomplete bb₂ (Or.inl hb₂B))
  have hpf : IsPathFrom G [a₁, u₀, w₀, bb₂] a₁ bb₂ := ⟨hpath, rfl, by simp⟩
  have hvnotmem : v ∉ [a₁, u₀, w₀, bb₂] := by
    intro hmem
    have : v = a₁ ∨ v = u₀ ∨ v = w₀ ∨ v = bb₂ := by simpa using hmem
    rcases this with h | h | h | h
    · exact hvS (h ▸ ha₁S)
    · exact hvneu₀ h
    · exact hvnew₀ h
    · exact hvS (h ▸ hb₂S)
  have hhole : IsHoleList G (v :: [a₁, u₀, w₀, bb₂]) := by
    refine isHoleList_of_path_add_vertex hpf (by rw [pathLength.eq_1]; simp)
      (hvAB a₁ (Or.inl ha₁A)) (hvAB bb₂ (Or.inr hb₂B)) hvnotmem ?_
    intro x hx
    have : x = u₀ ∨ x = w₀ := by simpa [interior] using hx
    rcases this with h | h
    · exact fun hc => hvnu₀ (h ▸ hc).symm
    · exact fun hc => hvnw₀ (h ▸ hc).symm
  have hev := hG.even_of_isHoleList hhole
  simp only [holeLength, List.length_cons, List.length_nil] at hev
  rw [Nat.even_iff] at hev
  omega

/-- Let `u₀` be a left-star and `w₀` a nonadjacent right-star of a strip, let `F` be a set off the
strip and anticomplete to it, and let `a₁ bb₁` be an edge from `A` to `B`. Then `u₀` and `w₀` have
no common neighbour `f` in `F`: otherwise `f-u₀-a₁-bb₁-w₀-f` is a hole of length five. -/
private theorem not_common_neighbour_of_stars {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F : Set V} {u₀ w₀ a₁ bb₁ : V} (hdAB : Disjoint A B)
    (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hw₀RS : IsRightStar G A C B w₀)
    (hu₀nw₀ : u₀ ≠ w₀) (hu₀nF : u₀ ∉ F) (hw₀nF : w₀ ∉ F)
    (ha₁A : a₁ ∈ A) (hb₁B : bb₁ ∈ B) (ha₁b₁ : G.Adj a₁ bb₁) (hu₀w₀nadj : ¬ G.Adj u₀ w₀) :
    ∀ f ∈ F, G.Adj u₀ f → ¬ G.Adj w₀ f := by
  have ha₁S : a₁ ∈ A ∪ B ∪ C := Or.inl (Or.inl ha₁A)
  have hb₁S : bb₁ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₁B)
  intro f hfF hu₀f hw₀f
  have hne1 : u₀ ≠ a₁ := fun hc => hu₀LS.notMem (hc ▸ ha₁S)
  have hne2 : u₀ ≠ bb₁ := fun hc => hu₀LS.notMem (hc ▸ hb₁S)
  have hne3 : a₁ ≠ bb₁ := fun h => Set.disjoint_left.mp hdAB ha₁A (h ▸ hb₁B)
  have hne4 : a₁ ≠ w₀ := fun hc => hw₀RS.notMem (hc ▸ ha₁S)
  have hne5 : bb₁ ≠ w₀ := fun hc => hw₀RS.notMem (hc ▸ hb₁S)
  have hpath : IsPathList G [u₀, a₁, bb₁, w₀] :=
    isPathList_four
      (by simp [hne1, hne2, hu₀nw₀, hne3, hne4, hne5])
      (hu₀LS.complete a₁ ha₁A) ha₁b₁ (hw₀RS.complete bb₁ hb₁B).symm
      (hu₀LS.anticomplete bb₁ (Or.inl hb₁B)) hu₀w₀nadj
      (fun hc => hw₀RS.anticomplete a₁ (Or.inl ha₁A) hc.symm)
  have hpf : IsPathFrom G [u₀, a₁, bb₁, w₀] u₀ w₀ := ⟨hpath, rfl, by simp⟩
  have hfnotmem : f ∉ [u₀, a₁, bb₁, w₀] := by
    intro hmem
    have hc : f = u₀ ∨ f = a₁ ∨ f = bb₁ ∨ f = w₀ := by simpa using hmem
    rcases hc with h | h | h | h
    · exact hu₀nF (h ▸ hfF)
    · exact hFout f hfF (h ▸ ha₁S)
    · exact hFout f hfF (h ▸ hb₁S)
    · exact hw₀nF (h ▸ hfF)
  have hhole : IsHoleList G (f :: [u₀, a₁, bb₁, w₀]) := by
    refine isHoleList_of_path_add_vertex hpf
      (by rw [pathLength.eq_1]; simp) hu₀f.symm hw₀f.symm hfnotmem ?_
    intro x hx
    have hc : x = a₁ ∨ x = bb₁ := by simpa [interior] using hx
    rcases hc with h | h
    · exact fun hadj => hFanti hfF ha₁S (h ▸ hadj)
    · exact fun hadj => hFanti hfF hb₁S (h ▸ hadj)
  have hev := hG.even_of_isHoleList hhole
  simp only [holeLength, List.length_cons, List.length_nil] at hev
  rw [Nat.even_iff] at hev
  omega

/-- In `not_adj_ends_and_interior_neighbours`, the vertex `v` has a neighbour in the interior of
`PP`. Otherwise `PP` followed by `b₂-v-a₁` is a hole, and it is odd because `PP` has an even number
of vertices. -/
private theorem exists_adj_interior_of_common_anti {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F : Set V} {u₀ w₀ v a₁ bb₂ : V} {PP : List V}
    (hdAB : Disjoint A B) (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C)
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hw₀RS : IsRightStar G A C B w₀) (hu₀nw₀ : u₀ ≠ w₀)
    (hvS : v ∉ A ∪ B ∪ C) (hvF : v ∉ F) (hvneu₀ : v ≠ u₀) (hvnew₀ : v ≠ w₀)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x)
    (ha₁A : a₁ ∈ A) (hb₂B : bb₂ ∈ B) (hna₁b₂ : ¬ G.Adj a₁ bb₂)
    (hPP : IsPathFrom G PP u₀ w₀) (hPPint : ∀ x ∈ interior PP, x ∈ F)
    (hPP3 : 3 ≤ PP.length) (hPPeven : Even PP.length) :
    ∃ z ∈ interior PP, G.Adj v z := by
  have hABne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy =>
    Set.disjoint_left.mp hdAB hx (hxy ▸ hy)
  have ha₁S : a₁ ∈ A ∪ B ∪ C := Or.inl (Or.inl ha₁A)
  have hb₂S : bb₂ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₂B)
  have hPPmem : ∀ x ∈ PP, x = u₀ ∨ x = w₀ ∨ x ∈ interior PP := fun x hx =>
    eq_or_eq_or_mem_interior hPP hx
  have hPPoutS : ∀ x ∈ PP, x ∉ A ∪ B ∪ C := by
    intro x hx
    rcases hPPmem x hx with h | h | h
    · rw [h]; exact hu₀LS.notMem
    · rw [h]; exact hw₀RS.notMem
    · exact hFout x (hPPint x h)
  by_contra hcon
  have hcon' : ∀ z ∈ interior PP, ¬ G.Adj v z := fun z hz hadj => hcon ⟨z, hz, hadj⟩
  have hb₂nev : bb₂ ≠ v := fun hc => hvS (hc ▸ hb₂S)
  have hvnea₁ : v ≠ a₁ := fun hc => hvS (hc ▸ ha₁S)
  have hb₂nea₁ : bb₂ ≠ a₁ := (hABne a₁ ha₁A bb₂ hb₂B).symm
  have hR : IsPathFrom G [bb₂, v, a₁] bb₂ a₁ := by
    refine ⟨isPathList_three_of_adj (by simp [hb₂nev, hvnea₁, hb₂nea₁]) ?_ ?_ ?_, rfl, by simp⟩
    · exact (hvAB bb₂ (Or.inr hb₂B)).symm
    · exact hvAB a₁ (Or.inl ha₁A)
    · exact fun hc => hna₁b₂ hc.symm
  have hcross2 : ∀ x ∈ PP, ∀ t ∈ [bb₂, v, a₁],
      (G.Adj x t ↔ (x = w₀ ∧ t = bb₂) ∨ (x = u₀ ∧ t = a₁)) := by
    intro x hx t ht
    have htc : t = bb₂ ∨ t = v ∨ t = a₁ := by simpa using ht
    rcases hPPmem x hx with hxc | hxc | hxint
    · rw [hxc]
      rcases htc with h | h | h <;> rw [h]
      · exact iff_of_false (hu₀LS.anticomplete bb₂ (Or.inl hb₂B))
          (by rintro (⟨hc, -⟩ | ⟨-, hc⟩); exacts [hu₀nw₀ hc, hb₂nea₁ hc])
      · exact iff_of_false hvnu₀
          (by rintro (⟨hc, -⟩ | ⟨-, hc⟩); exacts [hu₀nw₀ hc, hvnea₁ hc])
      · exact iff_of_true (hu₀LS.complete a₁ ha₁A) (Or.inr ⟨rfl, rfl⟩)
    · rw [hxc]
      rcases htc with h | h | h <;> rw [h]
      · exact iff_of_true (hw₀RS.complete bb₂ hb₂B) (Or.inl ⟨rfl, rfl⟩)
      · exact iff_of_false hvnw₀
          (by rintro (⟨-, hc⟩ | ⟨hc, -⟩); exacts [hb₂nev hc.symm, hu₀nw₀ hc.symm])
      · exact iff_of_false (fun hc => hw₀RS.anticomplete a₁ (Or.inl ha₁A) hc)
          (by rintro (⟨-, hc⟩ | ⟨hc, -⟩); exacts [hb₂nea₁ hc.symm, hu₀nw₀ hc.symm])
    · have hxF : x ∈ F := hPPint x hxint
      have hxn := ((mem_interior_iff_of_pathFrom hPP).mp hxint).2
      rcases htc with h | h | h <;> rw [h]
      · exact iff_of_false (hFanti hxF hb₂S)
          (by rintro (⟨hc, -⟩ | ⟨hc, -⟩); exacts [hxn.2 hc, hxn.1 hc])
      · exact iff_of_false (fun hadj => hcon' x hxint hadj.symm)
          (by rintro (⟨hc, -⟩ | ⟨hc, -⟩); exacts [hxn.2 hc, hxn.1 hc])
      · exact iff_of_false (hFanti hxF ha₁S)
          (by rintro (⟨hc, -⟩ | ⟨hc, -⟩); exacts [hxn.2 hc, hxn.1 hc])
  have hhole : IsHoleList G (PP ++ [bb₂, v, a₁]) := by
    refine glue_hole hPP hR ?_ hcross2
      (by simp only [List.length_cons, List.length_nil]; omega)
    intro x hx hmem
    have hc : x = bb₂ ∨ x = v ∨ x = a₁ := by simpa using hmem
    rcases hc with h | h | h
    · exact hPPoutS x hx (h ▸ hb₂S)
    · exact hvF (h ▸ (hPPint x (by
        rcases hPPmem x hx with h1 | h1 | h1
        · exact absurd (h1 ▸ h : u₀ = v) (Ne.symm hvneu₀)
        · exact absurd (h1 ▸ h : w₀ = v) (Ne.symm hvnew₀)
        · exact h1)))
    · exact hPPoutS x hx (h ▸ ha₁S)
  have hev := hG.even_of_isHoleList hhole
  simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev
  rw [Nat.even_iff] at hev
  rw [Nat.even_iff] at hPPeven
  omega

/-- Let `G` be Berge, let `u₀` and `w₀` be stars complete to `Q`, and let `a₁b₁`, `a₂b₂` be edges of
a step with `a₁` not adjacent to `b₂`. If `PP` is a path from `u₀` to `w₀` with interior in `F`,
then `u₀` and `w₀` are not adjacent, they have no common neighbour in `F`, and both `v` and `q_k`
have neighbours in the interior of `PP`. -/
theorem not_adj_ends_and_interior_neighbours {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F Q : Set V} {u₀ w₀ v qk a₁ bb₁ a₂ bb₂ : V} {PP : List V}
    (hdAB : Disjoint A B) (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C)
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hw₀RS : IsRightStar G A C B w₀)
    (hu₀nw₀ : u₀ ≠ w₀) (hu₀nF : u₀ ∉ F) (hw₀nF : w₀ ∉ F)
    (hvS : v ∉ A ∪ B ∪ C) (hvF : v ∉ F) (hvneu₀ : v ≠ u₀) (hvnew₀ : v ≠ w₀)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x)
    (hqkQ : qk ∈ Q) (hqknF : qk ∉ F) (hqkneu₀ : qk ≠ u₀) (hqknew₀ : qk ≠ w₀)
    (hu₀Q : ∀ q ∈ Q, G.Adj u₀ q) (hw₀Q : ∀ q ∈ Q, G.Adj w₀ q)
    (ha₁A : a₁ ∈ A) (hb₁B : bb₁ ∈ B) (ha₂A : a₂ ∈ A) (hb₂B : bb₂ ∈ B)
    (hna₁b₂ : ¬ G.Adj a₁ bb₂) (ha₁b₁ : G.Adj a₁ bb₁) (ha₂b₂ : G.Adj a₂ bb₂)
    (hPP : IsPathFrom G PP u₀ w₀) (hPPint : ∀ x ∈ interior PP, x ∈ F) :
    ¬ G.Adj u₀ w₀ ∧ (∀ f ∈ F, G.Adj u₀ f → ¬ G.Adj w₀ f) ∧
      (∃ z ∈ interior PP, G.Adj v z) ∧ (∃ z ∈ interior PP, G.Adj qk z) := by
  have hABne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy =>
    Set.disjoint_left.mp hdAB hx (hxy ▸ hy)
  have ha₁S : a₁ ∈ A ∪ B ∪ C := Or.inl (Or.inl ha₁A)
  have ha₂S : a₂ ∈ A ∪ B ∪ C := Or.inl (Or.inl ha₂A)
  have hb₂S : bb₂ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₂B)
  have hb₂nea₂ : bb₂ ≠ a₂ := (hABne a₂ ha₂A bb₂ hb₂B).symm
  have hu₀w₀nadj : ¬ G.Adj u₀ w₀ :=
    not_adj_stars_of_common_anti hG hdAB hu₀LS hw₀RS hu₀nw₀ hvS hvneu₀ hvnew₀ hvnu₀ hvnw₀ hvAB
      ha₁A hb₂B hna₁b₂
  have hnoCommon : ∀ f ∈ F, G.Adj u₀ f → ¬ G.Adj w₀ f :=
    not_common_neighbour_of_stars hG hdAB hFout hFanti hu₀LS hw₀RS hu₀nw₀ hu₀nF hw₀nF ha₁A hb₁B
      ha₁b₁ hu₀w₀nadj
  have hPP3 : 3 ≤ PP.length :=
    three_le_length_of_not_adj hPP hu₀nw₀ hu₀w₀nadj
  have hPPmem : ∀ x ∈ PP, x = u₀ ∨ x = w₀ ∨ x ∈ interior PP := fun x hx =>
    eq_or_eq_or_mem_interior hPP hx
  have hPPoutS : ∀ x ∈ PP, x ∉ A ∪ B ∪ C := by
    intro x hx
    rcases hPPmem x hx with h | h | h
    · rw [h]; exact hu₀LS.notMem
    · rw [h]; exact hw₀RS.notMem
    · exact hFout x (hPPint x h)
  have hcross1 : ∀ x ∈ PP, ∀ t ∈ [bb₂, a₂],
      (G.Adj x t ↔ (x = w₀ ∧ t = bb₂) ∨ (x = u₀ ∧ t = a₂)) := by
    intro x hx t ht
    have htc : t = bb₂ ∨ t = a₂ := by simpa using ht
    rcases hPPmem x hx with hxc | hxc | hxint
    · rw [hxc]
      rcases htc with h | h <;> rw [h]
      · exact iff_of_false (hu₀LS.anticomplete bb₂ (Or.inl hb₂B))
          (by rintro (⟨hc, -⟩ | ⟨-, hc⟩); exacts [hu₀nw₀ hc, hb₂nea₂ hc])
      · exact iff_of_true (hu₀LS.complete a₂ ha₂A) (Or.inr ⟨rfl, rfl⟩)
    · rw [hxc]
      rcases htc with h | h <;> rw [h]
      · exact iff_of_true (hw₀RS.complete bb₂ hb₂B) (Or.inl ⟨rfl, rfl⟩)
      · exact iff_of_false (hw₀RS.anticomplete a₂ (Or.inl ha₂A))
          (by rintro (⟨-, hc⟩ | ⟨hc, -⟩); exacts [hb₂nea₂ hc.symm, hu₀nw₀ hc.symm])
    · have hxF : x ∈ F := hPPint x hxint
      have hxn := ((mem_interior_iff_of_pathFrom hPP).mp hxint).2
      rcases htc with h | h <;> rw [h]
      · exact iff_of_false (hFanti hxF hb₂S)
          (by rintro (⟨hc, -⟩ | ⟨hc, -⟩); exacts [hxn.2 hc, hxn.1 hc])
      · exact iff_of_false (hFanti hxF ha₂S)
          (by rintro (⟨hc, -⟩ | ⟨hc, -⟩); exacts [hxn.2 hc, hxn.1 hc])
  have hPPeven : Even PP.length := by
    have hRpath1 : IsPathFrom G [bb₂, a₂] bb₂ a₂ :=
      ⟨isPathList_pair ha₂b₂.symm, rfl, by simp⟩
    have hhole1 : IsHoleList G (PP ++ [bb₂, a₂]) := by
      refine glue_hole hPP hRpath1 ?_ hcross1
        (by simp only [List.length_cons, List.length_nil]; omega)
      intro x hx hmem
      have hc : x = bb₂ ∨ x = a₂ := by simpa using hmem
      rcases hc with h | h
      · exact hPPoutS x hx (h ▸ hb₂S)
      · exact hPPoutS x hx (h ▸ ha₂S)
    have hev := hG.even_of_isHoleList hhole1
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev
    rw [Nat.even_iff] at hev ⊢
    omega
  have hvPP : ∃ z ∈ interior PP, G.Adj v z :=
    exists_adj_interior_of_common_anti hG hdAB hFout hFanti hu₀LS hw₀RS hu₀nw₀ hvS hvF hvneu₀
      hvnew₀ hvnu₀ hvnw₀ hvAB ha₁A hb₂B hna₁b₂ hPP hPPint hPP3 hPPeven
  have hqknotPP : qk ∉ PP := by
    intro hmem
    rcases hPPmem qk hmem with h | h | h
    · exact hqkneu₀ h
    · exact hqknew₀ h
    · exact hqknF (hPPint qk h)
  have hqkPP : ∃ z ∈ interior PP, G.Adj qk z := by
    by_contra hcon
    have hcon' : ∀ z ∈ interior PP, ¬ G.Adj qk z := fun z hz hadj => hcon ⟨z, hz, hadj⟩
    have hhole : IsHoleList G (qk :: PP) :=
      isHoleList_of_path_add_vertex hPP
        (by rw [pathLength.eq_1]; omega) (hu₀Q qk hqkQ).symm (hw₀Q qk hqkQ).symm
        hqknotPP hcon'
    have hev := hG.even_of_isHoleList hhole
    simp only [holeLength, List.length_cons] at hev
    rw [Nat.even_iff] at hev
    rw [Nat.even_iff] at hPPeven
    omega
  exact ⟨hu₀w₀nadj, hnoCommon, hvPP, hqkPP⟩

/-- The case of `false_of_antipath_hook` where the first vertex of the antipath with a neighbour in
`Fp` has even index. Then `sfar`, followed by the start of the antipath, is an odd antipath whose
ends are complete to `Fp` in the complement. By the attachment parity lemma in the complement,
`comp` misses an interior vertex of it, which is impossible. -/
private theorem false_of_hook_even [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F Q : Set V} {v : V} {pq : List V} {Fp : Set V} {sfar ee comp : V} (hFpF : Fp ⊆ F)
    (hsfarFp : ¬ ∃ f ∈ Fp, G.Adj sfar f) (hsfarS : sfar ∉ A ∪ B ∪ C) (hsfarnotpq : sfar ∉ pq)
    (hsfarnF : sfar ∉ F) (hsfarv : ¬ G.Adj sfar v) (hsfarnev : sfar ≠ v)
    (hsfarQ : ∀ q ∈ Q, G.Adj sfar q) (hsfaree : G.Adj sfar ee) (hcomppq : ∀ x ∈ pq, G.Adj comp x)
    (heS : ee ∈ A ∪ B ∪ C) (hextmem : ∀ x ∈ pq ++ [ee], x = v ∨ x = ee ∨ (x ∈ Q ∧ x ∈ pq))
    (hextnotF : ∀ x ∈ pq ++ [ee], x ∉ F) {i : ℕ} (hi : i < (pq ++ [ee]).length) (hi1 : 1 ≤ i)
    {pre : List V} (hprelen : pre.length = i + 1) (hpreFrom : IsPathFrom Gᶜ pre v (pq ++ [ee])[i])
    (hpresub : ∀ x ∈ pre, x ∈ pq ++ [ee])
    (hkeyidx : ∀ x ∈ pre, x ≠ ((pq ++ [ee])[i]'hi) → (∃ f ∈ Fp, G.Adj x f) ∧ x ∈ pq)
    (hFpanti : AnticonnectedSet Gᶜ Fp) (hcompC : VertexComplete Gᶜ comp Fp)
    (hpn : VertexComplete Gᶜ ((pq ++ [ee])[i]'hi) Fp) (hipar : Even i) : False := by
  classical
  have hsfarnotpre : sfar ∉ pre := by
    intro hc
    rcases hextmem sfar (hpresub sfar hc) with h | h | h
    · exact hsfarnev h
    · exact hsfarS (h ▸ heS)
    · exact hsfarnotpq h.2
  have hcons : IsPathFrom Gᶜ (sfar :: pre) sfar ((pq ++ [ee])[i]'hi) := by
    refine isPathFrom_cons (G := Gᶜ) hpreFrom
      ((SimpleGraph.compl_adj G sfar v).mpr ⟨hsfarnev, hsfarv⟩) hsfarnotpre ?_
    intro x hx hxv hc
    have hGadj : G.Adj sfar x := by
      rcases hextmem x (hpresub x hx) with h | h | h
      · exact absurd h hxv
      · rw [h]; exact hsfaree
      · exact hsfarQ x h.1
    exact ((SimpleGraph.compl_adj G sfar x).mp hc).2 hGadj
  have hconslen : (sfar :: pre).length = i + 2 := by rw [List.length_cons, hprelen]
  have hodd : Odd (pathLength (sfar :: pre)) := by
    rw [pathLength_cons, hprelen, Nat.odd_iff]
    rw [Nat.even_iff] at hipar
    omega
  have hpX : ∀ w ∈ (sfar :: pre), w ∉ Fp := by
    intro w hw
    rcases List.mem_cons.mp hw with h | h
    · rw [h]; exact fun hc => hsfarnF (hFpF hc)
    · exact fun hc => hextnotF w (hpresub w h) (hFpF hc)
  have hp₁ : VertexComplete Gᶜ sfar Fp := by
    intro x hx
    refine (SimpleGraph.compl_adj G sfar x).mpr ⟨?_, ?_⟩
    · rintro rfl
      exact hsfarnF (hFpF hx)
    · intro hcadj
      exact hsfarFp ⟨x, hx, hcadj⟩
  have hnoedge : ¬ ∃ u ∈ (sfar :: pre), ∃ w ∈ (sfar :: pre),
      EdgeComplete Gᶜ Fp u w := by
    rintro ⟨u, hu, w, hw, hadj, hcu, hcw⟩
    have hkey : ∀ z ∈ (sfar :: pre), VertexComplete Gᶜ z Fp →
        z = sfar ∨ z = ((pq ++ [ee])[i]'hi) := by
      intro z hz hzc
      rcases List.mem_cons.mp hz with h | h
      · exact Or.inl h
      · by_cases hze : z = ((pq ++ [ee])[i]'hi)
        · exact Or.inr hze
        · exfalso
          obtain ⟨f, hf, hfadj⟩ := (hkeyidx z h hze).1
          exact absurd hfadj ((SimpleGraph.compl_adj G z f).mp (hzc f hf)).2
    have hendsnadj : ¬ Gᶜ.Adj sfar ((pq ++ [ee])[i]'hi) := by
      have h0 : (sfar :: pre)[0]'(by omega) = sfar :=
        getElem_zero_of_head? hcons.2.1 (by omega)
      have hl : (sfar :: pre)[(sfar :: pre).length - 1]'(by omega)
          = ((pq ++ [ee])[i]'hi) :=
        getElem_last_of_getLast? hcons.2.2 (by omega)
      rw [← h0, ← hl]
      exact path_not_adj_of_gap hcons.1 (by omega) (by omega)
        (by omega) (by omega)
    rcases hkey u hu hcu with h1 | h1 <;> rcases hkey w hw hcw with h2 | h2 <;>
      rw [h1, h2] at hadj
    · exact Gᶜ.irrefl hadj
    · exact hendsnadj hadj
    · exact hendsnadj hadj.symm
    · exact Gᶜ.irrefl hadj
  obtain ⟨z, hzint, hzadj⟩ :=
    exists_interior_adj_of_vertexComplete Gᶜ hG.compl
        Fp
      hFpanti (sfar :: pre) sfar ((pq ++ [ee])[i]'hi) hcons hpX hodd hp₁ hpn hnoedge
      comp hcompC
  rw [mem_interior_iff_of_pathFrom hcons] at hzint
  obtain ⟨hzm, hzh, hze⟩ := hzint
  have hzpre : z ∈ pre := by
    rcases List.mem_cons.mp hzm with h | h
    · exact absurd h hzh
    · exact h
  exact ((SimpleGraph.compl_adj G comp z).mp hzadj).2
    (hcomppq z (hkeyidx z hzpre hze).2)

/-- The case of `false_of_antipath_hook` where the first vertex of the antipath with a neighbour in
`Fp` has odd index. Then `hook` and `snear`, followed by the start of the antipath, form an odd
antipath whose ends are complete to `Fp` in the complement. By the attachment parity lemma in the
complement, `comp` misses an interior vertex of it, which is impossible. -/
private theorem false_of_hook_odd [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F Q : Set V} {v : V} {pq : List V} (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C)
    (hpqQ : ∀ z ∈ pq, z ≠ v → z ∈ Q) (hSnotpq : ∀ y ∈ A ∪ B ∪ C, y ∉ pq) (hpqEven : Even pq.length)
    {Fp : Set V} {snear ee : V} (hook : V) {comp : V} (hFpF : Fp ⊆ F)
    (hsnearFp : ∃ f ∈ Fp, G.Adj snear f) (hhookS : hook ∈ A ∪ B ∪ C) (hsnearnotpq : snear ∉ pq)
    (hsnearnF : snear ∉ F) (hsnearv : ¬ G.Adj snear v) (hsnearnev : snear ≠ v)
    (hsnearQ : ∀ q ∈ Q, G.Adj snear q) (hhooksnear : ¬ G.Adj hook snear)
    (hhooknesnear : hook ≠ snear) (hhookpq : ∀ x ∈ pq, G.Adj hook x)
    (hcomppq : ∀ x ∈ pq, G.Adj comp x) (hcompsnear : G.Adj comp snear)
    (hVSnoFp : ∀ y ∈ A ∪ B ∪ C, ¬ ∃ f ∈ Fp, G.Adj y f) (hFpnotmemS : ∀ y ∈ A ∪ B ∪ C, y ∉ Fp)
    (hextlen : (pq ++ [ee]).length = pq.length + 1) (hextnotF : ∀ x ∈ pq ++ [ee], x ∉ F) {i : ℕ}
    (hi : i < (pq ++ [ee]).length) (hi1 : 1 ≤ i) {pre : List V} (hprelen : pre.length = i + 1)
    (hpreFrom : IsPathFrom Gᶜ pre v (pq ++ [ee])[i])
    (hpremem : ∀ (x : V), x ∈ pre ↔ ∃ k, ∃ (hk : k < (pq ++ [ee]).length), k ≤ i ∧
      (pq ++ [ee])[k] = x) (hpresub : ∀ x ∈ pre, x ∈ pq ++ [ee])
    (hextidx : ∀ (k : ℕ) (hk : k < (pq ++ [ee]).length), k < pq.length → ((pq ++ [ee])[k]'hk) ∈ pq)
    (hkeyidx : ∀ x ∈ pre, x ≠ ((pq ++ [ee])[i]'hi) → (∃ f ∈ Fp, G.Adj x f) ∧ x ∈ pq)
    (hFpanti : AnticonnectedSet Gᶜ Fp) (hcompC : VertexComplete Gᶜ comp Fp)
    (hpn : VertexComplete Gᶜ ((pq ++ [ee])[i]'hi) Fp) (hipar : Odd i) : False := by
  classical
  have hilt : i < pq.length := by
    rw [Nat.odd_iff] at hipar
    rw [Nat.even_iff] at hpqEven
    omega
  have hpresubpq : ∀ x ∈ pre, x ∈ pq := by
    intro x hx
    obtain ⟨k, hk, hki, hkx⟩ := (hpremem x).mp hx
    rw [← hkx]
    exact hextidx k hk (by omega)
  have hcons1 : IsPathFrom Gᶜ (snear :: pre) snear ((pq ++ [ee])[i]'hi) := by
    refine isPathFrom_cons (G := Gᶜ) hpreFrom
      ((SimpleGraph.compl_adj G snear v).mpr ⟨hsnearnev, hsnearv⟩)
      (fun hc => hsnearnotpq (hpresubpq snear hc)) ?_
    intro x hx hxv hc
    exact ((SimpleGraph.compl_adj G snear x).mp hc).2
      (hsnearQ x (hpqQ x (hpresubpq x hx) hxv))
  have hhooknotcons : hook ∉ (snear :: pre) := by
    intro hc
    rcases List.mem_cons.mp hc with h | h
    · exact hhooknesnear h
    · exact hSnotpq hook hhookS (hpresubpq hook h)
  have hcons2 : IsPathFrom Gᶜ (hook :: snear :: pre) hook ((pq ++ [ee])[i]'hi) := by
    refine isPathFrom_cons (G := Gᶜ) hcons1
      ((SimpleGraph.compl_adj G hook snear).mpr ⟨hhooknesnear, hhooksnear⟩)
      hhooknotcons ?_
    intro x hx hxs hc
    have hxpre : x ∈ pre := by
      rcases List.mem_cons.mp hx with h | h
      · exact absurd h hxs
      · exact h
    exact ((SimpleGraph.compl_adj G hook x).mp hc).2 (hhookpq x (hpresubpq x hxpre))
  have hcons2len : (hook :: snear :: pre).length = i + 3 := by
    rw [List.length_cons, List.length_cons, hprelen]
  have hodd : Odd (pathLength (hook :: snear :: pre)) := by
    rw [pathLength_cons, List.length_cons, hprelen, Nat.odd_iff]
    rw [Nat.odd_iff] at hipar
    omega
  have hpX : ∀ w ∈ (hook :: snear :: pre), w ∉ Fp := by
    intro w hw
    rcases List.mem_cons.mp hw with h | h
    · rw [h]; exact hFpnotmemS hook hhookS
    rcases List.mem_cons.mp h with h' | h'
    · rw [h']; exact fun hc => hsnearnF (hFpF hc)
    · exact fun hc => hextnotF w (hpresub w h') (hFpF hc)
  have hp₁ : VertexComplete Gᶜ hook Fp := by
    intro x hx
    refine (SimpleGraph.compl_adj G hook x).mpr ⟨?_, ?_⟩
    · intro hceq
      exact hFout x (hFpF hx) (hceq ▸ hhookS)
    · intro hcadj
      exact hVSnoFp hook hhookS ⟨x, hx, hcadj⟩
  have hnoedge : ¬ ∃ u ∈ (hook :: snear :: pre), ∃ w ∈ (hook :: snear :: pre),
      EdgeComplete Gᶜ Fp u w := by
    rintro ⟨u, hu, w, hw, hadj, hcu, hcw⟩
    have hkey : ∀ z ∈ (hook :: snear :: pre), VertexComplete Gᶜ z Fp →
        z = hook ∨ z = ((pq ++ [ee])[i]'hi) := by
      intro z hz hzc
      rcases List.mem_cons.mp hz with h | h
      · exact Or.inl h
      rcases List.mem_cons.mp h with h' | h'
      · exfalso
        obtain ⟨f, hf, hfadj⟩ := hsnearFp
        rw [h'] at hzc
        exact absurd hfadj ((SimpleGraph.compl_adj G snear f).mp (hzc f hf)).2
      · by_cases hze : z = ((pq ++ [ee])[i]'hi)
        · exact Or.inr hze
        · exfalso
          obtain ⟨f, hf, hfadj⟩ := (hkeyidx z h' hze).1
          exact absurd hfadj ((SimpleGraph.compl_adj G z f).mp (hzc f hf)).2
    have hendsnadj : ¬ Gᶜ.Adj hook ((pq ++ [ee])[i]'hi) := by
      have h0 : (hook :: snear :: pre)[0]'(by omega) = hook :=
        getElem_zero_of_head? hcons2.2.1 (by omega)
      have hl : (hook :: snear :: pre)[(hook :: snear :: pre).length - 1]'(by omega)
          = ((pq ++ [ee])[i]'hi) :=
        getElem_last_of_getLast? hcons2.2.2 (by omega)
      rw [← h0, ← hl]
      exact path_not_adj_of_gap hcons2.1 (by omega) (by omega)
        (by omega) (by omega)
    rcases hkey u hu hcu with h1 | h1 <;> rcases hkey w hw hcw with h2 | h2 <;>
      rw [h1, h2] at hadj
    · exact Gᶜ.irrefl hadj
    · exact hendsnadj hadj
    · exact hendsnadj hadj.symm
    · exact Gᶜ.irrefl hadj
  obtain ⟨z, hzint, hzadj⟩ :=
    exists_interior_adj_of_vertexComplete Gᶜ hG.compl
        Fp
      hFpanti (hook :: snear :: pre) hook ((pq ++ [ee])[i]'hi) hcons2 hpX hodd hp₁ hpn
      hnoedge comp hcompC
  rw [mem_interior_iff_of_pathFrom hcons2] at hzint
  obtain ⟨hzm, hzh, hze⟩ := hzint
  have hGadj : G.Adj comp z := by
    rcases List.mem_cons.mp hzm with h | h
    · exact absurd h hzh
    rcases List.mem_cons.mp h with h' | h'
    · rw [h']; exact hcompsnear
    · exact hcomppq z (hpresubpq z h')
  exact ((SimpleGraph.compl_adj G comp z).mp hzadj).2 hGadj

/-- Along an antipath `L` from `v` whose last vertex has no neighbour in `Fp`, take the least index
`i ≥ 1` whose vertex has no neighbour in `Fp`, and the prefix of `L` up to that index. -/
private theorem exists_min_index_no_neighbour {G : SimpleGraph V} {L : List V} {v e : V}
    {Fp : Set V} (hL : IsAntipathFrom G L v e) (hlen : 2 ≤ L.length)
    (he : ¬ ∃ f ∈ Fp, G.Adj e f) :
    ∃ (i : ℕ) (hi : i < L.length), 1 ≤ i ∧ (¬ ∃ f ∈ Fp, G.Adj (L[i]'hi) f) ∧
      (∀ (j : ℕ), 1 ≤ j → j < i → ∀ (hj : j < L.length), ∃ f ∈ Fp, G.Adj (L[j]'hj) f) ∧
      ∃ pre : List V, pre.length = i + 1 ∧ IsPathFrom Gᶜ pre v (L[i]'hi) ∧
        (∀ x : V, x ∈ pre ↔ ∃ (k : ℕ) (hk : k < L.length), k ≤ i ∧ (L[k]'hk) = x) := by
  have hL0 : L[0]'(by omega) = v := getElem_zero_of_head? hL.2.1 (by omega)
  have hLlast : L[L.length - 1]'(by omega) = e := getElem_last_of_getLast? hL.2.2 (by omega)
  have hwitness : ∃ hj : L.length - 1 < L.length, 1 ≤ L.length - 1 ∧
      ¬ ∃ f ∈ Fp, G.Adj (L[L.length - 1]'hj) f := by
    refine ⟨by omega, by omega, ?_⟩
    rw [hLlast]
    exact he
  obtain ⟨i, ⟨hi, hi1, hinbr⟩, himin⟩ :=
    exists_min_nat (fun j : ℕ => ∃ hj : j < L.length, 1 ≤ j ∧ ¬ ∃ f ∈ Fp, G.Adj (L[j]'hj) f)
      id ⟨L.length - 1, hwitness⟩
  refine ⟨i, hi, hi1, hinbr, ?_, (L.drop 0).take (i - 0 + 1), ?_, ?_, ?_⟩
  · intro j hj1 hji hj
    by_contra hcon
    have := himin j ⟨hj, hj1, hcon⟩
    simp only [id] at this
    omega
  · rw [length_slice L (Nat.zero_le i) hi]; omega
  · have h := isPathFrom_slice (G := Gᶜ) hL.1 (i := 0) (j := i) (by omega) hi
    rwa [hL0] at h
  · intro x
    rw [mem_slice_iff L (Nat.zero_le i) hi]
    constructor
    · rintro ⟨k, hk, -, h2, h3⟩
      exact ⟨k, hk, h2, h3⟩
    · rintro ⟨k, hk, h2, h3⟩
      exact ⟨k, hk, Nat.zero_le k, h2, h3⟩

/-- Let `G` be Berge. The antipath `v-⋯-q_k` through `Q`, together with the two stars, the vertex
complete to the antipath and the hook vertex, gives a contradiction with the attachment parity lemma
applied in the complement. -/
theorem false_of_antipath_hook [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F Q : Set V} {v qk : V} {pq : List V}
    (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (hQout : ∀ q ∈ Q, q ∉ (A ∪ B ∪ C) ∪ F) (hvF : v ∉ F) (hqkS : qk ∉ A ∪ B ∪ C)
    (hpqFrom : IsAntipathFrom G pq v qk) (hpqlen2 : 2 ≤ pq.length)
    (hpqQ : ∀ z ∈ pq, z ≠ v → z ∈ Q) (hprefAB : ∀ z ∈ pq, z ≠ qk → ∀ x ∈ A ∪ B, G.Adj z x)
    (hSnotpq : ∀ y ∈ A ∪ B ∪ C, y ∉ pq) (hpqEven : Even pq.length)
    (Fp : Set V) (sfar snear ee hook comp : V)
    (hFpF : Fp ⊆ F) (hFpconn : ConnectedSet G Fp)
    (hvFp : ∃ f ∈ Fp, G.Adj v f) (hsnearFp : ∃ f ∈ Fp, G.Adj snear f)
    (hsfarFp : ¬ ∃ f ∈ Fp, G.Adj sfar f)
    (heAB : ee ∈ A ∪ B) (hhookS : hook ∈ A ∪ B ∪ C) (hcompS : comp ∈ A ∪ B ∪ C)
    (hsfarS : sfar ∉ A ∪ B ∪ C) (hsfarnotpq : sfar ∉ pq) (hsnearnotpq : snear ∉ pq)
    (hsfarnF : sfar ∉ F) (hsnearnF : snear ∉ F)
    (hsfarv : ¬ G.Adj sfar v) (hsfarnev : sfar ≠ v) (hsfarQ : ∀ q ∈ Q, G.Adj sfar q)
    (hsfaree : G.Adj sfar ee) (hqkee : ¬ G.Adj qk ee)
    (hsnearv : ¬ G.Adj snear v) (hsnearnev : snear ≠ v) (hsnearQ : ∀ q ∈ Q, G.Adj snear q)
    (hhooksnear : ¬ G.Adj hook snear) (hhooknesnear : hook ≠ snear)
    (hhookpq : ∀ x ∈ pq, G.Adj hook x) (hcomppq : ∀ x ∈ pq, G.Adj comp x)
    (hcompsnear : G.Adj comp snear) : False := by
  have heS : ee ∈ A ∪ B ∪ C := Or.inl heAB
  have henotpq : ee ∉ pq := hSnotpq ee heS
  have heqk : ee ≠ qk := fun hc => hqkS (hc ▸ heS)
  have hVSnoFp : ∀ y ∈ A ∪ B ∪ C, ¬ ∃ f ∈ Fp, G.Adj y f := by
    rintro y hy ⟨f, hf, hadj⟩
    exact hFanti (hFpF hf) hy hadj.symm
  have hFpnotmemS : ∀ y ∈ A ∪ B ∪ C, y ∉ Fp := fun y hy hc => hFout y (hFpF hc) hy
  have hextFrom : IsAntipathFrom G (pq ++ [ee]) v ee := by
    refine isPathFrom_concat (G := Gᶜ) hpqFrom
      ((SimpleGraph.compl_adj G ee qk).mpr ⟨heqk, fun hc => hqkee hc.symm⟩) henotpq ?_
    intro x hx hxqk hc
    exact ((SimpleGraph.compl_adj G ee x).mp hc).2 (hprefAB x hx hxqk ee heAB).symm
  have hextlen : (pq ++ [ee]).length = pq.length + 1 := by simp
  have hextmem : ∀ x ∈ pq ++ [ee], x = v ∨ x = ee ∨ (x ∈ Q ∧ x ∈ pq) := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr (Or.inr ⟨hpqQ x h hxv, h⟩)
    · exact Or.inr (Or.inl (by simpa using h))
  have hextnotF : ∀ x ∈ pq ++ [ee], x ∉ F := by
    intro x hx
    rcases hextmem x hx with h | h | h
    · rw [h]; exact hvF
    · rw [h]; exact fun hc => hFout ee hc heS
    · exact fun hc => hQout x h.1 (Or.inr hc)
  have hext0 : (pq ++ [ee])[0]'(by omega) = v :=
    getElem_zero_of_head? hextFrom.2.1 (by omega)
  obtain ⟨i, hi, hi1, hinbr, himin', pre, hprelen, hpreFrom, hpremem⟩ :=
    exists_min_index_no_neighbour hextFrom (by omega) (hVSnoFp ee heS)
  have hpresub : ∀ x ∈ pre, x ∈ pq ++ [ee] := by
    intro x hx
    obtain ⟨k, hk, -, hkx⟩ := (hpremem x).mp hx
    rw [← hkx]
    exact List.getElem_mem hk
  have hextidx : ∀ (k : ℕ) (hk : k < (pq ++ [ee]).length), k < pq.length →
      ((pq ++ [ee])[k]'hk) ∈ pq := by
    intro k hk hkpq
    rw [List.getElem_append_left hkpq]
    exact List.getElem_mem hkpq
  have hextiMem : ((pq ++ [ee])[i]'hi) ∈ pq ++ [ee] := List.getElem_mem hi
  have hkeyidx : ∀ x ∈ pre, x ≠ ((pq ++ [ee])[i]'hi) →
      (∃ f ∈ Fp, G.Adj x f) ∧ x ∈ pq := by
    intro x hx hxne
    obtain ⟨k, hk, hki, hkx⟩ := (hpremem x).mp hx
    have hkne : k ≠ i := by
      intro hc
      exact hxne (by rw [← hkx]; exact getElem_congr_index (pq ++ [ee]) hk hi hc)
    have hklt : k < i := by omega
    have hkpq : k < pq.length := by omega
    refine ⟨?_, by rw [← hkx]; exact hextidx k hk hkpq⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have hv' : ((pq ++ [ee])[k]'hk) = v := by
        rw [← hext0]
        exact getElem_congr_index (pq ++ [ee]) hk (by omega) hk0
      rw [← hkx, hv']
      exact hvFp
    · rw [← hkx]
      exact himin' k hk0 hklt hk
  have hFpanti : AnticonnectedSet Gᶜ Fp := by
    rw [AnticonnectedSet, compl_compl]
    exact hFpconn
  have hcompC : VertexComplete Gᶜ comp Fp := by
    intro x hx
    refine (SimpleGraph.compl_adj G comp x).mpr ⟨?_, ?_⟩
    · intro hceq
      exact hFout x (hFpF hx) (hceq ▸ hcompS)
    · intro hcadj
      exact hFanti (hFpF hx) hcompS hcadj.symm
  have hpn : VertexComplete Gᶜ ((pq ++ [ee])[i]'hi) Fp := by
    intro x hx
    refine (SimpleGraph.compl_adj G _ x).mpr ⟨?_, ?_⟩
    · rintro rfl
      exact hextnotF _ hextiMem (hFpF hx)
    · intro hcadj
      exact hinbr ⟨x, hx, hcadj⟩
  rcases Nat.even_or_odd i with hipar | hipar
  · exact false_of_hook_even hG hFpF hsfarFp hsfarS hsfarnotpq hsfarnF hsfarv hsfarnev hsfarQ
        hsfaree hcomppq heS hextmem hextnotF hi hi1 hprelen hpreFrom hpresub hkeyidx hFpanti hcompC
        hpn hipar
  · exact false_of_hook_odd hG hFout hpqQ hSnotpq hpqEven hook hFpF hsnearFp hhookS hsnearnotpq
        hsnearnF hsnearv hsnearnev hsnearQ hhooksnear hhooknesnear hhookpq hcomppq hcompsnear
        hVSnoFp hFpnotmemS hextlen hextnotF hi hi1 hprelen hpreFrom hpremem hpresub hextidx hkeyidx
        hFpanti hcompC hpn hipar

end CoreHelpers
end PaperLib.PerfectGraph
end
