/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Prisms
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Staircases
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ComponentsOfSetBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ExtremalChoice
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.AntiholeCompletion
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_6
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_7
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S04.Thm_4_5
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S11.Thm_11_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S11.Thm_11_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S11.Thm_11_4

/-  Proof of statement 11.5 (`PaperLib.PerfectGraph.Statements.S11.SPGT.thm_11_5`).

    THE PAPER'S PROOF: printed pp. 66-68.  -/

@[expose] public section


namespace PaperLib.PerfectGraph.Statements.S11

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Prisms PaperLib.PerfectGraph.Types.Prisms.SPGT
open PaperLib.PerfectGraph.Types.Staircases PaperLib.PerfectGraph.Types.Staircases.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT

namespace SPGT

/-! ## Infrastructure

None of this is in the paper; it is the bookkeeping the printed proof leaves implicit
(the left/right exchange, connectivity of `B ∪ C`, banisters through `F`, …). -/

namespace Aux

open PaperLib.PerfectGraph.ProofLemmas

variable {V : Type*}

/-! ### The left-right exchange -/

/-- A rung read backwards is a rung of the reversed strip. -/
theorem rung_swap {G : SimpleGraph V} {A C B : Set V} {a b : V} {p : List V}
    (h : IsRungOfStrip G A C B a p b) : IsRungOfStrip G B C A b p.reverse a := by
  obtain ⟨hp, ha, hb, hA, hB, hC⟩ := h
  refine ⟨PathBasics.isPathFrom_reverse hp, hb, ha, ?_, ?_, ?_⟩
  · intro w hw hwB
    exact hB w (List.mem_reverse.mp hw) hwB
  · intro w hw hwA
    exact hA w (List.mem_reverse.mp hw) hwA
  · intro w hw
    exact hC w (PathBasics.mem_interior_reverse.mp hw)

/-- A step read backwards is a step of the reversed strip. -/
theorem step_swap {G : SimpleGraph V} {A C B : Set V} {a₁ b₁ a₂ b₂ : V}
    {R₁ R₂ : List V} (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsStep G B C A b₁ R₁.reverse a₁ b₂ R₂.reverse a₂ := by
  obtain ⟨hr1, hr2, hdisj, hadj⟩ := h
  refine ⟨rung_swap hr1, rung_swap hr2, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_reverse] at hv ⊢
    exact hdisj v hv
  · intro u hu v hv
    simp only [List.mem_reverse] at hu hv
    exact (hadj u hu v hv).trans or_comm

/-- `V(S)` does not see the order of the two ends of the strip. -/
theorem union3_comm (A B C : Set V) : A ∪ B ∪ C = B ∪ A ∪ C := by
  rw [Set.union_comm A B]

/-- A step-connected strip stays step-connected when its two ends are exchanged. -/
theorem stepConnected_swap {G : SimpleGraph V} {A C B : Set V}
    (h : StepConnected G A C B) : StepConnected G B C A := by
  obtain ⟨⟨hAB, hAC, hBC⟩, ⟨hAne, hBne⟩, hrung, hstep, hpart⟩ := h
  refine ⟨⟨hAB.symm, hBC, hAC⟩, ⟨hBne, hAne⟩, ?_, ?_, ?_⟩
  · intro v hv
    rw [union3_comm B A C] at hv
    obtain ⟨a, p, b, hr, hvp⟩ := hrung v hv
    exact ⟨b, p.reverse, a, rung_swap hr, List.mem_reverse.mpr hvp⟩
  · intro v hv
    rw [union3_comm B A C] at hv
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hv'⟩ := hstep v hv
    exact ⟨b₁, R₁.reverse, a₁, b₂, R₂.reverse, a₂, step_swap hs,
      hv'.imp List.mem_reverse.mpr List.mem_reverse.mpr⟩
  · intro X Y hXY hd hX hY
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, h1, h2⟩ := hpart X Y hXY.symm hd hX hY
    exact ⟨b₁, R₁.reverse, a₁, b₂, R₂.reverse, a₂, step_swap hs, h1.symm, h2.symm⟩

/-- Left-stars of `(A, C, B)` are exactly the right-stars of `(B, C, A)`. -/
theorem isLeftStar_swap {G : SimpleGraph V} {A C B : Set V} {v : V} :
    IsLeftStar G A C B v ↔ IsRightStar G B C A v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rwa [union3_comm B A C], h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rwa [union3_comm B A C] at h1, h2, h3⟩

/-- Right-stars of `(A, C, B)` are exactly the left-stars of `(B, C, A)`. -/
theorem isRightStar_swap {G : SimpleGraph V} {A C B : Set V} {v : V} :
    IsRightStar G A C B v ↔ IsLeftStar G B C A v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rwa [union3_comm B A C], h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rwa [union3_comm B A C] at h1, h2, h3⟩

/-- A 1-breaker of `(A, C, B)` becomes a 1-breaker of the exchanged strip `(B, C, A)` once
the two asymmetric bullets of the definition are supplied in their right-star form.  Those
two are exactly what the paper's claim (2) provides, which is why the paper can only say
*"all hypotheses of the theorem are true with 'left' and 'right' exchanged"* after (2). -/
theorem oneBreaker_swap {G : SimpleGraph V} {A C B F Q : Set V}
    (h : IsOneBreaker G A C B F Q)
    (hRS : ∃ w : V, IsRightStar G A C B w ∧ (∃ f ∈ F, G.Adj w f) ∧
      SPGT.VertexComplete G w Q)
    (hnoRS : ∀ q ∈ Q, ¬ IsRightStar G A C B q) : IsOneBreaker G B C A F Q := by
  obtain ⟨hSC, ⟨hFout, hFconn, hFanti, ⟨u, hu, hufF⟩, ⟨w, hw, hwfF⟩⟩,
    ⟨hQout, hQanti⟩, ⟨hA, hB⟩, hQnbr, -, -⟩ := h
  obtain ⟨z, hz, hzf, hzQ⟩ := hRS
  refine ⟨stepConnected_swap hSC,
    ⟨fun v hv => by rw [union3_comm B A C]; exact hFout v hv, hFconn,
      fun x hx => by rw [union3_comm B A C]; exact hFanti x hx,
      ⟨w, isRightStar_swap.mp hw, hwfF⟩, ⟨u, isLeftStar_swap.mp hu, hufF⟩⟩,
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
theorem exists_cross_edge {G : SimpleGraph V} {T S : Set V}
    (hT : ConnectedSet G T) (hST : S ⊆ T) {s t : V} (hs : s ∈ S) (ht : t ∈ T) (hts : t ∉ S) :
    ∃ x, x ∈ T ∧ x ∉ S ∧ ∃ y ∈ S, G.Adj x y := by
  classical
  obtain ⟨p⟩ := hT ⟨s, hST hs⟩ ⟨t, ht⟩
  obtain ⟨d, -, hd1, hd2⟩ :=
    p.exists_boundary_dart {u : ↥T | (u : V) ∈ S} hs hts
  exact ⟨(d.snd : V), d.snd.2, hd2, (d.fst : V), hd1, d.adj.symm⟩

/-- An anticonnected subset of `N` is contained in an anticomponent of `N`. -/
theorem exists_anticomponent_containing [Finite V] {G : SimpleGraph V} {N Q : Set V}
    (hQN : Q ⊆ N) (hQ : AnticonnectedSet G Q) {q : V} (hq : q ∈ Q) :
    ∃ N₁ : Set V, IsComponent Gᶜ N N₁ ∧ Q ⊆ N₁ ∧ q ∈ N₁ := by
  have := Fintype.ofFinite V
  obtain ⟨N₁, hN₁, hqN₁⟩ := ComponentsOfSetBasics.exists_isComponent_mem Gᶜ N (hQN hq)
  have hconn : ConnectedSet Gᶜ (Q ∪ N₁) :=
    ConnectedSetUnionAttach.connectedSet_union hQ hN₁.2.1 (Or.inl ⟨q, hq, hqN₁⟩)
  have heq : Q ∪ N₁ = N₁ :=
    hN₁.2.2 (Q ∪ N₁) Set.subset_union_right (Set.union_subset hQN hN₁.1) hconn
  exact ⟨N₁, hN₁, fun x hx => heq ▸ Or.inl hx, hqN₁⟩

/-- Every vertex of a rung lies in `V(S) = A ∪ B ∪ C`. -/
theorem rung_mem_strip {G : SimpleGraph V} {A C B : Set V} {a b : V} {p : List V}
    (h : IsRungOfStrip G A C B a p b) : ∀ w ∈ p, w ∈ A ∪ B ∪ C := by
  intro w hw
  by_cases hwa : w = a
  · exact Or.inl (Or.inl (by rw [hwa]; exact h.2.1))
  by_cases hwb : w = b
  · exact Or.inl (Or.inr (by rw [hwb]; exact h.2.2.1))
  · exact Or.inr (h.2.2.2.2.2 w
      ((PathBasics.mem_interior_iff_of_pathFrom h.1).mpr ⟨hw, hwa, hwb⟩))

/-- **"Since the strip is step-connected, every vertex in `A` has a nonneighbour in `B`."**
(printed p. 67, in the proof of (7)).  Every vertex of `A` is the `A`-end of a rung of some
step, and the `B`-end of the other rung of that step is a nonneighbour of it. -/
theorem exists_nonneighbour_in_B {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {a : V} (ha : a ∈ A) : ∃ b ∈ B, ¬ G.Adj a b := by
  obtain ⟨⟨hdAB, -, -⟩, -, -, hinstep, -⟩ := hS
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hmem⟩ := hinstep a (Or.inl (Or.inl ha))
  obtain ⟨hr₁, hr₂, -, hcross⟩ := hstep
  have hne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := by
    intro x hx y hy hxy
    exact Set.disjoint_left.mp hdAB hx (hxy ▸ hy)
  rcases hmem with hmem | hmem
  · -- `a` is a vertex of `R₁` lying in `A`, hence `a = a₁`
    refine ⟨b₂, hr₂.2.2.1, ?_⟩
    intro hadj
    rcases (hcross a hmem b₂ (PathBasics.isPathFrom_ends_mem hr₂.1).2).mp hadj
        with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hne a₂ hr₂.2.1 b₂ hr₂.2.2.1 h2.symm
    · exact hne a ha b₁ hr₁.2.2.1 h1
  · refine ⟨b₁, hr₁.2.2.1, ?_⟩
    intro hadj
    rcases (hcross b₁ (PathBasics.isPathFrom_ends_mem hr₁.1).2 a hmem).mp hadj.symm with
      ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hne a₁ hr₁.2.1 b₁ hr₁.2.2.1 h1.symm
    · exact hne a ha b₂ hr₂.2.2.1 h2

/-- Two entries of a list at equal indices agree. -/
theorem getElem_eq_index {alpha : Type*} (l : List alpha) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- A three-element list with the two consecutive edges present and the end pair absent
is a path. -/
theorem isPathList_three {G : SimpleGraph V} {a b c : V}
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
theorem mem_interior_iff_index {G : SimpleGraph V} {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) {x : V} :
    x ∈ SPGT.interior p ↔ ∃ (k : ℕ) (hk : k < p.length), 1 ≤ k ∧ k + 2 ≤ p.length ∧
      (p[k]'hk) = x := by
  have hpos : 0 < p.length := PathBasics.path_length_pos hp.1
  have h0 : p[0]'hpos = u := PathBasics.getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = w := PathBasics.getElem_last_of_getLast? hp.2.2 hpos
  constructor
  · intro hx
    rw [PathBasics.mem_interior_iff_of_pathFrom hp] at hx
    obtain ⟨hxm, hxu, hxw⟩ := hx
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxm
    refine ⟨k, hk, ?_, ?_, hkx⟩
    · by_contra hc
      refine hxu ?_
      rw [← hkx, ← h0]
      exact getElem_eq_index p hk hpos (by omega)
    · by_contra hc
      refine hxw ?_
      rw [← hkx, ← hl]
      exact getElem_eq_index p hk (by omega) (by omega)
  · rintro ⟨k, hk, h1, h2, rfl⟩
    exact PathBasics.getElem_mem_interior hp.1 hk h1 h2

/-- In an induced path `u-P-w` on at least three vertices, `u` is adjacent to exactly one
interior vertex (the first) and `w` to exactly one (the last).  This is the paper's *"`p₁-P-p₂`
with `V(P)` minimal"*: minimality is inducedness. -/
theorem interior_ends {G : SimpleGraph V} {p : List V} {u w a b : V}
    (hp : IsPathFrom G p u w) (h3 : 3 ≤ p.length)
    (hint : IsPathFrom G (SPGT.interior p) a b) :
    G.Adj u a ∧ G.Adj w b ∧ (∀ z ∈ SPGT.interior p, G.Adj u z → z = a) ∧
      (∀ z ∈ SPGT.interior p, G.Adj w z → z = b) := by
  have hpos : 0 < p.length := by omega
  have hstd := PathGlue.isPathFrom_interior hp.1 h3
  have ha : a = p[1]'(by omega) := Option.some_injective _ (hint.2.1.symm.trans hstd.2.1)
  have hb : b = p[p.length - 2]'(by omega) :=
    Option.some_injective _ (hint.2.2.symm.trans hstd.2.2)
  have h0 : p[0]'hpos = u := PathBasics.getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = w := PathBasics.getElem_last_of_getLast? hp.2.2 hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha, ← h0]
    exact PathBasics.path_adj_succ hp.1 (show 0 + 1 < p.length by omega)
  · have hadj := PathBasics.path_adj_succ hp.1 (show p.length - 2 + 1 < p.length by omega)
    have he : p[p.length - 2 + 1]'(show p.length - 2 + 1 < p.length by omega)
        = p[p.length - 1]'(by omega) := getElem_eq_index p _ _ (by omega)
    rw [hb, ← hl, ← he]
    exact hadj.symm
  · intro z hz hadj
    rw [mem_interior_iff_index hp] at hz
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := hz
    rw [← h0] at hadj
    rcases (PathBasics.path_adj_iff hp.1 hpos hk).mp hadj with h | h
    · rw [ha]
      exact getElem_eq_index p hk (by omega) (by omega)
    · exact absurd h (by omega)
  · intro z hz hadj
    rw [mem_interior_iff_index hp] at hz
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := hz
    rw [← hl] at hadj
    rcases (PathBasics.path_adj_iff hp.1 (show p.length - 1 < p.length by omega) hk).mp hadj
      with h | h
    · exact absurd h (by omega)
    · rw [hb]
      exact getElem_eq_index p hk (by omega) (by omega)

/-- The routine avoidance bookkeeping for a path built through `F`: its ends lie outside
`V(S)` and differ from the excluded star `z`, and its interior lies in `F`. -/
theorem path_avoid {G : SimpleGraph V} {A C B F : Set V} {x y z : V} {P : List V}
    (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hP : IsPathFrom G P x y)
    (hPint : ∀ w ∈ SPGT.interior P, w ∈ F)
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
      hPint w ((PathBasics.mem_interior_iff_of_pathFrom hP).mpr ⟨hw, hwx, hwy⟩)
    rcases hcon with hc | hc
    · exact hFout w hwF hc
    · exact hzF ((Set.mem_singleton_iff.mp hc) ▸ hwF)

/-- A path with two distinct ends has at least two vertices. -/
theorem len_ge_two {G : SimpleGraph V} {P : List V} {x y : V}
    (hP : IsPathFrom G P x y) (hxy : x ≠ y) : 2 ≤ P.length := by
  have h0 : 0 < P.length := PathBasics.path_length_pos hP.1
  by_contra hcon
  have hone : P.length = 1 := by omega
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hone
  have h1 : c = x := by simpa using hP.2.1
  have h2 : c = y := by simpa using hP.2.2
  exact hxy (h1.symm.trans h2)

/-- A rung with its `A`-end removed: a path inside `B ∪ C` containing the `B`-end. -/
theorem rung_tail {G : SimpleGraph V} {A C B : Set V} {a b : V} {p : List V}
    (hdAB : Disjoint A B) (h : IsRungOfStrip G A C B a p b) :
    ∃ t : List V, p = a :: t ∧ IsPathList G t ∧ (∀ w ∈ t, w ∈ B ∪ C) ∧ b ∈ t := by
  have hne : a ≠ b := fun hc => Set.disjoint_left.mp hdAB h.2.1 (hc ▸ h.2.2.1)
  have hlen : 2 ≤ p.length := len_ge_two h.1 hne
  obtain ⟨c, t, hct⟩ : ∃ c t, p = c :: t := by
    cases p with
    | nil => simp at hlen
    | cons c t => exact ⟨c, t, rfl⟩
  have hca : c = a := by rw [hct] at h; simpa using h.1.2.1
  subst hca
  refine ⟨t, hct, ?_, ?_, ?_⟩
  · have := PathBasics.isPathList_drop h.1.1 (k := 1) (by omega)
    rwa [hct, List.drop_one, List.tail_cons] at this
  · intro w hw
    have hwp : w ∈ p := by rw [hct]; exact List.mem_cons_of_mem _ hw
    have hnodup : (c :: t).Nodup := by rw [← hct]; exact PathBasics.path_nodup h.1.1
    have hwc : w ≠ c := by
      rintro rfl
      exact (List.nodup_cons.mp hnodup).1 hw
    rcases rung_mem_strip h w hwp with (hA | hB) | hC
    · exact absurd (h.2.2.2.1 w hwp hA) hwc
    · exact Or.inl hB
    · exact Or.inr hC
  · have hbp : b ∈ p := (PathBasics.isPathFrom_ends_mem h.1).2
    rw [hct] at hbp
    rcases List.mem_cons.mp hbp with hb | hb
    · exact absurd hb.symm hne
    · exact hb

/-- **"`B ∪ C` is connected (because every vertex of `B ∪ C` is in a step and the strip is
step-connected)"** — printed p. 66, in the proof of (3).

The component `K` of `B ∪ C` containing a fixed vertex of `B` absorbs all of `B` (any
partition of `B` is crossed by a stepped edge) and then all of `C` (each vertex of `C` lies
on a rung, whose `A`-end-deleted tail is a connected subset of `B ∪ C` meeting `B`). -/
theorem bc_connected [Finite V] {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) : ConnectedSet G (B ∪ C) := by
  have := Fintype.ofFinite V
  obtain ⟨⟨hdAB, hdAC, hdBC⟩, ⟨hAne, hBne⟩, hrung, -, hpart⟩ := hS
  obtain ⟨bstar, hbstar⟩ := hBne
  obtain ⟨K, hK, hbK⟩ :=
    ComponentsOfSetBasics.exists_isComponent_mem G (B ∪ C) (Or.inl hbstar : bstar ∈ B ∪ C)
  -- absorbing a vertex of `B ∪ C` with a neighbour in `K`
  have absorb : ∀ x ∈ B ∪ C, (∃ y ∈ K, G.Adj x y) → x ∈ K := by
    intro x hx hxy
    have hcon : ConnectedSet G (K ∪ {x}) :=
      ConnectedSetUnionAttach.connectedSet_union_singleton hK.2.1 hxy
    have := hK.2.2 (K ∪ {x}) Set.subset_union_left
      (Set.union_subset hK.1 (Set.singleton_subset_iff.mpr hx)) hcon
    exact this ▸ (Or.inr rfl : x ∈ K ∪ {x})
  -- absorbing a connected subset of `B ∪ C` meeting `K`
  have absorbSet : ∀ S : Set V, S ⊆ B ∪ C → ConnectedSet G S → (S ∩ K).Nonempty → S ⊆ K := by
    intro S hSsub hScon hmeet
    have hcon : ConnectedSet G (K ∪ S) :=
      ConnectedSetUnionAttach.connectedSet_union hK.2.1 hScon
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
      · exact absurd h1.1 (hAB a₁ hr₁.2.1)
      · exact h1
    have hb₂ : b₂ ∈ B \ K := by
      rcases h2 with h2 | h2
      · exact absurd h2.1 (hAB a₂ hr₂.2.1)
      · exact h2
    refine hb₂.2 (absorb b₂ (Or.inl hb₂.1) ⟨b₁, hb₁.2, ?_⟩)
    exact ((hcross b₁ (PathBasics.isPathFrom_ends_mem hr₁.1).2 b₂
      (PathBasics.isPathFrom_ends_mem hr₂.1).2).mpr (Or.inr ⟨rfl, rfl⟩)).symm
  -- (ii) `C ⊆ K`
  have hCK : C ⊆ K := by
    intro v hv
    obtain ⟨a, p, b, hr, hvp⟩ := hrung v (Or.inr hv)
    obtain ⟨t, hpt, htpath, htBC, hbt⟩ := rung_tail hdAB hr
    have hvt : v ∈ t := by
      rw [hpt] at hvp
      rcases List.mem_cons.mp hvp with h | h
      · exact absurd (h ▸ hr.2.1) (Set.disjoint_right.mp hdAC hv)
      · exact h
    refine absorbSet {w : V | w ∈ t} htBC
      (InducedPathExtraction.connectedSet_setOf_mem_of_isPathList htpath)
      ⟨b, hbt, hBK hr.2.2.1⟩ hvt
  have hKeq : K = B ∪ C := Set.Subset.antisymm hK.1 (Set.union_subset hBK hCK)
  rw [← hKeq]
  exact hK.2.1

/-- A left- or right-star is never in `F`: it has a neighbour in `V(S)`, and `F` has none. -/
theorem star_notMem_F {G : SimpleGraph V} {A C B F : Set V}
    (hFanti : SPGT.Anticomplete G F (A ∪ B ∪ C)) {x y : V} (hy : y ∈ A ∪ B ∪ C)
    (hadj : G.Adj x y) : x ∉ F := fun hx => hFanti x hx y hy hadj

/-- **The banister the paper uses without comment**: a 1-breaker supplies a left-star and a
right-star each with a neighbour in the connected set `F`, and `F` is anticomplete to `V(S)`,
so a path between them with interior in `F` is a banister. -/
theorem banister_through_F {G : SimpleGraph V} {A C B F : Set V} {a₀ b₀ : V}
    (hFout : ∀ v ∈ F, v ∉ A ∪ B ∪ C)
    (hFanti : SPGT.Anticomplete G F (A ∪ B ∪ C)) (hFconn : ConnectedSet G F)
    (hLS : IsLeftStar G A C B a₀) (hRS : IsRightStar G A C B b₀)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (ha₀F : ∃ f ∈ F, G.Adj a₀ f) (hb₀F : ∃ f ∈ F, G.Adj b₀ f) :
    ∃ R₀ : List V, IsBanister G A C B a₀ R₀ b₀ ∧ (∀ w ∈ SPGT.interior R₀, w ∈ F) := by
  obtain ⟨x, hx⟩ := hAne
  obtain ⟨y, hy⟩ := hBne
  have ha₀ : a₀ ∉ F := star_notMem_F hFanti (Or.inl (Or.inl hx)) (hLS.2.1 x hx)
  have hb₀ : b₀ ∉ F := star_notMem_F hFanti (Or.inl (Or.inr hy)) (hRS.2.1 y hy)
  obtain ⟨p, hp, hint⟩ :=
    MinimalConnectedIsPath.exists_path_interior_in hFconn ha₀ hb₀ ha₀F hb₀F
  refine ⟨p, ⟨hp, ?_, hLS, hRS, ?_⟩, hint⟩
  · intro w hw
    by_cases hwa : w = a₀
    · exact hwa ▸ hLS.1
    by_cases hwb : w = b₀
    · exact hwb ▸ hRS.1
    · exact hFout w
        (hint w ((PathBasics.mem_interior_iff_of_pathFrom hp).mpr ⟨hw, hwa, hwb⟩))
  · intro w hw z hz
    exact hFanti w (hint w hw) z hz

end Aux

section CoreHelpers

open PaperLib.PerfectGraph.ProofLemmas

variable {V : Type*}

/-- Claim (3) in the proof of 11.5: some left- or right-star lies in `N₁`. -/
theorem core_claim3 [Finite V] {G : SimpleGraph V} (hG : Berge G)
    (hK4nd : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hno : ¬ AdmitsBalancedSkewPartition G)
    {A C B F N₁ : Set V} {u₀ w₀ q₀ : V} {R₀ : List V}
    (hSC : StepConnected G A C B)
    (hFout : ∀ v ∈ F, v ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hFanti : SPGT.Anticomplete G F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hu₀F : ∃ f ∈ F, G.Adj u₀ f)
    (hw₀RS : IsRightStar G A C B w₀) (hw₀F : ∃ f ∈ F, G.Adj w₀ f)
    (hban : IsBanister G A C B u₀ R₀ w₀)
    (hN₁ : IsComponent Gᶜ {x : V | x ∉ F ∧ ∃ f ∈ F, G.Adj x f} N₁) (hq₀N₁ : q₀ ∈ N₁)
    (claim1 : ∀ x ∈ {x : V | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}, ∃ y ∈ A ∪ B ∪ C, G.Adj x y) :
    ∃ s ∈ N₁, IsLeftStar G A C B s ∨ IsRightStar G A C B s := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, ⟨hAne, hBne⟩, -⟩ := id hSC
  obtain ⟨aq, haqA⟩ := hAne
  set N : Set V := {x : V | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}
  have hNnotS : ∀ x ∈ N, x ∉ A ∪ B ∪ C := by
    intro x hx hxS
    obtain ⟨f, hf, hadj⟩ := hx.2
    exact hFanti f hf x hxS hadj.symm
  have hu₀N : u₀ ∈ N :=
    ⟨Aux.star_notMem_F hFanti (Or.inl (Or.inl haqA)) (hu₀LS.2.1 aq haqA), hu₀F⟩
  have hu₀nw₀ : u₀ ≠ w₀ := fun hc => hw₀RS.2.2 aq (Or.inl haqA) (hc ▸ hu₀LS.2.1 aq haqA)
  have hN₁complete : ∀ x ∈ N, x ∉ N₁ → ∀ y ∈ N₁, G.Adj x y := by
    intro x hxN hxN₁ y hyN₁
    obtain ⟨M, hM, hxM⟩ := ComponentsOfSetBasics.exists_isComponent_mem Gᶜ N hxN
    have hMne : M ≠ N₁ := fun hc => hxN₁ (hc ▸ hxM)
    have hanti := ComponentsOfSetBasics.anticomplete_of_isComponent Gᶜ hM hN₁ hMne x hxM y hyN₁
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
  have hFY : SPGT.Anticomplete G F Yp := by
    intro f hf y hy hadj
    simp only [hYpdef, Set.mem_compl_iff, Set.mem_union, not_or] at hy
    exact hy.2 ⟨hy.1, f, hf, hadj.symm⟩
  have hFne : F.Nonempty := by obtain ⟨f, hf, -⟩ := hu₀F; exact ⟨f, hf⟩
  have hN₁ne : N₁.Nonempty := ⟨q₀, hq₀N₁⟩
  have hN₂ne : N₂.Nonempty := ⟨u₀, hu₀N, hu₀N₁⟩
  have hYne : Yp.Nonempty := ⟨aq, hSY (Or.inl (Or.inl haqA))⟩
  have hN₁B : ∀ x ∈ N₁, ∃ b ∈ B, G.Adj x b := by
    intro x hx
    by_contra hcb
    push Not at hcb
    have hxN : x ∈ N := hN₁.1 hx
    have hxS : x ∉ A ∪ B ∪ C := hNnotS x hxN
    have hxu₀ : x ≠ u₀ := fun hc => hu₀N₁ (hc ▸ hx)
    have hw₀nF : w₀ ∉ F := by
      obtain ⟨y, hy⟩ := hBne
      exact Aux.star_notMem_F hFanti (Or.inl (Or.inr hy)) (hw₀RS.2.1 y hy)
    obtain ⟨P, hP, hPint⟩ :=
      MinimalConnectedIsPath.exists_path_interior_in hFconn hxN.1 hw₀nF hxN.2 hw₀F
    refine hnoLS₁ x hx (thm_11_1 G hG hK4nd A C B hSC u₀ w₀ R₀ hban x hxS ?_ hcb P hP
      (Aux.path_avoid hFout hP hPint hxS hw₀RS.1 hxu₀ hu₀nw₀.symm hu₀N.1) ?_)
    · obtain ⟨y, hy, hadj⟩ := claim1 x hxN
      rcases hy with (hyA | hyB) | hyC
      · exact ⟨y, Or.inl hyA, hadj⟩
      · exact absurd hadj (hcb y hyB)
      · exact ⟨y, Or.inr hyC, hadj⟩
    · intro w hw y hy
      exact hFanti w (hPint w hw) y hy
  have hdisjBCN₁ : Disjoint (B ∪ C) N₁ := by
    rw [Set.disjoint_left]
    rintro x hx hxN₁
    rcases hx with hxB | hxC
    · exact hNnotS x (hN₁.1 hxN₁) (Or.inl (Or.inr hxB))
    · exact hNnotS x (hN₁.1 hxN₁) (Or.inr hxC)
  have hbalBC : SPGT.Balanced G (B ∪ C) N₁ := by
    refine _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_6 G hG (B ∪ C) N₁ hdisjBCN₁ u₀
        ?_ ?_ ?_
    · rintro (hc | hc)
      · exact hu₀LS.1 (hBCsub hc)
      · exact hu₀N₁ hc
    · exact fun y hy => hN₁complete u₀ hu₀N hu₀N₁ y hy
    · exact hu₀LS.2.2
  have hbalF : SPGT.Balanced G F N₁ := by
    refine (_root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_7 G hG (B ∪ C) N₁ hbalBC F
        ?_).1
      (Aux.bc_connected hSC) ?_ ?_
    · intro f hf hcon
      rcases hcon with hc | hc
      · exact hFout f hf (hBCsub hc)
      · exact (hN₁.1 hc).1 hf
    · intro b hb
      obtain ⟨y, hy, hadj⟩ := hN₁B b hb
      exact ⟨y, Or.inl hy, hadj⟩
    · intro x hx f hf hadj
      exact hFanti f hf x (hBCsub hx) hadj.symm
  refine hno (_root_.PaperLib.PerfectGraph.Statements.S04.SPGT.thm_4_5 G hG N₂ N₁ F Yp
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

/-- By maximality of `|F| + |Q|`, `v` has no edge to any left-star with a neighbour in `F`. -/
theorem core_v_nadj_star [Finite V] {G : SimpleGraph V}
    {A C B F Q : Set V} {v : V} (hbr : IsOneBreaker G A C B F Q)
    (hmax : ∀ F' Q' : Set V, IsOneBreaker G A C B F' Q' →
      F'.ncard + Q'.ncard ≤ F.ncard + Q.ncard)
    (hvF : v ∉ F) (hvS : v ∉ A ∪ B ∪ C) (hvFnbr : ∃ f ∈ F, G.Adj v f)
    (hvSnbr : ∃ y ∈ A ∪ B ∪ C, G.Adj v y) (hvQ : v ∉ Q) (hvnotLS : ¬ IsLeftStar G A C B v)
    (hQvanti : SPGT.AnticonnectedSet G (Q ∪ {v}))
    (hLSQ : ∀ u : V, IsLeftStar G A C B u → (∃ f ∈ F, G.Adj u f) → SPGT.VertexComplete G u Q) :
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

/-- Claim (4) in the proof of 11.5 (one side): `v` is complete to `B`. -/
theorem core_v_complete_B [Finite V] {G : SimpleGraph V} (hG : Berge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    {A C B F : Set V} {u₀ w₀ v : V} {R₀ : List V}
    (hSC : StepConnected G A C B) (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hFanti : SPGT.Anticomplete G F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hu₀F : ∃ f ∈ F, G.Adj u₀ f)
    (hw₀RS : IsRightStar G A C B w₀) (hw₀F : ∃ f ∈ F, G.Adj w₀ f)
    (hban : IsBanister G A C B u₀ R₀ w₀)
    (hvF : v ∉ F) (hvS : v ∉ A ∪ B ∪ C) (hvFnbr : ∃ f ∈ F, G.Adj v f)
    (hvSnbr : ∃ y ∈ A ∪ B ∪ C, G.Adj v y)
    (hvnotLS : ¬ IsLeftStar G A C B v) (hvnotRS : ¬ IsRightStar G A C B v)
    (hvnw₀ : ¬ G.Adj w₀ v) : SPGT.VertexComplete G v B := by
  obtain ⟨-, ⟨hAne, hBne⟩, -⟩ := id hSC
  obtain ⟨xa, hxa⟩ := hAne
  obtain ⟨xb, hxb⟩ := hBne
  have hu₀nF : u₀ ∉ F := Aux.star_notMem_F hFanti (Or.inl (Or.inl hxa)) (hu₀LS.2.1 xa hxa)
  have hw₀nF : w₀ ∉ F := Aux.star_notMem_F hFanti (Or.inl (Or.inr hxb)) (hw₀RS.2.1 xb hxb)
  have hu₀nw₀ : u₀ ≠ w₀ := fun hc => hw₀RS.2.2 xa (Or.inl hxa) (hc ▸ hu₀LS.2.1 xa hxa)
  have hvnew₀ : v ≠ w₀ := fun hc => hvnotRS (hc ▸ hw₀RS)
  have hvneu₀ : v ≠ u₀ := fun hc => hvnotLS (hc ▸ hu₀LS)
  obtain ⟨PA, hPA, hPAint⟩ :=
    MinimalConnectedIsPath.exists_path_interior_in hFconn hvF hu₀nF hvFnbr hu₀F
  obtain ⟨PB, hPB, hPBint⟩ :=
    MinimalConnectedIsPath.exists_path_interior_in hFconn hvF hw₀nF hvFnbr hw₀F
  have hPAavoid := Aux.path_avoid hFout hPA hPAint hvS hu₀LS.1 hvnew₀ hu₀nw₀ hw₀nF
  have hPBavoid := Aux.path_avoid hFout hPB hPBint hvS hw₀RS.1 hvneu₀ hu₀nw₀.symm hu₀nF
  have hPQint : SPGT.Anticomplete G
      ({w : V | w ∈ SPGT.interior PA} ∪ {w : V | w ∈ SPGT.interior PB}) (A ∪ B ∪ C) := by
    intro x hx y hy
    rcases hx with hx | hx
    · exact hFanti x (hPAint x hx) y hy
    · exact hFanti x (hPBint x hx) y hy
  rcases thm_11_2 G hG hK4 A C B hSC u₀ w₀ R₀ hban v hvS hvSnbr
      (fun hc => hvnw₀ hc.symm) PA PB hPA hPAavoid hPB hPBavoid hPQint with h | h
  · exact h
  · exact absurd h hvnotLS

/-- Claim (6) in the proof of 11.5: `A₁` is complete to `B₂` and `A₂` is complete to `B₁`. -/
theorem core_claim6 {G : SimpleGraph V} (hG : Berge G)
    {A C B Q : Set V} {u₀ w₀ v qk : V} {pq : List V}
    (hdAB : Disjoint A B) (hpqFrom : IsAntipathFrom G pq v qk) (hpqlen2 : 2 ≤ pq.length)
    (hvneqk : v ≠ qk) (hqkQ : qk ∈ Q) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x)
    (hintQ : ∀ z ∈ SPGT.interior pq, z ∈ Q)
    (hintAB : ∀ z ∈ SPGT.interior pq, ∀ x ∈ A ∪ B, G.Adj z x)
    (hSnotpq : ∀ y ∈ A ∪ B ∪ C, y ∉ pq) (claim5 : Even pq.length)
    (hu₀LS : IsLeftStar G A C B u₀) (hw₀RS : IsRightStar G A C B w₀)
    (hu₀notpq : u₀ ∉ pq) (hw₀notpq : w₀ ∉ pq)
    (hu₀Q : ∀ q ∈ Q, G.Adj u₀ q) (hw₀Q : ∀ q ∈ Q, G.Adj w₀ q)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hvneu₀ : v ≠ u₀) (hvnew₀ : v ≠ w₀) :
    (∀ a ∈ A, G.Adj qk a → ∀ b ∈ B, ¬ G.Adj qk b → G.Adj a b) ∧
      (∀ a ∈ A, ¬ G.Adj qk a → ∀ b ∈ B, G.Adj qk b → G.Adj a b) := by
  have hcross3 : ∀ (st y z : V), st ∉ pq → y ∉ pq → z ∉ pq →
      (∀ q ∈ Q, G.Adj st q) → G.Adj v y → G.Adj v z → ¬ G.Adj v st → v ≠ st →
      ¬ G.Adj qk y → G.Adj qk z → (∀ w ∈ SPGT.interior pq, G.Adj w y) →
      (∀ w ∈ SPGT.interior pq, G.Adj w z) → y ≠ st → z ≠ st → y ≠ z →
      ∀ x ∈ pq, ∀ w ∈ [y, z, st], (Gᶜ.Adj x w ↔ (x = qk ∧ w = y) ∨ (x = v ∧ w = st)) := by
    intro st y z hstpq hypq hzpq hstQ hvy hvz hvst hvnst hqky hqkz hinty hintz
      hyst hzst hyz x hx w hw
    have hwcase : w = y ∨ w = z ∨ w = st := by simpa using hw
    have hxcase : x = v ∨ x = qk ∨ x ∈ SPGT.interior pq := by
      by_cases h1 : x = v
      · exact Or.inl h1
      by_cases h2 : x = qk
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((PathBasics.mem_interior_iff_of_pathFrom hpqFrom).mpr ⟨hx, h1, h2⟩))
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
          ⟨fun hc => hypq (hc ▸ (PathBasics.isPathFrom_ends_mem hpqFrom).2), hqky⟩)
          (Or.inl ⟨rfl, rfl⟩)
      · exact iff_of_false (hnotG _ _ hqkz)
          (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [hyz h.symm, hvneqk h.symm])
      · exact iff_of_false (hnotG _ _ (hstQ _ hqkQ).symm)
          (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [hyst h.symm, hvneqk h.symm])
    · have hxv : x ≠ v := ((PathBasics.mem_interior_iff_of_pathFrom hpqFrom).mp hxint).2.1
      have hxqk : x ≠ qk := ((PathBasics.mem_interior_iff_of_pathFrom hpqFrom).mp hxint).2.2
      rcases hwcase with rfl | rfl | rfl
      · exact iff_of_false (hnotG _ _ (hinty x hxint))
          (by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [hxqk h, hxv h])
      · exact iff_of_false (hnotG _ _ (hintz x hxint))
          (by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [hxqk h, hxv h])
      · exact iff_of_false (hnotG _ _ (hstQ x (hintQ x hxint)).symm)
          (by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [hxqk h, hxv h])
  refine ⟨?_, ?_⟩
  · intro a haA hqka b hbB hqkb
    by_contra hnab
    have hbw₀ : b ≠ w₀ := fun hc => hw₀RS.1 (Or.inl (Or.inr (hc ▸ hbB)))
    have haw₀ : a ≠ w₀ := fun hc => hw₀RS.1 (Or.inl (Or.inl (hc ▸ haA)))
    have hba : b ≠ a := fun hc => Set.disjoint_left.mp hdAB haA (hc ▸ hbB)
    have hR : IsPathFrom Gᶜ [b, a, w₀] b w₀ := by
      refine ⟨Aux.isPathList_three (by simp [hba, hbw₀, haw₀]) ?_ ?_ ?_, rfl, by simp⟩
      · exact (SimpleGraph.compl_adj G b a).mpr ⟨hba, fun hc => hnab hc.symm⟩
      · exact (SimpleGraph.compl_adj G a w₀).mpr
          ⟨haw₀, fun hc => hw₀RS.2.2 a (Or.inl haA) hc.symm⟩
      · exact fun hc => ((SimpleGraph.compl_adj G b w₀).mp hc).2 (hw₀RS.2.1 b hbB).symm
    have hhole : IsHoleList Gᶜ (pq ++ [b, a, w₀]) := by
      refine PathGlue.glue_hole (G := Gᶜ) hpqFrom hR ?_ ?_ (by simp; omega)
      · intro x hx hcon
        have : x = b ∨ x = a ∨ x = w₀ := by simpa using hcon
        rcases this with rfl | rfl | rfl
        · exact hSnotpq x (Or.inl (Or.inr hbB)) hx
        · exact hSnotpq x (Or.inl (Or.inl haA)) hx
        · exact hw₀notpq hx
      · exact hcross3 w₀ b a hw₀notpq (hSnotpq b (Or.inl (Or.inr hbB)))
          (hSnotpq a (Or.inl (Or.inl haA))) hw₀Q (hvAB b (Or.inr hbB)) (hvAB a (Or.inl haA))
          (fun hc => hvnw₀ hc.symm) hvnew₀ hqkb hqka
          (fun w hw => hintAB w hw b (Or.inr hbB)) (fun w hw => hintAB w hw a (Or.inl haA))
          hbw₀ haw₀ hba
    have hev := hG.2 _ hhole
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev
    rw [Nat.even_iff] at hev
    rw [Nat.even_iff] at claim5
    omega
  · intro a haA hqka b hbB hqkb
    by_contra hnab
    have hbu₀ : b ≠ u₀ := fun hc => hu₀LS.1 (Or.inl (Or.inr (hc ▸ hbB)))
    have hau₀ : a ≠ u₀ := fun hc => hu₀LS.1 (Or.inl (Or.inl (hc ▸ haA)))
    have hab : a ≠ b := fun hc => Set.disjoint_left.mp hdAB haA (hc ▸ hbB)
    have hR : IsPathFrom Gᶜ [a, b, u₀] a u₀ := by
      refine ⟨Aux.isPathList_three (by simp [hab, hbu₀, hau₀]) ?_ ?_ ?_, rfl, by simp⟩
      · exact (SimpleGraph.compl_adj G a b).mpr ⟨hab, hnab⟩
      · exact (SimpleGraph.compl_adj G b u₀).mpr
          ⟨hbu₀, fun hc => hu₀LS.2.2 b (Or.inl hbB) hc.symm⟩
      · exact fun hc => ((SimpleGraph.compl_adj G a u₀).mp hc).2 (hu₀LS.2.1 a haA).symm
    have hhole : IsHoleList Gᶜ (pq ++ [a, b, u₀]) := by
      refine PathGlue.glue_hole (G := Gᶜ) hpqFrom hR ?_ ?_ (by simp; omega)
      · intro x hx hcon
        have : x = a ∨ x = b ∨ x = u₀ := by simpa using hcon
        rcases this with rfl | rfl | rfl
        · exact hSnotpq x (Or.inl (Or.inl haA)) hx
        · exact hSnotpq x (Or.inl (Or.inr hbB)) hx
        · exact hu₀notpq hx
      · exact hcross3 u₀ a b hu₀notpq (hSnotpq a (Or.inl (Or.inl haA)))
          (hSnotpq b (Or.inl (Or.inr hbB))) hu₀Q (hvAB a (Or.inl haA)) (hvAB b (Or.inr hbB))
          (fun hc => hvnu₀ hc.symm) hvneu₀ hqka hqkb
          (fun w hw => hintAB w hw a (Or.inl haA)) (fun w hw => hintAB w hw b (Or.inr hbB))
          hau₀ hbu₀ hab
    have hev := hG.2 _ hhole
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev
    rw [Nat.even_iff] at hev
    rw [Nat.even_iff] at claim5
    omega

/-- Claim (7) in the proof of 11.5 (one side): `q_k` has a neighbour in `B`. -/
theorem core_claim7_B1 [Finite V] {G : SimpleGraph V} (hG : Berge G)
    (hK4nd : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    {A C B F : Set V} {u₀ w₀ qk : V} {R₀ : List V}
    (hSC : StepConnected G A C B) (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hFanti : SPGT.Anticomplete G F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hw₀RS : IsRightStar G A C B w₀)
    (hw₀F : ∃ f ∈ F, G.Adj w₀ f) (hban : IsBanister G A C B u₀ R₀ w₀)
    (hqkS : qk ∉ A ∪ B ∪ C) (hqknF : qk ∉ F) (hqkFnbr : ∃ f ∈ F, G.Adj qk f)
    (hqkSnbr : ∃ y ∈ A ∪ B ∪ C, G.Adj qk y) (hqknoLS : ¬ IsLeftStar G A C B qk) :
    ∃ b ∈ B, G.Adj qk b := by
  obtain ⟨-, ⟨hAne, hBne⟩, -⟩ := id hSC
  obtain ⟨xa, hxa⟩ := hAne
  obtain ⟨xb, hxb⟩ := hBne
  have hu₀nF : u₀ ∉ F := Aux.star_notMem_F hFanti (Or.inl (Or.inl hxa)) (hu₀LS.2.1 xa hxa)
  have hw₀nF : w₀ ∉ F := Aux.star_notMem_F hFanti (Or.inl (Or.inr hxb)) (hw₀RS.2.1 xb hxb)
  have hu₀nw₀ : u₀ ≠ w₀ := fun hc => hw₀RS.2.2 xa (Or.inl hxa) (hc ▸ hu₀LS.2.1 xa hxa)
  have hqkneu₀ : qk ≠ u₀ := fun hc => hqknoLS (hc ▸ hu₀LS)
  obtain ⟨PQB, hPQB, hPQBint⟩ :=
    MinimalConnectedIsPath.exists_path_interior_in hFconn hqknF hw₀nF hqkFnbr hw₀F
  by_contra hcon
  have hcon' : SPGT.VertexAnticomplete G qk B := fun b hb hadj => hcon ⟨b, hb, hadj⟩
  refine hqknoLS (thm_11_1 G hG hK4nd A C B hSC u₀ w₀ R₀ hban qk hqkS ?_ hcon'
    PQB hPQB (Aux.path_avoid hFout hPQB hPQBint hqkS hw₀RS.1 hqkneu₀ hu₀nw₀.symm hu₀nF) ?_)
  · obtain ⟨y, hy, hadjy⟩ := hqkSnbr
    rcases hy with (hyA | hyB) | hyC
    · exact ⟨y, Or.inl hyA, hadjy⟩
    · exact absurd hadjy (hcon' y hyB)
    · exact ⟨y, Or.inr hyC, hadjy⟩
  · exact fun x hx y hy => hFanti x (hPQBint x hx) y hy

/-- Claim (8) in 11.5: `¬ G.Adj u₀ w₀`, disjoint `F`-neighbours, and `PP` meets `F_v, F_{q_k}`. -/
theorem core_claim8 {G : SimpleGraph V} (hG : Berge G)
    {A C B F Q : Set V} {u₀ w₀ v qk a₁ bb₁ a₂ bb₂ : V} {PP : List V}
    (hdAB : Disjoint A B) (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C)
    (hFanti : SPGT.Anticomplete G F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hw₀RS : IsRightStar G A C B w₀)
    (hu₀nw₀ : u₀ ≠ w₀) (hu₀nF : u₀ ∉ F) (hw₀nF : w₀ ∉ F)
    (hvS : v ∉ A ∪ B ∪ C) (hvF : v ∉ F) (hvneu₀ : v ≠ u₀) (hvnew₀ : v ≠ w₀)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x)
    (hqkQ : qk ∈ Q) (hqknF : qk ∉ F) (hqkneu₀ : qk ≠ u₀) (hqknew₀ : qk ≠ w₀)
    (hu₀Q : ∀ q ∈ Q, G.Adj u₀ q) (hw₀Q : ∀ q ∈ Q, G.Adj w₀ q)
    (ha₁A : a₁ ∈ A) (hb₁B : bb₁ ∈ B) (ha₂A : a₂ ∈ A) (hb₂B : bb₂ ∈ B)
    (hna₁b₂ : ¬ G.Adj a₁ bb₂) (ha₁b₁ : G.Adj a₁ bb₁) (ha₂b₂ : G.Adj a₂ bb₂)
    (hPP : IsPathFrom G PP u₀ w₀) (hPPint : ∀ x ∈ SPGT.interior PP, x ∈ F) :
    ¬ G.Adj u₀ w₀ ∧ (∀ f ∈ F, G.Adj u₀ f → ¬ G.Adj w₀ f) ∧
      (∃ z ∈ SPGT.interior PP, G.Adj v z) ∧ (∃ z ∈ SPGT.interior PP, G.Adj qk z) := by
  have hABne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy =>
    Set.disjoint_left.mp hdAB hx (hxy ▸ hy)
  have ha₁S : a₁ ∈ A ∪ B ∪ C := Or.inl (Or.inl ha₁A)
  have hb₁S : bb₁ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₁B)
  have ha₂S : a₂ ∈ A ∪ B ∪ C := Or.inl (Or.inl ha₂A)
  have hb₂S : bb₂ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₂B)
  have hb₂nea₂ : bb₂ ≠ a₂ := (hABne a₂ ha₂A bb₂ hb₂B).symm
  have hu₀w₀nadj : ¬ G.Adj u₀ w₀ := by
    intro hadj
    have hne1 : a₁ ≠ u₀ := fun hc => hu₀LS.1 (hc ▸ ha₁S)
    have hne2 : a₁ ≠ w₀ := fun hc => hw₀RS.1 (hc ▸ ha₁S)
    have hne3 : a₁ ≠ bb₂ := hABne a₁ ha₁A bb₂ hb₂B
    have hne4 : bb₂ ≠ u₀ := fun hc => hu₀LS.1 (hc ▸ hb₂S)
    have hne5 : bb₂ ≠ w₀ := fun hc => hw₀RS.1 (hc ▸ hb₂S)
    have hpath : IsPathList G [a₁, u₀, w₀, bb₂] := by
      refine PathGlue.isPathList_four
        (by simp [hne1, hne2, hne3, hu₀nw₀, Ne.symm hne4, Ne.symm hne5])
        (hu₀LS.2.1 a₁ ha₁A).symm hadj (hw₀RS.2.1 bb₂ hb₂B)
        (fun hc => hw₀RS.2.2 a₁ (Or.inl ha₁A) hc.symm) hna₁b₂
        (hu₀LS.2.2 bb₂ (Or.inl hb₂B))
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
      refine PrismBasics.isHoleList_of_path_add_vertex hpf (by rw [PathBasics.pathLength_eq]; simp)
        (hvAB a₁ (Or.inl ha₁A)) (hvAB bb₂ (Or.inr hb₂B)) hvnotmem ?_
      intro x hx
      have : x = u₀ ∨ x = w₀ := by simpa [SPGT.interior] using hx
      rcases this with h | h
      · exact fun hc => hvnu₀ (h ▸ hc).symm
      · exact fun hc => hvnw₀ (h ▸ hc).symm
    have hev := hG.1 _ hhole
    simp only [holeLength, List.length_cons, List.length_nil] at hev
    rw [Nat.even_iff] at hev
    omega
  have claim8a : ∀ f ∈ F, G.Adj u₀ f → ¬ G.Adj w₀ f := by
    intro f hfF hu₀f hw₀f
    have hne1 : u₀ ≠ a₁ := fun hc => hu₀LS.1 (hc ▸ ha₁S)
    have hne2 : u₀ ≠ bb₁ := fun hc => hu₀LS.1 (hc ▸ hb₁S)
    have hne3 : a₁ ≠ bb₁ := hABne a₁ ha₁A bb₁ hb₁B
    have hne4 : a₁ ≠ w₀ := fun hc => hw₀RS.1 (hc ▸ ha₁S)
    have hne5 : bb₁ ≠ w₀ := fun hc => hw₀RS.1 (hc ▸ hb₁S)
    have hpath : IsPathList G [u₀, a₁, bb₁, w₀] :=
      PathGlue.isPathList_four
        (by simp [hne1, hne2, hu₀nw₀, hne3, hne4, hne5])
        (hu₀LS.2.1 a₁ ha₁A) ha₁b₁ (hw₀RS.2.1 bb₁ hb₁B).symm
        (hu₀LS.2.2 bb₁ (Or.inl hb₁B)) hu₀w₀nadj
        (fun hc => hw₀RS.2.2 a₁ (Or.inl ha₁A) hc.symm)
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
      refine PrismBasics.isHoleList_of_path_add_vertex hpf
        (by rw [PathBasics.pathLength_eq]; simp) hu₀f.symm hw₀f.symm hfnotmem ?_
      intro x hx
      have hc : x = a₁ ∨ x = bb₁ := by simpa [SPGT.interior] using hx
      rcases hc with h | h
      · exact fun hadj => hFanti f hfF a₁ ha₁S (h ▸ hadj)
      · exact fun hadj => hFanti f hfF bb₁ hb₁S (h ▸ hadj)
    have hev := hG.1 _ hhole
    simp only [holeLength, List.length_cons, List.length_nil] at hev
    rw [Nat.even_iff] at hev
    omega
  have hPP3 : 3 ≤ PP.length :=
    MinimalConnectedIsPath.three_le_length_of_not_adj hPP hu₀nw₀ hu₀w₀nadj
  have hPPmem : ∀ x ∈ PP, x = u₀ ∨ x = w₀ ∨ x ∈ SPGT.interior PP := by
    intro x hx
    by_cases h1 : x = u₀
    · exact Or.inl h1
    by_cases h2 : x = w₀
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ((PathBasics.mem_interior_iff_of_pathFrom hPP).mpr ⟨hx, h1, h2⟩))
  have hPPoutS : ∀ x ∈ PP, x ∉ A ∪ B ∪ C := by
    intro x hx
    rcases hPPmem x hx with h | h | h
    · rw [h]; exact hu₀LS.1
    · rw [h]; exact hw₀RS.1
    · exact hFout x (hPPint x h)
  have hintne : ∀ x ∈ SPGT.interior PP, x ≠ u₀ ∧ x ≠ w₀ := by
    intro x hx
    exact ⟨((PathBasics.mem_interior_iff_of_pathFrom hPP).mp hx).2.1,
      ((PathBasics.mem_interior_iff_of_pathFrom hPP).mp hx).2.2⟩
  have hcross1 : ∀ x ∈ PP, ∀ t ∈ [bb₂, a₂],
      (G.Adj x t ↔ (x = w₀ ∧ t = bb₂) ∨ (x = u₀ ∧ t = a₂)) := by
    intro x hx t ht
    have htc : t = bb₂ ∨ t = a₂ := by simpa using ht
    rcases hPPmem x hx with hxc | hxc | hxint
    · rw [hxc]
      rcases htc with h | h <;> rw [h]
      · exact iff_of_false (hu₀LS.2.2 bb₂ (Or.inl hb₂B))
          (by rintro (⟨hc, -⟩ | ⟨-, hc⟩); exacts [hu₀nw₀ hc, hb₂nea₂ hc])
      · exact iff_of_true (hu₀LS.2.1 a₂ ha₂A) (Or.inr ⟨rfl, rfl⟩)
    · rw [hxc]
      rcases htc with h | h <;> rw [h]
      · exact iff_of_true (hw₀RS.2.1 bb₂ hb₂B) (Or.inl ⟨rfl, rfl⟩)
      · exact iff_of_false (hw₀RS.2.2 a₂ (Or.inl ha₂A))
          (by rintro (⟨-, hc⟩ | ⟨hc, -⟩); exacts [hb₂nea₂ hc.symm, hu₀nw₀ hc.symm])
    · have hxF : x ∈ F := hPPint x hxint
      have hxn := hintne x hxint
      rcases htc with h | h <;> rw [h]
      · exact iff_of_false (hFanti x hxF bb₂ hb₂S)
          (by rintro (⟨hc, -⟩ | ⟨hc, -⟩); exacts [hxn.2 hc, hxn.1 hc])
      · exact iff_of_false (hFanti x hxF a₂ ha₂S)
          (by rintro (⟨hc, -⟩ | ⟨hc, -⟩); exacts [hxn.2 hc, hxn.1 hc])
  have hPPeven : Even PP.length := by
    have hRpath1 : IsPathFrom G [bb₂, a₂] bb₂ a₂ :=
      ⟨PathBasics.isPathList_pair ha₂b₂.symm, rfl, by simp⟩
    have hhole1 : IsHoleList G (PP ++ [bb₂, a₂]) := by
      refine PathGlue.glue_hole hPP hRpath1 ?_ hcross1
        (by simp only [List.length_cons, List.length_nil]; omega)
      intro x hx hmem
      have hc : x = bb₂ ∨ x = a₂ := by simpa using hmem
      rcases hc with h | h
      · exact hPPoutS x hx (h ▸ hb₂S)
      · exact hPPoutS x hx (h ▸ ha₂S)
    have hev := hG.1 _ hhole1
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev
    rw [Nat.even_iff] at hev ⊢
    omega
  have claim8v : ∃ z ∈ SPGT.interior PP, G.Adj v z := by
    by_contra hcon
    have hcon' : ∀ z ∈ SPGT.interior PP, ¬ G.Adj v z := fun z hz hadj => hcon ⟨z, hz, hadj⟩
    have hb₂nev : bb₂ ≠ v := fun hc => hvS (hc ▸ hb₂S)
    have hvnea₁ : v ≠ a₁ := fun hc => hvS (hc ▸ ha₁S)
    have hb₂nea₁ : bb₂ ≠ a₁ := (hABne a₁ ha₁A bb₂ hb₂B).symm
    have hR : IsPathFrom G [bb₂, v, a₁] bb₂ a₁ := by
      refine ⟨Aux.isPathList_three (by simp [hb₂nev, hvnea₁, hb₂nea₁]) ?_ ?_ ?_, rfl, by simp⟩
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
        · exact iff_of_false (hu₀LS.2.2 bb₂ (Or.inl hb₂B))
            (by rintro (⟨hc, -⟩ | ⟨-, hc⟩); exacts [hu₀nw₀ hc, hb₂nea₁ hc])
        · exact iff_of_false hvnu₀
            (by rintro (⟨hc, -⟩ | ⟨-, hc⟩); exacts [hu₀nw₀ hc, hvnea₁ hc])
        · exact iff_of_true (hu₀LS.2.1 a₁ ha₁A) (Or.inr ⟨rfl, rfl⟩)
      · rw [hxc]
        rcases htc with h | h | h <;> rw [h]
        · exact iff_of_true (hw₀RS.2.1 bb₂ hb₂B) (Or.inl ⟨rfl, rfl⟩)
        · exact iff_of_false hvnw₀
            (by rintro (⟨-, hc⟩ | ⟨hc, -⟩); exacts [hb₂nev hc.symm, hu₀nw₀ hc.symm])
        · exact iff_of_false (fun hc => hw₀RS.2.2 a₁ (Or.inl ha₁A) hc)
            (by rintro (⟨-, hc⟩ | ⟨hc, -⟩); exacts [hb₂nea₁ hc.symm, hu₀nw₀ hc.symm])
      · have hxF : x ∈ F := hPPint x hxint
        have hxn := hintne x hxint
        rcases htc with h | h | h <;> rw [h]
        · exact iff_of_false (hFanti x hxF bb₂ hb₂S)
            (by rintro (⟨hc, -⟩ | ⟨hc, -⟩); exacts [hxn.2 hc, hxn.1 hc])
        · exact iff_of_false (fun hadj => hcon' x hxint hadj.symm)
            (by rintro (⟨hc, -⟩ | ⟨hc, -⟩); exacts [hxn.2 hc, hxn.1 hc])
        · exact iff_of_false (hFanti x hxF a₁ ha₁S)
            (by rintro (⟨hc, -⟩ | ⟨hc, -⟩); exacts [hxn.2 hc, hxn.1 hc])
    have hhole : IsHoleList G (PP ++ [bb₂, v, a₁]) := by
      refine PathGlue.glue_hole hPP hR ?_ hcross2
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
    have hev := hG.1 _ hhole
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev
    rw [Nat.even_iff] at hev
    rw [Nat.even_iff] at hPPeven
    omega
  have hqknotPP : qk ∉ PP := by
    intro hmem
    rcases hPPmem qk hmem with h | h | h
    · exact hqkneu₀ h
    · exact hqknew₀ h
    · exact hqknF (hPPint qk h)
  have claim8q : ∃ z ∈ SPGT.interior PP, G.Adj qk z := by
    by_contra hcon
    have hcon' : ∀ z ∈ SPGT.interior PP, ¬ G.Adj qk z := fun z hz hadj => hcon ⟨z, hz, hadj⟩
    have hhole : IsHoleList G (qk :: PP) :=
      PrismBasics.isHoleList_of_path_add_vertex hPP
        (by rw [PathBasics.pathLength_eq]; omega) (hu₀Q qk hqkQ).symm (hw₀Q qk hqkQ).symm
        hqknotPP hcon'
    have hev := hG.1 _ hhole
    simp only [holeLength, List.length_cons] at hev
    rw [Nat.even_iff] at hev
    rw [Nat.even_iff] at hPPeven
    omega
  exact ⟨hu₀w₀nadj, claim8a, claim8v, claim8q⟩

/-- Contradiction step for claim (9) via theorem 2.2 in the complement. -/
theorem core_step9 [Finite V] {G : SimpleGraph V} (hG : Berge G)
    {A C B F Q : Set V} {v qk : V} {pq : List V}
    (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hFanti : SPGT.Anticomplete G F (A ∪ B ∪ C))
    (hQout : ∀ q ∈ Q, q ∉ (A ∪ B ∪ C) ∪ F) (hvF : v ∉ F) (hqkS : qk ∉ A ∪ B ∪ C)
    (hpqFrom : IsAntipathFrom G pq v qk) (hpqlen2 : 2 ≤ pq.length)
    (hpqQ : ∀ z ∈ pq, z ≠ v → z ∈ Q) (hprefAB : ∀ z ∈ pq, z ≠ qk → ∀ x ∈ A ∪ B, G.Adj z x)
    (hSnotpq : ∀ y ∈ A ∪ B ∪ C, y ∉ pq) (claim5 : Even pq.length)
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
    exact hFanti f (hFpF hf) y hy hadj.symm
  have hFpnotmemS : ∀ y ∈ A ∪ B ∪ C, y ∉ Fp := fun y hy hc => hFout y (hFpF hc) hy
  have hextFrom : IsAntipathFrom G (pq ++ [ee]) v ee := by
    refine PathAttach.isPathFrom_concat (G := Gᶜ) hpqFrom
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
    PathBasics.getElem_zero_of_head? hextFrom.2.1 (by omega)
  have hextlast : (pq ++ [ee])[(pq ++ [ee]).length - 1]'(by omega) = ee :=
    PathBasics.getElem_last_of_getLast? hextFrom.2.2 (by omega)
  have hwitness : ∃ hj : (pq ++ [ee]).length - 1 < (pq ++ [ee]).length,
      1 ≤ (pq ++ [ee]).length - 1 ∧
      ¬ ∃ f ∈ Fp, G.Adj ((pq ++ [ee])[(pq ++ [ee]).length - 1]'hj) f := by
    refine ⟨by omega, by omega, ?_⟩
    rw [hextlast]
    exact hVSnoFp ee heS
  obtain ⟨i, ⟨hi, hi1, hinbr⟩, himin⟩ :=
    ExtremalChoice.exists_min_nat
      (fun j : ℕ => ∃ hj : j < (pq ++ [ee]).length, 1 ≤ j ∧
        ¬ ∃ f ∈ Fp, G.Adj ((pq ++ [ee])[j]'hj) f)
      id ⟨(pq ++ [ee]).length - 1, hwitness⟩
  have hiub : i ≤ pq.length := by omega
  have himin' : ∀ (j : ℕ), 1 ≤ j → j < i → ∀ (hj : j < (pq ++ [ee]).length),
      ∃ f ∈ Fp, G.Adj ((pq ++ [ee])[j]'hj) f := by
    intro j hj1 hji hj
    by_contra hcon
    have := himin j ⟨hj, hj1, hcon⟩
    simp only [id] at this
    omega
  obtain ⟨pre, hprelen, hpreFrom, hpremem⟩ :
      ∃ pre : List V, pre.length = i + 1 ∧
        IsPathFrom Gᶜ pre v ((pq ++ [ee])[i]'hi) ∧
        (∀ x : V, x ∈ pre ↔ ∃ (k : ℕ) (hk : k < (pq ++ [ee]).length), k ≤ i ∧
          ((pq ++ [ee])[k]'hk) = x) := by
    refine ⟨((pq ++ [ee]).drop 0).take (i - 0 + 1), ?_, ?_, ?_⟩
    · rw [PathBasics.length_slice (pq ++ [ee]) (Nat.zero_le i) hi]; omega
    · have h := PathBasics.isPathFrom_slice (G := Gᶜ) hextFrom.1 (i := 0) (j := i)
        (by omega) hi
      rwa [hext0] at h
    · intro x
      rw [PathBasics.mem_slice_iff (pq ++ [ee]) (Nat.zero_le i) hi]
      constructor
      · rintro ⟨k, hk, -, h2, h3⟩
        exact ⟨k, hk, h2, h3⟩
      · rintro ⟨k, hk, h2, h3⟩
        exact ⟨k, hk, Nat.zero_le k, h2, h3⟩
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
      exact hxne (by rw [← hkx]; exact Aux.getElem_eq_index (pq ++ [ee]) hk hi hc)
    have hklt : k < i := by omega
    have hkpq : k < pq.length := by omega
    refine ⟨?_, by rw [← hkx]; exact hextidx k hk hkpq⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have hv' : ((pq ++ [ee])[k]'hk) = v := by
        rw [← hext0]
        exact Aux.getElem_eq_index (pq ++ [ee]) hk (by omega) hk0
      rw [← hkx, hv']
      exact hvFp
    · rw [← hkx]
      exact himin' k hk0 hklt hk
  have hFpanti : SPGT.AnticonnectedSet Gᶜ Fp := by
    change SPGT.ConnectedSet (Gᶜ)ᶜ Fp
    rw [compl_compl]
    exact hFpconn
  have hcompC : SPGT.VertexComplete Gᶜ comp Fp := by
    intro x hx
    refine (SimpleGraph.compl_adj G comp x).mpr ⟨?_, ?_⟩
    · intro hceq
      exact hFout x (hFpF hx) (hceq ▸ hcompS)
    · intro hcadj
      exact hFanti x (hFpF hx) comp hcompS hcadj.symm
  have hpn : SPGT.VertexComplete Gᶜ ((pq ++ [ee])[i]'hi) Fp := by
    intro x hx
    refine (SimpleGraph.compl_adj G _ x).mpr ⟨?_, ?_⟩
    · rintro rfl
      exact hextnotF _ hextiMem (hFpF hx)
    · intro hcadj
      exact hinbr ⟨x, hx, hcadj⟩
  rcases Nat.even_or_odd i with hipar | hipar
  · have hsfarnotpre : sfar ∉ pre := by
      intro hc
      rcases hextmem sfar (hpresub sfar hc) with h | h | h
      · exact hsfarnev h
      · exact hsfarS (h ▸ heS)
      · exact hsfarnotpq h.2
    have hcons : IsPathFrom Gᶜ (sfar :: pre) sfar ((pq ++ [ee])[i]'hi) := by
      refine PathAttach.isPathFrom_cons (G := Gᶜ) hpreFrom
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
      rw [PathBasics.pathLength_cons, hprelen, Nat.odd_iff]
      rw [Nat.even_iff] at hipar
      omega
    have hpX : ∀ w ∈ (sfar :: pre), w ∉ Fp := by
      intro w hw
      rcases List.mem_cons.mp hw with h | h
      · rw [h]; exact fun hc => hsfarnF (hFpF hc)
      · exact fun hc => hextnotF w (hpresub w h) (hFpF hc)
    have hp₁ : SPGT.VertexComplete Gᶜ sfar Fp := by
      intro x hx
      refine (SimpleGraph.compl_adj G sfar x).mpr ⟨?_, ?_⟩
      · rintro rfl
        exact hsfarnF (hFpF hx)
      · intro hcadj
        exact hsfarFp ⟨x, hx, hcadj⟩
    have hnoedge : ¬ ∃ u ∈ (sfar :: pre), ∃ w ∈ (sfar :: pre),
        SPGT.EdgeComplete Gᶜ Fp u w := by
      rintro ⟨u, hu, w, hw, hadj, hcu, hcw⟩
      have hkey : ∀ z ∈ (sfar :: pre), SPGT.VertexComplete Gᶜ z Fp →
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
          PathBasics.getElem_zero_of_head? hcons.2.1 (by omega)
        have hl : (sfar :: pre)[(sfar :: pre).length - 1]'(by omega)
            = ((pq ++ [ee])[i]'hi) :=
          PathBasics.getElem_last_of_getLast? hcons.2.2 (by omega)
        rw [← h0, ← hl]
        exact PathBasics.path_not_adj_of_gap hcons.1 (by omega) (by omega)
          (by omega) (by omega)
      rcases hkey u hu hcu with h1 | h1 <;> rcases hkey w hw hcw with h2 | h2 <;>
        rw [h1, h2] at hadj
      · exact Gᶜ.irrefl hadj
      · exact hendsnadj hadj
      · exact hendsnadj hadj.symm
      · exact Gᶜ.irrefl hadj
    obtain ⟨z, hzint, hzadj⟩ :=
      _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_2 Gᶜ (HoleBasics.berge_compl.mpr hG)
          Fp
        hFpanti (sfar :: pre) sfar ((pq ++ [ee])[i]'hi) hcons hpX hodd hp₁ hpn hnoedge
        comp hcompC
    rw [PathBasics.mem_interior_iff_of_pathFrom hcons] at hzint
    obtain ⟨hzm, hzh, hze⟩ := hzint
    have hzpre : z ∈ pre := by
      rcases List.mem_cons.mp hzm with h | h
      · exact absurd h hzh
      · exact h
    exact ((SimpleGraph.compl_adj G comp z).mp hzadj).2
      (hcomppq z (hkeyidx z hzpre hze).2)
  · have hilt : i < pq.length := by
      rw [Nat.odd_iff] at hipar
      rw [Nat.even_iff] at claim5
      omega
    have hpresubpq : ∀ x ∈ pre, x ∈ pq := by
      intro x hx
      obtain ⟨k, hk, hki, hkx⟩ := (hpremem x).mp hx
      rw [← hkx]
      exact hextidx k hk (by omega)
    have hcons1 : IsPathFrom Gᶜ (snear :: pre) snear ((pq ++ [ee])[i]'hi) := by
      refine PathAttach.isPathFrom_cons (G := Gᶜ) hpreFrom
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
      refine PathAttach.isPathFrom_cons (G := Gᶜ) hcons1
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
      rw [PathBasics.pathLength_cons, List.length_cons, hprelen, Nat.odd_iff]
      rw [Nat.odd_iff] at hipar
      omega
    have hpX : ∀ w ∈ (hook :: snear :: pre), w ∉ Fp := by
      intro w hw
      rcases List.mem_cons.mp hw with h | h
      · rw [h]; exact hFpnotmemS hook hhookS
      rcases List.mem_cons.mp h with h' | h'
      · rw [h']; exact fun hc => hsnearnF (hFpF hc)
      · exact fun hc => hextnotF w (hpresub w h') (hFpF hc)
    have hp₁ : SPGT.VertexComplete Gᶜ hook Fp := by
      intro x hx
      refine (SimpleGraph.compl_adj G hook x).mpr ⟨?_, ?_⟩
      · intro hceq
        exact hFout x (hFpF hx) (hceq ▸ hhookS)
      · intro hcadj
        exact hVSnoFp hook hhookS ⟨x, hx, hcadj⟩
    have hnoedge : ¬ ∃ u ∈ (hook :: snear :: pre), ∃ w ∈ (hook :: snear :: pre),
        SPGT.EdgeComplete Gᶜ Fp u w := by
      rintro ⟨u, hu, w, hw, hadj, hcu, hcw⟩
      have hkey : ∀ z ∈ (hook :: snear :: pre), SPGT.VertexComplete Gᶜ z Fp →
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
          PathBasics.getElem_zero_of_head? hcons2.2.1 (by omega)
        have hl : (hook :: snear :: pre)[(hook :: snear :: pre).length - 1]'(by omega)
            = ((pq ++ [ee])[i]'hi) :=
          PathBasics.getElem_last_of_getLast? hcons2.2.2 (by omega)
        rw [← h0, ← hl]
        exact PathBasics.path_not_adj_of_gap hcons2.1 (by omega) (by omega)
          (by omega) (by omega)
      rcases hkey u hu hcu with h1 | h1 <;> rcases hkey w hw hcw with h2 | h2 <;>
        rw [h1, h2] at hadj
      · exact Gᶜ.irrefl hadj
      · exact hendsnadj hadj
      · exact hendsnadj hadj.symm
      · exact Gᶜ.irrefl hadj
    obtain ⟨z, hzint, hzadj⟩ :=
      _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_2 Gᶜ (HoleBasics.berge_compl.mpr hG)
          Fp
        hFpanti (hook :: snear :: pre) hook ((pq ++ [ee])[i]'hi) hcons2 hpX hodd hp₁ hpn
        hnoedge comp hcompC
    rw [PathBasics.mem_interior_iff_of_pathFrom hcons2] at hzint
    obtain ⟨hzm, hzh, hze⟩ := hzint
    have hGadj : G.Adj comp z := by
      rcases List.mem_cons.mp hzm with h | h
      · exact absurd h hzh
      rcases List.mem_cons.mp h with h' | h'
      · rw [h']; exact hcompsnear
      · exact hcomppq z (hpresubpq z h')
    exact ((SimpleGraph.compl_adj G comp z).mp hzadj).2 hGadj

end CoreHelpers
end SPGT
end PaperLib.PerfectGraph.Statements.S11
end
