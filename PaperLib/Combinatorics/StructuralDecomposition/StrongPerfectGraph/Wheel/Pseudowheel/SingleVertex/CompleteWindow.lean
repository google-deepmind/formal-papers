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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.EdgeParity.EdgeIndices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.EdgeParity.OnlyEndsComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.Windows
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.TypeStar

/-!
# The window of complete vertices

This file defines what it means for a vertex to have a covering subpath. It proves small facts about
paths and slices, and that the `Y`-complete vertices after `p₁` lie in a window of length at least
three that starts at an even position.

## Main definitions

* `VertexHasCoveringSubpath`: the conclusion for a single vertex

## Main results

* `three_le_sub_of_complete_window`: the window has length at least three
* `even_first_complete_index`: the first complete position is even
* `vertexHasCoveringSubpath_or_exists_path`: a covering subpath or a path to a complete vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The vertex `v` has a covering subpath: a subpath of `P` that contains all neighbours of `v` in
`P`, has no `Y`-complete internal vertex, and, if `v` is `X`-complete, either consists of `p₁` alone
or contains `pₙ`. -/
abbrev VertexHasCoveringSubpath (G : SimpleGraph V) (X Y : Set V) (P : List V)
    (p₁ pₙ v : V) : Prop :=
  ∃ q : List V, IsPathList G q ∧ q <:+: P ∧
    (∀ w ∈ P, G.Adj v w → w ∈ q) ∧
    (∀ w ∈ interior q, ¬ VertexComplete G w Y) ∧
    (VertexComplete G v X → ({w : V | w ∈ q} = {p₁} ∨ pₙ ∈ q))

/-- Equal indices give equal list entries. -/
theorem getElem_of_eq_index (q : List V) {a b : ℕ} (hab : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst b
  rfl

/-- A path whose ends are adjacent has length one. -/
theorem pathLength_one_of_ends_adj {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hadj : G.Adj a b) : pathLength p = 1 := by
  have hpos : 0 < p.length := path_length_pos hp.1
  have h0 : p[0]'hpos = a := getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = b := getElem_last_of_getLast? hp.2.2 hpos
  have hkey := (hp.1.adj_iff hpos (by omega : p.length - 1 < p.length)).mp
    (by rw [h0, hl]; exact hadj)
  rw [pathLength.eq_1]; omega

/-- A path of length one from `a` to `b` is the list `[a, b]`. -/
theorem eq_pair_of_pathLength_one {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hlen : pathLength p = 1) : p = [a,b] := by
  have hlen2 : p.length = 2 := by rw [pathLength.eq_1] at hlen; omega
  obtain ⟨x, y, hxy⟩ := length_eq_two hlen2
  rw [hxy] at hp ⊢
  have hx : x = a := Option.some_injective _ hp.2.1
  have hy : y = b := by simpa using Option.some_injective _ hp.2.2
  rw [hx, hy]

/-- The ends of a path of length at least two are not adjacent. -/
theorem not_adj_of_two_le_pathLength {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hlen : 2 ≤ pathLength p) : ¬ G.Adj a b := by
  have hpos : 0 < p.length := path_length_pos hp.1
  have h0 : p[0]'hpos = a := getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = b := getElem_last_of_getLast? hp.2.2 hpos
  rw [← h0, ← hl]
  apply path_ends_not_adj hp.1
  rw [pathLength.eq_1] at hlen; omega

/-- The slice of a path from position `i` to position `j ≥ i` is a path between the vertices at
these positions. -/
theorem isPathFrom_slice_le {G : SimpleGraph V} {p : List V}
    (h : IsPathList G p) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    IsPathFrom G ((p.drop i).take (j - i + 1)) (p[i]'(by omega)) (p[j]'hj) := by
  refine ⟨?_, head?_slice p hij hj, getLast?_slice p hij hj⟩
  rcases eq_or_lt_of_le hij with he | hlt
  · have hlen : ((p.drop i).take (j - i + 1)).length = 1 := by rw [length_slice p hij hj]; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    rw [hx]; exact isPathList_singleton G x
  · exact isPathList_slice h hlt hj

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. If every `Y`-complete vertex after `p₁` lies at a position from `i ≥ 1` to `j`, then `j - i ≥
3`. -/
theorem three_le_sub_of_complete_window [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (i j : ℕ)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j) :
    3 ≤ j - i := by
  obtain ⟨hP, -, -, -, -, -, -, hP1Y, -⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  have hcard : 3 ≤ (completeEdgeIndices G Y P).ncard := by
    rw [← ncard_yEdges_eq_ncard_completeEdgeIndices hP]
    exact (odd_completeEdges_of_pseudowheel G hG X Y P hopt.1).1.2
  have hsub : completeEdgeIndices G Y P ⊆ Set.Ico i j := by
    rintro k ⟨hk1, hkY, hk1Y⟩
    have hkpos : 1 ≤ k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst hk0; exact hP1Y hk1 hk1Y
    have hki := hminmax k (by omega) hkpos hkY
    have hki1 := hminmax (k + 1) hk1 (by omega) hk1Y
    exact ⟨hki.1, by omega⟩
  simpa using le_trans hcard (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- There is a `Y`-complete vertex strictly between the first and last `Y`-complete positions
after `p₁`. -/
private theorem exists_y_internal [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (i j : ℕ)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j) :
    ∃ (s : ℕ) (hs : s < P.length), i < s ∧ s < j ∧ VertexComplete G (P[s]'hs) Y := by
  obtain ⟨hP, -, -, -, -, -, -, hP1Y, -⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  have hcard : 3 ≤ (completeEdgeIndices G Y P).ncard := by
    rw [← ncard_yEdges_eq_ncard_completeEdgeIndices hP]
    exact (odd_completeEdges_of_pseudowheel G hG X Y P hopt.1).1.2
  by_contra hno
  push Not at hno
  have hsub : completeEdgeIndices G Y P ⊆ ({j - 1} : Set ℕ) := by
    rintro k ⟨hk1, hkY, hk1Y⟩
    have hkpos : 1 ≤ k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst hk0; exact hP1Y hk1 hk1Y
    have hki := hminmax k (by omega) hkpos hkY
    have hki1 := hminmax (k + 1) hk1 (by omega) hk1Y
    have hnot : ¬ (k + 1 < j) := fun hlt => hno (k + 1) hk1 (by omega) hlt hk1Y
    exact Set.mem_singleton_iff.mpr (by omega)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_singleton] at hle
  omega

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. The first `Y`-complete vertex after `p₁` is at an even position. -/
theorem even_first_complete_index [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (i : ℕ) (hi : i < P.length) (h1i : 1 ≤ i)
    (hYi : VertexComplete G (P[i]'hi) Y)
    (hmin : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t) : Even i := by
  obtain ⟨hP, hlen7, -, houtU, hXuniq, hp₁Y, -, hP1Y, hYex⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, -, -, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hi2 : 2 ≤ i := by
    by_contra h; exact hP1Y (show 1 < P.length by omega) (by simpa [show i = 1 by omega] using hYi)
  let q : List V := (P.drop 0).take (i - 0 + 1)
  have hqfrom : IsPathFrom G q p₁ (P[i]'hi) := hp0 ▸ isPathFrom_slice hP (by omega) hi
  have hqinf : q <:+: P := slice_infix P 0 (i - 0 + 1)
  have hqint : ∀ w ∈ interior q, ¬ VertexComplete G w Y := fun w hw hwY => by
    obtain ⟨t, ht, ht0, hti, rfl⟩ := (mem_interior_slice_iff hP (by omega : 0 < i) hi).mp hw
    exact (not_lt_of_ge (hmin t ht (by omega) hwY)) hti
  have hqLen : q.length = i + 1 := by simp only [q, List.drop_zero, List.length_take]; omega
  have hmax : ∀ (r : List V), r <:+: P →
      (∀ w ∈ interior r, ¬ VertexComplete G w Y) → q <:+: r → r = q := by
    intro r hrP hrint hqr
    obtain ⟨s, hslen, hrEq⟩ := infix_eq_slice r P hrP
    have hrpos : 0 < r.length := by have := List.IsInfix.length_le hqr; omega
    have hrend : s + r.length - 1 < P.length := by omega
    have hrEq' : r = (P.drop s).take (s + r.length - 1 - s + 1) := by
      simpa [show s + r.length - 1 - s + 1 = r.length by omega] using hrEq
    have hqsub : ∀ z ∈ q, z ∈ r := fun z hz => by
      obtain ⟨l, rr, hlr⟩ := hqr; rw [← hlr]; simp [hz]
    have hp0r := hqsub _
      ((mem_slice_iff P (Nat.zero_le i) hi).mpr ⟨0, h0lt, le_rfl, Nat.zero_le i, rfl⟩)
    have hs0 : s = 0 := by
      rw [hrEq'] at hp0r
      obtain ⟨t, ht, hst, -, heq⟩ := (mem_slice_iff P (by omega) hrend).mp hp0r
      have := (List.Nodup.getElem_inj_iff hP.nodup).mp heq; omega
    subst hs0
    have hrend0 : r.length - 1 < P.length := by simpa using hrend
    have hrEq0 : r = (P.drop 0).take (r.length - 1 - 0 + 1) := by
      rw [show r.length - 1 - 0 + 1 = r.length by omega]; simpa using hrEq
    have hpir := hqsub _
      ((mem_slice_iff P (Nat.zero_le i) hi).mpr ⟨i, hi, Nat.zero_le i, le_rfl, rfl⟩)
    have hirlen : i < r.length := by
      rw [hrEq0] at hpir
      obtain ⟨t, ht, -, htr, heq⟩ := (mem_slice_iff P (by omega) hrend0).mp hpir
      have := (List.Nodup.getElem_inj_iff hP.nodup).mp heq; omega
    have hrle : r.length ≤ i + 1 := by
      by_contra h
      have hmemint : P[i]'hi ∈ interior r := by
        rw [hrEq0]
        exact (mem_interior_slice_iff hP (show 0 < r.length - 1 by omega) hrend0).mpr
          ⟨i, hi, by omega, by omega, rfl⟩
      exact hrint _ hmemint hYi
    have hrlen : r.length = i + 1 := by omega
    rw [hrEq, hrlen]; rfl
  obtain ⟨t, ht, ht1, htY⟩ := hYex
  have htwo : 2 ≤ {w : V | w ∈ P ∧ VertexComplete G w Y}.ncard :=
    (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨p₁, ⟨mem_of_head?_eq_some hhead, hp₁Y⟩, P[t]'ht,
      ⟨List.getElem_mem ht, htY⟩, fun h => path_ne_of_ne_index hP ht h0lt (by omega) (hp0 ▸ h.symm)⟩
  have hpar := ((completeEdge_parity_of_only_ends_complete G hG X Y hXY hXanti hYanti hcompl
      P p₁ pₙ hP houtU (by omega) hhead hlast hXuniq).2 htwo).1 q p₁ (P[i]'hi)
      hqinf hqfrom hqint hmax (by rw [pathLength.eq_1, hqLen]; omega)
  have hendempty : {w : V | (w = p₁ ∨ w = P[i]'hi) ∧
      (w = p₁ ∨ w = pₙ) ∧ ¬ VertexComplete G w Y} = ∅ := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, -, hw⟩
    · exact hw hp₁Y
    · exact hw hYi
  rw [hendempty, Set.ncard_empty, Nat.zero_mod, pathLength.eq_1, hqLen] at hpar
  exact Nat.even_iff.mpr (by omega)

/-- A non-`Y`-complete vertex `v` off `P` cannot have neighbours both at or before `i` and at or
after `j` while missing all vertices strictly between `i` and `j`. -/
private theorem crossing_hole_absurd [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvP : v ∉ P) (hvnotY : v ∉ Y) (hvY : ¬ VertexComplete G v Y)
    (i j : ℕ)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j)
    (hnoMid : ∀ (t : ℕ) (ht : t < P.length), i < t → t < j → ¬ G.Adj v (P[t]'ht))
    (hleft : ∃ (t : ℕ) (ht : t < P.length), t ≤ i ∧ G.Adj v (P[t]'ht))
    (hright : ∃ (t : ℕ) (ht : t < P.length), j ≤ t ∧ G.Adj v (P[t]'ht)) : False := by
  classical
  obtain ⟨hP, -, -, houtU, -, -, -, hP1Y, -⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨-, -, -, -, hYanti, -⟩ := hopt.1.1
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hgap : 3 ≤ j - i :=
    three_le_sub_of_complete_window G hG X Y P p₁ pₙ hopt hhead hlast i j hminmax
  let L : Finset ℕ := (Finset.range (i + 1)).filter
    (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht))
  have hLne : L.Nonempty := by
    obtain ⟨t, ht, hti, hadj⟩ := hleft
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨ht, hadj⟩⟩⟩
  let l := L.max' hLne
  obtain ⟨hrangeL, hllen⟩ := Finset.mem_filter.mp (L.max'_mem hLne)
  have hli : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrangeL)
  let R : Finset ℕ := (Finset.range P.length).filter
    (fun t => j ≤ t ∧ ∃ ht : t < P.length, G.Adj v (P[t]'ht))
  have hRne : R.Nonempty := by
    obtain ⟨t, ht, hjt, hadj⟩ := hright
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hjt, ⟨ht, hadj⟩⟩⟩
  let r := R.min' hRne
  obtain ⟨hrange, hjr, hrEx⟩ := Finset.mem_filter.mp (R.min'_mem hRne)
  have hrlt : r < P.length := Finset.mem_range.mp hrange
  have hbetween : ∀ (t : ℕ) (ht : t < P.length), l < t → t < r → ¬ G.Adj v (P[t]'ht) := by
    intro t ht hlt htr hadj
    by_cases hti : t ≤ i
    · exact not_le_of_gt hlt (Finset.le_max' L t
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨ht, hadj⟩⟩))
    by_cases htj : t < j
    · exact hnoMid t ht (by omega) htj hadj
    · exact not_le_of_gt htr (Finset.min'_le R t
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by omega, ⟨ht, hadj⟩⟩))
  let C : List V := v :: (P.drop l).take (r - l + 1)
  have hC : IsHoleList G C := hole_from_two_neighbours G P hP v hvP l r (by omega) hrlt
    hllen.choose_spec (by simpa only using hrEx.choose_spec) hbetween
  have hCY : ∀ w ∈ C, w ∉ Y := fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hvnotY
    · exact fun hwY => houtU w (List.mem_of_mem_drop (List.mem_of_mem_take hw)) (Or.inr hwY)
  have hyeq : yEdges G Y C = yEdges G Y P := by
    ext e
    constructor
    · rintro ⟨u, hu, w, hw, rfl, huw, huY, hwY⟩
      exact ⟨u, (List.mem_cons.mp hu).elim (fun h => absurd (h ▸ huY) hvY)
          (fun h => List.mem_of_mem_drop (List.mem_of_mem_take h)),
        w, (List.mem_cons.mp hw).elim (fun h => absurd (h ▸ hwY) hvY)
          (fun h => List.mem_of_mem_drop (List.mem_of_mem_take h)), rfl, huw, huY, hwY⟩
    · rintro ⟨u, hu, w, hw, rfl, huw, huY, hwY⟩
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hw
      have habidx := (hP.adj_iff ha hb).mp huw
      have ha1 : 1 ≤ a := by
        by_contra h
        have ha0 : a = 0 := by omega
        subst ha0
        have hb1 : b = 1 := by rcases habidx with h | h <;> omega
        subst hb1; exact hP1Y hb hwY
      have hb1 : 1 ≤ b := by
        by_contra h
        have hb0 : b = 0 := by omega
        subst hb0
        have ha1' : a = 1 := by rcases habidx with h | h <;> omega
        subst ha1'; exact hP1Y ha huY
      have haij := hminmax a ha ha1 huY
      have hbij := hminmax b hb hb1 hwY
      exact ⟨_, List.mem_cons_of_mem _
          ((mem_slice_iff P (by omega) hrlt).mpr ⟨a, ha, by omega, by omega, rfl⟩),
        _, List.mem_cons_of_mem _
          ((mem_slice_iff P (by omega) hrlt).mpr ⟨b, hb, by omega, by omega, rfl⟩),
        rfl, huw, huY, hwY⟩
  have hoddE := odd_completeEdges_of_pseudowheel G hG X Y P hopt.1
  exact false_of_odd_three_le_yEdges_ncard hBerge hYanti hC hCY
    (by rw [hyeq]; exact hoddE.1.1) (by rw [hyeq]; exact hoddE.1.2)

/-- When the last neighbour `P[k]` of `v` on `P` satisfies `1 ≤ k ≤ i` and `v` is `X`-complete,
the path `v :: P[k..n]` has even length `P.length - k`. -/
private theorem suffix_path_even_of_left_only [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {X Y : Set V} {P : List V} {p₁ pₙ v : V}
    (hXanti : AnticonnectedSet G X) (hP : IsPathList G P) (hlen7 : 7 ≤ P.length)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (houtU : ∀ w ∈ P, w ∉ X ∪ Y) (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvX : VertexComplete G v X)
    {i j k : ℕ} (hj : j < P.length) (hgap : 3 ≤ j - i) (hklt : k < P.length)
    (hkpos : 1 ≤ k) (hki : k ≤ i) (hkadj : G.Adj v (P[k]'hklt))
    (hkmax : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ k) :
    Even (P.length - k) := by
  have hnlt : P.length - 1 < P.length := by omega
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast (by omega)
  let S : List V := (P.drop k).take (P.length - 1 - k + 1)
  have hSfrom : IsPathFrom G S (P[k]'hklt) pₙ := hpn ▸ isPathFrom_slice hP (by omega) hnlt
  have hSmem : ∀ w : V, w ∈ S ↔ ∃ (t : ℕ) (ht : t < P.length),
      k ≤ t ∧ t ≤ P.length - 1 ∧ P[t]'ht = w := fun _ => mem_slice_iff P (by omega) hnlt
  have hvS : v ∉ S := fun hv => by
    obtain ⟨t, ht, -, -, heq⟩ := (hSmem v).mp hv; exact hvP (heq ▸ List.getElem_mem ht)
  have hother : ∀ w ∈ S, w ≠ P[k]'hklt → ¬ G.Adj v w := fun w hw hwne hadj => by
    obtain ⟨t, ht, hkt, -, rfl⟩ := (hSmem w).mp hw
    have := hkmax t ht hadj
    exact hwne (by congr 1; omega)
  let Rpath : List V := v :: S
  have hRfrom : IsPathFrom G Rpath v pₙ := isPathFrom_cons hSfrom hkadj hvS hother
  have hSlen : S.length = P.length - k := by rw [length_slice P (by omega) hnlt]; omega
  have hRlen : pathLength Rpath = P.length - k := by rw [pathLength.eq_1]; simp [Rpath, hSlen]
  have hXR : X ⊆ {w : V | w ∈ Rpath}ᶜ := fun x hxX hxR => by
    rcases List.mem_cons.mp hxR with rfl | hxS
    · exact hvXY (Or.inl hxX)
    · obtain ⟨t, ht, -, -, rfl⟩ := (hSmem x).mp hxS
      exact houtU _ (List.getElem_mem ht) (Or.inl hxX)
  have hpnX : VertexComplete G pₙ X := (hXuniq pₙ (mem_of_getLast?_eq_some hlast)).mpr (Or.inr rfl)
  have hRX : ∀ w ∈ Rpath, VertexComplete G w X ↔ (w = v ∨ w = pₙ) := fun w hw => by
    refine ⟨fun hwX => ?_, by rintro (rfl | rfl); exacts [hvX, hpnX]⟩
    rcases List.mem_cons.mp hw with rfl | hwS
    · exact Or.inl rfl
    · obtain ⟨t, ht, hkt, -, rfl⟩ := (hSmem w).mp hwS
      rcases (hXuniq _ (List.getElem_mem ht)).mp hwX with ht0 | htn
      · have hp0 : P[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
        rw [← hp0] at ht0
        have := (List.Nodup.getElem_inj_iff hP.nodup).mp ht0; omega
      · exact Or.inr htn
  have hRendsNotAdj : ¬ G.Adj v pₙ := by
    have hna := path_ends_not_adj hRfrom.1 (by rw [pathLength.eq_1] at hRlen; omega)
    have hpos : 0 < Rpath.length := path_length_pos hRfrom.1
    rwa [getElem_zero_of_head? hRfrom.2.1 hpos, getElem_last_of_getLast? hRfrom.2.2 hpos] at hna
  rw [← hRlen]
  by_contra hnot
  rcases complete_edge_or_short_of_odd_path G hF5 Rpath v pₙ hRfrom (Nat.not_even_iff_odd.mp hnot)
      X hXR hXanti hvX hpnX with ⟨u, hu, w, hw, huw, huX, hwX⟩ | hshort
  · rcases (hRX u hu).mp huX with rfl | rfl <;> rcases (hRX w hw).mp hwX with rfl | rfl
    · exact G.irrefl huw
    · exact hRendsNotAdj huw
    · exact hRendsNotAdj huw.symm
    · exact G.irrefl huw
  · omega

/-- An `X`-complete vertex `v` off `P` (not adjacent to `p₁`) cannot have all its neighbours on `P`
at positions `≤ i`. -/
private theorem left_only_xcomplete_absurd [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (X Y : Set V) (P : List V) (p₁ pₙ v : V)
    (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : VertexComplete G v X) (hv0 : ¬ G.Adj v p₁)
    (i j : ℕ) (hi : i < P.length) (hj : j < P.length) (h1i : 1 ≤ i)
    (hYi : VertexComplete G (P[i]'hi) Y)
    (hYj : VertexComplete G (P[j]'hj) Y)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j)
    (hnbr : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ i)
    (hex : ∃ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht)) : False := by
  classical
  obtain ⟨hP, hlen7, hevenP, houtU, hXuniq, -, -, -, -⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, -, -, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have hgap : 3 ≤ j - i :=
    three_le_sub_of_complete_window G hG X Y P p₁ pₙ hopt hhead hlast i j hminmax
  have hiEven : Even i :=
    even_first_complete_index G hG X Y P p₁ pₙ hopt hhead hlast i hi h1i hYi
      (fun t ht ht1 htY => (hminmax t ht ht1 htY).1)
  let N : Finset ℕ := (Finset.range P.length).filter
    (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht))
  have hNne : N.Nonempty := by
    obtain ⟨t, ht, hadj⟩ := hex
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ⟨ht, hadj⟩⟩⟩
  let k := N.max' hNne
  obtain ⟨hkrange, hkEx⟩ := Finset.mem_filter.mp (N.max'_mem hNne)
  have hklt : k < P.length := Finset.mem_range.mp hkrange
  have hkadj : G.Adj v (P[k]'hklt) := by simpa only using hkEx.choose_spec
  have hkmax : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ k := fun t ht hadj =>
    Finset.le_max' N t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ⟨ht, hadj⟩⟩)
  have hki : k ≤ i := hnbr k hklt hkadj
  have hkpos : 1 ≤ k := by
    by_contra h
    have hp0 : P[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
    exact hv0 (hp0 ▸ by simpa [show k = 0 by omega] using hkadj)
  have hnlt : P.length - 1 < P.length := by omega
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast (by omega)
  have hpnX : VertexComplete G pₙ X := (hXuniq pₙ (mem_of_getLast?_eq_some hlast)).mpr (Or.inr rfl)
  have hReven : Even (P.length - k) := suffix_path_even_of_left_only hF5 hXanti hP hlen7 hhead
    hlast houtU hXuniq hvXY hvP hvX hj hgap hklt hkpos hki hkadj hkmax
  let Tbase : List V := (P.drop k).take (i - k + 1)
  have hTmem : ∀ w : V, w ∈ Tbase ↔ ∃ (t : ℕ) (ht : t < P.length),
      k ≤ t ∧ t ≤ i ∧ P[t]'ht = w := fun _ => mem_slice_iff P hki hi
  let T : List V := v :: Tbase
  have hTfrom : IsPathFrom G T v (P[i]'hi) :=
    isPathFrom_cons (isPathFrom_slice_le hP hki hi) hkadj
      (fun hv => by
        obtain ⟨t, ht, -, -, heq⟩ := (hTmem v).mp hv
        exact hvP (heq ▸ List.getElem_mem ht))
      (fun w hw hwne hadj => by
        obtain ⟨t, ht, hkt, -, rfl⟩ := (hTmem w).mp hw
        have := hkmax t ht hadj; exact hwne (by congr 1; omega))
  have hTbaseLen : Tbase.length = i - k + 1 := length_slice P hki hi
  have hTlen : pathLength T = i - k + 1 := by rw [pathLength.eq_1]; simp [T, hTbaseLen]
  have hTeven : Even (pathLength T) := by
    rw [Nat.even_iff] at hevenP hReven hiEven ⊢; rw [pathLength.eq_1] at hevenP; rw [hTlen]; omega
  have hTX : ∀ w ∈ T, VertexComplete G w X ↔ w = v := fun w hw => by
    refine ⟨fun hwX => ?_, by rintro rfl; exact hvX⟩
    rcases List.mem_cons.mp hw with rfl | hwB
    · rfl
    · obtain ⟨t, ht, hkt, hti, rfl⟩ := (hTmem w).mp hwB
      rcases (hXuniq _ (List.getElem_mem ht)).mp hwX with ht0 | htn
      · have hp0 : P[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
        rw [← hp0] at ht0; have := (List.Nodup.getElem_inj_iff hP.nodup).mp ht0; omega
      · rw [← hpn] at htn; have := (List.Nodup.getElem_inj_iff hP.nodup).mp htn; omega
  have hTY : ∀ w ∈ T, VertexComplete G w Y ↔ w = P[i]'hi := fun w hw => by
    refine ⟨fun hwY => ?_, by rintro rfl; exact hYi⟩
    rcases List.mem_cons.mp hw with rfl | hwB
    · exact absurd hwY hvY
    · obtain ⟨t, ht, hkt, hti, rfl⟩ := (hTmem w).mp hwB
      have := (hminmax t ht (by omega) hwY).1; congr 1; omega
  obtain ⟨hT2, c, hTshape, AQ, AR, ⟨hAQ, hAQint⟩, ⟨hAR, hARint⟩, hxor⟩ :=
    length_two_and_antipaths_of_even_path G hF5 X Y hXY hXanti hYanti hcompl T v (P[i]'hi)
      hTfrom.1 hTeven (by rw [hTlen]; omega) hTfrom.2.1 hTfrom.2.2 hTX hTY
  have hik : i = k + 1 := by rw [hTlen] at hT2; omega
  have hc : c = P[k]'hklt := by
    have hT1 : 1 < T.length := by rw [pathLength.eq_1] at hT2; omega
    have hbase0 := getElem_zero_of_head? (isPathFrom_slice_le hP hki hi).2.1
      (by rw [hTbaseLen]; omega)
    have hshape1 : T[1]'hT1 = c := by simp [hTshape]
    rw [← hshape1]; exact hbase0
  have hAReven : Even (pathLength AR) := even_pathLength_of_witness hBerge hkadj hYj
    (fun hadj => by have := hnbr j hj hadj.symm; omega)
    (path_not_adj_of_gap hP hj hklt (by omega) (by omega))
    (fun heq => hvP (heq ▸ List.getElem_mem hj)) (path_ne_of_ne_index hP hj hklt (by omega))
    (hc ▸ hAR) hARint
  have hAQeven : Even (pathLength AQ) := even_pathLength_of_witness hBerge
    ((hP.adj_iff hklt hi).mpr (Or.inl hik.symm)) hpnX
    (by rw [← hpn]; exact path_not_adj_of_gap hP hnlt hklt (by omega) (by omega))
    (by rw [← hpn]; exact path_not_adj_of_gap hP hnlt hi (by omega) (by omega))
    (by rw [← hpn]; exact path_ne_of_ne_index hP hnlt hklt (by omega))
    (by rw [← hpn]; exact path_ne_of_ne_index hP hnlt hi (by omega))
    (hc ▸ hAQ) hAQint
  exact hxor.elim (fun ⟨h, _⟩ => Nat.not_even_iff_odd.mpr h hAQeven)
    (fun ⟨h, _⟩ => Nat.not_even_iff_odd.mpr h hAReven)

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `v` be a vertex outside `X ∪ Y` and `P` that is not `Y`-complete. Let `i` and `j` be the
first and last positions after `p₁` with a `Y`-complete vertex. Then `v` has a covering subpath, or
there is a path from `v` to a vertex `q` whose only `Y`-complete vertex is `q`, with all other
vertices strictly between positions `i` and `j`. -/
theorem vertexHasCoveringSubpath_or_exists_path [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y :
    Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (i j : ℕ) (hi : i < P.length) (hj : j < P.length) (h1i : 1 ≤ i)
    (hYi : VertexComplete G (P[i]'hi) Y)
    (hYj : VertexComplete G (P[j]'hj) Y)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j) :
    VertexHasCoveringSubpath G X Y P p₁ pₙ v ∨
      ∃ (Q : List V) (q : V), IsPathFrom G Q v q ∧
        (∀ w ∈ Q, VertexComplete G w Y ↔ w = q) ∧
        (∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length),
          i < t ∧ t < j ∧ (P[t]'ht) = w) := by
  classical
  obtain ⟨hP, -, -, -, -, -, -, -, -⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨s, hs, his, hsj, hsY⟩ :=
    exists_y_internal G hG X Y P p₁ pₙ hopt hhead hlast i j hminmax
  by_cases hmid : ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ G.Adj v (P[t]'ht)
  · obtain ⟨t, ht, hit, htj, hadj⟩ := hmid
    exact Or.inr (exists_path_to_complete_of_neighbour G Y P hP v hvP hvY i j t s ht hs hit htj
      his hsj hadj hsY)
  · have hnoMid : ∀ (t : ℕ) (ht : t < P.length), i < t → t < j → ¬ G.Adj v (P[t]'ht) :=
      fun t ht hit htj hadj => hmid ⟨t, ht, hit, htj, hadj⟩
    by_cases hleft : ∃ (t : ℕ) (ht : t < P.length), t ≤ i ∧ G.Adj v (P[t]'ht)
    · by_cases hright : ∃ (t : ℕ) (ht : t < P.length), j ≤ t ∧ G.Adj v (P[t]'ht)
      · exact (crossing_hole_absurd G hG X Y P p₁ pₙ v hopt hhead hlast hvP
          (fun hv => hvXY (Or.inr hv)) hvY i j hminmax hnoMid hleft hright).elim
      · have hnbr : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ i := fun t ht hadj => by
          by_contra hti
          by_cases htj : t < j
          · exact hnoMid t ht (by omega) htj hadj
          · exact hright ⟨t, ht, by omega, hadj⟩
        by_cases hvX : VertexComplete G v X
        · by_cases hv0 : G.Adj v p₁
          · exact Or.inl (vertexHasCoveringSubpath_of_adj_first G hG X Y P p₁ pₙ hopt hhead hlast
              v hvXY hvP hvY hv0 hvX)
          · exact (left_only_xcomplete_absurd G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP
              hvY hvX hv0 i j hi hj h1i hYi hYj hminmax hnbr
              (by obtain ⟨t, ht, -, hadj⟩ := hleft; exact ⟨t, ht, hadj⟩)).elim
        · exact Or.inl (window_le G X Y P hP p₁ pₙ hhead hlast v hvX i hi hnbr
            (fun t ht ht1 hti htY => not_lt_of_ge (hminmax t ht ht1 htY).1 hti))
    · exact Or.inl (window_after G X Y P hP p₁ pₙ hhead hlast v j hj
        (fun t ht hadj => by
          by_contra htj
          by_cases hti : t ≤ i
          · exact hleft ⟨t, ht, hti, hadj⟩
          · exact hnoMid t ht (by omega) (by omega) hadj)
        (fun t ht hjt htY => by have := (hminmax t ht (by omega) htY).2; omega))

end PaperLib.PerfectGraph
end
