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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleThroughGap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.AntipathAcrossPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.EdgeParity.OnlyEndsComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Segment
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Complete edges of a pseudowheel

A pseudowheel `(X, Y, P)` consists of disjoint nonempty anticonnected sets `X` and `Y` complete to
each other and a path `P = p₁-⋯-pₙ` off `X ∪ Y` with `n ≥ 5`. The only `X`-complete vertices of `P`
are `p₁` and `pₙ`. Also `p₁` and some other vertex of `P` are `Y`-complete, while `p₂` and `pₙ` are
not. This file proves that `P` has an odd number of at least three `Y`-complete edges and length at
least six.

## Main results

* `odd_completeEdges_of_pseudowheel`: the edge count and the length

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Helper lemmas -/

/-- Rewriting the *index* of a `getElem` is a motive error; this is the usable form. -/
private theorem gidx {W : Type*} (q : List W) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h; rfl

/-- Two adjacent vertices of an induced path occupy consecutive positions. -/
private theorem edge_index {W : Type*} {G : SimpleGraph W} {P : List W} (hP : IsPathList G P)
    {u v : W} (hu : u ∈ P) (hv : v ∈ P) (hadj : G.Adj u v) :
    ∃ (k : ℕ) (hk : k + 1 < P.length),
      (P[k]'(by omega) = u ∧ P[k + 1]'hk = v) ∨ (P[k]'(by omega) = v ∧ P[k + 1]'hk = u) := by
  obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hu
  obtain ⟨j', hj', hjv⟩ := List.getElem_of_mem hv
  have h : j + 1 = j' ∨ j' + 1 = j :=
    (hP.adj_iff hj hj').mp (by rw [hju, hjv]; exact hadj)
  rcases h with h | h
  · refine ⟨j, by omega, Or.inl ⟨hju, ?_⟩⟩
    rw [gidx P h (by omega) hj']
    exact hjv
  · refine ⟨j', by omega, Or.inr ⟨hjv, ?_⟩⟩
    rw [gidx P h (by omega) hj]
    exact hju

variable {V : Type*}

/-- For an internal edge `P[i] P[i + 1]` of a pseudowheel path in `F₇`, there is a vertex `x ∈ X`
adjacent to neither `P[i]` nor `P[i + 1]`. -/
private theorem exists_common_nonneighbour_in_X [Finite V] {G : SimpleGraph V} (hF6 : InF6 G)
    {X : Set V} {P : List V} {p₁ pₙ : V} (hP : IsPathList G P) (hPlen : 5 ≤ P.length)
    (hp₁eq : P[0]'(by omega) = p₁) (hpₙeq : P[P.length - 1]'(by omega) = pₙ)
    (hXanti : AnticonnectedSet G X) (hPX : ∀ w ∈ P, w ∉ X)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    {i : ℕ} (hi : i + 1 < P.length) (hi2 : 2 ≤ i) (hi3 : i + 3 ≤ P.length) :
    ∃ x ∈ X, ¬ G.Adj x (P[i]'(by omega)) ∧ ¬ G.Adj x (P[i + 1]'hi) := by
  have hnd : P.Nodup := hP.nodup
  have hp₁mem : p₁ ∈ P := hp₁eq ▸ List.getElem_mem _
  have hpₙmem : pₙ ∈ P := hpₙeq ▸ List.getElem_mem _
  have hnotX : ∀ (k : ℕ) (hk : k < P.length), 1 ≤ k → k + 2 ≤ P.length →
      ∃ z ∈ X, ¬ G.Adj (P[k]'hk) z := fun k hk h1 h2 => by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    rcases (hXuniq _ (List.getElem_mem hk)).mp (fun z hz => hcon z hz) with h | h
    · rw [← hp₁eq] at h; have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    · rw [← hpₙeq] at h; have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  obtain ⟨q, hq, hqint⟩ := exists_antipath_interior_in hXanti
    (hPX _ (List.getElem_mem (by omega))) (hPX _ (List.getElem_mem hi))
    (hnotX i (by omega) (by omega) (by omega)) (hnotX (i + 1) hi (by omega) (by omega))
  have hq1 : 0 < q.length := path_length_pos hq.1
  have hqlen3 : 3 ≤ q.length := by
    rcases (by omega : q.length = 1 ∨ q.length = 2 ∨ 3 ≤ q.length) with h | h | h
    · exfalso
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp h
      rw [hw] at hq
      have e1 : P[i]'(by omega) = w := (by simpa using hq.2.1 : w = P[i]'(by omega)).symm
      have e2 : P[i + 1]'hi = w := (by simpa using hq.2.2 : w = P[i + 1]'hi).symm
      exact path_ne_of_ne_index hP (by omega) hi (by omega) (e1.trans e2.symm)
    · exfalso
      have hadj : Gᶜ.Adj (q[0]'(by omega)) (q[1]'(by omega)) := path_adj_succ hq.1 (by omega)
      have e1 : q[0]'(by omega) = P[i]'(by omega) := getElem_zero_of_head? hq.2.1 hq1
      have e2 : q[1]'(by omega) = P[i + 1]'hi := by
        simpa only [h] using getElem_last_of_getLast? hq.2.2 hq1
      rw [e1, e2] at hadj
      exact hadj.2 (path_adj_succ hP hi)
    · exact h
  have hq3 : q.length = 3 := by
    by_contra hcon
    have hgap := even_and_eq_four_of_antipath_across_path G hF6 P P.length hP rfl
      (i + 1) (by omega) (by omega) q (q.length - 2) (by omega) (by omega)
      (by
        have e1 : P[i + 1 - 1]'(by omega) = P[i]'(by omega) :=
          gidx P (by omega) (by omega) (by omega)
        rw [e1]; exact hq)
      (fun z hz => ⟨by rw [hp₁eq]; exact (hXuniq p₁ hp₁mem).mpr (Or.inl rfl) z (hqint z hz),
        by rw [hpₙeq]; exact (hXuniq pₙ hpₙmem).mpr (Or.inr rfl) z (hqint z hz)⟩)
    omega
  obtain ⟨u₀, x, v₀, hqeq⟩ := length_eq_three hq3
  have hxint : x ∈ interior q := by rw [hqeq]; simp [interior]
  have hq0 : q[0]'(by omega) = P[i]'(by omega) := getElem_zero_of_head? hq.2.1 hq1
  have hq1x : q[1]'(by omega) = x := by
    have h1 : q[1]? = some x := by rw [hqeq]; rfl
    rw [List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some_injective _ h1
  have hq2 : q[2]'(by omega) = P[i + 1]'hi := by
    simpa only [hq3] using getElem_last_of_getLast? hq.2.2 hq1
  have hadj01 := path_adj_succ hq.1 (show 0 + 1 < q.length by omega)
  have hadj12 := path_adj_succ hq.1 (show 1 + 1 < q.length by omega)
  rw [hq0, hq1x] at hadj01
  rw [hq1x, hq2] at hadj12
  exact ⟨x, hqint x hxint, fun h => hadj01.2 h.symm, hadj12.2⟩

/-- On the gap hole `C = x :: (P.drop a).take (b - a + 1)`, if `P[i] P[i + 1]` is the unique
`Y`-complete edge on `P`, then `C` carries a second `Y`-complete edge disjoint from
`{P[i], P[i + 1]}`. -/
private theorem exists_disjoint_complete_edge_on_gap_hole [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {Y : Set V} {P : List V} {x : V} {a b i : ℕ}
    (hP : IsPathList G P) (hYanti : AnticonnectedSet G Y)
    (hi : i + 1 < P.length) (ha : a < i) (hbgap : i + 1 < b) (hblen : b < P.length)
    (hxP : x ∉ P) (hxY : VertexComplete G x Y)
    (hPiY : VertexComplete G (P[i]'(by omega)) Y) (hPi1Y : VertexComplete G (P[i + 1]'hi) Y)
    (hnone : ∀ (k : ℕ) (hk : k < P.length), a < k → k < b → ¬ G.Adj x (P[k]'hk))
    (hC : IsHoleList G (x :: (P.drop a).take (b - a + 1)))
    (hCnotY : ∀ w ∈ x :: (P.drop a).take (b - a + 1), w ∉ Y)
    (huniq : ∀ (k : ℕ) (hk : k + 1 < P.length),
      VertexComplete G (P[k]'(by omega)) Y → VertexComplete G (P[k + 1]'hk) Y → k = i) :
    ∃ u' ∈ x :: (P.drop a).take (b - a + 1), ∃ v' ∈ x :: (P.drop a).take (b - a + 1),
      EdgeComplete G Y u' v' ∧
      u' ≠ P[i]'(by omega) ∧ u' ≠ P[i + 1]'hi ∧
      v' ≠ P[i]'(by omega) ∧ v' ≠ P[i + 1]'hi := by
  classical
  let C := x :: (P.drop a).take (b - a + 1)
  have hCmem : ∀ y : V, y ∈ C ↔
      (y = x ∨ ∃ (k : ℕ) (hk : k < P.length), a ≤ k ∧ k ≤ b ∧ P[k]'hk = y) := fun y => by
    rw [List.mem_cons, mem_slice_iff P (by omega) hblen]
  have hxne : ∀ (k : ℕ) (hk : k < P.length), x ≠ P[k]'hk := fun k hk h =>
    hxP (h ▸ List.getElem_mem hk)
  have hCmemPi : P[i]'(by omega) ∈ C :=
    (hCmem _).mpr (Or.inr ⟨i, by omega, by omega, by omega, rfl⟩)
  have hCmemPi1 : P[i + 1]'hi ∈ C := (hCmem _).mpr (Or.inr ⟨i + 1, hi, by omega, by omega, rfl⟩)
  have hCmemx : x ∈ C := List.mem_cons_self
  have hPiPi1 : P[i]'(by omega) ≠ P[i + 1]'hi := path_ne_of_ne_index hP (by omega) hi (by omega)
  have hparity := (completeEdge_parity G hBerge Y hYanti C hCnotY).2 hC
  have hnotpair : ¬ ∃ c d : V, {w : V | w ∈ C ∧ VertexComplete G w Y} = {c, d} ∧
      c ≠ d ∧ G.Adj c d := by
    rintro ⟨c, d, hset, -, -⟩
    have m1 : x ∈ ({c, d} : Set V) := by rw [← hset]; exact ⟨hCmemx, hxY⟩
    have m2 : P[i]'(by omega) ∈ ({c, d} : Set V) := by rw [← hset]; exact ⟨hCmemPi, hPiY⟩
    have m3 : P[i + 1]'hi ∈ ({c, d} : Set V) := by rw [← hset]; exact ⟨hCmemPi1, hPi1Y⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m1 m2 m3
    rcases m1 with rfl | rfl <;> rcases m2 with h2 | h2 <;> rcases m3 with h3 | h3
    all_goals first
      | exact hxne i (by omega) h2.symm
      | exact hxne (i + 1) hi h3.symm
      | exact hPiPi1 (h2.trans h3.symm)
  obtain ⟨n2, hn2⟩ := hparity.resolve_right hnotpair
  let CE : Set (Sym2 V) := {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ C, e = s(u, v) ∧ EdgeComplete G Y u v}
  have hCEeven : CE.ncard = n2 + n2 := hn2
  have hmemedge : s(P[i]'(by omega), P[i + 1]'hi) ∈ CE :=
    ⟨_, hCmemPi, _, hCmemPi1, rfl, path_adj_succ hP hi, hPiY, hPi1Y⟩
  have hposC : 0 < CE.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmemedge⟩
  obtain ⟨e₁, he₁, e₂, he₂, hne₁₂⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < CE.ncard)
  obtain ⟨e', he', hne'⟩ : ∃ e ∈ CE, e ≠ s(P[i]'(by omega), P[i + 1]'hi) :=
    if h : e₁ = s(P[i]'(by omega), P[i + 1]'hi) then
      ⟨e₂, he₂, fun hc => hne₁₂ (h.trans hc.symm)⟩
    else ⟨e₁, he₁, h⟩
  obtain ⟨u', hu'C, v', hv'C, rfl, hadj', hu'Y, hv'Y⟩ := he'
  have honP : ∀ w ∈ C, w ≠ x → ∃ (k : ℕ) (hk : k < P.length), a ≤ k ∧ k ≤ b ∧ P[k]'hk = w :=
    fun w hw hwx => ((hCmem w).mp hw).resolve_left hwx
  refine ⟨u', hu'C, v', hv'C, ⟨hadj', hu'Y, hv'Y⟩, ?_⟩
  by_cases hux : u' = x
  · subst hux
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := honP v' hv'C (fun h => hadj'.ne h.symm)
    have hkab : k = a ∨ k = b := by
      by_contra hcon; exact hnone k hk (by omega) (by omega) hadj'
    exact ⟨hxne i (by omega), hxne (i + 1) hi,
      path_ne_of_ne_index hP hk (by omega) (by omega), path_ne_of_ne_index hP hk hi (by omega)⟩
  · by_cases hvx : v' = x
    · subst hvx
      obtain ⟨k, hk, hk1, hk2, rfl⟩ := honP u' hu'C hux
      have hkab : k = a ∨ k = b := by
        by_contra hcon; exact hnone k hk (by omega) (by omega) hadj'.symm
      exact ⟨path_ne_of_ne_index hP hk (by omega) (by omega),
        path_ne_of_ne_index hP hk hi (by omega), hxne i (by omega), hxne (i + 1) hi⟩
    · exfalso
      obtain ⟨k, hk, -, -, rfl⟩ := honP u' hu'C hux
      obtain ⟨k', hk', -, -, rfl⟩ := honP v' hv'C hvx
      rcases (hP.adj_iff hk hk').mp hadj' with h | h
      · have hklt : k + 1 < P.length := by omega
        have hki := huniq k hklt hu'Y (by rw [gidx P h hklt hk']; exact hv'Y)
        refine hne' ?_
        rw [gidx P h.symm hk' hklt, gidx P hki hk (by omega),
          gidx P (by omega : k + 1 = i + 1) hklt hi]
      · have hklt : k' + 1 < P.length := by omega
        have hki := huniq k' hklt hv'Y (by rw [gidx P h hklt hk]; exact hu'Y)
        refine hne' ?_
        rw [gidx P h.symm hk hklt, gidx P hki hk' (by omega),
          gidx P (by omega : k' + 1 = i + 1) hklt hi]
        exact Sym2.eq_swap

/-- If `P[i] P[i + 1]` is the unique `Y`-complete edge on `P`, then the gap hole
`x :: (P.drop a).take (b - a + 1)` together with `Y` forms an odd wheel. -/
private theorem isOddWheel_of_unique_complete_edge {G : SimpleGraph V}
    (hBerge : IsBerge G) {Y : Set V} {P : List V} {x u' v' : V} {a b i : ℕ}
    (hP : IsPathList G P) (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hi : i + 1 < P.length) (ha : a < i) (hbgap : i + 1 < b) (hblen : b < P.length)
    (hPiY : VertexComplete G (P[i]'(by omega)) Y) (hPi1Y : VertexComplete G (P[i + 1]'hi) Y)
    (hC : IsHoleList G (x :: (P.drop a).take (b - a + 1)))
    (hCnotY : ∀ w ∈ x :: (P.drop a).take (b - a + 1), w ∉ Y)
    (hu'C : u' ∈ x :: (P.drop a).take (b - a + 1)) (hv'C : v' ∈ x :: (P.drop a).take (b - a + 1))
    (hE' : EdgeComplete G Y u' v')
    (hdisj : u' ≠ P[i]'(by omega) ∧ u' ≠ P[i + 1]'hi ∧
      v' ≠ P[i]'(by omega) ∧ v' ≠ P[i + 1]'hi)
    (huniq : ∀ (k : ℕ) (hk : k + 1 < P.length),
      VertexComplete G (P[k]'(by omega)) Y → VertexComplete G (P[k + 1]'hk) Y → k = i) :
    IsOddWheel G (x :: (P.drop a).take (b - a + 1)) Y := by
  let C := x :: (P.drop a).take (b - a + 1)
  have hSllen : ((P.drop a).take (b - a + 1)).length = b - a + 1 := length_slice P (by omega) hblen
  have hCl : C.length = b - a + 2 := by simp only [C, List.length_cons, hSllen]
  have hCmem : ∀ y : V, y ∈ C ↔
      (y = x ∨ ∃ (k : ℕ) (hk : k < P.length), a ≤ k ∧ k ≤ b ∧ P[k]'hk = y) := fun y => by
    rw [List.mem_cons, mem_slice_iff P (by omega) hblen]
  have hCmemPi : P[i]'(by omega) ∈ C :=
    (hCmem _).mpr (Or.inr ⟨i, by omega, by omega, by omega, rfl⟩)
  have hCmemPi1 : P[i + 1]'hi ∈ C := (hCmem _).mpr (Or.inr ⟨i + 1, hi, by omega, by omega, rfl⟩)
  have hCget : ∀ (k : ℕ) (hk : k < P.length), a ≤ k → k ≤ b →
      C[(k - a) + 1]? = some (P[k]'hk) := fun k hk h1 h2 => by
    rw [List.getElem?_eq_getElem (by rw [hCl]; omega)]
    congr 1
    rw [List.getElem_cons_succ]
    exact getElem_slice' P (by omega) hk (by omega)
  have hwheel : IsWheel G C Y := by
    refine ⟨hC, ?_, hYne, hYanti, hCnotY,
      P[i]'(by omega), P[i + 1]'hi, u', v', hCmemPi, hCmemPi1, hu'C, hv'C,
      ⟨path_adj_succ hP hi, hPiY, hPi1Y⟩, hE',
      fun h => hdisj.1 h.symm, fun h => hdisj.2.2.1 h.symm,
      fun h => hdisj.2.1 h.symm, fun h => hdisj.2.2.2 h.symm⟩
    obtain ⟨m, hm⟩ := hBerge.even_of_isHoleList hC
    rw [holeLength, hCl] at hm ⊢
    omega
  have hcyc : ∀ (k : ℕ) (hk : k < P.length), a ≤ k → k ≤ b →
      (CycVert G Y C ((k - a) + 1) ↔ VertexComplete G (P[k]'hk) Y) := fun k hk h1 h2 => by
    have hmod : ((k - a) + 1) % C.length = (k - a) + 1 := by
      rw [hCl]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨fun ⟨u, hu1, hu2⟩ => by
      rw [hmod, hCget k hk h1 h2] at hu1; rw [Option.some_injective _ hu1]; exact hu2,
      fun h => ⟨P[k]'hk, by rw [hmod]; exact hCget k hk h1 h2, h⟩⟩
  refine ⟨hwheel, (C.rotate ((i - a) + 1)).take 2, ?_, ?_⟩
  · refine isSegment_of_run hC (by omega) (by rw [hCl]; omega) ?_ ?_ ?_
    · intro t ht
      interval_cases t
      · exact (hcyc i (by omega) (by omega) (by omega)).mpr hPiY
      · have he : (i - a) + 1 + 1 = ((i + 1) - a) + 1 := by omega
        rw [he]; exact (hcyc (i + 1) hi (by omega) (by omega)).mpr hPi1Y
    · intro hcv
      have he : (i - a) + 1 + 2 = ((i + 2) - a) + 1 := by omega
      rw [he] at hcv
      have h2 := (hcyc (i + 2) (by omega) (by omega) (by omega)).mp hcv
      have := huniq (i + 1) (by omega) hPi1Y h2
      omega
    · intro hcv
      have hmodeq : ((i - a) + 1 + (C.length - 1)) % C.length = ((i - 1) - a + 1) % C.length := by
        have he : (i - a) + 1 + (C.length - 1) = ((i - 1) - a + 1) + C.length := by rw [hCl]; omega
        rw [he, Nat.add_mod_right]
      have h2 := (hcyc (i - 1) (by omega) (by omega) (by omega)).mp ((cycVert_congr hmodeq).mp hcv)
      have := huniq (i - 1) (by omega) h2
        (by rw [gidx P (by omega : (i - 1) + 1 = i) (by omega) (by omega)]; exact hPiY)
      omega
  · have hlen2 : ((C.rotate ((i - a) + 1)).take 2).length = 2 := by
      rw [List.length_take, List.length_rotate, hCl]; omega
    rw [pathLength, hlen2]
    exact ⟨0, by omega⟩

/-- A pseudowheel `(X, Y, P)` in `F₇` cannot have exactly one `Y`-complete edge on `P`, because a
common nonneighbour in `X` of that edge would yield an odd wheel. -/
private theorem ne_one_yEdges_of_pseudowheel [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} {p₁ pₙ : V}
    (hXY : Disjoint X Y) (hYne : Y.Nonempty) (hXanti : AnticonnectedSet G X)
    (hYanti : AnticonnectedSet G Y) (hcompl : G.IsCompleteBetween X Y)
    (hP : IsPathList G P) (hPlen : 5 ≤ P.length)
    (hp₁eq : P[0]'(by omega) = p₁) (hpₙeq : P[P.length - 1]'(by omega) = pₙ)
    (hPX : ∀ w ∈ P, w ∉ X) (hPY : ∀ w ∈ P, w ∉ Y)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ))
    (hrange : ∀ (k : ℕ) (hk : k + 1 < P.length),
      VertexComplete G (P[k]'(by omega)) Y → VertexComplete G (P[k + 1]'hk) Y →
      2 ≤ k ∧ k + 3 ≤ P.length)
    (hmemYE : ∀ e : Sym2 V,
      e ∈ {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v} ↔
      ∃ (k : ℕ) (hk : k + 1 < P.length), e = s(P[k]'(by omega), P[k + 1]'hk) ∧
        VertexComplete G (P[k]'(by omega)) Y ∧ VertexComplete G (P[k + 1]'hk) Y)
    (heq1 : {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard = 1) :
    False := by
  have ⟨hF6, hnoOW, _⟩ := hG
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hF6
  have hnd : P.Nodup := hP.nodup
  have hp₁mem : p₁ ∈ P := hp₁eq ▸ List.getElem_mem _
  have hpₙmem : pₙ ∈ P := hpₙeq ▸ List.getElem_mem _
  obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp heq1
  obtain ⟨i, hi, -, hPiY, hPi1Y⟩ := (hmemYE e₀).mp (by rw [he₀]; rfl)
  obtain ⟨hi2, hi3⟩ := hrange i hi hPiY hPi1Y
  have huniq : ∀ (k : ℕ) (hk : k + 1 < P.length),
      VertexComplete G (P[k]'(by omega)) Y → VertexComplete G (P[k + 1]'hk) Y → k = i := by
    intro k hk h1 h2
    have hk' : s(P[k]'(by omega), P[k + 1]'hk) ∈
        {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v} :=
      (hmemYE _).mpr ⟨k, hk, rfl, h1, h2⟩
    have hi' : s(P[i]'(by omega), P[i + 1]'hi) ∈
        {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v} :=
      (hmemYE _).mpr ⟨i, hi, rfl, hPiY, hPi1Y⟩
    rw [he₀, Set.mem_singleton_iff] at hk' hi'
    rcases Sym2.eq_iff.mp (hk'.trans hi'.symm) with ⟨q1, -⟩ | ⟨q1, q2⟩
    · exact (List.Nodup.getElem_inj_iff hnd).mp q1
    · have r1 := (List.Nodup.getElem_inj_iff hnd).mp q1
      have r2 := (List.Nodup.getElem_inj_iff hnd).mp q2
      omega
  obtain ⟨x, hxX, hxi, hxi1⟩ :=
    exists_common_nonneighbour_in_X hF6 hP hPlen hp₁eq hpₙeq hXanti hPX hXuniq hi hi2 hi3
  have hxP : x ∉ P := fun h => hPX x h hxX
  have hxp₁ : G.Adj x (P[0]'(by omega)) := by
    rw [hp₁eq]; exact ((hXuniq p₁ hp₁mem).mpr (Or.inl rfl) x hxX).symm
  have hxpₙ : G.Adj x (P[P.length - 1]'(by omega)) := by
    rw [hpₙeq]; exact ((hXuniq pₙ hpₙmem).mpr (Or.inr rfl) x hxX).symm
  obtain ⟨a, b, ha, hbgap, hblen, -, -, hnone, hC, hClen⟩ :=
    exists_hole_through_gap hP hxP hi hxi hxi1 (a₀ := 0) (by omega) hxp₁
      (b₀ := P.length - 1) (by omega) (by omega) hxpₙ
  have hCnotY : ∀ w ∈ x :: (P.drop a).take (b - a + 1), w ∉ Y := fun w hw => by
    rw [List.mem_cons, mem_slice_iff P (by omega) hblen] at hw
    rcases hw with rfl | ⟨k, hk, -, -, rfl⟩
    · exact Set.disjoint_left.mp hXY hxX
    · exact hPY _ (List.getElem_mem hk)
  obtain ⟨u', hu'C, v', hv'C, hE', hdisj⟩ := exists_disjoint_complete_edge_on_gap_hole
    hBerge hP hYanti hi ha hbgap hblen hxP (hcompl hxX) hPiY hPi1Y hnone hC hCnotY huniq
  exact hnoOW ⟨_, Y, isOddWheel_of_unique_complete_edge hBerge hP hYne hYanti hi ha hbgap hblen
    hPiY hPi1Y hC hCnotY hu'C hv'C hE' hdisj huniq⟩

/-- Let `G` be in `F₇` and let `(X, Y, P)` be a pseudowheel. Then `P` has an odd number of
`Y`-complete edges, at least three of them, and `P` has length at least six. This is statement 18.4
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem odd_completeEdges_of_pseudowheel [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V)
    (hpw : IsPseudowheel G X Y P) :
    (Odd {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard ∧
      3 ≤ {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard) ∧
    6 ≤ pathLength P := by
  classical
  obtain ⟨⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩, p₁, p₂, pₙ,
    ⟨hPfrom, hp₂h, hPXY, hPlen⟩, hXuniq, hp₁Y, hother, hp₂Y, hpₙY⟩ := hpw
  have hP : IsPathList G P := hPfrom.1
  have hp₁eq : P[0]'(by omega) = p₁ := getElem_zero_of_head? hPfrom.2.1 (by omega)
  have hpₙeq : P[P.length - 1]'(by omega) = pₙ := getElem_last_of_getLast? hPfrom.2.2 (by omega)
  have hp₂eq : P[1]'(by omega) = p₂ := by
    have h := hp₂h
    rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by rw [List.length_tail]; omega)] at h
    simpa using h
  have hPX : ∀ w ∈ P, w ∉ X := fun w hw => (hPXY w hw).1
  have hPY : ∀ w ∈ P, w ∉ Y := fun w hw => (hPXY w hw).2
  have hp₁mem : p₁ ∈ P := hp₁eq ▸ List.getElem_mem _
  let YE : Set (Sym2 V) := {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v}
  have hmemYE : ∀ e : Sym2 V, e ∈ YE ↔
      ∃ (k : ℕ) (hk : k + 1 < P.length), e = s(P[k]'(by omega), P[k + 1]'hk) ∧
        VertexComplete G (P[k]'(by omega)) Y ∧ VertexComplete G (P[k + 1]'hk) Y := fun e => by
    constructor
    · rintro ⟨u, hu, v, hv, rfl, hadj, huY, hvY⟩
      obtain ⟨k, hk, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := edge_index hP hu hv hadj
      · exact ⟨k, hk, by rw [e1, e2], e1.symm ▸ huY, e2.symm ▸ hvY⟩
      · exact ⟨k, hk, by rw [e1, e2, Sym2.eq_swap], e1.symm ▸ hvY, e2.symm ▸ huY⟩
    · rintro ⟨k, hk, rfl, h1, h2⟩
      exact ⟨_, List.getElem_mem _, _, List.getElem_mem _, rfl, path_adj_succ hP hk, h1, h2⟩
  have hrange : ∀ (k : ℕ) (hk : k + 1 < P.length),
      VertexComplete G (P[k]'(by omega)) Y → VertexComplete G (P[k + 1]'hk) Y →
      2 ≤ k ∧ k + 3 ≤ P.length := fun k hk h1 h2 => by
    refine ⟨?_, ?_⟩
    · by_contra hcon
      interval_cases k
      · exact hp₂Y (hp₂eq ▸ h2)
      · exact hp₂Y (hp₂eq ▸ h1)
    · by_contra hcon
      exact hpₙY
        (by rw [← hpₙeq, ← gidx P (by omega : k + 1 = P.length - 1) hk (by omega)]; exact h2)
  have hpar := completeEdge_parity_of_only_ends_complete G hG X Y hXY hXanti hYanti hcompl
    P p₁ pₙ hP (fun w hw h => h.elim (hPX w hw) (hPY w hw)) hPlen hPfrom.2.1 hPfrom.2.2 hXuniq
  have h2vert : 2 ≤ {w : V | w ∈ P ∧ VertexComplete G w Y}.ncard := by
    obtain ⟨v, hvP, hvne, hvY⟩ := hother
    exact (Set.one_lt_ncard (Set.toFinite _)).mpr
      ⟨p₁, ⟨hp₁mem, hp₁Y⟩, v, ⟨hvP, hvY⟩, fun h => hvne h.symm⟩
  have hendset : {w : V | (w = p₁ ∨ w = pₙ) ∧ VertexComplete G w Y} = {p₁} := by
    ext w
    exact ⟨fun ⟨h, hY⟩ => h.elim id (fun hn => absurd (hn ▸ hY) hpₙY),
      by rintro rfl; exact ⟨Or.inl rfl, hp₁Y⟩⟩
  have hodd : YE.ncard % 2 = 1 := by
    have h := (hpar.2 h2vert).2
    rw [hendset, Set.ncard_singleton] at h
    exact h
  have h3 : 3 ≤ YE.ncard := by
    by_contra hlt
    have hYE1 : YE.ncard = 1 := by omega
    exact ne_one_yEdges_of_pseudowheel hG hXY hYne hXanti hYanti hcompl hP hPlen hp₁eq hpₙeq
      hPX hPY hXuniq hrange hmemYE hYE1
  refine ⟨⟨Nat.odd_iff.mpr hodd, h3⟩, ?_⟩
  have hsub : YE ⊆ ↑((Finset.Ico 2 (P.length - 2)).image
      (fun k => s(P.getD k p₁, P.getD (k + 1) p₁))) := by
    intro e he
    obtain ⟨k, hk, rfl, h1, h2⟩ := (hmemYE e).mp he
    obtain ⟨hk2, hk3⟩ := hrange k hk h1 h2
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk2, by omega⟩, ?_⟩)
    rw [List.getD_eq_getElem P p₁ (by omega), List.getD_eq_getElem P p₁ hk]
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hcard
  have hcard2 := Finset.card_image_le (s := Finset.Ico 2 (P.length - 2))
    (f := fun k => s(P.getD k p₁, P.getD (k + 1) p₁))
  rw [Nat.card_Ico] at hcard2
  rw [pathLength]
  omega

end PaperLib.PerfectGraph
