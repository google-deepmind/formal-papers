/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# A shortest window meeting every edge of `X`

Starting from a branch that meets every edge of `X`, this file chooses a shortest stretch of the
branch that still meets every edge of `X`. Two disjoint edges in `X` force the stretch to have an
edge. Each of its two ends has an edge of `X` outside the stretch, since otherwise that end could be
dropped.

## Main definitions

* `MeetsEveryEdge`: every edge of `X` has an end on a list
* `markedEdgesOffTrack`: the edges of `X` at a vertex that are not on a track
* `unmarkedEdgesOffTrack`: the edges at a vertex that are neither in `X` nor on a track

## Main results

* `exists_minimal_window`: a shortest stretch of a branch meeting every edge of `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Every edge in `X` has an end on the list `C`. -/
@[expose] def MeetsEveryEdge (X : Set (Sym2 W)) (C : List W) : Prop :=
  ∀ e ∈ X, ∃ v : W, v ∈ C ∧ v ∈ e

/-- The edges of `X` at `c` that are not edges of `C`. -/
@[expose] def markedEdgesOffTrack (H : SimpleGraph W) (X : Set (Sym2 W)) (C : List W) (c : W) : Set
    (Sym2 W) :=
  (incidentEdges H c ∩ X) \ trackEdges C

/-- The edges at `c` that are neither in `X` nor edges of `C`. -/
@[expose] def unmarkedEdgesOffTrack (H : SimpleGraph W) (X : Set (Sym2 W)) (C : List W) (c : W) :
    Set (Sym2 W) :=
  (incidentEdges H c \ X) \ trackEdges C

omit [DecidableEq W] [Fintype W] in
/-- The only edge of a track incident with its first vertex is its first edge. -/
theorem head_edge_unique {H : SimpleGraph W} {q : List W} (hq : IsTrackList H q)
    (h2 : 2 ≤ q.length) {e : Sym2 W} (he : e ∈ trackEdges q)
    (hmem : q[0]'(by omega) ∈ e) :
    e = s(q[0]'(by omega), q[1]'(by omega)) := by
  classical
  obtain ⟨k, hk, rfl⟩ := he
  rcases Sym2.mem_iff.mp hmem with h | h
  · have hki : (0 : ℕ) = k := hq.2.1.getElem_inj_iff.mp h
    subst k
    rfl
  · have hki : (0 : ℕ) = k + 1 := hq.2.1.getElem_inj_iff.mp h
    omega

omit [DecidableEq W] [Fintype W] in
/-- The only edge of a track incident with its last vertex is its last edge. -/
theorem last_edge_unique {H : SimpleGraph W} {q : List W} (hq : IsTrackList H q)
    (h2 : 2 ≤ q.length) {e : Sym2 W} (he : e ∈ trackEdges q)
    (hmem : q[q.length - 1]'(by omega) ∈ e) :
    e = s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'(by omega)) := by
  classical
  obtain ⟨k, hk, rfl⟩ := he
  rcases Sym2.mem_iff.mp hmem with h | h
  · have hki : q.length - 1 = k := hq.2.1.getElem_inj_iff.mp h
    omega
  · have hki : q.length - 1 = k + 1 := hq.2.1.getElem_inj_iff.mp h
    have hk' : k = q.length - 2 := by omega
    subst k
    rfl

omit [DecidableEq W] [Fintype W] in
/-- If a shortest window has length at least two, its left end meets a marked edge outside it. -/
private theorem markedEdgesOffTrack_left_nonempty {H : SimpleGraph W} {X : Set (Sym2 W)}
    (hXE : X ⊆ H.edgeSet) {B : List W} (hbranch : IsBranch H B) {i j : ℕ}
    (hlt : i < j) (hj : j < B.length) (hmeet : MeetsEveryEdge X (trackSlice B i j))
    (hmin : ∀ (i' j' : ℕ), i' ≤ j' → j' < B.length →
      MeetsEveryEdge X (trackSlice B i' j') →
      (trackSlice B i j).length ≤ (trackSlice B i' j').length) :
    (markedEdgesOffTrack H X (trackSlice B i j) (B[i]'(by omega))).Nonempty := by
  have hCtrack : IsTrackList H (trackSlice B i j) :=
    isTrackList_trackSlice hbranch.1 hj (by omega)
  have hClen : (trackSlice B i j).length = j - i + 1 := length_trackSlice B hj (by omega)
  have hc₁ : (trackSlice B i j)[0]'(by omega) = B[i]'(by omega) :=
    getElem_trackSlice B (by omega) (by omega)
  by_contra hA
  have hmeet' : MeetsEveryEdge X (trackSlice B (i + 1) j) := by
    intro e heX
    obtain ⟨v, hvC, hve⟩ := hmeet e heX
    obtain ⟨k, hk, hik, hkj, hBv⟩ := (mem_trackSlice_iff hj (by omega)).mp hvC
    by_cases hki : k = i
    · have hc₁e : B[i]'(by omega) ∈ e := by
        rw [← getElem_eq_of_index_eq B hki hk (by omega), hBv]
        exact hve
      have heC : e ∈ trackEdges (trackSlice B i j) := by
        by_contra heC
        exact hA ⟨e, ⟨⟨hXE heX, hc₁e⟩, heX⟩, heC⟩
      have heq := head_edge_unique hCtrack (by omega) heC (hc₁ ▸ hc₁e)
      refine ⟨B[i + 1]'(by omega),
        (mem_trackSlice_iff hj (by omega)).mpr ⟨i + 1, by omega, le_rfl, by omega, rfl⟩, ?_⟩
      have hzC : (trackSlice B i j)[1]'(by omega) = B[i + 1]'(by omega) :=
        getElem_trackSlice B (by omega) (by omega)
      rw [heq, hzC]
      exact Sym2.mem_mk_right _ _
    · exact ⟨v, (mem_trackSlice_iff hj (by omega)).mpr ⟨k, hk, by omega, hkj, hBv⟩, hve⟩
  have hm := hmin (i + 1) j (by omega) hj hmeet'
  have hnewlen : (trackSlice B (i + 1) j).length = j - (i + 1) + 1 :=
    length_trackSlice B hj (by omega)
  rw [hClen, hnewlen] at hm
  omega

omit [DecidableEq W] [Fintype W] in
/-- If a shortest window has length at least two, its right end meets a marked edge outside it. -/
private theorem markedEdgesOffTrack_right_nonempty {H : SimpleGraph W} {X : Set (Sym2 W)}
    (hXE : X ⊆ H.edgeSet) {B : List W} (hbranch : IsBranch H B) {i j : ℕ}
    (hlt : i < j) (hj : j < B.length) (hmeet : MeetsEveryEdge X (trackSlice B i j))
    (hmin : ∀ (i' j' : ℕ), i' ≤ j' → j' < B.length →
      MeetsEveryEdge X (trackSlice B i' j') →
      (trackSlice B i j).length ≤ (trackSlice B i' j').length) :
    (markedEdgesOffTrack H X (trackSlice B i j) (B[j]'hj)).Nonempty := by
  have hCtrack : IsTrackList H (trackSlice B i j) :=
    isTrackList_trackSlice hbranch.1 hj (by omega)
  have hClen : (trackSlice B i j).length = j - i + 1 := length_trackSlice B hj (by omega)
  have hc₂ : (trackSlice B i j)[(trackSlice B i j).length - 1]'(by omega) = B[j]'hj := by
    rw [getElem_trackSlice B (by omega) (by omega : i + ((trackSlice B i j).length - 1) < B.length)]
    exact getElem_eq_of_index_eq B (by omega) _ _
  by_contra hA
  have hmeet' : MeetsEveryEdge X (trackSlice B i (j - 1)) := by
    intro e heX
    obtain ⟨v, hvC, hve⟩ := hmeet e heX
    obtain ⟨k, hk, hik, hkj, hBv⟩ := (mem_trackSlice_iff hj (by omega)).mp hvC
    by_cases hkj' : k = j
    · have hc₂e : B[j]'hj ∈ e := by
        rw [← getElem_eq_of_index_eq B hkj' hk hj, hBv]
        exact hve
      have heC : e ∈ trackEdges (trackSlice B i j) := by
        by_contra heC
        exact hA ⟨e, ⟨⟨hXE heX, hc₂e⟩, heX⟩, heC⟩
      have heq := last_edge_unique hCtrack (by omega) heC (hc₂ ▸ hc₂e)
      refine ⟨B[j - 1]'(by omega),
        (mem_trackSlice_iff (by omega : j - 1 < B.length) (by omega)).mpr
          ⟨j - 1, by omega, by omega, le_rfl, rfl⟩, ?_⟩
      have hzC : (trackSlice B i j)[(trackSlice B i j).length - 2]'(by omega) =
          B[j - 1]'(by omega) := by
        rw [getElem_trackSlice B (by omega)
          (by omega : i + ((trackSlice B i j).length - 2) < B.length)]
        exact getElem_eq_of_index_eq B (by omega) _ _
      rw [heq, hzC]
      exact Sym2.mem_mk_left _ _
    · exact ⟨v, (mem_trackSlice_iff (by omega : j - 1 < B.length) (by omega)).mpr
        ⟨k, hk, hik, by omega, hBv⟩, hve⟩
  have hm := hmin i (j - 1) (by omega) (by omega) hmeet'
  have hnewlen : (trackSlice B i (j - 1)).length = (j - 1) - i + 1 :=
    length_trackSlice B (by omega : j - 1 < B.length) (by omega)
  rw [hClen, hnewlen] at hm
  omega

omit [DecidableEq W] [Fintype W] in
/-- A shortest interval of `B` which meets every edge of `X`. -/
theorem exists_minimal_window [Finite W] (H : SimpleGraph W) (X : Set (Sym2 W))
    (hXE : X ⊆ H.edgeSet) (hdisj : TwoDisjointEdges X)
    (hB : SomeBranchMeetsAll H X) :
    ∃ (B : List W) (i j : ℕ), ∃ (hi : i < B.length) (hj : j < B.length),
      IsBranch H B ∧ i < j ∧
      MeetsEveryEdge X (trackSlice B i j) ∧
      (markedEdgesOffTrack H X (trackSlice B i j) (B[i]'hi)).Nonempty ∧
      (markedEdgesOffTrack H X (trackSlice B i j) (B[j]'hj)).Nonempty ∧
      ∀ (i' j' : ℕ), i' ≤ j' → j' < B.length →
        MeetsEveryEdge X (trackSlice B i' j') →
        (trackSlice B i j).length ≤ (trackSlice B i' j').length := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨B, hbranch, hmeetB⟩ := hB
  have hBpos : 0 < B.length := List.length_pos_of_ne_nil hbranch.1.1
  let P : ℕ → Prop := fun n ↦
    ∃ i j : ℕ, i ≤ j ∧ j < B.length ∧
      (trackSlice B i j).length = n ∧ MeetsEveryEdge X (trackSlice B i j)
  have hPB : P B.length := by
    refine ⟨0, B.length - 1, by omega, by omega, ?_, ?_⟩
    · rw [length_trackSlice B (by omega) (by omega)]
      omega
    · intro e he
      obtain ⟨v, hvB, hve⟩ := hmeetB e he
      obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hvB
      exact ⟨v, (mem_trackSlice_iff (by omega : B.length - 1 < B.length) (by omega)).mpr
        ⟨k, hk, by omega, by omega, hkv⟩, hve⟩
  have hPex : ∃ n, P n := ⟨B.length, hPB⟩
  obtain ⟨i, j, hij, hj, hlen, hmeet⟩ := Nat.find_spec hPex
  have hmin : ∀ (i' j' : ℕ), i' ≤ j' → j' < B.length →
      MeetsEveryEdge X (trackSlice B i' j') →
      (trackSlice B i j).length ≤ (trackSlice B i' j').length := by
    intro i' j' hi'j' hj' hmeet'
    have hf := Nat.find_min' hPex ⟨i', j', hi'j', hj', rfl, hmeet'⟩
    omega
  have hlt : i < j := by
    by_contra hnlt
    obtain ⟨e, heX, f, hfX, hef⟩ := hdisj
    obtain ⟨x, hxC, hxe⟩ := hmeet e heX
    obtain ⟨y, hyC, hyf⟩ := hmeet f hfX
    obtain ⟨kx, hkx, hikx, hkxj, hBx⟩ := (mem_trackSlice_iff hj hij).mp hxC
    obtain ⟨ky, hky, hiky, hkyj, hBy⟩ := (mem_trackSlice_iff hj hij).mp hyC
    have hxy : x = y := by
      rw [← hBx, ← hBy]
      exact getElem_eq_of_index_eq B (by omega) _ _
    exact hef x ⟨hxe, hxy ▸ hyf⟩
  exact ⟨B, i, j, by omega, hj, hbranch, hlt, hmeet,
    markedEdgesOffTrack_left_nonempty hXE hbranch hlt hj hmeet hmin,
    markedEdgesOffTrack_right_nonempty hXE hbranch hlt hj hmeet hmin, hmin⟩

end PaperLib.PerfectGraph
