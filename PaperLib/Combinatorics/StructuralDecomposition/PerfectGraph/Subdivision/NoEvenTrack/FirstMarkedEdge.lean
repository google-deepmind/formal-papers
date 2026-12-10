/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.CleanTrackJoin
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# The first edge of `X` along a window

This file finds a shortest piece of a window that starts at one end and contains an edge of `X`.
Read backwards, this piece is a track whose first edge is its only edge in `X`.

## Main results

* `exists_initial_clean`: a piece of a window whose only edge in `X` is its first edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- Let `C` be a track from `c₁` to `c₂` with at least two edges, which has an edge in `X` but whose
last edge is not in `X`. Then there is a track `P` inside `C` that ends at `c₁`, avoids `c₂`, has at
least one edge, and whose first edge is its only edge in `X`. -/
theorem exists_initial_clean [Finite W] {H : SimpleGraph W} {X : Set (Sym2 W)}
    {C : List W} {c₁ c₂ : W} (hC : IsTrackFrom H C c₁ c₂) (hlen : 3 ≤ C.length)
    (hX : ∃ e ∈ trackEdges C, e ∈ X)
    (hlast : s(C[C.length - 2], C[C.length - 1]) ∉ X) :
    ∃ (P : List W) (d : W) (_hP : 2 ≤ P.length),
      IsTrackFrom H P d c₁ ∧ (∀ w ∈ P, w ∈ C) ∧ c₂ ∉ P ∧
      s(P[0], P[1]) ∈ X ∧
      ∀ e ∈ trackEdges P, e ∈ X → e = s(P[0], P[1]) := by
  have := Fintype.ofFinite W
  classical
  have hex : ∃ k, ∃ hk : k + 1 < C.length, s(C[k]'(by omega), C[k + 1]'hk) ∈ X := by
    obtain ⟨e, ⟨k, hk, rfl⟩, he⟩ := hX
    exact ⟨k, hk, he⟩
  obtain ⟨k, hk, hkX, hmin⟩ : ∃ k, ∃ hk : k + 1 < C.length,
      s(C[k]'(by omega), C[k + 1]'hk) ∈ X ∧
      ∀ l (hl : l + 1 < C.length), l < k → s(C[l]'(by omega), C[l + 1]'hl) ∉ X := by
    obtain ⟨hk, hkX⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, hk, hkX, ?_⟩
    intro l hl hlk hlX
    have := Nat.find_min' hex ⟨hl, hlX⟩
    omega
  have hkfar : k + 2 < C.length := by
    by_contra h
    have hk' : k = C.length - 2 := by omega
    have hk'' : k + 1 = C.length - 1 := by omega
    apply hlast
    rwa [getElem_eq_of_index_eq C hk' (by omega) (by omega),
      getElem_eq_of_index_eq C hk'' (by omega) (by omega)] at hkX
  obtain ⟨⟨-, hCnd, -⟩, -, -⟩ := id hC
  let Q := trackSlice C 0 (k + 1)
  have hQlen : Q.length = k + 2 := by
    dsimp [Q]
    rw [length_trackSlice C hk (by omega)]
    omega
  have hslice : (trackSlice C 0 (k + 1)).length = k + 2 := hQlen
  have hQ : IsTrackFrom H Q c₁ C[k + 1] := by
    have h := isTrackFrom_trackSlice hC.1 hk (by omega : 0 ≤ k + 1)
    rwa [track_head hC] at h
  let P := Q.reverse
  have hPlen : P.length = k + 2 := by simpa only [P, List.length_reverse] using hQlen
  have hP : IsTrackFrom H P C[k + 1] c₁ := isTrackFrom_reverse hQ
  have hPmem : ∀ w ∈ P, w ∈ C := by
    intro w hw
    exact mem_of_mem_trackSlice (List.mem_reverse.mp hw)
  have hc₂P : c₂ ∉ P := by
    intro h
    obtain ⟨l, hl, _, hlk, hlc⟩ := (mem_trackSlice_iff hk (by omega : 0 ≤ k + 1)).mp
      (List.mem_reverse.mp h)
    have hidx := hCnd.getElem_inj_iff.mp (hlc.trans (last_vertex hC).symm)
    omega
  have hfirst : s(P[0]'(by omega), P[1]'(by omega)) = s(C[k + 1]'hk, C[k]'(by omega)) := by
    dsimp only [P]
    simp only [List.getElem_reverse]
    rw [getElem_trackSlice C (i := 0) (j :=
        k + 1) (by omega) (by omega), getElem_trackSlice C (i := 0)
        (j := k + 1) (by omega) (by omega),
      getElem_eq_of_index_eq C (by omega : 0 + (Q.length - 1 - 0) = k + 1)
        (by omega) (by omega),
      getElem_eq_of_index_eq C (by omega : 0 + (Q.length - 1 - 1) = k)
        (by omega) (by omega)]
  refine ⟨P, C[k + 1], by omega, hP, hPmem, hc₂P, ?_, ?_⟩
  · have hXrev : s(C[k + 1], C[k]) ∈ X := by simpa only [Sym2.eq_swap] using hkX
    exact hfirst.symm ▸ hXrev
  · intro e he heX
    have heQ : e ∈ trackEdges Q := by simpa only [P, trackEdges_reverse] using he
    obtain ⟨l, hl, hel⟩ := heQ
    have hlC : l + 1 < C.length := by omega
    have heq : e = s(C[l]'(by omega), C[l + 1]'hlC) := by
      rw [getElem_trackSlice C (i := 0) (j :=
          k + 1) (by omega) (by omega), getElem_trackSlice C (i := 0)
          (j := k + 1) (by omega) (by omega)] at hel
      simpa only [Nat.zero_add] using hel
    have hlk : l = k := by
      by_contra h
      exact hmin l hlC (by omega) (heq ▸ heX)
    have heq' : e = s(C[k], C[k + 1]) := by simpa only [hlk] using heq
    exact heq'.trans (Sym2.eq_swap.trans hfirst.symm)

end PaperLib.PerfectGraph
