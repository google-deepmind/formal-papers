/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EvenCaseProperties
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Three tracks with a common end

In the even antipath case of the major attachment theorem, this file shows the following. If three
tracks of `H` share one end, are otherwise disjoint, and each has a `Y`-complete edge, then at least
two of their three edges at the common end are `Y`-complete.

## Main results

* `completeAtTripleJunction_of_penultimateIncidence`: edges at a triple junction are `Y`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Small list utilities -/

section Aux

variable {α : Type*}

/-- Indexing a list at equal indices gives equal elements. -/
private theorem geq (l : List α) {i j : ℕ} (h : i = j) (hi : i < l.length)
    (hj : j < l.length) : l[i]'hi = l[j]'hj := by subst h; rfl

/-- The first element of a list equals its `head?` value. -/
private theorem head_getElem {l : List α} {a : α} (h : l.head? = some a) (h0 : 0 < l.length) :
    l[0]'h0 = a := by
  cases l with
  | nil => simp at h0
  | cons x t => simpa using h

/-- Equal elements in a duplicate-free list occur at the same index. -/
private theorem nodup_index_eq {l : List α} (h : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : l[i]'hi = l[j]'hj) : i = j := by
  by_contra hne
  have := h.getElem_inj_iff (i := i) (j := j) (hi := hi) (hj := hj)
  exact hne (this.mp hij)

/-- Indexing into a reversed list reverses the index. -/
private theorem rev_getElem (l : List α) {i : ℕ} (h : i < l.reverse.length)
    (h' : l.length - 1 - i < l.length) : l.reverse[i]'h = l[l.length - 1 - i]'h' := by
  simp [List.getElem_reverse]

/-- Indexing into a list tail shifts the index by one. -/
private theorem tl_getElem (l : List α) {i : ℕ} (h : i < l.tail.length)
    (h' : i + 1 < l.length) : l.tail[i]'h = l[i + 1]'h' := by
  simp [List.getElem_tail]

end Aux

/-! ### Truncating a track at its first edge in `X` -/

/-- Truncating a track at its first edge in `X` yields a prefix track with the same first edge,
whose only edge in `X` is its last edge. -/
private theorem truncate {W : Type*} {H : SimpleGraph W} {X : Set (Sym2 W)}
    {P : List W} {v w : W} (hP : IsTrackFrom H P v w) (hlen : 2 ≤ P.length)
    (hex : ∃ e ∈ trackEdges P, e ∈ X) :
    ∃ (P' : List W) (w' : W), IsTrackFrom H P' v w' ∧ ∃ _h2 : 2 ≤ P'.length,
      (∀ z, z ∈ P' → z ∈ P) ∧
      (P'[0]'(by omega) = P[0]'(by omega)) ∧ (P'[1]'(by omega) = P[1]'(by omega)) ∧
      s(P'[P'.length - 2]'(by omega), P'[P'.length - 1]'(by omega)) ∈ X ∧
      (∀ i : ℕ, ∀ _hi : i + 2 < P'.length,
        s(P'[i]'(by omega), P'[i + 1]'(by omega)) ∉ X) := by
  classical
  obtain ⟨e, ⟨i0, hi0, rfl⟩, heX⟩ := hex
  have hpex : ∃ i : ℕ, ∃ h : i + 1 < P.length,
      s(P[i]'(Nat.lt_of_succ_lt h), P[i + 1]'h) ∈ X := ⟨i0, hi0, heX⟩
  obtain ⟨hk1, hkX⟩ := Nat.find_spec hpex
  set k := Nat.find hpex with hkdef
  have hmin : ∀ j, j < k → ¬ (∃ h : j + 1 < P.length,
      s(P[j]'(Nat.lt_of_succ_lt h), P[j + 1]'h) ∈ X) := fun j hj => Nat.find_min hpex hj
  have hSlen : ((P.drop 0).take (k + 1 - 0 + 1)).length = k + 2 := by
    have := length_slice P (Nat.zero_le (k + 1)) hk1
    omega
  have hSget : ∀ (m : ℕ) (hm : m < ((P.drop 0).take (k + 1 - 0 + 1)).length)
      (hm' : m < P.length), ((P.drop 0).take (k + 1 - 0 + 1))[m]'hm = P[m]'hm' := by
    intro m hm hm'
    rw [getElem_slice P hm]
    exact geq P (by omega) _ _
  have hfrom : IsTrackFrom H ((P.drop 0).take (k + 1 - 0 + 1)) (P[0]'(by omega))
      (P[k + 1]'hk1) := isTrackFrom_slice hP.isTrackList hk1 (Nat.zero_le (k + 1))
  have hP0 : P[0]'(show 0 < P.length by omega) = v := head_getElem hP.head?_eq (by omega)
  refine ⟨(P.drop 0).take (k + 1 - 0 + 1), P[k + 1]'hk1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hP0]; exact hfrom
  · omega
  · intro z hz; exact mem_of_mem_slice hz
  · exact hSget 0 (by omega) (by omega)
  · exact hSget 1 (by omega) (by omega)
  · have e1 : ((P.drop 0).take (k + 1 - 0 + 1))[((P.drop 0).take (k + 1 - 0 + 1)).length - 2]'(by
      omega)
        = P[k]'(by omega) :=
      (geq ((P.drop 0).take (k + 1 - 0 + 1))
          (show ((P.drop 0).take (k + 1 - 0 + 1)).length - 2 = k by omega) _
          (show k < ((P.drop 0).take (k + 1 - 0 + 1)).length by omega)).trans
        (hSget k (by omega) (by omega))
    have e2 : ((P.drop 0).take (k + 1 - 0 + 1))[((P.drop 0).take (k + 1 - 0 + 1)).length - 1]'(by
        omega)
        = P[k + 1]'hk1 :=
      (geq ((P.drop 0).take (k + 1 - 0 + 1))
          (show ((P.drop 0).take (k + 1 - 0 + 1)).length - 1 = k + 1 by omega) _
          (show k + 1 < ((P.drop 0).take (k + 1 - 0 + 1)).length by omega)).trans
        (hSget (k + 1) (by omega) (by omega))
    rw [e1, e2]; exact hkX
  · intro i hi
    have hik : i < k := by omega
    have e1 : ((P.drop 0).take (k + 1 - 0 + 1))[i]'(by omega) = P[i]'(by omega) :=
      hSget i (by omega) (by omega)
    have e2 : ((P.drop 0).take (k + 1 - 0 + 1))[i + 1]'(by omega) = P[i + 1]'(by omega) :=
      hSget (i + 1) (by omega) (by omega)
    rw [e1, e2]
    intro hcon
    exact hmin i hik ⟨by omega, hcon⟩

/-! ### The main step -/

/-- Endpoints, penultimate vertices, and non-membership of internal edges in `X` for the glued
track `A.reverse ++ B.tail`. -/
private theorem glued_track_edges_spec {W : Type*} {X : Set (Sym2 W)}
    {v : W} {A B : List W} (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length)
    (hA0 : A[0]'(by omega) = v) (hB0 : B[0]'(by omega) = v)
    (hbig : 5 ≤ A.length + B.length - 1)
    (hAn : ∀ i : ℕ, ∀ _hi : i + 2 < A.length, s(A[i]'(by omega), A[i + 1]'(by omega)) ∉ X)
    (hBn : ∀ i : ℕ, ∀ _hi : i + 2 < B.length, s(B[i]'(by omega), B[i + 1]'(by omega)) ∉ X) :
    have hlenR : (A.reverse ++ B.tail).length = A.length + B.length - 1 := by
      simp only [List.length_append, List.length_reverse, List.length_tail]; omega
    (A.reverse ++ B.tail)[0]'(by omega) = A[A.length - 1]'(by omega) ∧
    (A.reverse ++ B.tail)[1]'(by omega) = A[A.length - 2]'(by omega) ∧
    (A.reverse ++ B.tail)[(A.reverse ++ B.tail).length - 1]'(by omega) =
      B[B.length - 1]'(by omega) ∧
    (A.reverse ++ B.tail)[(A.reverse ++ B.tail).length - 2]'(by omega) =
      B[B.length - 2]'(by omega) ∧
    (∀ i : ℕ, 1 ≤ i → ∀ _hi : i + 2 < (A.reverse ++ B.tail).length,
      s((A.reverse ++ B.tail)[i]'(by omega), (A.reverse ++ B.tail)[i + 1]'(by omega)) ∉ X) := by
  have hlenR : (A.reverse ++ B.tail).length = A.length + B.length - 1 := by
    simp only [List.length_append, List.length_reverse, List.length_tail]; omega
  have hrevLen : A.reverse.length = A.length := List.length_reverse
  have htailLen : B.tail.length = B.length - 1 := List.length_tail
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem_append_left (by omega)]
    exact rev_getElem A _ (by omega)
  · rw [List.getElem_append_left (by omega)]
    exact rev_getElem A _ (by omega)
  · rw [List.getElem_append_right (by omega), tl_getElem B (by omega) (by omega)]
    exact geq B (by omega) _ _
  · rcases Nat.lt_or_ge ((A.reverse ++ B.tail).length - 2) A.reverse.length with hlt | hge
    · rw [List.getElem_append_left hlt, rev_getElem A _ (by omega),
        geq A (j := 0) (by omega) _ (by omega), geq B (j := 0) (by omega) _ (by omega), hA0, hB0]
    · rw [List.getElem_append_right hge, tl_getElem B (by omega) (by omega)]
      exact geq B (by omega) _ _
  · intro i hi1 hi
    rcases Nat.lt_or_ge (i + 1) A.length with hcase | hcase
    · have e1 : (A.reverse ++ B.tail)[i]'(by omega) = A[A.length - 2 - i + 1]'(by omega) := by
        rw [List.getElem_append_left (by omega), rev_getElem A _ (by omega)]
        exact geq A (by omega) _ _
      have e2 : (A.reverse ++ B.tail)[i + 1]'(by omega) = A[A.length - 2 - i]'(by omega) := by
        rw [List.getElem_append_left (by omega), rev_getElem A _ (by omega)]
        exact geq A (by omega) _ _
      rw [e1, e2, Sym2.eq_swap]; exact hAn (A.length - 2 - i) (by omega)
    rcases Nat.lt_or_ge i A.length with hjunc | hjunc
    · have e1 : (A.reverse ++ B.tail)[i]'(by omega) = B[0]'(by omega) := by
        rw [List.getElem_append_left (by omega), rev_getElem A _ (by omega),
          geq A (j := 0) (by omega) _ (by omega), hA0, hB0]
      have e2 : (A.reverse ++ B.tail)[i + 1]'(by omega) = B[1]'(by omega) := by
        rw [List.getElem_append_right (by omega), tl_getElem B (by omega) (by omega)]
        exact geq B (by omega) _ _
      rw [e1, e2]; exact hBn 0 (by omega)
    · have e1 : (A.reverse ++ B.tail)[i]'(by omega) = B[i - A.length + 1]'(by omega) := by
        rw [List.getElem_append_right (by omega), tl_getElem B (by omega) (by omega)]
        exact geq B (by omega) _ _
      have e2 : (A.reverse ++ B.tail)[i + 1]'(by omega) = B[i - A.length + 1 + 1]'(by omega) := by
        rw [List.getElem_append_right (by omega), tl_getElem B (by omega) (by omega)]
        exact geq B (by omega) _ _
      rw [e1, e2]; exact hBn (i - A.length + 1) (by omega)

/-- Let `A`, `B` and `C` be three tracks with a common end, each with exactly one edge in `X`, at
its far end, and let `A` and `B` have lengths of the same parity. Then `A` followed by the reverse
of `B` is a track of even length. By the hypothesis `h9` on even tracks, the edge of `C` at its
far end meets a penultimate vertex of this track. So `C` and one of `A` and `B` have length one. -/
private theorem first_edges_mem_of_same_parity {W : Type*} {H : SimpleGraph W} (X : Set (Sym2 W))
    (h9 : ∀ P : List W, IsTrackList H P → ∀ _hlen : 5 ≤ P.length, Even (pathLength P) →
      s(P[0]'(by omega), P[1]'(by omega)) ∈ X →
      s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)) ∈ X →
      (∀ i : ℕ, 1 ≤ i → ∀ _hi : i + 2 < P.length,
        s(P[i]'(by omega), P[i + 1]'(by omega)) ∉ X) →
      ∀ f ∈ X, (P[1]'(by omega)) ∈ f ∨ (P[P.length - 2]'(by omega)) ∈ f)
    {v va vb vc : W} {A B C : List W}
    (hA : IsTrackFrom H A v va) (hB : IsTrackFrom H B v vb) (hC : IsTrackFrom H C v vc)
    (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length) (hC2 : 2 ≤ C.length)
    (hAB : ∀ z, z ∈ A → z ∈ B → z = v)
    (hAC : ∀ z, z ∈ A → z ∈ C → z = v)
    (hBC : ∀ z, z ∈ B → z ∈ C → z = v)
    (hAl : s(A[A.length - 2]'(by omega), A[A.length - 1]'(by omega)) ∈ X)
    (hBl : s(B[B.length - 2]'(by omega), B[B.length - 1]'(by omega)) ∈ X)
    (hCl : s(C[C.length - 2]'(by omega), C[C.length - 1]'(by omega)) ∈ X)
    (hAn : ∀ i : ℕ, ∀ _hi : i + 2 < A.length, s(A[i]'(by omega), A[i + 1]'(by omega)) ∉ X)
    (hBn : ∀ i : ℕ, ∀ _hi : i + 2 < B.length, s(B[i]'(by omega), B[i + 1]'(by omega)) ∉ X)
    (hpar : pathLength A % 2 = pathLength B % 2) :
    (s(A[0]'(by omega), A[1]'(by omega)) ∈ X ∧ s(B[0]'(by omega), B[1]'(by omega)) ∈ X) ∨
    (s(A[0]'(by omega), A[1]'(by omega)) ∈ X ∧ s(C[0]'(by omega), C[1]'(by omega)) ∈ X) ∨
    (s(B[0]'(by omega), B[1]'(by omega)) ∈ X ∧ s(C[0]'(by omega), C[1]'(by omega)) ∈ X) := by
  simp only [pathLength] at hpar
  have hA0 : A[0]'(by omega) = v := head_getElem hA.head?_eq (by omega)
  have hB0 : B[0]'(by omega) = v := head_getElem hB.head?_eq (by omega)
  have hC0 : C[0]'(by omega) = v := head_getElem hC.head?_eq (by omega)
  have hAdeg : A[A.length - 2]'(by omega) = v → A.length = 2 := fun h => by
    have := nodup_index_eq hA.nodup (i := A.length - 2) (j := 0) (by omega) (by omega)
      (by rw [h, hA0]); omega
  have hBdeg : B[B.length - 2]'(by omega) = v → B.length = 2 := fun h => by
    have := nodup_index_eq hB.nodup (i := B.length - 2) (j := 0) (by omega) (by omega)
      (by rw [h, hB0]); omega
  have hCdeg : v ∈ s(C[C.length - 2]'(by omega), C[C.length - 1]'(by omega)) → C.length = 2 := by
    intro h
    rcases Sym2.mem_iff.mp h with h' | h'
    · have := nodup_index_eq hC.nodup (i := C.length - 2) (j := 0) (by omega) (by omega)
        (by rw [← h', hC0]); omega
    · have := nodup_index_eq hC.nodup (i := C.length - 1) (j := 0) (by omega) (by omega)
        (by rw [← h', hC0]); omega
  have hfirst : ∀ (L : List W) (hL2 : 2 ≤ L.length),
      s(L[L.length - 2]'(by omega), L[L.length - 1]'(by omega)) ∈ X →
      L.length = 2 → s(L[0]'(by omega), L[1]'(by omega)) ∈ X := fun L hL2 hLl h => by
    rwa [geq L (i := L.length - 2) (j := 0) (by omega) _ _,
      geq L (i := L.length - 1) (j := 1) (by omega) _ _] at hLl
  have hAr : IsTrackFrom H A.reverse va v := isTrackFrom_reverse hA
  have hcom : ∀ z, z ∈ A.reverse → z ∈ B → z = v := fun z hz hzB =>
    hAB z (List.mem_reverse.mp hz) hzB
  obtain ⟨hRfrom, -⟩ := isTrackFrom_append_tail H A.reverse B va v vb hAr hB hcom
  have hlenR : (A.reverse ++ B.tail).length = A.length + B.length - 1 := by
    simp only [List.length_append, List.length_reverse, List.length_tail]; omega
  rcases Nat.lt_or_ge (A.length + B.length - 1) 5 with hsmall | hbig
  · exact Or.inl ⟨hfirst A hA2 hAl (by omega), hfirst B hB2 hBl (by omega)⟩
  have hR5 : 5 ≤ (A.reverse ++ B.tail).length := by omega
  obtain ⟨hRget0, hRget1, hRgetlast, hRgetpen, hRint⟩ :=
    glued_track_edges_spec hA2 hB2 hA0 hB0 hbig hAn hBn
  have hRe0 : s((A.reverse ++ B.tail)[0]'(by omega), (A.reverse ++ B.tail)[1]'(by omega)) ∈ X := by
    rw [hRget0, hRget1, Sym2.eq_swap]; exact hAl
  have hRel : s((A.reverse ++ B.tail)[(A.reverse ++ B.tail).length - 2]'(by omega),
      (A.reverse ++ B.tail)[(A.reverse ++ B.tail).length - 1]'(by omega)) ∈ X := by
    rw [hRgetpen, hRgetlast]; exact hBl
  have hReven : Even (pathLength (A.reverse ++ B.tail)) := by
    rw [pathLength, Nat.even_iff, hlenR]; omega
  rcases h9 (A.reverse ++ B.tail) hRfrom.isTrackList hR5 hReven hRe0 hRel hRint _ hCl with
    hpen | hpen
  · rw [hRget1] at hpen
    have hmemC : A[A.length - 2]'(by omega) ∈ C := by
      rcases Sym2.mem_iff.mp hpen with h' | h' <;> rw [h'] <;> exact List.getElem_mem _
    have hv : A[A.length - 2]'(by omega) = v := hAC _ (List.getElem_mem _) hmemC
    exact Or.inr (Or.inl ⟨hfirst A hA2 hAl (hAdeg hv), hfirst C hC2 hCl (hCdeg (hv ▸ hpen))⟩)
  · rw [hRgetpen] at hpen
    have hmemC : B[B.length - 2]'(by omega) ∈ C := by
      rcases Sym2.mem_iff.mp hpen with h' | h' <;> rw [h'] <;> exact List.getElem_mem _
    have hv : B[B.length - 2]'(by omega) = v := hBC _ (List.getElem_mem _) hmemC
    exact Or.inr (Or.inr ⟨hfirst B hB2 hBl (hBdeg hv), hfirst C hC2 hCl (hCdeg (hv ▸ hpen))⟩)

/-- When the antipath `Q` is even, `PenultimateIncidence` implies `CompleteAtTripleJunction`. -/
theorem completeAtTripleJunction_of_penultimateIncidence
    {V : Type*} (G : SimpleGraph V)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (y₁ y₂ : V)
    (h9 : PenultimateIncidence G H K φ Y y₁ y₂) :
    CompleteAtTripleJunction G H K φ Y := by
  classical
  intro v v₁ v₂ v₃ P₁ P₂ P₃ hP₁ hP₂ hP₃ hl₁ hl₂ hl₃ h₁₂ h₁₃ h₂₃ hX₁ hX₂ hX₃
  -- `X` is the set of `Y`-complete edges, and we use penultimate incidence with `Y' = Y`.
  have h9' : ∀ P : List (Fin n), IsTrackList H P → ∀ _hlen : 5 ≤ P.length,
      Even (pathLength P) →
      s(P[0]'(by omega), P[1]'(by omega)) ∈ completeEdges G H K φ Y →
      s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)) ∈ completeEdges G H K φ Y →
      (∀ i : ℕ, 1 ≤ i → ∀ _hi : i + 2 < P.length,
        s(P[i]'(by omega), P[i + 1]'(by omega)) ∉ completeEdges G H K φ Y) →
      ∀ f ∈ completeEdges G H K φ Y,
        (P[1]'(by omega)) ∈ f ∨ (P[P.length - 2]'(by omega)) ∈ f :=
    fun P hP hlen he e0 el ei f hf => h9 Y (Or.inl rfl) P hP hlen he e0 el ei f hf
  -- Truncate each track at its first edge in `X`.
  obtain ⟨A, wa, hA, hA2, hAmem, hAe0, hAe1, hAl, hAn⟩ := truncate hP₁ hl₁ hX₁
  obtain ⟨B, wb, hB, hB2, hBmem, hBe0, hBe1, hBl, hBn⟩ := truncate hP₂ hl₂ hX₂
  obtain ⟨C, wc, hC, hC2, hCmem, hCe0, hCe1, hCl, hCn⟩ := truncate hP₃ hl₃ hX₃
  have hAB : ∀ z, z ∈ A → z ∈ B → z = v := fun z hz hz' => h₁₂ z (hAmem z hz) (hBmem z hz')
  have hAC : ∀ z, z ∈ A → z ∈ C → z = v := fun z hz hz' => h₁₃ z (hAmem z hz) (hCmem z hz')
  have hBC : ∀ z, z ∈ B → z ∈ C → z = v := fun z hz hz' => h₂₃ z (hBmem z hz) (hCmem z hz')
  have hBA : ∀ z, z ∈ B → z ∈ A → z = v := fun z hz hz' => hAB z hz' hz
  have hCA : ∀ z, z ∈ C → z ∈ A → z = v := fun z hz hz' => hAC z hz' hz
  have hCB : ∀ z, z ∈ C → z ∈ B → z = v := fun z hz hz' => hBC z hz' hz
  -- transport the conclusion back along the truncation
  have gA : s(A[0]'(by omega), A[1]'(by omega)) ∈ completeEdges G H K φ Y →
      s(P₁[0]'(by omega), P₁[1]'(by omega)) ∈ completeEdges G H K φ Y := by
    intro h; rw [hAe0, hAe1] at h; exact h
  have gB : s(B[0]'(by omega), B[1]'(by omega)) ∈ completeEdges G H K φ Y →
      s(P₂[0]'(by omega), P₂[1]'(by omega)) ∈ completeEdges G H K φ Y := by
    intro h; rw [hBe0, hBe1] at h; exact h
  have gC : s(C[0]'(by omega), C[1]'(by omega)) ∈ completeEdges G H K φ Y →
      s(P₃[0]'(by omega), P₃[1]'(by omega)) ∈ completeEdges G H K φ Y := by
    intro h; rw [hCe0, hCe1] at h; exact h
  -- Two of the three tracks have lengths of the same parity.
  have hpar : pathLength A % 2 = pathLength B % 2 ∨ pathLength A % 2 = pathLength C % 2 ∨
      pathLength B % 2 = pathLength C % 2 := by omega
  rcases hpar with hp | hp | hp
  · rcases first_edges_mem_of_same_parity (completeEdges G H K φ Y) h9' hA hB hC hA2 hB2 hC2
      hAB hAC hBC hAl hBl hCl hAn hBn hp with h | h | h
    · exact Or.inl ⟨gA h.1, gB h.2⟩
    · exact Or.inr (Or.inl ⟨gA h.1, gC h.2⟩)
    · exact Or.inr (Or.inr ⟨gB h.1, gC h.2⟩)
  · rcases first_edges_mem_of_same_parity (completeEdges G H K φ Y) h9' hA hC hB hA2 hC2 hB2
      hAC hAB hCB hAl hCl hBl hAn hCn hp with h | h | h
    · exact Or.inr (Or.inl ⟨gA h.1, gC h.2⟩)
    · exact Or.inl ⟨gA h.1, gB h.2⟩
    · exact Or.inr (Or.inr ⟨gB h.2, gC h.1⟩)
  · rcases first_edges_mem_of_same_parity (completeEdges G H K φ Y) h9' hB hC hA hB2 hC2 hA2
      hBC hBA hCA hBl hCl hAl hBn hCn hp with h | h | h
    · exact Or.inr (Or.inr ⟨gB h.1, gC h.2⟩)
    · exact Or.inl ⟨gA h.2, gB h.1⟩
    · exact Or.inr (Or.inl ⟨gA h.2, gC h.1⟩)

end PaperLib.PerfectGraph
