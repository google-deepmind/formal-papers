/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Tracks given by `List.ofFn`

The two long branches of the host graph of the model knot are written as `List.ofFn f` for a map `f`
on `Fin (k + 1)`. This file records the first and last entries of such a list and its members. It
also shows when such a list is a track, and describes its edges and its interior.

## Main results

* `ofFn_isTrackList`: when `List.ofFn f` is a track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {α : Type*} {k : ℕ}

/-- The first entry of `List.ofFn f` is `f 0`. -/
theorem ofFn_head? (f : Fin (k + 1) → α) : (List.ofFn f).head? = some (f 0) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  rfl

/-- The last entry of `List.ofFn f` is `f (Fin.last k)`. -/
theorem ofFn_getLast? (f : Fin (k + 1) → α) :
    (List.ofFn f).getLast? = some (f (Fin.last k)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem
    (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
  congr 2
  simp [Fin.last]

/-- If `f` is injective and consecutive values of `f` are adjacent, then `List.ofFn f` is a track.
-/
theorem ofFn_isTrackList {G : SimpleGraph α} (f : Fin (k + 1) → α)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) :
    IsTrackList G (List.ofFn f) := by
  refine ⟨by simp, List.nodup_ofFn_ofInjective hinj, ?_⟩
  intro i hi
  simp only [List.length_ofFn] at hi
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact hadj ⟨i, by omega⟩

/-- The edges of the track `List.ofFn f` are the pairs of consecutive values of `f`. -/
theorem mem_trackEdges_ofFn {f : Fin (k + 1) → α} {e : Sym2 α} :
    e ∈ trackEdges (List.ofFn f) ↔ ∃ i : Fin k, e = s(f i.castSucc, f i.succ) := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_ofFn] at hi
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [List.getElem_ofFn, List.getElem_ofFn]
    rfl
  · rintro ⟨i, rfl⟩
    refine ⟨i.val, by simp only [List.length_ofFn]; omega, ?_⟩
    rw [List.getElem_ofFn, List.getElem_ofFn]
    rfl

/-- The interior of `List.ofFn f` consists of the values `f i` with `0 < i < k`. -/
theorem mem_trackInterior_ofFn {f : Fin (k + 1) → α} {w : α} :
    w ∈ trackInterior (List.ofFn f) ↔
      ∃ i : Fin (k + 1), 0 < i.val ∧ i.val < k ∧ w = f i := by
  rw [mem_trackInterior_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : j + 2 < k + 1 := by simpa using hj
    refine ⟨⟨j + 1, by omega⟩, ?_, ?_, ?_⟩
    · simp
    · simpa using by omega
    · rw [List.getElem_ofFn]
  · rintro ⟨i, hi0, hik, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, i.val = v + 1 := ⟨i.val - 1, by omega⟩
    refine ⟨v, by simp only [List.length_ofFn]; omega, ?_⟩
    rw [List.getElem_ofFn]
    congr 1
    exact Fin.ext hv.symm

/-- A vertex lies on `List.ofFn f` exactly when it is a value of `f`. -/
theorem mem_ofFn {f : Fin (k + 1) → α} {w : α} :
    w ∈ List.ofFn f ↔ ∃ i, f i = w := by
  simp only [List.mem_ofFn]

end PaperLib.PerfectGraph
