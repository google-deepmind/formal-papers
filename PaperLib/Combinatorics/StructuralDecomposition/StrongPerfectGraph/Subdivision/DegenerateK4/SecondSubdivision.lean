/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.K4Datum
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.SecondSubdivisionTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# A second subdivision of `K₄` from a cross track

Let `P` and `Q` be the two tracks of a degenerate subdivision of `K₄`, and let `R` be a track from
`P[i]` to `Q[j]` whose interior misses `P` and `Q`. The edges of `P`, `Q` and `R` with three of the
four edges between the ends of `P` and `Q` form a second subdivision of `K₄`. This file builds it
from four branch-vertices and six tracks and records the track lengths.

## Main results

* `exists_k4Datum_of_cross_track`: the second subdivision

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Assign distinct zone codes to the five track interiors and zero to the four branch vertices. -/
private theorem exists_zone_code {P Q R : List W} {i j : ℕ}
    (hPnd : P.Nodup) (hQnd : Q.Nodup) (hm : 3 ≤ P.length) (hn : 3 ≤ Q.length)
    (hi : i ≤ P.length - 2) (hj : j ≤ Q.length - 2)
    (hPQ : ∀ x ∈ P, x ∉ Q) (hRint : ∀ w ∈ interior R, w ∉ P ∧ w ∉ Q)
    {ι : Fin 4 → W}
    (hι0 : ι 0 = P[i]'(by omega)) (hι1 : ι 1 = Q[j]'(by omega))
    (hι2 : ι 2 = P[P.length - 1]'(by omega)) (hι3 : ι 3 = Q[Q.length - 1]'(by omega)) :
    ∃ f : W → ℕ,
      (∀ x ∈ interior R, f x = 1) ∧
      (∀ (k : ℕ) (h : k < P.length), i < k → k < P.length - 1 → f (P[k]'h) = 2) ∧
      (∀ (k : ℕ) (h : k < P.length), k < i → f (P[k]'h) = 3) ∧
      (∀ (k : ℕ) (h : k < Q.length), k < j → f (Q[k]'h) = 4) ∧
      (∀ (k : ℕ) (h : k < Q.length), j < k → k < Q.length - 1 → f (Q[k]'h) = 5) ∧
      (∀ u : Fin 4, f (ι u) = 0) := by
  classical
  have hPlen : P.length - 1 < P.length := by omega
  have hQlen : Q.length - 1 < Q.length := by omega
  have hiP : i < P.length := by omega
  have hjQ : j < Q.length := by omega
  have hPinj : ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length),
      (P[a]'ha) = (P[b]'hb) → a = b := fun _ _ _ _ h => hPnd.getElem_inj_iff.mp h
  have hQinj : ∀ (a b : ℕ) (ha : a < Q.length) (hb : b < Q.length),
      (Q[a]'ha) = (Q[b]'hb) → a = b := fun _ _ _ _ h => hQnd.getElem_inj_iff.mp h
  refine ⟨fun x =>
    if x ∈ interior R then 1
    else if ∃ (k : ℕ) (h : k < P.length), i < k ∧ k < P.length - 1 ∧ P[k]'h = x then 2
    else if ∃ (k : ℕ) (h : k < P.length), k < i ∧ P[k]'h = x then 3
    else if ∃ (k : ℕ) (h : k < Q.length), k < j ∧ Q[k]'h = x then 4
    else if ∃ (k : ℕ) (h : k < Q.length), j < k ∧ k < Q.length - 1 ∧ Q[k]'h = x then 5
    else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; dsimp only; rw [ite_eq_left hx]
  · intro k h h1 h2
    dsimp only
    rw [ite_eq_right (fun hc => (hRint _ hc).1 (List.getElem_mem h)),
        ite_eq_left ⟨k, h, h1, h2, rfl⟩]
  · intro k h h1
    dsimp only
    rw [ite_eq_right (fun hc => (hRint _ hc).1 (List.getElem_mem h)),
      ite_eq_right (by rintro ⟨k', h', ha, hb, hc⟩; have := hPinj _ _ _ _ hc; omega),
      ite_eq_left ⟨k, h, h1, rfl⟩]
  · intro k h h1
    dsimp only
    rw [ite_eq_right (fun hc => (hRint _ hc).2 (List.getElem_mem h)),
      ite_eq_right (by
        rintro ⟨k', h', -, -, hc⟩
        exact hPQ _ (List.getElem_mem h') (hc ▸ List.getElem_mem h)),
      ite_eq_right (by
        rintro ⟨k', h', -, hc⟩
        exact hPQ _ (List.getElem_mem h') (hc ▸ List.getElem_mem h)),
      ite_eq_left ⟨k, h, h1, rfl⟩]
  · intro k h h1 h2
    dsimp only
    rw [ite_eq_right (fun hc => (hRint _ hc).2 (List.getElem_mem h)),
      ite_eq_right (by
        rintro ⟨k', h', -, -, hc⟩
        exact hPQ _ (List.getElem_mem h') (hc ▸ List.getElem_mem h)),
      ite_eq_right (by
        rintro ⟨k', h', -, hc⟩
        exact hPQ _ (List.getElem_mem h') (hc ▸ List.getElem_mem h)),
      ite_eq_right (by rintro ⟨k', h', ha, hc⟩; have := hQinj _ _ _ _ hc; omega),
      ite_eq_left ⟨k, h, h1, h2, rfl⟩]
  · intro u
    have hnP : ∀ (a : ℕ) (ha : a < P.length), (P[a]'ha) ∉ interior R :=
      fun _ ha hc => (hRint _ hc).1 (List.getElem_mem ha)
    have hnQ : ∀ (a : ℕ) (ha : a < Q.length), (Q[a]'ha) ∉ interior R :=
      fun _ ha hc => (hRint _ hc).2 (List.getElem_mem ha)
    fin_cases u <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hι0, hι1, hι2, hι3]
    · rw [ite_eq_right (hnP i hiP),
        ite_eq_right (by rintro ⟨k', h', ha, hb, hc⟩; have := hPinj _ _ _ _ hc; omega),
        ite_eq_right (by rintro ⟨k', h', ha, hc⟩; have := hPinj _ _ _ _ hc; omega),
        ite_eq_right (by
          rintro ⟨k', h', -, hc⟩
          exact hPQ _ (List.getElem_mem hiP) (hc ▸ List.getElem_mem h')),
        ite_eq_right (by
          rintro ⟨k', h', -, -, hc⟩
          exact hPQ _ (List.getElem_mem hiP) (hc ▸ List.getElem_mem h'))]
    · rw [ite_eq_right (hnQ j hjQ),
        ite_eq_right (by
          rintro ⟨k', h', -, -, hc⟩
          exact hPQ _ (List.getElem_mem h') (hc ▸ List.getElem_mem hjQ)),
        ite_eq_right (by
          rintro ⟨k', h', -, hc⟩
          exact hPQ _ (List.getElem_mem h') (hc ▸ List.getElem_mem hjQ)),
        ite_eq_right (by rintro ⟨k', h', ha, hc⟩; have := hQinj _ _ _ _ hc; omega),
        ite_eq_right (by rintro ⟨k', h', ha, hb, hc⟩; have := hQinj _ _ _ _ hc; omega)]
    · rw [ite_eq_right (hnP (P.length - 1) hPlen),
        ite_eq_right (by rintro ⟨k', h', ha, hb, hc⟩; have := hPinj _ _ _ _ hc; omega),
        ite_eq_right (by rintro ⟨k', h', ha, hc⟩; have := hPinj _ _ _ _ hc; omega),
        ite_eq_right (by
          rintro ⟨k', h', -, hc⟩
          exact hPQ _ (List.getElem_mem hPlen) (hc ▸ List.getElem_mem h')),
        ite_eq_right (by
          rintro ⟨k', h', -, -, hc⟩
          exact hPQ _ (List.getElem_mem hPlen) (hc ▸ List.getElem_mem h'))]
    · rw [ite_eq_right (hnQ (Q.length - 1) hQlen),
        ite_eq_right (by
          rintro ⟨k', h', -, -, hc⟩
          exact hPQ _ (List.getElem_mem h') (hc ▸ List.getElem_mem hQlen)),
        ite_eq_right (by
          rintro ⟨k', h', -, hc⟩
          exact hPQ _ (List.getElem_mem h') (hc ▸ List.getElem_mem hQlen)),
        ite_eq_right (by rintro ⟨k', h', ha, hc⟩; have := hQinj _ _ _ _ hc; omega),
        ite_eq_right (by rintro ⟨k', h', ha, hb, hc⟩; have := hQinj _ _ _ _ hc; omega)]

/-- The symmetric matrix of six tracks (and their reverses) on `Fin 4`. -/
private def crossK4Tracks (R A02 A03 A12 A13 A23 : List W) : Fin 4 → Fin 4 → List W :=
  ![![[], R, A02, A03], ![R.reverse, [], A12, A13],
    ![A02.reverse, A12.reverse, [], A23], ![A03.reverse, A13.reverse, A23.reverse, []]]

/-- Reversing the endpoint order reverses the corresponding track in `crossK4Tracks`. -/
private lemma crossK4Tracks_reverse (R A02 A03 A12 A13 A23 : List W) (u v : Fin 4) :
    crossK4Tracks R A02 A03 A12 A13 A23 v u =
      (crossK4Tracks R A02 A03 A12 A13 A23 u v).reverse := by
  fin_cases u <;> fin_cases v <;> simp [crossK4Tracks]

/-- The symmetric matrix of distinct nonzero zone codes for the six edges of `K₄`. -/
private def crossK4Code : Fin 4 → Fin 4 → ℕ :=
  ![![0, 1, 2, 3], ![1, 0, 4, 5], ![2, 4, 0, 6], ![3, 5, 6, 0]]

/-- Every vertex of a cross-track `K₄` track is an endpoint or carries that track's zone code, and
every interior vertex carries that nonzero zone code. -/
private lemma crossK4Tracks_zone_specs {H : SimpleGraph W} {P Q R A02 A03 A12 A13 A23 : List W}
    {i j : ℕ} {ι : Fin 4 → W} {zid : W → ℕ}
    (hm : 3 ≤ P.length) (hn : 3 ≤ Q.length) (hi : i ≤ P.length - 2) (hj : j ≤ Q.length - 2)
    (hR : IsTrackFrom H R (P[i]'(by omega)) (Q[j]'(by omega))) (hRlen : 2 ≤ R.length)
    (hι0 : ι 0 = P[i]'(by omega)) (hι1 : ι 1 = Q[j]'(by omega))
    (hι2 : ι 2 = P[P.length - 1]'(by omega)) (hι3 : ι 3 = Q[Q.length - 1]'(by omega))
    (m02 : ∀ x, x ∈ A02 ↔ ∃ (k : ℕ) (h : k < P.length), i ≤ k ∧ P[k]'h = x)
    (m03 : ∀ x, x ∈ A03 ↔ (∃ (k : ℕ) (h : k < P.length), k ≤ i ∧ P[k]'h = x) ∨
      x = Q[Q.length - 1]'(by omega))
    (m12 : ∀ x, x ∈ A12 ↔ (∃ (k : ℕ) (h : k < Q.length), k ≤ j ∧ Q[k]'h = x) ∨
      x = P[P.length - 1]'(by omega))
    (m13 : ∀ x, x ∈ A13 ↔ ∃ (k : ℕ) (h : k < Q.length), j ≤ k ∧ Q[k]'h = x)
    (m23 : ∀ x, x ∈ A23 ↔ x = P[P.length - 1]'(by omega) ∨ x = Q[Q.length - 1]'(by omega))
    (n02 : ∀ x, x ∈ interior A02 ↔
      ∃ (k : ℕ) (h : k < P.length), i < k ∧ k < P.length - 1 ∧ P[k]'h = x)
    (n03 : ∀ x, x ∈ interior A03 ↔ ∃ (k : ℕ) (h : k < P.length), k < i ∧ P[k]'h = x)
    (n12 : ∀ x, x ∈ interior A12 ↔ ∃ (k : ℕ) (h : k < Q.length), k < j ∧ Q[k]'h = x)
    (n13 : ∀ x, x ∈ interior A13 ↔
      ∃ (k : ℕ) (h : k < Q.length), j < k ∧ k < Q.length - 1 ∧ Q[k]'h = x)
    (n23 : interior A23 = [])
    (zR : ∀ x ∈ interior R, zid x = 1)
    (zP2 : ∀ (k : ℕ) (h : k < P.length), i < k → k < P.length - 1 → zid (P[k]'h) = 2)
    (zP3 : ∀ (k : ℕ) (h : k < P.length), k < i → zid (P[k]'h) = 3)
    (zQ4 : ∀ (k : ℕ) (h : k < Q.length), k < j → zid (Q[k]'h) = 4)
    (zQ5 : ∀ (k : ℕ) (h : k < Q.length), j < k → k < Q.length - 1 → zid (Q[k]'h) = 5) :
    let T := crossK4Tracks R A02 A03 A12 A13 A23
    (∀ u v : Fin 4, u ≠ v →
      ∀ x ∈ interior (T u v), zid x = crossK4Code u v ∧ crossK4Code u v ≠ 0) ∧
    (∀ u v : Fin 4, u ≠ v →
      ∀ x ∈ T u v, x = ι u ∨ x = ι v ∨ zid x = crossK4Code u v) := by
  intro T
  have hTrev : ∀ u v : Fin 4, T v u = (T u v).reverse := crossK4Tracks_reverse R A02 A03 A12 A13 A23
  have hcsymm : ∀ u v : Fin 4, crossK4Code u v = crossK4Code v u := by decide
  have hR0 : 0 < R.length := by omega
  have hint0 : ∀ u v : Fin 4, u < v →
      ∀ x ∈ interior (T u v), zid x = crossK4Code u v ∧ crossK4Code u v ≠ 0 := by
    intro u v huv x hx
    fin_cases u <;> fin_cases v <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, T, crossK4Tracks, crossK4Code,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at huv hx ⊢ <;>
      try exact absurd huv (by decide)
    · exact ⟨zR x hx, by omega⟩
    · obtain ⟨k, h, h1, h2, rfl⟩ := (n02 x).mp hx; exact ⟨zP2 k h h1 h2, by omega⟩
    · obtain ⟨k, h, h1, rfl⟩ := (n03 x).mp hx; exact ⟨zP3 k h h1, by omega⟩
    · obtain ⟨k, h, h1, rfl⟩ := (n12 x).mp hx; exact ⟨zQ4 k h h1, by omega⟩
    · obtain ⟨k, h, h1, h2, rfl⟩ := (n13 x).mp hx; exact ⟨zQ5 k h h1 h2, by omega⟩
    · rw [n23] at hx; simp at hx
  have hmem0 : ∀ u v : Fin 4, u < v →
      ∀ x ∈ T u v, x = ι u ∨ x = ι v ∨ zid x = crossK4Code u v := by
    intro u v huv x hx
    fin_cases u <;> fin_cases v <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, T, crossK4Tracks, crossK4Code,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at huv hx ⊢ <;>
      try exact absurd huv (by decide)
    · by_cases hc : x ∈ interior R
      · exact Or.inr (Or.inr (zR x hc))
      · rcases mem_ends_of_notMem_interior hx hc hR0 with he | he
        · exact Or.inl (by rw [hι0, he]; exact track_head hR hR0)
        · exact Or.inr (Or.inl (by rw [hι1, he]; exact track_getLast hR hR0))
    · obtain ⟨k, h, h1, rfl⟩ := (m02 x).mp hx
      rcases eq_or_lt_of_le h1 with rfl | h2
      · exact Or.inl hι0.symm
      · by_cases h3 : k < P.length - 1
        · exact Or.inr (Or.inr (zP2 k h h2 h3))
        · exact Or.inr (Or.inl (by
            rw [hι2]; exact getElem_eq_of_index_eq P (by omega) h (by omega)))
    · rcases (m03 x).mp hx with ⟨k, h, h1, rfl⟩ | rfl
      · rcases eq_or_lt_of_le h1 with rfl | h2
        · exact Or.inl hι0.symm
        · exact Or.inr (Or.inr (zP3 k h h2))
      · exact Or.inr (Or.inl hι3.symm)
    · rcases (m12 x).mp hx with ⟨k, h, h1, rfl⟩ | rfl
      · rcases eq_or_lt_of_le h1 with rfl | h2
        · exact Or.inl hι1.symm
        · exact Or.inr (Or.inr (zQ4 k h h2))
      · exact Or.inr (Or.inl hι2.symm)
    · obtain ⟨k, h, h1, rfl⟩ := (m13 x).mp hx
      rcases eq_or_lt_of_le h1 with rfl | h2
      · exact Or.inl hι1.symm
      · by_cases h3 : k < Q.length - 1
        · exact Or.inr (Or.inr (zQ5 k h h2 h3))
        · exact Or.inr (Or.inl (by
            rw [hι3]; exact getElem_eq_of_index_eq Q (by omega) h (by omega)))
    · rcases (m23 x).mp hx with rfl | rfl
      · exact Or.inl hι2.symm
      · exact Or.inr (Or.inl hι3.symm)
  refine ⟨fun u v huv x hx => ?_, fun u v huv x hx => ?_⟩
  · rcases lt_or_gt_of_ne huv with h | h
    · exact hint0 u v h x hx
    · have hh := hint0 v u h x
        (by rw [hTrev v u, interior_reverse, List.mem_reverse] at hx; exact hx)
      rwa [← hcsymm u v] at hh
  · rcases lt_or_gt_of_ne huv with h | h
    · exact hmem0 u v h x hx
    · rcases hmem0 v u h x (by rw [hTrev v u, List.mem_reverse] at hx; exact hx) with hh | hh | hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inl hh
      · exact Or.inr (Or.inr (by rwa [← hcsymm u v] at hh))

/-- The four branch-vertices of `exists_k4Datum_of_cross_track` are pairwise distinct. -/
private lemma crossK4_injective {P Q : List W} {i j : ℕ}
    (hPnd : P.Nodup) (hQnd : Q.Nodup) (hm : 3 ≤ P.length) (hn : 3 ≤ Q.length)
    (hi : i ≤ P.length - 2) (hj : j ≤ Q.length - 2) (hPQ : ∀ x ∈ P, x ∉ Q) :
    Function.Injective
      (![P[i]'(by omega), Q[j]'(by omega),
        P[P.length - 1]'(by omega), Q[Q.length - 1]'(by omega)] : Fin 4 → W) := by
  have hiP : i < P.length := by omega
  have hjQ : j < Q.length := by omega
  have hPlen : P.length - 1 < P.length := by omega
  have hQlen : Q.length - 1 < Q.length := by omega
  have d01 : P[i]'hiP ≠ Q[j]'hjQ :=
    fun h => hPQ _ (List.getElem_mem hiP) (h ▸ List.getElem_mem hjQ)
  have d02 : P[i]'hiP ≠ P[P.length - 1]'hPlen :=
    fun h => absurd (hPnd.getElem_inj_iff.mp h) (by omega)
  have d03 : P[i]'hiP ≠ Q[Q.length - 1]'hQlen :=
    fun h => hPQ _ (List.getElem_mem hiP) (h ▸ List.getElem_mem hQlen)
  have d12 : Q[j]'hjQ ≠ P[P.length - 1]'hPlen :=
    fun h => hPQ _ (List.getElem_mem hPlen) (h ▸ List.getElem_mem hjQ)
  have d13 : Q[j]'hjQ ≠ Q[Q.length - 1]'hQlen :=
    fun h => absurd (hQnd.getElem_inj_iff.mp h) (by omega)
  have d23 : P[P.length - 1]'hPlen ≠ Q[Q.length - 1]'hQlen :=
    fun h => hPQ _ (List.getElem_mem hPlen) (h ▸ List.getElem_mem hQlen)
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hab ⊢ <;>
    first
      | exact absurd hab d01 | exact absurd hab d02 | exact absurd hab d03
      | exact absurd hab d12 | exact absurd hab d13 | exact absurd hab d23
      | exact absurd hab.symm d01 | exact absurd hab.symm d02 | exact absurd hab.symm d03
      | exact absurd hab.symm d12 | exact absurd hab.symm d13 | exact absurd hab.symm d23

/-- Let `P` and `Q` be disjoint tracks with at least three vertices, and let `R` be a track from
`P[i]` to `Q[j]` with interior disjoint from `P` and `Q`. Using the edges between the first vertex
of `P` and the last of `Q`, the last of `P` and the first of `Q`, and the last vertices of both,
these tracks form a subdivision of `K₄`. Its branch-vertices are `P[i]`, `Q[j]` and the last
vertices of `P` and `Q`, and the six track lengths are returned. -/
theorem exists_k4Datum_of_cross_track {H : SimpleGraph W} {P Q R : List W} {i j : ℕ}
    (hP : IsTrackList H P) (hQ : IsTrackList H Q)
    (hm : 3 ≤ P.length) (hn : 3 ≤ Q.length)
    (hi : i ≤ P.length - 2) (hj : j ≤ Q.length - 2)
    (hPQ : ∀ x ∈ P, x ∉ Q)
    (hR : IsTrackFrom H R (P[i]'(by omega)) (Q[j]'(by omega)))
    (hRlen : 2 ≤ R.length)
    (hRint : ∀ w ∈ interior R, w ∉ P ∧ w ∉ Q)
    (e1n : H.Adj (P[0]'(by omega)) (Q[Q.length - 1]'(by omega)))
    (em1 : H.Adj (P[P.length - 1]'(by omega)) (Q[0]'(by omega)))
    (emn : H.Adj (P[P.length - 1]'(by omega)) (Q[Q.length - 1]'(by omega))) :
    ∃ (ι : Fin 4 → W) (T : Fin 4 → Fin 4 → List W),
      IsK4Datum H ι T ∧
      ι 0 = P[i]'(by omega) ∧ ι 1 = Q[j]'(by omega) ∧
      ι 2 = P[P.length - 1]'(by omega) ∧ ι 3 = Q[Q.length - 1]'(by omega) ∧
      (T 0 1).length = R.length ∧ (T 0 2).length = P.length - i ∧
      (T 0 3).length = i + 2 ∧ (T 1 2).length = j + 2 ∧
      (T 1 3).length = Q.length - j ∧ (T 2 3).length = 2 := by
  obtain ⟨A02, A03, A12, A13, A23, t02, t03, t12, t13, t23,
    l02, l03, l12, l13, l23, m02, m03, m12, m13, m23,
    n02, n03, n12, n13, n23⟩ :=
    exists_tracks_of_cross_track hP hQ hm hn hi hj hPQ e1n em1 emn
  let ι : Fin 4 → W :=
    ![P[i]'(by omega), Q[j]'(by omega), P[P.length - 1]'(by omega), Q[Q.length - 1]'(by omega)]
  let T : Fin 4 → Fin 4 → List W := crossK4Tracks R A02 A03 A12 A13 A23
  have hTrev : ∀ u v : Fin 4, T v u = (T u v).reverse := crossK4Tracks_reverse R A02 A03 A12 A13 A23
  have hcdist : ∀ u v u' v' : Fin 4, u ≠ v → u' ≠ v' →
      ¬((u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) → crossK4Code u v ≠ crossK4Code u' v' := by decide
  obtain ⟨zid, zR, zP2, zP3, zQ4, zQ5, zbr⟩ :=
    exists_zone_code hP.nodup hQ.nodup hm hn hi hj hPQ hRint (ι := ι) rfl rfl rfl rfl
  obtain ⟨hint, hmem⟩ := crossK4Tracks_zone_specs hm hn hi hj hR hRlen (ι := ι) rfl rfl rfl rfl
    m02 m03 m12 m13 m23 n02 n03 n12 n13 n23 zR zP2 zP3 zQ4 zQ5
  have htrack0 : ∀ u v : Fin 4, u < v → IsTrackFrom H (T u v) (ι u) (ι v) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, T, ι, crossK4Tracks,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at huv ⊢ <;>
      try exact absurd huv (by decide)
    exacts [hR, t02, t03, t12, t13, t23]
  have htrack : ∀ u v : Fin 4, u ≠ v → IsTrackFrom H (T u v) (ι u) (ι v) := by
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · exact htrack0 u v h
    · rw [hTrev v u]; exact isTrackFrom_reverse (htrack0 v u h)
  have hlen0 : ∀ u v : Fin 4, u < v → 2 ≤ (T u v).length := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, T, crossK4Tracks,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at huv ⊢ <;>
      try exact absurd huv (by decide)
    all_goals omega
  have hlen : ∀ u v : Fin 4, u ≠ v → 1 ≤ pathLength (T u v) := by
    intro u v huv
    have h2 : 2 ≤ (T u v).length := by
      rcases lt_or_gt_of_ne huv with h | h
      · exact hlen0 u v h
      · rw [hTrev v u, List.length_reverse]; exact hlen0 v u h
    simp only [pathLength]; omega
  refine ⟨ι, T, ⟨crossK4_injective hP.nodup hQ.nodup hm hn hi hj hPQ, htrack, hlen,
    fun u v _ => hTrev u v, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, l02, l03, l12, l13, l23⟩
  · intro u v u' v' huv huv' hs w hw hmemw
    obtain ⟨hzw, hne0⟩ := hint u v huv w hw
    rcases hmem u' v' huv' w hmemw with hh | hh | hh
    · rw [hh, zbr] at hzw; exact hne0 hzw.symm
    · rw [hh, zbr] at hzw; exact hne0 hzw.symm
    · exact hcdist u v u' v' huv huv' (fun hcon => hs (Sym2.eq_iff.mpr hcon)) (hzw.symm.trans hh)
  · rintro u v huv w hw ⟨k, hk⟩
    obtain ⟨hzw, hne0⟩ := hint u v huv w hw
    rw [← hk, zbr] at hzw; exact hne0 hzw.symm

end PaperLib.PerfectGraph
