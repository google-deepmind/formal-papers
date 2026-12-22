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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar

/-!
# Three tracks out of one vertex

Let `D` be a track and `w` an internal vertex of `D`, and let `S` be a track from a vertex `c` to
`w` meeting `D` only at `w`. This file cuts `D` at `w` and reverses `S`, which gives three tracks
starting at `w` that pairwise meet only at `w`. They give three disjoint paths in the line graph in
the result on nonlocal attachment paths.

## Main results

* `exists_three_tracks`: the three tracks

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W}

/-- The two arcs of `D` out of its internal vertex `w`, together with the minimal track back to
`c`: three tracks starting at `w` which pairwise meet only there. -/
theorem exists_three_tracks {D Sm : List W} {v₁ v₂ c w : W} {k : ℕ}
    (hD : IsTrackFrom H D v₁ v₂) (hk0 : 0 < k) (hklt : k + 1 < D.length)
    (hkw : D[k]? = some w) (hSm : IsTrackFrom H Sm c w) (hSm2 : 2 ≤ Sm.length)
    (hSmD : ∀ x ∈ Sm, x ∈ D → x = w) :
    ∃ (b : Fin 3 → W) (S : Fin 3 → List W),
      b 0 = v₁ ∧ b 1 = v₂ ∧ b 2 = c ∧
      (∀ i, IsTrackFrom H (S i) w (b i)) ∧ (∀ i, 2 ≤ (S i).length) ∧
      (∀ i j : Fin 3, i ≠ j → ∀ z ∈ S i, z ∈ S j → z = w) ∧
      (∀ z ∈ S 0, z ∈ D) ∧ (∀ z ∈ S 1, z ∈ D) ∧ S 2 = Sm.reverse := by
  classical
  have hDpos : 0 < D.length := by omega
  have hDk : D[k]'(by omega) = w := by
    rw [List.getElem?_eq_getElem (by omega : k < D.length)] at hkw
    exact Option.some_injective _ hkw
  have hD0 : D[0]'hDpos = v₁ := track_head hD hDpos
  obtain ⟨hDt, -, hDlast⟩ := hD
  have hnd : D.Nodup := hDt.2.1
  have hDl : D[D.length - 1]'(by omega) = v₂ := by
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : D.length - 1 < D.length)] at hDlast
    exact Option.some_injective _ hDlast
  -- the two arcs
  have harc0 : IsTrackFrom H ((D.drop 0).take (k - 0 + 1)).reverse w v₁ := by
    have := isTrackFrom_slice hDt (by omega : k < D.length) (by omega : 0 ≤ k)
    rw [hD0, hDk] at this
    exact isTrackFrom_reverse this
  have harc1 : IsTrackFrom H ((D.drop k).take (D.length - 1 - k + 1)) w v₂ := by
    have := isTrackFrom_slice hDt (by omega : D.length - 1 < D.length)
      (by omega : k ≤ D.length - 1)
    rw [hDk, hDl] at this
    exact this
  have hlen0 : 2 ≤ ((D.drop 0).take (k - 0 + 1)).reverse.length := by
    rw [List.length_reverse,
      length_slice D (by omega : 0 ≤ k) (by omega : k < D.length)]
    omega
  have hlen1 : 2 ≤ ((D.drop k).take (D.length - 1 - k + 1)).length := by
    rw [length_slice D (by omega : k ≤ D.length - 1) (by omega : D.length - 1 < D.length)]
    omega
  have hlen2 : 2 ≤ Sm.reverse.length := by rwa [List.length_reverse]
  refine ⟨![v₁, v₂, c], ![((D.drop 0).take (k - 0 + 1)).reverse,
    (D.drop k).take (D.length - 1 - k + 1), Sm.reverse], rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro i
    fin_cases i
    · exact harc0
    · exact harc1
    · exact isTrackFrom_reverse hSm
  · intro i
    fin_cases i
    · exact hlen0
    · exact hlen1
    · exact hlen2
  · -- the three tracks meet only at `w`
    have hslice0 : ∀ z ∈ ((D.drop 0).take (k - 0 + 1)).reverse,
        ∃ (i : ℕ) (h : i < D.length), i ≤ k ∧ D[i]'h = z := by
      intro z hz
      obtain ⟨i, hi, -, hik, hiz⟩ :=
        (mem_slice_iff _ (by omega : 0 ≤ k) (by omega : k < D.length)).mp
          (List.mem_reverse.mp hz)
      exact ⟨i, hi, hik, hiz⟩
    have hslice1 : ∀ z ∈ (D.drop k).take (D.length - 1 - k + 1),
        ∃ (i : ℕ) (h : i < D.length), k ≤ i ∧ D[i]'h = z := by
      intro z hz
      obtain ⟨i, hi, hki, -, hiz⟩ :=
        (mem_slice_iff _ (by omega : k ≤ D.length - 1) (by omega : D.length - 1 < D.length)).mp hz
      exact ⟨i, hi, hki, hiz⟩
    have hsub0 : ∀ z ∈ ((D.drop 0).take (k - 0 + 1)).reverse, z ∈ D := by
      intro z hz
      obtain ⟨i, hi, -, rfl⟩ := hslice0 z hz
      exact List.getElem_mem _
    have hsub1 : ∀ z ∈ (D.drop k).take (D.length - 1 - k + 1), z ∈ D := by
      intro z hz
      obtain ⟨i, hi, -, rfl⟩ := hslice1 z hz
      exact List.getElem_mem _
    have hcross : ∀ z ∈ ((D.drop 0).take (k - 0 + 1)).reverse,
        z ∈ (D.drop k).take (D.length - 1 - k + 1) → z = w := by
      intro z hz hz'
      obtain ⟨i, hi, hik, hiz⟩ := hslice0 z hz
      obtain ⟨j, hj, hkj, hjz⟩ := hslice1 z hz'
      have hij : i = j := hnd.getElem_inj_iff (hi := hi) (hj := hj) |>.mp (by rw [hiz, hjz])
      rw [← hiz, getElem_eq_of_index_eq D (show i = k by omega) hi (by omega), hDk]
    intro i j hij z hz hz'
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcross z hz hz'
    · exact hSmD z (List.mem_reverse.mp hz') (hsub0 z hz)
    · exact hcross z hz' hz
    · exact absurd rfl hij
    · exact hSmD z (List.mem_reverse.mp hz') (hsub1 z hz)
    · exact hSmD z (List.mem_reverse.mp hz) (hsub0 z hz')
    · exact hSmD z (List.mem_reverse.mp hz) (hsub1 z hz')
    · exact absurd rfl hij
  · intro z hz
    obtain ⟨i, hi, -, -, rfl⟩ :=
      (mem_slice_iff _ (by omega : 0 ≤ k) (by omega : k < D.length)).mp
        (List.mem_reverse.mp hz)
    exact List.getElem_mem _
  · intro z hz
    obtain ⟨i, hi, -, -, rfl⟩ :=
      (mem_slice_iff _ (by omega : k ≤ D.length - 1) (by omega : D.length - 1 < D.length)).mp hz
    exact List.getElem_mem _

end PaperLib.PerfectGraph
