/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Degree
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.BranchInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.SplitVertexPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.TrackConcat
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CyclicallyThreeConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.TypeStar

/-!
# A cycle through both parts of the clique at `c`

Split the edges of `H` at `c` into those whose vertices `p₁` sees and the rest. This file finds a
cycle of `H` through the branch `q` that uses one edge from each part. It splits `c` into two
adjacent vertices, one for each part, and uses two disjoint paths from them to the ends of `q`.

## Main results

* `exists_mixed_track`: a cycle through the branch using one edge of each part at `c`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}
  {c : Fin n} {q : List (Fin n)}

/-- Given two tracks from `c` to `w₁` and `w₂` meeting only at `c`, and a branch `Q` from `w₁` to
`w₂` avoiding `c`, the interior of `tA.reverse ++ tB.tail` avoids `Q`. -/
private theorem glued_track_interior_disjoint_branch
    {tA tB Q : List (Fin n)} {c w₁ w₂ : Fin n}
    (htA : IsTrackFrom H tA c w₁) (htB : IsTrackFrom H tB c w₂)
    (hmeet : ∀ z ∈ tA, z ∈ tB → z = c)
    (hD : IsTrackFrom H (tA.reverse ++ tB.tail) w₁ w₂)
    (hQbr : IsBranch H Q) (hQfrom : IsTrackFrom H Q w₁ w₂) (hQ2 : 2 ≤ Q.length) (hcQ : c ∉ Q) :
    ∀ z ∈ trackInterior (tA.reverse ++ tB.tail), z ∉ Q := by
  have hAmemA : w₁ ∈ tA := List.mem_of_mem_getLast? htA.getLast?_eq
  have hBmemB : w₂ ∈ tB := List.mem_of_mem_getLast? htB.getLast?_eq
  have hQ0 : Q[0]'(by omega) = w₁ := track_head hQfrom (by omega)
  have hQl : Q[Q.length - 1]'(by omega) = w₂ := by
    have h' := hQfrom.getLast?_eq
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : Q.length - 1 < Q.length)] at h'
    exact Option.some_injective _ h'
  have hQrev : IsBranch H Q.reverse := isBranch_list_reverse hQbr
  have hQrevFrom : IsTrackFrom H Q.reverse w₂ w₁ := isTrackFrom_reverse hQfrom
  have hQrevl : Q.reverse[Q.reverse.length - 1]'(by rw [List.length_reverse]; omega) = w₁ := by
    have h' := hQrevFrom.getLast?_eq
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem
        (by rw [List.length_reverse]; omega : Q.reverse.length - 1 < Q.reverse.length)] at h'
    exact Option.some_injective _ h'
  have hQends : ∀ x : Fin n, (x = w₁ ∨ x = w₂) → x ∉ trackInterior Q := by
    intro x hx hmem
    obtain ⟨j, hj, hjx⟩ := (mem_trackInterior_iff Q x).mp hmem
    rcases hx with rfl | rfl
    · have := (hQfrom.nodup.getElem_inj_iff (hi := (by omega : j + 1 < Q.length))
        (hj := (by omega : 0 < Q.length))).mp (by rw [hjx, hQ0])
      omega
    · have := (hQfrom.nodup.getElem_inj_iff (hi := (by omega : j + 1 < Q.length))
        (hj := (by omega : Q.length - 1 < Q.length))).mp (by rw [hjx, hQl])
      omega
  have hw₂A : w₂ ∉ tA := fun hc =>
    hcQ (hmeet w₂ hc hBmemB ▸ (by rw [← hQl]; exact List.getElem_mem _))
  have hw₁B : w₁ ∉ tB := fun hc =>
    hcQ ((hmeet w₁ hAmemA hc) ▸ (by rw [← hQ0]; exact List.getElem_mem _))
  have hAint : ∀ x ∈ trackInterior Q, x ∉ tA := by
    refine interior_disjoint_of_last_not_mem hQbr hQ2 htA.isTrackList ?_ (hQl ▸ hw₂A)
    intro x _ hend
    rcases hend with hh | hh
    · rw [htA.head?_eq] at hh
      have : x = c := (Option.some_injective _ hh).symm
      exact fun hc => hcQ (this ▸ mem_track_of_mem_trackInterior hc)
    · rw [htA.getLast?_eq] at hh
      have : x = w₁ := (Option.some_injective _ hh).symm
      exact this ▸ hQends _ (Or.inl rfl)
  have hBint : ∀ x ∈ trackInterior Q, x ∉ tB := by
    have hkey := interior_disjoint_of_last_not_mem
      hQrev (by rw [List.length_reverse]; omega) htB.isTrackList ?_ (hQrevl ▸ hw₁B)
    · exact fun x hx => hkey x (mem_trackInterior_reverse.mpr hx)
    · intro x _ hend
      rcases hend with hh | hh
      · rw [htB.head?_eq] at hh
        have : x = c := (Option.some_injective _ hh).symm
        exact fun hc => hcQ
          (this ▸ mem_track_of_mem_trackInterior (mem_trackInterior_reverse.mp hc))
      · rw [htB.getLast?_eq] at hh
        have : x = w₂ := (Option.some_injective _ hh).symm
        exact fun hc => hQends _ (Or.inr rfl) (this ▸ mem_trackInterior_reverse.mp hc)
  intro z hz hzQ
  have hzD : z ∈ tA.reverse ++ tB.tail := mem_track_of_mem_trackInterior hz
  have hz1 : z ≠ w₁ := ne_head_of_mem_trackInterior hD.nodup hD.head?_eq hz
  have hz2 : z ≠ w₂ := ne_getLast_of_mem_trackInterior hD.nodup hD.getLast?_eq hz
  have hzint : z ∉ trackInterior Q := by
    rcases List.mem_append.mp hzD with hh | hh
    · exact fun hc => hAint z hc (List.mem_reverse.mp hh)
    · exact fun hc => hBint z hc (List.mem_of_mem_tail hh)
  rcases mem_ends_of_mem hQfrom.head?_eq hQfrom.getLast?_eq hzQ hzint with hh | hh
  · exact hz1 hh
  · exact hz2 hh

/-- In the glued track `tA.reverse ++ tB.tail`, the junction index `tA.length - 1` holds `c`,
preceded by `xA` and followed by `xB`. -/
private theorem glued_track_junction_getElem?
    {tA tB : List (Fin n)} {c w₁ w₂ xA xB : Fin n}
    (htA : IsTrackFrom H tA c w₁) (htB : IsTrackFrom H tB c w₂)
    (hlA : 2 ≤ tA.length) (hlB : 2 ≤ tB.length)
    (hA1 : tA[1]'(by omega) = xA) (hB1 : tB[1]'(by omega) = xB) :
    (tA.reverse ++ tB.tail)[tA.length - 1]? = some c ∧
      (tA.reverse ++ tB.tail)[tA.length - 1 - 1]? = some xA ∧
      (tA.reverse ++ tB.tail)[tA.length - 1 + 1]? = some xB := by
  have hAr : IsTrackFrom H tA.reverse w₁ c := isTrackFrom_reverse htA
  have hDlen : (tA.reverse ++ tB.tail).length = tA.length + (tB.length - 1) := by
    rw [length_append_tail, List.length_reverse]
  refine ⟨?_, ?_, ?_⟩
  · have hb : tA.length - 1 < (tA.reverse ++ tB.tail).length := by omega
    rw [List.getElem?_eq_getElem hb,
      getElem_append_tail_left _ _ _ (by rw [List.length_reverse]; omega) hb,
      List.getElem_reverse,
      getElem_eq_of_index_eq tA (by omega : tA.length - 1 - (tA.length - 1) = 0)
        (by omega) (by omega),
      track_head htA (by omega)]
  · have hb : tA.length - 1 - 1 < (tA.reverse ++ tB.tail).length := by omega
    rw [List.getElem?_eq_getElem hb,
      getElem_append_tail_left _ _ _ (by rw [List.length_reverse]; omega) hb,
      List.getElem_reverse,
      getElem_eq_of_index_eq tA (by omega : tA.length - 1 - (tA.length - 1 - 1) = 1)
        (by omega) (by omega),
      hA1]
  · have hb : tA.length - 1 + 1 < (tA.reverse ++ tB.tail).length := by omega
    have hidx : tA.reverse.length - 1 + 1 = tA.length - 1 + 1 := by rw [List.length_reverse]
    rw [List.getElem?_eq_getElem hb,
      ← getElem_eq_of_index_eq (tA.reverse ++ tB.tail) hidx (by omega) hb,
      getElem_append_tail_right hAr htB 1 (by omega) (by omega), hB1]

/-- If `c` is not on `q` and both the edges at `c` toward `Av` and the edges at `c` away from `Av`
are nonempty, then there are tracks `Q` and `D` with the same ends that meet only there. `Q` has the
edges of `q`, and `D` passes through `c` using one edge `c xA` with `xA` in `Av` and one edge `c xB`
with `xB` not in `Av`. -/
theorem exists_mixed_track (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q) (hcq : c ∉ q)
    (Av : Set (Fin n))
    (hAne : ∃ x, H.Adj c x ∧ x ∈ Av) (hBne : ∃ x, H.Adj c x ∧ x ∉ Av) :
    ∃ (Q D : List (Fin n)) (w₁ w₂ xA xB : Fin n) (j : ℕ),
      s(c, xA) ∈ H.edgeSet ∧ xA ∈ Av ∧ s(c, xB) ∈ H.edgeSet ∧ xB ∉ Av ∧
      IsTrackFrom H Q w₁ w₂ ∧ 2 ≤ Q.length ∧ trackEdges Q = trackEdges q ∧
      IsTrackFrom H D w₁ w₂ ∧ 3 ≤ D.length ∧ (∀ z ∈ trackInterior D, z ∉ Q) ∧
      1 ≤ j ∧ j + 1 < D.length ∧
      D[j]? = some c ∧ D[j - 1]? = some xA ∧ D[j + 1]? = some xB := by
  classical
  obtain ⟨-, hJ3, hreadyRest⟩ := h.ready
  obtain ⟨hsubd, -⟩ := hreadyRest.1
  have hcut : ∀ z : Fin n, ConnectedSet H ({z}ᶜ : Set (Fin n)) :=
    no_cutvertex_of_cyclicallyThreeConnected ⟨m, J, hJ3, hsubd⟩
  have hdeg2 : ∀ z : Fin n, 2 ≤ (H.neighborSet z).ncard :=
    two_le_degree_of_isSubdivision hJ3 hsubd
  have hq2 : 2 ≤ q.length := branch_two_le_length h
  have hqbr : IsBranch H q := h.branch
  have hqt : IsTrackList H q := hqbr.1
  have hqfrom : IsTrackFrom H q (q[0]'(by omega)) (q[q.length - 1]'(by omega)) := by
    refine ⟨hqt, ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < q.length)]
    · rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : q.length - 1 < q.length)]
  have hvne : (q[0]'(by omega)) ≠ (q[q.length - 1]'(by omega)) := fun hc => by
    have := (hqt.nodup.getElem_inj_iff (hi := (by omega : 0 < q.length))
      (hj := (by omega : q.length - 1 < q.length))).mp hc
    omega
  have hcv1 : c ≠ q[0]'(by omega) := fun hc => hcq (hc ▸ List.getElem_mem _)
  have hcv2 : c ≠ q[q.length - 1]'(by omega) := fun hc => hcq (hc ▸ List.getElem_mem _)
  obtain ⟨tA, tB, xA, xB, w₁, w₂, htA, htB, hlA, hlB, hxAget, hxBget, hxAadj, hxAmem,
      hxBadj, hxBmem, hmeet, hends⟩ :=
    exists_split_paths hcut hdeg2 hvne hcv1 hcv2 hAne hBne
  have hA1 : tA[1]'(by omega) = xA := by
    rw [List.getElem?_eq_getElem (by omega : 1 < tA.length)] at hxAget
    exact Option.some_injective _ hxAget
  have hB1 : tB[1]'(by omega) = xB := by
    rw [List.getElem?_eq_getElem (by omega : 1 < tB.length)] at hxBget
    exact Option.some_injective _ hxBget
  have hD : IsTrackFrom H (tA.reverse ++ tB.tail) w₁ w₂ :=
    isTrackFrom_append (isTrackFrom_reverse htA) htB
      (fun z hz hz' => hmeet z (List.mem_reverse.mp hz) hz')
  have hDlen : (tA.reverse ++ tB.tail).length = tA.length + (tB.length - 1) := by
    rw [length_append_tail, List.length_reverse]
  obtain ⟨hDj, hDj1, hDj2⟩ := glued_track_junction_getElem? htA htB hlA hlB hA1 hB1
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨q, tA.reverse ++ tB.tail, _, _, xA, xB, tA.length - 1, hxAadj, hxAmem, hxBadj, hxBmem,
      hqfrom, hq2, rfl, hD, by omega,
      glued_track_interior_disjoint_branch htA htB hmeet hD hqbr hqfrom hq2 hcq,
      by omega, by omega, hDj, hDj1, hDj2⟩
  · have hqrevFrom : IsTrackFrom H q.reverse _ _ := isTrackFrom_reverse hqfrom
    have hqrev2 : 2 ≤ q.reverse.length := by rw [List.length_reverse]; omega
    exact ⟨q.reverse, tA.reverse ++ tB.tail, _, _, xA, xB, tA.length - 1, hxAadj, hxAmem, hxBadj,
      hxBmem, hqrevFrom, hqrev2, trackEdges_reverse q, hD, by omega,
      glued_track_interior_disjoint_branch htA htB hmeet hD (isBranch_list_reverse hqbr)
        hqrevFrom hqrev2 (by rw [List.mem_reverse]; exact hcq),
      by omega, by omega, hDj, hDj1, hDj2⟩

end PaperLib.PerfectGraph
