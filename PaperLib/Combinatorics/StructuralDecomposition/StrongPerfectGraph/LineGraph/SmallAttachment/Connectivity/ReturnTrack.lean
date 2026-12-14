/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.AvoidingTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchCriterion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackExpansion
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# A cycle through a branch avoiding a branch-vertex

A cycle of `H` through a branch is the branch together with a second track that joins the same two
ends and meets the branch only there. This file finds such a second track that avoids a given
branch-vertex, when `H` is a subdivision of a 3-connected graph. It is used to choose a cycle in the
result on nonlocal attachment paths.

## Main results

* `exists_return_track`: the second track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*}
variable {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

/-- Expanding a list of skeleton vertices never shortens it. -/
private theorem expandTracks_length_ge (hS : SubdivWitness J H ι T) :
    ∀ p : List U, List.IsChain J.Adj p → p.length ≤ (expandTracks ι T p).length := by
  intro p
  induction p with
  | nil => intro _; simp [expandTracks]
  | cons x t ih =>
    cases t with
    | nil => intro _; simp [expandTracks]
    | cons y rest =>
      intro hch
      have hxy : J.Adj x y := hch.rel
      have h2 := two_le_track_length hS hxy
      have := ih hch.tail
      rw [expandTracks_cons_cons]
      simp only [List.length_append, List.length_dropLast, List.length_cons] at *
      omega

/-- Every skeleton vertex of a list survives into its expansion. -/
private theorem mem_expandTracks_of_mem (hS : SubdivWitness J H ι T) :
    ∀ p : List U, List.IsChain J.Adj p → ∀ x ∈ p, ι x ∈ expandTracks ι T p := by
  intro p
  induction p with
  | nil => intro _ x hx; simp at hx
  | cons z t ih =>
    cases t with
    | nil =>
      intro _ x hx
      rw [List.mem_singleton.mp hx, expandTracks_singleton]
      exact List.mem_singleton_self _
    | cons y rest =>
      intro hch x hx
      rw [expandTracks_cons_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · have h2 := two_le_track_length hS hch.rel
        have hmem : (T x y).dropLast[0]'(by rw [List.length_dropLast]; omega) = ι x := by
          rw [List.getElem_dropLast]
          exact track_head (hS.track x y hch.rel) (by omega)
        exact List.mem_append_left _ (hmem ▸ List.getElem_mem _)
      · exact List.mem_append_right _ (ih hch.tail x hx')

/-- The last vertex of a track from `a` to `b` is `b`. -/
private theorem getElem_length_sub_one_of_isTrackFrom {D : List W} {a b : W}
    (hD : IsTrackFrom H D a b) (hlen : 0 < D.length) : D[D.length - 1] = b := by
  have h' := hD.getLast?_eq
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
  exact Option.some_injective _ h'

/-- Expanding the one-edge track `[a, b]` gives the track `T a b`. -/
private theorem expandTracks_pair (hS : SubdivWitness J H ι T) {a b : U} (hab : J.Adj a b) :
    expandTracks ι T [a, b] = T a b := by
  rw [expandTracks_cons_cons, expandTracks_singleton]
  exact List.dropLast_append_getLast? (ι b) (hS.track_getLast? hab)

/-- A track `D` from `x` to `y` with at least three vertices, whose only vertices on `q` are among
its ends, shares no edge with `q`. -/
private theorem not_mem_trackEdges_of_meet_ends {D q : List W} {x y : W}
    (hD : IsTrackFrom H D x y) (hD3 : 3 ≤ D.length)
    (hmeet : ∀ z ∈ D, z ∈ q → z = x ∨ z = y) :
    ∀ e ∈ trackEdges D, e ∉ trackEdges q := by
  have hD0 : D[0] = x := track_head hD (by omega)
  have hDlast : D[D.length - 1] = y := getElem_length_sub_one_of_isTrackFrom hD (by omega)
  obtain ⟨⟨-, hDnd, hDadj⟩, -, -⟩ := hD
  rintro e ⟨i, hi, rfl⟩ heq
  obtain ⟨hxq, hyq⟩ := mem_of_mem_trackEdges heq
  have hne : D[i] ≠ D[i + 1] := (hDadj i hi).ne
  rcases hmeet _ (List.getElem_mem _) hxq with hx | hx
  · have hi0 : i = 0 := hDnd.getElem_inj_iff.mp (hx.trans hD0.symm)
    rcases hmeet _ (List.getElem_mem _) hyq with hy | hy
    · exact hne (hx.trans hy.symm)
    · have hil : i + 1 = D.length - 1 := hDnd.getElem_inj_iff.mp (hy.trans hDlast.symm)
      omega
  · have hil : i = D.length - 1 := hDnd.getElem_inj_iff.mp (hx.trans hDlast.symm)
    omega

/-- The second vertex of a track `t` of `J` from `a` to `b` with at least three vertices is a
branch-vertex of `H` on the expansion of `t`, other than `ι a` and `ι b`. -/
private theorem exists_branchVertex_mem_expandTracks (hS : SubdivWitness J H ι T)
    (hrange : Set.range ι ⊆ branchVertices H) {t : List U} {a b : U}
    (ht : IsTrackFrom J t a b) (ht3 : 3 ≤ t.length) :
    ∃ z ∈ expandTracks ι T t, z ∈ branchVertices H ∧ z ≠ ι a ∧ z ≠ ι b := by
  have ht0 : t[0] = a := track_head ht (by omega)
  have htl : t[t.length - 1] = b := getElem_length_sub_one_of_isTrackFrom ht (by omega)
  obtain ⟨⟨-, htnd, htadj⟩, -, -⟩ := ht
  have hch : List.IsChain J.Adj t := List.isChain_iff_getElem.mpr htadj
  refine ⟨ι t[1], mem_expandTracks_of_mem hS t hch _ (List.getElem_mem _), hrange ⟨t[1], rfl⟩,
    fun hh => ?_, fun hh => ?_⟩
  · have := htnd.getElem_inj_iff.mp ((hS.inj hh).trans ht0.symm)
    omega
  · have := htnd.getElem_inj_iff.mp ((hS.inj hh).trans htl.symm)
    omega

/-- Let `H` be a subdivision of a 3-connected graph, let `q` be a branch with ends `v₁` and `v₂`,
and let `c` be a branch-vertex not on `q`. Then there is a track from `v₁` to `v₂` that avoids `c`,
meets `q` only at `v₁` and `v₂`, uses no edge of `q`, and contains a further branch-vertex. Together
with `q` it forms a cycle of `H`. -/
theorem exists_return_track [Finite U] [Finite W] (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {q : List W} (hq : IsBranch H q) (hq2 : 2 ≤ q.length) {v₁ v₂ : W}
    (hqe : IsTrackFrom H q v₁ v₂) (hbv₁ : v₁ ∈ branchVertices H)
    (hbv₂ : v₂ ∈ branchVertices H) {c : W} (hc : c ∈ branchVertices H) (hcq : c ∉ q) :
    ∃ D : List W, IsTrackFrom H D v₁ v₂ ∧ c ∉ D ∧
      (∀ z ∈ D, z ∈ q → z = v₁ ∨ z = v₂) ∧
      (∀ e ∈ trackEdges D, e ∉ trackEdges q) ∧
      (∃ z ∈ D, z ∈ branchVertices H ∧ z ≠ v₁ ∧ z ≠ v₂) := by
  classical
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisjint, hnew, hcover, hedges⟩ := hsub
  have hS : SubdivWitness J H ι T := ⟨hι, htrack, hlen, hrev, hdisjint, hnew⟩
  have hdeg := three_le_degree_of_three_connected J hJ
  obtain ⟨a₀, b₀, hab₀, hqE₀, hends⟩ :=
    exists_trackEdges_eq_and_ends hι htrack hlen hrev hdisjint hnew
      hcover hedges hdeg hq hq2 hqe hbv₁ hbv₂
  -- Orient the skeleton edge of the branch from `v₁` to `v₂`.
  obtain ⟨a, b, hab, hqE, rfl, rfl⟩ :
      ∃ a b : U, J.Adj a b ∧ trackEdges q = trackEdges (T a b) ∧ v₁ = ι a ∧ v₂ = ι b := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a₀, b₀, hab₀, hqE₀, h1, h2⟩
    · refine ⟨b₀, a₀, hab₀.symm, ?_, h1, h2⟩
      rw [hqE₀, hrev a₀ b₀ hab₀, trackEdges_reverse]
  have hqT : q = T a b := eq_of_trackEdges_subset hqe (htrack a b hab) (by rw [hqE])
  -- The branch-vertex `c` is an old vertex `ι u`, with `u` neither `a` nor `b`.
  obtain ⟨u, rfl⟩ := branchVertices_subset_range htrack hrev hdisjint hcover hedges hc
  have hmemT : ∀ x y : U, J.Adj x y → ι x ∈ T x y := fun x y hxy =>
    track_head (hS.track x y hxy) (by have := two_le_track_length hS hxy; omega) ▸
      List.getElem_mem _
  have hua : u ≠ a := by
    rintro rfl
    exact hcq (hqT ▸ hmemT u b hab)
  have hub : u ≠ b := by
    rintro rfl
    have := hmemT u a hab.symm
    rw [hrev a u hab, List.mem_reverse] at this
    exact hcq (hqT ▸ this)
  obtain ⟨t, ht, hut, hedge, ht3⟩ := exists_avoiding_track hJ hab hua hub
  have hch : List.IsChain J.Adj t := by
    obtain ⟨⟨-, -, htadj⟩, -⟩ := ht
    exact List.isChain_iff_getElem.mpr htadj
  have hDfrom : IsTrackFrom H (expandTracks ι T t) (ι a) (ι b) := expandTracks_isTrackFrom hS ht
  -- The return track meets the branch only at its two ends.
  have hmeetq : ∀ z ∈ expandTracks ι T t, z ∈ q → z = ι a ∨ z = ι b := by
    have hab2 : IsTrackFrom J [a, b] a b := by
      refine ⟨⟨List.cons_ne_nil _ _, by simp [hab.ne], fun i hi => ?_⟩, rfl, rfl⟩
      obtain rfl : i = 0 := by
        rw [List.length_cons, List.length_singleton] at hi
        omega
      exact hab
    have hmeet := expandTracks_meet_only_ends hS ht hab2
      (fun z _ hz2 => by simpa using hz2) (Or.inl hedge)
    intro z hz hzq
    exact hmeet z hz (by rw [expandTracks_pair hS hab, ← hqT]; exact hzq)
  refine ⟨expandTracks ι T t, hDfrom, fun hmem => ?_, hmeetq,
    not_mem_trackEdges_of_meet_ends hDfrom
      (le_trans ht3 (expandTracks_length_ge hS t hch)) hmeetq,
    exists_branchVertex_mem_expandTracks hS
      (range_subset_branchVertices hι htrack hlen hdisjint hnew hdeg) ht ht3⟩
  rcases mem_expandTracks hS t hch _ hmem with ⟨x, hx, hxe⟩ | ⟨x, y, -, -, hxy, hint⟩
  · exact hut (hι hxe ▸ hx)
  · exact hnew x y hxy _ hint ⟨u, rfl⟩

end PaperLib.PerfectGraph
