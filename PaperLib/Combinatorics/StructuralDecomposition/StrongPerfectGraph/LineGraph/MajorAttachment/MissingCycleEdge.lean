/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteExtraEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.BranchFourCycleLeaps
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ShortDiagonalsSixVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# The four-cycle case with a missing edge

This file proves the main case of the four-cycle argument of the major attachment theorem. One cycle
edge is not `Y`-complete while its two neighbouring cycle edges are. If both diagonal branches are
short the six-vertex outcome holds, and otherwise a leap gives the last outcome.

## Main results

* `majorAttachmentOutcome_of_missing_cycle_edge`: the outcome when one edge of the four-cycle is
  missing

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- An edge of a track `B` is not in `X` when `B` avoids `x` and `y` and every edge in `X` contains
`x` or `y`. -/
private theorem trackEdge_not_mem_of_avoid {W : Type*} {B : List W} {X : Set (Sym2 W)} {x y : W}
    (hX : ∀ e ∈ X, x ∈ e ∨ y ∈ e) (hx : x ∉ B) (hy : y ∉ B) {e : Sym2 W}
    (he : e ∈ trackEdges B) : e ∉ X := by
  intro heX
  rcases hX e heX with h | h
  · exact trackEdge_avoids hx he h
  · exact trackEdge_avoids hy he h

/-- Every edge of the four-cycle `w₁ w₂ w₃ w₄` contains `w₁` or `w₃`, and contains `w₂` or `w₄`. -/
private theorem mem_or_mem_of_mem_four_cycle {W : Type*} {w₁ w₂ w₃ w₄ : W} {e : Sym2 W}
    (he : e ∈ ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 W))) :
    (w₁ ∈ e ∨ w₃ ∈ e) ∧ (w₂ ∈ e ∨ w₄ ∈ e) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp

/-- Hang the cycle edges `s(w₂, w₃)` and `s(w₄, w₁)` on the two ends of `Bp`. The result is an odd
track whose two end edges are `Y`-complete and whose other edges are not, so it gives a leap
`alpha, beta` in `Y`. On `Bp`, `alpha` sees only the first edge and `beta` only the last edge, and
the two have no common neighbour on `Bq`. -/
private theorem exists_leap_on_first_track
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (phi : H.lineGraph ≃g G.induce K)
    {Y : Set V} (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K phi y)
    {w₁ w₂ w₃ w₄ : Fin n} (h13 : w₁ ≠ w₃) (hc₂ : H.Adj w₂ w₃) (hc₄ : H.Adj w₄ w₁)
    {Bp Bq : List (Fin n)} (hBp : IsTrackFrom H Bp w₂ w₄) (hBp2 : 2 ≤ Bp.length)
    (hevenP : Even (pathLength Bp)) (hLong : 4 ≤ pathLength Bp)
    (hdisjPQ : ∀ z ∈ Bp, z ∉ Bq) (havoidP : ∀ z ∈ Bp, z ≠ w₁ ∧ z ≠ w₃)
    (hBpNotX : ∀ e ∈ trackEdges Bp, e ∉ completeEdges G H K phi Y)
    (hbX : s(w₂, w₃) ∈ completeEdges G H K phi Y)
    (hdX : s(w₄, w₁) ∈ completeEdges G H K phi Y) :
    ∃ alpha ∈ Y, ∃ beta ∈ Y, alpha ≠ beta ∧ ¬ G.Adj alpha beta ∧
      (∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges Bp →
        (G.Adj alpha (↑(phi ⟨e, he⟩) : V) ↔ e = s(Bp[0]'(by omega), Bp[1]'(by omega)))) ∧
      (∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges Bp →
        (G.Adj beta (↑(phi ⟨e, he⟩) : V) ↔
          e = s(Bp[Bp.length - 2]'(by omega), Bp[Bp.length - 1]'(by omega)))) ∧
      (∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges Bq →
        ¬ (G.Adj alpha (↑(phi ⟨e, he⟩) : V) ∧ G.Adj beta (↑(phi ⟨e, he⟩) : V))) := by
  have hT1 := hang_track hBp hc₂.symm hc₄
    (fun hw => (havoidP w₃ hw).2 rfl) (fun hw => (havoidP w₁ hw).1 rfl) h13.symm
  let T1 := w₃ :: (Bp ++ [w₁])
  have hT1def : T1 = w₃ :: (Bp ++ [w₁]) := rfl
  have hT1track : IsTrackList H T1 := hT1.1.1
  have hT1len : T1.length = Bp.length + 2 := hT1.2.1
  have hT1five : 5 ≤ T1.length := by simp only [pathLength] at hLong; omega
  have hT1par : T1.length % 2 = 1 := by
    obtain ⟨k, hk⟩ := hevenP
    simp only [pathLength] at hk
    omega
  have hhangP := hang_edges (u := w₃) (v := w₁) hBp hBp2
  have hT1first : s(T1[0]'(by omega), T1[1]'(by omega)) ∈ completeEdges G H K phi Y := by
    dsimp only [T1]
    rw [hhangP.1, Sym2.eq_swap]
    exact hbX
  have hT1last : s(T1[T1.length - 2]'(by omega), T1[T1.length - 1]'(by omega)) ∈
      completeEdges G H K phi Y := by
    dsimp only [T1]
    rw [hhangP.2.1]
    exact hdX
  have hT1internal : ∀ i : ℕ, 1 ≤ i → ∀ hi : i + 2 < T1.length,
      s(T1[i]'(by omega), T1[i + 1]'(by omega)) ∉ completeEdges G H K phi Y := by
    intro i hi1 hi heX
    dsimp only [T1] at heX
    rw [hhangP.2.2 i hi1 (by simpa [T1] using hi)] at heX
    exact hBpNotX _ ⟨i - 1, by
      have hilen : i + 2 < Bp.length + 2 := by simpa [T1] using hi
      omega, by
      apply congrArg (fun z => s(Bp[i - 1]'(by omega), z))
      apply getElem_eq_of_index_eq
      omega⟩ heX
  have hYK : ∀ y ∈ Y, y ∉ K := fun y hy => (hYmajor y hy).1
  have hRR := leap_of_odd_track_complete_ends G hG phi Y hYanti hYK T1 hT1track hT1five hT1par
    hT1first hT1last hT1internal
  obtain ⟨hP5, alpha, haY, beta, hbY, hleap⟩ := hRR.resolve_right (by
    rintro ⟨h3, -⟩
    rw [trackRung_pathLength, pathLength] at h3
    simp only [T1, List.length_cons, List.length_append, List.length_nil] at h3
    simp only [pathLength] at hLong
    omega)
  obtain ⟨haP, hbP⟩ := leap_hung_track_edges phi hBp hBp2
    T1 hT1def hT1track hleap
  obtain ⟨-, -, hab, hnadj, -⟩ := id hleap
  refine ⟨alpha, haY, beta, hbY, hab, hnadj, haP, hbP, fun e he heB => ?_⟩
  exact no_common_neighbor_on_disjoint_track hG phi hBp hBp2
    T1 hT1def hT1track hP5 (by
      rw [trackRung_pathLength, pathLength]
      obtain ⟨k, hk⟩ := hevenP
      simp only [pathLength] at hk
      simp only [T1, List.length_cons, List.length_append, List.length_nil]
      exact ⟨k, by omega⟩)
    hdisjPQ (hYmajor alpha haY).1 (hYmajor beta hbY).1 hleap he heB

/-- Hang the cycle edges `s(w₂, w₃)` and `s(w₄, w₁)` on the two ends of `Bq`. Let `alpha, beta` in
`Y` be distinct and nonadjacent, with no common neighbour on `Bq`, and let `alpha` see the last edge
of `Bq`. Then on `Bq` the vertex `alpha` sees only the last edge and `beta` only the first edge. -/
private theorem second_track_edges_of_leap
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (phi : H.lineGraph ≃g G.induce K)
    {Y : Set V} (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K phi y)
    {w₁ w₂ w₃ w₄ : Fin n} (h24 : w₂ ≠ w₄) (hc₂ : H.Adj w₂ w₃) (hc₄ : H.Adj w₄ w₁)
    {Bq : List (Fin n)} (hBq : IsTrackFrom H Bq w₃ w₁) (hBq2 : 2 ≤ Bq.length)
    (hlenQ : 2 ≤ pathLength Bq) (hevenQ : Even (pathLength Bq))
    (havoidQ : ∀ z ∈ Bq, z ≠ w₂ ∧ z ≠ w₄)
    (hbX : s(w₂, w₃) ∈ completeEdges G H K phi Y)
    (hdX : s(w₄, w₁) ∈ completeEdges G H K phi Y)
    {alpha beta : V} (haY : alpha ∈ Y) (hbY : beta ∈ Y) (hab : alpha ≠ beta)
    (hnadj : ¬ G.Adj alpha beta)
    (haLast : ∀ he : s(Bq[Bq.length - 2]'(by omega), Bq[Bq.length - 1]'(by omega)) ∈
        H.edgeSet,
      G.Adj alpha
        (↑(phi ⟨s(Bq[Bq.length - 2]'(by omega), Bq[Bq.length - 1]'(by omega)), he⟩) : V))
    (hNoCommon : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges Bq →
      ¬ (G.Adj alpha (↑(phi ⟨e, he⟩) : V) ∧ G.Adj beta (↑(phi ⟨e, he⟩) : V))) :
    (∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges Bq →
      (G.Adj alpha (↑(phi ⟨e, he⟩) : V) ↔
        e = s(Bq[Bq.length - 2]'(by omega), Bq[Bq.length - 1]'(by omega)))) ∧
    (∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges Bq →
      (G.Adj beta (↑(phi ⟨e, he⟩) : V) ↔ e = s(Bq[0]'(by omega), Bq[1]'(by omega)))) := by
  have hT2 := hang_track hBq hc₂ hc₄.symm
    (fun hw => (havoidQ w₂ hw).1 rfl) (fun hw => (havoidQ w₄ hw).2 rfl) h24
  let T2 := w₂ :: (Bq ++ [w₄])
  have hT2def : T2 = w₂ :: (Bq ++ [w₄]) := rfl
  have hT2track : IsTrackList H T2 := hT2.1.1
  have hT2len : T2.length = Bq.length + 2 := hT2.2.1
  have hT2five : 5 ≤ T2.length := by simp only [pathLength] at hlenQ; omega
  have hT2par : T2.length % 2 = 1 := by
    obtain ⟨k, hk⟩ := hevenQ
    simp only [pathLength] at hk
    omega
  have hhangQ := hang_edges (u := w₂) (v := w₄) hBq hBq2
  have hpairY : ∀ z ∈ ({alpha, beta} : Set V), z ∈ Y := by
    intro z hz
    rcases hz with h | h
    · exact h ▸ haY
    · exact h ▸ hbY
  have hcomplete_mono : ∀ e, e ∈ completeEdges G H K phi Y →
      e ∈ completeEdges G H K phi ({alpha, beta} : Set V) := by
    rintro e ⟨he, hc⟩
    exact ⟨he, fun z hz => hc z (hpairY z hz)⟩
  have hT2first : s(T2[0]'(by omega), T2[1]'(by omega)) ∈
      completeEdges G H K phi ({alpha, beta} : Set V) := by
    dsimp only [T2]
    rw [hhangQ.1]
    exact hcomplete_mono _ hbX
  have hT2last : s(T2[T2.length - 2]'(by omega), T2[T2.length - 1]'(by omega)) ∈
      completeEdges G H K phi ({alpha, beta} : Set V) := by
    dsimp only [T2]
    rw [hhangQ.2.1, Sym2.eq_swap]
    exact hcomplete_mono _ hdX
  have hT2internal : ∀ i : ℕ, 1 ≤ i → ∀ hi : i + 2 < T2.length,
      s(T2[i]'(by omega), T2[i + 1]'(by omega)) ∉
        completeEdges G H K phi ({alpha, beta} : Set V) := by
    intro i hi1 hi hcomp
    dsimp only [T2] at hcomp
    rw [hhangQ.2.2 i hi1 (by simpa [T2] using hi)] at hcomp
    obtain ⟨he, hc⟩ := hcomp
    have heB : s(Bq[i - 1]'(by omega), Bq[i]'(by omega)) ∈ trackEdges Bq := by
      refine ⟨i - 1, ?_, ?_⟩
      · have hilen : i + 2 < Bq.length + 2 := by simpa [T2] using hi
        omega
      apply congrArg (fun z => s(Bq[i - 1]'(by omega), z))
      apply getElem_eq_of_index_eq
      omega
    exact hNoCommon _ he heB ⟨(hc alpha (by simp)).symm, (hc beta (by simp)).symm⟩
  have hpairAnti : AnticonnectedSet G ({alpha, beta} : Set V) := by
    apply (SimpleGraph.induce_pair_connected_of_adj (G := Gᶜ) ?_).preconnected
    rw [SimpleGraph.compl_adj]
    exact ⟨hab, hnadj⟩
  exact second_hung_track_edges G hG phi hBq hBq2
    T2 hT2def hT2track hT2five hT2par alpha beta hab (hYmajor alpha haY).1
    (hYmajor beta hbY).1 hpairAnti hT2first hT2last hT2internal haLast hNoCommon


/-- Assembles the fifth disjunct of `MajorAttachmentOutcome` once the leap vertices `alpha, beta`
and their exact edge neighbourhoods on `Bp`, `Bq`, and the four-cycle are established. -/
private theorem outcome_of_four_cycle_leap
    {V : Type*} {G : SimpleGraph V} {m : ℕ} {J : SimpleGraph (Fin m)}
    {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    {phi : H.lineGraph ≃g G.induce K} {Y : Set V}
    (hJiso : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    {w₁ w₂ w₃ w₄ : Fin n} (hnd : [w₁, w₂, w₃, w₄].Nodup)
    (hbv : branchVertices H = ({w₁, w₂, w₃, w₄} : Set (Fin n)))
    (hc₁ : H.Adj w₁ w₂) (hc₂ : H.Adj w₂ w₃) (hc₃ : H.Adj w₃ w₄) (hc₄ : H.Adj w₄ w₁)
    {Bp Bq : List (Fin n)} (hBp2 : 2 ≤ Bp.length) (hBq2 : 2 ≤ Bq.length)
    (havoidP : ∀ z ∈ Bp, z ≠ w₁ ∧ z ≠ w₃) (havoidQ : ∀ z ∈ Bq, z ≠ w₂ ∧ z ≠ w₄)
    (hedges : H.edgeSet =
      ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} :
        Set (Sym2 (Fin n))) ∪ trackEdges Bp ∪ trackEdges Bq)
    (hbX : s(w₂, w₃) ∈ completeEdges G H K phi Y)
    (hdX : s(w₄, w₁) ∈ completeEdges G H K phi Y)
    {alpha beta : V} (haY : alpha ∈ Y) (hbY : beta ∈ Y) (hnadj : ¬ G.Adj alpha beta)
    {p r q s' : Sym2 (Fin n)}
    (hpdef : p = s(Bp[0]'(by omega), Bp[1]'(by omega)))
    (hrdef : r = s(Bp[Bp.length - 2]'(by omega), Bp[Bp.length - 1]'(by omega)))
    (hqdef : q = s(Bq[0]'(by omega), Bq[1]'(by omega)))
    (hsdef : s' = s(Bq[Bq.length - 2]'(by omega), Bq[Bq.length - 1]'(by omega)))
    (hpB : p ∈ trackEdges Bp) (hrB : r ∈ trackEdges Bp)
    (hqB : q ∈ trackEdges Bq) (hsB : s' ∈ trackEdges Bq)
    (hpE : p ∈ H.edgeSet) (hrE : r ∈ H.edgeSet) (hqE : q ∈ H.edgeSet) (hsE : s' ∈ H.edgeSet)
    (hpInc : p ∈ H.incidenceSet w₂) (hrInc : r ∈ H.incidenceSet w₄)
    (hqInc : q ∈ H.incidenceSet w₃) (hsInc : s' ∈ H.incidenceSet w₁)
    (hpa : p ≠ s(w₁, w₂)) (hqc : q ≠ s(w₃, w₄)) (hsb : s' ≠ s(w₁, w₂))
    (haP : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges Bp →
      (G.Adj alpha (↑(phi ⟨e, he⟩) : V) ↔ e = s(Bp[0]'(by omega), Bp[1]'(by omega))))
    (hbP : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges Bp →
      (G.Adj beta (↑(phi ⟨e, he⟩) : V) ↔
        e = s(Bp[Bp.length - 2]'(by omega), Bp[Bp.length - 1]'(by omega))))
    (haQ : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges Bq →
      (G.Adj alpha (↑(phi ⟨e, he⟩) : V) ↔
        e = s(Bq[Bq.length - 2]'(by omega), Bq[Bq.length - 1]'(by omega))))
    (hbQ : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges Bq →
      (G.Adj beta (↑(phi ⟨e, he⟩) : V) ↔ e = s(Bq[0]'(by omega), Bq[1]'(by omega))))
    (haS : G.Adj alpha (↑(phi ⟨s', hsE⟩) : V))
    (hbetaA : G.Adj beta (↑(phi ⟨s(w₁, w₂), (SimpleGraph.mem_edgeSet H).mpr hc₁⟩) : V))
    (halphaC : G.Adj alpha (↑(phi ⟨s(w₃, w₄), (SimpleGraph.mem_edgeSet H).mpr hc₃⟩) : V)) :
    MajorAttachmentOutcome G m J n H K phi Y := by
  have hdeg : DegenerateAppearance J H := Or.inl ⟨hJiso,
    w₁, w₂, w₃, w₄, hnd, hc₁, hc₂, hc₃, hc₄, by rw [hbv]⟩
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hJiso, hdeg, beta, hbY, alpha, haY,
    (fun h => hnadj h.symm), w₁, w₂, w₃, w₄, s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁),
    p, q, r, s', hnd, hbv, hc₁, hc₂, hc₃, hc₄, rfl, rfl, rfl, rfl, hpInc, hpa, ?_, hqInc, ?_,
    hqc, hrInc, ?_, ?_, hsInc, ?_, hsb, ?_, ?_, ?_, ?_⟩)))
  · intro h; exact trackEdge_avoids (fun hw => (havoidP w₃ hw).2 rfl) hpB (h ▸ by simp)
  · intro h; exact trackEdge_avoids (fun hw => (havoidQ w₂ hw).1 rfl) hqB (h ▸ by simp)
  · intro h; exact trackEdge_avoids (fun hw => (havoidP w₃ hw).2 rfl) hrB (h ▸ by simp)
  · intro h; exact trackEdge_avoids (fun hw => (havoidP w₁ hw).1 rfl) hrB (h ▸ by simp)
  · intro h; exact trackEdge_avoids (fun hw => (havoidQ w₄ hw).2 rfl) hsB (h ▸ by simp)
  · intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(SimpleGraph.mem_edgeSet H).mpr hc₁, hbetaA⟩
    · obtain ⟨he, hc⟩ := hbX; exact ⟨he, (hc beta hbY).symm⟩
    · obtain ⟨he, hc⟩ := hdX; exact ⟨he, (hc beta hbY).symm⟩
    · exact ⟨hqE, (hbQ e hqE hqB).mpr hqdef⟩
    · exact ⟨hrE, (hbP e hrE hrB).mpr hrdef⟩
  · rintro e ⟨he, hadj⟩
    rw [hedges] at he
    rcases he with (he | he) | he
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp
    · have heq : e = r := ((hbP e _ he).mp hadj).trans hrdef.symm
      simp [heq]
    · have heq : e = q := ((hbQ e _ he).mp hadj).trans hqdef.symm
      simp [heq]
  · intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨he, hc⟩ := hbX; exact ⟨he, (hc alpha haY).symm⟩
    · exact ⟨(SimpleGraph.mem_edgeSet H).mpr hc₃, halphaC⟩
    · obtain ⟨he, hc⟩ := hdX; exact ⟨he, (hc alpha haY).symm⟩
    · exact ⟨hpE, (haP e hpE hpB).mpr hpdef⟩
    · exact ⟨hsE, haS⟩
  · rintro e ⟨he, hadj⟩
    rw [hedges] at he
    rcases he with (he | he) | he
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp
    · have heq : e = p := ((haP e _ he).mp hadj).trans hpdef.symm
      simp [heq]
    · have heq : e = s' := ((haQ e _ he).mp hadj).trans hsdef.symm
      simp [heq]

/-- In the oriented four-cycle case with `4 ≤ pathLength Bp`, `w₁w₂ ∈ XA`, and the first edge of
`Bp` in `XB`, the leap on `Bp` forces the fifth disjunct of `MajorAttachmentOutcome`. -/
private theorem canonical_long_oriented
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m))
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (phi : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K phi y)
    (yB : V)
    (XA XB : Set (Sym2 (Fin n)))
    (hXBdef : XB = extraEdges G H K phi Y yB)
    (hdisjAB : Disjoint XA XB)
    (hsatA : SaturatesLineGraph H (completeEdges G H K phi Y ∪ XA))
    (hsatB : SaturatesLineGraph H (completeEdges G H K phi Y ∪ XB))
    (hJiso : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (w₁ w₂ w₃ w₄ : Fin n) (hnd : [w₁, w₂, w₃, w₄].Nodup)
    (hbv : branchVertices H = ({w₁, w₂, w₃, w₄} : Set (Fin n)))
    (hc₁ : H.Adj w₁ w₂) (hc₂ : H.Adj w₂ w₃)
    (hc₃ : H.Adj w₃ w₄) (hc₄ : H.Adj w₄ w₁)
    (Bp Bq : List (Fin n))
    (hBp : IsTrackFrom H Bp w₂ w₄) (hBq : IsTrackFrom H Bq w₃ w₁)
    (hlenP : 2 ≤ pathLength Bp) (hlenQ : 2 ≤ pathLength Bq)
    (hevenP : Even (pathLength Bp)) (hevenQ : Even (pathLength Bq))
    (hdisjPQ : ∀ z ∈ Bp, z ∉ Bq)
    (havoidP : ∀ z ∈ Bp, z ≠ w₁ ∧ z ≠ w₃)
    (havoidQ : ∀ z ∈ Bq, z ≠ w₂ ∧ z ≠ w₄)
    (hedges : H.edgeSet =
      ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} :
        Set (Sym2 (Fin n))) ∪ trackEdges Bp ∪ trackEdges Bq)
    (hLong : 4 ≤ pathLength Bp)
    (hXC : completeEdges G H K phi Y ⊆
      ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} :
        Set (Sym2 (Fin n))))
    (haNotX : s(w₁, w₂) ∉ completeEdges G H K phi Y)
    (hbX : s(w₂, w₃) ∈ completeEdges G H K phi Y)
    (hdX : s(w₄, w₁) ∈ completeEdges G H K phi Y)
    (haXA : s(w₁, w₂) ∈ XA)
    (hpXB : s(Bp[0]'(by
        simp only [pathLength] at hlenP; omega), Bp[1]'(by
        simp only [pathLength] at hlenP; omega)) ∈ XB) :
    MajorAttachmentOutcome G m J n H K phi Y := by
  classical
  have hBp2 : 2 ≤ Bp.length := by simp only [pathLength] at hlenP; omega
  have hBq2 : 2 ≤ Bq.length := by simp only [pathLength] at hlenQ; omega
  let p := s(Bp[0]'(by omega), Bp[1]'(by omega))
  let r := s(Bp[Bp.length - 2]'(by omega), Bp[Bp.length - 1]'(by omega))
  let q := s(Bq[0]'(by omega), Bq[1]'(by omega))
  let s' := s(Bq[Bq.length - 2]'(by omega), Bq[Bq.length - 1]'(by omega))
  have hrnorm : s(Bp[Bp.length - 2]'(by omega), Bp[Bp.length - 2 + 1]'(by omega)) = r :=
    congrArg (fun z => s(Bp[Bp.length - 2]'(by omega), z)) (getElem_eq_of_index_eq Bp (by
        omega) _ _)
  have hsnorm : s(Bq[Bq.length - 2]'(by omega), Bq[Bq.length - 2 + 1]'(by omega)) = s' :=
    congrArg (fun z => s(Bq[Bq.length - 2]'(by omega), z)) (getElem_eq_of_index_eq Bq (by
        omega) _ _)
  have hpB : p ∈ trackEdges Bp := ⟨0, by omega, rfl⟩
  have hrB : r ∈ trackEdges Bp := ⟨Bp.length - 2, by omega, hrnorm.symm⟩
  have hqB : q ∈ trackEdges Bq := ⟨0, by omega, rfl⟩
  have hsB : s' ∈ trackEdges Bq := ⟨Bq.length - 2, by omega, hsnorm.symm⟩
  have hpE : p ∈ H.edgeSet := trackEdge_mem_edgeSet hBp.isTrackList 0 (by omega)
  have hrE : r ∈ H.edgeSet := by
    have h := trackEdge_mem_edgeSet hBp.isTrackList (Bp.length - 2) (by omega); rwa [hrnorm] at h
  have hqE : q ∈ H.edgeSet := trackEdge_mem_edgeSet hBq.isTrackList 0 (by omega)
  have hsE : s' ∈ H.edgeSet := by
    have h := trackEdge_mem_edgeSet hBq.isTrackList (Bq.length - 2) (by omega); rwa [hsnorm] at h
  have h13 : w₁ ≠ w₃ := by rintro rfl; simp at hnd
  have h24 : w₂ ≠ w₄ := by rintro rfl; simp at hnd
  have hpInc : p ∈ H.incidenceSet w₂ :=
    ⟨hpE, Sym2.mem_iff.mpr (Or.inl (getElem_zero_of_head? hBp.head?_eq (by omega)).symm)⟩
  have hrInc : r ∈ H.incidenceSet w₄ :=
    ⟨hrE, Sym2.mem_iff.mpr (Or.inr (getElem_last_of_getLast? hBp.getLast?_eq (by omega)).symm)⟩
  have hqInc : q ∈ H.incidenceSet w₃ :=
    ⟨hqE, Sym2.mem_iff.mpr (Or.inl (getElem_zero_of_head? hBq.head?_eq (by omega)).symm)⟩
  have hsInc : s' ∈ H.incidenceSet w₁ :=
    ⟨hsE, Sym2.mem_iff.mpr (Or.inr (getElem_last_of_getLast? hBq.getLast?_eq (by omega)).symm)⟩
  have hBpNotX : ∀ e ∈ trackEdges Bp, e ∉ completeEdges G H K phi Y := fun e he =>
    trackEdge_not_mem_of_avoid (fun e he => (mem_or_mem_of_mem_four_cycle (hXC he)).1)
      (fun hw => (havoidP w₁ hw).1 rfl) (fun hw => (havoidP w₃ hw).2 rfl) he
  have hsNotX : s' ∉ completeEdges G H K phi Y :=
    trackEdge_not_mem_of_avoid (fun e he => (mem_or_mem_of_mem_four_cycle (hXC he)).2)
      (fun hw => (havoidQ w₂ hw).1 rfl) (fun hw => (havoidQ w₄ hw).2 rfl) hsB
  have haInc1 : s(w₁, w₂) ∈ H.incidenceSet w₁ := ⟨(SimpleGraph.mem_edgeSet H).mpr hc₁, by simp⟩
  have haInc2 : s(w₁, w₂) ∈ H.incidenceSet w₂ := ⟨(SimpleGraph.mem_edgeSet H).mpr hc₁, by simp⟩
  have hcInc3 : s(w₃, w₄) ∈ H.incidenceSet w₃ := ⟨(SimpleGraph.mem_edgeSet H).mpr hc₃, by simp⟩
  have hpa : p ≠ s(w₁, w₂) := fun h =>
    trackEdge_avoids (fun hw => (havoidP w₁ hw).1 rfl) hpB (h ▸ by simp)
  have hsb : s' ≠ s(w₁, w₂) := fun h =>
    trackEdge_avoids (fun hw => (havoidQ w₂ hw).1 rfl) hsB (h ▸ by simp)
  have hsXB : s' ∈ XB :=
    (split_two_extra (by rw [hbv]; simp) hsatA hsatB hdisjAB
      haInc1 hsInc hsb.symm haNotX hsNotX).elim (·.2)
      (fun h => (Set.disjoint_left.mp hdisjAB haXA h.1).elim)
  obtain ⟨alpha, haY, beta, hbY, hab, hnadj, haP, hbP, hNoCommon⟩ :=
    exists_leap_on_first_track hG phi hYanti hYmajor h13 hc₂ hc₄ hBp hBp2 hevenP hLong hdisjPQ
      havoidP hBpNotX hbX hdX
  have hbNotP : ¬ G.Adj beta (↑(phi ⟨p, hpE⟩) : V) := fun hadj => by
    have hi := (track_edge_injective hBp.nodup (show 0 + 1 < Bp.length by omega)
      (show Bp.length - 2 + 1 < Bp.length by omega)).mp
      (((hbP p hpE hpB).mp hadj).trans hrnorm.symm)
    simp only [pathLength] at hLong; omega
  have hbeta : beta = yB := by
    by_contra hne; rw [hXBdef, extraEdges] at hpXB
    exact hbNotP (hpXB.1.2 beta ⟨hbY, hne⟩).symm
  have haS : G.Adj alpha (↑(phi ⟨s', hsE⟩) : V) := by
    rw [hXBdef, extraEdges] at hsXB
    exact (hsXB.1.2 alpha ⟨haY, fun h => hab (h.trans hbeta.symm)⟩).symm
  obtain ⟨haQ, hbQ⟩ := second_track_edges_of_leap hG phi hYmajor h24 hc₂ hc₄ hBq hBq2 hlenQ
    hevenQ havoidQ hbX hdX haY hbY hab hnadj
    (fun he => by
      have heq : (⟨s', hsE⟩ : ↑H.edgeSet) =
          ⟨s(Bq[Bq.length - 2]'(by omega), Bq[Bq.length - 1]'(by omega)), he⟩ := Subtype.ext rfl
      simpa [s'] using congrArg (fun z : ↑H.edgeSet => (↑(phi z) : V)) heq ▸ haS)
    hNoCommon
  have hbetaA : G.Adj beta (↑(phi ⟨s(w₁, w₂), haInc2.1⟩) : V) := by
    by_contra hn
    exact hpa ((hYmajor beta hbY).2 w₂ (by rw [hbv]; simp)
      ⟨hpInc, fun ⟨_, hadj⟩ => hbNotP (by simpa only using hadj)⟩
      ⟨haInc2, fun ⟨_, hadj⟩ => hn (by simpa only using hadj)⟩)
  have hqc : q ≠ s(w₃, w₄) := fun h =>
    trackEdge_avoids (fun hw => (havoidQ w₄ hw).2 rfl) hqB (h ▸ by simp)
  have halphaC : G.Adj alpha (↑(phi ⟨s(w₃, w₄), hcInc3.1⟩) : V) := by
    by_contra hn
    refine hqc ((hYmajor alpha haY).2 w₃ (by rw [hbv]; simp)
      ⟨hqInc, fun ⟨he, hadj⟩ => ?_⟩ ⟨hcInc3, fun ⟨_, hadj⟩ => hn (by simpa only using hadj)⟩)
    have hi := (track_edge_injective hBq.nodup (show 0 + 1 < Bq.length by omega)
      (show Bq.length - 2 + 1 < Bq.length by omega)).mp
      (((haQ q he hqB).mp hadj).trans hsnorm.symm)
    simp only [pathLength] at hlenQ; omega
  exact outcome_of_four_cycle_leap hJiso hnd hbv hc₁ hc₂ hc₃ hc₄ hBp2 hBq2 havoidP havoidQ hedges
    hbX hdX haY hbY hnadj rfl rfl rfl rfl hpB hrB hqB hsB hpE hrE hqE hsE hpInc hrInc hqInc hsInc
    hpa hqc hsb haP hbP haQ hbQ haS hbetaA halphaC

/-- Orient the two extra-edge sets at the missing cycle edge, then invoke
`canonical_long_oriented`. -/
private theorem canonical_long
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m))
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (phi : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K phi y)
    (hmin : ∀ Y₀ : Set V, Y₀ ⊂ Y → AnticonnectedSet G Y₀ →
      SaturatesLineGraph H (completeEdges G H K phi Y₀))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ z : V, z ∈ Q ↔ z ∈ Y) (hy : y₁ ≠ y₂)
    (hJiso : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (w₁ w₂ w₃ w₄ : Fin n) (hnd : [w₁, w₂, w₃, w₄].Nodup)
    (hbv : branchVertices H = ({w₁, w₂, w₃, w₄} : Set (Fin n)))
    (hc₁ : H.Adj w₁ w₂) (hc₂ : H.Adj w₂ w₃)
    (hc₃ : H.Adj w₃ w₄) (hc₄ : H.Adj w₄ w₁)
    (Bp Bq : List (Fin n))
    (hBp : IsTrackFrom H Bp w₂ w₄) (hBq : IsTrackFrom H Bq w₃ w₁)
    (hlenP : 2 ≤ pathLength Bp) (hlenQ : 2 ≤ pathLength Bq)
    (hevenP : Even (pathLength Bp)) (hevenQ : Even (pathLength Bq))
    (hdisjPQ : ∀ z ∈ Bp, z ∉ Bq)
    (havoidP : ∀ z ∈ Bp, z ≠ w₁ ∧ z ≠ w₃)
    (havoidQ : ∀ z ∈ Bq, z ≠ w₂ ∧ z ≠ w₄)
    (hedges : H.edgeSet =
      ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} :
        Set (Sym2 (Fin n))) ∪ trackEdges Bp ∪ trackEdges Bq)
    (hLong : 4 ≤ pathLength Bp)
    (hXC : completeEdges G H K phi Y ⊆
      ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} :
        Set (Sym2 (Fin n))))
    (haNotX : s(w₁, w₂) ∉ completeEdges G H K phi Y)
    (hbX : s(w₂, w₃) ∈ completeEdges G H K phi Y)
    (hdX : s(w₄, w₁) ∈ completeEdges G H K phi Y) :
    MajorAttachmentOutcome G m J n H K phi Y := by
  classical
  let X₁ := extraEdges G H K phi Y y₁
  let X₂ := extraEdges G H K phi Y y₂
  obtain ⟨-, -, -, -, -, hdisj₁₂, hsat₁, hsat₂⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K phi Y hmin y₁ y₂ Q hQ hQY hy
  have hBp2 : 2 ≤ Bp.length := by simp only [pathLength] at hlenP; omega
  let p := s(Bp[0]'(by omega), Bp[1]'(by omega))
  have hpE : p ∈ H.edgeSet := by
    dsimp only [p]
    exact trackEdge_mem_edgeSet hBp.isTrackList 0 (by omega)
  have hpB : p ∈ trackEdges Bp := ⟨0, by omega, rfl⟩
  have hpInc : p ∈ H.incidenceSet w₂ := by
    refine ⟨hpE, ?_⟩
    dsimp only [p]
    simp only [Sym2.mem_iff]
    exact Or.inl (getElem_zero_of_head? hBp.head?_eq (by omega)).symm
  have hpa : p ≠ s(w₁, w₂) := by
    intro h
    have hw1 : w₁ ∉ p := trackEdge_avoids (fun hw => (havoidP w₁ hw).1 rfl) hpB
    exact hw1 (h ▸ (by simp))
  have hpNotX : p ∉ completeEdges G H K phi Y :=
    trackEdge_not_mem_of_avoid (fun e he => (mem_or_mem_of_mem_four_cycle (hXC he)).1)
      (fun hw => (havoidP w₁ hw).1 rfl) (fun hw => (havoidP w₃ hw).2 rfl) hpB
  have haInc : s(w₁, w₂) ∈ H.incidenceSet w₂ :=
    ⟨(SimpleGraph.mem_edgeSet H).mpr hc₁, by simp⟩
  rcases split_two_extra (by rw [hbv]; simp) hsat₁ hsat₂ hdisj₁₂
    haInc hpInc hpa.symm haNotX hpNotX with h | h
  · exact canonical_long_oriented G hG m J n H K phi Y hYanti hYmajor
      y₂ X₁ X₂ rfl hdisj₁₂ hsat₁ hsat₂ hJiso
      w₁ w₂ w₃ w₄ hnd hbv hc₁ hc₂ hc₃ hc₄ Bp Bq hBp hBq hlenP hlenQ
      hevenP hevenQ hdisjPQ havoidP havoidQ hedges hLong hXC haNotX hbX hdX h.1 h.2
  · exact canonical_long_oriented G hG m J n H K phi Y hYanti hYmajor
      y₁ X₂ X₁ rfl hdisj₁₂.symm hsat₂ hsat₁ hJiso
      w₁ w₂ w₃ w₄ hnd hbv hc₁ hc₂ hc₃ hc₄ Bp Bq hBp hBq hlenP hlenQ
      hevenP hevenQ hdisjPQ havoidP havoidQ hedges hLong hXC haNotX hbX hdX h.1 h.2

/-- Reflecting a four-cycle preserves nodupness, its vertex set, and its edge set. -/
private theorem reflect_four_cycle {α : Type*} {w₁ w₂ w₃ w₄ : α}
    (hnd : [w₁, w₂, w₃, w₄].Nodup) :
    [w₂, w₁, w₄, w₃].Nodup ∧
      ({w₁, w₂, w₃, w₄} : Set α) = {w₂, w₁, w₄, w₃} ∧
      ({s(w₂, w₁), s(w₁, w₄), s(w₄, w₃), s(w₃, w₂)} : Set (Sym2 α)) =
        {s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false,
    List.nodup_nil, not_false_eq_true, and_true] at hnd ⊢
  refine ⟨?_, ?_, ?_⟩
  · rcases hnd with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
    exact ⟨⟨Ne.symm h12, h24, h23⟩, ⟨h14, h13⟩, Ne.symm h34⟩
  · ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · ext e
    have e21 : s(w₂, w₁) = s(w₁, w₂) := Sym2.eq_swap
    have e14 : s(w₁, w₄) = s(w₄, w₁) := Sym2.eq_swap
    have e43 : s(w₄, w₃) = s(w₃, w₄) := Sym2.eq_swap
    have e32 : s(w₃, w₂) = s(w₂, w₃) := Sym2.eq_swap
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e21, e14, e43, e32]
    tauto

/-- Suppose the branch-vertices `w₁, w₂, w₃, w₄` of `H` form a four-cycle, all `Y`-complete edges
lie on it, `w₁w₂` is not `Y`-complete, and `w₂w₃` and `w₄w₁` are. Then `MajorAttachmentOutcome`
holds. -/
theorem majorAttachmentOutcome_of_missing_cycle_edge
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m))
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (phi : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K phi y)
    (hmin : ∀ Y₀ : Set V, Y₀ ⊂ Y → AnticonnectedSet G Y₀ →
      SaturatesLineGraph H (completeEdges G H K phi Y₀))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ z : V, z ∈ Q ↔ z ∈ Y) (hy : y₁ ≠ y₂)
    (hJiso : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (hsub4 : IsSubdivision (⊤ : SimpleGraph (Fin 4)) H) (hbip : H.IsBipartite)
    (w₁ w₂ w₃ w₄ : Fin n) (hnd : [w₁, w₂, w₃, w₄].Nodup)
    (hbv : branchVertices H = ({w₁, w₂, w₃, w₄} : Set (Fin n)))
    (hc₁ : H.Adj w₁ w₂) (hc₂ : H.Adj w₂ w₃)
    (hc₃ : H.Adj w₃ w₄) (hc₄ : H.Adj w₄ w₁)
    (hXC : completeEdges G H K phi Y ⊆
      ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} :
        Set (Sym2 (Fin n))))
    (haNotX : s(w₁, w₂) ∉ completeEdges G H K phi Y)
    (hbX : s(w₂, w₃) ∈ completeEdges G H K phi Y)
    (hdX : s(w₄, w₁) ∈ completeEdges G H K phi Y) :
    MajorAttachmentOutcome G m J n H K phi Y := by
  classical
  obtain ⟨Bp, Bq, hBp, hBq, hlenP, hlenQ, hevenP, hevenQ, hdisjPQ,
      havoidP, havoidQ, hedges⟩ :=
    k4_structure hsub4 hbip w₁ w₂ w₃ w₄ hnd hbv hc₁ hc₂ hc₃ hc₄
  by_cases hp2 : pathLength Bp = 2
  · by_cases hq2 : pathLength Bq = 2
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hJiso,
        card_six_of_short_diagonals hsub4 w₁ w₂ w₃ w₄ hnd
          Bp Bq hBp hBq hp2 hq2 hdisjPQ havoidP havoidQ hedges⟩)))
    · have hLongQ : 4 ≤ pathLength Bq := by
        obtain ⟨k, hk⟩ := hevenQ
        omega
      obtain ⟨hnd', hverts, hcycle⟩ := reflect_four_cycle hnd
      have hbv' : branchVertices H = ({w₂, w₁, w₄, w₃} : Set (Fin n)) := hbv.trans hverts
      have hP' : IsTrackFrom H Bq.reverse w₁ w₃ :=
        isTrackFrom_reverse hBq
      have hQ' : IsTrackFrom H Bp.reverse w₄ w₂ :=
        isTrackFrom_reverse hBp
      have hdisj' : ∀ z ∈ Bq.reverse, z ∉ Bp.reverse := by
        intro z hzQ hzP
        rw [List.mem_reverse] at hzQ hzP
        exact hdisjPQ z hzP hzQ
      have hAvoidP' : ∀ z ∈ Bq.reverse, z ≠ w₂ ∧ z ≠ w₄ := by
        intro z hz
        rw [List.mem_reverse] at hz
        exact havoidQ z hz
      have hAvoidQ' : ∀ z ∈ Bp.reverse, z ≠ w₁ ∧ z ≠ w₃ := by
        intro z hz
        rw [List.mem_reverse] at hz
        exact havoidP z hz
      have hedges' : H.edgeSet =
          ({s(w₂, w₁), s(w₁, w₄), s(w₄, w₃), s(w₃, w₂)} :
            Set (Sym2 (Fin n))) ∪ trackEdges Bq.reverse ∪ trackEdges Bp.reverse := by
        rw [hcycle, trackEdges_reverse,
          trackEdges_reverse, hedges, Set.union_right_comm]
      have hXC' : completeEdges G H K phi Y ⊆
          ({s(w₂, w₁), s(w₁, w₄), s(w₄, w₃), s(w₃, w₂)} :
            Set (Sym2 (Fin n))) := by
        rw [hcycle]
        exact hXC
      have hlenQ' : 2 ≤ pathLength Bq.reverse := by
        simpa only [pathLength, List.length_reverse] using hlenQ
      have hlenP' : 2 ≤ pathLength Bp.reverse := by
        simpa only [pathLength, List.length_reverse] using hlenP
      have hevenQ' : Even (pathLength Bq.reverse) := by
        simpa only [pathLength, List.length_reverse] using hevenQ
      have hevenP' : Even (pathLength Bp.reverse) := by
        simpa only [pathLength, List.length_reverse] using hevenP
      have hLongQ' : 4 ≤ pathLength Bq.reverse := by
        simpa only [pathLength, List.length_reverse] using hLongQ
      exact canonical_long G hG m J n H K phi Y hYanti hYmajor hmin y₁ y₂ Q hQ hQY hy
        hJiso w₂ w₁ w₄ w₃ hnd' hbv' hc₁.symm hc₄.symm hc₃.symm hc₂.symm
        Bq.reverse Bp.reverse hP' hQ' hlenQ' hlenP' hevenQ' hevenP'
        hdisj' hAvoidP' hAvoidQ' hedges' hLongQ' hXC'
        (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
  · have hLongP : 4 ≤ pathLength Bp := by
      obtain ⟨k, hk⟩ := hevenP
      omega
    exact canonical_long G hG m J n H K phi Y hYanti hYmajor hmin y₁ y₂ Q hQ hQY hy
      hJiso w₁ w₂ w₃ w₄ hnd hbv hc₁ hc₂ hc₃ hc₄ Bp Bq hBp hBq hlenP hlenQ
      hevenP hevenQ hdisjPQ havoidP havoidQ hedges hLongP hXC haNotX hbX hdX

end PaperLib.PerfectGraph
