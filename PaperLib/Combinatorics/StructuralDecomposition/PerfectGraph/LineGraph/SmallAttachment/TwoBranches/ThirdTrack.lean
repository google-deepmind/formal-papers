/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.Connectivity.TrackConcat
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# The third track to the second branch

This file builds the track that leaves the cycle at a vertex `w`, reaches the second branch, and
then runs along it until it first meets an attachment of `p₂`. It stops there, so that `p₂` sees the
rung of the track exactly once, at its far end.

## Main results

* `exists_third_track_any`: a track to the second branch that stops at the first edge `p₂` sees

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W : Type*} [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}

omit [DecidableEq W] in
/-- Truncating a track at the first edge whose image in `L(H)` is adjacent to `p₂` gives a prefix
track whose rung has `p₂` adjacent only to its last vertex. -/
private theorem truncate_track_at_first_adj (φ : H.lineGraph ≃g G.induce K) {p₂ : V}
    {Tf : List W} {w : W} (hTf : IsTrackList H Tf) (hTf0 : Tf.head? = some w)
    (hex : ∃ (m : ℕ) (hm : m + 1 < Tf.length),
      G.Adj p₂ (↑(φ ⟨s(Tf[m]'(by omega), Tf[m + 1]'hm), trackEdge_mem_edgeSet hTf m hm⟩) : V)) :
    ∃ (T : List W) (hT : IsTrackList H T), 2 ≤ T.length ∧ T.head? = some w ∧
      (∀ z ∈ T, z ∈ Tf) ∧
      ∃ zl, (trackRung φ T hT).getLast? = some zl ∧
        ∀ z ∈ trackRung φ T hT, (G.Adj p₂ z ↔ z = zl) := by
  classical
  set Q : ℕ → Prop := fun i => ∃ hi : i + 1 < Tf.length,
    G.Adj p₂ (↑(φ ⟨s(Tf[i]'(by omega), Tf[i + 1]'hi), trackEdge_mem_edgeSet hTf i hi⟩) : V)
  obtain ⟨hi₀, hi₀adj⟩ : Q (Nat.find hex) := Nat.find_spec hex
  set i₀ : ℕ := Nat.find hex
  have hmin : ∀ i, i < i₀ → ¬ Q i := fun i hi => Nat.find_min hex hi
  set T : List W := trackSlice Tf 0 (i₀ + 1) with hTdef
  have hTlist : IsTrackList H T := isTrackList_trackSlice hTf hi₀ (by omega)
  have hTlen : T.length = i₀ + 2 := by rw [hTdef, length_trackSlice _ hi₀ (by omega)]; omega
  have hTget : ∀ (k : ℕ) (hk : k < T.length), T[k]'hk = Tf[k]'(by rw [hTlen] at hk; omega) := by
    intro k hk
    have h1 : T[k]'hk = Tf[0 + k]'(by rw [hTlen] at hk; omega) :=
      getElem_trackSlice Tf hk (by rw [hTlen] at hk; omega)
    rw [h1]
    exact getElem_eq_of_index_eq _ (by omega) _ _
  have hTf0' : Tf[0]'(by omega) = w := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < Tf.length)] at hTf0
    exact Option.some_injective _ hTf0
  have hRlen : (trackRung φ T hTlist).length = i₀ + 1 := by
    rw [trackRung_length]; simp only [trackLength]; omega
  have hRget : ∀ (k : ℕ) (hk : k + 1 < Tf.length) (_ : k ≤ i₀),
      (trackRung φ T hTlist)[k]'(by rw [hRlen]; omega) =
        (↑(φ ⟨s(Tf[k]'(by omega), Tf[k + 1]'hk), trackEdge_mem_edgeSet hTf k hk⟩) : V) := by
    intro k hk hki
    rw [trackRung_getElem φ T hTlist k (by rw [hRlen]; omega) (by rw [hTlen]; omega)
      (trackEdge_mem_edgeSet hTlist k (by rw [hTlen]; omega))]
    have hedge : s(T[k]'(by rw [hTlen]; omega), T[k + 1]'(by rw [hTlen]; omega)) =
        s(Tf[k]'(by omega), Tf[k + 1]'hk) := by
      rw [hTget k (by rw [hTlen]; omega), hTget (k + 1) (by rw [hTlen]; omega)]
    exact congrArg (fun d : H.edgeSet => (↑(φ d) : V)) (Subtype.ext hedge)
  refine ⟨T, hTlist, by omega, ?_, fun z hz => mem_of_mem_trackSlice hz,
    (↑(φ ⟨s(Tf[i₀]'(by omega), Tf[i₀ + 1]'hi₀), trackEdge_mem_edgeSet hTf i₀ hi₀⟩) : V), ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < T.length),
      hTget 0 (by omega), hTf0']
  · rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by rw [hRlen]; omega :
        (trackRung φ T hTlist).length - 1 < (trackRung φ T hTlist).length)]
    congr 1
    rw [getElem_eq_of_index_eq (trackRung φ T hTlist)
      (by rw [hRlen]; omega : (trackRung φ T hTlist).length - 1 = i₀)
      (by rw [hRlen]; omega) (by rw [hRlen]; omega)]
    exact hRget i₀ hi₀ (le_refl _)
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [hRlen] at hk
    have hk' : k + 1 < Tf.length := by omega
    rw [hRget k hk' (by omega)]
    constructor
    · intro hadj
      have : ¬ (k < i₀) := fun hlt => hmin k hlt ⟨hk', hadj⟩
      have hkk : k = i₀ := by omega
      subst hkk
      rfl
    · intro heq
      rw [heq]
      exact hi₀adj

omit [DecidableEq W] in
/-- Prolonging `S` along the branch `q` from `q[r]` and stopping at the first edge seen by `p₂`
yields a track leaving `cy` at `w` whose rung sees `p₂` only at its last vertex. -/
private theorem exists_third_track (φ : H.lineGraph ≃g G.induce K) {p₂ : V}
    {q : List W} (hq : IsTrackList H q)
    {cy S : List W} {w y : W} (hS : IsTrackFrom H S w y)
    (hSc : ∀ z ∈ S, z ∈ cy → z = w)
    (hSq : ∀ z ∈ S, z ∈ q → z = y)
    (hcut : ∀ z ∈ q, z ∈ cy → z ∈ S)
    {r : ℕ} (hr : r < q.length) (hry : q[r]'hr = y)
    (hex : ∃ (l : ℕ) (hl : l + 1 < q.length), r ≤ l ∧
      G.Adj p₂ (↑(φ ⟨s(q[l]'(by omega), q[l + 1]'hl), trackEdge_mem_edgeSet hq l hl⟩) : V)) :
    ∃ (T : List W) (hT : IsTrackList H T), 2 ≤ T.length ∧ T.head? = some w ∧
      (∀ z ∈ T, z ∈ cy → z = w) ∧
      ∃ zl, (trackRung φ T hT).getLast? = some zl ∧
        ∀ z ∈ trackRung φ T hT, (G.Adj p₂ z ↔ z = zl) := by
  classical
  obtain ⟨l, hl, hrl, hladj⟩ := hex
  have hSpos : 0 < S.length := List.length_pos_of_ne_nil hS.ne_nil
  set T₂ : List W := trackSlice q r (q.length - 1) with hT₂def
  have hT₂len : T₂.length = q.length - r := by
    rw [hT₂def, length_trackSlice q (by omega) (by omega)]; omega
  have hT₂get : ∀ (k : ℕ) (hk : k < T₂.length), T₂[k]'hk = q[r + k]'(by rw [hT₂len] at hk; omega) :=
    fun k hk => getElem_trackSlice q hk (by rw [hT₂len] at hk; omega)
  have hT₂from : IsTrackFrom H T₂ y (q[q.length - 1]'(by omega)) := by
    have := isTrackFrom_trackSlice (i := r) (j := q.length - 1) hq
      (by omega : q.length - 1 < q.length) (by omega)
    rwa [hry] at this
  have hT₂q : ∀ z ∈ T₂, z ∈ q := fun z hz => mem_of_mem_trackSlice hz
  have hT₂0 : T₂[0]'(by rw [hT₂len]; omega) = y := by
    rw [hT₂get 0 (by rw [hT₂len]; omega), getElem_eq_of_index_eq q (by omega) (by omega) hr, hry]
  have hynotail : y ∉ T₂.tail := by
    intro hmem
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_tail] at hi
    rw [List.getElem_tail] at hie
    have := hT₂from.nodup.getElem_inj_iff (hi := (by omega : i + 1 < T₂.length))
      (hj := (by rw [hT₂len]; omega : 0 < T₂.length)) |>.mp (hie.trans hT₂0.symm)
    omega
  have hTffrom : IsTrackFrom H (S ++ T₂.tail) w (q[q.length - 1]'(by omega)) :=
    isTrackFrom_append hS hT₂from (fun z hz hz' => hSq z hz (hT₂q z hz'))
  have hTflen : (S ++ T₂.tail).length = S.length + (T₂.length - 1) := length_append_tail S T₂
  have hTfright : ∀ (k : ℕ) (hk : k < T₂.length),
      (S ++ T₂.tail)[S.length - 1 + k]'(by rw [hTflen]; omega) =
        q[r + k]'(by rw [hT₂len] at hk; omega) := fun k hk => by
    rw [getElem_append_tail_right hS hT₂from k hk (by rw [hTflen]; omega), hT₂get k hk]
  have hTfcy : ∀ z ∈ S ++ T₂.tail, z ∈ cy → z = w := by
    intro z hz hzcy
    rcases List.mem_append.mp hz with hz' | hz'
    · exact hSc z hz' hzcy
    · exfalso
      have hzq : z ∈ q := hT₂q z (List.mem_of_mem_tail hz')
      exact hynotail (hSq z (hcut z hzq hzcy) hzq ▸ hz')
  have hiw : S.length - 1 + (l - r) + 1 < (S ++ T₂.tail).length := by rw [hTflen, hT₂len]; omega
  have hQw : G.Adj p₂ (↑(φ ⟨s((S ++ T₂.tail)[S.length - 1 + (l - r)]'(by omega),
      (S ++ T₂.tail)[S.length - 1 + (l - r) + 1]'hiw),
      trackEdge_mem_edgeSet hTffrom.isTrackList (S.length - 1 + (l - r)) hiw⟩) : V) := by
    have e1 : (S ++ T₂.tail)[S.length - 1 + (l - r)]'(by omega) = q[l]'(by omega) := by
      rw [hTfright (l - r) (by rw [hT₂len]; omega),
        getElem_eq_of_index_eq q (by omega : r + (l - r) = l) (by omega) (by omega)]
    have e2 : (S ++ T₂.tail)[S.length - 1 + (l - r) + 1]'hiw = q[l + 1]'hl := by
      rw [getElem_eq_of_index_eq (S ++ T₂.tail)
          (by omega : S.length - 1 + (l - r) + 1 = S.length - 1 + (l - r + 1)) hiw
          (by rw [hTflen, hT₂len]; omega),
        hTfright (l - r + 1) (by rw [hT₂len]; omega),
        getElem_eq_of_index_eq q (by omega : r + (l - r + 1) = l + 1) (by omega) hl]
    have hedge : s((S ++ T₂.tail)[S.length - 1 + (l - r)]'(by omega),
        (S ++ T₂.tail)[S.length - 1 + (l - r) + 1]'hiw) = s(q[l]'(by omega), q[l + 1]'hl) := by
      rw [e1, e2]
    have := congrArg (fun d : H.edgeSet => (↑(φ d) : V)) (Subtype.ext hedge :
      (⟨_, trackEdge_mem_edgeSet hTffrom.isTrackList (S.length - 1 + (l - r)) hiw⟩ : H.edgeSet) =
        ⟨_, trackEdge_mem_edgeSet hq l hl⟩)
    simpa only [this] using hladj
  obtain ⟨T, hT, hT2, hTw, hTsub, zl, hzl, hzad⟩ :=
    truncate_track_at_first_adj φ hTffrom.isTrackList hTffrom.head?_eq ⟨_, hiw, hQw⟩
  exact ⟨T, hT, hT2, hTw, fun z hz hzcy => hTfcy z (hTsub z hz) hzcy, zl, hzl, hzad⟩

omit [DecidableEq W] in
/-- **The third track, either way along the branch.**  The attachment of `p₂` may lie on either
side of the point where `S` meets the branch; running along the branch in the right direction is
the same statement for the reversed branch. -/
theorem exists_third_track_any (φ : H.lineGraph ≃g G.induce K) {p₂ : V}
    {q : List W} (hq : IsTrackList H q)
    {cy S : List W} {w y : W} (hS : IsTrackFrom H S w y)
    (hSc : ∀ z ∈ S, z ∈ cy → z = w)
    (hSq : ∀ z ∈ S, z ∈ q → z = y)
    (hcut : ∀ z ∈ q, z ∈ cy → z ∈ S)
    (hyq : y ∈ q)
    (hex : ∃ (l : ℕ) (hl : l + 1 < q.length),
      G.Adj p₂ (↑(φ ⟨s(q[l]'(by omega), q[l + 1]'hl), trackEdge_mem_edgeSet hq l hl⟩) : V)) :
    ∃ (T : List W) (hT : IsTrackList H T), 2 ≤ T.length ∧ T.head? = some w ∧
      (∀ z ∈ T, z ∈ cy → z = w) ∧
      ∃ zl, (trackRung φ T hT).getLast? = some zl ∧
        ∀ z ∈ trackRung φ T hT, (G.Adj p₂ z ↔ z = zl) := by
  classical
  obtain ⟨l, hl, hladj⟩ := hex
  obtain ⟨r, hr, hry⟩ := List.mem_iff_getElem.mp hyq
  by_cases hrl : r ≤ l
  · exact exists_third_track φ hq hS hSc hSq hcut hr hry ⟨l, hl, hrl, hladj⟩
  · -- run the other way, that is, along the reversed branch
    have hrev : IsTrackList H q.reverse := isTrackList_reverse hq
    have hrevlen : q.reverse.length = q.length := List.length_reverse
    have hrevget : ∀ (k : ℕ) (hk : k < q.reverse.length),
        q.reverse[k]'hk = q[q.length - 1 - k]'(by rw [hrevlen] at hk; omega) := by
      intro k hk
      rw [List.getElem_reverse]
    have hry' : q.reverse[q.length - 1 - r]'(by rw [hrevlen]; omega) = y := by
      rw [hrevget _ (by rw [hrevlen]; omega),
        getElem_eq_of_index_eq q (by omega) (by omega) hr]
      exact hry
    have hl' : q.length - 2 - l + 1 < q.reverse.length := by rw [hrevlen]; omega
    have he1 : q.reverse[q.length - 2 - l]'(by omega) = q[l + 1]'hl := by
      rw [hrevget _ (by omega), getElem_eq_of_index_eq q (by omega) (by omega) hl]
    have he2 : q.reverse[q.length - 2 - l + 1]'hl' = q[l]'(by omega) := by
      rw [hrevget _ hl',
        getElem_eq_of_index_eq q (by omega : q.length - 1 - (q.length - 2 - l + 1) = l)
          (by omega) (by omega)]
    have hedge : s(q.reverse[q.length - 2 - l]'(by omega), q.reverse[q.length - 2 - l + 1]'hl')
        = s(q[l]'(by omega), q[l + 1]'hl) := by
      rw [he1, he2]; exact Sym2.eq_swap
    have hladj' : G.Adj p₂ (↑(φ ⟨s(q.reverse[q.length - 2 - l]'(by omega),
        q.reverse[q.length - 2 - l + 1]'hl'),
        trackEdge_mem_edgeSet hrev (q.length - 2 - l) hl'⟩) : V) := by
      have := congrArg (fun d : H.edgeSet => (↑(φ d) : V)) (Subtype.ext hedge :
        (⟨_, trackEdge_mem_edgeSet hrev (q.length - 2 - l) hl'⟩ : H.edgeSet)
          = ⟨_, trackEdge_mem_edgeSet hq l hl⟩)
      simpa only [this] using hladj
    exact exists_third_track φ hrev hS hSc
      (fun z hz hz' => hSq z hz (List.mem_reverse.mp hz'))
      (fun z hz hz' => hcut z (List.mem_reverse.mp hz) hz')
      (by rw [hrevlen]; omega) hry' ⟨q.length - 2 - l, hl', by omega, hladj'⟩

end PaperLib.PerfectGraph
