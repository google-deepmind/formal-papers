/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.TrackListFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Three tracks when the new vertex is off the track

This file treats the case where an edge `sv` of `X` has `s` in a connected set `S` and `v` off the
track `P`. A shortest path inside `S` from `s` to the interior of a second track extends to a track
from `v` to `γ` whose only edge in `X` is its first edge. Together with `P` extended by `uu'` and
the edge `γγ'`, this gives three tracks from `γ` that contradict `no_three_marked_tracks_at_vertex`.

## Main results

* `false_of_marked_edge_off_track`: a marked edge off the track gives three forbidden tracks

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Connects `γ` to `s` in `H \ X` by following `P3` into `S` and then taking a minimal track in `S`
to `s`, avoiding `γ'` and staying inside `S ∪ {γ}`. -/
private theorem exists_track_to_s_through_component
    {H : SimpleGraph W} {X : Set (Sym2 W)} {P3 : List W} {S : Set W} {γ γ' s : W}
    (hP3 : IsTrackFrom (H.deleteEdges X) P3 γ' γ)
    (hSconn : ConnectedSet (H.deleteEdges X) S)
    (hsS : s ∈ S) (hP3S : ∀ z ∈ P3, z = γ ∨ z = γ' ∨ z ∈ S)
    (hex : ∃ z ∈ P3, z ∈ S) (hγS : γ ∉ S) (hγ'S : γ' ∉ S) :
    ∃ Wk : List W, IsTrackFrom (H.deleteEdges X) Wk γ s ∧ 2 ≤ Wk.length ∧
      (∀ z ∈ Wk, z = γ ∨ z ∈ S) ∧ γ' ∉ Wk := by
  classical
  obtain ⟨⟨hP3ne_nil, hP3nd, -⟩, hP3head, hP3last⟩ := id hP3
  obtain ⟨a, ha, p, ⟨hpP3, hpS⟩, R, hR, hRS, -, hRclean⟩ :=
    exists_track_meeting_sets_only_at_ends (H.deleteEdges X) S {s}
      {z | z ∈ P3 ∧ z ∈ S} hSconn ⟨s, rfl⟩
      (by obtain ⟨z, hz1, hz2⟩ := hex; exact ⟨z, hz1, hz2⟩)
      (Set.singleton_subset_iff.mpr hsS) (fun _ hz => hz.2)
  have has : a = s := ha
  rw [has] at hR
  have hP3ne : 0 < P3.length := List.length_pos_of_ne_nil hP3ne_nil
  have hP30 : P3[0]'hP3ne = γ' := getElem_zero_eq_of_head?_eq_some hP3head hP3ne
  have hP3l : P3[P3.length - 1]'(by omega) = γ :=
    getElem_length_sub_one_eq_of_getLast?_eq_some hP3last hP3ne
  obtain ⟨n, hn, hpn⟩ := List.mem_iff_getElem.mp hpP3
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have hpγ' : p = γ' := by
        rw [← hpn, ← hP30]; exact getElem_eq_of_index_eq P3 h hn hP3ne
      exact hγ'S (hpγ' ▸ hpS)
    · exact h
  have hnl : n < P3.length - 1 := by
    rcases lt_or_eq_of_le (by omega : n ≤ P3.length - 1) with h | h
    · exact h
    · exfalso
      have hpγ : p = γ := by
        rw [← hpn, ← hP3l]; exact getElem_eq_of_index_eq P3 h hn (by omega)
      exact hγS (hpγ ▸ hpS)
  have hSuf : IsTrackFrom (H.deleteEdges X) (trackSlice P3 n (P3.length - 1)) p γ := by
    have h := isTrackFrom_trackSlice (i := n) (j := P3.length - 1) hP3.1
      (by omega : P3.length - 1 < P3.length) (by omega)
    rwa [hP3l, hpn] at h
  have hcommon : ∀ z : W, z ∈ (trackSlice P3 n (P3.length - 1)).reverse → z ∈ R.reverse → z = p :=
    fun z h1 h2 =>
      hRclean z (List.mem_reverse.mp h2)
        ⟨mem_of_mem_trackSlice (List.mem_reverse.mp h1), hRS z (List.mem_reverse.mp h2)⟩
  obtain ⟨hW, hWmem⟩ :=
    isTrackFrom_append_tail (H.deleteEdges X)
      (trackSlice P3 n (P3.length - 1)).reverse R.reverse γ p s
      (isTrackFrom_reverse hSuf) (isTrackFrom_reverse hR) hcommon
  set Wk : List W := (trackSlice P3 n (P3.length - 1)).reverse ++ R.reverse.tail
  have hWne : 0 < Wk.length := List.length_pos_of_ne_nil hW.1.1
  have hW0 : Wk[0]'hWne = γ := getElem_zero_eq_of_head?_eq_some hW.2.1 hWne
  have hWl : Wk[Wk.length - 1]'(by omega) = s :=
    getElem_length_sub_one_eq_of_getLast?_eq_some hW.2.2 hWne
  have hWlen : 2 ≤ Wk.length := by
    by_contra hc
    have h1 : Wk.length = 1 := by omega
    refine (fun (h : γ = s) => hγS (h ▸ hsS)) ?_
    rw [← hW0, ← hWl]
    exact getElem_eq_of_index_eq Wk (by omega) hWne (by omega)
  have hγ'W : γ' ∉ Wk := by
    intro hz
    rcases hWmem γ' hz with h | h
    · obtain ⟨k, hk, hnk, -, hkγ'⟩ :=
        (mem_trackSlice_iff (by omega : P3.length - 1 < P3.length) (by omega)).mp
          (List.mem_reverse.mp h)
      have hk0 : k = 0 := hP3nd.getElem_inj_iff.mp (by rw [hkγ', hP30])
      omega
    · exact hγ'S (hRS γ' (List.mem_reverse.mp h))
  refine ⟨Wk, hW, hWlen, ?_, hγ'W⟩
  intro z hz
  rcases hWmem z hz with h | h
  · rcases hP3S z (mem_of_mem_trackSlice (List.mem_reverse.mp h)) with h' | rfl | h'
    · exact Or.inl h'
    · exact (hγ'W hz).elim
    · exact Or.inr h'
  · exact Or.inr (hRS z (List.mem_reverse.mp h))

/-- Let `P` be a track from `u` to `γ` and `P3` a track from `γ'` to `γ`, both with no edge in `X`.
Let `S` be a connected set with no edge of `X` that contains `s`, avoids `P`, and meets the interior
of `P3`. Suppose `uu'`, `γγ'` and `sv` are edges of `X` with the stated vertices distinct and `v`
off `P` and `S`. If there are no three tracks as in `no_three_marked_tracks_at_vertex`, then this
situation is impossible. The three tracks from `γ` are `P` followed by `uu'`, a track through `S`
ending with `sv`, and the edge `γγ'`. -/
theorem false_of_marked_edge_off_track
    (H : SimpleGraph W) (X : Set (Sym2 W))
    (hno_three_tracks :
      ¬ ∃ (c a₁ a₂ a₃ : W) (P₁ P₂ P₃ : List W)
          (_h₁ : 2 ≤ P₁.length) (_h₂ : 2 ≤ P₂.length) (_h₃ : 2 ≤ P₃.length),
        IsTrackFrom H P₁ c a₁ ∧ IsTrackFrom H P₂ c a₂ ∧ IsTrackFrom H P₃ c a₃ ∧
        (∀ v : W, v ∈ P₁ → v ∈ P₂ → v = c) ∧
        (∀ v : W, v ∈ P₁ → v ∈ P₃ → v = c) ∧
        (∀ v : W, v ∈ P₂ → v ∈ P₃ → v = c) ∧
        (∃ e ∈ trackEdges P₁, e ∈ X) ∧
        (∃ e ∈ trackEdges P₂, e ∈ X) ∧
        (∃ e ∈ trackEdges P₃, e ∈ X) ∧
        ((s(P₁[0], P₁[1]) ∉ X ∧ s(P₂[0], P₂[1]) ∉ X) ∨
         (s(P₁[0], P₁[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X) ∨
         (s(P₂[0], P₂[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X)))
    {P P3 : List W} {S : Set W} {u γ u' γ' s v : W}
    (hP : IsTrackFrom (H.deleteEdges X) P u γ)
    (hP3 : IsTrackFrom (H.deleteEdges X) P3 γ' γ)
    (hSconn : ConnectedSet (H.deleteEdges X) S)
    (hsS : s ∈ S)
    (hPS : ∀ z ∈ P, z ∉ S)
    (hP3S : ∀ z ∈ P3, z = γ ∨ z = γ' ∨ z ∈ S)
    (hex : ∃ z ∈ P3, z ∈ S)
    (hγS : γ ∉ S) (hγ'S : γ' ∉ S)
    (hu'P : u' ∉ P) (hu'S : u' ∉ S) (hu'γ : u' ≠ γ) (hu'γ' : u' ≠ γ')
    (hvP : v ∉ P) (hvS : v ∉ S) (hvγ : v ≠ γ) (hvγ' : v ≠ γ') (hvu' : v ≠ u')
    (hγ'P : γ' ∉ P) (huγ : u ≠ γ)
    (hXu : s(u, u') ∈ X) (hXγ : s(γ, γ') ∈ X) (hXsv : s(s, v) ∈ X)
    (hadju : H.Adj u u') (hadjγ : H.Adj γ γ') (hadjs : H.Adj s v) :
    False := by
  classical
  obtain ⟨Wk, hW, hWlen, hWsub, hγ'W⟩ :=
    exists_track_to_s_through_component hP3 hSconn hsS hP3S hex hγS hγ'S
  have hvW : v ∉ Wk := fun hz => (hWsub v hz).elim hvγ hvS
  have hu'W : u' ∉ Wk := fun hz => (hWsub u' hz).elim hu'γ hu'S
  -- Build the three tracks leaving `γ`.
  have hPr : IsTrackFrom (H.deleteEdges X) P.reverse γ u := isTrackFrom_reverse hP
  have hu'Pr : u' ∉ P.reverse := fun h => hu'P (List.mem_reverse.mp h)
  have hT2 : IsTrackFrom H (P.reverse ++ [u']) γ u' :=
    isTrackFrom_concat (isTrackFrom_of_delete hPr) hadju hu'Pr
  have hT3 : IsTrackFrom H (Wk ++ [v]) γ v :=
    isTrackFrom_concat (isTrackFrom_of_delete hW) hadjs hvW
  have hT1 : IsTrackFrom H ([γ, γ'] : List W) γ γ' := by
    refine ⟨⟨by simp, by simp [hadjγ.ne], ?_⟩, by simp, by simp⟩
    intro i hi
    have : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst this
    simpa using hadjγ
  have hPlen : 0 < P.length := List.length_pos_of_ne_nil hP.1.1
  have hP0 : P[0]'hPlen = u := getElem_zero_eq_of_head?_eq_some hP.2.1 hPlen
  have hPl : P[P.length - 1]'(by omega) = γ :=
    getElem_length_sub_one_eq_of_getLast?_eq_some hP.2.2 hPlen
  have hPlen2 : 2 ≤ P.length := by
    by_contra hc
    have h1 : P.length = 1 := by omega
    apply huγ
    rw [← hP0, ← hPl]
    exact getElem_eq_of_index_eq P (by omega) hPlen (by omega)
  have hlen2 : 2 ≤ (P.reverse ++ [u']).length := by
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]; omega
  have hlen3 : 2 ≤ (Wk ++ [v]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hlen1 : 2 ≤ ([γ, γ'] : List W).length := by simp
  have hE2 : s(u, u') ∈ trackEdges (P.reverse ++ [u']) := by
    have hlast := getElem_length_sub_one_eq_of_getLast?_eq_some hPr.2.2
      (by simp only [List.length_reverse]; omega)
    have h := last_edge_mem_concat
      (by simp only [List.length_reverse]; omega : 0 < P.reverse.length) u'
    rwa [hlast] at h
  have hE3 : s(s, v) ∈ trackEdges (Wk ++ [v]) := by
    have hlast := getElem_length_sub_one_eq_of_getLast?_eq_some hW.2.2 (by omega)
    have h := last_edge_mem_concat (by omega : 0 < Wk.length) v
    rwa [hlast] at h
  have hE1 : s(γ, γ') ∈ trackEdges ([γ, γ'] : List W) := ⟨0, by simp, by simp⟩
  have hF2 : s((P.reverse ++ [u'])[0]'(by omega), (P.reverse ++ [u'])[1]'(by omega)) ∉ X := by
    rw [first_edge_concat (by simp only [List.length_reverse]; omega : 2 ≤ P.reverse.length)]
    exact edge_not_mem_of_delete hPr.1 (by simp only [List.length_reverse]; omega)
  have hF3 : s((Wk ++ [v])[0]'(by omega), (Wk ++ [v])[1]'(by omega)) ∉ X := by
    rw [first_edge_concat (by omega : 2 ≤ Wk.length)]
    exact edge_not_mem_of_delete hW.1 (by omega)
  have hd23 : ∀ z : W, z ∈ P.reverse ++ [u'] → z ∈ Wk ++ [v] → z = γ := by
    intro z h2 h3
    rcases mem_concat_iff.mp h2 with h2 | h2 <;> rcases mem_concat_iff.mp h3 with h3 | h3
    · exact (hWsub z h3).resolve_right (hPS z (List.mem_reverse.mp h2))
    · exact absurd (h3 ▸ List.mem_reverse.mp h2) hvP
    · exact absurd (h2 ▸ h3) hu'W
    · exact absurd (h2.symm.trans h3) (Ne.symm hvu')
  have hd21 : ∀ z : W, z ∈ P.reverse ++ [u'] → z ∈ ([γ, γ'] : List W) → z = γ := by
    intro z h2 h1
    rcases List.mem_pair.mp h1 with rfl | rfl
    · rfl
    · rcases mem_concat_iff.mp h2 with h2 | h2
      · exact absurd (List.mem_reverse.mp h2) hγ'P
      · exact absurd h2.symm hu'γ'
  have hd31 : ∀ z : W, z ∈ Wk ++ [v] → z ∈ ([γ, γ'] : List W) → z = γ := by
    intro z h3 h1
    rcases List.mem_pair.mp h1 with rfl | rfl
    · rfl
    · rcases mem_concat_iff.mp h3 with h3 | h3
      · exact absurd h3 hγ'W
      · exact absurd h3.symm hvγ'
  exact hno_three_tracks ⟨γ, u', v, γ',
    P.reverse ++ [u'], Wk ++ [v], [γ, γ'],
    hlen2, hlen3, hlen1, hT2, hT3, hT1, hd23, hd21, hd31,
    ⟨_, hE2, hXu⟩, ⟨_, hE3, hXsv⟩, ⟨_, hE1, hXγ⟩, Or.inl ⟨hF2, hF3⟩⟩

end PaperLib.PerfectGraph
