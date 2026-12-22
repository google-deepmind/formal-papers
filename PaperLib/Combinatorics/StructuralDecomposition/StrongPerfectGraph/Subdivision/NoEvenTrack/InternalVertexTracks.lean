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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.TrackListFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Three tracks from an internal vertex

This file treats the case where an edge of `X` has an end inside a track `P` from `u` to `γ` with no
edge in `X`. The two halves of `P`, each extended by the edge of `X` at its far end, and that single
edge form three tracks that contradict `no_three_marked_tracks_at_vertex`.

## Main results

* `false_of_marked_edge_at_internal_vertex`: a marked edge at an internal vertex gives three
  forbidden tracks

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Extending a track in `H \ X` of length at least two by an adjacent vertex `e'` off the track
gives a track of `H` starting outside `X` and containing the appended edge. -/
private theorem extended_slice_track_spec {H : SimpleGraph W} {X : Set (Sym2 W)}
    {R : List W} {w e e' : W} (hR : IsTrackFrom (H.deleteEdges X) R w e)
    (hRlen : 2 ≤ R.length) (hadj : H.Adj e e') (he'R : e' ∉ R) :
    IsTrackFrom H (R ++ [e']) w e' ∧ 2 ≤ (R ++ [e']).length ∧
      s(e, e') ∈ trackEdges (R ++ [e']) ∧
      ∀ h2 : 2 ≤ (R ++ [e']).length,
        s((R ++ [e'])[0]'(by omega), (R ++ [e'])[1]'(by omega)) ∉ X := by
  have hlen : 2 ≤ (R ++ [e']).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  refine ⟨isTrackFrom_concat (isTrackFrom_of_delete hR) hadj he'R, hlen, ?_, ?_⟩
  · have hlast := getElem_last_of_getLast? hR.getLast?_eq (by omega)
    have h := last_edge_mem_concat (by omega : 0 < R.length) e'
    rwa [hlast] at h
  · intro _
    rw [first_edge_concat hRlen]
    exact edge_not_mem_of_delete hR.isTrackList (by omega)

/-- Let `P` be a track from `u` to `γ` with no edge in `X`, and let `uu'`, `γγ'` and `P[m]s` be
edges of `X`, where `P[m]` is an internal vertex of `P` and `u', γ', s` are distinct and off `P`. If
there are no three tracks as in `no_three_marked_tracks_at_vertex`, then this situation is
impossible. The three tracks from `P[m]` go back to `u'`, forward to `γ'`, and to `s`. -/
theorem false_of_marked_edge_at_internal_vertex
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
    {P : List W} {u γ u' γ' s : W} {m : ℕ}
    (hP : IsTrackFrom (H.deleteEdges X) P u γ)
    (hm1 : 1 ≤ m) (hm2 : m + 1 < P.length)
    (hu'P : u' ∉ P) (hγ'P : γ' ∉ P) (hu'γ' : u' ≠ γ')
    (hsP : s ∉ P) (hsu' : s ≠ u') (hsγ' : s ≠ γ')
    (hXu : s(u, u') ∈ X) (hXγ : s(γ, γ') ∈ X)
    (hXsv : s(P[m]'(by omega), s) ∈ X)
    (hadju : H.Adj u u') (hadjγ : H.Adj γ γ')
    (hadjs : H.Adj (P[m]'(by omega)) s) :
    False := by
  classical
  have hPne : 0 < P.length := by omega
  have hmlt : m < P.length := by omega
  have hP0 : P[0]'hPne = u := getElem_zero_of_head? hP.head?_eq hPne
  have hPl : P[P.length - 1]'(by omega) = γ :=
    getElem_last_of_getLast? hP.getLast?_eq hPne
  set w : W := P[m]'hmlt with hwdef
  have hL : IsTrackFrom (H.deleteEdges X) ((P.drop 0).take (m - 0 + 1)) u w := by
    have h := isTrackFrom_slice (i := 0) (j := m) hP.1 hmlt (Nat.zero_le _)
    rwa [hP0] at h
  have hLlen : ((P.drop 0).take (m - 0 + 1)).length = m + 1 := by
    have := length_slice P (Nat.zero_le m) hmlt; omega
  have hM : IsTrackFrom (H.deleteEdges X) ((P.drop m).take (P.length - 1 - m + 1)) w γ := by
    have h := isTrackFrom_slice (i := m) (j := P.length - 1) hP.1
      (by omega : P.length - 1 < P.length) (by omega)
    rwa [hPl] at h
  have hMlen : ((P.drop m).take (P.length - 1 - m + 1)).length = P.length - 1 - m + 1 :=
    length_slice P (by omega) (by omega : P.length - 1 < P.length)
  have hLr : IsTrackFrom (H.deleteEdges X) ((P.drop 0).take (m - 0 + 1)).reverse w u :=
      isTrackFrom_reverse hL
  obtain ⟨hT1, hlen1, hE1, hF1⟩ := extended_slice_track_spec hLr
    (by simp only [List.length_reverse, hLlen]; omega) hadju
    (fun h => hu'P (mem_of_mem_slice (List.mem_reverse.mp h)))
  obtain ⟨hT2, hlen2, hE2, hF2⟩ := extended_slice_track_spec hM (by omega) hadjγ
    (fun h => hγ'P (mem_of_mem_slice h))
  have hT3 : IsTrackFrom H [w, s] w s := by
    have hws : w ≠ s := fun h => hsP (h ▸ List.getElem_mem hmlt)
    refine ⟨⟨by simp, by simp [hws], ?_⟩, by simp, by simp⟩
    intro i hi
    have : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst this; simpa using hadjs
  have hLM : ∀ z : W, z ∈ (P.drop 0).take (m - 0 + 1) → z ∈ (P.drop m).take (P.length - 1 - m + 1)
      → z = w := by
    intro z h1 h2
    obtain ⟨k₁, hk₁, -, hk₁m, he₁⟩ := (mem_slice_iff _ (Nat.zero_le m) hmlt).mp h1
    obtain ⟨k₂, hk₂, hmk₂, -, he₂⟩ :=
      (mem_slice_iff _ (by omega) (by omega : P.length - 1 < P.length)).mp h2
    have hkk : k₁ = k₂ := hP.nodup.getElem_inj_iff.mp (he₁.trans he₂.symm)
    rw [hwdef, ← he₁]; exact getElem_eq_of_index_eq P (by omega) hk₁ hmlt
  have hd12 : ∀ z : W, z ∈ ((P.drop 0).take (m - 0 + 1)).reverse ++ [u'] →
      z ∈ (P.drop m).take (P.length - 1 - m + 1) ++ [γ'] → z = w := by
    intro z h1 h2
    rw [List.mem_append, List.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hLM z (List.mem_reverse.mp h1) h2
    · exact absurd (h2 ▸ mem_of_mem_slice (List.mem_reverse.mp h1)) hγ'P
    · exact absurd (h1 ▸ mem_of_mem_slice h2) hu'P
    · exact absurd (h1.symm.trans h2) hu'γ'
  have hd13 : ∀ z : W, z ∈ ((P.drop 0).take (m - 0 + 1)).reverse ++ [u'] → z ∈ ([w, s] : List W) →
      z = w := by
    intro z h1 h3
    rcases List.mem_pair.mp h3 with rfl | rfl
    · rfl
    · rw [List.mem_append, List.mem_singleton] at h1
      exact h1.elim
        (fun h => absurd (mem_of_mem_slice (List.mem_reverse.mp h)) hsP)
        (fun h => absurd h hsu')
  have hd23 : ∀ z : W, z ∈ (P.drop m).take (P.length - 1 - m + 1) ++ [γ'] →
      z ∈ ([w, s] : List W) → z = w := by
    intro z h2 h3
    rcases List.mem_pair.mp h3 with rfl | rfl
    · rfl
    · rw [List.mem_append, List.mem_singleton] at h2
      exact h2.elim
        (fun h => absurd (mem_of_mem_slice h) hsP) (fun h => absurd h hsγ')
  exact hno_three_tracks ⟨w, u', γ', s,
    ((P.drop 0).take (m - 0 + 1)).reverse ++ [u'], (P.drop m).take (P.length - 1 - m + 1) ++ [γ'],
        [w, s],
    hlen1, hlen2, by simp, hT1, hT2, hT3, hd12, hd13, hd23,
    ⟨_, hE1, hXu⟩, ⟨_, hE2, hXγ⟩, ⟨_, ⟨0, by simp, by simp⟩, hXsv⟩,
    Or.inl ⟨hF1 hlen1, hF2 hlen2⟩⟩

end PaperLib.PerfectGraph
