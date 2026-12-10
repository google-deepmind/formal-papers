/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.ThreeTracksPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The two tracks of the two-clique case

The argument uses two tracks of `H`. The first runs from `c₁` to `c₂` with end edges in the given
parts. It is a track inside a connected set between the far ends of two edges, with `c₁` and `c₂`
added at the ends. The second comes from the theorem on tracks through prescribed edge parts. This
file also splits the edges at a vertex by whether their image is adjacent to a given vertex of `G`.

## Main definitions

* `adjPart`: edges at `c` whose image is adjacent to `p`
* `nonAdjPart`: edges at `c` whose image is not adjacent to `p`

## Main results

* `exists_track_hung`: a track with prescribed end edges through a connected set
* `adjPart_union_nonAdjPart`: the two parts split the edges at `c`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ## Hanging two vertices on a track of a connected set -/

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- Hang `c` on the front and `d` on the back of a track of `D` inside `S`.  The two end-edges
of the result are the prescribed ones, and every internal vertex stays in `S`. -/
theorem exists_track_hung {D : SimpleGraph W} {S : Set W} (hS : ConnectedSet D S)
    {c d a b : W} (hcd : c ≠ d) (hca : D.Adj c a) (hbd : D.Adj b d)
    (ha : a ∈ S) (hb : b ∈ S) (hcS : c ∉ S) (hdS : d ∉ S) :
    ∃ (Q : List W) (h2 : 2 ≤ Q.length), IsTrackFrom D Q c d ∧
      firstTrackEdge Q h2 = s(c, a) ∧ lastTrackEdge Q h2 = s(b, d) ∧
      3 ≤ Q.length ∧ (a ≠ b → 4 ≤ Q.length) ∧
      ∀ z ∈ Q, z = c ∨ z = d ∨ z ∈ S := by
  classical
  obtain ⟨a', ha', b', hb', P, hP, hPS, -, -⟩ :=
    exists_track_meeting_sets_only_at_ends D S {a} {b} hS ⟨a, rfl⟩ ⟨b, rfl⟩
      (by simpa using ha) (by simpa using hb)
  have haa : a' = a := by simpa using ha'
  have hbb : b' = b := by simpa using hb'
  rw [haa, hbb] at hP
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP.1.1
  have hcP : c ∉ P := fun hc => hcS (hPS c hc)
  have hdP : d ∉ P := fun hc => hdS (hPS d hc)
  have hcat : IsTrackFrom D (P ++ [d]) a d := isTrackFrom_concat hP hbd hdP
  have hcP' : c ∉ P ++ [d] := by
    intro hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hcP hc
    · exact hcd (List.eq_of_mem_singleton hc)
  have hab : a ≠ b → 2 ≤ P.length := by
    intro hne
    by_contra hcon
    have h1 : P.length = 1 := by omega
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp h1
    rw [hz] at hP
    exact hne ((by simpa using hP.2.1 : z = a).symm.trans (by simpa using hP.2.2 : z = b))
  refine ⟨c :: (P ++ [d]), by simp,
    isTrackFrom_cons hcat hca hcP', ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (c :: (P ++ [d]))[1]'(by simp) = a := by
      rw [List.getElem_cons_succ, List.getElem_append_left hPpos]
      exact head_getElem hP.2.1 hPpos
    simp only [firstTrackEdge]
    rw [h1]
    rfl
  · have hlen : (c :: (P ++ [d])).length = P.length + 2 := by simp
    have hb2 : (c :: (P ++ [d]))[(c :: (P ++ [d])).length - 2]'(by omega) = b := by
      rw [getElem_eq_of_index_eq (c :: (P ++ [d]))
        (show (c :: (P ++ [d])).length - 2 = P.length - 1 + 1 by omega) (by omega) (by omega),
        List.getElem_cons_succ, List.getElem_append_left (show P.length - 1 < P.length by omega)]
      exact last_getElem hP.2.2 hPpos
    have hd2 : (c :: (P ++ [d]))[(c :: (P ++ [d])).length - 1]'(by omega) = d := by
      rw [getElem_eq_of_index_eq (c :: (P ++ [d]))
        (show (c :: (P ++ [d])).length - 1 = P.length + 1 by omega) (by omega) (by omega),
        List.getElem_cons_succ, List.getElem_append_right (by omega)]
      simp
    simp only [lastTrackEdge]
    rw [hb2, hd2]
  · simp only [List.length_cons, List.length_append]
    omega
  · intro hne
    have := hab hne
    simp only [List.length_cons, List.length_append]
    omega
  · intro z hz
    rcases List.mem_cons.mp hz with hz | hz
    · exact Or.inl hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact Or.inr (Or.inr (hPS z hz))
      · exact Or.inr (Or.inl (List.eq_of_mem_singleton hz))

omit [Fintype W] [DecidableEq W] in
/-- A track on at least three vertices has no edge joining its two ends. -/
theorem ends_edge_not_mem {D : SimpleGraph W} {Q : List W} {a b : W}
    (hQ : IsTrackFrom D Q a b) (h3 : 3 ≤ Q.length) : s(a, b) ∉ trackEdges Q := by
  rintro ⟨i, hi, hEq⟩
  have h0 : Q[0]'(by omega) = a := getElem_zero_of_head? hQ.head?_eq (by omega)
  have hl : Q[Q.length - 1]'(by omega) = b :=
    last_getElem hQ.getLast?_eq (by omega)
  have hnd := hQ.nodup
  rcases Sym2.eq_iff.mp hEq with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have hi0 : (0 : ℕ) = i := hnd.getElem_inj_iff.mp (h0.trans e1)
    have hi1 : Q.length - 1 = i + 1 := hnd.getElem_inj_iff.mp (hl.trans e2)
    omega
  · have hi0 : Q.length - 1 = i := hnd.getElem_inj_iff.mp (hl.trans e2)
    omega

omit [Fintype W] [DecidableEq W] in
/-- A vertex on both the first and the second edge of a track with at least three vertices is its
second vertex. -/
theorem second_vertex_eq {D : SimpleGraph W} {t : List W} (ht : IsTrackList D t)
    (h3 : 3 ≤ t.length) {c : W}
    (h1 : c ∈ s(t[0]'(by omega), t[1]'(by omega)))
    (h2 : c ∈ s(t[1]'(by omega), t[2]'(by omega))) :
    t[1]'(by omega) = c := by
  have hnd := ht.nodup
  rcases Sym2.mem_iff.mp h1 with hc0 | hc1
  · rcases Sym2.mem_iff.mp h2 with hc1 | hc2
    · exact hc1.symm
    · exact absurd (hnd.getElem_inj_iff.mp (hc0.symm.trans hc2)) (by omega)
  · exact hc1.symm

/-! ## Splitting the edges at a vertex by adjacency to an outside vertex -/

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
  {φ : H.lineGraph ≃g G.induce K}

/-- The edges at `c` whose image in the appearance is adjacent to `p`. -/
@[expose] def adjPart (G : SimpleGraph V) {H : SimpleGraph (Fin n)} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (p : V) (c : Fin n) : Set (Sym2 (Fin n)) :=
  {e | ∃ he : e ∈ H.edgeSet, c ∈ e ∧ G.Adj p (φ ⟨e, he⟩ : V)}

/-- The edges at `c` whose image in the appearance is not adjacent to `p`. -/
@[expose] def nonAdjPart (G : SimpleGraph V) {H : SimpleGraph (Fin n)} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (p : V) (c : Fin n) : Set (Sym2 (Fin n)) :=
  {e | ∃ he : e ∈ H.edgeSet, c ∈ e ∧ ¬ G.Adj p (φ ⟨e, he⟩ : V)}

omit [Fintype V] [DecidableEq V] in
private theorem mem_adjPart_iff {p : V} {c : Fin n} {e : Sym2 (Fin n)} (he : e ∈ H.edgeSet) :
    e ∈ adjPart G φ p c ↔ (c ∈ e ∧ G.Adj p (φ ⟨e, he⟩ : V)) := by
  constructor
  · rintro ⟨he', hce, hadj⟩; exact ⟨hce, hadj⟩
  · rintro ⟨hce, hadj⟩; exact ⟨he, hce, hadj⟩

omit [Fintype V] [DecidableEq V] in
private theorem mem_nonAdjPart_iff {p : V} {c : Fin n} {e : Sym2 (Fin n)} (he : e ∈ H.edgeSet) :
    e ∈ nonAdjPart G φ p c ↔ (c ∈ e ∧ ¬ G.Adj p (φ ⟨e, he⟩ : V)) := by
  constructor
  · rintro ⟨he', hce, hadj⟩; exact ⟨hce, hadj⟩
  · rintro ⟨hce, hadj⟩; exact ⟨he, hce, hadj⟩

omit [Fintype V] [DecidableEq V] in
/-- An edge of `adjPart` meets `c`. -/
theorem mem_incident_of_adjPart {p : V} {c : Fin n} {e : Sym2 (Fin n)}
    (he : e ∈ adjPart G φ p c) : c ∈ e := he.choose_spec.1

omit [Fintype V] [DecidableEq V] in
/-- An edge of `nonAdjPart` meets `c`. -/
theorem mem_incident_of_nonAdjPart {p : V} {c : Fin n} {e : Sym2 (Fin n)}
    (he : e ∈ nonAdjPart G φ p c) : c ∈ e := he.choose_spec.1

omit [Fintype V] [DecidableEq V] in
/-- The two parts together are the edges at `c`. -/
theorem adjPart_union_nonAdjPart (p : V) (c : Fin n) :
    adjPart G φ p c ∪ nonAdjPart G φ p c = incidentEdges H c := by
  classical
  ext e
  constructor
  · rintro (⟨he, hce, -⟩ | ⟨he, hce, -⟩) <;> exact ⟨he, hce⟩
  · rintro ⟨he, hce⟩
    by_cases hadj : G.Adj p (φ ⟨e, he⟩ : V)
    · exact Or.inl ⟨he, hce, hadj⟩
    · exact Or.inr ⟨he, hce, hadj⟩

omit [DecidableEq V] [Fintype V] in
/-- The two parts are disjoint. -/
theorem disjoint_adjPart_nonAdjPart [Finite V] (p : V) (c : Fin n) :
    Disjoint (adjPart G φ p c) (nonAdjPart G φ p c) := by
  classical
  have := Fintype.ofFinite V
  rw [Set.disjoint_left]
  rintro e ⟨he, -, hadj⟩ hne
  exact ((mem_nonAdjPart_iff he).mp hne).2 hadj

omit [DecidableEq V] [Fintype V] in
/-- A vertex of `L(H)` lies in the star of `c` exactly when its edge is incident with `c`. -/
theorem mem_star_iff [Finite V] {N : Fin n → Set V}
    (hstar : ∀ d : Fin n, N d = edgeImage φ (incidentEdges H d))
    {c : Fin n} {e : Sym2 (Fin n)} (he : e ∈ H.edgeSet) :
    (φ ⟨e, he⟩ : V) ∈ N c ↔ c ∈ e := by
  classical
  have := Fintype.ofFinite V
  rw [hstar c, image_mem_iff he]
  exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- A vertex of the star of `c` that is adjacent to `p` comes from an edge of `adjPart`. -/
theorem exists_adjPart_edge {N : Fin n → Set V}
    (hstar : ∀ d : Fin n, N d = edgeImage φ (incidentEdges H d))
    {p : V} {c : Fin n} {x : V} (hx : x ∈ N c) (hadj : G.Adj p x) :
    ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ adjPart G φ p c ∧ x = (φ ⟨e, he⟩ : V) := by
  rw [hstar c] at hx
  obtain ⟨e, he, hce, rfl⟩ := hx
  exact ⟨e, he, ⟨he, hce.2, hadj⟩, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- A vertex of the star of `c` that is not adjacent to `p` comes from an edge of
`nonAdjPart`. -/
theorem exists_nonAdjPart_edge {N : Fin n → Set V}
    (hstar : ∀ d : Fin n, N d = edgeImage φ (incidentEdges H d))
    {p : V} {c : Fin n} {x : V} (hx : x ∈ N c) (hadj : ¬ G.Adj p x) :
    ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ nonAdjPart G φ p c ∧ x = (φ ⟨e, he⟩ : V) := by
  rw [hstar c] at hx
  obtain ⟨e, he, hce, rfl⟩ := hx
  exact ⟨e, he, ⟨he, hce.2, hadj⟩, rfl⟩

end PaperLib.PerfectGraph
