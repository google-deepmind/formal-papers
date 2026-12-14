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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.TrackListFacts
import Mathlib.Tactic.TypeStar

/-!
# An edge leaving a subset

This file gives two small facts. A connected set has an edge from any proper nonempty subset to the
rest of it. A track that starts in a set `S` and stays in a set `B`, where `S` is closed under
neighbours in `B`, lies inside `S`.

## Main results

* `exists_crossing_edge`: a connected set has an edge leaving any proper subset
* `mem_of_track`: a track starting in a closed set stays in it

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- If `S ⊆ U`, `U` is connected, and some vertex of `U` is outside `S`, then some edge of the
graph leaves `S` inside `U`. -/
theorem exists_crossing_edge (G : SimpleGraph W) (U S : Set W)
    (hU : ConnectedSet G U) (hSU : S ⊆ U) {u w : W} (hu : u ∈ S) (hw : w ∈ U) (hwS : w ∉ S) :
    ∃ p ∈ S, ∃ q ∈ U, q ∉ S ∧ G.Adj p q := by
  by_contra hcon
  push Not at hcon
  have hclose : ∀ p, p ∈ S → ∀ q, q ∈ U → G.Adj p q → q ∈ S := by
    intro p hp q hq hadj
    by_contra hqS
    exact hcon p hp q hq hqS hadj
  have key : ∀ (a b : U), (G.induce U).Walk a b → (a : W) ∈ S → (b : W) ∈ S := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hs => ih (hclose _ hs _ (Subtype.coe_prop _) h)
  obtain ⟨p⟩ := hU ⟨u, hSU hu⟩ ⟨w, hw⟩
  exact hwS (key _ _ p hu)

/-- A track starting inside `S` and staying inside `B` never leaves `S`, when `S` is closed
under `B`-neighbours. -/
theorem mem_of_track {G : SimpleGraph W} {S B : Set W}
    (hclose : ∀ p, p ∈ S → ∀ q, q ∈ B → G.Adj p q → q ∈ S)
    {R : List W} {p q : W} (hR : IsTrackFrom G R p q)
    (hRB : ∀ z ∈ R, z ∈ B) (hp : p ∈ S) : ∀ z ∈ R, z ∈ S := by
  obtain ⟨⟨hRne, -, hRadj⟩, hRhead, -⟩ := hR
  have hne : 0 < R.length := List.length_pos_of_ne_nil hRne
  have h0 : R[0]'hne = p := getElem_zero_eq_of_head?_eq_some hRhead hne
  have key : ∀ n, ∀ hn : n < R.length, R[n]'hn ∈ S := by
    intro n
    induction n with
    | zero => intro hn; rw [h0]; exact hp
    | succ n ih =>
      intro hn
      exact hclose _ (ih (by omega)) _ (hRB _ (List.getElem_mem hn)) (hRadj n hn)
  intro z hz
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hz
  exact key n hn

end PaperLib.PerfectGraph
