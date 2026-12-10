/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The two covering vertices have different colours

If two vertices `c₁, c₂` cover `X`, `X` has two disjoint edges, and `H` minus `c₁, c₂` is connected,
this file shows that `c₁` and `c₂` lie on different sides of the bipartition. A shortest track
joining the two disjoint edges outside `c₁, c₂` must be odd, and this forces the colours.

## Main results

* `differentBiparity_of_two_vertex_cover`: the two covering vertices lie on different sides

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- The first element of a list equals its `head?` value. -/
private theorem head_getElem {l : List W} {a : W} (h : l.head? = some a)
    (h0 : 0 < l.length) : l[0]'h0 = a := by
  cases l with
  | nil => simp at h0
  | cons x t => simp only [List.head?_cons, Option.some.injEq] at h; simpa using h

omit [Fintype W] [DecidableEq W] in
/-- The last element of a nonempty list equals its `getLast?` value. -/
private theorem last_getElem {l : List W} {b : W} (h : l.getLast? = some b)
    (h0 : 0 < l.length) : l[l.length - 1]'(by omega) = b := by
  have hne : l ≠ [] := by intro hc; subst hc; simp at h0
  have h1 := List.getLast?_eq_some_getLast hne
  rw [h] at h1
  have h2 : b = l.getLast hne := Option.some_injective _ h1
  rw [h2]
  exact (List.getLast_eq_getElem hne).symm

omit [Fintype W] [DecidableEq W] in
/-- Equal list indices give equal elements. -/
private theorem getElem_idx_eq {l : List W} {i j : ℕ} (hij : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst hij
  rfl

omit [Fintype W] [DecidableEq W] in
/-- Extending a track `P` outside `{c₁, c₂}` by the marked edges `c₁a₁` and `c₂a₂` gives an odd
track between `c₁` and `c₂`. -/
private theorem exists_odd_track_between_cover {H : SimpleGraph W} {X : Set (Sym2 W)}
    (hnotrack : NoEvenTrackBetweenEdges H X) {c₁ c₂ a₁ a₂ : W} {P : List W}
    (hcover : X ⊆ incidentEdges H c₁ ∪ incidentEdges H c₂)
    (hc₁c₂ : c₁ ≠ c₂) (ha₁a₂ : a₁ ≠ a₂) (hc₁a₁ : H.Adj c₁ a₁) (hc₂a₂ : H.Adj c₂ a₂)
    (hX₁ : s(c₁, a₁) ∈ X) (hX₂ : s(c₂, a₂) ∈ X)
    (hP : IsTrackFrom H P a₁ a₂) (hc₁P : c₁ ∉ P) (hc₂P : c₂ ∉ P) :
    ∃ Q : List W, IsTrackFrom H Q c₁ c₂ ∧ ¬ Even (trackLength Q) := by
  obtain ⟨⟨hPne, hPnd, hPadj⟩, hPhead, hPlast⟩ := hP
  have hPlen : 2 ≤ P.length := by
    have hpos : 0 < P.length := List.length_pos_of_ne_nil hPne
    by_contra h
    have hone : P.length = 1 := by omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hone
    rw [hx] at hPhead hPlast
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hPhead hPlast
    exact ha₁a₂ (hPhead.symm.trans hPlast)
  have hPchain : List.IsChain H.Adj P := List.isChain_iff_getElem.mpr hPadj
  let Q : List W := c₁ :: (P ++ [c₂])
  have hQ : IsTrackFrom H Q c₁ c₂ := by
    refine ⟨⟨by simp [Q], ?_, ?_⟩, by simp [Q], ?_⟩
    · dsimp only [Q]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hPnd, by simp, ?_⟩⟩
      · intro h
        rcases List.mem_append.mp h with h | h
        · exact hc₁P h
        · exact hc₁c₂ (by simpa using h)
      · intro x hx y hy hxy
        have hyc : y = c₂ := by simpa using hy
        exact hc₂P (hyc ▸ hxy ▸ hx)
    · dsimp only [Q]
      have hchainQ : List.IsChain H.Adj (c₁ :: (P ++ [c₂])) := by
        refine List.isChain_cons.mpr ⟨?_, ?_⟩
        · intro x hx
          rw [Option.mem_def, List.head?_append, hPhead] at hx
          rw [← Option.some_injective _ hx]
          exact hc₁a₁
        · refine List.isChain_append.mpr ⟨hPchain, List.isChain_singleton _, ?_⟩
          intro x hx y hy
          rw [Option.mem_def, hPlast] at hx
          rw [Option.mem_def, List.head?_singleton] at hy
          rw [← Option.some_injective _ hx, ← Option.some_injective _ hy]
          exact hc₂a₂.symm
      exact List.isChain_iff_getElem.mp hchainQ
    · dsimp only [Q]
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
      simp
  obtain ⟨⟨-, hQnd, -⟩, -, hQlast⟩ := id hQ
  have hQlen : Q.length = P.length + 2 := by simp [Q]
  have hP0 : P[0]'(by omega) = a₁ := head_getElem hPhead (by omega)
  have hPl : P[P.length - 1]'(by omega) = a₂ := last_getElem hPlast (by omega)
  have hQ0 : Q[0]'(by omega) = c₁ := by simp [Q]
  have hQ1 : Q[1]'(by omega) = a₁ := by
    simp only [Q, List.getElem_cons_succ]
    rw [List.getElem_append_left (by omega), hP0]
  have hQn2 : Q[Q.length - 2]'(by omega) = a₂ := by
    rw [getElem_idx_eq (by omega : Q.length - 2 = (P.length - 1) + 1) (by omega) (by omega)]
    simp only [Q, List.getElem_cons_succ]
    rw [List.getElem_append_left (by omega), hPl]
  have hQn1 : Q[Q.length - 1]'(by omega) = c₂ := last_getElem hQlast (by omega)
  have hfirstX : s(Q[0], Q[1]) ∈ X := by rw [hQ0, hQ1]; exact hX₁
  have hlastX : s(Q[Q.length - 2], Q[Q.length - 1]) ∈ X := by
    rw [hQn2, hQn1, Sym2.eq_swap]; exact hX₂
  have hclean : ∀ e ∈ trackEdges Q,
      e ≠ s(Q[0], Q[1]) → e ≠ s(Q[Q.length - 2], Q[Q.length - 1]) → e ∉ X := by
    intro d ⟨i, hi, hid⟩ hd0 hdn hdX
    subst hid
    rcases hcover hdX with hc | hc
    · rcases Sym2.mem_iff.mp hc.2 with h | h
      · have hii : i = 0 := hQnd.getElem_inj_iff.mp (h.symm.trans hQ0.symm)
        subst i; exact hd0 rfl
      · have hii : i + 1 = 0 := hQnd.getElem_inj_iff.mp (h.symm.trans hQ0.symm)
        omega
    · rcases Sym2.mem_iff.mp hc.2 with h | h
      · have hii : i = Q.length - 1 := hQnd.getElem_inj_iff.mp (h.symm.trans hQn1.symm)
        omega
      · have hii : i + 1 = Q.length - 1 := hQnd.getElem_inj_iff.mp (h.symm.trans hQn1.symm)
        have hieq : i = Q.length - 2 := by omega
        subst i
        apply hdn
        exact congrArg (fun z : W => s(Q[Q.length - 2], z))
          (getElem_idx_eq (by omega) (by omega) (by omega))
  refine ⟨Q, hQ, fun heven => ?_⟩
  have h5 : 5 ≤ Q.length := by
    obtain ⟨k, hk⟩ := heven
    simp only [trackLength] at hk
    omega
  exact hnotrack ⟨Q, h5, hQ.1, heven, hfirstX, hlastX, hclean⟩

omit [DecidableEq W] [Fintype W] in
/-- Let `H` be bipartite and suppose there is no even track between edges of `X`. If `X` has two
disjoint edges, every edge of `X` is at `c₁` or `c₂`, and the vertices other than `c₁, c₂` form a
connected set, then `c₁` and `c₂` lie on different sides of the bipartition. -/
theorem differentBiparity_of_two_vertex_cover [Finite W] (H : SimpleGraph W) (hbip : H.IsBipartite)
    (X : Set (Sym2 W)) (hnotrack : NoEvenTrackBetweenEdges H X)
    (c₁ c₂ : W) (hconn : ConnectedSet H (({c₁, c₂} : Set W)ᶜ))
    (hcover : X ⊆ incidentEdges H c₁ ∪ incidentEdges H c₂)
    (hdisj : TwoDisjointEdges X) :
    DifferentBiparity H c₁ c₂ := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨e, heX, f, hfX, hef⟩ := hdisj
  obtain ⟨e₁, ⟨⟨he₁E, he₁c⟩, he₁X⟩, e₂, ⟨⟨he₂E, he₂c⟩, he₂X⟩, he₁e₂⟩ :
      ∃ e₁ ∈ incidentEdges H c₁ ∩ X, ∃ e₂ ∈ incidentEdges H c₂ ∩ X,
        DisjointEdges e₁ e₂ := by
    rcases hcover heX with he1 | he2
    · rcases hcover hfX with hf1 | hf2
      · exact False.elim (hef c₁ ⟨he1.2, hf1.2⟩)
      · exact ⟨e, ⟨he1, heX⟩, f, ⟨hf2, hfX⟩, hef⟩
    · rcases hcover hfX with hf1 | hf2
      · refine ⟨f, ⟨hf1, hfX⟩, e, ⟨he2, heX⟩, ?_⟩
        intro w hw
        exact hef w ⟨hw.2, hw.1⟩
      · exact False.elim (hef c₂ ⟨he2.2, hf2.2⟩)
  obtain ⟨a₁, he₁eq⟩ := Sym2.mem_iff_exists.mp he₁c
  obtain ⟨a₂, he₂eq⟩ := Sym2.mem_iff_exists.mp he₂c
  have hc₁a₁ : H.Adj c₁ a₁ := H.mem_edgeSet.mp (he₁eq ▸ he₁E)
  have hc₂a₂ : H.Adj c₂ a₂ := H.mem_edgeSet.mp (he₂eq ▸ he₂E)
  have ha₁c₂ : a₁ ≠ c₂ := fun h =>
    he₁e₂ c₂ ⟨by rw [← h, he₁eq]; simp, he₂c⟩
  have ha₂c₁ : a₂ ≠ c₁ := fun h =>
    he₁e₂ c₁ ⟨he₁c, by rw [← h, he₂eq]; simp⟩
  have ha₁a₂ : a₁ ≠ a₂ := fun h =>
    he₁e₂ a₁ ⟨by rw [he₁eq]; simp, by rw [h, he₂eq]; simp⟩
  have hc₁c₂ : c₁ ≠ c₂ := fun h => he₁e₂ c₁ ⟨he₁c, h ▸ he₂c⟩
  have ha₁S : a₁ ∈ (({c₁, c₂} : Set W)ᶜ) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hc₁a₁.ne', ha₁c₂⟩
  have ha₂S : a₂ ∈ (({c₁, c₂} : Set W)ᶜ) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ha₂c₁, hc₂a₂.ne'⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, P, hP, hPS, -, -⟩ :=
    exists_track_meeting_sets_only_at_ends
      H (({c₁, c₂} : Set W)ᶜ) {a₁} {a₂} hconn
      ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
      (Set.singleton_subset_iff.mpr ha₁S) (Set.singleton_subset_iff.mpr ha₂S)
  have hp₁eq : p₁ = a₁ := by simpa using hp₁
  have hp₂eq : p₂ = a₂ := by simpa using hp₂
  subst p₁
  subst p₂
  have hc₁P : c₁ ∉ P := fun h => (hPS c₁ h) (Or.inl rfl)
  have hc₂P : c₂ ∉ P := fun h => (hPS c₂ h) (Or.inr rfl)
  obtain ⟨Q, hQ, hQnotEven⟩ := exists_odd_track_between_cover hnotrack hcover hc₁c₂ ha₁a₂
    hc₁a₁ hc₂a₂ (he₁eq ▸ he₁X) (he₂eq ▸ he₂X) hP hc₁P hc₂P
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
  have hcolne : col c₁ ≠ col c₂ := fun hsame =>
    hQnotEven ((even_trackLength_iff col hQ).mpr hsame)
  intro R hR
  apply Nat.not_even_iff_odd.mp
  intro hReven
  exact hcolne ((even_trackLength_iff col hR).mp hReven)

end PaperLib.PerfectGraph
