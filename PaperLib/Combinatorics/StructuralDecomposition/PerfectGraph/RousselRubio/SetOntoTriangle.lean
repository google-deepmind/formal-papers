/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexPosition
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# Linking an anticonnected set onto a triangle

Let an anticonnected set `X` be linked onto a triangle `{a₁, a₂, a₃}` by paths `P₁, P₂, P₃`, where
`bᵢ` is the only `X`-complete vertex of `Pᵢ`. Then two of the paths have length zero, or one has
length zero and the other two have length one. In the second case every `X`-complete vertex sees one
of the two triangle vertices on the paths of length one.

## Main results

* `short_paths_of_set_linked_onto_triangle`: the paths are short

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.8)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Encoding infrastructure -/

section Helpers

variable {V : Type*}

/-- A list of length two is a two-element literal. -/
private theorem length_eq_two' {α : Type*} {l : List α} (h : l.length = 2) :
    ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

/-- A path of length `1` has exactly its two ends as vertices. -/
private theorem mem_of_pathLength_one' {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (h1 : pathLength P = 1) : ∀ x ∈ P, x = a ∨ x = b := by
  have hlen : P.length = 2 := by
    have := length_eq_pathLength_add_one hP.isPathList; omega
  obtain ⟨c, d, rfl⟩ := length_eq_two' hlen
  have hc : c = a := by simpa using hP.head?_eq
  have hd : d = b := by simpa using hP.getLast?_eq
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · exact Or.inl (h.trans hc)
  · exact Or.inr ((by simpa using h : x = d).trans hd)

/-- Concatenating two disjoint paths whose only cross-edge joins the end of the first to the start
of the second produces a path. -/
private theorem glue_path' {G : SimpleGraph V} {R S : List V} {u₀ u₁ w₀ w₁ : V}
    (hR : IsPathFrom G R u₀ u₁) (hS : IsPathFrom G S w₀ w₁)
    (hdisj : ∀ x ∈ R, x ∉ S)
    (hcross : ∀ x ∈ R, ∀ y ∈ S, (G.Adj x y ↔ (x = u₁ ∧ y = w₀))) :
    IsPathFrom G (R ++ S) u₀ w₁ := by
  obtain ⟨hRl, hRh, hRt⟩ := hR
  obtain ⟨hSl, hSh, hSt⟩ := hS
  have hm : 0 < R.length := path_length_pos hRl
  have hn : 0 < S.length := path_length_pos hSl
  have hRne : R ≠ [] := path_ne_nil hRl
  have hSne : S ≠ [] := path_ne_nil hSl
  have hRm : R[R.length - 1]'(by omega) = u₁ := getElem_last_of_getLast? hRt hm
  have hS0 : S[0]'hn = w₀ := getElem_zero_of_head? hSh hn
  have hRnd : R.Nodup := hRl.nodup
  have hSnd : S.Nodup := hSl.nodup
  have cross : ∀ (i j : ℕ) (hiR : i < R.length) (hjR : R.length ≤ j)
      (hi : i < (R ++ S).length) (hj : j < (R ++ S).length),
      (G.Adj ((R ++ S)[i]'hi) ((R ++ S)[j]'hj) ↔ (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hiR hjR hi hj
    have hiL : i < R.length + S.length := by simpa using hi
    have hjL : j < R.length + S.length := by simpa using hj
    have hjS : j - R.length < S.length := by omega
    rw [List.getElem_append_left hiR, List.getElem_append_right hjR,
      hcross (R[i]'hiR) (List.getElem_mem hiR) (S[j - R.length]'hjS) (List.getElem_mem hjS)]
    have e1 : (R[i]'hiR = u₁) ↔ i = R.length - 1 := by
      rw [← hRm]; exact hRnd.getElem_inj_iff
    have e2 : (S[j - R.length]'hjS = w₀) ↔ j - R.length = 0 := by
      rw [← hS0]; exact hSnd.getElem_inj_iff
    rw [e1, e2]
    omega
  refine ⟨⟨by simp [hRne], ?_, ?_⟩, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hRnd, hSnd, fun a ha b hb => by rintro rfl; exact hdisj a ha hb⟩
  · intro i j hi hj
    have hiL : i < R.length + S.length := by simpa using hi
    have hjL : j < R.length + S.length := by simpa using hj
    rcases lt_or_ge i R.length with hiR | hiR
    · rcases lt_or_ge j R.length with hjR | hjR
      · rw [List.getElem_append_left hiR, List.getElem_append_left hjR,
          path_adj_iff hRl hiR hjR]
      · exact cross i j hiR hjR hi hj
    · rcases lt_or_ge j R.length with hjR | hjR
      · rw [SimpleGraph.adj_comm, cross j i hjR hiR hj hi]
        constructor <;> (intro h; omega)
      · have hiS : i - R.length < S.length := by omega
        have hjS : j - R.length < S.length := by omega
        rw [List.getElem_append_right hiR, List.getElem_append_right hjR,
          path_adj_iff hSl hiS hjS]
        omega
  · rw [List.head?_append, hRh]; rfl
  · rw [List.getLast?_append_of_ne_nil _ hSne]; exact hSt

end Helpers

/-! ### The contradiction step -/

section Core

variable {V : Type*}
/-- An `X`-complete edge inside `P₁.reverse ++ P₂` forces `b₁ = a₁` and `b₂ = a₂`. -/
private theorem ends_eq_of_complete_edge_glue {G : SimpleGraph V} {X : Set V}
    {a₁ a₂ b₁ b₂ : V} {P₁ P₂ : List V}
    (he₁ : IsPathFrom G P₁ a₁ b₁) (he₂ : IsPathFrom G P₂ a₂ b₂)
    (hu₁ : ∀ w ∈ P₁, (VertexComplete G w X ↔ w = b₁))
    (hu₂ : ∀ w ∈ P₂, (VertexComplete G w X ↔ w = b₂))
    (hc12 : ∀ x ∈ P₁, ∀ y ∈ P₂, (G.Adj x y ↔ (x = a₁ ∧ y = a₂)))
    (hedge : ∃ u ∈ P₁.reverse ++ P₂, ∃ v ∈ P₁.reverse ++ P₂, EdgeComplete G X u v) :
    b₁ = a₁ ∧ b₂ = a₂ := by
  obtain ⟨u, hu, v, hv, hadj, huc, hvc⟩ := hedge
  have hclass : ∀ w, w ∈ P₁.reverse ++ P₂ → VertexComplete G w X → w = b₁ ∨ w = b₂ := by
    intro w hw hwc
    rcases List.mem_append.mp hw with h | h
    · exact Or.inl ((hu₁ w (List.mem_reverse.mp h)).mp hwc)
    · exact Or.inr ((hu₂ w h).mp hwc)
  have hab : G.Adj b₁ b₂ := by
    rcases hclass u hu huc with hu' | hu' <;> rcases hclass v hv hvc with hv' | hv'
    · exact absurd (hu'.trans hv'.symm) (G.ne_of_adj hadj)
    · rw [← hu', ← hv']; exact hadj
    · rw [← hv', ← hu']; exact hadj.symm
    · exact absurd (hu'.trans hv'.symm) (G.ne_of_adj hadj)
  exact (hc12 b₁ (isPathFrom_ends_mem he₁).2 b₂ (isPathFrom_ends_mem he₂).2).mp hab

/-- An `X`-complete vertex `z` missing the first two vertices of an odd path `Q` of length at least
five with `X`-complete ends and no `X`-complete edge cannot see two distinct interior vertices of
`Q`. -/
private theorem no_long [Finite V] {G : SimpleGraph V} {X : Set V} (hG : IsBerge G)
    (hX : AnticonnectedSet G X) {Q : List V} {c d z t₁ t₂ : V}
    (hQ : IsPathFrom G Q c d) (hQX : ∀ w ∈ Q, w ∉ X)
    (hQodd : Odd (pathLength Q)) (hQ5 : 5 ≤ pathLength Q)
    (hcc : VertexComplete G c X) (hdc : VertexComplete G d X)
    (hnoedge : ¬ ∃ u ∈ Q, ∃ v ∈ Q, EdgeComplete G X u v)
    (hz : VertexComplete G z X)
    (hzc : ¬ G.Adj z c) (hzq2 : ∀ (h : 1 < Q.length), ¬ G.Adj z (Q[1]'h))
    (ht₁ : t₁ ∈ interior Q) (ht₂ : t₂ ∈ interior Q)
    (hzt₁ : G.Adj z t₁) (hzt₂ : G.Adj z t₂) (hne : t₁ ≠ t₂) :
    False := by
  classical
  have := Fintype.ofFinite V
  have hQlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQ.isPathList
  obtain ⟨q1, Q', hQ'⟩ : ∃ x l, Q = x :: l := by
    cases Q with
    | nil => exact absurd rfl hQ.ne_nil
    | cons x l => exact ⟨x, l, rfl⟩
  have hQ6 : 6 ≤ Q.length := by omega
  obtain ⟨q2, Q'', hQ''⟩ : ∃ x l, Q' = x :: l := by
    cases Q' with
    | nil => exfalso; rw [hQ'] at hQ6; simp at hQ6
    | cons x l => exact ⟨x, l, rfl⟩
  have hQshape : Q = q1 :: q2 :: Q'' := by rw [hQ', hQ'']
  have hq1 : q1 = c := by
    have := hQ.head?_eq
    rw [hQshape] at this
    simpa using this
  have h1lt : 1 < Q.length := by omega
  have hQ1 : (Q[1]'h1lt) = q2 := by simp [hQshape]
  obtain ⟨pn1, hpn1⟩ : ∃ x, Q.dropLast.getLast? = some x := by
    have hne' : Q.dropLast ≠ [] := by
      intro h
      have : Q.dropLast.length = 0 := by rw [h]; rfl
      rw [List.length_dropLast] at this
      omega
    exact ⟨Q.dropLast.getLast hne', List.getLast?_eq_some_getLast hne'⟩
  have hshape' : Q = c :: q2 :: Q'' := by rw [hQshape, hq1]
  rcases adj_first_two_or_only_penultimate G hG X hX Q c q2 pn1 d Q'' hQ.isPathList hshape' hpn1
      hQ.getLast?_eq hQX hQodd hcc hdc hnoedge z hz with (hadj | hadj) | hsingle
  · exact hzc hadj
  · exact hzq2 h1lt (hQ1 ▸ hadj)
  · have e₁ : t₁ = pn1 := by
      rw [← Set.mem_singleton_iff, ← hsingle]
      exact ⟨ht₁, hzt₁⟩
    have e₂ : t₂ = pn1 := by
      rw [← Set.mem_singleton_iff, ← hsingle]
      exact ⟨ht₂, hzt₂⟩
    exact hne (e₁.trans e₂.symm)

/-- The case where `Q` has length at least five and `P₁` has length at least two. Stated so that
the `P₁ ↔ P₂` symmetry is a pure argument swap at the two call sites. -/
private theorem long_contra [Finite V] {G : SimpleGraph V} {X : Set V} (hG : IsBerge G)
    (hX : AnticonnectedSet G X) {a₁ a₂ a₃ b₁ b₂ : V} {P₁ P₂ : List V}
    (he₁ : IsPathFrom G P₁ a₁ b₁) (he₂ : IsPathFrom G P₂ a₂ b₂)
    (hu₁ : ∀ w ∈ P₁, (VertexComplete G w X ↔ w = b₁))
    (hu₂ : ∀ w ∈ P₂, (VertexComplete G w X ↔ w = b₂))
    (hP₁X : ∀ w ∈ P₁, w ∉ X) (hP₂X : ∀ w ∈ P₂, w ∉ X)
    (hd12 : ∀ x ∈ P₁, x ∉ P₂)
    (hc12 : ∀ x ∈ P₁, ∀ y ∈ P₂, (G.Adj x y ↔ (x = a₁ ∧ y = a₂)))
    (hc13 : ∀ x ∈ P₁, (G.Adj x a₃ ↔ x = a₁))
    (hc23 : ∀ x ∈ P₂, (G.Adj x a₃ ↔ x = a₂))
    (ha₃c : VertexComplete G a₃ X)
    (hl₁ : 2 ≤ pathLength P₁) (hl₂ : 1 ≤ pathLength P₂)
    (hpar : pathLength P₁ % 2 = pathLength P₂ % 2) :
    False := by
  classical
  have := Fintype.ofFinite V
  have hP₁l : IsPathList G P₁ := he₁.isPathList
  have hP₂l : IsPathList G P₂ := he₂.isPathList
  have hlen₁ : P₁.length = pathLength P₁ + 1 := length_eq_pathLength_add_one hP₁l
  have hlen₂ : P₂.length = pathLength P₂ + 1 := length_eq_pathLength_add_one hP₂l
  have ha₁P₁ : a₁ ∈ P₁ := (isPathFrom_ends_mem he₁).1
  have hb₁P₁ : b₁ ∈ P₁ := (isPathFrom_ends_mem he₁).2
  have ha₂P₂ : a₂ ∈ P₂ := (isPathFrom_ends_mem he₂).1
  have hb₂P₂ : b₂ ∈ P₂ := (isPathFrom_ends_mem he₂).2
  have ha₁b₁ : a₁ ≠ b₁ := isPathFrom_ends_ne he₁ (by omega)
  have ha₂b₂ : a₂ ≠ b₂ := isPathFrom_ends_ne he₂ (by omega)
  have hrev : IsPathFrom G P₁.reverse b₁ a₁ := isPathFrom_reverse he₁
  have hQ : IsPathFrom G (P₁.reverse ++ P₂) b₁ b₂ :=
    glue_path' hrev he₂ (fun x hx => hd12 x (List.mem_reverse.mp hx))
      (fun x hx y hy => hc12 x (List.mem_reverse.mp hx) y hy)
  have hmemQ : ∀ w, w ∈ P₁.reverse ++ P₂ ↔ (w ∈ P₁ ∨ w ∈ P₂) := by
    intro w; simp [List.mem_append]
  have hQlen : (P₁.reverse ++ P₂).length = P₁.length + P₂.length := by simp
  have hQpl : pathLength (P₁.reverse ++ P₂) = pathLength P₁ + pathLength P₂ + 1 := by
    simp only [pathLength, hQlen]; omega
  have hQX : ∀ w ∈ P₁.reverse ++ P₂, w ∉ X := fun w hw =>
    ((hmemQ w).mp hw).elim (hP₁X w) (hP₂X w)
  have hb₁c : VertexComplete G b₁ X := (hu₁ b₁ hb₁P₁).mpr rfl
  have hb₂c : VertexComplete G b₂ X := (hu₂ b₂ hb₂P₂).mpr rfl
  have hnoedge : ¬ ∃ u ∈ P₁.reverse ++ P₂, ∃ v ∈ P₁.reverse ++ P₂, EdgeComplete G X u v :=
    fun hedge => ha₁b₁ (ends_eq_of_complete_edge_glue he₁ he₂ hu₁ hu₂ hc12 hedge).1.symm
  have hzc : ¬ G.Adj a₃ b₁ := fun h => ha₁b₁ ((hc13 b₁ hb₁P₁).mp h.symm).symm
  have hzq2 : ∀ (h : 1 < (P₁.reverse ++ P₂).length), ¬ G.Adj a₃ ((P₁.reverse ++ P₂)[1]'h) := by
    intro h hadj
    have h1r : 1 < P₁.reverse.length := by rw [List.length_reverse]; omega
    have hget : (P₁.reverse ++ P₂)[1]'h = P₁.reverse[1]'h1r := List.getElem_append_left h1r
    have hget2 : P₁.reverse[1]'h1r = P₁[P₁.length - 1 - 1]'(by omega) := by
      simp only [List.getElem_reverse]
    rw [hget, hget2] at hadj
    have hmem : (P₁[P₁.length - 1 - 1]'(by omega)) ∈ P₁ := List.getElem_mem _
    have heq := (hc13 _ hmem).mp hadj.symm
    have h0 : (P₁[0]'(by omega)) = a₁ := getElem_zero_of_head? he₁.head?_eq (by omega)
    have : (P₁[P₁.length - 1 - 1]'(by omega)) = (P₁[0]'(by omega)) := by rw [heq, h0]
    have := hP₁l.nodup.getElem_inj_iff.mp this
    omega
  have hint₁ : a₁ ∈ interior (P₁.reverse ++ P₂) :=
    (mem_interior_iff_of_pathFrom hQ).mpr
      ⟨(hmemQ a₁).mpr (Or.inl ha₁P₁), ha₁b₁, fun h => hd12 a₁ ha₁P₁ (h ▸ hb₂P₂)⟩
  have hint₂ : a₂ ∈ interior (P₁.reverse ++ P₂) :=
    (mem_interior_iff_of_pathFrom hQ).mpr
      ⟨(hmemQ a₂).mpr (Or.inr ha₂P₂), fun h => hd12 b₁ hb₁P₁ (h ▸ ha₂P₂), ha₂b₂⟩
  have hadj₁ : G.Adj a₃ a₁ := ((hc13 a₁ ha₁P₁).mpr rfl).symm
  have hadj₂ : G.Adj a₃ a₂ := ((hc23 a₂ ha₂P₂).mpr rfl).symm
  have hane : a₁ ≠ a₂ := fun h => hd12 a₁ ha₁P₁ (h ▸ ha₂P₂)
  refine no_long hG hX hQ hQX ?_ (by omega) hb₁c hb₂c hnoedge ha₃c hzc hzq2
    hint₁ hint₂ hadj₁ hadj₂ hane
  rw [Nat.odd_iff, hQpl]
  omega

/-- When `P₁` and `P₂` have the same parity of length and are disjoint from `X`, either two of
`P₁, P₂, P₃` have length zero, or `P₃` has length zero and `P₁, P₂` have length one. -/
private theorem core [Finite V] {G : SimpleGraph V} {X : Set V} (hG : IsBerge G)
    (hX : AnticonnectedSet G X) {a₁ a₂ a₃ b₁ b₂ b₃ : V} {P₁ P₂ P₃ : List V}
    (he₁ : IsPathFrom G P₁ a₁ b₁) (he₂ : IsPathFrom G P₂ a₂ b₂)
    (he₃ : IsPathFrom G P₃ a₃ b₃)
    (hu₁ : ∀ w ∈ P₁, (VertexComplete G w X ↔ w = b₁))
    (hu₂ : ∀ w ∈ P₂, (VertexComplete G w X ↔ w = b₂))
    (hu₃ : ∀ w ∈ P₃, (VertexComplete G w X ↔ w = b₃))
    (hP₁X : ∀ w ∈ P₁, w ∉ X) (hP₂X : ∀ w ∈ P₂, w ∉ X)
    (hd12 : ∀ x ∈ P₁, x ∉ P₂)
    (hc12 : ∀ x ∈ P₁, ∀ y ∈ P₂, (G.Adj x y ↔ (x = a₁ ∧ y = a₂)))
    (hc13 : ∀ x ∈ P₁, ∀ y ∈ P₃, (G.Adj x y ↔ (x = a₁ ∧ y = a₃)))
    (hc23 : ∀ x ∈ P₂, ∀ y ∈ P₃, (G.Adj x y ↔ (x = a₂ ∧ y = a₃)))
    (hpar : pathLength P₁ % 2 = pathLength P₂ % 2) :
    (pathLength P₁ = 0 ∧ pathLength P₂ = 0) ∨ (pathLength P₁ = 0 ∧ pathLength P₃ = 0) ∨
    (pathLength P₂ = 0 ∧ pathLength P₃ = 0) ∨
    (pathLength P₃ = 0 ∧ pathLength P₁ = 1 ∧ pathLength P₂ = 1 ∧
      ∀ v : V, VertexComplete G v X → G.Adj v a₁ ∨ G.Adj v a₂) := by
  classical
  have := Fintype.ofFinite V
  by_cases hz : pathLength P₁ = 0 ∧ pathLength P₂ = 0
  · exact Or.inl hz
  have hb₁c : VertexComplete G b₁ X := (hu₁ b₁ (isPathFrom_ends_mem he₁).2).mpr rfl
  have hb₂c : VertexComplete G b₂ X := (hu₂ b₂ (isPathFrom_ends_mem he₂).2).mpr rfl
  have hb₃P₃ : b₃ ∈ P₃ := (isPathFrom_ends_mem he₃).2
  have hb₃c : VertexComplete G b₃ X := (hu₃ b₃ hb₃P₃).mpr rfl
  have hQ : IsPathFrom G (P₁.reverse ++ P₂) b₁ b₂ :=
    glue_path' (isPathFrom_reverse he₁) he₂ (fun x hx => hd12 x (List.mem_reverse.mp hx))
      (fun x hx y hy => hc12 x (List.mem_reverse.mp hx) y hy)
  have hmemQ : ∀ w, w ∈ P₁.reverse ++ P₂ ↔ (w ∈ P₁ ∨ w ∈ P₂) := by
    intro w; simp [List.mem_append]
  have hQpl : pathLength (P₁.reverse ++ P₂) = pathLength P₁ + pathLength P₂ + 1 := by
    have h1 : P₁.length = pathLength P₁ + 1 := length_eq_pathLength_add_one he₁.isPathList
    have h2 : P₂.length = pathLength P₂ + 1 := length_eq_pathLength_add_one he₂.isPathList
    simp only [pathLength, List.length_append, List.length_reverse]; omega
  have hQodd : Odd (pathLength (P₁.reverse ++ P₂)) := by rw [Nat.odd_iff, hQpl]; omega
  have hQX : ∀ w ∈ P₁.reverse ++ P₂, w ∉ X := fun w hw =>
    ((hmemQ w).mp hw).elim (hP₁X w) (hP₂X w)
  have hnoedge : ¬ ∃ u ∈ P₁.reverse ++ P₂, ∃ v ∈ P₁.reverse ++ P₂, EdgeComplete G X u v := by
    intro hedge
    obtain ⟨hba, hbb⟩ := ends_eq_of_complete_edge_glue he₁ he₂ hu₁ hu₂ hc12 hedge
    refine hz ⟨?_, ?_⟩
    · by_contra hc; exact isPathFrom_ends_ne he₁ (by omega) hba.symm
    · by_contra hc; exact isPathFrom_ends_ne he₂ (by omega) hbb.symm
  have h22 := exists_interior_adj_of_vertexComplete G hG X hX (P₁.reverse ++ P₂) b₁ b₂ hQ hQX hQodd
      hb₁c hb₂c hnoedge
  have hb₃a₃ : b₃ = a₃ := by
    obtain ⟨w, hwi, hwadj⟩ := h22 b₃ hb₃c
    rcases (hmemQ w).mp (interior_subset hwi) with h | h
    · exact ((hc13 w h b₃ hb₃P₃).mp hwadj.symm).2
    · exact ((hc23 w h b₃ hb₃P₃).mp hwadj.symm).2
  have hl₃ : pathLength P₃ = 0 := by
    by_contra hc; exact isPathFrom_ends_ne he₃ (by omega) hb₃a₃.symm
  by_cases hz₁ : pathLength P₁ = 0
  · exact Or.inr (Or.inl ⟨hz₁, hl₃⟩)
  by_cases hz₂ : pathLength P₂ = 0
  · exact Or.inr (Or.inr (Or.inl ⟨hz₂, hl₃⟩))
  by_cases h3 : pathLength P₁ = 1 ∧ pathLength P₂ = 1
  · refine Or.inr (Or.inr (Or.inr ⟨hl₃, h3.1, h3.2, fun v hv => ?_⟩))
    obtain ⟨w, hwi, hwadj⟩ := h22 v hv
    obtain ⟨hwQ, hwb₁, hwb₂⟩ := (mem_interior_iff_of_pathFrom hQ).mp hwi
    rcases (hmemQ w).mp hwQ with h | h
    · rcases mem_of_pathLength_one' he₁ h3.1 w h with rfl | rfl
      · exact Or.inl hwadj
      · exact absurd rfl hwb₁
    · rcases mem_of_pathLength_one' he₂ h3.2 w h with rfl | rfl
      · exact Or.inr hwadj
      · exact absurd rfl hwb₂
  exfalso
  have hc13' : ∀ x ∈ P₁, (G.Adj x a₃ ↔ x = a₁) := fun x hx => by
    rw [hc13 x hx a₃ (hb₃a₃ ▸ hb₃P₃)]; simp
  have hc23' : ∀ x ∈ P₂, (G.Adj x a₃ ↔ x = a₂) := fun x hx => by
    rw [hc23 x hx a₃ (hb₃a₃ ▸ hb₃P₃)]; simp
  have ha₃c : VertexComplete G a₃ X := hb₃a₃ ▸ hb₃c
  have hlong2 : 2 ≤ pathLength P₁ ∨ 2 ≤ pathLength P₂ := by
    by_contra hcon; push Not at hcon; exact h3 ⟨by omega, by omega⟩
  rcases hlong2 with hlong | hlong
  · exact long_contra hG hX he₁ he₂ hu₁ hu₂ hP₁X hP₂X hd12 hc12 hc13' hc23' ha₃c hlong
      (by omega) hpar
  · exact long_contra hG hX he₂ he₁ hu₂ hu₁ hP₂X hP₁X (fun x hx hx' => hd12 x hx' hx)
      (fun x hx y hy => by rw [SimpleGraph.adj_comm, hc12 y hy x hx]; exact and_comm)
      hc23' hc13' ha₃c hlong (by omega) hpar.symm

/-- If one of three paths linked onto a triangle meets `X`, the other two have length zero. -/
private theorem zero_lengths_of_path_meets_set {G : SimpleGraph V} {X : Set V}
    {Q R S : List V} {a a' b' a'' b'' : V}
    (hR : IsPathFrom G R a' b') (hS : IsPathFrom G S a'' b'')
    (hb'c : VertexComplete G b' X) (hb''c : VertexComplete G b'' X)
    (hcQR : ∀ x ∈ Q, ∀ y ∈ R, (G.Adj x y ↔ (x = a ∧ y = a')))
    (hcQS : ∀ x ∈ Q, ∀ y ∈ S, (G.Adj x y ↔ (x = a ∧ y = a'')))
    (hmeet : ∃ w ∈ Q, w ∈ X) :
    pathLength R = 0 ∧ pathLength S = 0 := by
  obtain ⟨w, hwQ, hwX⟩ := hmeet
  have h1 := (hcQR w hwQ b' (isPathFrom_ends_mem hR).2).mp (hb'c w hwX).symm
  have h2 := (hcQS w hwQ b'' (isPathFrom_ends_mem hS).2).mp (hb''c w hwX).symm
  exact ⟨by by_contra hc; exact isPathFrom_ends_ne hR (by omega) h1.2.symm,
    by by_contra hc; exact isPathFrom_ends_ne hS (by omega) h2.2.symm⟩

end Core

variable {V : Type*}
/-- Let `G` be Berge and `X` anticonnected, and let `X` be linked onto the triangle `{a₁, a₂, a₃}`
by paths `P₁, P₂, P₃`. For each `i`, let `Pᵢ` go from `aᵢ` to `bᵢ`, where `bᵢ` is the only
`X`-complete vertex of `Pᵢ`. Then at least two of the paths have length zero, or one has length zero
and the other two have length one. In the second case, every `X`-complete vertex is adjacent to one
of the two vertices `aᵢ` at the ends of the paths of length one. This is statement 2.8 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem short_paths_of_set_linked_onto_triangle [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V)
    (hX : AnticonnectedSet G X) (a₁ a₂ a₃ b₁ b₂ b₃ : V) (P₁ P₂ P₃ : List V)
    (hlink : SetLinkedOntoTriangle G X a₁ a₂ a₃ P₁ P₂ P₃)
    (he₁ : IsPathFrom G P₁ a₁ b₁) (he₂ : IsPathFrom G P₂ a₂ b₂)
    (he₃ : IsPathFrom G P₃ a₃ b₃)
    (hu₁ : ∀ w ∈ P₁, (VertexComplete G w X ↔ w = b₁))
    (hu₂ : ∀ w ∈ P₂, (VertexComplete G w X ↔ w = b₂))
    (hu₃ : ∀ w ∈ P₃, (VertexComplete G w X ↔ w = b₃)) :
    ((pathLength P₁ = 0 ∧ pathLength P₂ = 0) ∨
      (pathLength P₁ = 0 ∧ pathLength P₃ = 0) ∨
      (pathLength P₂ = 0 ∧ pathLength P₃ = 0)) ∨
    ((pathLength P₃ = 0 ∧ pathLength P₁ = 1 ∧ pathLength P₂ = 1 ∧
        ∀ v : V, VertexComplete G v X → G.Adj v a₁ ∨ G.Adj v a₂) ∨
      (pathLength P₂ = 0 ∧ pathLength P₁ = 1 ∧ pathLength P₃ = 1 ∧
        ∀ v : V, VertexComplete G v X → G.Adj v a₁ ∨ G.Adj v a₃) ∨
      (pathLength P₁ = 0 ∧ pathLength P₂ = 1 ∧ pathLength P₃ = 1 ∧
        ∀ v : V, VertexComplete G v X → G.Adj v a₂ ∨ G.Adj v a₃)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, ⟨hd12, hd13, hd23⟩, -, ⟨hc12, hc13, hc23⟩, -⟩ := hlink
  have hb₁c : VertexComplete G b₁ X := (hu₁ b₁ (isPathFrom_ends_mem he₁).2).mpr rfl
  have hb₂c : VertexComplete G b₂ X := (hu₂ b₂ (isPathFrom_ends_mem he₂).2).mpr rfl
  have hb₃c : VertexComplete G b₃ X := (hu₃ b₃ (isPathFrom_ends_mem he₃).2).mpr rfl
  have hsym : ∀ {Q R : List V} {u v : V},
      (∀ x ∈ Q, ∀ y ∈ R, (G.Adj x y ↔ (x = u ∧ y = v))) →
      (∀ x ∈ R, ∀ y ∈ Q, (G.Adj x y ↔ (x = v ∧ y = u))) :=
    fun h x hx y hy => by rw [SimpleGraph.adj_comm, h y hy x hx]; exact and_comm
  by_cases hm₁ : ∃ w ∈ P₁, w ∈ X
  · exact Or.inl (Or.inr (Or.inr
      (zero_lengths_of_path_meets_set he₂ he₃ hb₂c hb₃c hc12 hc13 hm₁)))
  by_cases hm₂ : ∃ w ∈ P₂, w ∈ X
  · exact Or.inl (Or.inr (Or.inl
      (zero_lengths_of_path_meets_set he₁ he₃ hb₁c hb₃c (hsym hc12) hc23 hm₂)))
  by_cases hm₃ : ∃ w ∈ P₃, w ∈ X
  · exact Or.inl (Or.inl
      (zero_lengths_of_path_meets_set he₁ he₂ hb₁c hb₂c (hsym hc13) (hsym hc23) hm₃))
  have hP₁X : ∀ w ∈ P₁, w ∉ X := fun w hw hwX => hm₁ ⟨w, hw, hwX⟩
  have hP₂X : ∀ w ∈ P₂, w ∉ X := fun w hw hwX => hm₂ ⟨w, hw, hwX⟩
  have hP₃X : ∀ w ∈ P₃, w ∉ X := fun w hw hwX => hm₃ ⟨w, hw, hwX⟩
  have hpar3 : pathLength P₁ % 2 = pathLength P₂ % 2 ∨ pathLength P₁ % 2 = pathLength P₃ % 2 ∨
      pathLength P₂ % 2 = pathLength P₃ % 2 := by omega
  rcases hpar3 with hpar | hpar | hpar
  · rcases core hG hX he₁ he₂ he₃ hu₁ hu₂ hu₃ hP₁X hP₂X hd12 hc12 hc13 hc23 hpar with
      h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
  · rcases core hG hX he₁ he₃ he₂ hu₁ hu₃ hu₂ hP₁X hP₃X hd13 hc13 hc12 (hsym hc23) hpar with
      h | h | h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inr ⟨h.2, h.1⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases core hG hX he₂ he₃ he₁ hu₂ hu₃ hu₁ hP₂X hP₃X hd23 hc23 (hsym hc12) (hsym hc13) hpar with
      h | h | h | h
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inl (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨h.2, h.1⟩))
    · exact Or.inr (Or.inr (Or.inr h))

end PaperLib.PerfectGraph
