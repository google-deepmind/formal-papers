/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Dictionary.FlatComponents
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Dictionary.KnotBranches
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Labels
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Local and resolving sets of a knot with short antipaths

Let a knot have antipaths of length one. Then the four triples `{x₁, x₂, a₁}`, `{x₁, y₂, a₂}`, `{y₁,
y₂, b₁}` and `{y₁, x₂, b₂}` at its corners are exactly the triangles of the subgraph induced on its
vertex set. Removing the triangle edges leaves the two paths and the four antipath vertices as flat
components. This file shows that a set is local for the knot exactly when it lies in a corner
triangle or in one flat component. It also shows that a set resolves the knot exactly when it misses
at most one vertex of each triangle and meets both `P₁` and `P₂`.

## Main results

* `localForKnot_iff_intrinsic`: local sets of the knot
* `resolvesKnot_iff_intrinsic`: resolving sets of the knot

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- An induced path contains no triangle. -/
private theorem path_no_triangle {F : SimpleGraph V} {p : List V}
    (hp : IsPathList F p) {a b c : V} (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p)
    (hab : F.Adj a b) (hbc : F.Adj b c) (hca : F.Adj c a) : False := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  have h1 := (path_adj_iff hp hi hj).mp hab
  have h2 := (path_adj_iff hp hj hk).mp hbc
  have h3 := (path_adj_iff hp hk hi).mp hca
  omega

omit [Fintype V] [DecidableEq V] in
/-- Rotating a three-element set left preserves the set. -/
private theorem triple_rot_left (a b c : V) : ({a, b, c} : Set V) = {b, c, a} := by
  ext z
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

omit [Fintype V] [DecidableEq V] in
/-- Rotating a three-element set right preserves the set. -/
private theorem triple_rot_right (a b c : V) : ({a, b, c} : Set V) = {c, a, b} := by
  ext z
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

omit [Fintype V] [DecidableEq V] in
/-- Reversing a three-element set preserves the set. -/
private theorem triple_rev (a b c : V) : ({a, b, c} : Set V) = {c, b, a} := by
  ext z
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

omit [Fintype V] [DecidableEq V] in
/-- Swapping the first two elements of a three-element set preserves the set. -/
private theorem triple_swap12 (a b c : V) : ({a, b, c} : Set V) = {b, a, c} := by
  ext z
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

omit [Fintype V] [DecidableEq V] in
/-- The two ends of a length-one antipath are nonadjacent in `G`. -/
private theorem not_adj_of_antipath_eq_pair {G : SimpleGraph V} {Q : List V} {x y : V}
    (hQ : IsAntipathFrom G Q x y) (hQeq : Q = [x, y]) : ¬ G.Adj x y := by
  have hQ' : IsPathList Gᶜ [x, y] := hQeq ▸ hQ.1
  exact ((path_adj_iff hQ' (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl)).2

omit [Fintype V] [DecidableEq V] in
/-- Every knot with length-one antipaths has the four antipath-to-antipath edges and eight
path-end-to-antipath edges at its corners. -/
private theorem knot_short_antipath_edges {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂) :
    G.Adj x₁ x₂ ∧ G.Adj x₁ y₂ ∧ G.Adj y₁ x₂ ∧ G.Adj y₁ y₂ ∧
    G.Adj a₁ x₁ ∧ G.Adj a₁ x₂ ∧ G.Adj b₁ y₁ ∧ G.Adj b₁ y₂ ∧
    G.Adj a₂ x₁ ∧ G.Adj a₂ y₂ ∧ G.Adj b₂ y₁ ∧ G.Adj b₂ x₂ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hcomp, hE11, hE12, hE21, hE22, -⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  have ha₁ := (isPathFrom_ends_mem hP₁).1
  have hb₁ := (isPathFrom_ends_mem hP₁).2
  have ha₂ := (isPathFrom_ends_mem hP₂).1
  have hb₂ := (isPathFrom_ends_mem hP₂).2
  have hx₁ := (isPathFrom_ends_mem hQ₁).1
  have hy₁ := (isPathFrom_ends_mem hQ₁).2
  have hx₂ := (isPathFrom_ends_mem hQ₂).1
  have hy₂ := (isPathFrom_ends_mem hQ₂).2
  exact ⟨hcomp hx₁ hx₂, hcomp hx₁ hy₂, hcomp hy₁ hx₂, hcomp hy₁ hy₂,
    (hE11 a₁ ha₁ x₁ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
    (hE12 a₁ ha₁ x₂ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
    (hE11 b₁ hb₁ y₁ (by simp)).2 (Or.inr ⟨rfl, rfl⟩),
    (hE12 b₁ hb₁ y₂ (by simp)).2 (Or.inr ⟨rfl, rfl⟩),
    (hE21 a₂ ha₂ x₁ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
    (hE22 a₂ ha₂ y₂ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
    (hE21 b₂ hb₂ y₁ (by simp)).2 (Or.inr ⟨rfl, rfl⟩),
    (hE22 b₂ hb₂ x₂ (by simp)).2 (Or.inr ⟨rfl, rfl⟩)⟩

omit [Fintype V] [DecidableEq V] in
/-- Identify which end of `P₁` or `P₂` is adjacent to a given antipath end. -/
private theorem knot_path_end_of_adj_antipath {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂) :
    (∀ t ∈ P₁, ∀ q : V, (q = x₁ ∨ q = x₂) → G.Adj t q → t = a₁) ∧
    (∀ t ∈ P₁, ∀ q : V, (q = y₁ ∨ q = y₂) → G.Adj t q → t = b₁) ∧
    (∀ t ∈ P₂, ∀ q : V, (q = x₁ ∨ q = y₂) → G.Adj t q → t = a₂) ∧
    (∀ t ∈ P₂, ∀ q : V, (q = y₁ ∨ q = x₂) → G.Adj t q → t = b₂) := by
  obtain ⟨-, -, -, -, -, -, -, -, hlenQ₁, hlenQ₂, -, -, hE11, hE12, hE21, hE22, -⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  have hx₁y₁ : x₁ ≠ y₁ := isPathFrom_ends_ne hQ₁ hlenQ₁
  have hx₂y₂ : x₂ ≠ y₂ := isPathFrom_ends_ne hQ₂ hlenQ₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro t ht q (rfl | rfl) hadj
    · rcases (hE11 t ht q (by simp)).1 hadj with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd h hx₁y₁
    · rcases (hE12 t ht q (by simp)).1 hadj with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd h hx₂y₂
  · rintro t ht q (rfl | rfl) hadj
    · rcases (hE11 t ht q (by simp)).1 hadj with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h.symm hx₁y₁
      · exact h
    · rcases (hE12 t ht q (by simp)).1 hadj with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h.symm hx₂y₂
      · exact h
  · rintro t ht q (rfl | rfl) hadj
    · rcases (hE21 t ht q (by simp)).1 hadj with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd h hx₁y₁
    · rcases (hE22 t ht q (by simp)).1 hadj with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd h hx₂y₂.symm
  · rintro t ht q (rfl | rfl) hadj
    · rcases (hE21 t ht q (by simp)).1 hadj with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h.symm hx₁y₁
      · exact h
    · rcases (hE22 t ht q (by simp)).1 hadj with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h hx₂y₂
      · exact h

omit [Fintype V] [DecidableEq V] in
/-- A triangle with one path vertex and two antipath vertices in a short-antipath knot is one of
the four corner triangles. -/
private lemma knot_corner_of_one_path_two_antipath {G : SimpleGraph V} {P₁ P₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V}
    (ha₁b₁ : a₁ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂) (hnQ₁ : ¬ G.Adj x₁ y₁) (hnQ₂ : ¬ G.Adj x₂ y₂)
    (p1x : ∀ t ∈ P₁, ∀ q : V, (q = x₁ ∨ q = x₂) → G.Adj t q → t = a₁)
    (p1y : ∀ t ∈ P₁, ∀ q : V, (q = y₁ ∨ q = y₂) → G.Adj t q → t = b₁)
    (p2a : ∀ t ∈ P₂, ∀ q : V, (q = x₁ ∨ q = y₂) → G.Adj t q → t = a₂)
    (p2b : ∀ t ∈ P₂, ∀ q : V, (q = y₁ ∨ q = x₂) → G.Adj t q → t = b₂)
    {t q r : V} (ht : t ∈ P₁ ∨ t ∈ P₂)
    (hq : q = x₁ ∨ q = y₁ ∨ q = x₂ ∨ q = y₂) (hr : r = x₁ ∨ r = y₁ ∨ r = x₂ ∨ r = y₂)
    (htq : G.Adj t q) (htr : G.Adj t r) (hqr : G.Adj q r) :
    ({t, q, r} : Set V) = {x₁, x₂, a₁} ∨ ({t, q, r} : Set V) = {x₁, y₂, a₂} ∨
    ({t, q, r} : Set V) = {y₁, y₂, b₁} ∨ ({t, q, r} : Set V) = {y₁, x₂, b₂} := by
  rcases hq with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl
  · exact absurd rfl hqr.ne
  · exact absurd hqr hnQ₁
  · rcases ht with h | h
    · rw [p1x t h _ (Or.inl rfl) htq]; exact Or.inl (triple_rot_left _ _ _)
    · exact absurd ((p2a t h _ (Or.inl rfl) htq).symm.trans (p2b t h _ (Or.inr rfl) htr)) ha₂b₂
  · rcases ht with h | h
    · exact absurd ((p1x t h _ (Or.inl rfl) htq).symm.trans (p1y t h _ (Or.inr rfl) htr)) ha₁b₁
    · rw [p2a t h _ (Or.inl rfl) htq]; exact Or.inr (Or.inl (triple_rot_left _ _ _))
  · exact absurd hqr.symm hnQ₁
  · exact absurd rfl hqr.ne
  · rcases ht with h | h
    · exact absurd ((p1x t h _ (Or.inr rfl) htr).symm.trans (p1y t h _ (Or.inl rfl) htq)) ha₁b₁
    · rw [p2b t h _ (Or.inl rfl) htq]; exact Or.inr (Or.inr (Or.inr (triple_rot_left _ _ _)))
  · rcases ht with h | h
    · rw [p1y t h _ (Or.inl rfl) htq]; exact Or.inr (Or.inr (Or.inl (triple_rot_left _ _ _)))
    · exact absurd ((p2a t h _ (Or.inr rfl) htr).symm.trans (p2b t h _ (Or.inl rfl) htq)) ha₂b₂
  · rcases ht with h | h
    · rw [p1x t h _ (Or.inr rfl) htq]; exact Or.inl (triple_rev _ _ _)
    · exact absurd ((p2a t h _ (Or.inl rfl) htr).symm.trans (p2b t h _ (Or.inr rfl) htq)) ha₂b₂
  · rcases ht with h | h
    · exact absurd ((p1x t h _ (Or.inr rfl) htq).symm.trans (p1y t h _ (Or.inl rfl) htr)) ha₁b₁
    · rw [p2b t h _ (Or.inr rfl) htq]; exact Or.inr (Or.inr (Or.inr (triple_rev _ _ _)))
  · exact absurd rfl hqr.ne
  · exact absurd hqr hnQ₂
  · rcases ht with h | h
    · exact absurd ((p1x t h _ (Or.inl rfl) htr).symm.trans (p1y t h _ (Or.inr rfl) htq)) ha₁b₁
    · rw [p2a t h _ (Or.inr rfl) htq]; exact Or.inr (Or.inl (triple_rev _ _ _))
  · rcases ht with h | h
    · rw [p1y t h _ (Or.inr rfl) htq]; exact Or.inr (Or.inr (Or.inl (triple_rev _ _ _)))
    · exact absurd ((p2a t h _ (Or.inr rfl) htq).symm.trans (p2b t h _ (Or.inl rfl) htr)) ha₂b₂
  · exact absurd hqr.symm hnQ₂
  · exact absurd rfl hqr.ne

omit [DecidableEq V] [Fintype V] in
/-- The finite structural fact needed for the resolving half: the only triangles in a knot whose
two antipaths have length one are its four corner triangles. -/
private lemma knot_triangle_is_corner [Finite V] (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V)
    (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hQ₁len : pathLength Q₁ = 1) (hQ₂len : pathLength Q₂ = 1)
    {u v w : ↥K} (huv : (G.induce K).Adj u v) (hvw : (G.induce K).Adj v w)
    (hwu : (G.induce K).Adj w u) :
    ({(u : V), (v : V), (w : V)} : Set V) = {x₁, x₂, a₁} ∨
    ({(u : V), (v : V), (w : V)} : Set V) = {x₁, y₂, a₂} ∨
    ({(u : V), (v : V), (w : V)} : Set V) = {y₁, y₂, b₁} ∨
    ({(u : V), (v : V), (w : V)} : Set V) = {y₁, x₂, b₂} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, -, -, -, hlen1, hlen2, -, -, hanti, -⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  obtain ⟨p1x, p1y, p2a, p2b⟩ := knot_path_end_of_adj_antipath hknot hP₁ hP₂ hQ₁ hQ₂
  have hQ₁eq := anti_eq_pair_of_length_one hQ₁ hQ₁len
  have hQ₂eq := anti_eq_pair_of_length_one hQ₂ hQ₂len
  have ha₁b₁ : a₁ ≠ b₁ := isPathFrom_ends_ne hP₁ hlen1
  have ha₂b₂ : a₂ ≠ b₂ := isPathFrom_ends_ne hP₂ hlen2
  have hnQ₁ := not_adj_of_antipath_eq_pair hQ₁ hQ₁eq
  have hnQ₂ := not_adj_of_antipath_eq_pair hQ₂ hQ₂eq
  have kind : ∀ t ∈ K, (t ∈ P₁ ∨ t ∈ P₂) ∨ (t = x₁ ∨ t = y₁ ∨ t = x₂ ∨ t = y₂) := by
    intro t ht
    rw [hK] at ht
    simp only [Set.mem_union, Set.mem_ofPred_eq, hQ₁eq, hQ₂eq, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    tauto
  have pairwise : ∀ s t c : V, (s ∈ P₁ ∨ s ∈ P₂) → (t ∈ P₁ ∨ t ∈ P₂) → c ∈ K →
      G.Adj s t → G.Adj s c → G.Adj t c → False := by
    rintro s t c (hs | hs) (ht | ht) hc hst hsc htc
    · rcases kind c hc with (h | h) | (rfl | rfl | rfl | rfl)
      · exact path_no_triangle hP₁.1 hs ht h hst htc hsc.symm
      · exact hanti hs h hsc
      · exact hst.ne ((p1x s hs _ (Or.inl rfl) hsc).trans (p1x t ht _ (Or.inl rfl) htc).symm)
      · exact hst.ne ((p1y s hs _ (Or.inl rfl) hsc).trans (p1y t ht _ (Or.inl rfl) htc).symm)
      · exact hst.ne ((p1x s hs _ (Or.inr rfl) hsc).trans (p1x t ht _ (Or.inr rfl) htc).symm)
      · exact hst.ne ((p1y s hs _ (Or.inr rfl) hsc).trans (p1y t ht _ (Or.inr rfl) htc).symm)
    · exact hanti hs ht hst
    · exact hanti ht hs hst.symm
    · rcases kind c hc with (h | h) | (rfl | rfl | rfl | rfl)
      · exact hanti h hs hsc.symm
      · exact path_no_triangle hP₂.1 hs ht h hst htc hsc.symm
      · exact hst.ne ((p2a s hs _ (Or.inl rfl) hsc).trans (p2a t ht _ (Or.inl rfl) htc).symm)
      · exact hst.ne ((p2b s hs _ (Or.inl rfl) hsc).trans (p2b t ht _ (Or.inl rfl) htc).symm)
      · exact hst.ne ((p2b s hs _ (Or.inr rfl) hsc).trans (p2b t ht _ (Or.inr rfl) htc).symm)
      · exact hst.ne ((p2a s hs _ (Or.inr rfl) hsc).trans (p2a t ht _ (Or.inr rfl) htc).symm)
  have noEdge1 : ∀ s t : V, (s = x₁ ∨ s = y₁) → (t = x₁ ∨ t = y₁) → ¬ G.Adj s t := by
    rintro s t (rfl | rfl) (rfl | rfl) h
    · exact h.ne rfl
    · exact hnQ₁ h
    · exact hnQ₁ h.symm
    · exact h.ne rfl
  have noEdge2 : ∀ s t : V, (s = x₂ ∨ s = y₂) → (t = x₂ ∨ t = y₂) → ¬ G.Adj s t := by
    rintro s t (rfl | rfl) (rfl | rfl) h
    · exact h.ne rfl
    · exact hnQ₂ h
    · exact hnQ₂ h.symm
    · exact h.ne rfl
  have qnotri : ∀ s t r : V, (s = x₁ ∨ s = y₁ ∨ s = x₂ ∨ s = y₂) →
      (t = x₁ ∨ t = y₁ ∨ t = x₂ ∨ t = y₂) → (r = x₁ ∨ r = y₁ ∨ r = x₂ ∨ r = y₂) →
      G.Adj s t → G.Adj t r → G.Adj r s → False := by
    have split : ∀ z : V, (z = x₁ ∨ z = y₁ ∨ z = x₂ ∨ z = y₂) →
        (z = x₁ ∨ z = y₁) ∨ (z = x₂ ∨ z = y₂) := fun _ h => by tauto
    intro s t r hs ht hr hst htr hrs
    rcases split s hs with hs | hs <;> rcases split t ht with ht | ht <;>
      rcases split r hr with hr | hr
    · exact noEdge1 s t hs ht hst
    · exact noEdge1 s t hs ht hst
    · exact noEdge1 r s hr hs hrs
    · exact noEdge2 t r ht hr htr
    · exact noEdge1 t r ht hr htr
    · exact noEdge2 r s hr hs hrs
    · exact noEdge2 s t hs ht hst
    · exact noEdge2 s t hs ht hst
  rcases kind (u : V) u.2 with cU | cU <;> rcases kind (v : V) v.2 with cZ | cZ <;>
    rcases kind (w : V) w.2 with cW | cW
  · exact (pairwise _ _ _ cU cZ w.2 huv hwu.symm hvw).elim
  · exact (pairwise _ _ _ cU cZ w.2 huv hwu.symm hvw).elim
  · exact (pairwise _ _ _ cU cW v.2 hwu.symm huv hvw.symm).elim
  · exact knot_corner_of_one_path_two_antipath ha₁b₁ ha₂b₂ hnQ₁ hnQ₂ p1x p1y p2a p2b
      cU cZ cW huv hwu.symm hvw
  · exact (pairwise _ _ _ cZ cW u.2 hvw huv.symm hwu).elim
  · rw [triple_swap12]
    exact knot_corner_of_one_path_two_antipath ha₁b₁ ha₂b₂ hnQ₁ hnQ₂ p1x p1y p2a p2b
      cZ cU cW huv.symm hvw hwu.symm
  · rw [triple_rot_right]
    exact knot_corner_of_one_path_two_antipath ha₁b₁ ha₂b₂ hnQ₁ hnQ₂ p1x p1y p2a p2b
      cW cU cZ hwu hvw.symm huv
  · exact (qnotri _ _ _ cU cZ cW huv hvw hwu).elim

omit [Fintype V] [DecidableEq V] in
/-- A subset of a corner triangle of a short-antipath knot is local for the knot. -/
private lemma localForKnot_of_corner {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hQ₁len : pathLength Q₁ = 1) (hQ₂len : pathLength Q₂ = 1) {X : Set V}
    {t q r : V} (ht : t ∈ P₁ ∨ t ∈ P₂) (hq : q = x₁ ∨ q = y₁) (hr : r = x₂ ∨ r = y₂)
    (htq : G.Adj t q) (htr : G.Adj t r) (hsub : X ⊆ ({t, q, r} : Set V)) :
    LocalForKnot G P₁ P₂ Q₁ Q₂ X := by
  obtain ⟨d12, d1q1, d1q2, d2q1, d2q2, dq12, -, -, hlenQ₁, hlenQ₂, -⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  have hQ₁eq := anti_eq_pair_of_length_one hQ₁ hQ₁len
  have hQ₂eq := anti_eq_pair_of_length_one hQ₂ hQ₂len
  have hmx₁ : x₁ ∈ Q₁ := (isPathFrom_ends_mem hQ₁).1
  have hmy₁ : y₁ ∈ Q₁ := (isPathFrom_ends_mem hQ₁).2
  have hmx₂ : x₂ ∈ Q₂ := (isPathFrom_ends_mem hQ₂).1
  have hmy₂ : y₂ ∈ Q₂ := (isPathFrom_ends_mem hQ₂).2
  have hx₁y₁ : x₁ ≠ y₁ := isPathFrom_ends_ne hQ₁ hlenQ₁
  have hx₂y₂ : x₂ ≠ y₂ := isPathFrom_ends_ne hQ₂ hlenQ₂
  have hqQ₁ : q ∈ Q₁ := by rcases hq with rfl | rfl <;> assumption
  have hrQ₂ : r ∈ Q₂ := by rcases hr with rfl | rfl <;> assumption
  have hnotP₁ : ∀ z, z ∈ Q₁ ∨ z ∈ Q₂ → z ∉ P₁ := by
    rintro z (h | h) hp
    · exact d1q1 z hp h
    · exact d1q2 z hp h
  have hnotP₂ : ∀ z, z ∈ Q₁ ∨ z ∈ Q₂ → z ∉ P₂ := by
    rintro z (h | h) hp
    · exact d2q1 z hp h
    · exact d2q2 z hp h
  have hnotQ : ∀ z, z ∈ P₁ ∨ z ∈ P₂ → ¬ (z ∈ Q₁ ∨ z ∈ Q₂) := by
    rintro z (h | h) hq'
    · exact hnotP₁ z hq' h
    · exact hnotP₂ z hq' h
  have hone1 : ∀ z ∈ X, z ∈ Q₁ → z = q := by
    intro z hzX hzQ₁
    rcases hsub hzX with rfl | rfl | rfl
    · exact absurd (Or.inl hzQ₁) (hnotQ _ ht)
    · rfl
    · exact absurd hrQ₂ (dq12 _ hzQ₁)
  have hone2 : ∀ z ∈ X, z ∈ Q₂ → z = r := by
    intro z hzX hzQ₂
    rcases hsub hzX with rfl | rfl | rfl
    · exact absurd (Or.inr hzQ₂) (hnotQ _ ht)
    · exact absurd hzQ₂ (dq12 _ hqQ₁)
    · rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases ht with h | h
    · refine Or.inr (Set.disjoint_left.mpr fun z hz hzP₂ => ?_)
      rcases hsub hz with rfl | rfl | rfl
      · exact d12 _ h hzP₂
      · exact hnotP₂ _ (Or.inl hqQ₁) hzP₂
      · exact hnotP₂ _ (Or.inr hrQ₂) hzP₂
    · refine Or.inl (Set.disjoint_left.mpr fun z hz hzP₁ => ?_)
      rcases hsub hz with rfl | rfl | rfl
      · exact d12 _ hzP₁ h
      · exact hnotP₁ _ (Or.inl hqQ₁) hzP₁
      · exact hnotP₁ _ (Or.inr hrQ₂) hzP₁
  · exact fun hQ => hx₁y₁ ((hone1 x₁ (hQ hmx₁) hmx₁).trans (hone1 y₁ (hQ hmy₁) hmy₁).symm)
  · exact fun hQ => hx₂y₂ ((hone2 x₂ (hQ hmx₂) hmx₂).trans (hone2 y₂ (hQ hmy₂) hmy₂).symm)
  · intro z hz z' hz'
    have hzt : z = t := by
      rcases hsub hz.1 with rfl | rfl | rfl
      · rfl
      · exact absurd (Or.inl hqQ₁) (hnotQ _ hz.2)
      · exact absurd (Or.inr hrQ₂) (hnotQ _ hz.2)
    rcases hsub hz'.1 with rfl | rfl | rfl
    · exact absurd hz'.2 (hnotQ _ ht)
    · rw [hzt]; exact htq
    · rw [hzt]; exact htr

omit [Fintype V] [DecidableEq V] in
/-- A subset of a triangle `{t, q, r}` inside `K` is intrinsically local in `G.induce K`. -/
private lemma intrinsicLocal_of_triangle_subset {G : SimpleGraph V} {K X : Set V}
    {t q r : V} (kt : t ∈ K) (kq : q ∈ K) (kr : r ∈ K)
    (h1 : G.Adj t q) (h2 : G.Adj q r) (h3 : G.Adj r t) (hsub : X ⊆ ({t, q, r} : Set V)) :
    IntrinsicLocal (G.induce K) {v : ↥K | (v : V) ∈ X} := by
  refine Or.inl ⟨⟨t, kt⟩, ⟨q, kq⟩, ⟨r, kr⟩, h1, h2, h3, fun z hz => ?_⟩
  rcases hsub hz with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

omit [Fintype V] [DecidableEq V] in
/-- A local set of a short-antipath knot contained in `Q₁ ∪ Q₂` lies in a corner triangle. -/
private lemma intrinsicLocal_of_localForKnot_only_Q {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    {K : Set V} (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hQ₁len : pathLength Q₁ = 1) (hQ₂len : pathLength Q₂ = 1)
    {X : Set V} (hnQ1 : ¬ ({v : V | v ∈ Q₁} ⊆ X)) (hnQ2 : ¬ ({v : V | v ∈ Q₂} ⊆ X))
    (hXQonly : ∀ z ∈ X, z = x₁ ∨ z = y₁ ∨ z = x₂ ∨ z = y₂) :
    IntrinsicLocal (G.induce K) {v : ↥K | (v : V) ∈ X} := by
  obtain ⟨ex₁x₂, ex₁y₂, ey₁x₂, ey₁y₂, ea₁x₁, ea₁x₂, eb₁y₁, eb₁y₂, ea₂x₁, ea₂y₂, eb₂y₁, eb₂x₂⟩ :=
    knot_short_antipath_edges hknot hP₁ hP₂ hQ₁ hQ₂
  have hQ₁eq := anti_eq_pair_of_length_one hQ₁ hQ₁len
  have hQ₂eq := anti_eq_pair_of_length_one hQ₂ hQ₂len
  have memK : ∀ z : V, z ∈ P₁ ∨ z ∈ P₂ ∨ z ∈ Q₁ ∨ z ∈ Q₂ → z ∈ K := by
    intro z hz; rw [hK]; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have ka₁ := memK a₁ (Or.inl (isPathFrom_ends_mem hP₁).1)
  have kb₁ := memK b₁ (Or.inl (isPathFrom_ends_mem hP₁).2)
  have ka₂ := memK a₂ (Or.inr (Or.inl (isPathFrom_ends_mem hP₂).1))
  have kb₂ := memK b₂ (Or.inr (Or.inl (isPathFrom_ends_mem hP₂).2))
  have kx₁ := memK x₁ (Or.inr (Or.inr (Or.inl (isPathFrom_ends_mem hQ₁).1)))
  have ky₁ := memK y₁ (Or.inr (Or.inr (Or.inl (isPathFrom_ends_mem hQ₁).2)))
  have kx₂ := memK x₂ (Or.inr (Or.inr (Or.inr (isPathFrom_ends_mem hQ₂).1)))
  have ky₂ := memK y₂ (Or.inr (Or.inr (Or.inr (isPathFrom_ends_mem hQ₂).2)))
  have h1 : x₁ ∉ X ∨ y₁ ∉ X := by
    by_contra hc; simp only [not_or, not_not] at hc
    refine hnQ1 fun z hz => ?_
    rw [hQ₁eq] at hz; rcases List.mem_pair.mp hz with rfl | rfl <;> [exact hc.1; exact hc.2]
  have h2 : x₂ ∉ X ∨ y₂ ∉ X := by
    by_contra hc; simp only [not_or, not_not] at hc
    refine hnQ2 fun z hz => ?_
    rw [hQ₂eq] at hz; rcases List.mem_pair.mp hz with rfl | rfl <;> [exact hc.1; exact hc.2]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · refine intrinsicLocal_of_triangle_subset kb₁ ky₁ ky₂ eb₁y₁ ey₁y₂ eb₁y₂.symm fun z hz => ?_
    rcases hXQonly z hz with rfl | rfl | rfl | rfl
    exacts [absurd hz h1, Or.inr (Or.inl rfl), absurd hz h2, Or.inr (Or.inr rfl)]
  · refine intrinsicLocal_of_triangle_subset kb₂ ky₁ kx₂ eb₂y₁ ey₁x₂ eb₂x₂.symm fun z hz => ?_
    rcases hXQonly z hz with rfl | rfl | rfl | rfl
    exacts [absurd hz h1, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), absurd hz h2]
  · refine intrinsicLocal_of_triangle_subset ka₂ kx₁ ky₂ ea₂x₁ ex₁y₂ ea₂y₂.symm fun z hz => ?_
    rcases hXQonly z hz with rfl | rfl | rfl | rfl
    exacts [Or.inr (Or.inl rfl), absurd hz h1, absurd hz h2, Or.inr (Or.inr rfl)]
  · refine intrinsicLocal_of_triangle_subset ka₁ kx₁ kx₂ ea₁x₁ ex₁x₂ ea₁x₂.symm fun z hz => ?_
    rcases hXQonly z hz with rfl | rfl | rfl | rfl
    exacts [Or.inr (Or.inl rfl), absurd hz h1, Or.inr (Or.inr rfl), absurd hz h2]

omit [Fintype V] [DecidableEq V] in
/-- A local set of a short-antipath knot that meets `Q₁ ∪ Q₂` is contained in a corner triangle,
hence intrinsically local. -/
private lemma intrinsicLocal_of_localForKnot_meets_Q {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    {K : Set V} (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hQ₁len : pathLength Q₁ = 1) (hQ₂len : pathLength Q₂ = 1)
    {X : Set V} (hX : X ⊆ K) (hloc : LocalForKnot G P₁ P₂ Q₁ Q₂ X)
    (hXQ : ∃ z ∈ X, z ∈ Q₁ ∨ z ∈ Q₂) :
    IntrinsicLocal (G.induce K) {v : ↥K | (v : V) ∈ X} := by
  obtain ⟨-, -, -, -, -, -, hlen1, hlen2, -⟩ := knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  obtain ⟨ex₁x₂, ex₁y₂, ey₁x₂, ey₁y₂, ea₁x₁, ea₁x₂, eb₁y₁, eb₁y₂, ea₂x₁, ea₂y₂, eb₂y₁, eb₂x₂⟩ :=
    knot_short_antipath_edges hknot hP₁ hP₂ hQ₁ hQ₂
  obtain ⟨p1x, p1y, p2a, p2b⟩ := knot_path_end_of_adj_antipath hknot hP₁ hP₂ hQ₁ hQ₂
  have hQ₁eq := anti_eq_pair_of_length_one hQ₁ hQ₁len
  have hQ₂eq := anti_eq_pair_of_length_one hQ₂ hQ₂len
  have ha₁b₁ : a₁ ≠ b₁ := isPathFrom_ends_ne hP₁ hlen1
  have ha₂b₂ : a₂ ≠ b₂ := isPathFrom_ends_ne hP₂ hlen2
  have memK : ∀ z : V, z ∈ P₁ ∨ z ∈ P₂ ∨ z ∈ Q₁ ∨ z ∈ Q₂ → z ∈ K := by
    intro z hz; rw [hK]; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have kQ : ∀ z : V, (z ∈ Q₁ ∨ z ∈ Q₂) ↔ (z = x₁ ∨ z = y₁ ∨ z = x₂ ∨ z = y₂) := by
    intro z; rw [hQ₁eq, hQ₂eq]; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  have kind : ∀ t ∈ K, (t ∈ P₁ ∨ t ∈ P₂) ∨ (t = x₁ ∨ t = y₁ ∨ t = x₂ ∨ t = y₂) := by
    intro t ht; rw [hK] at ht
    simp only [Set.mem_union, Set.mem_ofPred_eq, hQ₁eq, hQ₂eq, List.mem_cons,
      List.not_mem_nil, or_false] at ht; tauto
  have ka₁ := memK a₁ (Or.inl (isPathFrom_ends_mem hP₁).1)
  have kb₁ := memK b₁ (Or.inl (isPathFrom_ends_mem hP₁).2)
  have ka₂ := memK a₂ (Or.inr (Or.inl (isPathFrom_ends_mem hP₂).1))
  have kb₂ := memK b₂ (Or.inr (Or.inl (isPathFrom_ends_mem hP₂).2))
  have kx₁ := memK x₁ (Or.inr (Or.inr (Or.inl (isPathFrom_ends_mem hQ₁).1)))
  have ky₁ := memK y₁ (Or.inr (Or.inr (Or.inl (isPathFrom_ends_mem hQ₁).2)))
  have kx₂ := memK x₂ (Or.inr (Or.inr (Or.inr (isPathFrom_ends_mem hQ₂).1)))
  have ky₂ := memK y₂ (Or.inr (Or.inr (Or.inr (isPathFrom_ends_mem hQ₂).2)))
  obtain ⟨hdisj, hnQ1, hnQ2, hcompl⟩ := hloc
  obtain ⟨q0, hq0X, hq0Q⟩ := hXQ
  by_cases hXP : ∃ p ∈ X, p ∈ P₁ ∨ p ∈ P₂
  · obtain ⟨p0, hp0X, hp0P⟩ := hXP
    have hadj : G.Adj p0 q0 := hcompl ⟨hp0X, hp0P⟩ ⟨hq0X, hq0Q⟩
    rcases hp0P with hp | hp
    · have hXnP2 : ∀ z ∈ X, z ∉ P₂ :=
        hdisj.elim (fun hd => absurd hp (Set.disjoint_left.mp hd hp0X))
          (fun hd _ hz => Set.disjoint_left.mp hd hz)
      have hcase : (p0 = a₁ ∧ (q0 = x₁ ∨ q0 = x₂)) ∨ (p0 = b₁ ∧ (q0 = y₁ ∨ q0 = y₂)) := by
        rcases (kQ q0).1 hq0Q with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨p1x p0 hp _ (Or.inl rfl) hadj, Or.inl rfl⟩
        · exact Or.inr ⟨p1y p0 hp _ (Or.inl rfl) hadj, Or.inl rfl⟩
        · exact Or.inl ⟨p1x p0 hp _ (Or.inr rfl) hadj, Or.inr rfl⟩
        · exact Or.inr ⟨p1y p0 hp _ (Or.inr rfl) hadj, Or.inr rfl⟩
      rcases hcase with ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩
      · refine intrinsicLocal_of_triangle_subset ka₁ kx₁ kx₂ ea₁x₁ ex₁x₂ ea₁x₂.symm fun z hzX => ?_
        rcases kind z (hX hzX) with (h1 | h1) | hq
        · exact Or.inl (p1x z h1 q0 hq0 (hcompl ⟨hzX, Or.inl h1⟩ ⟨hq0X, hq0Q⟩))
        · exact absurd h1 (hXnP2 z hzX)
        · have hadj2 : G.Adj p0 z := hcompl ⟨hp0X, Or.inl hp⟩ ⟨hzX, (kQ z).2 hq⟩
          rcases hq with rfl | rfl | rfl | rfl
          exacts [Or.inr (Or.inl rfl), absurd (p1y p0 hp _ (Or.inl rfl) hadj2) ha₁b₁,
            Or.inr (Or.inr rfl), absurd (p1y p0 hp _ (Or.inr rfl) hadj2) ha₁b₁]
      · refine intrinsicLocal_of_triangle_subset kb₁ ky₁ ky₂ eb₁y₁ ey₁y₂ eb₁y₂.symm fun z hzX => ?_
        rcases kind z (hX hzX) with (h1 | h1) | hq
        · exact Or.inl (p1y z h1 q0 hq0 (hcompl ⟨hzX, Or.inl h1⟩ ⟨hq0X, hq0Q⟩))
        · exact absurd h1 (hXnP2 z hzX)
        · have hadj2 : G.Adj p0 z := hcompl ⟨hp0X, Or.inl hp⟩ ⟨hzX, (kQ z).2 hq⟩
          rcases hq with rfl | rfl | rfl | rfl
          exacts [absurd (p1x p0 hp _ (Or.inl rfl) hadj2).symm ha₁b₁, Or.inr (Or.inl rfl),
            absurd (p1x p0 hp _ (Or.inr rfl) hadj2).symm ha₁b₁, Or.inr (Or.inr rfl)]
    · have hXnP1 : ∀ z ∈ X, z ∉ P₁ := hdisj.elim (fun hd _ hz => Set.disjoint_left.mp hd hz)
        (fun hd => absurd hp (Set.disjoint_left.mp hd hp0X))
      have hcase : (p0 = a₂ ∧ (q0 = x₁ ∨ q0 = y₂)) ∨ (p0 = b₂ ∧ (q0 = y₁ ∨ q0 = x₂)) := by
        rcases (kQ q0).1 hq0Q with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨p2a p0 hp _ (Or.inl rfl) hadj, Or.inl rfl⟩
        · exact Or.inr ⟨p2b p0 hp _ (Or.inl rfl) hadj, Or.inl rfl⟩
        · exact Or.inr ⟨p2b p0 hp _ (Or.inr rfl) hadj, Or.inr rfl⟩
        · exact Or.inl ⟨p2a p0 hp _ (Or.inr rfl) hadj, Or.inr rfl⟩
      rcases hcase with ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩
      · refine intrinsicLocal_of_triangle_subset ka₂ kx₁ ky₂ ea₂x₁ ex₁y₂ ea₂y₂.symm fun z hzX => ?_
        rcases kind z (hX hzX) with (h1 | h1) | hq
        · exact absurd h1 (hXnP1 z hzX)
        · exact Or.inl (p2a z h1 q0 hq0 (hcompl ⟨hzX, Or.inr h1⟩ ⟨hq0X, hq0Q⟩))
        · have hadj2 : G.Adj p0 z := hcompl ⟨hp0X, Or.inr hp⟩ ⟨hzX, (kQ z).2 hq⟩
          rcases hq with rfl | rfl | rfl | rfl
          exacts [Or.inr (Or.inl rfl), absurd (p2b p0 hp _ (Or.inl rfl) hadj2) ha₂b₂,
            absurd (p2b p0 hp _ (Or.inr rfl) hadj2) ha₂b₂, Or.inr (Or.inr rfl)]
      · refine intrinsicLocal_of_triangle_subset kb₂ ky₁ kx₂ eb₂y₁ ey₁x₂ eb₂x₂.symm fun z hzX => ?_
        rcases kind z (hX hzX) with (h1 | h1) | hq
        · exact absurd h1 (hXnP1 z hzX)
        · exact Or.inl (p2b z h1 q0 hq0 (hcompl ⟨hzX, Or.inr h1⟩ ⟨hq0X, hq0Q⟩))
        · have hadj2 : G.Adj p0 z := hcompl ⟨hp0X, Or.inr hp⟩ ⟨hzX, (kQ z).2 hq⟩
          rcases hq with rfl | rfl | rfl | rfl
          exacts [absurd (p2a p0 hp _ (Or.inl rfl) hadj2).symm ha₂b₂, Or.inr (Or.inl rfl),
            Or.inr (Or.inr rfl), absurd (p2a p0 hp _ (Or.inr rfl) hadj2).symm ha₂b₂]
  · refine intrinsicLocal_of_localForKnot_only_Q hknot hP₁ hP₂ hQ₁ hQ₂ hK hQ₁len hQ₂len
      hnQ1 hnQ2 fun z hz => ?_
    rcases kind z (hX hz) with (h | h) | h
    · exact absurd ⟨z, hz, Or.inl h⟩ hXP
    · exact absurd ⟨z, hz, Or.inr h⟩ hXP
    · exact h

omit [DecidableEq V] [Fintype V] in
/-- A subset of `K` contained in a single flat component of `G.induce K` is local for the knot. -/
private lemma localForKnot_of_flat_component [Finite V] {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    {K : Set V} (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hQ₁len : pathLength Q₁ = 1) (hQ₂len : pathLength Q₂ = 1)
    {X : Set V} (hX : X ⊆ K)
    (hflat : {v : ↥K | (v : V) ∈ X} = ∅ ∨
      ∃ A ∈ {v : ↥K | (v : V) ∈ X},
        ∀ B ∈ {v : ↥K | (v : V) ∈ X}, Relation.ReflTransGen (FlatAdj (G.induce K)) A B) :
    LocalForKnot G P₁ P₂ Q₁ Q₂ X := by
  have := Fintype.ofFinite V
  obtain ⟨d12, d1q1, d1q2, d2q1, d2q2, -, -, -, hlenQ₁, hlenQ₂, -⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  obtain ⟨-, -, flatmem⟩ :=
    knot_flat_branches G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂
      K hK hQ₁len hQ₂len
  have hmx₁ := (isPathFrom_ends_mem hQ₁).1; have hmy₁ := (isPathFrom_ends_mem hQ₁).2
  have hmx₂ := (isPathFrom_ends_mem hQ₂).1; have hmy₂ := (isPathFrom_ends_mem hQ₂).2
  have hx₁y₁ := isPathFrom_ends_ne hQ₁ hlenQ₁; have hx₂y₂ := isPathFrom_ends_ne hQ₂ hlenQ₂
  have pathLocal1 : X ⊆ {v : V | v ∈ P₁} → LocalForKnot G P₁ P₂ Q₁ Q₂ X := fun hsub =>
    ⟨Or.inr (Set.disjoint_left.mpr fun z hz hz2 => d12 z (hsub hz) hz2),
     fun hQ => d1q1 x₁ (hsub (hQ hmx₁)) hmx₁, fun hQ => d1q2 x₂ (hsub (hQ hmx₂)) hmx₂,
     fun _ _ z' hz' =>
       (hz'.2.elim (fun h => d1q1 z' (hsub hz'.1) h) (fun h => d1q2 z' (hsub hz'.1) h)).elim⟩
  have pathLocal2 : X ⊆ {v : V | v ∈ P₂} → LocalForKnot G P₁ P₂ Q₁ Q₂ X := fun hsub =>
    ⟨Or.inl (Set.disjoint_left.mpr fun z hz hz1 => d12 z hz1 (hsub hz)),
     fun hQ => d2q1 x₁ (hsub (hQ hmx₁)) hmx₁, fun hQ => d2q2 x₂ (hsub (hQ hmx₂)) hmx₂,
     fun _ _ z' hz' =>
       (hz'.2.elim (fun h => d2q1 z' (hsub hz'.1) h) (fun h => d2q2 z' (hsub hz'.1) h)).elim⟩
  have singLocal : ∀ (A : ↥K), (∀ B, Relation.ReflTransGen (FlatAdj (G.induce K)) A B → B = A) →
      (A : V) ∉ P₁ → (A : V) ∉ P₂ →
      (∀ B ∈ {v : ↥K | (v : V) ∈ X}, Relation.ReflTransGen (FlatAdj (G.induce K)) A B) →
      LocalForKnot G P₁ P₂ Q₁ Q₂ X := by
    intro A hall hn1 hn2 hreach
    have hsing : ∀ z ∈ X, z = (A : V) :=
      fun z hz => congrArg Subtype.val (hall ⟨z, hX hz⟩ (hreach ⟨z, hX hz⟩ hz))
    exact ⟨Or.inl (Set.disjoint_left.mpr fun z hz hz1 => hn1 (hsing z hz ▸ hz1)),
      fun hQ => hx₁y₁ ((hsing x₁ (hQ hmx₁)).trans (hsing y₁ (hQ hmy₁)).symm),
      fun hQ => hx₂y₂ ((hsing x₂ (hQ hmx₂)).trans (hsing y₂ (hQ hmy₂)).symm),
      fun z hz _ _ => (hz.2.elim (fun h1 => hn1 (hsing z hz.1 ▸ h1))
        (fun h2 => hn2 (hsing z hz.1 ▸ h2))).elim⟩
  rcases hflat with hempty | ⟨A, _, hreach⟩
  · exact pathLocal1 fun z hz => False.elim (by
      have h1 : (⟨z, hX hz⟩ : ↥K) ∈ {v : ↥K | (v : V) ∈ X} := hz; rw [hempty] at h1; exact h1)
  · have hAkind : (A : V) ∈ P₁ ∨ (A : V) ∈ P₂ ∨ (A : V) ∈ Q₁ ∨ (A : V) ∈ Q₂ := by
      have hAmem := hK.subset A.2; simp only [Set.mem_union, Set.mem_ofPred_eq] at hAmem; tauto
    rcases hAkind with h | h | h | h
    · refine pathLocal1 fun z hz => ?_
      have hall : ∀ B : ↥K, Relation.ReflTransGen (FlatAdj (G.induce K)) A B → (B : V) ∈ P₁ := by
        intro B hB; induction hB with
        | refl => exact h
        | tail _ h2 ih =>
          rcases flatmem _ _ h2 with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact h2
          · exact absurd ih (fun hh => d12 _ hh h1)
      exact hall ⟨z, hX hz⟩ (hreach _ hz)
    · refine pathLocal2 fun z hz => ?_
      have hall : ∀ B : ↥K, Relation.ReflTransGen (FlatAdj (G.induce K)) A B → (B : V) ∈ P₂ := by
        intro B hB; induction hB with
        | refl => exact h
        | tail _ h2 ih =>
          rcases flatmem _ _ h2 with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd h1 (fun hh => d12 _ hh ih)
          · exact h2
      exact hall ⟨z, hX hz⟩ (hreach _ hz)
    · refine singLocal A (fun B hB => ?_) (fun h1 => d1q1 _ h1 h) (fun h2 => d2q1 _ h2 h) hreach
      induction hB with
      | refl => rfl
      | tail _ h2 ih =>
        exfalso; rw [ih] at h2
        rcases flatmem _ _ h2 with ⟨hp, -⟩ | ⟨hp, -⟩
        · exact d1q1 _ hp h
        · exact d2q1 _ hp h
    · refine singLocal A (fun B hB => ?_) (fun h1 => d1q2 _ h1 h) (fun h2 => d2q2 _ h2 h) hreach
      induction hB with
      | refl => rfl
      | tail _ h2 ih =>
        exfalso; rw [ih] at h2
        rcases flatmem _ _ h2 with ⟨hp, -⟩ | ⟨hp, -⟩
        · exact d1q2 _ hp h
        · exact d2q2 _ hp h

omit [DecidableEq V] [Fintype V] in
/-- An intrinsically local subset of a short-antipath knot is local for the knot. -/
private lemma localForKnot_of_intrinsicLocal [Finite V] {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    {K : Set V} (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hQ₁len : pathLength Q₁ = 1) (hQ₂len : pathLength Q₂ = 1)
    {X : Set V} (hX : X ⊆ K)
    (hint : IntrinsicLocal (G.induce K) {v : ↥K | (v : V) ∈ X}) :
    LocalForKnot G P₁ P₂ Q₁ Q₂ X := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, -, ea₁x₁, ea₁x₂, eb₁y₁, eb₁y₂, ea₂x₁, ea₂y₂, eb₂y₁, eb₂x₂⟩ :=
    knot_short_antipath_edges hknot hP₁ hP₂ hQ₁ hQ₂
  rcases hint with ⟨A, B, C, hAB, hBC, hCA, hsub⟩ | hflat
  · have hcorner := knot_triangle_is_corner G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      hknot hP₁ hP₂ hQ₁ hQ₂ K hK hQ₁len hQ₂len hAB hBC hCA
    have hXsub : X ⊆ ({(A : V), (B : V), (C : V)} : Set V) := fun z hz => by
      rcases hsub (show (⟨z, hX hz⟩ : ↥K) ∈ {v : ↥K | (v : V) ∈ X} from hz) with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (congrArg Subtype.val h))
    have hrot : ∀ {u v w : V}, X ⊆ ({u, v, w} : Set V) → X ⊆ ({w, u, v} : Set V) := fun h => by
      rwa [triple_rot_right] at h
    rcases hcorner with hc | hc | hc | hc
    · exact localForKnot_of_corner hknot hP₁ hP₂ hQ₁ hQ₂ hQ₁len hQ₂len
        (Or.inl (isPathFrom_ends_mem hP₁).1) (Or.inl rfl) (Or.inl rfl) ea₁x₁ ea₁x₂
        (hrot (hc ▸ hXsub))
    · exact localForKnot_of_corner hknot hP₁ hP₂ hQ₁ hQ₂ hQ₁len hQ₂len
        (Or.inr (isPathFrom_ends_mem hP₂).1) (Or.inl rfl) (Or.inr rfl) ea₂x₁ ea₂y₂
        (hrot (hc ▸ hXsub))
    · exact localForKnot_of_corner hknot hP₁ hP₂ hQ₁ hQ₂ hQ₁len hQ₂len
        (Or.inl (isPathFrom_ends_mem hP₁).2) (Or.inr rfl) (Or.inr rfl) eb₁y₁ eb₁y₂
        (hrot (hc ▸ hXsub))
    · exact localForKnot_of_corner hknot hP₁ hP₂ hQ₁ hQ₂ hQ₁len hQ₂len
        (Or.inr (isPathFrom_ends_mem hP₂).2) (Or.inr rfl) (Or.inl rfl) eb₂y₁ eb₂x₂
        (hrot (hc ▸ hXsub))
  · exact localForKnot_of_flat_component hknot hP₁ hP₂ hQ₁ hQ₂ hK hQ₁len hQ₂len hX hflat

omit [DecidableEq V] [Fintype V] in
/-- Let the knot have antipaths of length one, with vertex set `K`, and let `X ⊆ K`. Then `X` is
local for the knot exactly when, in the subgraph induced on `K`, it lies in a triangle or in one
flat component. -/
lemma localForKnot_iff_intrinsic [Finite V] (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hQ₁ : pathLength Q₁ = 1) (hQ₂ : pathLength Q₂ = 1)
    (X : Set V) (hX : X ⊆ K) :
    LocalForKnot G P₁ P₂ Q₁ Q₂ X ↔
      IntrinsicLocal (G.induce K) {v : ↥K | (v : V) ∈ X} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hP₁, hP₂, hA₁, hA₂, -⟩ := id hknot
  obtain ⟨reach1, reach2, -⟩ :=
    knot_flat_branches G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hA₁ hA₂ K hK hQ₁ hQ₂
  refine ⟨fun hloc => ?_, localForKnot_of_intrinsicLocal hknot hP₁ hP₂ hA₁ hA₂ hK hQ₁ hQ₂ hX⟩
  by_cases hXQ : ∃ z ∈ X, z ∈ Q₁ ∨ z ∈ Q₂
  · exact intrinsicLocal_of_localForKnot_meets_Q hknot hP₁ hP₂ hA₁ hA₂ hK hQ₁ hQ₂ hX hloc hXQ
  · have hXPonly : ∀ z ∈ X, z ∈ P₁ ∨ z ∈ P₂ := fun z hz => by
      have hzK := hX hz; rw [hK] at hzK
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hzK
      rcases hzK with ((h | h) | h) | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd ⟨z, hz, Or.inl h⟩ hXQ
      · exact absurd ⟨z, hz, Or.inr h⟩ hXQ
    rcases Set.eq_empty_or_nonempty X with rfl | ⟨c, hc⟩
    · refine Or.inr (Or.inl ?_)
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    · rcases hloc.1 with hd | hd
      · have hsub : ∀ z ∈ X, z ∈ P₂ := fun z hz =>
          (hXPonly z hz).resolve_left (Set.disjoint_left.mp hd hz)
        exact Or.inr (Or.inr ⟨⟨c, hX hc⟩, hc, fun _ hB => reach2 _ _ (hsub c hc) (hsub _ hB)⟩)
      · have hsub : ∀ z ∈ X, z ∈ P₁ := fun z hz =>
          (hXPonly z hz).resolve_right (Set.disjoint_left.mp hd hz)
        exact Or.inr (Or.inr ⟨⟨c, hX hc⟩, hc, fun _ hB => reach1 _ _ (hsub c hc) (hsub _ hB)⟩)

omit [Fintype V] [DecidableEq V] in
/-- If `S \ X` is a subsingleton, then at least one of any two distinct elements of `S` lies in
`X`. -/
private theorem one_of_two_of_subsingleton {X S : Set V} {p q : V}
    (hS : (S \ X).Subsingleton) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    p ∈ X ∨ q ∈ X := by
  by_contra h
  simp only [not_or] at h
  exact hpq (hS ⟨hp, h.1⟩ ⟨hq, h.2⟩)

omit [DecidableEq V] [Fintype V] in
/-- Resolution is equivalent to missing at most one vertex from each of the four corner
triangles, together with meeting the two path branches. -/
private lemma resolvesKnot_iff_corner_saturation [Finite V] (G : SimpleGraph V)
    (P₁ P₂ Q₁ Q₂ : List V)
    (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hQ₁len : pathLength Q₁ = 1) (hQ₂len : pathLength Q₂ = 1) (X : Set V) :
    ResolvesKnot G P₁ P₂ Q₁ Q₂ X ↔
      (({x₁, x₂, a₁} : Set V) \ X).Subsingleton ∧
      (({x₁, y₂, a₂} : Set V) \ X).Subsingleton ∧
      (({y₁, y₂, b₁} : Set V) \ X).Subsingleton ∧
      (({y₁, x₂, b₂} : Set V) \ X).Subsingleton ∧
      (X ∩ {v : V | v ∈ P₁}).Nonempty ∧ (X ∩ {v : V | v ∈ P₂}).Nonempty := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨ex₁x₂, ex₁y₂, ey₁x₂, ey₁y₂, ea₁x₁, ea₁x₂, eb₁y₁, eb₁y₂, ea₂x₁, ea₂y₂, eb₂y₁, eb₂x₂⟩ :=
    knot_short_antipath_edges hknot hP₁ hP₂ hQ₁ hQ₂
  obtain ⟨p1x, p1y, p2a, p2b⟩ := knot_path_end_of_adj_antipath hknot hP₁ hP₂ hQ₁ hQ₂
  have hQ₁eq := anti_eq_pair_of_length_one hQ₁ hQ₁len
  have hQ₂eq := anti_eq_pair_of_length_one hQ₂ hQ₂len
  have ha₁ := (isPathFrom_ends_mem hP₁).1
  have hb₁ := (isPathFrom_ends_mem hP₁).2
  have ha₂ := (isPathFrom_ends_mem hP₂).1
  have hb₂ := (isPathFrom_ends_mem hP₂).2
  have hx₁ := (isPathFrom_ends_mem hQ₁).1
  have hy₁ := (isPathFrom_ends_mem hQ₁).2
  have hx₂ := (isPathFrom_ends_mem hQ₂).1
  have hy₂ := (isPathFrom_ends_mem hQ₂).2
  constructor
  · rintro ⟨hinc, hmeet₁, hmeet₂, hcover⟩
    have corner : ∀ (p q r : V),
        p ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} : Set V) →
        q ∈ Q₁ → r ∈ Q₂ → G.Adj p q → G.Adj p r →
        (({q, r, p} : Set V) \ X).Subsingleton := by
      intro p q r hp hq hr hpq hpr
      rw [triple_rot_right]
      intro z hz z' hz'
      have hpqX := hcover p hp q (Or.inl hq) hpq
      have hprX := hcover p hp r (Or.inr hr) hpr
      have hqrX : q ∈ X ∨ r ∈ X := hinc.elim (fun h => Or.inl (h hq)) (fun h => Or.inr (h hr))
      rcases hz with ⟨rfl | rfl | rfl, hnz⟩ <;> rcases hz' with ⟨rfl | rfl | rfl, hnz'⟩ <;>
        first | rfl | tauto
    exact ⟨corner a₁ x₁ x₂ (Or.inl ha₁) hx₁ hx₂ ea₁x₁ ea₁x₂,
      corner a₂ x₁ y₂ (Or.inr ha₂) hx₁ hy₂ ea₂x₁ ea₂y₂,
      corner b₁ y₁ y₂ (Or.inl hb₁) hy₁ hy₂ eb₁y₁ eb₁y₂,
      corner b₂ y₁ x₂ (Or.inr hb₂) hy₁ hx₂ eb₂y₁ eb₂x₂, hmeet₁, hmeet₂⟩
  · rintro ⟨hT₁, hT₂, hT₃, hT₄, hmeet₁, hmeet₂⟩
    have s₁ := one_of_two_of_subsingleton hT₁ (Or.inl rfl) (Or.inr (Or.inl rfl)) ex₁x₂.ne
    have s₂ := one_of_two_of_subsingleton hT₂ (Or.inl rfl) (Or.inr (Or.inl rfl)) ex₁y₂.ne
    have s₃ := one_of_two_of_subsingleton hT₃ (Or.inl rfl) (Or.inr (Or.inl rfl)) ey₁y₂.ne
    have s₄ := one_of_two_of_subsingleton hT₄ (Or.inl rfl) (Or.inr (Or.inl rfl)) ey₁x₂.ne
    refine ⟨?_, hmeet₁, hmeet₂, ?_⟩
    · have key : (x₁ ∈ X ∧ y₁ ∈ X) ∨ (x₂ ∈ X ∧ y₂ ∈ X) := by tauto
      rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl fun v hv => ?_
        rw [hQ₁eq] at hv; rcases List.mem_pair.mp hv with rfl | rfl <;> assumption
      · refine Or.inr fun v hv => ?_
        rw [hQ₂eq] at hv; rcases List.mem_pair.mp hv with rfl | rfl <;> assumption
    · intro u hu w hw huw
      simp only [Set.mem_union, Set.mem_ofPred_eq, hQ₁eq, hQ₂eq, List.mem_cons,
        List.not_mem_nil, or_false] at hu hw
      rcases hu with hu | hu <;> rcases hw with (rfl | rfl) | (rfl | rfl)
      · rw [p1x u hu _ (Or.inl rfl) huw]
        exact one_of_two_of_subsingleton hT₁ (by simp) (by simp) ea₁x₁.ne
      · rw [p1y u hu _ (Or.inl rfl) huw]
        exact one_of_two_of_subsingleton hT₃ (by simp) (by simp) eb₁y₁.ne
      · rw [p1x u hu _ (Or.inr rfl) huw]
        exact one_of_two_of_subsingleton hT₁ (by simp) (by simp) ea₁x₂.ne
      · rw [p1y u hu _ (Or.inr rfl) huw]
        exact one_of_two_of_subsingleton hT₃ (by simp) (by simp) eb₁y₂.ne
      · rw [p2a u hu _ (Or.inl rfl) huw]
        exact one_of_two_of_subsingleton hT₂ (by simp) (by simp) ea₂x₁.ne
      · rw [p2b u hu _ (Or.inl rfl) huw]
        exact one_of_two_of_subsingleton hT₄ (by simp) (by simp) eb₂y₁.ne
      · rw [p2b u hu _ (Or.inr rfl) huw]
        exact one_of_two_of_subsingleton hT₄ (by simp) (by simp) eb₂x₂.ne
      · rw [p2a u hu _ (Or.inr rfl) huw]
        exact one_of_two_of_subsingleton hT₂ (by simp) (by simp) ea₂y₂.ne

omit [DecidableEq V] [Fintype V] in
/-- Let the knot have antipaths of length one, with vertex set `K`, and let `X ⊆ K`. Then `X`
resolves the knot exactly when, in the subgraph induced on `K`, it misses at most one vertex of each
triangle and meets both `P₁` and `P₂`. -/
lemma resolvesKnot_iff_intrinsic [Finite V] (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hQ₁ : pathLength Q₁ = 1) (hQ₂ : pathLength Q₂ = 1)
    (X : Set V) :
    ResolvesKnot G P₁ P₂ Q₁ Q₂ X ↔
      IntrinsicSaturates (G.induce K) {v : ↥K | (v : V) ∈ X} ∧
        (X ∩ {v : V | v ∈ P₁}).Nonempty ∧
        (X ∩ {v : V | v ∈ P₂}).Nonempty := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hP₁, hP₂, hA₁, hA₂, -⟩ := id hknot
  obtain ⟨ex₁x₂, ex₁y₂, ey₁x₂, ey₁y₂, ea₁x₁, ea₁x₂, eb₁y₁, eb₁y₂, ea₂x₁, ea₂y₂, eb₂y₁, eb₂x₂⟩ :=
    knot_short_antipath_edges hknot hP₁ hP₂ hA₁ hA₂
  have memK : ∀ z : V, z ∈ P₁ ∨ z ∈ P₂ ∨ z ∈ Q₁ ∨ z ∈ Q₂ → z ∈ K := by
    intro z hz; rw [hK]; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have ka₁ := memK a₁ (Or.inl (isPathFrom_ends_mem hP₁).1)
  have kb₁ := memK b₁ (Or.inl (isPathFrom_ends_mem hP₁).2)
  have ka₂ := memK a₂ (Or.inr (Or.inl (isPathFrom_ends_mem hP₂).1))
  have kb₂ := memK b₂ (Or.inr (Or.inl (isPathFrom_ends_mem hP₂).2))
  have kx₁ := memK x₁ (Or.inr (Or.inr (Or.inl (isPathFrom_ends_mem hA₁).1)))
  have ky₁ := memK y₁ (Or.inr (Or.inr (Or.inl (isPathFrom_ends_mem hA₁).2)))
  have kx₂ := memK x₂ (Or.inr (Or.inr (Or.inr (isPathFrom_ends_mem hA₂).1)))
  have ky₂ := memK y₂ (Or.inr (Or.inr (Or.inr (isPathFrom_ends_mem hA₂).2)))
  have rawCorner : ∀ (p q r : V), p ∈ K → q ∈ K → r ∈ K →
      G.Adj p q → G.Adj q r → G.Adj r p →
      IntrinsicSaturates (G.induce K) {v : ↥K | (v : V) ∈ X} →
      (({p, q, r} : Set V) \ X).Subsingleton := by
    intro p q r kp kq kr hpq hqr hrp hs z hz z' hz'
    have hmem : ∀ {w : V}, w ∈ ({p, q, r} : Set V) \ X →
        ∃ kw : w ∈ K, (⟨w, kw⟩ : ↥K) ∈
          ({(⟨p, kp⟩ : ↥K), ⟨q, kq⟩, ⟨r, kr⟩} : Set (↥K)) \ {v : ↥K | (v : V) ∈ X} := by
      rintro w ⟨rfl | rfl | rfl, hnw⟩
      · exact ⟨kp, Or.inl rfl, hnw⟩
      · exact ⟨kq, Or.inr (Or.inl rfl), hnw⟩
      · exact ⟨kr, Or.inr (Or.inr rfl), hnw⟩
    obtain ⟨_, hzsub⟩ := hmem hz
    obtain ⟨_, hzsub'⟩ := hmem hz'
    exact congrArg Subtype.val (hs ⟨p, kp⟩ ⟨q, kq⟩ ⟨r, kr⟩ hpq hqr hrp hzsub hzsub')
  have intrinsic_iff_corners : IntrinsicSaturates (G.induce K) {v : ↥K | (v : V) ∈ X} ↔
      (({x₁, x₂, a₁} : Set V) \ X).Subsingleton ∧
      (({x₁, y₂, a₂} : Set V) \ X).Subsingleton ∧
      (({y₁, y₂, b₁} : Set V) \ X).Subsingleton ∧
      (({y₁, x₂, b₂} : Set V) \ X).Subsingleton := by
    constructor
    · intro hs
      exact ⟨rawCorner x₁ x₂ a₁ kx₁ kx₂ ka₁ ex₁x₂ ea₁x₂.symm ea₁x₁ hs,
        rawCorner x₁ y₂ a₂ kx₁ ky₂ ka₂ ex₁y₂ ea₂y₂.symm ea₂x₁ hs,
        rawCorner y₁ y₂ b₁ ky₁ ky₂ kb₁ ey₁y₂ eb₁y₂.symm eb₁y₁ hs,
        rawCorner y₁ x₂ b₂ ky₁ kx₂ kb₂ ey₁x₂ eb₂x₂.symm eb₂y₁ hs⟩
    · rintro ⟨hT₁, hT₂, hT₃, hT₄⟩ u v w huv hvw hwu z hz z' hz'
      have hc := knot_triangle_is_corner G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
        hknot hP₁ hP₂ hA₁ hA₂ K hK hQ₁ hQ₂ huv hvw hwu
      have hraw : (({(u : V), (v : V), (w : V)} : Set V) \ X).Subsingleton := by
        rcases hc with hc | hc | hc | hc <;> rw [hc] <;> assumption
      apply Subtype.ext
      apply hraw
      · refine ⟨?_, hz.2⟩
        rcases hz.1 with rfl | rfl | rfl <;> simp
      · refine ⟨?_, hz'.2⟩
        rcases hz'.1 with rfl | rfl | rfl <;> simp
  rw [resolvesKnot_iff_corner_saturation G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
    hknot hP₁ hP₂ hA₁ hA₂ hQ₁ hQ₂ X, intrinsic_iff_corners]
  tauto

end PaperLib.PerfectGraph
