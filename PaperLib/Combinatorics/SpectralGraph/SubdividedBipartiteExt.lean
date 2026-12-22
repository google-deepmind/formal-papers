/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SpectralGraph.Nosal
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Subdivided Complete Bipartite Graphs and Their Adjacency Spectral Radius

This module defines the subdivided complete bipartite graph $SK_{a, b}$
(`SimpleGraph.subdividedCompleteBipartite a b`) on `Fin a ⊕ Fin b ⊕ Unit`, obtained from the
complete bipartite graph $K_{a, b}$ by subdividing a single edge between index `0` in `Fin a` and
index `0` in `Fin b` via a subdivision vertex `Sum.inr (Sum.inr ())`. We establish its
combinatorial invariants (symmetry isomorphism, triangle-freeness, vertex degrees, edge count
`a * b + 1`, connectedness, bipartiteness characterization, odd girth `5`, and isomorphism
$SK_{2, 2} \simeq C_5$) and characterize its real adjacency spectral radius via the five-part
equitable quotient polynomial `SimpleGraph.subdividedBipartitePoly a b`.

## Main declarations

- **Carrier, graph, and symmetry isomorphism (`SimpleGraph`)**:
  `SimpleGraph.SubdividedBipartiteVert`, `SimpleGraph.card_subdividedBipartiteVert`,
  `SimpleGraph.subdividedCompleteBipartite`, `SimpleGraph.subdividedCompleteBipartite_def`,
  `SimpleGraph.instDecidableRelSubdividedCompleteBipartiteAdj`,
  `SimpleGraph.subdividedCompleteBipartite_adj`,
  `SimpleGraph.subdividedCompleteBipartiteSymmIso`.
- **Combinatorial invariants and cycle structure (`SimpleGraph`)**:
  `SimpleGraph.subdividedCompleteBipartite_cliqueFree_three`,
  `SimpleGraph.subdividedCompleteBipartite_connected`,
  `SimpleGraph.subdividedCompleteBipartite_degree_inl`,
  `SimpleGraph.subdividedCompleteBipartite_degree_inr_inl`,
  `SimpleGraph.subdividedCompleteBipartite_degree_subdiv`,
  `SimpleGraph.subdividedCompleteBipartite_card_edgeFinset`,
  `SimpleGraph.subdividedCompleteBipartite_not_isBipartite`,
  `SimpleGraph.subdividedCompleteBipartite_isBipartite_iff`,
  `SimpleGraph.subdividedCompleteBipartite_eoddGirth`,
  `SimpleGraph.subdividedCompleteBipartite_oddGirth`,
  `SimpleGraph.subdividedCompleteBipartiteTwoTwoIsoCycleFive`,
  `SimpleGraph.subdividedCompleteBipartiteTwoTwoEmbedding`.
- **Equitable quotient polynomial and spectral radius bounds (`SimpleGraph`)**:
  `SimpleGraph.subdividedBipartitePoly`, `SimpleGraph.subdividedBipartitePoly_def`,
  `SimpleGraph.subdividedBipartitePoly_comm`, `SimpleGraph.eval_subdividedBipartitePoly`,
  `SimpleGraph.subdividedBipartitePoly_two_left`,
  `SimpleGraph.subdividedBipartitePoly_two_right`,
  `SimpleGraph.adjSpectralRadius_subdividedCompleteBipartite_comm`,
  `SimpleGraph.adjSpectralRadius_subdividedCompleteBipartite_two_two`,
  `SimpleGraph.two_le_adjSpectralRadius_subdividedCompleteBipartite`,
  `SimpleGraph.eval_subdividedBipartitePoly_adjSpectralRadius_of_one_le`,
  `SimpleGraph.eval_subdividedBipartitePoly_adjSpectralRadius`,
  `SimpleGraph.sqrt_sub_two_lt_adjSpectralRadius_subdividedCompleteBipartite`,
  `SimpleGraph.strictMonoOn_eval_subdividedBipartitePoly`,
  `SimpleGraph.eval_subdividedBipartitePoly_pos_of_gt`,
  `SimpleGraph.adjSpectralRadius_subdividedCompleteBipartite_lt_iff_eval_pos`,
  `SimpleGraph.lt_adjSpectralRadius_subdividedCompleteBipartite_iff_eval_neg`,
  `SimpleGraph.sqrt_sub_one_lt_adjSpectralRadius_subdividedCompleteBipartite_iff`,
  `SimpleGraph.sqrt_sub_one_lt_adjSpectralRadius_subdividedCompleteBipartite`,
  `SimpleGraph.sqrt_sub_one_lt_adjSpectralRadius_subdividedCompleteBipartite_two`,
  `SimpleGraph.adjSpectralRadius_subdividedCompleteBipartite_five_lt_sqrt`.
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Subdivided Complete Bipartite Graph Carrier, Adjacency, and Symmetry -/

/-- Vertex type `Fin a ⊕ Fin b ⊕ Unit` of the subdivided complete bipartite graph $SK_{a, b}$,
consisting of left part `Fin a`, right part `Fin b`, and a single subdivision vertex `Unit`. -/
abbrev SubdividedBipartiteVert (a b : ℕ) : Type :=
  Fin a ⊕ Fin b ⊕ Unit

/-- The subdivided complete bipartite graph $SK_{a, b}$ has `a + b + 1` vertices. -/
theorem card_subdividedBipartiteVert (a b : ℕ) :
    Fintype.card (SubdividedBipartiteVert a b) = a + b + 1 := by
  simp [SubdividedBipartiteVert, Nat.add_assoc]

/-- The subdivided complete bipartite graph $SK_{a, b}$ on `Fin a ⊕ Fin b ⊕ Unit`, obtained from
the complete bipartite graph $K_{a, b}$ by deleting the edge between index `0` in `Fin a` and
index `0` in `Fin b` (when present) and joining any index-`0` vertex of `Fin a` or `Fin b` to the
subdivision vertex `Sum.inr (Sum.inr ())`. -/
def subdividedCompleteBipartite (a b : ℕ) : SimpleGraph (SubdividedBipartiteVert a b) where
  Adj u v :=
    match u, v with
    | .inl i, .inr (.inl j) => ¬ (i.val = 0 ∧ j.val = 0)
    | .inr (.inl j), .inl i => ¬ (i.val = 0 ∧ j.val = 0)
    | .inl i, .inr (.inr _) => i.val = 0
    | .inr (.inr _), .inl i => i.val = 0
    | .inr (.inl j), .inr (.inr _) => j.val = 0
    | .inr (.inr _), .inr (.inl j) => j.val = 0
    | _, _ => False
  symm.symm u v h := by
    rcases u with i | (j | _) <;> rcases v with i' | (j' | _) <;> exact h
  loopless.irrefl u h := by
    rcases u with i | (j | _) <;> exact h

/-- Definitional unfolding of `SimpleGraph.subdividedCompleteBipartite`. -/
theorem subdividedCompleteBipartite_def (a b : ℕ) :
    subdividedCompleteBipartite a b =
      { Adj := fun u v ↦
          match u, v with
          | .inl i, .inr (.inl j) => ¬ (i.val = 0 ∧ j.val = 0)
          | .inr (.inl j), .inl i => ¬ (i.val = 0 ∧ j.val = 0)
          | .inl i, .inr (.inr _) => i.val = 0
          | .inr (.inr _), .inl i => i.val = 0
          | .inr (.inl j), .inr (.inr _) => j.val = 0
          | .inr (.inr _), .inr (.inl j) => j.val = 0
          | _, _ => False
        symm := ⟨fun u v h ↦ by
          rcases u with i | (j | _) <;> rcases v with i' | (j' | _) <;> exact h⟩
        loopless := ⟨fun u h ↦ by rcases u with i | (j | _) <;> exact h⟩ } := by
  rfl

/-- Explicit decidability instance for adjacency in `subdividedCompleteBipartite a b`. -/
instance instDecidableRelSubdividedCompleteBipartiteAdj (a b : ℕ) :
    DecidableRel (subdividedCompleteBipartite a b).Adj
  | .inl i, .inr (.inl j) => decidable_of_iff (¬ (i.val = 0 ∧ j.val = 0)) (by rfl)
  | .inr (.inl j), .inl i => decidable_of_iff (¬ (i.val = 0 ∧ j.val = 0)) (by rfl)
  | .inl i, .inr (.inr _) => decidable_of_iff (i.val = 0) (by rfl)
  | .inr (.inr _), .inl i => decidable_of_iff (i.val = 0) (by rfl)
  | .inr (.inl j), .inr (.inr _) => decidable_of_iff (j.val = 0) (by rfl)
  | .inr (.inr _), .inr (.inl j) => decidable_of_iff (j.val = 0) (by rfl)
  | .inl _, .inl _ => isFalse (by simp [subdividedCompleteBipartite])
  | .inr (.inl _), .inr (.inl _) => isFalse (by simp [subdividedCompleteBipartite])
  | .inr (.inr _), .inr (.inr _) => isFalse (by simp [subdividedCompleteBipartite])

/-- General characterization of adjacency in `subdividedCompleteBipartite a b`. -/
theorem subdividedCompleteBipartite_adj {a b : ℕ} {u v : SubdividedBipartiteVert a b} :
    (subdividedCompleteBipartite a b).Adj u v ↔
      (∃ (i : Fin a) (j : Fin b), ¬ (i.val = 0 ∧ j.val = 0) ∧
        ((u = .inl i ∧ v = .inr (.inl j)) ∨ (u = .inr (.inl j) ∧ v = .inl i))) ∨
      (∃ i : Fin a, i.val = 0 ∧
        ((u = .inl i ∧ v = .inr (.inr ())) ∨ (u = .inr (.inr ()) ∧ v = .inl i))) ∨
      (∃ j : Fin b, j.val = 0 ∧
        ((u = .inr (.inl j) ∧ v = .inr (.inr ())) ∨
          (u = .inr (.inr ()) ∧ v = .inr (.inl j)))) := by
  rcases u with i | (j | ⟨⟩) <;> rcases v with i' | (j' | ⟨⟩) <;>
    simp [subdividedCompleteBipartite]

@[simp]
theorem subdividedCompleteBipartite_adj_inl_inl {a b : ℕ} (i i' : Fin a) :
    ¬ (subdividedCompleteBipartite a b).Adj (.inl i) (.inl i') := by
  simp [subdividedCompleteBipartite]

@[simp]
theorem subdividedCompleteBipartite_adj_inr_inl_inr_inl {a b : ℕ} (j j' : Fin b) :
    ¬ (subdividedCompleteBipartite a b).Adj (.inr (.inl j)) (.inr (.inl j')) := by
  simp [subdividedCompleteBipartite]

theorem subdividedCompleteBipartite_adj_inr_inr_inr_inr {a b : ℕ} (u u' : Unit) :
    ¬ (subdividedCompleteBipartite a b).Adj (.inr (.inr u)) (.inr (.inr u')) := by
  simp [subdividedCompleteBipartite]

@[simp, grind =]
theorem subdividedCompleteBipartite_adj_inl_inr_inl {a b : ℕ} (i : Fin a) (j : Fin b) :
    (subdividedCompleteBipartite a b).Adj (.inl i) (.inr (.inl j)) ↔ ¬ (i.val = 0 ∧ j.val = 0) := by
  rfl

@[simp, grind =]
theorem subdividedCompleteBipartite_adj_inr_inl_inl {a b : ℕ} (j : Fin b) (i : Fin a) :
    (subdividedCompleteBipartite a b).Adj (.inr (.inl j)) (.inl i) ↔ ¬ (i.val = 0 ∧ j.val = 0) := by
  rfl

@[simp, grind =]
theorem subdividedCompleteBipartite_adj_inl_inr_inr {a b : ℕ} (i : Fin a) (u : Unit) :
    (subdividedCompleteBipartite a b).Adj (.inl i) (.inr (.inr u)) ↔ i.val = 0 := by
  rfl

@[simp, grind =]
theorem subdividedCompleteBipartite_adj_inr_inr_inl {a b : ℕ} (u : Unit) (i : Fin a) :
    (subdividedCompleteBipartite a b).Adj (.inr (.inr u)) (.inl i) ↔ i.val = 0 := by
  rfl

@[simp, grind =]
theorem subdividedCompleteBipartite_adj_inr_inl_inr_inr {a b : ℕ} (j : Fin b) (u : Unit) :
    (subdividedCompleteBipartite a b).Adj (.inr (.inl j)) (.inr (.inr u)) ↔ j.val = 0 := by
  rfl

@[simp, grind =]
theorem subdividedCompleteBipartite_adj_inr_inr_inr_inl {a b : ℕ} (u : Unit) (j : Fin b) :
    (subdividedCompleteBipartite a b).Adj (.inr (.inr u)) (.inr (.inl j)) ↔ j.val = 0 := by
  rfl

/-- Symmetry graph isomorphism `subdividedCompleteBipartite a b ≃g subdividedCompleteBipartite b a`
exchanging the parts `Fin a` and `Fin b` while fixing the subdivision vertex. -/
def subdividedCompleteBipartiteSymmIso (a b : ℕ) :
    subdividedCompleteBipartite a b ≃g subdividedCompleteBipartite b a where
  toFun
    | .inl i => .inr (.inl i)
    | .inr (.inl j) => .inl j
    | .inr (.inr u) => .inr (.inr u)
  invFun
    | .inl j => .inr (.inl j)
    | .inr (.inl i) => .inl i
    | .inr (.inr u) => .inr (.inr u)
  left_inv x := by rcases x with i | (j | u) <;> rfl
  right_inv x := by rcases x with j | (i | u) <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | (j | u) <;> rcases y with i' | (j' | u') <;> simp [and_comm]

@[simp, grind =]
theorem subdividedCompleteBipartiteSymmIso_apply_inl (a b : ℕ) (i : Fin a) :
    subdividedCompleteBipartiteSymmIso a b (.inl i) = .inr (.inl i) := by
  rfl

@[simp, grind =]
theorem subdividedCompleteBipartiteSymmIso_apply_inr_inl (a b : ℕ) (j : Fin b) :
    subdividedCompleteBipartiteSymmIso a b (.inr (.inl j)) = .inl j := by
  rfl

@[simp, grind =]
theorem subdividedCompleteBipartiteSymmIso_apply_inr_inr (a b : ℕ) (u : Unit) :
    subdividedCompleteBipartiteSymmIso a b (.inr (.inr u)) = .inr (.inr u) := by
  rfl

@[simp, grind =]
theorem subdividedCompleteBipartiteSymmIso_symm_apply_inl (a b : ℕ) (j : Fin b) :
    (subdividedCompleteBipartiteSymmIso a b).symm (.inl j) = .inr (.inl j) := by
  rfl

@[simp, grind =]
theorem subdividedCompleteBipartiteSymmIso_symm_apply_inr_inl (a b : ℕ) (i : Fin a) :
    (subdividedCompleteBipartiteSymmIso a b).symm (.inr (.inl i)) = .inl i := by
  rfl

@[simp, grind =]
theorem subdividedCompleteBipartiteSymmIso_symm_apply_inr_inr (a b : ℕ) (u : Unit) :
    (subdividedCompleteBipartiteSymmIso a b).symm (.inr (.inr u)) = .inr (.inr u) := by
  rfl

/-! ### 2. Combinatorial Properties: Triangle-Freeness, Degrees, Connectedness, and Odd Girth -/

/-- Every subdivided complete bipartite graph $SK_{a, b}$ is triangle-free, for all `a b : ℕ`. -/
theorem subdividedCompleteBipartite_cliqueFree_three (a b : ℕ) :
    (subdividedCompleteBipartite a b).CliqueFree 3 := by
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hadj_xy : (subdividedCompleteBipartite a b).Adj x y :=
    hs.isClique (by simp) (by simp) hxy
  have hadj_xz : (subdividedCompleteBipartite a b).Adj x z :=
    hs.isClique (by simp) (by simp) hxz
  have hadj_yz : (subdividedCompleteBipartite a b).Adj y z :=
    hs.isClique (by simp) (by simp) hyz
  rcases x with ix | (jx | ux) <;> rcases y with iy | (jy | uy) <;>
    rcases z with iz | (jz | uz) <;>
    simp_all

/-- For `1 ≤ a` and `1 ≤ b`, the subdivided complete bipartite graph $SK_{a, b}$ is connected. -/
theorem subdividedCompleteBipartite_connected {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (subdividedCompleteBipartite a b).Connected := by
  let G := subdividedCompleteBipartite a b
  let a₀ : Fin a := ⟨0, ha⟩
  let b₀ : Fin b := ⟨0, hb⟩
  let w₀ : SubdividedBipartiteVert a b := .inr (.inr ())
  have hw_a₀ : G.Reachable w₀ (.inl a₀) := Adj.reachable (by simp [G, w₀, a₀])
  have hw_b₀ : G.Reachable w₀ (.inr (.inl b₀)) := Adj.reachable (by simp [G, w₀, b₀])
  have hr : ∀ v : SubdividedBipartiteVert a b, G.Reachable w₀ v := by
    rintro (i | (j | ⟨⟩))
    · by_cases hi : i.val = 0
      · have hia : i = a₀ := Fin.ext hi
        exact hia ▸ hw_a₀
      · exact hw_b₀.trans (Adj.reachable (by simp [G, b₀, hi]))
    · by_cases hj : j.val = 0
      · have hjb : j = b₀ := Fin.ext hj
        exact hjb ▸ hw_b₀
      · exact hw_a₀.trans (Adj.reachable (by simp [G, a₀, hj]))
    · exact Reachable.refl w₀
  have : Nonempty (SubdividedBipartiteVert a b) := ⟨w₀⟩
  exact Connected.mk fun u v ↦ (hr u).symm.trans (hr v)

private lemma neighborFinset_subdividedCompleteBipartite_inl_zero {a b : ℕ} (hb : 1 ≤ b)
    {i : Fin a} (hi : i.val = 0) :
    (subdividedCompleteBipartite a b).neighborFinset (.inl i) =
      insert (.inr (.inr ()))
        ((Finset.univ.erase (⟨0, hb⟩ : Fin b)).image fun j ↦ .inr (.inl j)) := by
  ext v
  rcases v with i' | (j | ⟨⟩)
  · simp
  · simp only [mem_neighborFinset, subdividedCompleteBipartite_adj_inl_inr_inl, hi, true_and,
      Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, Sum.inr.injEq, Sum.inl.injEq, exists_eq_right]
    simp [Fin.ext_iff]
  · simp [hi]

private lemma neighborFinset_subdividedCompleteBipartite_inl_ne_zero {a b : ℕ} {i : Fin a}
    (hi : i.val ≠ 0) :
    (subdividedCompleteBipartite a b).neighborFinset (.inl i) =
      Finset.univ.image fun j : Fin b ↦ .inr (.inl j) := by
  ext v
  rcases v with i' | (j | ⟨⟩) <;> simp [hi]

private lemma neighborFinset_subdividedCompleteBipartite_subdiv {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    (subdividedCompleteBipartite a b).neighborFinset (.inr (.inr ())) =
      {.inl ⟨0, ha⟩, .inr (.inl ⟨0, hb⟩)} := by
  ext v
  rcases v with i | (j | ⟨⟩)
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · simp

/-- For `1 ≤ b`, every vertex `Sum.inl i` in the left part of $SK_{a, b}$ has degree `b`. -/
theorem subdividedCompleteBipartite_degree_inl {a b : ℕ} (hb : 1 ≤ b) (i : Fin a) :
    (subdividedCompleteBipartite a b).degree (.inl i) = b := by
  have hinj : Function.Injective
      (fun j : Fin b ↦ (.inr (.inl j) : SubdividedBipartiteVert a b)) :=
    fun _ _ h ↦ by simpa using h
  rw [← card_neighborFinset_eq_degree]
  by_cases hi : i.val = 0
  · rw [neighborFinset_subdividedCompleteBipartite_inl_zero hb hi, Finset.card_insert_of_notMem]
    · rw [Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    · simp
  · rw [neighborFinset_subdividedCompleteBipartite_inl_ne_zero hi,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ a`, every vertex `Sum.inr (Sum.inl j)` in the right part of $SK_{a, b}$ has degree
`a`. -/
theorem subdividedCompleteBipartite_degree_inr_inl {a b : ℕ} (ha : 1 ≤ a) (j : Fin b) :
    (subdividedCompleteBipartite a b).degree (.inr (.inl j)) = a := by
  have heq := (subdividedCompleteBipartiteSymmIso a b).degree_eq (.inr (.inl j))
  rw [subdividedCompleteBipartiteSymmIso_apply_inr_inl] at heq
  exact heq.symm.trans (subdividedCompleteBipartite_degree_inl ha j)

/-- For `1 ≤ a` and `1 ≤ b`, the subdivision vertex `Sum.inr (Sum.inr ())` in $SK_{a, b}$ has
degree `2`. -/
theorem subdividedCompleteBipartite_degree_subdiv {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (subdividedCompleteBipartite a b).degree (.inr (.inr ())) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_subdividedCompleteBipartite_subdiv ha hb]
  simp

/-- For `1 ≤ a` and `1 ≤ b`, the subdivided complete bipartite graph $SK_{a, b}$ has `a * b + 1`
edges. -/
theorem subdividedCompleteBipartite_card_edgeFinset {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (subdividedCompleteBipartite a b).edgeFinset.card = a * b + 1 := by
  have hsum := (subdividedCompleteBipartite a b).sum_degrees_eq_twice_card_edges
  have hcalc : ∑ v : SubdividedBipartiteVert a b,
      (subdividedCompleteBipartite a b).degree v = a * b + b * a + 2 := by
    simp only [SubdividedBipartiteVert, Fintype.sum_sum_type, Fintype.sum_unique]
    have hA : ∑ i : Fin a, (subdividedCompleteBipartite a b).degree (.inl i) = a * b := by
      simp [subdividedCompleteBipartite_degree_inl hb]
    have hB : ∑ j : Fin b,
        (subdividedCompleteBipartite a b).degree (.inr (.inl j)) = b * a := by
      simp [subdividedCompleteBipartite_degree_inr_inl ha]
    have hS : (subdividedCompleteBipartite a b).degree (.inr (.inr default)) = 2 :=
      subdividedCompleteBipartite_degree_subdiv ha hb
    rw [hA, hB, hS]
    omega
  have hcomm : b * a = a * b := Nat.mul_comm b a
  omega

private def fiveCycleWalk {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (subdividedCompleteBipartite a b).Walk (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) :=
  .cons (by simp : (subdividedCompleteBipartite a b).Adj (.inl ⟨0, by omega⟩) (.inr (.inr ())))
    (.cons (by simp : (subdividedCompleteBipartite a b).Adj (.inr (.inr ()))
        (.inr (.inl ⟨0, by omega⟩)))
      (.cons (by simp : (subdividedCompleteBipartite a b).Adj (.inr (.inl ⟨0, by omega⟩))
          (.inl ⟨1, ha⟩))
        (.cons (by simp : (subdividedCompleteBipartite a b).Adj (.inl ⟨1, ha⟩)
            (.inr (.inl ⟨1, hb⟩)))
          (.cons (by simp : (subdividedCompleteBipartite a b).Adj (.inr (.inl ⟨1, hb⟩))
              (.inl ⟨0, by omega⟩)) .nil))))

private lemma fiveCycleWalk_length {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (fiveCycleWalk ha hb).length = 5 :=
  rfl

/-- For `2 ≤ a` and `2 ≤ b`, the extended odd girth of $SK_{a, b}$ equals `5`. -/
theorem subdividedCompleteBipartite_eoddGirth {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (subdividedCompleteBipartite a b).eoddGirth = 5 := by
  refine le_antisymm ?_
    (cliqueFree_three_iff_five_le_eoddGirth.mp (subdividedCompleteBipartite_cliqueFree_three a b))
  have hodd : Odd (fiveCycleWalk ha hb).length := by
    rw [fiveCycleWalk_length]
    exact ⟨2, rfl⟩
  simpa [fiveCycleWalk_length] using (fiveCycleWalk ha hb).eoddGirth_le_length_of_odd hodd

/-- For `2 ≤ a` and `2 ≤ b`, the subdivided complete bipartite graph $SK_{a, b}$ is not
bipartite. -/
theorem subdividedCompleteBipartite_not_isBipartite {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ¬ (subdividedCompleteBipartite a b).IsBipartite := by
  rw [← eoddGirth_ne_top, subdividedCompleteBipartite_eoddGirth ha hb]
  exact ENat.natCast_ne_top 5

/-- Complete characterization of bipartiteness for $SK_{a, b}$: the graph is bipartite if and only
if `a ≤ 1` or `b ≤ 1`. -/
theorem subdividedCompleteBipartite_isBipartite_iff (a b : ℕ) :
    (subdividedCompleteBipartite a b).IsBipartite ↔ a ≤ 1 ∨ b ≤ 1 := by
  have hleft : ∀ {a' : ℕ}, a' ≤ 1 → ∀ b' : ℕ, (subdividedCompleteBipartite a' b').IsBipartite := by
    intro a' ha' b'
    refine ⟨Coloring.mk (fun v : SubdividedBipartiteVert a' b' ↦
      match v with
      | .inl _ => (0 : Fin 2)
      | .inr (.inl j) => if j.val = 0 then 0 else 1
      | .inr (.inr _) => 1) ?_⟩
    intro u v huv
    rcases u with i | (j | ⟨⟩) <;> rcases v with i' | (j' | ⟨⟩)
    · exact False.elim huv
    · have hi0 : i.val = 0 := by have := i.isLt; omega
      have hj' : j'.val ≠ 0 := fun h0 ↦ huv ⟨hi0, h0⟩
      simp [hj']
    · simp
    · have hi'0 : i'.val = 0 := by have := i'.isLt; omega
      have hj : j.val ≠ 0 := fun h0 ↦ huv ⟨hi'0, h0⟩
      simp [hj]
    · exact False.elim huv
    · have hj0 : j.val = 0 := huv
      simp [hj0]
    · simp
    · have hj'0 : j'.val = 0 := huv
      simp [hj'0]
    · exact False.elim huv
  refine ⟨fun hbip ↦ ?_, ?_⟩
  · by_contra! hgt
    exact subdividedCompleteBipartite_not_isBipartite hgt.1 hgt.2 hbip
  · rintro (ha | hb)
    · exact hleft ha b
    · obtain ⟨c⟩ := hleft hb a
      exact ⟨c.comp (subdividedCompleteBipartiteSymmIso a b).toHom⟩

/-- For `2 ≤ a` and `2 ≤ b`, the odd girth of $SK_{a, b}$ equals `5`. -/
theorem subdividedCompleteBipartite_oddGirth {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (subdividedCompleteBipartite a b).oddGirth = 5 := by
  simp [oddGirth_def, subdividedCompleteBipartite_eoddGirth ha hb]

/-- Graph isomorphism `subdividedCompleteBipartite 2 2 ≃g cycleGraph 5` identifying $SK_{2, 2}$
with the `5`-cycle $C_5$. -/
def subdividedCompleteBipartiteTwoTwoIsoCycleFive :
    subdividedCompleteBipartite 2 2 ≃g cycleGraph 5 where
  toFun
    | .inl ⟨0, _⟩ => 0
    | .inr (.inr ()) => 1
    | .inr (.inl ⟨0, _⟩) => 2
    | .inl ⟨1, _⟩ => 3
    | .inr (.inl ⟨1, _⟩) => 4
  invFun
    | 0 => .inl 0
    | 1 => .inr (.inr ())
    | 2 => .inr (.inl 0)
    | 3 => .inl 1
    | 4 => .inr (.inl 1)
  left_inv x := by
    rcases x with i | (j | ⟨⟩)
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · rfl
  right_inv y := by
    fin_cases y <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | (j | ⟨⟩) <;> rcases y with i' | (j' | ⟨⟩)
    · fin_cases i <;> fin_cases i' <;> decide +revert
    · fin_cases i <;> fin_cases j' <;> decide +revert
    · fin_cases i <;> decide +revert
    · fin_cases j <;> fin_cases i' <;> decide +revert
    · fin_cases j <;> fin_cases j' <;> decide +revert
    · fin_cases j <;> decide +revert
    · fin_cases i' <;> decide +revert
    · fin_cases j' <;> decide +revert
    · decide +revert

@[simp, grind =]
theorem subdividedCompleteBipartiteTwoTwoIsoCycleFive_apply_inl (i : Fin 2) :
    subdividedCompleteBipartiteTwoTwoIsoCycleFive (.inl i) = if i = 0 then 0 else 3 := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem subdividedCompleteBipartiteTwoTwoIsoCycleFive_apply_inr_inl (j : Fin 2) :
    subdividedCompleteBipartiteTwoTwoIsoCycleFive (.inr (.inl j)) = if j = 0 then 2 else 4 := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem subdividedCompleteBipartiteTwoTwoIsoCycleFive_apply_inr_inr (u : Unit) :
    subdividedCompleteBipartiteTwoTwoIsoCycleFive (.inr (.inr u)) = 1 := by
  rfl

@[simp, grind =]
theorem subdividedCompleteBipartiteTwoTwoIsoCycleFive_symm_apply (k : Fin 5) :
    subdividedCompleteBipartiteTwoTwoIsoCycleFive.symm k =
      match k with
      | 0 => .inl 0
      | 1 => .inr (.inr ())
      | 2 => .inr (.inl 0)
      | 3 => .inl 1
      | 4 => .inr (.inl 1) := by
  fin_cases k <;> rfl

/-- Canonical induced graph embedding of $SK_{2, 2}$ into $SK_{a, b}$ for `2 ≤ a` and `2 ≤ b`. -/
def subdividedCompleteBipartiteTwoTwoEmbedding {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    subdividedCompleteBipartite 2 2 ↪g subdividedCompleteBipartite a b where
  toFun
    | .inl i => .inl ⟨i.val, lt_of_lt_of_le i.isLt ha⟩
    | .inr (.inl j) => .inr (.inl ⟨j.val, lt_of_lt_of_le j.isLt hb⟩)
    | .inr (.inr u) => .inr (.inr u)
  inj' x y h := by
    rcases x with i | (j | ⟨⟩) <;> rcases y with i' | (j' | ⟨⟩) <;> try cases h
    · exact congrArg Sum.inl (Fin.ext (by simpa using h))
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by simpa using h))
    · rfl
  map_rel_iff' {x y} := by
    let f : SubdividedBipartiteVert 2 2 → SubdividedBipartiteVert a b
      | .inl i => .inl ⟨i.val, lt_of_lt_of_le i.isLt ha⟩
      | .inr (.inl j) => .inr (.inl ⟨j.val, lt_of_lt_of_le j.isLt hb⟩)
      | .inr (.inr u) => .inr (.inr u)
    change (subdividedCompleteBipartite a b).Adj (f x) (f y) ↔
      (subdividedCompleteBipartite 2 2).Adj x y
    rcases x with i | (j | ⟨⟩) <;> rcases y with i' | (j' | ⟨⟩) <;> simp [f]

/-! ### 3. Equitable Quotient Polynomial and Adjacency Spectral Radius -/

/-- Five-part equitable quotient polynomial of the subdivided complete bipartite graph $SK_{a, b}$:
`X ^ 5 - (a * b + 1) X ^ 3 + (3 a b + 1 - 2 a - 2 b) X - (2 a b + 2 - 2 a - 2 b)`. -/
noncomputable def subdividedBipartitePoly (a b : ℕ) : ℝ[X] :=
  Polynomial.X ^ 5 - Polynomial.C ((a * b + 1 : ℕ) : ℝ) * Polynomial.X ^ 3 +
    Polynomial.C (3 * (a * b : ℝ) + 1 - 2 * (a : ℝ) - 2 * (b : ℝ)) * Polynomial.X -
    Polynomial.C (2 * (a * b : ℝ) + 2 - 2 * (a : ℝ) - 2 * (b : ℝ))

/-- Definitional unfolding of `SimpleGraph.subdividedBipartitePoly`. -/
theorem subdividedBipartitePoly_def (a b : ℕ) :
    subdividedBipartitePoly a b =
      Polynomial.X ^ 5 - Polynomial.C ((a * b + 1 : ℕ) : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (3 * (a * b : ℝ) + 1 - 2 * (a : ℝ) - 2 * (b : ℝ)) * Polynomial.X -
        Polynomial.C (2 * (a * b : ℝ) + 2 - 2 * (a : ℝ) - 2 * (b : ℝ)) := by
  rfl

/-- Symmetry of `subdividedBipartitePoly` in the part sizes `a` and `b`. -/
theorem subdividedBipartitePoly_comm (a b : ℕ) :
    subdividedBipartitePoly a b = subdividedBipartitePoly b a := by
  rw [subdividedBipartitePoly_def, subdividedBipartitePoly_def]
  push_cast
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one]
  ring

/-- Pointwise evaluation formula for `SimpleGraph.subdividedBipartitePoly`. -/
@[simp, grind =]
theorem eval_subdividedBipartitePoly (a b : ℕ) (x : ℝ) :
    (subdividedBipartitePoly a b).eval x =
      x ^ 5 - ((a * b + 1 : ℕ) : ℝ) * x ^ 3 +
        (3 * (a * b : ℝ) + 1 - 2 * (a : ℝ) - 2 * (b : ℝ)) * x -
        (2 * (a * b : ℝ) + 2 - 2 * (a : ℝ) - 2 * (b : ℝ)) := by
  simp [subdividedBipartitePoly_def]

/-- Exact polynomial factorization of `subdividedBipartitePoly 2 b` into `(X ^ 2 + X - 1)` and the
cubic factor `X ^ 3 - X ^ 2 - (2 b - 1) X + (2 b - 2)`. -/
theorem subdividedBipartitePoly_two_left (b : ℕ) :
    subdividedBipartitePoly 2 b =
      (Polynomial.X ^ 2 + Polynomial.X - 1) *
        (Polynomial.X ^ 3 - Polynomial.X ^ 2 -
          Polynomial.C (2 * (b : ℝ) - 1) * Polynomial.X +
          Polynomial.C (2 * (b : ℝ) - 2)) := by
  rw [subdividedBipartitePoly_def]
  push_cast
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one]
  ring

/-- Symmetrized factorization of `subdividedBipartitePoly a 2`. -/
theorem subdividedBipartitePoly_two_right (a : ℕ) :
    subdividedBipartitePoly a 2 =
      (Polynomial.X ^ 2 + Polynomial.X - 1) *
        (Polynomial.X ^ 3 - Polynomial.X ^ 2 -
          Polynomial.C (2 * (a : ℝ) - 1) * Polynomial.X +
          Polynomial.C (2 * (a : ℝ) - 2)) := by
  rw [subdividedBipartitePoly_comm, subdividedBipartitePoly_two_left]

/-- Symmetry of the adjacency spectral radius of $SK_{a, b}$ in `a` and `b`. -/
theorem adjSpectralRadius_subdividedCompleteBipartite_comm (a b : ℕ) :
    (subdividedCompleteBipartite a b).adjSpectralRadius =
      (subdividedCompleteBipartite b a).adjSpectralRadius :=
  (subdividedCompleteBipartiteSymmIso a b).adjSpectralRadius_eq

/-- The subdivided complete bipartite graph $SK_{2, 2} \simeq C_5$ is `2`-regular and therefore has
adjacency spectral radius `2`. -/
theorem adjSpectralRadius_subdividedCompleteBipartite_two_two :
    (subdividedCompleteBipartite 2 2).adjSpectralRadius = 2 := by
  let G := subdividedCompleteBipartite 2 2
  have hnn : ∀ u v : SubdividedBipartiteVert 2 2, 0 ≤ G.adjMatrix ℝ u v := fun u v ↦ by
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  have heig : G.adjMatrix ℝ *ᵥ (1 : SubdividedBipartiteVert 2 2 → ℝ) =
      (2 : ℝ) • (1 : SubdividedBipartiteVert 2 2 → ℝ) := by
    ext v
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, adjMatrix_apply,
      ← Finset.sum_filter, Pi.smul_apply, smul_eq_mul]
    have hfilt : (Finset.univ.filter fun w ↦ G.Adj v w) = G.neighborFinset v := by
      ext w; simp [mem_neighborFinset]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree]
    rcases v with i | (j | ⟨⟩)
    · simp [G, subdividedCompleteBipartite_degree_inl (by decide : 1 ≤ 2) i]
    · simp [G, subdividedCompleteBipartite_degree_inr_inl (by decide : 1 ≤ 2) j]
    · simp [G, subdividedCompleteBipartite_degree_subdiv (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) heig

/-- Every $SK_{a, b}$ with `2 ≤ a` and `2 ≤ b` contains $SK_{2, 2} \simeq C_5$ as an induced
subgraph and therefore has adjacency spectral radius at least `2`. -/
theorem two_le_adjSpectralRadius_subdividedCompleteBipartite {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    2 ≤ (subdividedCompleteBipartite a b).adjSpectralRadius := by
  let e := subdividedCompleteBipartiteTwoTwoEmbedding ha hb
  rw [← adjSpectralRadius_subdividedCompleteBipartite_two_two]
  exact e.toHom.adjSpectralRadius_le_of_injective e.injective

private lemma adjMatrix_mulVec_apply_sum_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) (u : V) :
    (G.adjMatrix ℝ *ᵥ v) u = ∑ w ∈ G.neighborFinset u, v w := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext w; simp [mem_neighborFinset]) fun _ _ ↦ rfl

/-- For all `1 ≤ a` and `1 ≤ b`, the adjacency spectral radius of $SK_{a, b}$ is a root of the
five-part equitable quotient polynomial `subdividedBipartitePoly a b`. -/
theorem eval_subdividedBipartitePoly_adjSpectralRadius_of_one_le {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    (subdividedBipartitePoly a b).eval (subdividedCompleteBipartite a b).adjSpectralRadius = 0 := by
  let G := subdividedCompleteBipartite a b
  set ρ : ℝ := G.adjSpectralRadius
  obtain ⟨v, hv_pos, -, hv_eig⟩ :=
    (subdividedCompleteBipartite_connected ha hb).exists_pos_unit_eigenvector_adjSpectralRadius
  have hrow : ∀ u : SubdividedBipartiteVert a b, ∑ w ∈ G.neighborFinset u, v w = ρ * v u := by
    intro u
    have hu := congrFun hv_eig u
    rwa [adjMatrix_mulVec_apply_sum_neighborFinset, Pi.smul_apply, smul_eq_mul] at hu
  let a₀ : Fin a := ⟨0, ha⟩
  let b₀ : Fin b := ⟨0, hb⟩
  let A₁ : Finset (Fin a) := Finset.univ.erase a₀
  let B₁ : Finset (Fin b) := Finset.univ.erase b₀
  let sA0 : ℝ := v (.inl a₀)
  let sA1 : ℝ := ∑ i ∈ A₁, v (.inl i)
  let sB0 : ℝ := v (.inr (.inl b₀))
  let sB1 : ℝ := ∑ j ∈ B₁, v (.inr (.inl j))
  let sS : ℝ := v (.inr (.inr ()))
  have hsumB : ∑ j : Fin b, v (.inr (.inl j)) = sB0 + sB1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
  have hsumA : ∑ i : Fin a, v (.inl i) = sA0 + sA1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  have hE1 : ρ * sA0 = sB1 + sS := by
    have h := hrow (.inl a₀)
    rw [neighborFinset_subdividedCompleteBipartite_inl_zero hb rfl,
      Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h' ↦ by simpa using h')] at h
    exact h.symm.trans (add_comm _ _)
  have hE2 : ρ * sA1 = ((a : ℝ) - 1) * (sB0 + sB1) := by
    have hcardA1 : (A₁.card : ℝ) = (a : ℝ) - 1 := by
      simp only [A₁, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      rw [Nat.cast_sub ha, Nat.cast_one]
    calc
      ρ * sA1 = ∑ i ∈ A₁, ρ * v (.inl i) := by rw [Finset.mul_sum]
      _ = ∑ i ∈ A₁, ∑ w ∈ G.neighborFinset (.inl i), v w :=
            Finset.sum_congr rfl fun i _ ↦ (hrow (.inl i)).symm
      _ = ∑ _i ∈ A₁, (sB0 + sB1) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi0 : i.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
            rw [neighborFinset_subdividedCompleteBipartite_inl_ne_zero hi0,
              Finset.sum_image (fun _ _ _ _ h' ↦ by simpa using h')]
            exact hsumB
      _ = ((a : ℝ) - 1) * (sB0 + sB1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardA1]
  have hrowSymm : ∀ u : SubdividedBipartiteVert b a,
      ∑ w ∈ (subdividedCompleteBipartite b a).neighborFinset u,
        v ((subdividedCompleteBipartiteSymmIso a b).symm w) =
        ρ * v ((subdividedCompleteBipartiteSymmIso a b).symm u) := by
    intro u
    let e := (subdividedCompleteBipartiteSymmIso a b).symm
    have h := hrow (e u)
    rw [← h]
    refine Finset.sum_nbij' (fun w ↦ e w) (fun w ↦ e.symm w) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact e.map_adj_iff.mpr hw
    · intro w hw
      rw [mem_neighborFinset] at hw ⊢
      simpa using e.symm.map_adj_iff.mpr hw
    · intro w _; exact e.symm_apply_apply w
    · intro w _; exact e.apply_symm_apply w
    · intro w _; rfl
  have hE3 : ρ * sB0 = sA1 + sS := by
    have h := hrowSymm (.inl b₀)
    rw [neighborFinset_subdividedCompleteBipartite_inl_zero ha rfl,
      Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h' ↦ by simpa using h')] at h
    simpa [sB0, sA1, sS, A₁, a₀, b₀, add_comm] using h.symm
  have hE4 : ρ * sB1 = ((b : ℝ) - 1) * (sA0 + sA1) := by
    have hcardB1 : (B₁.card : ℝ) = (b : ℝ) - 1 := by
      simp only [B₁, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      rw [Nat.cast_sub hb, Nat.cast_one]
    calc
      ρ * sB1 = ∑ j ∈ B₁, ρ * v (.inr (.inl j)) := by rw [Finset.mul_sum]
      _ = ∑ j ∈ B₁, ∑ w ∈ (subdividedCompleteBipartite b a).neighborFinset (.inl j),
            v ((subdividedCompleteBipartiteSymmIso a b).symm w) :=
            Finset.sum_congr rfl fun j _ ↦ (hrowSymm (.inl j)).symm
      _ = ∑ _j ∈ B₁, (sA0 + sA1) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj0 : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
            rw [neighborFinset_subdividedCompleteBipartite_inl_ne_zero hj0,
              Finset.sum_image (fun _ _ _ _ h' ↦ by simpa using h')]
            exact hsumA
      _ = ((b : ℝ) - 1) * (sA0 + sA1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardB1]
  have hE5 : ρ * sS = sA0 + sB0 := by
    have h := hrow (.inr (.inr ()))
    rw [neighborFinset_subdividedCompleteBipartite_subdiv ha hb,
      Finset.sum_pair (by simp)] at h
    exact h.symm
  have hLA : (ρ ^ 2 + ((a : ℝ) - 1) * ρ - ((a : ℝ) - 1)) * sA0 -
      (ρ ^ 3 - (a : ℝ) * ρ + (a : ℝ) - 1) * sS = 0 := by
    linear_combination -hE2 - ρ * hE3 + ((a : ℝ) - 1) * hE1 - (ρ ^ 2 - (a : ℝ) + 1) * hE5
  have hLB : (ρ ^ 2 + ((b : ℝ) - 1) * ρ - ((b : ℝ) - 1)) * sA0 -
      (((b : ℝ) - 1) * ρ ^ 2 + ρ - ((b : ℝ) - 1)) * sS = 0 := by
    linear_combination hE4 + ρ * hE1 - ((b : ℝ) - 1) * hE3 - ((b : ℝ) - 1) * ρ * hE5
  have hmul : (subdividedBipartitePoly a b).eval ρ * sS = 0 := by
    rw [eval_subdividedBipartitePoly]
    push_cast
    linear_combination
      (ρ ^ 2 + ((a : ℝ) - 1) * ρ - ((a : ℝ) - 1)) * hLB -
        (ρ ^ 2 + ((b : ℝ) - 1) * ρ - ((b : ℝ) - 1)) * hLA
  exact (mul_eq_zero.mp hmul).resolve_right (hv_pos (.inr (.inr ()))).ne'

/-- For `2 ≤ a` and `2 ≤ b`, the adjacency spectral radius of $SK_{a, b}$ is a root of
`subdividedBipartitePoly a b`. -/
theorem eval_subdividedBipartitePoly_adjSpectralRadius {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (subdividedBipartitePoly a b).eval (subdividedCompleteBipartite a b).adjSpectralRadius = 0 :=
  eval_subdividedBipartitePoly_adjSpectralRadius_of_one_le (by omega) (by omega)

private lemma eval_subdividedBipartitePoly_neg_of_sq_le_sub_two {a b : ℕ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) {x : ℝ} (hx : 2 ≤ x) (hsq : x ^ 2 ≤ (a * b : ℝ) - 2) :
    (subdividedBipartitePoly a b).eval x < 0 := by
  have ha' : (2 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha
  have hb' : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr hb
  have hid : (subdividedBipartitePoly a b).eval x =
      -((a * b : ℝ) - 2 - x ^ 2) * x * (x ^ 2 - 3) -
        (2 * (a : ℝ) + 2 * (b : ℝ) - 7) * x -
        2 * ((a : ℝ) - 1) * ((b : ℝ) - 1) := by
    rw [eval_subdividedBipartitePoly]
    push_cast
    ring
  have h1 : 0 ≤ ((a * b : ℝ) - 2 - x ^ 2) * x * (x ^ 2 - 3) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  rw [hid]
  nlinarith

/-- Unconditional lower bound for all `2 ≤ a` and `2 ≤ b`: the adjacency spectral radius of
$SK_{a, b}$ strictly exceeds `√(a * b - 2)`. -/
theorem sqrt_sub_two_lt_adjSpectralRadius_subdividedCompleteBipartite {a b : ℕ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) :
    Real.sqrt ((a * b : ℝ) - 2) < (subdividedCompleteBipartite a b).adjSpectralRadius := by
  set ρ : ℝ := (subdividedCompleteBipartite a b).adjSpectralRadius
  have hρ2 : 2 ≤ ρ := two_le_adjSpectralRadius_subdividedCompleteBipartite ha hb
  have hab4 : (4 : ℝ) ≤ (a * b : ℝ) := by
    have ha' : (2 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha
    have hb' : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr hb
    nlinarith
  by_contra! hle
  have hsq : ρ ^ 2 ≤ (a * b : ℝ) - 2 := by
    have hsq_sqrt : (Real.sqrt ((a * b : ℝ) - 2)) ^ 2 = (a * b : ℝ) - 2 :=
      Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg ((a * b : ℝ) - 2)]
  exact (eval_subdividedBipartitePoly_neg_of_sq_le_sub_two ha hb hρ2 hsq).ne
    (eval_subdividedBipartitePoly_adjSpectralRadius ha hb)

/-- For `2 ≤ a` and `2 ≤ b`, `subdividedBipartitePoly a b` is strictly increasing on the half-line
`[max 2 √(a * b - 2), ∞)`. -/
theorem strictMonoOn_eval_subdividedBipartitePoly {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    StrictMonoOn (fun x : ℝ ↦ (subdividedBipartitePoly a b).eval x)
      (Set.Ici (max 2 (Real.sqrt ((a * b : ℝ) - 2)))) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici, max_le_iff] at hx hy
  rcases hx with ⟨hx2, hxsqrt⟩
  have ha' : (2 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha
  have hb' : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr hb
  have hxsq_sub2 : (a * b : ℝ) - 2 ≤ x ^ 2 := by
    have h0 : 0 ≤ (a * b : ℝ) - 2 := by nlinarith
    have hsq := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg ((a * b : ℝ) - 2)]
  set d : ℝ := y - x
  have hd : 0 < d := sub_pos.mpr hxy
  have hy_eq : y = x + d := (add_sub_cancel x y).symm
  let m : ℝ := (a * b : ℝ) + 1
  let c1 : ℝ := 3 * (a * b : ℝ) + 1 - 2 * (a : ℝ) - 2 * (b : ℝ)
  have htaylor : (subdividedBipartitePoly a b).eval (x + d) -
      (subdividedBipartitePoly a b).eval x =
      d * (5 * x ^ 4 - 3 * m * x ^ 2 + c1) +
        d ^ 2 * x * (10 * x ^ 2 - 3 * m) +
        d ^ 3 * (10 * x ^ 2 - m) +
        5 * d ^ 4 * x + d ^ 5 := by
    simp only [eval_subdividedBipartitePoly, m, c1]
    push_cast
    ring
  have hc_d1 : 0 < 5 * x ^ 4 - 3 * m * x ^ 2 + c1 := by
    by_cases hab : a = 2 ∧ b = 2
    · rcases hab with ⟨rfl, rfl⟩
      simp only [m, c1]
      have hx2_sq : 4 ≤ x ^ 2 := by nlinarith
      norm_num
      nlinarith [sq_nonneg (x ^ 2 - 4)]
    · have hab6 : 6 ≤ a * b := by
        by_cases ha2 : a = 2
        · subst ha2; omega
        · have : 3 ≤ a := by omega
          nlinarith
      have hab6' : (6 : ℝ) ≤ (a * b : ℝ) := by exact_mod_cast hab6
      have hlin : -2 * (a : ℝ) - 2 * (b : ℝ) ≥ -(a * b : ℝ) - 4 := by
        nlinarith [(sub_nonneg.mpr ha'), (sub_nonneg.mpr hb')]
      have ht : 0 ≤ x ^ 2 - ((a * b : ℝ) - 2) := sub_nonneg.mpr hxsq_sub2
      set t : ℝ := x ^ 2 - ((a * b : ℝ) - 2)
      have hx2_eq : x ^ 2 = (a * b : ℝ) - 2 + t := by ring
      have hexp : 5 * x ^ 4 - 3 * m * x ^ 2 + c1 =
          (2 * (a * b : ℝ) ^ 2 - 14 * (a * b : ℝ) + 27 - 2 * (a : ℝ) - 2 * (b : ℝ)) +
            (7 * (a * b : ℝ) - 23) * t + 5 * t ^ 2 := by
        calc
          5 * x ^ 4 - 3 * m * x ^ 2 + c1
              = 5 * (x ^ 2) ^ 2 - 3 * m * x ^ 2 + c1 := by ring
          _ = 5 * ((a * b : ℝ) - 2 + t) ^ 2 - 3 * m * ((a * b : ℝ) - 2 + t) + c1 := by
                rw [hx2_eq]
          _ = (2 * (a * b : ℝ) ^ 2 - 14 * (a * b : ℝ) + 27 - 2 * (a : ℝ) - 2 * (b : ℝ)) +
                (7 * (a * b : ℝ) - 23) * t + 5 * t ^ 2 := by
                simp only [m, c1]; ring
      rw [hexp]
      nlinarith
  have hc_d2 : 0 ≤ 10 * x ^ 2 - 3 * m := by
    simp only [m]
    nlinarith
  have hc_d3 : 0 ≤ 10 * x ^ 2 - m := by
    simp only [m]
    nlinarith
  have hpos_diff : 0 < (subdividedBipartitePoly a b).eval (x + d) -
      (subdividedBipartitePoly a b).eval x := by
    rw [htaylor]
    have t1 : 0 < d * (5 * x ^ 4 - 3 * m * x ^ 2 + c1) := mul_pos hd hc_d1
    have t2 : 0 ≤ d ^ 2 * x * (10 * x ^ 2 - 3 * m) :=
      mul_nonneg (mul_nonneg (sq_nonneg d) (by linarith)) hc_d2
    have t3 : 0 ≤ d ^ 3 * (10 * x ^ 2 - m) := mul_nonneg (pow_nonneg hd.le 3) hc_d3
    have t4 : 0 ≤ 5 * d ^ 4 * x := by positivity
    have t5 : 0 ≤ d ^ 5 := pow_nonneg hd.le 5
    linarith
  rw [hy_eq]
  linarith

/-- For `2 ≤ a` and `2 ≤ b`, `subdividedBipartitePoly a b` is strictly positive everywhere above
`(subdividedCompleteBipartite a b).adjSpectralRadius`. -/
theorem eval_subdividedBipartitePoly_pos_of_gt {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {x : ℝ}
    (hx : (subdividedCompleteBipartite a b).adjSpectralRadius < x) :
    0 < (subdividedBipartitePoly a b).eval x := by
  set ρ : ℝ := (subdividedCompleteBipartite a b).adjSpectralRadius
  have hρ_mem : ρ ∈ Set.Ici (max 2 (Real.sqrt ((a * b : ℝ) - 2))) :=
    Set.mem_Ici.mpr (max_le (two_le_adjSpectralRadius_subdividedCompleteBipartite ha hb)
      (sqrt_sub_two_lt_adjSpectralRadius_subdividedCompleteBipartite ha hb).le)
  have hx_mem : x ∈ Set.Ici (max 2 (Real.sqrt ((a * b : ℝ) - 2))) :=
    Set.mem_Ici.mpr ((Set.mem_Ici.mp hρ_mem).trans hx.le)
  rw [← eval_subdividedBipartitePoly_adjSpectralRadius ha hb]
  exact strictMonoOn_eval_subdividedBipartitePoly ha hb hρ_mem hx_mem hx

/-- Exact order-sign equivalence above `max 2 √(a * b - 2)`: for `2 ≤ a`, `2 ≤ b`, and
`max 2 √(a * b - 2) ≤ x`, we have `ρ(SK_{a, b}) < x` if and only if
`0 < (subdividedBipartitePoly a b).eval x`. -/
theorem adjSpectralRadius_subdividedCompleteBipartite_lt_iff_eval_pos {a b : ℕ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) {x : ℝ} (hx : max 2 (Real.sqrt ((a * b : ℝ) - 2)) ≤ x) :
    (subdividedCompleteBipartite a b).adjSpectralRadius < x ↔
      0 < (subdividedBipartitePoly a b).eval x := by
  set ρ : ℝ := (subdividedCompleteBipartite a b).adjSpectralRadius
  have hρ_mem : ρ ∈ Set.Ici (max 2 (Real.sqrt ((a * b : ℝ) - 2))) :=
    Set.mem_Ici.mpr (max_le (two_le_adjSpectralRadius_subdividedCompleteBipartite ha hb)
      (sqrt_sub_two_lt_adjSpectralRadius_subdividedCompleteBipartite ha hb).le)
  rw [← eval_subdividedBipartitePoly_adjSpectralRadius ha hb]
  exact ((strictMonoOn_eval_subdividedBipartitePoly ha hb).lt_iff_lt hρ_mem hx).symm

/-- Exact order-sign equivalence above `max 2 √(a * b - 2)`: for `2 ≤ a`, `2 ≤ b`, and
`max 2 √(a * b - 2) ≤ x`, we have `x < ρ(SK_{a, b})` if and only if
`(subdividedBipartitePoly a b).eval x < 0`. -/
theorem lt_adjSpectralRadius_subdividedCompleteBipartite_iff_eval_neg {a b : ℕ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) {x : ℝ} (hx : max 2 (Real.sqrt ((a * b : ℝ) - 2)) ≤ x) :
    x < (subdividedCompleteBipartite a b).adjSpectralRadius ↔
      (subdividedBipartitePoly a b).eval x < 0 := by
  set ρ : ℝ := (subdividedCompleteBipartite a b).adjSpectralRadius
  have hρ_mem : ρ ∈ Set.Ici (max 2 (Real.sqrt ((a * b : ℝ) - 2))) :=
    Set.mem_Ici.mpr (max_le (two_le_adjSpectralRadius_subdividedCompleteBipartite ha hb)
      (sqrt_sub_two_lt_adjSpectralRadius_subdividedCompleteBipartite ha hb).le)
  rw [← eval_subdividedBipartitePoly_adjSpectralRadius ha hb]
  exact ((strictMonoOn_eval_subdividedBipartitePoly ha hb).lt_iff_lt hx hρ_mem).symm

private lemma eval_subdividedBipartitePoly_sqrt_sub_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (subdividedBipartitePoly a b).eval (Real.sqrt ((a * b : ℝ) - 1)) =
      (((a : ℝ) - 2) * ((b : ℝ) - 2) - 1) * Real.sqrt ((a * b : ℝ) - 1) -
        2 * ((a : ℝ) - 1) * ((b : ℝ) - 1) := by
  set s : ℝ := Real.sqrt ((a * b : ℝ) - 1)
  have ha' : (2 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha
  have hb' : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr hb
  have hs2 : s ^ 2 = (a * b : ℝ) - 1 := Real.sq_sqrt (by nlinarith)
  calc
    (subdividedBipartitePoly a b).eval s
        = (s ^ 2) ^ 2 * s - ((a * b : ℝ) + 1) * (s ^ 2) * s +
            (3 * (a * b : ℝ) + 1 - 2 * (a : ℝ) - 2 * (b : ℝ)) * s -
            (2 * (a * b : ℝ) + 2 - 2 * (a : ℝ) - 2 * (b : ℝ)) := by
          rw [eval_subdividedBipartitePoly]; push_cast; ring
    _ = (((a : ℝ) - 2) * ((b : ℝ) - 2) - 1) * s - 2 * ((a : ℝ) - 1) * ((b : ℝ) - 1) := by
          rw [hs2]; ring

/-- For all `2 ≤ a` and `2 ≤ b`, `√(a * b - 1) < ρ(SK_{a, b})` holds if and only if
`(subdividedBipartitePoly a b).eval √(a * b - 1) < 0`. -/
theorem sqrt_sub_one_lt_adjSpectralRadius_subdividedCompleteBipartite_iff {a b : ℕ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) :
    Real.sqrt ((a * b : ℝ) - 1) < (subdividedCompleteBipartite a b).adjSpectralRadius ↔
      (subdividedBipartitePoly a b).eval (Real.sqrt ((a * b : ℝ) - 1)) < 0 := by
  have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  by_cases hab : a = 2 ∧ b = 2
  · rcases hab with ⟨rfl, rfl⟩
    rw [adjSpectralRadius_subdividedCompleteBipartite_two_two,
      eval_subdividedBipartitePoly_sqrt_sub_one (by decide) (by decide)]
    have hlt : Real.sqrt ((2 * 2 : ℝ) - 1) < 2 := by
      rw [hsqrt4]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact iff_of_true hlt (by norm_num; linarith)
  · have hab6 : 6 ≤ a * b := by
      by_cases ha2 : a = 2
      · subst ha2; omega
      · have : 3 ≤ a := by omega
        nlinarith
    have hab6' : (6 : ℝ) ≤ (a * b : ℝ) := by exact_mod_cast hab6
    have hx_ge : max 2 (Real.sqrt ((a * b : ℝ) - 2)) ≤ Real.sqrt ((a * b : ℝ) - 1) := by
      refine max_le ?_ (Real.sqrt_le_sqrt (by linarith))
      rw [hsqrt4]
      exact Real.sqrt_le_sqrt (by linarith)
    exact lt_adjSpectralRadius_subdividedCompleteBipartite_iff_eval_neg ha hb hx_ge

/-- Whenever `2 ≤ a`, `2 ≤ b`, and `(a - 2) * (b - 2) ≤ 4` (in particular whenever `a = 2` or
`b = 2`), the adjacency spectral radius of $SK_{a, b}$ strictly exceeds `√(a * b - 1)`. -/
theorem sqrt_sub_one_lt_adjSpectralRadius_subdividedCompleteBipartite {a b : ℕ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) (hab : (a - 2) * (b - 2) ≤ 4) :
    Real.sqrt ((a * b : ℝ) - 1) < (subdividedCompleteBipartite a b).adjSpectralRadius := by
  rw [sqrt_sub_one_lt_adjSpectralRadius_subdividedCompleteBipartite_iff ha hb,
    eval_subdividedBipartitePoly_sqrt_sub_one ha hb]
  set x : ℝ := (a : ℝ) - 2
  set y : ℝ := (b : ℝ) - 2
  have hx0 : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast ha)
  have hy0 : 0 ≤ y := sub_nonneg.mpr (by exact_mod_cast hb)
  have hxy_le : x * y ≤ 4 := by
    have hcast : (((a - 2) * (b - 2) : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hab
    simpa [x, y, Nat.cast_sub ha, Nat.cast_sub hb] using hcast
  set s : ℝ := Real.sqrt ((a * b : ℝ) - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs2 : s ^ 2 = (x + 2) * (y + 2) - 1 := by
    have h := Real.sq_sqrt (show 0 ≤ (a * b : ℝ) - 1 by nlinarith)
    calc
      s ^ 2 = (a * b : ℝ) - 1 := h
      _ = (x + 2) * (y + 2) - 1 := by dsimp [x, y]; ring
  by_cases hxy1 : x * y ≤ 1
  · have hnonpos : (x * y - 1) * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le
    have hrhs_pos : 0 < 2 * ((a : ℝ) - 1) * ((b : ℝ) - 1) := by nlinarith
    linarith
  · push Not at hxy1
    have hnat_gt1 : 1 < (a - 2) * (b - 2) := by
      by_contra! hle1
      have hcast : (((a - 2) * (b - 2) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hle1
      have hxy_le1 : x * y ≤ 1 := by
        simpa [x, y, Nat.cast_sub ha, Nat.cast_sub hb] using hcast
      linarith
    have hxy2 : 2 ≤ x * y := by
      have hnat_ge2 : 2 ≤ (a - 2) * (b - 2) := by omega
      have hcast : (2 : ℝ) ≤ (((a - 2) * (b - 2) : ℕ) : ℝ) := by exact_mod_cast hnat_ge2
      simpa [x, y, Nat.cast_sub ha, Nat.cast_sub hb] using hcast
    have ha3 : 3 ≤ a := by
      by_contra! hlt
      have ha2 : a = 2 := by omega
      subst ha2
      simp [x] at hxy1
      linarith
    have hb3 : 3 ≤ b := by
      by_contra! hlt
      have hb2 : b = 2 := by omega
      subst hb2
      simp [y] at hxy1
      linarith
    have hx_ge1 : 1 ≤ x := by
      have ha3' : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
      dsimp [x]; linarith
    have hy_ge1 : 1 ≤ y := by
      have hb3' : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
      dsimp [y]; linarith
    have hsum_ge3 : 3 ≤ x + y := by
      by_cases hx2 : 2 ≤ x
      · linarith
      · have hx_eq1 : a = 3 := by
          have ha4 : a < 4 := by
            by_contra! hge4
            have hge4' : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hge4
            exact hx2 (by dsimp [x]; linarith)
          omega
        subst hx_eq1
        have hy_gt1 : 1 < y := by dsimp [x] at hxy1; linarith
        have hb4 : 4 ≤ b := by
          by_contra! hlt4
          have hle3 : (b : ℝ) ≤ 3 := by exact_mod_cast (by omega : b ≤ 3)
          dsimp [y] at hy_gt1
          linarith
        have hb4' : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb4
        dsimp [x, y]; norm_num; linarith
    have hsq_lt : ((x * y - 1) * s) ^ 2 < (2 * ((a : ℝ) - 1) * ((b : ℝ) - 1)) ^ 2 := by
      have ha1 : (a : ℝ) - 1 = x + 1 := by dsimp [x]; ring
      have hb1 : (b : ℝ) - 1 = y + 1 := by dsimp [y]; ring
      have hkm1_sq : (x * y - 1) ^ 2 ≤ 9 := by nlinarith
      calc
        ((x * y - 1) * s) ^ 2 = (x * y - 1) ^ 2 * ((x + 2) * (y + 2) - 1) := by
          rw [mul_pow, hs2]
        _ ≤ 9 * (4 + 2 * (x + y) + 3) := by nlinarith
        _ < 4 * ((x + y) + 3) ^ 2 := by nlinarith
        _ ≤ (2 * (x + 1) * (y + 1)) ^ 2 := by
          have : (x + 1) * (y + 1) = x * y + (x + y) + 1 := by ring
          nlinarith
        _ = (2 * ((a : ℝ) - 1) * ((b : ℝ) - 1)) ^ 2 := by rw [ha1, hb1]
    have hrhs_nn : 0 ≤ 2 * ((a : ℝ) - 1) * ((b : ℝ) - 1) := by nlinarith
    have hlt : (x * y - 1) * s < 2 * ((a : ℝ) - 1) * ((b : ℝ) - 1) := by nlinarith
    linarith

/-- For every `2 ≤ b`, the subdivided complete bipartite graph $SK_{2, b}$ (which has `2 * b + 1`
edges and odd girth `5`) satisfies
`√(2 * b - 1) < (subdividedCompleteBipartite 2 b).adjSpectralRadius`. -/
theorem sqrt_sub_one_lt_adjSpectralRadius_subdividedCompleteBipartite_two {b : ℕ} (hb : 2 ≤ b) :
    Real.sqrt (2 * (b : ℝ) - 1) < (subdividedCompleteBipartite 2 b).adjSpectralRadius := by
  simpa using sqrt_sub_one_lt_adjSpectralRadius_subdividedCompleteBipartite
    (le_refl 2) hb (by simp)

/-- Sharpness witness showing that the condition `(a - 2) * (b - 2) ≤ 4` cannot be omitted in
`sqrt_sub_one_lt_adjSpectralRadius_subdividedCompleteBipartite`: for `a = b = 5`,
`(subdividedCompleteBipartite 5 5).adjSpectralRadius < √(5 * 5 - 1)`. -/
theorem adjSpectralRadius_subdividedCompleteBipartite_five_lt_sqrt :
    (subdividedCompleteBipartite 5 5).adjSpectralRadius < Real.sqrt ((5 * 5 : ℝ) - 1) := by
  have hx_ge : max 2 (Real.sqrt ((5 * 5 : ℝ) - 2)) ≤ Real.sqrt ((5 * 5 : ℝ) - 1) := by
    refine max_le ?_ (Real.sqrt_le_sqrt (by norm_num))
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [adjSpectralRadius_subdividedCompleteBipartite_lt_iff_eval_pos (by decide) (by decide) hx_ge]
  have heval :=
    eval_subdividedBipartitePoly_sqrt_sub_one (a := 5) (b := 5) (by decide) (by decide)
  norm_num at heval ⊢
  rw [heval, show (32 : ℝ) = Real.sqrt 1024 by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show (8 : ℝ) * Real.sqrt 24 = Real.sqrt 1536 by
      rw [show (1536 : ℝ) = 8 ^ 2 * 24 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end SimpleGraph
