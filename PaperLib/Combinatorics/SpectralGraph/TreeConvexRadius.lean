/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjRadius
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SpectralGraph.CollatzSinogowitz
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Path Minimality and Monotonicity for the Convex Adjacency Spectral Radius on Trees

This module proves the theorem of Nikiforov, Pastén, Rojo, and Soto (2017) characterizing the path
graph `SimpleGraph.pathGraph n` as the unique minimizer of the convex adjacency spectral radius
`SimpleGraph.convexAdjSpectralRadius` (the spectral radius of $A_\alpha(G) = \alpha D(G) +
(1 - \alpha) A(G)$) among all `n`-vertex finite trees for every parameter $\alpha \in [0, 1]$,
together with path monotonicity in the order `n` and a strict separation witness on `Fin 4`.

The proof decomposes the quadratic form $w^\top A_\alpha(G) w$ as a sum over edges, constructs a
strictly positive palindromic unimodal Perron eigenvector of `pathGraph n` for $n \ge 3$ and
$\alpha \in [0, 1)$, and compares Rayleigh quotients via an alternating leaf-peeling ordering
`SimpleGraph.IsAlternatingLeafPeelingOrder`. Every result is proved under standard Lean axioms.

## Main declarations

- **Quadratic form edge decomposition (`SimpleGraph`)**:
  `SimpleGraph.dotProduct_convexAdjMatrix_mulVec`.
- **Path minimality and uniqueness among trees (`SimpleGraph`)**:
  `SimpleGraph.IsTree.convexAdjSpectralRadius_pathGraph_le`,
  `SimpleGraph.IsTree.convexAdjSpectralRadius_eq_pathGraph_iff_nonempty_iso`.
- **Path monotonicity and separation witness (`SimpleGraph`)**:
  `SimpleGraph.convexAdjSpectralRadius_pathGraph_mono`,
  `SimpleGraph.exists_isTree_convexAdjSpectralRadius_pathGraph_lt`.

## References

* Yen-Jen Cheng, Louis Kao, Chih-Wen Weng, *Sharp bounds of the $A_\alpha$-spectral radii of
  mixed trees*, arXiv:2112.01721 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Quadratic Form Edge Decomposition -/

section QuadraticForm

private def edgeQuad (α a b : ℝ) : ℝ :=
  α * (a ^ 2 + b ^ 2) + 2 * (1 - α) * (a * b)

private lemma edgeQuad_symm (α a b : ℝ) : edgeQuad α a b = edgeQuad α b a := by
  unfold edgeQuad; ring

private lemma edgeQuad_sub (α a b₁ b₂ : ℝ) :
    edgeQuad α a b₂ - edgeQuad α a b₁ = (b₂ - b₁) * (α * (b₂ + b₁) + 2 * (1 - α) * a) := by
  unfold edgeQuad; ring

private lemma edgeQuad_mono {α a b₁ b₂ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) : edgeQuad α a b₁ ≤ edgeQuad α a b₂ := by
  have hsub := edgeQuad_sub α a b₁ b₂
  have h2 : 0 ≤ α * (b₂ + b₁) + 2 * (1 - α) * a := by nlinarith
  nlinarith

private lemma eq_of_edgeQuad_eq {α a b₁ b₂ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ha : 0 < a) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (heq : edgeQuad α a b₁ = edgeQuad α a b₂) :
    b₁ = b₂ := by
  have hprod : (b₂ - b₁) * (α * (b₂ + b₁) + 2 * (1 - α) * a) = 0 := by
    linarith [edgeQuad_sub α a b₁ b₂]
  have hpos : 0 < α * (b₂ + b₁) + 2 * (1 - α) * a := by nlinarith
  rcases mul_eq_zero.mp hprod with h | h <;> linarith

private lemma sum_neighborFinset_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (f : V → ℝ) :
    ∑ v ∈ G.neighborFinset u, f v = ∑ v : V, if G.Adj u v then f v else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp [mem_neighborFinset]) fun _ _ ↦ rfl

private lemma sum_sum_neighborFinset_right {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, f v = ∑ v : V, (G.degree v : ℝ) * f v := by
  simp_rw [sum_neighborFinset_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcomm : (∑ u : V, if G.Adj u v then f v else 0) =
      ∑ u : V, if G.Adj v u then f v else 0 :=
    Finset.sum_congr rfl fun u _ ↦ by simp [G.adj_comm]
  rw [hcomm, ← sum_neighborFinset_eq_sum_ite, Finset.sum_const, nsmul_eq_mul,
    card_neighborFinset_eq_degree]

/-- Edgewise quadratic form identity for Nikiforov's convex adjacency matrix
`G.convexAdjMatrix α`: `w ⬝ᵥ (G.convexAdjMatrix α *ᵥ w)` equals half the sum over ordered
adjacent pairs `(u, v)` of `α * (w u ^ 2 + w v ^ 2) + 2 * (1 - α) * (w u * w v)`. -/
theorem dotProduct_convexAdjMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (w : V → ℝ) :
    w ⬝ᵥ (G.convexAdjMatrix α *ᵥ w) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u,
        (α * (w u ^ 2 + w v ^ 2) + 2 * (1 - α) * (w u * w v)) := by
  have hdeg : ∀ u : V,
      ∑ _v ∈ G.neighborFinset u, w u ^ 2 = (G.degree u : ℝ) * w u ^ 2 := fun u ↦ by
    rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
  have hlhs :
      w ⬝ᵥ (G.convexAdjMatrix α *ᵥ w) =
        α * (∑ u : V, (G.degree u : ℝ) * w u ^ 2) +
          (1 - α) * ∑ u : V, ∑ v ∈ G.neighborFinset u, w u * w v := by
    simp only [dotProduct, G.convexAdjMatrix_mulVec_apply]
    have hexp : ∀ u : V,
        w u * (α * (G.degree u : ℝ) * w u + (1 - α) * ∑ v ∈ G.neighborFinset u, w v) =
          α * ((G.degree u : ℝ) * w u ^ 2) +
            (1 - α) * ∑ v ∈ G.neighborFinset u, w u * w v := fun u ↦ by
      rw [mul_add, mul_left_comm (w u) (1 - α), Finset.mul_sum]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsplit : ∀ u : V,
      ∑ v ∈ G.neighborFinset u, (α * (w u ^ 2 + w v ^ 2) + 2 * (1 - α) * (w u * w v)) =
        α * ((∑ _v ∈ G.neighborFinset u, w u ^ 2) + ∑ v ∈ G.neighborFinset u, w v ^ 2) +
          2 * (1 - α) * ∑ v ∈ G.neighborFinset u, w u * w v := fun u ↦ by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlhs]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sum_neighborFinset_right G (fun v ↦ w v ^ 2)]
  simp_rw [hdeg]
  ring

private lemma dotProduct_convexAdjMatrix_mulVec_eq_sum_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin (Fintype.card V) ≃ V) (α : ℝ) (w : V → ℝ) :
    w ⬝ᵥ (G.convexAdjMatrix α *ᵥ w) =
      ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V),
        if i < j ∧ G.Adj (e i) (e j) then edgeQuad α (w (e i)) (w (e j)) else 0 := by
  let g (i j : Fin (Fintype.card V)) : ℝ := edgeQuad α (w (e i)) (w (e j))
  rw [G.dotProduct_convexAdjMatrix_mulVec α w]
  have h1 :
      (∑ u : V, ∑ v ∈ G.neighborFinset u,
          (α * (w u ^ 2 + w v ^ 2) + 2 * (1 - α) * (w u * w v))) =
        ∑ i, ∑ j, if G.Adj (e i) (e j) then g i j else 0 := by
    simp_rw [sum_neighborFinset_eq_sum_ite]
    exact (Fintype.sum_equiv e (fun i ↦ ∑ j, if G.Adj (e i) (e j) then g i j else 0)
      (fun u ↦ ∑ v : V, if G.Adj u v then edgeQuad α (w u) (w v) else 0) fun i ↦
        Fintype.sum_equiv e (fun j ↦ if G.Adj (e i) (e j) then g i j else 0)
          (fun v ↦ if G.Adj (e i) v then edgeQuad α (w (e i)) (w v) else 0) fun _ ↦ rfl).symm
  have hsplit :
      (∑ i, ∑ j, if G.Adj (e i) (e j) then g i j else 0) =
        (∑ i, ∑ j, if i < j ∧ G.Adj (e i) (e j) then g i j else 0) +
          ∑ i, ∑ j, if j < i ∧ G.Adj (e i) (e j) then g i j else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.not_gt]
    · simp
    · simp [hij, hij.not_gt]
  have hswap :
      (∑ i, ∑ j, if j < i ∧ G.Adj (e i) (e j) then g i j else 0) =
        ∑ i, ∑ j, if i < j ∧ G.Adj (e i) (e j) then g i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j ∧ G.Adj (e i) (e j)
    · have h' : i < j ∧ G.Adj (e j) (e i) := ⟨h.1, h.2.symm⟩
      simp [h, h', g, edgeQuad_symm]
    · have h' : ¬ (i < j ∧ G.Adj (e j) (e i)) := fun ⟨h1, h2⟩ ↦ h ⟨h1, h2.symm⟩
      simp [h, h']
  rw [h1, hsplit, hswap]; ring

private lemma dotProduct_convexAdjMatrix_mulVec_of_peeling {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin (Fintype.card V) ≃ V}
    (he : G.IsAlternatingLeafPeelingOrder e) (α : ℝ) (w : V → ℝ) :
    w ⬝ᵥ (G.convexAdjMatrix α *ᵥ w) =
      ∑ t : Fin (Fintype.card V),
        if h : t.val + 1 < Fintype.card V then
          edgeQuad α (w (e t)) (w (e (he t h).1.choose))
        else 0 := by
  rw [dotProduct_convexAdjMatrix_mulVec_eq_sum_lt G e α w]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : t.val + 1 < Fintype.card V
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have hspec := (he t h).1.choose_spec
    rw [Finset.sum_eq_single (he t h).1.choose]
    · exact ite_eq_left_iff.mpr fun hn ↦ absurd hspec.1 hn
    · intro j _ hj; exact ite_eq_right_iff.mpr fun htj ↦ absurd (hspec.2 j htj) hj
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun htj ↦ ?_
    have := htj.1; rw [Fin.lt_def] at this; omega

end QuadraticForm

/-! ### 2. Path Graph Degrees and Alternating Bijection -/

section PathGraphHelpers

private lemma pathGraph_degree_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  have hnb : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext j; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]; omega
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma pathGraph_neighborFinset_interior {n i : ℕ} (hi0 : 0 < i) (hin : i + 1 < n) :
    (pathGraph n).neighborFinset ⟨i, by omega⟩ = {⟨i - 1, by omega⟩, ⟨i + 1, hin⟩} := by
  ext j
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  omega

private lemma pathGraph_degree_interior {n i : ℕ} (hi0 : 0 < i) (hin : i + 1 < n) :
    (pathGraph n).degree ⟨i, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, pathGraph_neighborFinset_interior hi0 hin,
    Finset.card_pair]
  intro h; have := congrArg Fin.val h; dsimp only at this; omega

private lemma pathGraph_degree_le_two (n : ℕ) (i : Fin n) : (pathGraph n).degree i ≤ 2 := by
  let S₁ : Finset (Fin n) := if h : 0 < i.val then {⟨i.val - 1, by omega⟩} else ∅
  let S₂ : Finset (Fin n) := if h : i.val + 1 < n then {⟨i.val + 1, h⟩} else ∅
  have hsub : (pathGraph n).neighborFinset i ⊆ S₁ ∪ S₂ := fun j hj ↦ by
    rw [mem_neighborFinset, pathGraph_adj] at hj
    rw [Finset.mem_union]
    rcases hj with h | h
    · right; have h2 : i.val + 1 < n := by omega
      simp only [S₂, dite_eq_left_of_eq_true (eq_true h2), Finset.mem_singleton]
      exact Fin.ext h.symm
    · left; have h1 : 0 < i.val := by omega
      simp only [S₁, dite_eq_left_of_eq_true (eq_true h1), Finset.mem_singleton]
      exact Fin.ext (by dsimp only; omega)
  have hc1 : S₁.card ≤ 1 := by dsimp [S₁]; split_ifs <;> simp
  have hc2 : S₂.card ≤ 1 := by dsimp [S₂]; split_ifs <;> simp
  calc (pathGraph n).degree i = ((pathGraph n).neighborFinset i).card :=
        (card_neighborFinset_eq_degree _ _).symm
    _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ 2 := by omega

private lemma pathGraph_maxDegree_le_two (n : ℕ) : (pathGraph n).maxDegree ≤ 2 :=
  (pathGraph n).maxDegree_le_of_forall_degree_le 2 (pathGraph_degree_le_two n)

private def altEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun t :=
    if t.val % 2 = 0 then ⟨t.val / 2, by have := t.isLt; omega⟩
    else ⟨n - 1 - t.val / 2, by have := t.isLt; omega⟩
  invFun k :=
    if h : 2 * k.val < n then ⟨2 * k.val, h⟩
    else ⟨2 * (n - 1 - k.val) + 1, by have := k.isLt; omega⟩
  left_inv t := by
    have ht := t.isLt; dsimp only
    split_ifs with h1 h2 h2 <;> dsimp only at h2 ⊢
    · exact Fin.ext (by dsimp only; omega)
    · exfalso; omega
    · exfalso; omega
    · exact Fin.ext (by dsimp only; omega)
  right_inv k := by
    have hk := k.isLt; dsimp only
    split_ifs with h1 h2 h2 <;> dsimp only at h2 ⊢
    · exact Fin.ext (by dsimp only; omega)
    · exfalso; omega
    · exfalso; omega
    · exact Fin.ext (by dsimp only; omega)

private lemma altEquiv_apply_of_palindromic {n : ℕ} {x : Fin n → ℝ}
    (hrev : ∀ i : Fin n, x i.rev = x i) (t : Fin n) :
    x (altEquiv n t) = x ⟨t.val / 2, by have := t.isLt; omega⟩ := by
  have ht := t.isLt; unfold altEquiv; dsimp only [Equiv.coe_fn_mk]
  split_ifs with h
  · rfl
  · have hrev_eq :
        (⟨n - 1 - t.val / 2, by omega⟩ : Fin n) = (⟨t.val / 2, by omega⟩ : Fin n).rev := by
      ext; simp only [Fin.val_rev]; omega
    rw [hrev_eq, hrev]

private lemma pathGraph_altEquiv_adj_unique (n : ℕ) (t : Fin n) (ht : t.val + 1 < n) :
    ∀ q : Fin n,
      (t < q ∧ (pathGraph n).Adj (altEquiv n t) (altEquiv n q)) ↔
        q = ⟨min (t.val + 2) (n - 1), by omega⟩ := fun q ↦ by
  have hq := q.isLt
  constructor
  · rintro ⟨htq, hadj⟩
    rw [pathGraph_adj] at hadj; unfold altEquiv at hadj; dsimp only [Equiv.coe_fn_mk] at hadj
    rw [Fin.lt_def] at htq; ext; dsimp only
    split_ifs at hadj <;> dsimp only at hadj <;> omega
  · rintro rfl
    refine ⟨by rw [Fin.lt_def]; dsimp only; omega, ?_⟩
    rw [pathGraph_adj]; unfold altEquiv; dsimp only [Equiv.coe_fn_mk]
    split_ifs <;> dsimp only <;> omega

private lemma isAlternatingLeafPeelingOrder_pathGraph_altEquiv (n : ℕ) :
    (pathGraph n).IsAlternatingLeafPeelingOrder
      ((finCongr (Fintype.card_fin n)).trans (altEquiv n)) := by
  let f : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  intro t ht
  have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
  have ht' : (f t).val + 1 < n := by change t.val + 1 < n; omega
  let q₀ : Fin (Fintype.card (Fin n)) := f.symm ⟨min ((f t).val + 2) (n - 1), by omega⟩
  have hiff : ∀ q : Fin (Fintype.card (Fin n)),
      (t < q ∧ (pathGraph n).Adj (altEquiv n (f t)) (altEquiv n (f q))) ↔ q = q₀ := fun q ↦ by
    have h := pathGraph_altEquiv_adj_unique n (f t) ht' (f q)
    exact ⟨fun hq ↦ f.injective ((h.mp ⟨hq.1, hq.2⟩).trans (f.apply_symm_apply _).symm),
      fun hq ↦ by subst hq; have h' := h.mpr (f.apply_symm_apply _); exact ⟨h'.1, h'.2⟩⟩
  refine ⟨⟨q₀, (hiff q₀).mpr rfl, fun q hq ↦ (hiff q).mp hq⟩, fun q htq hq ↦ ?_⟩
  have hqq := (hiff q).mp ⟨htq, hq⟩
  subst hqq
  change min (t.val + 2) (Fintype.card (Fin n) - 1) ≤ min (t.val + 2) (n - 1); omega

private lemma altEquiv_two {n : ℕ} (hn : 3 ≤ n) : altEquiv n ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
  ext; unfold altEquiv; simp

private lemma altEquiv_min_four {n : ℕ} (hn : 4 ≤ n) :
    altEquiv n ⟨min 4 (n - 1), by omega⟩ = ⟨2, by omega⟩ := by
  ext; unfold altEquiv; dsimp only [Equiv.coe_fn_mk]
  by_cases hn4 : n = 4
  · subst hn4; simp
  · have hm : min 4 (n - 1) = 4 := by omega
    simp [hm]

end PathGraphHelpers

/-! ### 3. Palindromic Unimodal Perron Eigenvector of `pathGraph n` -/

section PathPerron

private lemma exists_palindromic_monotone_eigenvector_pathGraph {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ x : Fin n → ℝ,
      (∀ i, 0 < x i) ∧ (∀ i, x i.rev = x i) ∧
      (pathGraph n).convexAdjMatrix α *ᵥ x = (pathGraph n).convexAdjSpectralRadius α • x ∧
      Monotone (fun t : Fin n ↦ x (altEquiv n t)) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  obtain ⟨u, hu_pos, _, hu_eig⟩ := hconn.exists_pos_unit_eigenvector_convexAdjMatrix hα0 hα1
  let ρ : ℝ := (pathGraph n).convexAdjSpectralRadius α
  rw [← (pathGraph n).convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1.le] at hu_eig
  let urev : Fin n → ℝ := fun i ↦ u i.rev
  have hurev_eig : (pathGraph n).convexAdjMatrix α *ᵥ urev = ρ • urev := by
    let φ := TauCeti.pathGraphRevIso n
    ext i
    rw [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hdeg : (pathGraph n).degree i = (pathGraph n).degree i.rev := by
      rw [← TauCeti.pathGraphRevIso_apply i]; exact (φ.degree_eq i).symm
    have hsum : ∑ j ∈ (pathGraph n).neighborFinset i, urev j =
        ∑ j ∈ (pathGraph n).neighborFinset i.rev, u j := by
      simp_rw [sum_neighborFinset_eq_sum_ite]
      refine Fintype.sum_equiv φ.toEquiv _ _ fun j ↦ ?_
      have hadj : (pathGraph n).Adj i j ↔ (pathGraph n).Adj i.rev j.rev := by
        simpa [φ, TauCeti.pathGraphRevIso_apply] using (φ.map_adj_iff (v := i) (w := j)).symm
      simp [φ, urev, TauCeti.pathGraphRevIso_apply, hadj]
    have hi_eig := congrFun hu_eig i.rev
    rw [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hi_eig
    rw [hdeg, hsum]; simpa [urev] using hi_eig
  let x : Fin n → ℝ := fun i ↦ u i + u i.rev
  have hx_pos : ∀ i, 0 < x i := fun i ↦ add_pos (hu_pos i) (hu_pos i.rev)
  have hx_rev : ∀ i, x i.rev = x i := fun i ↦ by simp [x, add_comm]
  have hx_eig : (pathGraph n).convexAdjMatrix α *ᵥ x = ρ • x := by
    change (pathGraph n).convexAdjMatrix α *ᵥ (u + urev) = ρ • (u + urev)
    rw [Matrix.mulVec_add, hu_eig, hurev_eig, smul_add]
  have hsum_deg : ρ * ∑ i : Fin n, x i = ∑ i : Fin n, ((pathGraph n).degree i : ℝ) * x i := by
    have h1 : ρ * ∑ i : Fin n, x i = ∑ i : Fin n, ((pathGraph n).convexAdjMatrix α *ᵥ x) i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hx_eig i).symm
    rw [h1]
    simp_rw [convexAdjMatrix_mulVec_apply, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_sum_neighborFinset_right (pathGraph n) x]; ring
  have hρ_lt_two : ρ < 2 := by
    have hsum_lt : ∑ i : Fin n, ((pathGraph n).degree i : ℝ) * x i < ∑ i : Fin n, 2 * x i := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      · have hd : ((pathGraph n).degree i : ℝ) ≤ 2 := by
          exact_mod_cast pathGraph_degree_le_two n i
        nlinarith [hx_pos i]
      · have hd0 : ((pathGraph n).degree ⟨0, by omega⟩ : ℝ) = 1 := by
          exact_mod_cast pathGraph_degree_zero (by omega)
        rw [hd0]; linarith [hx_pos ⟨0, by omega⟩]
    have hsum_pos : 0 < ∑ i : Fin n, x i :=
      Finset.sum_pos (fun i _ ↦ hx_pos i) Finset.univ_nonempty
    rw [← Finset.mul_sum] at hsum_lt; nlinarith
  have hconcave : ∀ (i : ℕ) (hi0 : 0 < i) (hin : i + 1 < n),
      x ⟨i + 1, hin⟩ - x ⟨i, by omega⟩ < x ⟨i, by omega⟩ - x ⟨i - 1, by omega⟩ :=
    fun i hi0 hin ↦ by
      have hi := congrFun hx_eig ⟨i, by omega⟩
      rw [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
        pathGraph_degree_interior hi0 hin, pathGraph_neighborFinset_interior hi0 hin,
        Finset.sum_pair] at hi
      · push_cast at hi; nlinarith [hx_pos ⟨i, by omega⟩]
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hstep : ∀ (k : ℕ) (hk : 2 * k + 2 ≤ n - 1),
      x ⟨k, by omega⟩ < x ⟨k + 1, by omega⟩ := fun k hk ↦ by
    by_contra hle; push Not at hle
    have hdec : ∀ d : ℕ, ∀ h : k + 1 + d + 1 < n,
        x ⟨k + 1 + d + 1, h⟩ < x ⟨k + 1 + d, by omega⟩ ∧
          x ⟨k + 1 + d + 1, h⟩ < x ⟨k + 1, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro h
        have hc := hconcave (k + 1) (by omega) h
        have hsub : (⟨(k + 1) - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext rfl
        rw [hsub] at hc; exact ⟨by linarith, by linarith⟩
      | succ d ih =>
        intro h
        have hc := hconcave (k + 1 + (d + 1)) (by omega) h
        have hsub : (⟨k + 1 + (d + 1) - 1, by omega⟩ : Fin n) = ⟨k + 1 + d, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hmid : (⟨k + 1 + (d + 1), by omega⟩ : Fin n) = ⟨k + 1 + d + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hi := ih (by omega)
        rw [hsub] at hc; rw [← hmid] at hi
        exact ⟨by linarith, by linarith⟩
    have hlast := (hdec (n - 2 - k - (k + 1)) (by omega)).2
    have hrev_idx :
        (⟨k + 1 + (n - 2 - k - (k + 1)) + 1, by omega⟩ : Fin n) =
          (⟨k, by omega⟩ : Fin n).rev := by
      ext; simp only [Fin.val_rev]; omega
    rw [hrev_idx, hx_rev] at hlast; linarith
  have hmono_half : ∀ d a : ℕ, ∀ h : 2 * (a + d) ≤ n - 1,
      x ⟨a, by omega⟩ ≤ x ⟨a + d, by omega⟩ := by
    intro d; induction d with
    | zero => intro a _; exact le_rfl
    | succ d ih => intro a h; exact (ih a (by omega)).trans (hstep (a + d) (by omega)).le
  have hmono : Monotone (fun t : Fin n ↦ x (altEquiv n t)) := fun t₁ t₂ ht ↦ by
    dsimp only
    rw [altEquiv_apply_of_palindromic hx_rev t₁, altEquiv_apply_of_palindromic hx_rev t₂]
    have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
    have hdiv : t₁.val / 2 ≤ t₂.val / 2 := Nat.div_le_div_right ht
    have hle := hmono_half (t₂.val / 2 - t₁.val / 2) (t₁.val / 2) (by omega)
    have hidx : (⟨t₁.val / 2 + (t₂.val / 2 - t₁.val / 2), by omega⟩ : Fin n) =
        ⟨t₂.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
    rwa [hidx] at hle
  exact ⟨x, hx_pos, hx_rev, hx_eig, hmono⟩

end PathPerron

/-! ### 4. Path Minimality and Uniqueness Among Finite Trees -/

section TreeMinimality

private lemma pathGraph_convexQuad_le_of_peeling {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin (Fintype.card V) ≃ V}
    (he : G.IsAlternatingLeafPeelingOrder e) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {x : Fin (Fintype.card V) → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_eig : (pathGraph (Fintype.card V)).convexAdjMatrix α *ᵥ x =
      (pathGraph (Fintype.card V)).convexAdjSpectralRadius α • x)
    (hx_mono : Monotone (fun t : Fin (Fintype.card V) ↦ x (altEquiv (Fintype.card V) t))) :
    let w : V → ℝ := fun v ↦ x (altEquiv (Fintype.card V) (e.symm v))
    (pathGraph (Fintype.card V)).convexAdjSpectralRadius α * (w ⬝ᵥ w) ≤
        w ⬝ᵥ (G.convexAdjMatrix α *ᵥ w) ∧
      ((pathGraph (Fintype.card V)).convexAdjSpectralRadius α * (w ⬝ᵥ w) =
          w ⬝ᵥ (G.convexAdjMatrix α *ᵥ w) →
        ∀ (t : Fin (Fintype.card V)) (h : t.val + 1 < Fintype.card V),
          x (altEquiv (Fintype.card V) (he t h).1.choose) =
            x (altEquiv (Fintype.card V)
              ⟨min (t.val + 2) (Fintype.card V - 1), by omega⟩)) := by
  intro w
  let n := Fintype.card V
  have hww : w ⬝ᵥ w = x ⬝ᵥ x := Fintype.sum_equiv (e.symm.trans (altEquiv n)) _ _ fun _ ↦ rfl
  let lhsTerm (t : Fin n) : ℝ :=
    if h : t.val + 1 < n then
      edgeQuad α (x (altEquiv n t)) (x (altEquiv n ⟨min (t.val + 2) (n - 1), by omega⟩))
    else 0
  let rhsTerm (t : Fin n) : ℝ :=
    if h : t.val + 1 < n then edgeQuad α (x (altEquiv n t)) (x (altEquiv n (he t h).1.choose))
    else 0
  have hpath_quad : (pathGraph n).convexAdjSpectralRadius α * (w ⬝ᵥ w) = ∑ t, lhsTerm t := by
    rw [hww, ← smul_eq_mul, ← dotProduct_smul, ← hx_eig]
    let f : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
    have hpeel := isAlternatingLeafPeelingOrder_pathGraph_altEquiv n
    rw [dotProduct_convexAdjMatrix_mulVec_of_peeling hpeel α x]
    refine Fintype.sum_equiv f _ _ fun t ↦ ?_
    have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
    by_cases h : t.val + 1 < Fintype.card (Fin n)
    · have h' : (f t).val + 1 < n := by change t.val + 1 < n; omega
      simp only [lhsTerm, dite_eq_left_of_eq_true (eq_true h),
        dite_eq_left_of_eq_true (eq_true h')]
      have hspec := (hpeel t h).1.choose_spec.1
      have huniq := (pathGraph_altEquiv_adj_unique n (f t) h' (f (hpeel t h).1.choose)).mp
        ⟨hspec.1, hspec.2⟩
      change edgeQuad α (x (altEquiv n (f t))) (x (altEquiv n (f (hpeel t h).1.choose))) = _
      rw [huniq]
    · have h' : ¬ (f t).val + 1 < n := by change ¬ t.val + 1 < n; omega
      simp only [lhsTerm, dite_eq_right_of_eq_false (eq_false h),
        dite_eq_right_of_eq_false (eq_false h')]
  have hG_quad : w ⬝ᵥ (G.convexAdjMatrix α *ᵥ w) = ∑ t, rhsTerm t := by
    simpa [w, rhsTerm] using dotProduct_convexAdjMatrix_mulVec_of_peeling he α w
  have hterm : ∀ t : Fin n, lhsTerm t ≤ rhsTerm t := fun t ↦ by
    by_cases h : t.val + 1 < n
    · simp only [lhsTerm, rhsTerm, dite_eq_left_of_eq_true (eq_true h)]
      have hspec := (he t h).1.choose_spec.1
      exact edgeQuad_mono hα0 hα1.le (hx_pos _).le (hx_pos _).le
        (hx_mono ((he t h).2 _ hspec.1 hspec.2))
    · simp only [lhsTerm, rhsTerm, dite_eq_right_of_eq_false (eq_false h), le_rfl]
  refine ⟨by rw [hpath_quad, hG_quad]; exact Finset.sum_le_sum fun t _ ↦ hterm t, ?_⟩
  intro heq t h
  rw [hpath_quad, hG_quad] at heq
  have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hterm i).mp heq t (Finset.mem_univ t)
  simp only [lhsTerm, rhsTerm] at hall
  rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)] at hall
  have hspec := (he t h).1.choose_spec.1
  exact (eq_of_edgeQuad_eq hα0 hα1 (hx_pos _) (hx_pos _).le
    (hx_mono ((he t h).2 _ hspec.1 hspec.2)) hall).symm

private lemma IsTree.two_le_maxDegree_of_three_le_card {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    2 ≤ T.maxDegree := by
  classical
  by_contra hlt
  have hsum_le : ∑ v : V, T.degree v ≤ Fintype.card V := by
    calc ∑ v : V, T.degree v ≤ ∑ _v : V, 1 :=
          Finset.sum_le_sum fun v _ ↦ by have := T.degree_le_maxDegree v; omega
      _ = Fintype.card V := by simp
  have hhand := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  omega

private lemma IsTree.exists_three_leaves_of_three_le_degree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {c : V} (hc : 3 ≤ T.degree c) :
    ∃ l₀ l₁ l₂ : V, l₀ ≠ l₁ ∧ l₀ ≠ l₂ ∧ l₁ ≠ l₂ ∧
      T.degree l₀ = 1 ∧ T.degree l₁ = 1 ∧ T.degree l₂ = 1 := by
  classical
  have hnt : Nontrivial V := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree]; omega :
      0 < (T.neighborFinset c).card)
    exact ⟨⟨c, w, ((mem_neighborFinset T c w).mp hw).ne⟩⟩
  have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := fun v ↦ by
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact absurd rfl hvw
    | @cons _ u _ hvu _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset T v u).mpr hvu⟩
  let L : Finset V := Finset.univ.filter fun v ↦ T.degree v = 1
  let B : Finset V := Finset.univ.filter fun v ↦ ¬ T.degree v = 1
  have hL_ge : 3 ≤ L.card := by
    by_contra hlt
    have hcB : c ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
    have hsum_L : ∑ v ∈ L, T.degree v = L.card := by
      calc ∑ v ∈ L, T.degree v = ∑ _v ∈ L, 1 :=
            Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = L.card := by simp
    have hsum_B : 2 * B.card + 1 ≤ ∑ v ∈ B, T.degree v := by
      rw [← Finset.add_sum_erase _ _ hcB]
      have herase : ∑ _v ∈ B.erase c, 2 ≤ ∑ v ∈ B.erase c, T.degree v :=
        Finset.sum_le_sum fun v hv ↦ by
          have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
          have := hdeg_pos v; omega
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hcB] at herase
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨c, hcB⟩
      omega
    have hsum_all : ∑ v : V, T.degree v = (∑ v ∈ L, T.degree v) + ∑ v ∈ B, T.degree v :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v ↦ T.degree v = 1) (fun v ↦ T.degree v)).symm
    have hcard_all : L.card + B.card = Fintype.card V := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] using
        Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
          (fun v ↦ T.degree v = 1) (fun _ ↦ (1 : ℕ))
    have hhand := T.sum_degrees_eq_twice_card_edges
    have hedge := hT.card_edgeFinset
    omega
  obtain ⟨l₀, l₁, l₂, h0, h1, h2, h01, h02, h12⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < L.card)
  exact ⟨l₀, l₁, l₂, h01, h02, h12,
    (Finset.mem_filter.mp h0).2, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩

/-- **Nikiforov–Pastén–Rojo–Soto theorem (path lower bound for trees)**: for every parameter
`α ∈ [0, 1]`, every finite tree `T` on `V` has convex adjacency spectral radius at least that of
the path graph `pathGraph (Fintype.card V)`. -/
theorem IsTree.convexAdjSpectralRadius_pathGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (pathGraph (Fintype.card V)).convexAdjSpectralRadius α ≤ T.convexAdjSpectralRadius α := by
  have hne : Nonempty V := hT.connected.nonempty
  by_cases hcard : Fintype.card V ≤ 2
  · obtain ⟨φ⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two fun v ↦ by
      have := T.degree_lt_card_verts v; omega
    exact (φ.convexAdjSpectralRadius_eq α).symm.le
  · have h3 : 3 ≤ Fintype.card V := by omega
    rcases hα1.eq_or_lt with rfl | hα_lt
    · have hneP : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
      rw [(pathGraph (Fintype.card V)).convexAdjSpectralRadius_one, T.convexAdjSpectralRadius_one]
      exact_mod_cast (pathGraph_maxDegree_le_two (Fintype.card V)).trans
        (hT.two_le_maxDegree_of_three_le_card h3)
    · obtain ⟨x, hx_pos, _, hx_eig, hx_mono⟩ :=
        exists_palindromic_monotone_eigenvector_pathGraph h3 hα0 hα_lt
      obtain ⟨e, he⟩ := hT.exists_isAlternatingLeafPeelingOrder
      let w : V → ℝ := fun v ↦ x (altEquiv (Fintype.card V) (e.symm v))
      have hw_ne : w ≠ 0 := by
        obtain ⟨v₀⟩ := hne; exact Function.ne_iff.mpr ⟨v₀, (hx_pos _).ne'⟩
      exact T.le_convexAdjSpectralRadius_of_dotProduct_mulVec α hw_ne
        (pathGraph_convexQuad_le_of_peeling he hα0 hα_lt hx_pos hx_eig hx_mono).1

/-- **Nikiforov–Pastén–Rojo–Soto equality characterization for trees**: for every parameter
`α ∈ [0, 1]`, a finite tree `T` on `V` attains the minimum convex adjacency spectral radius
`(pathGraph (Fintype.card V)).convexAdjSpectralRadius α` if and only if `T` is isomorphic to
`pathGraph (Fintype.card V)`. -/
theorem IsTree.convexAdjSpectralRadius_eq_pathGraph_iff_nonempty_iso {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    T.convexAdjSpectralRadius α = (pathGraph (Fintype.card V)).convexAdjSpectralRadius α ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.convexAdjSpectralRadius_eq α⟩
  have hne : Nonempty V := hT.connected.nonempty
  refine hT.nonempty_iso_pathGraph_of_degree_le_two fun c ↦ ?_
  by_contra hc_gt
  have hc : 3 ≤ T.degree c := by omega
  have h4 : 4 ≤ Fintype.card V := by have := T.degree_lt_card_verts c; omega
  rcases hα1.eq_or_lt with rfl | hα_lt
  · have hneP : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
    rw [T.convexAdjSpectralRadius_one,
      (pathGraph (Fintype.card V)).convexAdjSpectralRadius_one] at heq
    have hmax_eq : T.maxDegree = (pathGraph (Fintype.card V)).maxDegree := by exact_mod_cast heq
    have := T.degree_le_maxDegree c; have := pathGraph_maxDegree_le_two (Fintype.card V); omega
  · obtain ⟨l₀, l₁, l₂, h01, h02, h12, hd0, hd1, hd2⟩ :=
      hT.exists_three_leaves_of_three_le_degree hc
    obtain ⟨e, he, -, -, hl₂_idx⟩ :=
      hT.exists_isAlternatingLeafPeelingOrder_three_leaves h01 h02 h12 hd0 hd1 hd2
    let n := Fintype.card V
    obtain ⟨x, hx_pos, _, hx_eig, hx_mono⟩ :=
      exists_palindromic_monotone_eigenvector_pathGraph (by omega : 3 ≤ n) hα0 hα_lt
    let w : V → ℝ := fun v ↦ x (altEquiv n (e.symm v))
    have hcomp := pathGraph_convexQuad_le_of_peeling he hα0 hα_lt hx_pos hx_eig hx_mono
    have hquad_eq : (pathGraph n).convexAdjSpectralRadius α * (w ⬝ᵥ w) =
        w ⬝ᵥ (T.convexAdjMatrix α *ᵥ w) :=
      le_antisymm hcomp.1 (heq ▸ T.convexAdjSpectralRadius_dotProduct_mulVec_le α w)
    have heig : T.convexAdjMatrix α *ᵥ w = (pathGraph n).convexAdjSpectralRadius α • w := by
      rw [← heq, T.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα_lt.le]
      refine (T.isSymm_convexAdjMatrix α).mulVec_eq_maxEigenvalue_smul_of_dotProduct ?_
      rw [← T.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα_lt.le, heq, hquad_eq]
    let t₂ : Fin n := ⟨2, by omega⟩
    have ht₂ : t₂.val + 1 < n := by dsimp [t₂]; omega
    have het₂ : e t₂ = l₂ := by
      have : e.symm l₂ = t₂ := Fin.ext (by simpa [t₂] using hl₂_idx)
      rw [← this, e.apply_symm_apply]
    let q₂ : Fin n := (he t₂ ht₂).1.choose
    have hq₂_adj : T.Adj l₂ (e q₂) := by rw [← het₂]; exact (he t₂ ht₂).1.choose_spec.1.2
    have hwl₂ : w l₂ = x ⟨1, by omega⟩ := by
      rw [← het₂]; simp only [w, Equiv.symm_apply_apply]
      exact congrArg x (altEquiv_two (by omega))
    have hq₂_val : w (e q₂) = x ⟨2, by omega⟩ := by
      simpa [w, q₂] using (hcomp.2 hquad_eq t₂ ht₂).trans (congrArg x (altEquiv_min_four h4))
    have hnb_l₂ : T.neighborFinset l₂ = {e q₂} := by
      ext u; simp only [mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun hu ↦ (degree_eq_one_iff_existsUnique_adj.mp hd2).unique hu hq₂_adj,
        fun h ↦ h ▸ hq₂_adj⟩
    have hmul_lhs : (T.convexAdjMatrix α *ᵥ w) l₂ =
        α * x ⟨1, by omega⟩ + (1 - α) * x ⟨2, by omega⟩ := by
      rw [T.convexAdjMatrix_mulVec_apply, hd2, hnb_l₂, Finset.sum_singleton, hwl₂, hq₂_val]; ring
    have hmul_rhs : (T.convexAdjMatrix α *ᵥ w) l₂ =
        2 * α * x ⟨1, by omega⟩ + (1 - α) * (x ⟨0, by omega⟩ + x ⟨2, by omega⟩) := by
      have hl := congrFun heig l₂
      rw [Pi.smul_apply, smul_eq_mul, hwl₂] at hl
      have hp := congrFun hx_eig ⟨1, by omega⟩
      rw [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
        pathGraph_degree_interior (by omega : 0 < 1) (by omega : 1 + 1 < n),
        pathGraph_neighborFinset_interior (by omega : 0 < 1) (by omega : 1 + 1 < n),
        Finset.sum_pair] at hp
      · push_cast at hp; linarith
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
    nlinarith [hx_pos ⟨0, by omega⟩, hx_pos ⟨1, by omega⟩]

end TreeMinimality

/-! ### 5. Path Monotonicity and Strict Separation Witness -/

section MonotonicityAndWitness

private lemma sum_fin_eq_sum_castLE {k t : ℕ} (hkt : k ≤ t) (f : Fin t → ℝ)
    (hf : ∀ j : Fin t, ¬ j.val < k → f j = 0) :
    ∑ j : Fin t, f j = ∑ i : Fin k, f (Fin.castLE hkt i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hkt)))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hkt h]
  · intro j _ hj
    exact hf j fun hlt ↦ hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- Monotonicity of the convex adjacency spectral radius of path graphs in the number of vertices:
for `k ≤ t` and `α ∈ [0, 1]`,
`(pathGraph k).convexAdjSpectralRadius α ≤ (pathGraph t).convexAdjSpectralRadius α`. -/
theorem convexAdjSpectralRadius_pathGraph_mono {k t : ℕ} (hkt : k ≤ t) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (pathGraph k).convexAdjSpectralRadius α ≤ (pathGraph t).convexAdjSpectralRadius α := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [(pathGraph 0).convexAdjSpectralRadius_isEmpty]
    exact (pathGraph t).convexAdjSpectralRadius_nonneg α
  · have hne_k : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    obtain ⟨v, hv_nonneg, hv_unit, hv_eig⟩ :=
      (pathGraph k).exists_unit_nonneg_eigenvector_convexAdjMatrix hα0 hα1
    rw [← (pathGraph k).convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1] at hv_eig
    let w : Fin t → ℝ := fun j ↦ if h : j.val < k then v ⟨j.val, h⟩ else 0
    have hw_cast : ∀ i : Fin k, w (Fin.castLE hkt i) = v i := fun i ↦ by simp [w, i.isLt]
    have hw_zero : ∀ j : Fin t, ¬ j.val < k → w j = 0 := fun j hj ↦ by simp [w, hj]
    have hww : w ⬝ᵥ w = 1 := by
      calc w ⬝ᵥ w = ∑ i : Fin k, w (Fin.castLE hkt i) * w (Fin.castLE hkt i) :=
            sum_fin_eq_sum_castLE hkt (fun j ↦ w j * w j) fun j hj ↦ by simp [hw_zero j hj]
        _ = v ⬝ᵥ v := Finset.sum_congr rfl fun i _ ↦ by rw [hw_cast]
        _ = 1 := hv_unit
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hww; norm_num at hww
    have hmat_le : ∀ i₁ i₂ : Fin k, (pathGraph k).convexAdjMatrix α i₁ i₂ ≤
        (pathGraph t).convexAdjMatrix α (Fin.castLE hkt i₁) (Fin.castLE hkt i₂) := fun i₁ i₂ ↦ by
      by_cases h : i₁ = i₂
      · subst h
        rw [convexAdjMatrix_apply_self, convexAdjMatrix_apply_self]
        have hdeg : (pathGraph k).degree i₁ ≤ (pathGraph t).degree (Fin.castLE hkt i₁) := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
            ← Finset.card_image_of_injective ((pathGraph k).neighborFinset i₁)
              (Fin.castLE_injective hkt)]
          refine Finset.card_le_card fun y hy ↦ ?_
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rw [mem_neighborFinset, pathGraph_adj] at hx ⊢; exact hx
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdeg) hα0
      · have h' : Fin.castLE hkt i₁ ≠ Fin.castLE hkt i₂ :=
          fun heq ↦ h (Fin.castLE_injective hkt heq)
        rw [convexAdjMatrix_apply_ne _ _ h, convexAdjMatrix_apply_ne _ _ h']
        simp [pathGraph_adj]
    refine (pathGraph t).le_convexAdjSpectralRadius_of_dotProduct_mulVec α hw_ne ?_
    calc (pathGraph k).convexAdjSpectralRadius α * (w ⬝ᵥ w)
        = ∑ i₁ : Fin k, ∑ i₂ : Fin k, v i₁ * ((pathGraph k).convexAdjMatrix α i₁ i₂ * v i₂) := by
          rw [hww, ← hv_unit, ← smul_eq_mul, ← dotProduct_smul, ← hv_eig]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ i₁ : Fin k, ∑ i₂ : Fin k,
            v i₁ * ((pathGraph t).convexAdjMatrix α
              (Fin.castLE hkt i₁) (Fin.castLE hkt i₂) * v i₂) :=
          Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hmat_le i₁ i₂) (hv_nonneg i₂)) (hv_nonneg i₁)
      _ = w ⬝ᵥ ((pathGraph t).convexAdjMatrix α *ᵥ w) := by
          symm; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [sum_fin_eq_sum_castLE hkt _ fun j₁ hj₁ ↦
            Finset.sum_eq_zero fun j₂ _ ↦ by simp [hw_zero j₁ hj₁]]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [sum_fin_eq_sum_castLE hkt _ fun j₂ hj₂ ↦ by simp [hw_zero j₂ hj₂]]
          exact Finset.sum_congr rfl fun i₂ _ ↦ by rw [hw_cast, hw_cast]

/-- Strict separation witness among finite trees on `Fin 4`: for every `α ∈ [0, 1]`, the star tree
on `Fin 4` has strictly larger convex adjacency spectral radius than `pathGraph 4`. -/
theorem exists_isTree_convexAdjSpectralRadius_pathGraph_lt {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (T : SimpleGraph (Fin 4)) (dT : DecidableRel T.Adj),
      T.IsTree ∧
        (pathGraph 4).convexAdjSpectralRadius α < @convexAdjSpectralRadius _ _ _ T dT α := by
  let S : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩ }
  let _ : DecidableRel S.Adj :=
    fun a b ↦ inferInstanceAs (Decidable ((a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)))
  have hconn : S.Connected := ⟨fun a b ↦ by
    have h0 : ∀ x : Fin 4, S.Reachable x 0 := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact Reachable.refl 0
      · exact (show S.Adj x 0 from Or.inr ⟨rfl, hx⟩).reachable
    exact (h0 a).trans (h0 b).symm⟩
  have htree : S.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hedge : S.edgeFinset = {s(0, 1), s(0, 2), s(0, 3)} := by
      ext e; induction e using Sym2.inductionOn with
      | _ a b => fin_cases a <;> fin_cases b <;> simp [mem_edgeFinset, mem_edgeSet, S]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hedge]; decide
  have hnot_iso : ¬ Nonempty (S ≃g pathGraph (Fintype.card (Fin 4))) := by
    rintro ⟨φ⟩
    have hdegS : S.degree 0 = 3 := by
      have hnb : S.neighborFinset 0 = {1, 2, 3} := by
        ext x; fin_cases x <;> simp [mem_neighborFinset, S]
      rw [← card_neighborFinset_eq_degree, hnb]; decide
    have := pathGraph_degree_le_two (Fintype.card (Fin 4)) (φ 0)
    have := (φ.degree_eq 0).symm
    omega
  let ψ : pathGraph (Fintype.card (Fin 4)) ≃g pathGraph 4 :=
    { toEquiv := finCongr (Fintype.card_fin 4)
      map_rel_iff' := by intro a b; simp [pathGraph_adj] }
  have hP_eq := ψ.convexAdjSpectralRadius_eq α
  have hle : (pathGraph 4).convexAdjSpectralRadius α ≤ S.convexAdjSpectralRadius α :=
    hP_eq ▸ htree.convexAdjSpectralRadius_pathGraph_le hα0 hα1
  have hne : S.convexAdjSpectralRadius α ≠ (pathGraph 4).convexAdjSpectralRadius α := fun heq ↦
    hnot_iso ((htree.convexAdjSpectralRadius_eq_pathGraph_iff_nonempty_iso hα0 hα1).mp
      (heq.trans hP_eq.symm))
  exact ⟨S, inferInstance, htree, hle.lt_of_ne hne.symm⟩

end MonotonicityAndWitness

end SimpleGraph
