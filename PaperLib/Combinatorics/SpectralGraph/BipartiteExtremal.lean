/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.Graph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Complete Bipartite Spectral Radius and Bipartite Extremal Bound

This module computes the exact real adjacency spectral radius of complete bipartite graphs
`completeBipartiteGraph α β`, establishes the sharp upper bound
`√(⌊n / 2⌋ · ⌈n / 2⌉)` for the adjacency spectral radius of any `n`-vertex bipartite simple graph,
characterizes equality for connected bipartite graphs via graph isomorphism to the balanced
complete bipartite graph `completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))`, and provides
concrete `[Nontrivial]` extremal and non-bipartite sharpness witnesses.

## Main declarations

- **Complete bipartite graph spectral radius (`SimpleGraph`)**:
  `SimpleGraph.adjSpectralRadius_completeBipartiteGraph`,
  `SimpleGraph.adjSpectralRadius_completeBipartiteGraph_fin`.
- **Bipartite extremal spectral radius bound and uniqueness (`SimpleGraph`)**:
  `SimpleGraph.IsBipartite.adjSpectralRadius_le_sqrt_div_two_mul`,
  `SimpleGraph.Connected.adjSpectralRadius_eq_sqrt_div_two_mul_iff_nonempty_iso`,
  `SimpleGraph.Connected.adjSpectralRadius_eq_completeBipartiteGraph_iff_iso`.
- **Concrete `[Nontrivial]` witnesses (`SimpleGraph`)**:
  `SimpleGraph.adjSpectralRadius_completeBipartiteGraph_fin_two_two`,
  `SimpleGraph.adjSpectralRadius_pathGraph_four_lt_two`,
  `SimpleGraph.completeGraph_fin_three_not_isBipartite_and_sqrt_lt_adjSpectralRadius`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Complete Bipartite Graph Spectral Radius -/

section CompleteBipartite

private lemma adjSpectralRadius_eq_zero_of_eq_bot {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G = ⊥) :
    G.adjSpectralRadius = 0 := by
  have hmat : G.adjMatrix ℝ = 0 := by
    ext i j
    simp [adjMatrix_apply, hG]
  rw [adjSpectralRadius_def, hmat, Matrix.realSpectralRadius_zero]

private lemma completeBipartiteGraph_eq_bot_of_isEmpty_left {α β : Type*} [IsEmpty α] :
    completeBipartiteGraph α β = ⊥ := by
  ext x y
  cases x with
  | inl a => exact isEmptyElim a
  | inr b =>
    cases y with
    | inl a => exact isEmptyElim a
    | inr b' => simp

private lemma completeBipartiteGraph_eq_bot_of_isEmpty_right {α β : Type*} [IsEmpty β] :
    completeBipartiteGraph α β = ⊥ := by
  ext x y
  cases x with
  | inl a =>
    cases y with
    | inl a' => simp
    | inr b => exact isEmptyElim b
  | inr b => exact isEmptyElim b

private lemma connected_completeBipartiteGraph {α β : Type*} [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).Connected := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  refine ⟨fun u v ↦ ?_⟩
  cases u with
  | inl a =>
    cases v with
    | inl a' =>
      have h1 : (completeBipartiteGraph α β).Adj (.inl a) (.inr b₀) := by simp
      have h2 : (completeBipartiteGraph α β).Adj (.inr b₀) (.inl a') := by simp
      exact h1.reachable.trans h2.reachable
    | inr b =>
      have h1 : (completeBipartiteGraph α β).Adj (.inl a) (.inr b) := by simp
      exact h1.reachable
  | inr b =>
    cases v with
    | inl a =>
      have h1 : (completeBipartiteGraph α β).Adj (.inr b) (.inl a) := by simp
      exact h1.reachable
    | inr b' =>
      have h1 : (completeBipartiteGraph α β).Adj (.inr b) (.inl a₀) := by simp
      have h2 : (completeBipartiteGraph α β).Adj (.inl a₀) (.inr b') := by simp
      exact h1.reachable.trans h2.reachable

private def completeBipartiteGraphComm (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  __ := Equiv.sumComm α β
  map_rel_iff' := by
    rintro (a | b) (a' | b') <;> simp

/-- The real adjacency spectral radius of the complete bipartite graph `completeBipartiteGraph α β`
on finite parts `α` and `β` equals `√(|α| · |β|)`. -/
theorem adjSpectralRadius_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] :
    (completeBipartiteGraph α β).adjSpectralRadius =
      Real.sqrt ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [adjSpectralRadius_eq_zero_of_eq_bot completeBipartiteGraph_eq_bot_of_isEmpty_left,
      Fintype.card_eq_zero, Nat.cast_zero, zero_mul, Real.sqrt_zero]
  rcases isEmpty_or_nonempty β with hβ | hβ
  · rw [adjSpectralRadius_eq_zero_of_eq_bot completeBipartiteGraph_eq_bot_of_isEmpty_right,
      Fintype.card_eq_zero (α := β), Nat.cast_zero, mul_zero, Real.sqrt_zero]
  let a : ℝ := Fintype.card α
  let b : ℝ := Fintype.card β
  have ha_pos : 0 < a := Nat.cast_pos.mpr Fintype.card_pos
  have hb_pos : 0 < b := Nat.cast_pos.mpr Fintype.card_pos
  let v : α ⊕ β → ℝ := Sum.elim (fun _ ↦ Real.sqrt b) (fun _ ↦ Real.sqrt a)
  have hv_nn : ∀ x, 0 ≤ v x := by
    rintro (x | y) <;> exact Real.sqrt_nonneg _
  have hv_ne : v ≠ 0 := by
    obtain ⟨x₀⟩ := hα
    exact Function.ne_iff.mpr ⟨Sum.inl x₀, (Real.sqrt_pos.mpr hb_pos).ne'⟩
  have heig : (completeBipartiteGraph α β).adjMatrix ℝ *ᵥ v = Real.sqrt (a * b) • v := by
    ext x
    cases x with
    | inl x =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
        completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl, Sum.isRight_inr,
        Bool.false_eq_true, and_false, false_and, or_self, ↓reduceIte, zero_mul,
        Finset.sum_const_zero, zero_add, and_self, true_or, one_mul, v, Sum.elim_inr,
        Sum.elim_inl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.smul_apply,
        smul_eq_mul]
      rw [Real.sqrt_mul ha_pos.le, mul_assoc, Real.mul_self_sqrt hb_pos.le, mul_comm]
    | inr y =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
        completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inr,
        Bool.false_eq_true, and_false, false_and, or_self, ↓reduceIte, zero_mul,
        Finset.sum_const_zero, add_zero, and_self, or_true, one_mul, v, Sum.elim_inl,
        Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.smul_apply,
        smul_eq_mul]
      rw [Real.sqrt_mul ha_pos.le, mul_comm (Real.sqrt a) (Real.sqrt b), mul_assoc,
        Real.mul_self_sqrt ha_pos.le, mul_comm]
  exact (connected_completeBipartiteGraph.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    hv_nn hv_ne heig).symm

/-- The real adjacency spectral radius of `completeBipartiteGraph (Fin r) (Fin s)` equals
`√(r · s)`. -/
@[simp]
theorem adjSpectralRadius_completeBipartiteGraph_fin (r s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] :
    (completeBipartiteGraph (Fin r) (Fin s)).adjSpectralRadius = Real.sqrt ((r : ℝ) * (s : ℝ)) := by
  rw [adjSpectralRadius_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin]

end CompleteBipartite

/-! ### 2. Bipartite Extremal Spectral Radius Bound and Equality Characterization -/

section BipartiteExtremal

private lemma mul_le_div_two_mul_add_one_div_two {r s n : ℕ} (h : r + s = n) :
    r * s ≤ (n / 2) * ((n + 1) / 2) := by
  have h4 : 4 * (r * s) ≤ n * n := by
    have hsq : (r + s) ^ 2 = n * n := by rw [h, sq]
    nlinarith [sq_nonneg ((r : ℤ) - s)]
  have hrem : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rcases hrem with h0 | h1
  · have hn : n = 2 * (n / 2) := by omega
    have hceil : (n + 1) / 2 = n / 2 := by omega
    rw [hceil]
    nlinarith
  · have hn : n = 2 * (n / 2) + 1 := by omega
    have hceil : (n + 1) / 2 = n / 2 + 1 := by omega
    rw [hceil]
    have hdiff : (r : ℤ) - s ≠ 0 := by omega
    have hsq1 : (1 : ℤ) ≤ ((r : ℤ) - s) ^ 2 := by
      have habs : (1 : ℤ) ≤ |(r : ℤ) - s| := Int.one_le_abs hdiff
      nlinarith [sq_abs ((r : ℤ) - s)]
    zify at h ⊢
    nlinarith

private lemma mul_eq_div_two_mul_add_one_div_two_iff {r s n : ℕ} (h : r + s = n) :
    r * s = (n / 2) * ((n + 1) / 2) ↔
      (r = n / 2 ∧ s = (n + 1) / 2) ∨ (r = (n + 1) / 2 ∧ s = n / 2) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hrem : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hrem with h0 | h1
    · have hn : n = 2 * (n / 2) := by omega
      have hceil : (n + 1) / 2 = n / 2 := by omega
      rw [hceil] at heq ⊢
      have hdiff : ((r : ℤ) - s) ^ 2 = 0 := by
        zify at h heq hn
        nlinarith
      have hrs : r = s := by
        have h0' := sq_eq_zero_iff.mp hdiff
        omega
      omega
    · have hn : n = 2 * (n / 2) + 1 := by omega
      have hceil : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [hceil] at heq ⊢
      have hdiff : ((r : ℤ) - s) ^ 2 = 1 := by
        zify at h heq hn
        nlinarith
      have hrs : (r : ℤ) - s = 1 ∨ (r : ℤ) - s = -1 := sq_eq_one_iff.mp hdiff
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Nat.mul_comm _ _

private def colorSplitEquiv {V : Type*} (f : V → Fin 2) :
    V ≃ {v : V // f v = 0} ⊕ {v : V // f v = 1} where
  toFun v := if h : f v = 0 then Sum.inl ⟨v, h⟩ else Sum.inr ⟨v, by omega⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by
    by_cases h : f v = 0 <;> simp [h]
  right_inv x := by
    cases x with
    | inl v => simp [v.property]
    | inr v =>
      have hne : f v.val ≠ 0 := by omega
      simp [hne]

private lemma le_completeBipartiteGraph_comap_colorSplitEquiv {V : Type*}
    {G : SimpleGraph V} (f : G.Coloring (Fin 2)) :
    G ≤ (_root_.completeBipartiteGraph {v : V // f v = 0} {v : V // f v = 1}).comap
      (colorSplitEquiv f) := by
  intro u v huv
  have hne : f u ≠ f v := f.valid huv
  change (_root_.completeBipartiteGraph {v : V // f v = 0} {v : V // f v = 1}).Adj
    (colorSplitEquiv f u) (colorSplitEquiv f v)
  by_cases hu : f u = 0 <;> by_cases hv : f v = 0
  · exact absurd (hu.trans hv.symm) hne
  · simp [colorSplitEquiv, hu, hv]
  · simp [colorSplitEquiv, hu, hv]
  · have hu1 : f u = 1 := by omega
    have hv1 : f v = 1 := by omega
    exact absurd (hu1.trans hv1.symm) hne

/-- **Bipartite extremal spectral radius bound**: every finite bipartite simple graph `G` on `n`
vertices has adjacency spectral radius at most `√(⌊n / 2⌋ · ⌈n / 2⌉)`. -/
theorem IsBipartite.adjSpectralRadius_le_sqrt_div_two_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    G.adjSpectralRadius ≤
      Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) := by
  classical
  obtain ⟨f⟩ := hG
  let e := colorSplitEquiv f
  let A := {v : V // f v = 0}
  let B := {v : V // f v = 1}
  let K : SimpleGraph V := (_root_.completeBipartiteGraph A B).comap e
  have hGK : G ≤ K := le_completeBipartiteGraph_comap_colorSplitEquiv f
  have hmono : G.adjSpectralRadius ≤ K.adjSpectralRadius := adjSpectralRadius_mono hGK
  have hiso : K.adjSpectralRadius = (_root_.completeBipartiteGraph A B).adjSpectralRadius :=
    (Iso.comap e (_root_.completeBipartiteGraph A B)).adjSpectralRadius_eq
  have hcard : Fintype.card A + Fintype.card B = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact (Fintype.card_congr e).symm
  have hmul : Fintype.card A * Fintype.card B ≤
      (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) :=
    mul_le_div_two_mul_add_one_div_two hcard
  have hmul_real : (Fintype.card A : ℝ) * (Fintype.card B : ℝ) ≤
      ((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hmul
  rw [hiso, adjSpectralRadius_completeBipartiteGraph] at hmono
  exact hmono.trans (Real.sqrt_le_sqrt hmul_real)

/-- **Bipartite extremal uniqueness criterion**: a connected finite bipartite simple graph `G` on
`n` vertices attains the spectral radius upper bound `√(⌊n / 2⌋ · ⌈n / 2⌉)` if and only if `G` is
isomorphic to the balanced complete bipartite graph
`completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))`. -/
theorem Connected.adjSpectralRadius_eq_sqrt_div_two_mul_iff_nonempty_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hbip : G.IsBipartite) :
    G.adjSpectralRadius =
      Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin (Fintype.card V / 2))
        (Fin ((Fintype.card V + 1) / 2))) := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · obtain ⟨f⟩ := hbip
    let e := colorSplitEquiv f
    let A := {v : V // f v = 0}
    let B := {v : V // f v = 1}
    let K : SimpleGraph V := (completeBipartiteGraph A B).comap e
    have hGK : G ≤ K := le_completeBipartiteGraph_comap_colorSplitEquiv f
    have hmono : G.adjSpectralRadius ≤ K.adjSpectralRadius := adjSpectralRadius_mono hGK
    have hiso : K.adjSpectralRadius = (completeBipartiteGraph A B).adjSpectralRadius :=
      (Iso.comap e (completeBipartiteGraph A B)).adjSpectralRadius_eq
    have hcard : Fintype.card A + Fintype.card B = Fintype.card V := by
      rw [← Fintype.card_sum]
      exact (Fintype.card_congr e).symm
    have hmul : Fintype.card A * Fintype.card B ≤
        (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) :=
      mul_le_div_two_mul_add_one_div_two hcard
    have hmul_real : (Fintype.card A : ℝ) * (Fintype.card B : ℝ) ≤
        ((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hmul
    have hK_le : K.adjSpectralRadius ≤
        Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) := by
      rw [hiso, adjSpectralRadius_completeBipartiteGraph]
      exact Real.sqrt_le_sqrt hmul_real
    have hGK_rho : G.adjSpectralRadius = K.adjSpectralRadius :=
      le_antisymm hmono (heq ▸ hK_le)
    have hGK_eq : G = K := (hG.adjSpectralRadius_eq_iff_eq_of_le_left hGK).mp hGK_rho
    have hsqrt_eq : Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) =
        Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) := by
      rw [← adjSpectralRadius_completeBipartiteGraph, ← hiso, ← hGK_rho, heq]
    have hprod_real : (Fintype.card A : ℝ) * (Fintype.card B : ℝ) =
        ((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ) :=
      (Real.sqrt_inj (by positivity) (by positivity)).mp hsqrt_eq
    have hprod : Fintype.card A * Fintype.card B =
        (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) := by
      exact_mod_cast hprod_real
    have hparts := (mul_eq_div_two_mul_add_one_div_two_iff hcard).mp hprod
    have hG_iso_AB : G ≃g completeBipartiteGraph A B :=
      hGK_eq ▸ Iso.comap e (completeBipartiteGraph A B)
    rcases hparts with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact ⟨hG_iso_AB.trans (completeBipartiteGraphCongr
        (Fintype.equivFinOfCardEq hA) (Fintype.equivFinOfCardEq hB))⟩
    · exact ⟨(hG_iso_AB.trans (completeBipartiteGraphComm A B)).trans
        (completeBipartiteGraphCongr
          (Fintype.equivFinOfCardEq hB) (Fintype.equivFinOfCardEq hA))⟩
  · rw [φ.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph_fin]

/-- Equivalence between attaining the spectral radius of the balanced complete bipartite graph
`completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))` and being isomorphic to it, for any
connected finite bipartite simple graph on `n` vertices. -/
theorem Connected.adjSpectralRadius_eq_completeBipartiteGraph_iff_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel (completeBipartiteGraph (Fin (Fintype.card V / 2))
      (Fin ((Fintype.card V + 1) / 2))).Adj]
    (hG : G.Connected) (hbip : G.IsBipartite) :
    G.adjSpectralRadius =
      (completeBipartiteGraph (Fin (Fintype.card V / 2))
        (Fin ((Fintype.card V + 1) / 2))).adjSpectralRadius ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin (Fintype.card V / 2))
        (Fin ((Fintype.card V + 1) / 2))) := by
  rw [adjSpectralRadius_completeBipartiteGraph_fin]
  exact hG.adjSpectralRadius_eq_sqrt_div_two_mul_iff_nonempty_iso hbip

end BipartiteExtremal

/-! ### 3. Concrete `[Nontrivial]` Extremal and Sharpness Witnesses -/

section Witnesses

private lemma sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete extremal witness on `Fin 2 ⊕ Fin 2` (`4` vertices): the balanced complete bipartite
graph `K_{2,2}` attains the bipartite upper bound `√(2 · 2) = 2`. -/
theorem adjSpectralRadius_completeBipartiteGraph_fin_two_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).adjSpectralRadius = 2 := by
  rw [adjSpectralRadius_completeBipartiteGraph_fin]
  norm_num [sqrt_four]

/-- Concrete strict-inequality bipartite witness on `Fin 4`: the `4`-vertex path graph `pathGraph 4`
(`P₄`) is connected and bipartite with adjacency spectral radius strictly below the extremal bound
`2 = √(⌊4 / 2⌋ · ⌈4 / 2⌉)`. -/
theorem adjSpectralRadius_pathGraph_four_lt_two :
    (pathGraph 4).Connected ∧ (pathGraph 4).IsBipartite ∧
      (pathGraph 4).adjSpectralRadius < 2 := by
  classical
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hbip : (pathGraph 4).IsBipartite := IsBipartite.pathGraph 4
  have hle : (pathGraph 4).adjSpectralRadius ≤ 2 := by
    have h := hbip.adjSpectralRadius_le_sqrt_div_two_mul
    rw [Fintype.card_fin] at h
    norm_num [sqrt_four] at h
    exact h
  have hne : (pathGraph 4).adjSpectralRadius ≠ 2 := by
    intro heq
    have hsqrt : (pathGraph 4).adjSpectralRadius =
        Real.sqrt (((Fintype.card (Fin 4) / 2 : ℕ) : ℝ) *
          (((Fintype.card (Fin 4) + 1) / 2 : ℕ) : ℝ)) := by
      rw [Fintype.card_fin]
      norm_num [heq, sqrt_four]
    obtain ⟨φ⟩ := (hconn.adjSpectralRadius_eq_sqrt_div_two_mul_iff_nonempty_iso hbip).mp hsqrt
    have hdeg0 : (pathGraph 4).degree (0 : Fin 4) = 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hset : (pathGraph 4).neighborFinset (0 : Fin 4) = {1} := by
        ext v
        fin_cases v <;> simp [pathGraph_adj]
      rw [hset, Finset.card_singleton]
    have hdeg_phi : ∀ x : Fin (Fintype.card (Fin 4) / 2) ⊕ Fin ((Fintype.card (Fin 4) + 1) / 2),
        (completeBipartiteGraph (Fin (Fintype.card (Fin 4) / 2))
          (Fin ((Fintype.card (Fin 4) + 1) / 2))).degree x = 2 := by
      intro x
      rw [← card_neighborFinset_eq_degree]
      cases x with
      | inl a =>
        have hset : (completeBipartiteGraph (Fin (Fintype.card (Fin 4) / 2))
            (Fin ((Fintype.card (Fin 4) + 1) / 2))).neighborFinset (Sum.inl a) =
            Finset.univ.image Sum.inr := by
          ext y
          cases y <;> simp
        rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]
      | inr b =>
        have hset : (completeBipartiteGraph (Fin (Fintype.card (Fin 4) / 2))
            (Fin ((Fintype.card (Fin 4) + 1) / 2))).neighborFinset (Sum.inr b) =
            Finset.univ.image Sum.inl := by
          ext y
          cases y <;> simp
        rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]
    have hdeg_eq : (pathGraph 4).degree (0 : Fin 4) =
        (completeBipartiteGraph (Fin (Fintype.card (Fin 4) / 2))
          (Fin ((Fintype.card (Fin 4) + 1) / 2))).degree (φ 0) :=
      (φ.degree_eq 0).symm
    rw [hdeg0, hdeg_phi] at hdeg_eq
    omega
  exact ⟨hconn, hbip, hle.lt_of_ne hne⟩

/-- Sharpness witness showing bipartiteness is essential: on `Fin 3`, the triangle `K₃`
(`completeGraph (Fin 3)`) is non-bipartite and has adjacency spectral radius `2 > √2 =
√(⌊3 / 2⌋ · ⌈3 / 2⌉)`. -/
theorem completeGraph_fin_three_not_isBipartite_and_sqrt_lt_adjSpectralRadius :
    ¬ (completeGraph (Fin 3)).IsBipartite ∧
      Real.sqrt (((Fintype.card (Fin 3) / 2 : ℕ) : ℝ) *
        (((Fintype.card (Fin 3) + 1) / 2 : ℕ) : ℝ)) <
        (completeGraph (Fin 3)).adjSpectralRadius := by
  refine ⟨not_isBipartite_top_fin_three, ?_⟩
  rw [adjSpectralRadius_completeGraph_fin_three, Fintype.card_fin]
  norm_num [← sqrt_four]

end Witnesses

end SimpleGraph
