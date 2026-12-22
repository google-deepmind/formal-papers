/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Topology.Order.Compact

/-!
# Generalized Motzkin–Straus `t`-Clique Lagrangians on Finite Simple Graphs

This module develops the generalized Motzkin–Straus `t`-clique Lagrangian polynomial
`G.cliqueLagPoly t x = ∑ s ∈ G.cliqueFinset t, ∏ v ∈ s, x v` on finite simple graphs and proves,
under standard Lean axioms, that its maximum over the standard probability simplex
`Hypermatrix.probSimplex V` equals `Nat.choose G.cliqueNum t * (G.cliqueNum : ℝ)⁻¹ ^ t` whenever
`1 ≤ t ≤ G.cliqueNum` (and `0` identically when `G.cliqueNum < t`).

## Main declarations

- **Clique Lagrangian polynomial and basic API**: `SimpleGraph.cliqueLagPoly`,
  `SimpleGraph.cliqueLagPoly_def`, `SimpleGraph.cliqueLagPoly_apply`,
  `SimpleGraph.cliqueLagPoly_congr`, `SimpleGraph.continuous_cliqueLagPoly`,
  `SimpleGraph.cliqueLagPoly_nonneg`, `SimpleGraph.cliqueLagPoly_mono`,
  `SimpleGraph.cliqueLagPoly_zero`, `SimpleGraph.cliqueLagPoly_one`,
  `SimpleGraph.cliqueLagPoly_eq_zero_of_cliqueNum_lt`, `SimpleGraph.cliqueLagPoly_congr_iso`.
- **Generalized Motzkin–Straus theorem**: `SimpleGraph.cliqueLagPoly_le_choose_mul_inv_pow`,
  `SimpleGraph.exists_probSimplex_cliqueLagPoly_eq`,
  `SimpleGraph.isGreatest_cliqueLagPoly_probSimplex`,
  `SimpleGraph.sSup_cliqueLagPoly_probSimplex`.
- **Classical `t = 2` Motzkin–Straus specialization and witnesses**:
  `SimpleGraph.cliqueLagPoly_two_le_half_one_sub_inv`,
  `SimpleGraph.isGreatest_cliqueLagPoly_two_probSimplex`,
  `SimpleGraph.sSup_cliqueLagPoly_two_probSimplex`,
  `SimpleGraph.cliqueLagPoly_top_fin_three_uniform`,
  `SimpleGraph.sSup_cliqueLagPoly_top_fin_three`, `SimpleGraph.cliqueLagPoly_bot_fin_three_two`.

## References

* Jiang Zhou, Changjiang Bu, *Spectral characterizations of local structures of graphs and
  hypergraphs*, arXiv:2512.00896 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. The `t`-Clique Lagrangian Polynomial and Basic API -/

section CliqueLagPolyBasic

/-- The **`t`-clique Lagrangian polynomial** of a finite simple graph `G` evaluated at `x : V → ℝ`:
`G.cliqueLagPoly t x = ∑ s ∈ G.cliqueFinset t, ∏ v ∈ s, x v`. -/
def cliqueLagPoly {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (x : V → ℝ) : ℝ :=
  ∑ s ∈ G.cliqueFinset t, ∏ v ∈ s, x v

/-- Unapplied definitional equality for `SimpleGraph.cliqueLagPoly`. -/
theorem cliqueLagPoly_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    G.cliqueLagPoly t = fun x ↦ ∑ s ∈ G.cliqueFinset t, ∏ v ∈ s, x v := by
  rfl

/-- Pointwise evaluation formula for `SimpleGraph.cliqueLagPoly`. -/
theorem cliqueLagPoly_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (x : V → ℝ) :
    G.cliqueLagPoly t x = ∑ s ∈ G.cliqueFinset t, ∏ v ∈ s, x v := by
  rfl

/-- `SimpleGraph.cliqueLagPoly` is independent of the choice of decidability instances on `V`
and `G.Adj`. -/
theorem cliqueLagPoly_congr {V : Type*} [Fintype V] (d₁ d₂ : DecidableEq V)
    (G : SimpleGraph V) (r₁ r₂ : DecidableRel G.Adj) (t : ℕ) (x : V → ℝ) :
    @cliqueLagPoly V _ d₁ G r₁ t x = @cliqueLagPoly V _ d₂ G r₂ t x := by
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim r₁ r₂
  rfl

/-- For every finite simple graph `G` and `t : ℕ`, `x ↦ G.cliqueLagPoly t x` is continuous on
`V → ℝ`. -/
@[fun_prop]
theorem continuous_cliqueLagPoly {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) : Continuous (G.cliqueLagPoly t) := by
  rw [cliqueLagPoly_def]
  fun_prop

/-- On an entrywise nonnegative vector `x`, `G.cliqueLagPoly t x` is nonnegative. -/
theorem cliqueLagPoly_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ G.cliqueLagPoly t x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun v _ ↦ hx v

/-- Monotonicity of `cliqueLagPoly` under graph inclusion `G ≤ H` on entrywise nonnegative
vectors. -/
theorem cliqueLagPoly_mono {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (t : ℕ) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) : G.cliqueLagPoly t x ≤ H.cliqueLagPoly t x := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_)
    fun _ _ _ ↦ Finset.prod_nonneg fun v _ ↦ hx v
  rw [mem_cliqueFinset_iff] at hs ⊢
  exact hs.mono hGH

/-- At order `t = 0`, the clique Lagrangian polynomial is identically `1`. -/
@[simp]
theorem cliqueLagPoly_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) : G.cliqueLagPoly 0 x = 1 := by
  have hcf : G.cliqueFinset 0 = {∅} := by
    ext s
    simp [mem_cliqueFinset_iff, isNClique_zero]
  simp [cliqueLagPoly_apply, hcf]

/-- At order `t = 1`, `G.cliqueLagPoly 1 x` equals the coordinate sum `∑ v : V, x v`. -/
@[simp]
theorem cliqueLagPoly_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) : G.cliqueLagPoly 1 x = ∑ v : V, x v := by
  let f : V ↪ Finset V := ⟨fun v ↦ {v}, Finset.singleton_injective⟩
  have hcf : G.cliqueFinset 1 = Finset.univ.map f := by
    ext s
    simp only [mem_cliqueFinset_iff, isNClique_one, Finset.mem_map, Finset.mem_univ, true_and,
      f, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  rw [cliqueLagPoly_apply, hcf, Finset.sum_map]
  simp [f]

/-- When `G.cliqueNum < t`, `G` has no `t`-cliques, so `G.cliqueLagPoly t x = 0` identically. -/
theorem cliqueLagPoly_eq_zero_of_cliqueNum_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : G.cliqueNum < t) (x : V → ℝ) :
    G.cliqueLagPoly t x = 0 := by
  have hcf : G.cliqueFinset t = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rw [mem_cliqueFinset_iff] at hs
    have hle : #s ≤ G.cliqueNum := hs.isClique.card_le_cliqueNum
    have hcard : #s = t := hs.card_eq
    omega
  simp [cliqueLagPoly_apply, hcf]

/-- Graph isomorphism invariance of `cliqueLagPoly`: if `e : G ≃g H`, then
`G.cliqueLagPoly t (y ∘ e) = H.cliqueLagPoly t y`. -/
theorem cliqueLagPoly_congr_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (t : ℕ) (y : W → ℝ) :
    G.cliqueLagPoly t (y ∘ e) = H.cliqueLagPoly t y := by
  simp only [cliqueLagPoly_apply]
  refine Finset.sum_nbij' (Finset.map e.toEquiv.toEmbedding)
    (Finset.map e.symm.toEquiv.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_cliqueFinset_iff, isNClique_iff] at hs ⊢
    refine ⟨?_, by simp [hs.2]⟩
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding,
      RelIso.coe_fn_toEquiv] at ha hb
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    exact e.map_rel_iff.mpr (hs.1 ha' hb' fun h ↦ hab (congrArg e h))
  · intro s' hs'
    rw [mem_cliqueFinset_iff, isNClique_iff] at hs' ⊢
    refine ⟨?_, by simp [hs'.2]⟩
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding,
      RelIso.coe_fn_toEquiv] at ha hb
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    exact e.symm.map_rel_iff.mpr (hs'.1 ha' hb' fun h ↦ hab (congrArg e.symm h))
  · intro s _
    ext v
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨w, ⟨a, ha, rfl⟩, h⟩
      rw [← h, e.symm_apply_apply]
      exact ha
    · intro hv
      exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩
  · intro s' _
    ext w
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨v, ⟨a, ha, rfl⟩, h⟩
      rw [← h, e.apply_symm_apply]
      exact ha
    · intro hw
      exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
  · intro s _
    simp [Finset.prod_map]

end CliqueLagPolyBasic

/-! ### 2. Generalized Motzkin–Straus Theorem -/

section GeneralizedMotzkinStraus

private lemma isCompact_probSimplex (V : Type*) [Fintype V] :
    IsCompact (Hypermatrix.probSimplex V) := by
  have hClosed : IsClosed (Hypermatrix.probSimplex V) := by
    have heq : Hypermatrix.probSimplex V =
        (⋂ i : V, {x : V → ℝ | 0 ≤ x i}) ∩ {x : V → ℝ | ∑ i : V, x i = 1} := by
      ext x
      simp [Hypermatrix.mem_probSimplex]
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hSub : Hypermatrix.probSimplex V ⊆ Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx i _
    rw [Hypermatrix.mem_probSimplex] at hx
    exact ⟨hx.1 i, hx.2 ▸ Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)⟩
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hClosed hSub

private lemma nonempty_of_one_le_cliqueNum {V : Type*} {G : SimpleGraph V}
    (h : 1 ≤ G.cliqueNum) : Nonempty V := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h0 : G.cliqueNum = 0 := G.cliqueNum_of_isEmpty
  omega

private lemma cliqueLagPoly_clique_support {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} (hS : G.IsClique (S : Set V))
    {y : V → ℝ} (hy : ∀ v, v ∉ S → y v = 0) (t : ℕ) :
    G.cliqueLagPoly t y = ∑ s ∈ S.powersetCard t, ∏ v ∈ s, y v := by
  rw [cliqueLagPoly_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (G.cliqueFinset t) (fun s ↦ s ⊆ S)]
  have houtside : ∑ s ∈ (G.cliqueFinset t).filter (fun s ↦ ¬ s ⊆ S), ∏ v ∈ s, y v = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hnot : ¬ s ⊆ S := (Finset.mem_filter.mp hs).2
    rw [Finset.not_subset] at hnot
    obtain ⟨w, hws, hwS⟩ := hnot
    exact Finset.prod_eq_zero hws (hy w hwS)
  have hfilter : (G.cliqueFinset t).filter (fun s ↦ s ⊆ S) = S.powersetCard t := by
    ext s
    simp only [Finset.mem_filter, mem_cliqueFinset_iff, isNClique_iff, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hcard⟩, hsub⟩ ↦ ⟨hsub, hcard⟩,
      fun ⟨hsub, hcard⟩ ↦ ⟨⟨hS.subset (Finset.coe_subset.mpr hsub), hcard⟩, hsub⟩⟩
  rw [houtside, add_zero, hfilter]

private lemma cliqueLagPoly_affine_perturb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (x : V → ℝ) {u v : V} (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) (t : ℕ) (δ : ℝ) :
    let y : V → ℝ := fun w ↦ if w = u then x u + δ else if w = v then x v - δ else x w
    G.cliqueLagPoly t y = G.cliqueLagPoly t x + δ *
      ((∑ s ∈ G.cliqueFinset t, if u ∈ s then ∏ w ∈ s.erase u, x w else 0) -
       (∑ s ∈ G.cliqueFinset t, if v ∈ s then ∏ w ∈ s.erase v, x w else 0)) := by
  intro y
  have hsum_eq :
      (∑ s ∈ G.cliqueFinset t, ∏ w ∈ s, y w) =
        ∑ s ∈ G.cliqueFinset t,
          ((∏ w ∈ s, x w) + δ * ((if u ∈ s then ∏ w ∈ s.erase u, x w else 0) -
            (if v ∈ s then ∏ w ∈ s.erase v, x w else 0))) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [mem_cliqueFinset_iff] at hs
    have hnot_both : ¬ (u ∈ s ∧ v ∈ s) := fun ⟨hu, hv⟩ ↦ hnadj (hs.isClique hu hv huv)
    by_cases hu : u ∈ s
    · have hv : v ∉ s := fun hv ↦ hnot_both ⟨hu, hv⟩
      have hprod_erase : ∏ w ∈ s.erase u, y w = ∏ w ∈ s.erase u, x w := by
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
        have hwv : w ≠ v := fun h ↦ hv (h ▸ (Finset.mem_erase.mp hw).2)
        simp [y, hwu, hwv]
      rw [← Finset.mul_prod_erase s y hu, ← Finset.mul_prod_erase s x hu, hprod_erase]
      simp [y, hu, hv]
      ring
    · by_cases hv : v ∈ s
      · have hprod_erase : ∏ w ∈ s.erase v, y w = ∏ w ∈ s.erase v, x w := by
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hwu : w ≠ u := fun h ↦ hu (h ▸ (Finset.mem_erase.mp hw).2)
          simp [y, hwu, hwv]
        rw [← Finset.mul_prod_erase s y hv, ← Finset.mul_prod_erase s x hv, hprod_erase]
        simp [y, hu, hv, huv.symm]
        ring
      · have hprod_eq : ∏ w ∈ s, y w = ∏ w ∈ s, x w := by
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
          have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
          simp [y, hwu, hwv]
        simp [hprod_eq, hu, hv]
  simp only [cliqueLagPoly_apply, hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib]

private lemma probSimplex_perturb {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → ℝ} (hx : x ∈ Hypermatrix.probSimplex V) {u v : V} (huv : u ≠ v)
    {δ : ℝ} (hlo : -x u ≤ δ) (hhi : δ ≤ x v) :
    (fun w ↦ if w = u then x u + δ else if w = v then x v - δ else x w) ∈
      Hypermatrix.probSimplex V := by
  rw [Hypermatrix.mem_probSimplex] at hx ⊢
  refine ⟨fun w ↦ ?_, ?_⟩
  · by_cases hwu : w = u
    · subst hwu; simp; linarith
    · by_cases hwv : w = v
      · subst hwv; simp [huv.symm]; linarith
      · simp [hwu, hwv, hx.1 w]
  · have hrewrite : ∀ w : V,
        (if w = u then x u + δ else if w = v then x v - δ else x w) =
          x w + ((if w = u then δ else 0) + (if w = v then -δ else 0)) := fun w ↦ by
      by_cases hwu : w = u
      · subst hwu; simp [huv]
      · by_cases hwv : w = v
        · subst hwv; simp [huv.symm]; ring
        · simp [hwu, hwv]
    simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith [hx.2]

private lemma sum_powersetCard_equalize_sub {V : Type*} [DecidableEq V]
    (S : Finset V) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) {t : ℕ} (ht : 2 ≤ t)
    (x : V → ℝ) :
    let x' : V → ℝ := fun w ↦ if w = u ∨ w = v then (x u + x v) / 2 else x w
    (∑ s ∈ S.powersetCard t, ∏ w ∈ s, x' w) - (∑ s ∈ S.powersetCard t, ∏ w ∈ s, x w) =
      ((x u - x v) / 2) ^ 2 *
        ∑ r ∈ ((S.erase u).erase v).powersetCard (t - 2), ∏ w ∈ r, x w := by
  intro x'
  let P := S.powersetCard t
  let P11 := P.filter fun s ↦ u ∈ s ∧ v ∈ s
  let P10 := P.filter fun s ↦ u ∈ s ∧ v ∉ s
  let P01 := P.filter fun s ↦ u ∉ s ∧ v ∈ s
  let P00 := P.filter fun s ↦ u ∉ s ∧ v ∉ s
  have hsplit : ∀ f : Finset V → ℝ,
      ∑ s ∈ P, f s =
        (∑ s ∈ P11, f s) + ((∑ s ∈ P10, f s) + (∑ s ∈ P01, f s)) + (∑ s ∈ P00, f s) := by
    intro f
    have h1 := Finset.sum_filter_add_sum_filter_not P (fun s ↦ u ∈ s) f
    have h2 := Finset.sum_filter_add_sum_filter_not (P.filter fun s ↦ u ∈ s) (fun s ↦ v ∈ s) f
    have h3 := Finset.sum_filter_add_sum_filter_not (P.filter fun s ↦ u ∉ s) (fun s ↦ v ∈ s) f
    have hP11 : (P.filter fun s ↦ u ∈ s).filter (fun s ↦ v ∈ s) = P11 := by
      ext s; simp [P11, and_assoc]
    have hP10 : (P.filter fun s ↦ u ∈ s).filter (fun s ↦ v ∉ s) = P10 := by
      ext s; simp [P10, and_assoc]
    have hP01 : (P.filter fun s ↦ u ∉ s).filter (fun s ↦ v ∈ s) = P01 := by
      ext s; simp [P01, and_assoc]
    have hP00 : (P.filter fun s ↦ u ∉ s).filter (fun s ↦ v ∉ s) = P00 := by
      ext s; simp [P00, and_assoc]
    have hnotu : P.filter (fun s ↦ ¬ u ∈ s) = P.filter (fun s ↦ u ∉ s) := rfl
    rw [← h1, ← h2, hnotu, ← h3, hP11, hP10, hP01, hP00]
    ring
  have hP00_eq : ∑ s ∈ P00, ∏ w ∈ s, x' w = ∑ s ∈ P00, ∏ w ∈ s, x w := by
    refine Finset.sum_congr rfl fun s hs ↦ Finset.prod_congr rfl fun w hw ↦ ?_
    have hmem := (Finset.mem_filter.mp hs).2
    have hwu : w ≠ u := fun h ↦ hmem.1 (h ▸ hw)
    have hwv : w ≠ v := fun h ↦ hmem.2 (h ▸ hw)
    simp [x', hwu, hwv]
  have hP10_P01 : ∀ y : V → ℝ,
      ∑ s ∈ P01, ∏ w ∈ s, y w =
        ∑ s ∈ P10, y v * ∏ w ∈ s.erase u, y w := by
    intro y
    refine (Finset.sum_nbij' (fun s ↦ insert v (s.erase u)) (fun s ↦ insert u (s.erase v))
      ?_ ?_ ?_ ?_ ?_).symm
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsP, hsu, hsv⟩
      rcases Finset.mem_powersetCard.mp hsP with ⟨hsS, hsc⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨hv, Finset.Subset.trans (Finset.erase_subset _ _) hsS⟩
      · have hnot : v ∉ s.erase u := fun h ↦ hsv (Finset.mem_erase.mp h).2
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hsu]
        omega
      · simp [huv, Finset.mem_erase]
      · simp
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsP, hsu, hsv⟩
      rcases Finset.mem_powersetCard.mp hsP with ⟨hsS, hsc⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨hu, Finset.Subset.trans (Finset.erase_subset _ _) hsS⟩
      · have hnot : u ∉ s.erase v := fun h ↦ hsu (Finset.mem_erase.mp h).2
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hsv]
        omega
      · simp
      · simp [huv.symm, Finset.mem_erase]
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hsu, hsv⟩
      ext w
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hwv, rfl | ⟨hwu, hws⟩⟩)
        · exact hsu
        · contradiction
        · exact hws
      · intro hws
        by_cases hwu : w = u
        · exact Or.inl hwu
        · refine Or.inr ⟨fun hwv ↦ hsv (hwv ▸ hws), Or.inr ⟨hwu, hws⟩⟩
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hsu, hsv⟩
      ext w
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hwu, rfl | ⟨hwv, hws⟩⟩)
        · exact hsv
        · contradiction
        · exact hws
      · intro hws
        by_cases hwv : w = v
        · exact Or.inl hwv
        · refine Or.inr ⟨fun hwu ↦ hsu (hwu ▸ hws), Or.inr ⟨hwv, hws⟩⟩
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, _, hsv⟩
      have hnot : v ∉ s.erase u := fun h ↦ hsv (Finset.mem_erase.mp h).2
      rw [Finset.prod_insert hnot]
  have hP10_eq :
      (∑ s ∈ P10, ∏ w ∈ s, x' w) + (∑ s ∈ P01, ∏ w ∈ s, x' w) =
        (∑ s ∈ P10, ∏ w ∈ s, x w) + (∑ s ∈ P01, ∏ w ∈ s, x w) := by
    rw [hP10_P01 x', hP10_P01 x, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rcases Finset.mem_filter.mp hs with ⟨_, hsu, hsv⟩
    have hprod_erase : ∏ w ∈ s.erase u, x' w = ∏ w ∈ s.erase u, x w := by
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
      have hwv : w ≠ v := fun h ↦ hsv (h ▸ (Finset.mem_erase.mp hw).2)
      simp [x', hwu, hwv]
    rw [← Finset.mul_prod_erase s x' hsu, ← Finset.mul_prod_erase s x hsu, hprod_erase]
    have hxu' : x' u = (x u + x v) / 2 := by simp [x']
    have hxv' : x' v = (x u + x v) / 2 := by simp [x']
    rw [hxu', hxv']
    ring
  have hP11_sum : ∀ y : V → ℝ,
      ∑ s ∈ P11, ∏ w ∈ s, y w =
        (y u * y v) * ∑ r ∈ ((S.erase u).erase v).powersetCard (t - 2), ∏ w ∈ r, y w := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun s ↦ (s.erase u).erase v) (fun r ↦ insert u (insert v r))
      ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsP, hsu, hsv⟩
      rcases Finset.mem_powersetCard.mp hsP with ⟨hsS, hsc⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · exact Finset.erase_subset_erase _ (Finset.erase_subset_erase _ hsS)
      · have hv_mem : v ∈ s.erase u := Finset.mem_erase.mpr ⟨huv.symm, hsv⟩
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hsu, hsc]
        omega
    · intro r hr
      rcases Finset.mem_powersetCard.mp hr with ⟨hrS, hrc⟩
      have hru : u ∉ r := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hrS h)).2).1 rfl
      have hrv : v ∉ r := fun h ↦ (Finset.mem_erase.mp (hrS h)).1 rfl
      have hu_ins : u ∉ insert v r := by simp [huv, hru]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨hu, Finset.insert_subset_iff.mpr ⟨hv,
          Finset.Subset.trans hrS (Finset.Subset.trans (Finset.erase_subset _ _)
            (Finset.erase_subset _ _))⟩⟩
      · rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hrv, hrc]
        omega
      · simp
      · simp
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hsu, hsv⟩
      ext w
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨_, _, hws⟩)
        · exact hsu
        · exact hsv
        · exact hws
      · intro hws
        by_cases hwu : w = u
        · exact Or.inl hwu
        · by_cases hwv : w = v
          · exact Or.inr (Or.inl hwv)
          · exact Or.inr (Or.inr ⟨hwv, hwu, hws⟩)
    · intro r hr
      have hrS := (Finset.mem_powersetCard.mp hr).1
      have hru : u ∉ r := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hrS h)).2).1 rfl
      have hrv : v ∉ r := fun h ↦ (Finset.mem_erase.mp (hrS h)).1 rfl
      ext w
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hwv, hwu, rfl | rfl | hwr⟩
        · contradiction
        · contradiction
        · exact hwr
      · intro hwr
        exact ⟨fun hwv ↦ hrv (hwv ▸ hwr), fun hwu ↦ hru (hwu ▸ hwr), Or.inr (Or.inr hwr)⟩
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hsu, hsv⟩
      have hv_mem : v ∈ s.erase u := Finset.mem_erase.mpr ⟨huv.symm, hsv⟩
      rw [← Finset.mul_prod_erase s y hsu, ← Finset.mul_prod_erase (s.erase u) y hv_mem]
      ring
  have hP11_r_eq :
      ∑ r ∈ ((S.erase u).erase v).powersetCard (t - 2), ∏ w ∈ r, x' w =
        ∑ r ∈ ((S.erase u).erase v).powersetCard (t - 2), ∏ w ∈ r, x w := by
    refine Finset.sum_congr rfl fun r hr ↦ Finset.prod_congr rfl fun w hw ↦ ?_
    have hrS := (Finset.mem_powersetCard.mp hr).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp (hrS hw)).2).1
    have hwv : w ≠ v := (Finset.mem_erase.mp (hrS hw)).1
    simp [x', hwu, hwv]
  rw [hsplit (fun s ↦ ∏ w ∈ s, x' w), hsplit (fun s ↦ ∏ w ∈ s, x w), hP10_eq, hP00_eq,
    hP11_sum x', hP11_sum x, hP11_r_eq]
  have hxu' : x' u = (x u + x v) / 2 := by simp [x']
  have hxv' : x' v = (x u + x v) / 2 := by simp [x']
  rw [hxu', hxv']
  ring

private lemma choose_mul_inv_pow_eq_inv_factorial_mul_prod (k t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k) :
    (k.choose t : ℝ) * (k : ℝ)⁻¹ ^ t =
      (t.factorial : ℝ)⁻¹ * ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have htf_pos : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have hdesc : (t.factorial : ℝ) * (k.choose t : ℝ) =
      ∏ i ∈ Finset.range t, ((k : ℝ) - (i : ℝ)) := by
    have hnat : t.factorial * k.choose t = ∏ i ∈ Finset.range t, (k - i) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    rw [hcast]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := le_trans (Finset.mem_range.mp hi).le htk
    rw [Nat.cast_sub hik]
  have hprod_div :
      (∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) =
        (∏ i ∈ Finset.range t, ((k : ℝ) - (i : ℝ))) * (k : ℝ)⁻¹ ^ t := by
    have hterm : ∀ i ∈ Finset.range t,
        (1 - (i : ℝ) / (k : ℝ)) = ((k : ℝ) - (i : ℝ)) * (k : ℝ)⁻¹ := fun i _ ↦ by
      field_simp [hk_pos.ne']
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod_div, ← hdesc]
  field_simp [htf_pos.ne']

private lemma choose_mul_inv_pow_mono {k m t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hkm : k ≤ m) :
    (k.choose t : ℝ) * (k : ℝ)⁻¹ ^ t ≤ (m.choose t : ℝ) * (m : ℝ)⁻¹ ^ t := by
  rw [choose_mul_inv_pow_eq_inv_factorial_mul_prod k t ht htk,
    choose_mul_inv_pow_eq_inv_factorial_mul_prod m t ht (htk.trans hkm)]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) (by positivity)
  · intro i hi
    have hik : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (Finset.mem_range.mp hi).le htk)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hdiv : (i : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hik
    linarith
  · intro i hi
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hkm' : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
    have hdiv : (i : ℝ) / (m : ℝ) ≤ (i : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg i) hk_pos hkm'
    linarith

/-- **Generalized Motzkin–Straus `t`-clique Lagrangian inequality**: for any finite simple graph
`G`, any `1 ≤ t ≤ G.cliqueNum`, and any point `x` in the standard probability simplex
`Hypermatrix.probSimplex V`,
`G.cliqueLagPoly t x ≤ (G.cliqueNum.choose t : ℝ) * (G.cliqueNum : ℝ)⁻¹ ^ t`. -/
theorem cliqueLagPoly_le_choose_mul_inv_pow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (htw : t ≤ G.cliqueNum)
    {x : V → ℝ} (hx : x ∈ Hypermatrix.probSimplex V) :
    G.cliqueLagPoly t x ≤ (G.cliqueNum.choose t : ℝ) * (G.cliqueNum : ℝ)⁻¹ ^ t := by
  have hV : Nonempty V := nonempty_of_one_le_cliqueNum (ht.trans htw)
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [cliqueLagPoly_one, (Hypermatrix.mem_probSimplex.mp hx).2]
    have hw_ne : (G.cliqueNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Nat.choose_one_right, mul_inv_cancel₀ hw_ne]
  have hcomp : IsCompact (Hypermatrix.probSimplex V) := isCompact_probSimplex V
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hcomp.exists_isMaxOn ⟨x, hx⟩
    (G.continuous_cliqueLagPoly t).continuousOn
  let P : ℕ → Prop := fun k ↦
    ∃ y ∈ Hypermatrix.probSimplex V, IsMaxOn (G.cliqueLagPoly t) (Hypermatrix.probSimplex V) y ∧
      (Finset.univ.filter fun v ↦ 0 < y v).card = k
  have hP_ex : ∃ k, P k := ⟨_, x₀, hx₀_mem, hx₀_max, rfl⟩
  classical
  obtain ⟨y, hy_mem, hy_max, hy_card⟩ := Nat.find_spec hP_ex
  have hmin : ∀ z ∈ Hypermatrix.probSimplex V,
      IsMaxOn (G.cliqueLagPoly t) (Hypermatrix.probSimplex V) z →
      (Finset.univ.filter fun v ↦ 0 < y v).card ≤ (Finset.univ.filter fun v ↦ 0 < z v).card := by
    intro z hz hz_max
    rw [hy_card]
    exact Nat.find_min' hP_ex ⟨z, hz, hz_max, rfl⟩
  have hxy : G.cliqueLagPoly t x ≤ G.cliqueLagPoly t y := hy_max hx
  let S : Finset V := Finset.univ.filter fun v ↦ 0 < y v
  have hS_pos : ∀ v ∈ S, 0 < y v := fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hS_zero : ∀ v, v ∉ S → y v = 0 := fun v hv ↦ by
    have hy_nn : 0 ≤ y v := (Hypermatrix.mem_probSimplex.mp hy_mem).1 v
    have hnot : ¬ 0 < y v := fun hlt ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
    linarith
  have hS_ne : S.Nonempty := by
    by_contra hSe
    rw [Finset.not_nonempty_iff_eq_empty] at hSe
    have hsum : ∑ v : V, y v = 0 := Finset.sum_eq_zero fun v _ ↦ hS_zero v (by simp [hSe])
    have hsum1 := (Hypermatrix.mem_probSimplex.mp hy_mem).2
    linarith
  have hS_clique : G.IsClique (S : Set V) := by
    by_contra hncliq
    rw [not_isClique_iff] at hncliq
    rcases hncliq with ⟨⟨u, huS⟩, ⟨v, hvS⟩, huv_sub, hnadj⟩
    have huv : u ≠ v := fun h ↦ huv_sub (Subtype.ext h)
    have huS' : u ∈ S := huS
    have hvS' : v ∈ S := hvS
    have hxu : 0 < y u := hS_pos u huS'
    have hxv : 0 < y v := hS_pos v hvS'
    let Au : ℝ := ∑ s ∈ G.cliqueFinset t, if u ∈ s then ∏ w ∈ s.erase u, y w else 0
    let Av : ℝ := ∑ s ∈ G.cliqueFinset t, if v ∈ s then ∏ w ∈ s.erase v, y w else 0
    let z : ℝ → V → ℝ := fun δ w ↦ if w = u then y u + δ else if w = v then y v - δ else y w
    have hpert : ∀ δ : ℝ, G.cliqueLagPoly t (z δ) = G.cliqueLagPoly t y + δ * (Au - Av) :=
      fun δ ↦ cliqueLagPoly_affine_perturb y huv hnadj t δ
    rcases le_total Av Au with hAvu | hAuv
    · let δ := y v
      have hz_mem : z δ ∈ Hypermatrix.probSimplex V :=
        probSimplex_perturb hy_mem huv (by linarith) le_rfl
      have hz_ge : G.cliqueLagPoly t y ≤ G.cliqueLagPoly t (z δ) := by
        rw [hpert δ]
        exact le_add_of_nonneg_right (mul_nonneg hxv.le (sub_nonneg.mpr hAvu))
      have hz_max : IsMaxOn (G.cliqueLagPoly t) (Hypermatrix.probSimplex V) (z δ) :=
        fun w hw ↦ (hy_max hw).trans hz_ge
      have hz_supp : Finset.univ.filter (fun w ↦ 0 < z δ w) ⊆ S.erase v := by
        intro w hw
        have hwpos : 0 < z δ w := (Finset.mem_filter.mp hw).2
        have hwv : w ≠ v := by
          intro h
          have hz0 : z δ w = 0 := by rw [h]; simp [z, δ, huv.symm]
          linarith
        refine Finset.mem_erase.mpr ⟨hwv, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
        by_cases hwu : w = u
        · rw [hwu]; exact hxu
        · simpa [z, hwu, hwv] using hwpos
      have hcard_lt : (Finset.univ.filter fun w ↦ 0 < z δ w).card < S.card :=
        (Finset.card_le_card hz_supp).trans_lt (Finset.card_erase_lt_of_mem hvS')
      exact absurd (hmin (z δ) hz_mem hz_max) (not_le_of_gt hcard_lt)
    · let δ := -y u
      have hz_mem : z δ ∈ Hypermatrix.probSimplex V :=
        probSimplex_perturb hy_mem huv le_rfl (by linarith)
      have hz_ge : G.cliqueLagPoly t y ≤ G.cliqueLagPoly t (z δ) := by
        rw [hpert δ]
        have hnonneg : 0 ≤ δ * (Au - Av) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hAuv)
        exact le_add_of_nonneg_right hnonneg
      have hz_max : IsMaxOn (G.cliqueLagPoly t) (Hypermatrix.probSimplex V) (z δ) :=
        fun w hw ↦ (hy_max hw).trans hz_ge
      have hz_supp : Finset.univ.filter (fun w ↦ 0 < z δ w) ⊆ S.erase u := by
        intro w hw
        have hwpos : 0 < z δ w := (Finset.mem_filter.mp hw).2
        have hwu : w ≠ u := by
          intro h
          have hz0 : z δ w = 0 := by rw [h]; simp [z, δ]
          linarith
        refine Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
        by_cases hwv : w = v
        · rw [hwv]; exact hxv
        · simpa [z, hwu, hwv] using hwpos
      have hcard_lt : (Finset.univ.filter fun w ↦ 0 < z δ w).card < S.card :=
        (Finset.card_le_card hz_supp).trans_lt (Finset.card_erase_lt_of_mem huS')
      exact absurd (hmin (z δ) hz_mem hz_max) (not_le_of_gt hcard_lt)
  have hS_le_w : S.card ≤ G.cliqueNum := hS_clique.card_le_cliqueNum
  by_cases hSt : S.card < t
  · have hy_eq0 : G.cliqueLagPoly t y = 0 := by
      rw [cliqueLagPoly_clique_support hS_clique hS_zero t]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      exfalso
      have hs' := Finset.mem_powersetCard.mp hs
      have hle := Finset.card_le_card hs'.1
      omega
    exact hxy.trans (hy_eq0 ▸ by positivity)
  · have htS : t ≤ S.card := not_lt.mp hSt
    have hy_const : ∀ u ∈ S, ∀ v ∈ S, y u = y v := by
      intro u hu v hv
      by_contra hne
      have huv : u ≠ v := fun h ↦ hne (congrArg y h)
      let y' : V → ℝ := fun w ↦ if w = u ∨ w = v then (y u + y v) / 2 else y w
      have hy'_mem : y' ∈ Hypermatrix.probSimplex V := by
        rw [Hypermatrix.mem_probSimplex]
        refine ⟨fun w ↦ ?_, ?_⟩
        · by_cases hmem : w = u ∨ w = v
          · simp only [y', hmem, ite_true]
            linarith [(Hypermatrix.mem_probSimplex.mp hy_mem).1 u,
              (Hypermatrix.mem_probSimplex.mp hy_mem).1 v]
          · simp [y', hmem, (Hypermatrix.mem_probSimplex.mp hy_mem).1 w]
        · have hrewrite : ∀ w : V,
              y' w = y w + ((if w = u then (y v - y u) / 2 else 0) +
                (if w = v then (y u - y v) / 2 else 0)) := fun w ↦ by
            by_cases hwu : w = u
            · subst hwu; simp [y', huv]; ring
            · by_cases hwv : w = v
              · subst hwv; simp [y', huv.symm]; ring
              · simp [y', hwu, hwv]
          simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
          linarith [(Hypermatrix.mem_probSimplex.mp hy_mem).2]
      have hy'_zero : ∀ w, w ∉ S → y' w = 0 := fun w hw ↦ by
        have hwu : w ≠ u := fun h ↦ hw (h ▸ hu)
        have hwv : w ≠ v := fun h ↦ hw (h ▸ hv)
        simp [y', hwu, hwv, hS_zero w hw]
      have hdiff := sum_powersetCard_equalize_sub S hu hv huv ht2 y
      dsimp only at hdiff
      rw [← cliqueLagPoly_clique_support hS_clique hS_zero t,
        ← cliqueLagPoly_clique_support hS_clique hy'_zero t] at hdiff
      have hsub_card : t - 2 ≤ ((S.erase u).erase v).card := by
        have hv_mem : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu]
        omega
      obtain ⟨r₀, hr₀⟩ := Finset.powersetCard_nonempty.mpr hsub_card
      have hr₀_pos : 0 < ∏ w ∈ r₀, y w := by
        refine Finset.prod_pos fun w hw ↦ hS_pos w ?_
        have hr₀S := (Finset.mem_powersetCard.mp hr₀).1
        exact Finset.erase_subset _ _ (Finset.erase_subset _ _ (hr₀S hw))
      have hsum_pos : 0 < ∑ r ∈ ((S.erase u).erase v).powersetCard (t - 2), ∏ w ∈ r, y w := by
        refine lt_of_lt_of_le hr₀_pos ?_
        exact Finset.single_le_sum (f := fun r ↦ ∏ w ∈ r, y w)
          (fun r _ ↦ Finset.prod_nonneg fun w _ ↦ (Hypermatrix.mem_probSimplex.mp hy_mem).1 w) hr₀
      have hsq_pos : 0 < ((y u - y v) / 2) ^ 2 := by
        exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hne) two_ne_zero)
      have hlt : G.cliqueLagPoly t y < G.cliqueLagPoly t y' := by
        have hmul_pos := mul_pos hsq_pos hsum_pos
        linarith
      exact absurd (hy_max hy'_mem) (not_le_of_gt hlt)
    obtain ⟨u₀, hu₀⟩ := hS_ne
    have hsum_S : ∑ v ∈ S, y v = 1 := by
      have hsum1 := (Hypermatrix.mem_probSimplex.mp hy_mem).2
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ v ∈ S)] at hsum1
      have houtside : ∑ v ∈ Finset.univ.filter (fun v ↦ v ∉ S), y v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ hS_zero v (Finset.mem_filter.mp hv).2
      have hinside : Finset.univ.filter (fun v ↦ v ∈ S) = S := by ext v; simp
      rw [houtside, add_zero, hinside] at hsum1
      exact hsum1
    have hyu₀ : y u₀ = (S.card : ℝ)⁻¹ := by
      have hconst_sum : ∑ v ∈ S, y v = (S.card : ℝ) * y u₀ := by
        rw [Finset.sum_congr rfl fun v hv ↦ hy_const v hv u₀ hu₀, Finset.sum_const, nsmul_eq_mul]
      have hScard_ne : (S.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨u₀, hu₀⟩).ne'
      rw [hconst_sum] at hsum_S
      exact (eq_inv_of_mul_eq_one_right hsum_S)
    have hy_val : G.cliqueLagPoly t y = (S.card.choose t : ℝ) * (S.card : ℝ)⁻¹ ^ t := by
      rw [cliqueLagPoly_clique_support hS_clique hS_zero t]
      have hterm : ∀ s ∈ S.powersetCard t, ∏ v ∈ s, y v = (S.card : ℝ)⁻¹ ^ t := fun s hs ↦ by
        rcases Finset.mem_powersetCard.mp hs with ⟨hsS, hsc⟩
        rw [Finset.prod_congr rfl fun v hv ↦ (hy_const v (hsS hv) u₀ hu₀).trans hyu₀,
          Finset.prod_const, hsc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    exact hxy.trans (hy_val ▸ choose_mul_inv_pow_mono ht htS hS_le_w)

/-- Sharpness of the generalized Motzkin–Straus bound: for every `1 ≤ t ≤ G.cliqueNum`, the uniform
distribution on a maximum clique achieves `(G.cliqueNum.choose t : ℝ) * (G.cliqueNum : ℝ)⁻¹ ^ t`
on `Hypermatrix.probSimplex V`. -/
theorem exists_probSimplex_cliqueLagPoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (htw : t ≤ G.cliqueNum) :
    ∃ x ∈ Hypermatrix.probSimplex V,
      G.cliqueLagPoly t x = (G.cliqueNum.choose t : ℝ) * (G.cliqueNum : ℝ)⁻¹ ^ t := by
  classical
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  have hw_ne : (G.cliqueNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x : V → ℝ := fun v ↦ if v ∈ S then (G.cliqueNum : ℝ)⁻¹ else 0
  refine ⟨x, Hypermatrix.mem_probSimplex.mpr ⟨fun v ↦ by dsimp only [x]; split_ifs <;> positivity,
      ?_⟩, ?_⟩
  · simp only [x, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      hS.card_eq]
    exact mul_inv_cancel₀ hw_ne
  · have hzero : ∀ v, v ∉ S → x v = 0 := fun v hv ↦ by simp [x, hv]
    rw [cliqueLagPoly_clique_support hS.isClique hzero t]
    have hterm : ∀ s ∈ S.powersetCard t, ∏ v ∈ s, x v = (G.cliqueNum : ℝ)⁻¹ ^ t := fun s hs ↦ by
      rcases Finset.mem_powersetCard.mp hs with ⟨hsS, hsc⟩
      have hx_eq : ∀ v ∈ s, x v = (G.cliqueNum : ℝ)⁻¹ := fun v hv ↦ by simp [x, hsS hv]
      rw [Finset.prod_congr rfl hx_eq, Finset.prod_const, hsc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hS.card_eq,
      nsmul_eq_mul]

/-- Exact maximum characterization on the probability simplex: `(G.cliqueNum.choose t : ℝ) *
(G.cliqueNum : ℝ)⁻¹ ^ t` is the greatest value of `G.cliqueLagPoly t` on
`Hypermatrix.probSimplex V` whenever `1 ≤ t ≤ G.cliqueNum`. -/
theorem isGreatest_cliqueLagPoly_probSimplex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (htw : t ≤ G.cliqueNum) :
    IsGreatest (G.cliqueLagPoly t '' Hypermatrix.probSimplex V)
      ((G.cliqueNum.choose t : ℝ) * (G.cliqueNum : ℝ)⁻¹ ^ t) := by
  obtain ⟨x, hx_mem, hx_eq⟩ := exists_probSimplex_cliqueLagPoly_eq ht htw
  refine ⟨⟨x, hx_mem, hx_eq⟩, ?_⟩
  rintro _ ⟨y, hy_mem, rfl⟩
  exact cliqueLagPoly_le_choose_mul_inv_pow ht htw hy_mem

/-- Supremum formula for the `t`-clique Lagrangian polynomial over `Hypermatrix.probSimplex V`:
for `1 ≤ t ≤ G.cliqueNum`,
`sSup (G.cliqueLagPoly t '' Hypermatrix.probSimplex V) =
(G.cliqueNum.choose t : ℝ) * (G.cliqueNum : ℝ)⁻¹ ^ t`. -/
theorem sSup_cliqueLagPoly_probSimplex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (htw : t ≤ G.cliqueNum) :
    sSup (G.cliqueLagPoly t '' Hypermatrix.probSimplex V) =
      (G.cliqueNum.choose t : ℝ) * (G.cliqueNum : ℝ)⁻¹ ^ t :=
  (isGreatest_cliqueLagPoly_probSimplex G ht htw).csSup_eq

end GeneralizedMotzkinStraus

/-! ### 3. Classical `t = 2` Motzkin–Straus Specialization and Concrete Witnesses -/

section MotzkinStrausTwoAndWitnesses

private lemma choose_two_mul_inv_sq (k : ℕ) (hk : 1 ≤ k) :
    (k.choose 2 : ℝ) * (k : ℝ)⁻¹ ^ 2 = (1 - (k : ℝ)⁻¹) / 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2 : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    have hnat : 2 * k.choose 2 = k * (k - 1) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose k 2
      rw [Nat.descFactorial_eq_prod_range] at h
      simp [Finset.prod_range_succ, Nat.factorial_two] at h
      exact h.symm
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [hk] at hcast
    exact hcast
  have hchoose : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by linarith
  rw [hchoose]
  field_simp [hk_pos.ne']

/-- Classical `t = 2` Motzkin–Straus bound via `cliqueLagPoly 2`: for every nonempty finite simple
graph `G` and every `x ∈ Hypermatrix.probSimplex V`,
`G.cliqueLagPoly 2 x ≤ (1 - (G.cliqueNum : ℝ)⁻¹) / 2`. -/
theorem cliqueLagPoly_two_le_half_one_sub_inv {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx : x ∈ Hypermatrix.probSimplex V) :
    G.cliqueLagPoly 2 x ≤ (1 - (G.cliqueNum : ℝ)⁻¹) / 2 := by
  have hw1 : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero (G.cliqueNum_ne_zero_of_finite)
  by_cases hw2 : 2 ≤ G.cliqueNum
  · exact (cliqueLagPoly_le_choose_mul_inv_pow (by decide) hw2 hx).trans_eq
      (choose_two_mul_inv_sq G.cliqueNum hw1)
  · have hw_eq : G.cliqueNum = 1 := by omega
    rw [G.cliqueLagPoly_eq_zero_of_cliqueNum_lt (by omega : G.cliqueNum < 2) x, hw_eq]
    norm_num

/-- Greatest-value characterization for the `t = 2` clique Lagrangian on `Hypermatrix.probSimplex V`
for every nonempty finite simple graph `G`. -/
theorem isGreatest_cliqueLagPoly_two_probSimplex {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGreatest (G.cliqueLagPoly 2 '' Hypermatrix.probSimplex V)
      ((1 - (G.cliqueNum : ℝ)⁻¹) / 2) := by
  have hw1 : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero (G.cliqueNum_ne_zero_of_finite)
  by_cases hw2 : 2 ≤ G.cliqueNum
  · simpa only [choose_two_mul_inv_sq G.cliqueNum hw1] using
      isGreatest_cliqueLagPoly_probSimplex G (by decide) hw2
  · have hw_eq : G.cliqueNum = 1 := by omega
    have hpt : (fun _ : V ↦ (Fintype.card V : ℝ)⁻¹) ∈ Hypermatrix.probSimplex V := by
      rw [Hypermatrix.mem_probSimplex]
      refine ⟨fun _ ↦ by positivity, ?_⟩
      simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
    refine ⟨⟨fun _ ↦ (Fintype.card V : ℝ)⁻¹, hpt, ?_⟩, ?_⟩
    · rw [G.cliqueLagPoly_eq_zero_of_cliqueNum_lt (by omega) _, hw_eq]; norm_num
    · rintro _ ⟨y, hy, rfl⟩
      exact cliqueLagPoly_two_le_half_one_sub_inv hy

/-- Supremum formula for the `t = 2` clique Lagrangian on `Hypermatrix.probSimplex V` for every
nonempty finite simple graph `G`. -/
theorem sSup_cliqueLagPoly_two_probSimplex {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    sSup (G.cliqueLagPoly 2 '' Hypermatrix.probSimplex V) = (1 - (G.cliqueNum : ℝ)⁻¹) / 2 :=
  (isGreatest_cliqueLagPoly_two_probSimplex G).csSup_eq

/-- Concrete non-vacuity and sharpness witness on `K₃ = (⊤ : SimpleGraph (Fin 3))`: the uniform
simplex point `x _ = 1 / 3` lies in `Hypermatrix.probSimplex (Fin 3)` and achieves
`(⊤ : SimpleGraph (Fin 3)).cliqueLagPoly 2 x = 1 / 3`. -/
theorem cliqueLagPoly_top_fin_three_uniform :
    (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) ∈ Hypermatrix.probSimplex (Fin 3) ∧
      (⊤ : SimpleGraph (Fin 3)).cliqueLagPoly 2 (fun _ ↦ (3 : ℝ)⁻¹) = 1 / 3 := by
  refine ⟨Hypermatrix.mem_probSimplex.mpr ⟨fun _ ↦ by norm_num, by norm_num⟩, ?_⟩
  have hcf : (⊤ : SimpleGraph (Fin 3)).cliqueFinset 2 =
      Finset.univ.powersetCard 2 := by
    ext s
    simp [mem_cliqueFinset_iff, isNClique_iff, IsClique.top]
  rw [cliqueLagPoly_apply, hcf]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
      ∏ _v ∈ s, (3 : ℝ)⁻¹ = (3 : ℝ)⁻¹ ^ 2 := fun s hs ↦ by
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- Exact supremum on `K₃ = (⊤ : SimpleGraph (Fin 3))` for `t = 2`:
`sSup ((⊤ : SimpleGraph (Fin 3)).cliqueLagPoly 2 '' Hypermatrix.probSimplex (Fin 3)) = 1 / 3`. -/
theorem sSup_cliqueLagPoly_top_fin_three :
    sSup ((⊤ : SimpleGraph (Fin 3)).cliqueLagPoly 2 '' Hypermatrix.probSimplex (Fin 3)) =
      1 / 3 := by
  have hw : (⊤ : SimpleGraph (Fin 3)).cliqueNum = 3 := by simp
  have h := sSup_cliqueLagPoly_probSimplex (⊤ : SimpleGraph (Fin 3)) (t := 2)
    (by decide) (by rw [hw]; decide)
  rw [hw] at h
  norm_num at h
  exact h

/-- Edge-case witness when `G.cliqueNum < t`: on the edgeless graph `(⊥ : SimpleGraph (Fin 3))`
(`cliqueNum = 1`), the `2`-clique Lagrangian vanishes identically. -/
theorem cliqueLagPoly_bot_fin_three_two (x : Fin 3 → ℝ) :
    (⊥ : SimpleGraph (Fin 3)).cliqueLagPoly 2 x = 0 :=
  cliqueLagPoly_eq_zero_of_cliqueNum_lt (⊥ : SimpleGraph (Fin 3)) (by simp) x

end MotzkinStrausTwoAndWitnesses

end SimpleGraph
