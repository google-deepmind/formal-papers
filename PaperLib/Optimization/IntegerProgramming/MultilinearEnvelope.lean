/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.McCormickEnvelope
public import PaperLib.Optimization.IntegerProgramming.MultilinearGrid
public import Mathlib.Data.EReal.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyhedral Marginal Envelopes, McCormick Equivalence, and Extended-Real Infima

Reusable polyhedral and mixed-integer optimization infrastructure for marginal convex-hull
relaxations of multilinear tensor-product weights over rectangular breakpoint grids:

1. **Product factorization vs. marginal constraints**: `IsProdFactorization`
   (`λ_k = ∏ j, ξ j (k j)`), `IsMarginalConstraints` (`ξ j i = ∑_{k j = i} λ_k`), proof that
   normalized `prodWeights` satisfy `IsMarginalConstraints`, axis-sum marginal invariance
   (`∑ k, λ_k = ∑ i, ξ j i`), automatic nonnegativity and `[0, 1]` bounds on `ξ`, and the exact
   sparsity bound `{k | λ_k ≠ 0}.ncard ≤ 2 ^ n` under per-axis `SOS2` constraints.
2. **Convex hull characterization and bivariate McCormick equivalence**: `multilinearVertexPair`,
   `marginalFace`, `marginalCellFace`, proving `convexHull ℝ (Set.range multilinearVertexPair) =
   marginalFace` and its cell-restricted refinement `convexHull ℝ ... = marginalCellFace` for every
   binary selector `ζ`, together with `IsMcCormickOn` (factored onto `Optimization.mccormickUnder`
   and `Optimization.mccormickOver` from `PaperLib.Optimization.Convex.McCormickEnvelope`),
   `isMcCormickProduct_iff_isMcCormickOn`, and the exact equivalence
   `isMcCormickOn_iff_exists_marginal` on arbitrary `2 × 2` grid cells `[a₀, b₀] × [a₁, b₁]`.
3. **Extended-real infimal value API (`erealInf`)**: universe-polymorphic extended-real infima on
   `EReal` (`⊤` = empty/infeasible, `⊥` = unbounded below, finite coercion at global minimizers,
   pushforward monotonicity, and bridge to real `sInf`).
4. **Non-vacuity and separation witness**: explicit `2 × 2` `(ξ, λ)` pair satisfying
   `IsMarginalConstraints` and `SOS2` while violating `IsProdFactorization`.

## Main declarations

- **Factorization & marginal sparsity**: `IsProdFactorization`, `isProdFactorization_def`,
  `isProdFactorization_iff`, `IsMarginalConstraints`, `isMarginalConstraints_def`,
  `isMarginalConstraints_iff`, `isMarginalConstraints_prodWeights`,
  `IsMarginalConstraints.sum_lam_eq_sum_axis`, `IsMarginalConstraints.sum_lam_eq_one`,
  `IsMarginalConstraints.nonneg_xi_of_nonneg_lam`, `IsMarginalConstraints.isUnitIntervalVec_xi`,
  `IsMarginalConstraints.ncard_support_le_two_pow`.
- **Convex hull & McCormick envelopes**: `multilinearVertexPair`, `marginalFace`,
  `marginalCellFace`, `convexHull_multilinearVertexPair_eq_marginalFace`,
  `convexHull_multilinearCellVertexPair_eq_marginalCellFace`, `IsMcCormickOn`,
  `isMcCormickOn_def`, `isMcCormickOn_iff`, `isMcCormickProduct_iff_isMcCormickOn`,
  `IsMcCormickOn.of_mul`, `isMcCormickOn_iff_exists_marginal`.
- **Extended-real infima**: `erealInf`, `erealInf_def`, `erealInf_empty`, `erealInf_eq_top_iff`,
  `erealInf_eq_bot_iff`, `erealInf_le`, `le_erealInf`, `erealInf_eq_coe_of_isMinOn`,
  `erealInf_le_erealInf_of_subset`, `erealInf_le_erealInf_of_map`, `erealInf_eq_coe_sInf`,
  `exists_nontrivial_marginalConstraints_not_isProdFactorization`.

## References

* Bruno Machado Pacheco, Pedro Marcolin Antunes, Eduardo Camponogara, Laio Oriel Seman, Vinícius
  Ramos Rosa, et al., *A relax-fix-and-exclude algorithm for an MINLP problem with multilinear
  interpolations*, arXiv:2502.21249 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization.MultilinearInterp

/-! ### 1. Product factorization, marginal constraints, and `2^n` sparsity -/

section Marginals

/-- Product factorization constraint `λ_k = ∏ j, ξ j (k j)` linking per-axis barycentric
weights `ξ` to joint vertex weights `lam`. -/
def IsProdFactorization {n : ℕ} {dims : Fin n → ℕ}
    (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (lam : MultiIdx dims → ℝ) : Prop :=
  ∀ k : MultiIdx dims, lam k = prodWeights ξ k

/-- Definitional equality for `IsProdFactorization`. -/
lemma isProdFactorization_def {n : ℕ} {dims : Fin n → ℕ}
    (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (lam : MultiIdx dims → ℝ) :
    IsProdFactorization ξ lam = (∀ k : MultiIdx dims, lam k = prodWeights ξ k) :=
  by rfl

@[simp, grind =]
lemma isProdFactorization_iff {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ} :
    IsProdFactorization ξ lam ↔ ∀ k : MultiIdx dims, lam k = prodWeights ξ k :=
  by rfl

/-- `prodWeights ξ` satisfies `IsProdFactorization ξ`. -/
theorem isProdFactorization_prodWeights {n : ℕ} {dims : Fin n → ℕ}
    (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    IsProdFactorization ξ (prodWeights ξ) :=
  fun _ ↦ rfl

/-- Marginal sum constraints `ξ j i = ∑_{k : k j = i} λ_k` forming the polyhedral relaxation of
`IsProdFactorization`. -/
def IsMarginalConstraints {n : ℕ} {dims : Fin n → ℕ}
    (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (lam : MultiIdx dims → ℝ) : Prop :=
  ∀ (j : Fin n) (i : Fin (dims j + 1)),
    ξ j i = ∑ k ∈ Finset.univ.filter (fun k : MultiIdx dims ↦ k j = i), lam k

/-- Definitional equality for `IsMarginalConstraints`. -/
lemma isMarginalConstraints_def {n : ℕ} {dims : Fin n → ℕ}
    (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (lam : MultiIdx dims → ℝ) :
    IsMarginalConstraints ξ lam =
      (∀ (j : Fin n) (i : Fin (dims j + 1)),
        ξ j i = ∑ k ∈ Finset.univ.filter (fun k : MultiIdx dims ↦ k j = i), lam k) :=
  by rfl

@[simp, grind =]
lemma isMarginalConstraints_iff {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ} :
    IsMarginalConstraints ξ lam ↔
      ∀ (j : Fin n) (i : Fin (dims j + 1)),
        ξ j i = ∑ k ∈ Finset.univ.filter (fun k : MultiIdx dims ↦ k j = i), lam k :=
  by rfl

/-- Any per-axis weights `ξ` summing to `1` along each coordinate generate `prodWeights ξ`
satisfying `IsMarginalConstraints ξ (prodWeights ξ)`. -/
theorem isMarginalConstraints_prodWeights {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hsum : ∀ j, ∑ i : Fin (dims j + 1), ξ j i = 1) :
    IsMarginalConstraints ξ (prodWeights ξ) := by
  intro j₀ i₀
  let ind : Fin (dims j₀ + 1) → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have hcoord : ∑ k : MultiIdx dims, prodWeights ξ k * ind (k j₀) =
      ∑ i : Fin (dims j₀ + 1), ξ j₀ i * ind i :=
    sum_prodWeights_mul_coord hsum j₀ ind
  have hlhs : ∑ k ∈ Finset.univ.filter (fun k : MultiIdx dims ↦ k j₀ = i₀), prodWeights ξ k =
      ∑ k : MultiIdx dims, prodWeights ξ k * ind (k j₀) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [ind]
    split_ifs <;> simp
  have hrhs : ∑ i : Fin (dims j₀ + 1), ξ j₀ i * ind i = ξ j₀ i₀ := by
    simp [ind]
  rw [hlhs, hcoord, hrhs]

/-- Under `IsMarginalConstraints ξ lam`, the total weight `∑ k, lam k` equals every axis sum
`∑ i, ξ j i`. -/
theorem IsMarginalConstraints.sum_lam_eq_sum_axis {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    (hmarg : IsMarginalConstraints ξ lam) (j : Fin n) :
    ∑ k : MultiIdx dims, lam k = ∑ i : Fin (dims j + 1), ξ j i := by
  have hfib : (∑ i : Fin (dims j + 1),
      ∑ k ∈ Finset.univ.filter (fun k : MultiIdx dims ↦ k j = i), lam k) =
      ∑ k : MultiIdx dims, lam k :=
    Finset.sum_fiberwise Finset.univ (fun k : MultiIdx dims ↦ k j) lam
  rw [← hfib]
  exact Finset.sum_congr rfl fun i _ ↦ (hmarg j i).symm

/-- When `0 < n`, `IsMarginalConstraints ξ lam` together with normalized axis sums implies
`∑ k, lam k = 1`. -/
theorem IsMarginalConstraints.sum_lam_eq_one {n : ℕ} (hn : 0 < n) {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    (hmarg : IsMarginalConstraints ξ lam) (hsum : ∀ j, ∑ i : Fin (dims j + 1), ξ j i = 1) :
    ∑ k : MultiIdx dims, lam k = 1 := by
  let j₀ : Fin n := ⟨0, hn⟩
  rw [hmarg.sum_lam_eq_sum_axis j₀, hsum j₀]

/-- Nonnegativity of `lam` propagates to nonnegativity of `ξ` under `IsMarginalConstraints`. -/
theorem IsMarginalConstraints.nonneg_xi_of_nonneg_lam {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    (hmarg : IsMarginalConstraints ξ lam) (hlam : ∀ k, 0 ≤ lam k) (j : Fin n)
    (i : Fin (dims j + 1)) :
    0 ≤ ξ j i := by
  rw [hmarg j i]
  exact Finset.sum_nonneg fun k _ ↦ hlam k

/-- Under `IsMarginalConstraints`, nonnegative `lam`, and axis normalization `∑ i, ξ j i = 1`,
every axis vector `ξ j` lies in `[0, 1]^(dims j + 1)`. -/
theorem IsMarginalConstraints.isUnitIntervalVec_xi {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    (hmarg : IsMarginalConstraints ξ lam) (hlam : ∀ k, 0 ≤ lam k)
    (hsum : ∀ j, ∑ i : Fin (dims j + 1), ξ j i = 1) (j : Fin n) :
    IsUnitIntervalVec (ξ j) := by
  intro i
  refine ⟨hmarg.nonneg_xi_of_nonneg_lam hlam j i, ?_⟩
  rw [← hsum j]
  exact Finset.single_le_sum (fun i' _ ↦ hmarg.nonneg_xi_of_nonneg_lam hlam j i')
    (Finset.mem_univ i)

/-- If `ξ j (k j) = 0` and `lam` is nonnegative with marginal constraints, then `lam k = 0`. -/
theorem IsMarginalConstraints.eq_zero_of_xi_eq_zero {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    (hmarg : IsMarginalConstraints ξ lam) (hlam : ∀ k, 0 ≤ lam k)
    {k : MultiIdx dims} {j : Fin n} (hj : ξ j (k j) = 0) :
    lam k = 0 := by
  have hle : lam k ≤ ξ j (k j) := by
    rw [hmarg j (k j)]
    exact Finset.single_le_sum (fun r _ ↦ hlam r)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩)
  linarith [hlam k]

/-- Sparsity bound: under `IsMarginalConstraints ξ lam`, `0 ≤ lam`, and per-axis `SOS2`
constraints `∀ j, IsSOS2 (ξ j)`, at most `2 ^ n` joint weights `lam k` can be nonzero. -/
theorem IsMarginalConstraints.ncard_support_le_two_pow {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    (hmarg : IsMarginalConstraints ξ lam) (hlam : ∀ k, 0 ≤ lam k)
    (hsos : ∀ j : Fin n, IsSOS2 (ξ j)) :
    {k : MultiIdx dims | lam k ≠ 0}.ncard ≤ 2 ^ n := by
  classical
  let suppAxis (j : Fin n) : Finset (Fin (dims j + 1)) :=
    Finset.univ.filter fun i ↦ ξ j i ≠ 0
  have hcardAxis (j : Fin n) : (suppAxis j).card ≤ 2 := by
    have heq : (suppAxis j : Set (Fin (dims j + 1))) = {i : Fin (dims j + 1) | ξ j i ≠ 0} := by
      ext i; simp [suppAxis]
    have hnc := (hsos j).ncard_support_le_two
    rw [← heq, Set.ncard_coe_finset] at hnc
    exact hnc
  let boxSupp : Finset (MultiIdx dims) :=
    Finset.univ.filter fun k : MultiIdx dims ↦ ∀ j : Fin n, k j ∈ suppAxis j
  have hsub : {k : MultiIdx dims | lam k ≠ 0} ⊆ (boxSupp : Set (MultiIdx dims)) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ k, fun j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ (k j), ?_⟩⟩
    intro hz
    exact hk (hmarg.eq_zero_of_xi_eq_zero hlam hz)
  have hboxEq : boxSupp = Fintype.piFinset suppAxis := by
    ext k; simp [boxSupp]
  have hboxCard : boxSupp.card ≤ 2 ^ n := by
    rw [hboxEq, Fintype.card_piFinset]
    calc
      ∏ j : Fin n, (suppAxis j).card ≤ ∏ _ : Fin n, 2 :=
        Finset.prod_le_prod fun j _ ↦ hcardAxis j
      _ = 2 ^ n := by simp
  exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (by simpa using hboxCard)

end Marginals

/-! ### 2. Convex hull of multilinear vertices and bivariate McCormick equivalence -/

section ConvexHullAndMcCormick

/-- Vertex `(ξ, lam)` pair associated with multi-index `ι : MultiIdx dims` in the
`(ξ, lam)` product space. -/
def multilinearVertexPair {n : ℕ} {dims : Fin n → ℕ} (ι : MultiIdx dims) :
    (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) :=
  (fun j ↦ Pi.single (ι j) 1, Pi.single ι 1)

/-- Definitional equality for `multilinearVertexPair`. -/
lemma multilinearVertexPair_def {n : ℕ} {dims : Fin n → ℕ} (ι : MultiIdx dims) :
    multilinearVertexPair ι = (fun j ↦ Pi.single (ι j) 1, Pi.single ι 1) :=
  by rfl

@[simp, grind =]
lemma multilinearVertexPair_fst {n : ℕ} {dims : Fin n → ℕ} (ι : MultiIdx dims) (j : Fin n) :
    (multilinearVertexPair ι).1 j = Pi.single (ι j) 1 :=
  by rfl

@[simp, grind =]
lemma multilinearVertexPair_snd {n : ℕ} {dims : Fin n → ℕ} (ι : MultiIdx dims) :
    (multilinearVertexPair ι).2 = Pi.single ι 1 :=
  by rfl

/-- Polyhedral marginal face `{ (ξ, lam) | 0 ≤ lam ∧ ∑ lam = 1 ∧ IsMarginalConstraints ξ lam }`. -/
def marginalFace {n : ℕ} (dims : Fin n → ℕ) :
    Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ)) :=
  {p | (∀ k, 0 ≤ p.2 k) ∧ (∑ k, p.2 k = 1) ∧ IsMarginalConstraints p.1 p.2}

/-- Definitional equality for `marginalFace`. -/
lemma marginalFace_def {n : ℕ} (dims : Fin n → ℕ) :
    marginalFace dims =
      {p | (∀ k, 0 ≤ p.2 k) ∧ (∑ k, p.2 k = 1) ∧ IsMarginalConstraints p.1 p.2} :=
  by rfl

@[simp, grind =]
lemma mem_marginalFace_iff {n : ℕ} {dims : Fin n → ℕ}
    {p : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ)} :
    p ∈ marginalFace dims ↔
      (∀ k, 0 ≤ p.2 k) ∧ (∑ k, p.2 k = 1) ∧ IsMarginalConstraints p.1 p.2 :=
  by rfl

/-- Cell-restricted polyhedral marginal face cut out by `∀ j, p.1 j ≤ ζ j`. -/
def marginalCellFace {n : ℕ} (dims : Fin n → ℕ)
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ)) :=
  {p | p ∈ marginalFace dims ∧ ∀ j : Fin n, p.1 j ≤ ζ j}

/-- Definitional equality for `marginalCellFace`. -/
lemma marginalCellFace_def {n : ℕ} (dims : Fin n → ℕ)
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    marginalCellFace dims ζ = {p | p ∈ marginalFace dims ∧ ∀ j : Fin n, p.1 j ≤ ζ j} :=
  by rfl

@[simp, grind =]
lemma mem_marginalCellFace_iff {n : ℕ} {dims : Fin n → ℕ}
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {p : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ)} :
    p ∈ marginalCellFace dims ζ ↔ p ∈ marginalFace dims ∧ ∀ j : Fin n, p.1 j ≤ ζ j :=
  by rfl

/-- Convexity of `marginalFace dims`. -/
theorem convex_marginalFace {n : ℕ} (dims : Fin n → ℕ) : Convex ℝ (marginalFace dims) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_marginalFace_iff] at hp₁ hp₂ ⊢
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hp₁.1 k)) (mul_nonneg hb (hp₂.1 k)), ?_, ?_⟩
  · change (∑ k : MultiIdx dims, (a * p₁.2 k + b * p₂.2 k)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp₁.2.1, hp₂.2.1]
    linarith
  · intro j i
    change a * p₁.1 j i + b * p₂.1 j i =
      ∑ k ∈ Finset.univ.filter (fun k : MultiIdx dims ↦ k j = i), (a * p₁.2 k + b * p₂.2 k)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp₁.2.2 j i, hp₂.2.2 j i]

/-- Convexity of `marginalCellFace dims ζ`. -/
theorem convex_marginalCellFace {n : ℕ} (dims : Fin n → ℕ)
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) : Convex ℝ (marginalCellFace dims ζ) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_marginalCellFace_iff] at hp₁ hp₂ ⊢
  refine ⟨convex_marginalFace dims hp₁.1 hp₂.1 ha hb hab, fun j i ↦ ?_⟩
  change a * p₁.1 j i + b * p₂.1 j i ≤ ζ j i
  calc
    a * p₁.1 j i + b * p₂.1 j i ≤ a * ζ j i + b * ζ j i :=
      add_le_add (mul_le_mul_of_nonneg_left (hp₁.2 j i) ha)
        (mul_le_mul_of_nonneg_left (hp₂.2 j i) hb)
    _ = ζ j i := by rw [← add_mul, hab, one_mul]

private lemma multilinearVertexPair_mem_marginalFace {n : ℕ} {dims : Fin n → ℕ}
    (ι : MultiIdx dims) :
    multilinearVertexPair ι ∈ marginalFace dims := by
  rw [mem_marginalFace_iff]
  refine ⟨fun k ↦ ?_, ?_, fun j i ↦ ?_⟩
  · by_cases hk : k = ι
    · subst hk; simp
    · simp [hk]
  · rw [multilinearVertexPair_snd, Finset.sum_eq_single ι]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ ι) hmem
  · by_cases hij : ι j = i
    · rw [multilinearVertexPair_fst, hij, Pi.single_eq_same]
      symm
      rw [Finset.sum_eq_single ι]
      · simp
      · intro k _ hk; simp [hk]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ι, hij⟩) hnot
    · rw [multilinearVertexPair_fst, Pi.single_eq_of_ne (Ne.symm hij)]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k j = i := (Finset.mem_filter.mp hk).2
      have hne : k ≠ ι := fun heq ↦ hij (heq ▸ hkj)
      simp [hne]

private lemma centerMass_multilinearVertexPair_eq {n : ℕ} {dims : Fin n → ℕ}
    {s : Finset (MultiIdx dims)} {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {lam : MultiIdx dims → ℝ} (hzero : ∀ k, k ∉ s → lam k = 0)
    (hsum : ∑ k ∈ s, lam k = 1) (hmarg : IsMarginalConstraints ξ lam) :
    s.centerMass lam (multilinearVertexPair (dims := dims)) = (ξ, lam) := by
  ext
  · rename_i j i
    rw [Finset.centerMass, hsum, inv_one, one_smul]
    have hfst (t : Finset (MultiIdx dims)) :
        (∑ ι ∈ t, lam ι • multilinearVertexPair (dims := dims) ι).1 j i =
          ∑ ι ∈ t, lam ι * Pi.single (M := fun _ ↦ ℝ) (ι j) 1 i := by
      induction t using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha]
        change lam a * (multilinearVertexPair a).1 j i +
            (∑ ι ∈ t, lam ι • multilinearVertexPair (dims := dims) ι).1 j i =
          ∑ ι ∈ insert a t, lam ι * Pi.single (M := fun _ ↦ ℝ) (ι j) 1 i
        rw [multilinearVertexPair_fst, ih, Finset.sum_insert ha]
    rw [hfst]
    have hfull : ∑ ι ∈ s, lam ι * Pi.single (M := fun _ ↦ ℝ) (ι j) 1 i =
        ∑ ι : MultiIdx dims, lam ι * Pi.single (M := fun _ ↦ ℝ) (ι j) 1 i := by
      refine Finset.sum_subset (Finset.subset_univ s) fun ι _ hnot ↦ ?_
      rw [hzero ι hnot, zero_mul]
    rw [hfull, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ι : MultiIdx dims ↦ ι j = i)]
    have hmatch : ∑ ι ∈ Finset.univ.filter (fun ι : MultiIdx dims ↦ ι j = i),
        lam ι * Pi.single (M := fun _ ↦ ℝ) (ι j) 1 i = ξ j i := by
      rw [hmarg j i]
      refine Finset.sum_congr rfl fun ι hι ↦ ?_
      have hi : ι j = i := (Finset.mem_filter.mp hι).2
      rw [hi, Pi.single_eq_same, mul_one]
    have hnomatch : ∑ ι ∈ Finset.univ.filter (fun ι : MultiIdx dims ↦ ¬ ι j = i),
        lam ι * Pi.single (M := fun _ ↦ ℝ) (ι j) 1 i = 0 := by
      refine Finset.sum_eq_zero fun ι hι ↦ ?_
      have hi : ι j ≠ i := (Finset.mem_filter.mp hι).2
      rw [Pi.single_eq_of_ne hi.symm, mul_zero]
    rw [hmatch, hnomatch, add_zero]
  · rename_i k
    rw [Finset.centerMass, hsum, inv_one, one_smul]
    have hsnd (t : Finset (MultiIdx dims)) :
        (∑ ι ∈ t, lam ι • multilinearVertexPair (dims := dims) ι).2 k =
          ∑ ι ∈ t, lam ι * Pi.single (M := fun _ ↦ ℝ) ι 1 k := by
      induction t using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha]
        change lam a * (multilinearVertexPair a).2 k +
            (∑ ι ∈ t, lam ι • multilinearVertexPair (dims := dims) ι).2 k =
          ∑ ι ∈ insert a t, lam ι * Pi.single (M := fun _ ↦ ℝ) ι 1 k
        rw [multilinearVertexPair_snd, ih, Finset.sum_insert ha]
    rw [hsnd]
    change ∑ ι ∈ s, lam ι * Pi.single (M := fun _ ↦ ℝ) ι 1 k = lam k
    by_cases hk : k ∈ s
    · rw [Finset.sum_eq_single k]
      · simp
      · intro ι _ hne; simp [hne]
      · intro hnot; exact absurd hk hnot
    · rw [hzero k hk]
      refine Finset.sum_eq_zero fun ι hι ↦ ?_
      have hne : ι ≠ k := fun heq ↦ hk (heq ▸ hι)
      simp [hne.symm]

/-- Convex-hull characterization of `marginalFace`: the convex hull of the product extreme
points `Set.range multilinearVertexPair` equals `marginalFace dims`. -/
theorem convexHull_multilinearVertexPair_eq_marginalFace {n : ℕ} (dims : Fin n → ℕ) :
    convexHull ℝ (Set.range (multilinearVertexPair (dims := dims))) = marginalFace dims := by
  refine subset_antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_marginalFace dims)
    rintro _ ⟨ι, rfl⟩
    exact multilinearVertexPair_mem_marginalFace ι
  · rintro ⟨ξ, lam⟩ hmem
    rw [mem_marginalFace_iff] at hmem
    have hcm : (Finset.univ : Finset (MultiIdx dims)).centerMass lam
        (multilinearVertexPair (dims := dims)) ∈
        convexHull ℝ (Set.range (multilinearVertexPair (dims := dims))) :=
      Finset.centerMass_mem_convexHull Finset.univ (fun k _ ↦ hmem.1 k)
        (by rw [hmem.2.1]; exact zero_lt_one) (fun ι _ ↦ Set.mem_range_self ι)
    have hEq := centerMass_multilinearVertexPair_eq
      (s := Finset.univ) (fun _ hnot ↦ absurd (Finset.mem_univ _) hnot) hmem.2.1 hmem.2.2
    rwa [hEq] at hcm

/-- Cell-restricted convex-hull characterization: for any binary selector `ζ`, the convex hull
of `{multilinearVertexPair ι | ∀ j, ζ j (ι j) = 1}` equals `marginalCellFace dims ζ`. -/
theorem convexHull_multilinearCellVertexPair_eq_marginalCellFace {n : ℕ} (dims : Fin n → ℕ)
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hζ : ∀ j : Fin n, IsBinaryVec (ζ j)) :
    convexHull ℝ {p | ∃ ι : MultiIdx dims, (∀ j : Fin n, ζ j (ι j) = 1) ∧
        p = multilinearVertexPair ι} = marginalCellFace dims ζ := by
  classical
  refine subset_antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_marginalCellFace dims ζ)
    rintro _ ⟨ι, hι, rfl⟩
    rw [mem_marginalCellFace_iff]
    refine ⟨multilinearVertexPair_mem_marginalFace ι, fun j i ↦ ?_⟩
    rw [multilinearVertexPair_fst]
    by_cases hij : i = ι j
    · subst hij
      rw [Pi.single_eq_same, hι j]
    · rw [Pi.single_eq_of_ne hij]
      exact (hζ j i).elim (fun h ↦ le_of_eq h.symm) (fun h ↦ h ▸ zero_le_one)
  · rintro ⟨ξ, lam⟩ hcell
    rw [mem_marginalCellFace_iff, mem_marginalFace_iff] at hcell
    rcases hcell with ⟨hmem, hle⟩
    let supp : Finset (MultiIdx dims) := Finset.univ.filter fun k ↦ lam k ≠ 0
    have hsum1 : ∑ k : MultiIdx dims, lam k = 1 := hmem.2.1
    have hsum : ∑ k ∈ supp, lam k = 1 := by
      rw [← hsum1]
      exact Finset.sum_subset (Finset.subset_univ supp) fun k _ hnot ↦ by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        exact hnot
    have hverts : ∀ k ∈ supp, multilinearVertexPair k ∈
        {p | ∃ ι : MultiIdx dims, (∀ j : Fin n, ζ j (ι j) = 1) ∧
          p = multilinearVertexPair ι} := by
      intro k hk
      refine ⟨k, fun j ↦ ?_, rfl⟩
      have hne : lam k ≠ 0 := (Finset.mem_filter.mp hk).2
      have hpos : 0 < lam k := lt_of_le_of_ne (hmem.1 k) hne.symm
      have hmarg_jk : ξ j (k j) =
          ∑ r ∈ Finset.univ.filter (fun r : MultiIdx dims ↦ r j = k j), lam r :=
        hmem.2.2 j (k j)
      have hle_xi : lam k ≤ ξ j (k j) := by
        rw [hmarg_jk]
        exact Finset.single_le_sum (fun r _ ↦ hmem.1 r)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩)
      have hpos_zeta : 0 < ζ j (k j) := lt_of_lt_of_le hpos (le_trans hle_xi (hle j (k j)))
      exact (hζ j (k j)).resolve_left hpos_zeta.ne'
    have hcm : supp.centerMass lam (multilinearVertexPair (dims := dims)) ∈
        convexHull ℝ {p | ∃ ι : MultiIdx dims, (∀ j : Fin n, ζ j (ι j) = 1) ∧
          p = multilinearVertexPair ι} :=
      Finset.centerMass_mem_convexHull supp (fun k _ ↦ hmem.1 k)
        (by rw [hsum]; exact zero_lt_one) hverts
    have hEq := centerMass_multilinearVertexPair_eq (s := supp)
      (fun k hnot ↦ by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        exact hnot) hsum hmem.2.2
    rwa [hEq] at hcm

/-- McCormick relaxation envelope for `w = u * v` on the rectangle `[lo₁, hi₁] × [lo₂, hi₂]`,
factored onto `Optimization.mccormickUnder` and `Optimization.mccormickOver`. -/
def IsMcCormickOn (lo₁ hi₁ lo₂ hi₂ u v w : ℝ) : Prop :=
  Optimization.mccormickUnder lo₁ hi₁ lo₂ hi₂ u v ≤ w ∧
    w ≤ Optimization.mccormickOver lo₁ hi₁ lo₂ hi₂ u v

@[simp, grind =]
lemma isMcCormickOn_iff {lo₁ hi₁ lo₂ hi₂ u v w : ℝ} :
    IsMcCormickOn lo₁ hi₁ lo₂ hi₂ u v w ↔
      (lo₁ * v + u * lo₂ - lo₁ * lo₂ ≤ w) ∧
      (hi₁ * v + u * hi₂ - hi₁ * hi₂ ≤ w) ∧
      (w ≤ hi₁ * v + u * lo₂ - hi₁ * lo₂) ∧
      (w ≤ lo₁ * v + u * hi₂ - lo₁ * hi₂) := by
  rw [IsMcCormickOn, Optimization.mccormickUnder_le_iff, Optimization.le_mccormickOver_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Definitional equality for `IsMcCormickOn`. -/
lemma isMcCormickOn_def (lo₁ hi₁ lo₂ hi₂ u v w : ℝ) :
    IsMcCormickOn lo₁ hi₁ lo₂ hi₂ u v w =
      ((lo₁ * v + u * lo₂ - lo₁ * lo₂ ≤ w) ∧
       (hi₁ * v + u * hi₂ - hi₁ * hi₂ ≤ w) ∧
       (w ≤ hi₁ * v + u * lo₂ - hi₁ * lo₂) ∧
       (w ≤ lo₁ * v + u * hi₂ - lo₁ * hi₂)) :=
  propext isMcCormickOn_iff

/-- Bridge equivalence between `Optimization.IsMcCormickProduct` and `IsMcCormickOn`. -/
theorem isMcCormickProduct_iff_isMcCormickOn {lo₁ hi₁ lo₂ hi₂ u v w : ℝ} :
    Optimization.IsMcCormickProduct lo₁ hi₁ lo₂ hi₂ u v w ↔
      lo₁ ≤ u ∧ u ≤ hi₁ ∧ lo₂ ≤ v ∧ v ≤ hi₂ ∧ IsMcCormickOn lo₁ hi₁ lo₂ hi₂ u v w :=
  Optimization.isMcCormickProduct_iff

/-- Every exact product `w = u * v` on `[lo₁, hi₁] × [lo₂, hi₂]` satisfies `IsMcCormickOn`. -/
theorem IsMcCormickOn.of_mul {lo₁ hi₁ lo₂ hi₂ u v : ℝ}
    (hu : u ∈ Set.Icc lo₁ hi₁) (hv : v ∈ Set.Icc lo₂ hi₂) :
    IsMcCormickOn lo₁ hi₁ lo₂ hi₂ u v (u * v) :=
  ⟨Optimization.mccormickUnder_le_mul hu.1 hu.2 hv.1 hv.2,
    Optimization.mul_le_mccormickOver hu.1 hu.2 hv.1 hv.2⟩

private lemma sum_multiIdx_fin2_eq (g : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ) :
    ∑ k : MultiIdx (fun _ : Fin 2 ↦ 1), g k =
      g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
  let mk : Fin 2 × Fin 2 → MultiIdx (fun _ : Fin 2 ↦ 1) := fun p r ↦
    match r with | 0 => p.1 | 1 => p.2
  let e : MultiIdx (fun _ : Fin 2 ↦ 1) ≃ Fin 2 × Fin 2 :=
    { toFun := fun k ↦ (k 0, k 1)
      invFun := mk
      left_inv := fun k ↦ by ext r; fin_cases r <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e (fun k ↦ g k) (fun p ↦ g (mk p)) fun k ↦
    congrArg g (by ext r; fin_cases r <;> rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, mk]
  have h00 : (fun r : Fin 2 ↦ match r with | 0 => (0 : Fin 2) | 1 => 0) = ![0, 0] := by
    ext r; fin_cases r <;> rfl
  have h01 : (fun r : Fin 2 ↦ match r with | 0 => (0 : Fin 2) | 1 => 1) = ![0, 1] := by
    ext r; fin_cases r <;> rfl
  have h10 : (fun r : Fin 2 ↦ match r with | 0 => (1 : Fin 2) | 1 => 0) = ![1, 0] := by
    ext r; fin_cases r <;> rfl
  have h11 : (fun r : Fin 2 ↦ match r with | 0 => (1 : Fin 2) | 1 => 1) = ![1, 1] := by
    ext r; fin_cases r <;> rfl
  rw [h00, h01, h10, h11]
  ring

private lemma fin2_lam_marginal (ξ : ∀ _ : Fin 2, Fin 2 → ℝ)
    (lam : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ)
    (h00 : ξ 0 0 = lam ![0, 0] + lam ![0, 1]) (h01 : ξ 0 1 = lam ![1, 0] + lam ![1, 1])
    (h10 : ξ 1 0 = lam ![0, 0] + lam ![1, 0]) (h11 : ξ 1 1 = lam ![0, 1] + lam ![1, 1]) :
    IsMarginalConstraints ξ lam := by
  intro j i
  rw [Finset.sum_filter, sum_multiIdx_fin2_eq]
  fin_cases j <;> fin_cases i
  · simp [h00]
  · simp [h01]
  · simp [h10]
  · simp [h11]

/-- Exact equivalence between the bivariate McCormick envelope
`IsMcCormickOn a₀ b₀ a₁ b₁ (x 0) (x 1) w` and the piecewise marginal relaxation on a `2 × 2`
grid cell `[a₀, b₀] × [a₁, b₁]`. -/
theorem isMcCormickOn_iff_exists_marginal (G : RectGrid 2 (fun _ ↦ 1))
    {x : Fin 2 → ℝ} {w : ℝ} :
    (x ∈ G.box ∧ IsMcCormickOn ((G.axis 0).point 0) ((G.axis 0).point 1)
        ((G.axis 1).point 0) ((G.axis 1).point 1) (x 0) (x 1) w) ↔
      ∃ (ξ : Fin 2 → Fin 2 → ℝ) (lam : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ),
        (∀ j, IsGridWeights (G.axis j) (x j) (ξ j)) ∧
        (∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
        IsMarginalConstraints ξ lam ∧
        multilinearEval (fun k ↦ G.vertex k 0 * G.vertex k 1) lam = w := by
  let a₀ := (G.axis 0).point 0
  let b₀ := (G.axis 0).point 1
  let a₁ := (G.axis 1).point 0
  let b₁ := (G.axis 1).point 1
  have hlt₀ : a₀ < b₀ := (G.axis 0).strictMono (by decide : (0 : Fin 2) < 1)
  have hlt₁ : a₁ < b₁ := (G.axis 1).strictMono (by decide : (0 : Fin 2) < 1)
  have hbox : x ∈ G.box ↔ x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁ := by
    simp only [RectGrid.mem_box_iff, Fin.forall_fin_two, BreakpointGrid.minPoint_def,
      BreakpointGrid.maxPoint_def]
    rfl
  constructor
  · rintro ⟨hx, hmc⟩
    rw [hbox] at hx
    let u : ℝ := (x 0 - a₀) / (b₀ - a₀)
    let v : ℝ := (x 1 - a₁) / (b₁ - a₁)
    let den : ℝ := (b₀ - a₀) * (b₁ - a₁)
    have hden : 0 < den := mul_pos (sub_pos.mpr hlt₀) (sub_pos.mpr hlt₁)
    have hb₀a₀ : b₀ - a₀ ≠ 0 := (sub_pos.mpr hlt₀).ne'
    have hb₁a₁ : b₁ - a₁ ≠ 0 := (sub_pos.mpr hlt₁).ne'
    let η : ℝ := (w - a₀ * x 1 - x 0 * a₁ + a₀ * a₁) / den
    let ξ : ∀ _ : Fin 2, Fin 2 → ℝ := fun j ↦
      match j with | 0 => ![1 - u, u] | 1 => ![1 - v, v]
    let lam : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ := fun k ↦
      match k 0, k 1 with
      | 0, 0 => 1 - u - v + η
      | 0, 1 => v - η
      | 1, 0 => u - η
      | 1, 1 => η
    have h00_num : den * (1 - u - v + η) = w - b₀ * x 1 - x 0 * b₁ + b₀ * b₁ := by
      dsimp [den, u, v, η]; field_simp [hb₀a₀, hb₁a₁]; ring
    have h01_num : den * (v - η) = b₀ * x 1 + x 0 * a₁ - b₀ * a₁ - w := by
      dsimp [den, v, η]; field_simp [hb₀a₀, hb₁a₁]; ring
    have h10_num : den * (u - η) = x 0 * b₁ + a₀ * x 1 - a₀ * b₁ - w := by
      dsimp [den, u, η]; field_simp [hb₀a₀, hb₁a₁]; ring
    have h11_num : den * η = w - a₀ * x 1 - x 0 * a₁ + a₀ * a₁ := by
      dsimp [den, η]; field_simp [hb₀a₀, hb₁a₁]
    have hmc' := hmc
    rw [isMcCormickOn_iff] at hmc'
    have hlam0 : ∀ k, 0 ≤ lam k := fun k ↦ by
      rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) (k 0) with h0 | h0 <;>
        rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) (k 1) with h1 | h1
      · simp only [lam, h0, h1]
        have : 0 ≤ den * (1 - u - v + η) := by rw [h00_num]; linarith [hmc'.2.1]
        exact nonneg_of_mul_nonneg_right this hden
      · simp only [lam, h0, h1]
        have : 0 ≤ den * (v - η) := by rw [h01_num]; linarith [hmc'.2.2.1]
        exact nonneg_of_mul_nonneg_right this hden
      · simp only [lam, h0, h1]
        have : 0 ≤ den * (u - η) := by rw [h10_num]; linarith [hmc'.2.2.2]
        exact nonneg_of_mul_nonneg_right this hden
      · simp only [lam, h0, h1]
        have : 0 ≤ den * η := by rw [h11_num]; linarith [hmc'.1]
        exact nonneg_of_mul_nonneg_right this hden
    have hsum_lam : ∑ k : MultiIdx (fun _ : Fin 2 ↦ 1), lam k = 1 := by
      rw [sum_multiIdx_fin2_eq]
      dsimp [lam]; ring
    refine ⟨ξ, lam, ?_, fun k ↦ ⟨hlam0 k, ?_⟩, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      constructor
      · rw [isGridWeights_iff]
        refine ⟨fun i ↦ ?_, by simp [ξ, Fin.sum_univ_two], ?_, ?_⟩
        · fin_cases i
          · dsimp [ξ, u]; rw [sub_nonneg]
            exact (div_le_one (sub_pos.mpr hlt₀)).mpr (by linarith [hx.1.2])
          · dsimp [ξ, u]; exact div_nonneg (sub_nonneg.mpr hx.1.1) (sub_nonneg.mpr hlt₀.le)
        · dsimp [ξ]
          rw [Fin.sum_univ_two]
          change (1 - u) * a₀ + u * b₀ = x 0
          dsimp [u]; field_simp [hb₀a₀]; ring
        · have hvec : ξ 0 = fun i : Fin 2 ↦
              (if i = (0 : Fin 1).castSucc then 1 - u else 0) +
                (if i = (0 : Fin 1).succ then u else 0) := by
            ext i; fin_cases i <;> simp [ξ]
          rw [hvec]; exact isSOS2_pair_succ 0 (1 - u) u
      · rw [isGridWeights_iff]
        refine ⟨fun i ↦ ?_, by simp [ξ, Fin.sum_univ_two], ?_, ?_⟩
        · fin_cases i
          · dsimp [ξ, v]; rw [sub_nonneg]
            exact (div_le_one (sub_pos.mpr hlt₁)).mpr (by linarith [hx.2.2])
          · dsimp [ξ, v]; exact div_nonneg (sub_nonneg.mpr hx.2.1) (sub_nonneg.mpr hlt₁.le)
        · dsimp [ξ]
          rw [Fin.sum_univ_two]
          change (1 - v) * a₁ + v * b₁ = x 1
          dsimp [v]; field_simp [hb₁a₁]; ring
        · have hvec : ξ 1 = fun i : Fin 2 ↦
              (if i = (0 : Fin 1).castSucc then 1 - v else 0) +
                (if i = (0 : Fin 1).succ then v else 0) := by
            ext i; fin_cases i <;> simp [ξ]
          rw [hvec]; exact isSOS2_pair_succ 0 (1 - v) v
    · rw [← hsum_lam]
      exact Finset.single_le_sum (fun r _ ↦ hlam0 r) (Finset.mem_univ k)
    · exact fin2_lam_marginal ξ lam
        (by dsimp [ξ, lam]; ring) (by dsimp [ξ, lam]; ring)
        (by dsimp [ξ, lam]; ring) (by dsimp [ξ, lam]; ring)
    · rw [multilinearEval_apply, sum_multiIdx_fin2_eq]
      simp only [RectGrid.vertex_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      change (1 - u - v + η) * (a₀ * a₁) + (v - η) * (a₀ * b₁) +
          (u - η) * (b₀ * a₁) + η * (b₀ * b₁) = w
      dsimp [u, v, η, den]; field_simp [hb₀a₀, hb₁a₁]; ring
  · rintro ⟨ξ, lam, hξ, hlam, hmarg, heval⟩
    have hx : x ∈ G.box := RectGrid.mem_box_iff.mpr fun j ↦ (hξ j).mem_Icc
    rw [hbox] at hx
    refine ⟨hbox.mpr hx, ?_⟩
    rw [isMcCormickOn_iff]
    have hw₀ : ξ 0 = (G.axis 0).gridWeights (x 0) := (gridWeights_eq_of_isGridWeights (hξ 0)).symm
    have hw₁ : ξ 1 = (G.axis 1).gridWeights (x 1) := (gridWeights_eq_of_isGridWeights (hξ 1)).symm
    have hseg₀ :=
      PaperLib.Optimization.gridWeights_segment (G.axis 0) 0 (by simpa [a₀, b₀] using hx.1)
    have hseg₁ :=
      PaperLib.Optimization.gridWeights_segment (G.axis 1) 0 (by simpa [a₁, b₁] using hx.2)
    let u : ℝ := (x 0 - a₀) / (b₀ - a₀)
    let v : ℝ := (x 1 - a₁) / (b₁ - a₁)
    have hb₀a₀ : b₀ - a₀ ≠ 0 := (sub_pos.mpr hlt₀).ne'
    have hb₁a₁ : b₁ - a₁ ≠ 0 := (sub_pos.mpr hlt₁).ne'
    have hξ00 : ξ 0 0 = 1 - u := by
      rw [hw₀, hseg₀]
      change (b₀ - x 0) / (b₀ - a₀) + 0 = 1 - u
      dsimp [u]; field_simp [hb₀a₀]; ring
    have hξ01 : ξ 0 1 = u := by
      rw [hw₀, hseg₀]
      change 0 + (x 0 - a₀) / (b₀ - a₀) = u
      dsimp [u]; ring
    have hξ10 : ξ 1 0 = 1 - v := by
      rw [hw₁, hseg₁]
      change (b₁ - x 1) / (b₁ - a₁) + 0 = 1 - v
      dsimp [v]; field_simp [hb₁a₁]; ring
    have hξ11 : ξ 1 1 = v := by
      rw [hw₁, hseg₁]
      change 0 + (x 1 - a₁) / (b₁ - a₁) = v
      dsimp [v]; ring
    have hm0 (i : Fin 2) : ξ 0 i = lam ![i, 0] + lam ![i, 1] := by
      rw [hmarg 0 i, Finset.sum_filter, sum_multiIdx_fin2_eq]
      fin_cases i <;> simp [Matrix.cons_val_zero]
    have hm1 (i : Fin 2) : ξ 1 i = lam ![0, i] + lam ![1, i] := by
      rw [hmarg 1 i, Finset.sum_filter, sum_multiIdx_fin2_eq]
      fin_cases i <;> simp [Matrix.cons_val_one]
    let η : ℝ := lam ![1, 1]
    have hl10 : lam ![1, 0] = u - η := by
      have h := hm0 1; rw [hξ01] at h; linarith
    have hl01 : lam ![0, 1] = v - η := by
      have h := hm1 1; rw [hξ11] at h; linarith
    have hl00 : lam ![0, 0] = 1 - u - v + η := by
      have h := hm0 0; rw [hξ00, hl01] at h; linarith
    have hl11 : lam ![1, 1] = η := by rfl
    have hw_expr : (1 - u - v + η) * (a₀ * a₁) + (v - η) * (a₀ * b₁) +
        (u - η) * (b₀ * a₁) + η * (b₀ * b₁) = w := by
      rw [← heval, multilinearEval_apply, sum_multiIdx_fin2_eq]
      simp only [RectGrid.vertex_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hl00, hl01, hl10, hl11]
    have den_pos : 0 < (b₀ - a₀) * (b₁ - a₁) := mul_pos (sub_pos.mpr hlt₀) (sub_pos.mpr hlt₁)
    have hw_den : (b₀ - a₀) * (b₁ - a₁) * η = w - a₀ * x 1 - x 0 * a₁ + a₀ * a₁ := by
      rw [← hw_expr]
      dsimp [u, v]; field_simp [hb₀a₀, hb₁a₁]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : 0 ≤ (b₀ - a₀) * (b₁ - a₁) * η := mul_nonneg den_pos.le (hlam ![1, 1]).1
      rw [hw_den] at h0
      linarith
    · have h0 : 0 ≤ (b₀ - a₀) * (b₁ - a₁) * (1 - u - v + η) :=
        mul_nonneg den_pos.le (hl00 ▸ (hlam ![0, 0]).1)
      have hnum : (b₀ - a₀) * (b₁ - a₁) * (1 - u - v + η) =
          w - b₀ * x 1 - x 0 * b₁ + b₀ * b₁ := by
        calc
          (b₀ - a₀) * (b₁ - a₁) * (1 - u - v + η)
              = (b₀ - a₀) * (b₁ - a₁) * (1 - u - v) + (b₀ - a₀) * (b₁ - a₁) * η := by ring
          _ = (b₀ - a₀) * (b₁ - a₁) * (1 - u - v) + (w - a₀ * x 1 - x 0 * a₁ + a₀ * a₁) := by
                rw [hw_den]
          _ = w - b₀ * x 1 - x 0 * b₁ + b₀ * b₁ := by
                dsimp [u, v]; field_simp [hb₀a₀, hb₁a₁]; ring
      linarith
    · have h0 : 0 ≤ (b₀ - a₀) * (b₁ - a₁) * (v - η) :=
        mul_nonneg den_pos.le (hl01 ▸ (hlam ![0, 1]).1)
      have hnum : (b₀ - a₀) * (b₁ - a₁) * (v - η) =
          b₀ * x 1 + x 0 * a₁ - b₀ * a₁ - w := by
        calc
          (b₀ - a₀) * (b₁ - a₁) * (v - η)
              = (b₀ - a₀) * (b₁ - a₁) * v - (b₀ - a₀) * (b₁ - a₁) * η := by ring
          _ = (b₀ - a₀) * (b₁ - a₁) * v - (w - a₀ * x 1 - x 0 * a₁ + a₀ * a₁) := by
                rw [hw_den]
          _ = b₀ * x 1 + x 0 * a₁ - b₀ * a₁ - w := by
                dsimp [v]; field_simp [hb₀a₀, hb₁a₁]; ring
      linarith
    · have h0 : 0 ≤ (b₀ - a₀) * (b₁ - a₁) * (u - η) :=
        mul_nonneg den_pos.le (hl10 ▸ (hlam ![1, 0]).1)
      have hnum : (b₀ - a₀) * (b₁ - a₁) * (u - η) =
          x 0 * b₁ + a₀ * x 1 - a₀ * b₁ - w := by
        calc
          (b₀ - a₀) * (b₁ - a₁) * (u - η)
              = (b₀ - a₀) * (b₁ - a₁) * u - (b₀ - a₀) * (b₁ - a₁) * η := by ring
          _ = (b₀ - a₀) * (b₁ - a₁) * u - (w - a₀ * x 1 - x 0 * a₁ + a₀ * a₁) := by
                rw [hw_den]
          _ = x 0 * b₁ + a₀ * x 1 - a₀ * b₁ - w := by
                dsimp [u]; field_simp [hb₀a₀, hb₁a₁]; ring
      linarith

end ConvexHullAndMcCormick

/-! ### 3. Extended-real infimal value API (`erealInf`) -/

section ERealInf

/-- Extended-real infimal value `sInf ((fun x ↦ (obj x : EReal)) '' S)` taking `⊤` when `S = ∅`
and `⊥` when `obj '' S` is unbounded below. -/
noncomputable def erealInf {α : Type*} (S : Set α) (obj : α → ℝ) : EReal :=
  sInf ((fun x ↦ (obj x : EReal)) '' S)

/-- Definitional equality for `erealInf`. -/
lemma erealInf_def {α : Type*} (S : Set α) (obj : α → ℝ) :
    erealInf S obj = sInf ((fun x ↦ (obj x : EReal)) '' S) :=
  by rfl

/-- `erealInf` of the empty set is `⊤`. -/
@[simp]
theorem erealInf_empty {α : Type*} (obj : α → ℝ) : erealInf (∅ : Set α) obj = ⊤ := by
  simp [erealInf]

/-- `erealInf S obj = ⊤` if and only if `S` is empty. -/
theorem erealInf_eq_top_iff {α : Type*} {S : Set α} {obj : α → ℝ} :
    erealInf S obj = ⊤ ↔ S = ∅ := by
  rw [erealInf, sInf_eq_top]
  constructor
  · intro h
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact EReal.coe_ne_top (obj x) (h _ ⟨x, hx, rfl⟩)
  · rintro rfl _ ⟨_, hx, _⟩
    exact False.elim hx

/-- `erealInf S obj ≤ (obj x : EReal)` for every `x ∈ S`. -/
theorem erealInf_le {α : Type*} {S : Set α} {obj : α → ℝ} {x : α} (hx : x ∈ S) :
    erealInf S obj ≤ (obj x : EReal) :=
  sInf_le ⟨x, hx, rfl⟩

/-- Lower-bound introduction for `erealInf`. -/
theorem le_erealInf {α : Type*} {S : Set α} {obj : α → ℝ} {m : EReal}
    (h : ∀ x ∈ S, m ≤ (obj x : EReal)) :
    m ≤ erealInf S obj :=
  le_sInf fun _ ⟨x, hx, heq⟩ ↦ heq ▸ h x hx

/-- `erealInf S obj = ⊥` if and only if `obj '' S` is not bounded below in `ℝ`. -/
theorem erealInf_eq_bot_iff {α : Type*} {S : Set α} {obj : α → ℝ} :
    erealInf S obj = ⊥ ↔ ¬ BddBelow (obj '' S) := by
  rw [erealInf, sInf_eq_bot]
  constructor
  · intro h ⟨m, hm⟩
    have hlt : ∃ a ∈ ((fun x ↦ (obj x : EReal)) '' S), a < (m : EReal) :=
      h (m : EReal) (EReal.bot_lt_coe m)
    rcases hlt with ⟨_, ⟨x, hx, rfl⟩, hax⟩
    have hmx : m ≤ obj x := hm ⟨x, hx, rfl⟩
    exact (lt_irrefl m) (lt_of_le_of_lt hmx (EReal.coe_lt_coe_iff.mp hax))
  · intro hunbdd y hy
    cases y with
    | bot => exact absurd hy (lt_irrefl ⊥)
    | top =>
      by_cases hne : S.Nonempty
      · rcases hne with ⟨x, hx⟩
        exact ⟨(obj x : EReal), ⟨x, hx, rfl⟩, EReal.coe_lt_top (obj x)⟩
      · exfalso
        apply hunbdd
        rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]
        exact bddBelow_empty
    | coe r =>
      by_contra hnot
      push Not at hnot
      apply hunbdd
      refine ⟨r, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mp (hnot _ ⟨x, hx, rfl⟩)

/-- If `x ∈ S` minimizes `obj` on `S`, then `erealInf S obj = (obj x : EReal)`. -/
theorem erealInf_eq_coe_of_isMinOn {α : Type*} {S : Set α} {obj : α → ℝ} {x : α}
    (hx : x ∈ S) (hmin : IsMinOn obj S x) :
    erealInf S obj = (obj x : EReal) :=
  le_antisymm (erealInf_le hx) (le_erealInf fun _y hy ↦ EReal.coe_le_coe_iff.mpr (hmin hy))

/-- Subset antitonicity for `erealInf` with no nonemptiness or boundedness assumptions. -/
theorem erealInf_le_erealInf_of_subset {α : Type*} {S₁ S₂ : Set α} {obj : α → ℝ}
    (hsub : S₁ ⊆ S₂) :
    erealInf S₂ obj ≤ erealInf S₁ obj :=
  le_erealInf fun _ hx ↦ erealInf_le (hsub hx)

/-- Pushing forward a feasible set along an objective-preserving map cannot increase `erealInf`. -/
theorem erealInf_le_erealInf_of_map {α β : Type*} {S₁ : Set α} {S₂ : Set β}
    {obj₁ : α → ℝ} {obj₂ : β → ℝ} (f : α → β)
    (hmem : ∀ x ∈ S₁, f x ∈ S₂) (hobj : ∀ x ∈ S₁, obj₂ (f x) = obj₁ x) :
    erealInf S₂ obj₂ ≤ erealInf S₁ obj₁ :=
  le_erealInf fun x hx ↦ by
    rw [← hobj x hx]
    exact erealInf_le (hmem x hx)

/-- Bridge between `erealInf` and real `sInf (obj '' S)` on nonempty bounded-below sets. -/
theorem erealInf_eq_coe_sInf {α : Type*} {S : Set α} {obj : α → ℝ}
    (hne : S.Nonempty) (hbdd : BddBelow (obj '' S)) :
    erealInf S obj = ((sInf (obj '' S) : ℝ) : EReal) := by
  refine le_antisymm ?_
    (le_erealInf fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩))
  rw [← not_lt]
  intro hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  rcases exists_lt_of_csInf_lt (hne.image obj) (EReal.coe_lt_coe_iff.mp hr1) with
    ⟨_, ⟨x, hx, rfl⟩, hxr⟩
  exact (lt_irrefl (obj x : EReal))
    (((EReal.coe_lt_coe_iff.mpr hxr).trans hr2).trans_le (erealInf_le hx))

end ERealInf

/-! ### 4. Non-vacuity and separation witness -/

section Witnesses

private noncomputable def envWitnessXi : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]

private noncomputable def envWitnessLam : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ :=
  fun k ↦ if k 0 = k 1 then 0 else 1 / 2

/-- Concrete `2 × 2` witness satisfying `IsMarginalConstraints`, `0 ≤ lam`, `∑ lam = 1`, and
`∀ j, IsSOS2 (ξ j)`, while failing `IsProdFactorization ξ lam`. -/
theorem exists_nontrivial_marginalConstraints_not_isProdFactorization :
    ∃ (dims : Fin 2 → ℕ) (ξ : ∀ j : Fin 2, Fin (dims j + 1) → ℝ)
      (lam : MultiIdx dims → ℝ),
      (∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ k, lam k = 1) ∧
      (∀ j, (∑ i, ξ j i = 1) ∧ IsSOS2 (ξ j)) ∧
      IsMarginalConstraints ξ lam ∧
      ¬ IsProdFactorization ξ lam := by
  let dims : Fin 2 → ℕ := fun _ ↦ 1
  refine ⟨dims, envWitnessXi, envWitnessLam, fun k ↦ ?_, ?_, fun j ↦ ⟨?_, ?_⟩, ?_, fun hprod ↦ ?_⟩
  · dsimp [envWitnessLam]; split_ifs <;> norm_num
  · change ∑ k : MultiIdx (fun _ : Fin 2 ↦ 1), envWitnessLam k = 1
    rw [sum_multiIdx_fin2_eq]
    norm_num [envWitnessLam]
  · change ∑ i : Fin 2, ![1 / 2, 1 / 2] i = 1
    simp; norm_num
  · have hvec : (![1 / 2, 1 / 2] : Fin 2 → ℝ) = fun i : Fin 2 ↦
        (if i = (0 : Fin 1).castSucc then (1 / 2 : ℝ) else 0) +
          (if i = (0 : Fin 1).succ then 1 / 2 else 0) := by
      ext i; fin_cases i <;> norm_num
    change IsSOS2 (![1 / 2, 1 / 2] : Fin 2 → ℝ)
    rw [hvec]; exact isSOS2_pair_succ (0 : Fin 1) (1 / 2) (1 / 2)
  · exact fin2_lam_marginal envWitnessXi envWitnessLam
      (by norm_num [envWitnessXi, envWitnessLam])
      (by norm_num [envWitnessXi, envWitnessLam])
      (by norm_num [envWitnessXi, envWitnessLam])
      (by norm_num [envWitnessXi, envWitnessLam])
  · rw [isProdFactorization_iff] at hprod
    have h0 := hprod (fun _ ↦ (0 : Fin 2))
    simp only [envWitnessLam, prodWeights_apply, Fin.prod_univ_two, envWitnessXi] at h0
    norm_num at h0

end Witnesses

end Optimization.MultilinearInterp
