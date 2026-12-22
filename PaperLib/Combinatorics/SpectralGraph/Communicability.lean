/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Graph Communicability, Spectral Bounds, and Giant Components

This module develops the real symmetric adjacency-matrix exponential `exp(β A)` of a finite simple
graph `G` at inverse temperature `β : ℝ`: entrywise walk power-series expansions, monotonicity in
`β` and in the subgraph order, the `β`-parameterized Estrada index, total and mean
communicability, spectral quadratic decompositions, Perron-type monotonicity of the largest
adjacency eigenvalue, upper bounds on mean communicability, and the giant component size.

## References

* Marcílio Ferreira dos Santos, Cleiton de Lima Ricardo, Andreza dos Santos Rodrigues de Melo,
  *Correlation-Weighted Communicability Curvature as a Structural Driver of Dengue Spread: A
  Bayesian Spatial Analysis of Recife (2015-2024)*, arXiv:2512.00315 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. Adjacency Matrix Entries and Walk Powers -/

omit [Fintype V] [DecidableEq V] in
/-- Every entry of the real adjacency matrix of a simple graph is nonnegative. -/
theorem adjMatrix_entry_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    0 ≤ G.adjMatrix ℝ u v := by
  by_cases huv : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, huv]

omit [Fintype V] [DecidableEq V] in
/-- Subgraph inclusion implies entrywise inequality of real adjacency matrices. -/
theorem adjMatrix_entry_le_of_le {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) (u v : V) :
    G₁.adjMatrix ℝ u v ≤ G₂.adjMatrix ℝ u v := by
  by_cases huv : G₁.Adj u v
  · simp [SimpleGraph.adjMatrix_apply, huv, h huv]
  · by_cases huv₂ : G₂.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, huv, huv₂]

/-- Every entry of every power of the real adjacency matrix is nonnegative. -/
theorem adjMatrix_pow_entry_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (u v : V) :
    0 ≤ (G.adjMatrix ℝ ^ m) u v := by
  induction m generalizing u v with
  | zero => by_cases huv : u = v <;> simp [huv]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w) (G.adjMatrix_entry_nonneg w v)

/-- Subgraph inclusion implies entrywise inequality for all powers of the real adjacency matrix. -/
theorem adjMatrix_pow_entry_le_of_le {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) (m : ℕ) (u v : V) :
    (G₁.adjMatrix ℝ ^ m) u v ≤ (G₂.adjMatrix ℝ ^ m) u v := by
  induction m generalizing u v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun w _ ↦ mul_le_mul (ih u w) (adjMatrix_entry_le_of_le h w v)
      (G₁.adjMatrix_entry_nonneg w v) (G₂.adjMatrix_pow_entry_nonneg m u w)

/-! ### 2. Communicability and Walk Power Series -/

/-- The communicability `exp(β A)_{u, v}` between vertices `u` and `v` in a finite simple graph `G`
at inverse temperature `β : ℝ`. -/
@[expose] noncomputable def communicability (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (u v : V) : ℝ :=
  NormedSpace.exp (β • G.adjMatrix ℝ) u v

/-- Definitional expansion of `SimpleGraph.communicability`. -/
theorem communicability_def (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (u v : V) :
    G.communicability β u v = NormedSpace.exp (β • G.adjMatrix ℝ) u v := rfl

/-- Entrywise expansion of `SimpleGraph.communicability`. -/
theorem communicability_apply (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (u v : V) :
    G.communicability β u v = NormedSpace.exp (β • G.adjMatrix ℝ) u v := rfl

private lemma adjMatrix_pow_entry_le_card_pow (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (u v : V), (G.adjMatrix ℝ ^ m) u v ≤ (Fintype.card V : ℝ) ^ m
  | 0, u, v => by by_cases huv : u = v <;> simp [huv]
  | m + 1, u, v => by
      rw [pow_succ, Matrix.mul_apply]
      calc
        ∑ w : V, (G.adjMatrix ℝ ^ m) u w * G.adjMatrix ℝ w v
          ≤ ∑ _w : V, (Fintype.card V : ℝ) ^ m := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              have hle1 : G.adjMatrix ℝ w v ≤ 1 := by
                by_cases hwv : G.Adj w v <;> simp [SimpleGraph.adjMatrix_apply, hwv]
              calc
                (G.adjMatrix ℝ ^ m) u w * G.adjMatrix ℝ w v
                  ≤ (Fintype.card V : ℝ) ^ m * 1 :=
                    mul_le_mul (adjMatrix_pow_entry_le_card_pow G m u w) hle1
                      (G.adjMatrix_entry_nonneg w v) (by positivity)
                _ = (Fintype.card V : ℝ) ^ m := mul_one _
        _ = (Fintype.card V : ℝ) ^ (m + 1) := by
              simp [Finset.sum_const, nsmul_eq_mul, pow_succ']

private lemma hasSum_communicability_term (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (u v : V) :
    HasSum (fun m : ℕ ↦ (β ^ m / (m.factorial : ℝ)) * (G.adjMatrix ℝ ^ m) u v)
      (G.communicability β u v) := by
  have hsumm_entry : ∀ x y : V,
      Summable fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ • (β • G.adjMatrix ℝ) ^ m) x y := by
    intro x y
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (|β| * Fintype.card V))
      fun m ↦ ?_
    simp only [Matrix.smul_apply, smul_pow, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      Nat.abs_cast, abs_pow, abs_of_nonneg (G.adjMatrix_pow_entry_nonneg m x y)]
    calc
      (m.factorial : ℝ)⁻¹ * (|β| ^ m * (G.adjMatrix ℝ ^ m) x y)
        ≤ (m.factorial : ℝ)⁻¹ * (|β| ^ m * (Fintype.card V : ℝ) ^ m) := by
          gcongr
          exact adjMatrix_pow_entry_le_card_pow G m x y
      _ = (|β| * (Fintype.card V : ℝ)) ^ m / (m.factorial : ℝ) := by
          rw [mul_pow]; ring
  have hsumm : Summable fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • (β • G.adjMatrix ℝ) ^ m :=
    Pi.summable.mpr fun x ↦ Pi.summable.mpr fun y ↦ hsumm_entry x y
  have hsum : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • (β • G.adjMatrix ℝ) ^ m)
      (NormedSpace.exp (β • G.adjMatrix ℝ)) := by
    have hs := hsumm.hasSum
    rwa [← congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (β • G.adjMatrix ℝ)] at hs
  let evalUV : Matrix V V ℝ →+ ℝ :=
    { toFun := fun M ↦ M u v
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous evalUV := (continuous_apply v).comp (continuous_apply u)
  rw [communicability_apply]
  convert hsum.map evalUV hcont using 1
  ext m
  simp only [evalUV, smul_pow, smul_smul, div_eq_mul_inv, mul_comm (β ^ m)]
  rfl

/-- Summability of the power-series terms defining `G.communicability β u v`. -/
theorem summable_communicability_term (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (u v : V) :
    Summable fun m : ℕ ↦ (β ^ m / (m.factorial : ℝ)) * (G.adjMatrix ℝ ^ m) u v :=
  (hasSum_communicability_term G β u v).summable

/-- Absolute summability of the power-series terms defining `G.communicability β u v`. -/
theorem summable_abs_communicability_term (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (u v : V) :
    Summable fun m : ℕ ↦ |(β ^ m / (m.factorial : ℝ)) * (G.adjMatrix ℝ ^ m) u v| := by
  convert G.summable_communicability_term |β| u v using 1
  ext m
  simp [abs_mul, abs_div, abs_pow, abs_of_nonneg (G.adjMatrix_pow_entry_nonneg m u v)]

/-- Power-series expansion of `G.communicability β u v` in terms of adjacency matrix powers. -/
theorem communicability_eq_tsum (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (u v : V) :
    G.communicability β u v =
      ∑' m : ℕ, (β ^ m / (m.factorial : ℝ)) * (G.adjMatrix ℝ ^ m) u v :=
  (hasSum_communicability_term G β u v).tsum_eq.symm

/-- Combinatorial walk expansion of `G.communicability β u v`. -/
theorem communicability_eq_tsum_card_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (u v : V) :
    G.communicability β u v =
      ∑' m : ℕ, (β ^ m / (m.factorial : ℝ)) *
        (Fintype.card { p : G.Walk u v | p.length = m } : ℝ) := by
  rw [G.communicability_eq_tsum]
  simp_rw [G.adjMatrix_pow_apply_eq_card_walk]

@[simp]
theorem communicability_zero (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.communicability 0 u v = if u = v then 1 else 0 := by
  simp [communicability_apply, NormedSpace.exp_zero, Matrix.one_apply]

/-- For `0 ≤ β`, every entry of the communicability matrix is nonnegative. -/
theorem communicability_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) (u v : V) :
    0 ≤ G.communicability β u v := by
  rw [G.communicability_eq_tsum]
  exact tsum_nonneg fun m ↦ mul_nonneg
    (div_nonneg (pow_nonneg hβ m) (Nat.cast_nonneg _)) (G.adjMatrix_pow_entry_nonneg m u v)

/-- For `0 ≤ β`, self-communicability at every vertex is at least `1`. -/
theorem one_le_communicability_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) (u : V) :
    1 ≤ G.communicability β u u := by
  rw [G.communicability_eq_tsum]
  have h0 : (1 : ℝ) = (β ^ 0 / (0 : ℕ).factorial) * (G.adjMatrix ℝ ^ 0) u u := by simp
  rw [h0]
  exact (G.summable_communicability_term β u u).le_tsum 0 fun m _ ↦ mul_nonneg
    (div_nonneg (pow_nonneg hβ m) (Nat.cast_nonneg _)) (G.adjMatrix_pow_entry_nonneg m u u)

/-- Communicability is symmetric in its vertex arguments for all `β : ℝ`. -/
theorem communicability_symm (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (u v : V) :
    G.communicability β u v = G.communicability β v u := by
  rw [G.communicability_eq_tsum, G.communicability_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  have hsym : (G.adjMatrix ℝ ^ m)ᵀ = G.adjMatrix ℝ ^ m := by
    rw [Matrix.transpose_pow, G.isSymm_adjMatrix]
  have hentry := congrArg (fun M : Matrix V V ℝ ↦ M u v) hsym
  simp only [Matrix.transpose_apply] at hentry
  rw [hentry]

/-- Communicability is monotone in `β` on `[0, ∞)`. -/
theorem communicability_mono_beta (G : SimpleGraph V) [DecidableRel G.Adj]
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (u v : V) :
    G.communicability β₁ u v ≤ G.communicability β₂ u v := by
  rw [G.communicability_eq_tsum, G.communicability_eq_tsum]
  refine (G.summable_communicability_term β₁ u v).tsum_le_tsum (fun m ↦ ?_)
    (G.summable_communicability_term β₂ u v)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ₁ hβ m) (Nat.cast_nonneg _))
    (G.adjMatrix_pow_entry_nonneg m u v)

/-- For `0 ≤ β`, communicability is monotone with respect to the subgraph order. -/
theorem communicability_mono_graph {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) {β : ℝ} (hβ : 0 ≤ β) (u v : V) :
    G₁.communicability β u v ≤ G₂.communicability β u v := by
  rw [G₁.communicability_eq_tsum, G₂.communicability_eq_tsum]
  refine (G₁.summable_communicability_term β u v).tsum_le_tsum (fun m ↦ ?_)
    (G₂.summable_communicability_term β u v)
  exact mul_le_mul_of_nonneg_left
    (adjMatrix_pow_entry_le_of_le h m u v) (div_nonneg (pow_nonneg hβ m) (Nat.cast_nonneg _))

/-- Along an edge `G.Adj u v`, communicability is strictly increasing in `β ≥ 0`. -/
theorem communicability_strictMono_beta_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) :
    G.communicability β₁ u v < G.communicability β₂ u v := by
  rw [G.communicability_eq_tsum, G.communicability_eq_tsum]
  refine (G.summable_communicability_term β₁ u v).tsum_lt_tsum (fun m ↦ ?_) (i := 1) ?_
    (G.summable_communicability_term β₂ u v)
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ₁ hβ.le m) (Nat.cast_nonneg _))
      (G.adjMatrix_pow_entry_nonneg m u v)
  · simp [SimpleGraph.adjMatrix_apply, huv, hβ]

/-- At a vertex of positive degree, self-communicability is strictly increasing in `β ≥ 0`. -/
theorem communicability_strictMono_beta_diag_of_degree_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (hu : 0 < G.degree u) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) :
    G.communicability β₁ u u < G.communicability β₂ u u := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hu
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  have hwalk2 : (1 : ℝ) ≤ (G.adjMatrix ℝ ^ 2) u u := by
    rw [G.adjMatrix_pow_apply_eq_card_walk]
    have hpos : 0 < Fintype.card { p : G.Walk u u | p.length = 2 } :=
      Fintype.card_pos_iff.mpr ⟨⟨Walk.cons huv (Walk.cons huv.symm Walk.nil), rfl⟩⟩
    exact Nat.one_le_cast.mpr hpos
  rw [G.communicability_eq_tsum, G.communicability_eq_tsum]
  refine (G.summable_communicability_term β₁ u u).tsum_lt_tsum (fun m ↦ ?_) (i := 2) ?_
    (G.summable_communicability_term β₂ u u)
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ₁ hβ.le m) (Nat.cast_nonneg _))
      (G.adjMatrix_pow_entry_nonneg m u u)
  · have hsq : β₁ ^ 2 < β₂ ^ 2 := by nlinarith
    have hdiv : β₁ ^ 2 / ((2 : ℕ).factorial : ℝ) < β₂ ^ 2 / ((2 : ℕ).factorial : ℝ) := by
      norm_num; linarith
    exact mul_lt_mul_of_pos_right hdiv (lt_of_lt_of_le zero_lt_one hwalk2)

/-! ### 3. Total Walk Counts, Estrada Index, and Total/Mean Communicability -/

/-- Total number of walks of length `m` in `G`, expressed as `∑ u, ∑ v, (A^m)_{u,v}`. -/
@[expose] noncomputable def walkCountSum (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : ℝ :=
  ∑ u : V, ∑ v : V, (G.adjMatrix ℝ ^ m) u v

/-- Definitional expansion of `SimpleGraph.walkCountSum`. -/
theorem walkCountSum_def (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    G.walkCountSum m = ∑ u : V, ∑ v : V, (G.adjMatrix ℝ ^ m) u v := rfl

/-- The total walk count `G.walkCountSum m` is nonnegative. -/
theorem walkCountSum_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    0 ≤ G.walkCountSum m :=
  Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ G.adjMatrix_pow_entry_nonneg m u v

/-- Subgraph inclusion implies inequality of total walk counts of every length `m`. -/
theorem walkCountSum_mono_graph {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) (m : ℕ) :
    G₁.walkCountSum m ≤ G₂.walkCountSum m :=
  Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ adjMatrix_pow_entry_le_of_le h m u v

omit [Fintype V] [DecidableEq V] in
private lemma exists_adj_of_lt {G₁ G₂ : SimpleGraph V} (h : G₁ < G₂) :
    ∃ u v, ¬ G₁.Adj u v ∧ G₂.Adj u v := by
  by_contra hall
  push Not at hall
  exact lt_irrefl G₁ (lt_of_lt_of_le h fun u v huv ↦ by by_contra hn; exact hall u v hn huv)

private lemma exists_walk_entry_lt_of_adj {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hle : G₁ ≤ G₂)
    {u v : V} (hn1 : ¬ G₁.Adj u v) (h2 : G₂.Adj u v) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ w : V, (w = u ∨ w = v) ∧ (G₁.adjMatrix ℝ ^ m) u w < (G₂.adjMatrix ℝ ^ m) u w
  | 0, hm => by omega
  | 1, _ =>
    ⟨v, Or.inr rfl, by simp [SimpleGraph.adjMatrix_apply, hn1, h2]⟩
  | m + 2, _ => by
    obtain ⟨w, hw, hlt⟩ := exists_walk_entry_lt_of_adj hle hn1 h2 (m + 1) (by omega)
    rcases hw with hwu | hwv
    · rw [hwu] at hlt
      refine ⟨v, Or.inr rfl, ?_⟩
      rw [pow_succ (G₁.adjMatrix ℝ), pow_succ (G₂.adjMatrix ℝ),
        Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_lt_sum (fun z _ ↦ mul_le_mul (adjMatrix_pow_entry_le_of_le hle _ u z)
        (adjMatrix_entry_le_of_le hle z v) (G₁.adjMatrix_entry_nonneg z v)
        (G₂.adjMatrix_pow_entry_nonneg _ u z)) ⟨u, Finset.mem_univ u, ?_⟩
      have ha1 : G₁.adjMatrix ℝ u v = 0 := by simp [SimpleGraph.adjMatrix_apply, hn1]
      have ha2 : G₂.adjMatrix ℝ u v = 1 := by simp [SimpleGraph.adjMatrix_apply, h2]
      rw [ha1, ha2, mul_zero, mul_one]
      exact lt_of_le_of_lt (G₁.adjMatrix_pow_entry_nonneg _ u u) hlt
    · rw [hwv] at hlt
      refine ⟨u, Or.inl rfl, ?_⟩
      rw [pow_succ (G₁.adjMatrix ℝ), pow_succ (G₂.adjMatrix ℝ),
        Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_lt_sum (fun z _ ↦ mul_le_mul (adjMatrix_pow_entry_le_of_le hle _ u z)
        (adjMatrix_entry_le_of_le hle z u) (G₁.adjMatrix_entry_nonneg z u)
        (G₂.adjMatrix_pow_entry_nonneg _ u z)) ⟨v, Finset.mem_univ v, ?_⟩
      have hn1' : ¬ G₁.Adj v u := fun hvu ↦ hn1 hvu.symm
      have ha1 : G₁.adjMatrix ℝ v u = 0 := by simp [SimpleGraph.adjMatrix_apply, hn1']
      have ha2 : G₂.adjMatrix ℝ v u = 1 := by simp [SimpleGraph.adjMatrix_apply, h2.symm]
      rw [ha1, ha2, mul_zero, mul_one]
      exact lt_of_le_of_lt (G₁.adjMatrix_pow_entry_nonneg _ u v) hlt

/-- Strict subgraph inclusion `G₁ < G₂` implies strictly larger total walk counts for `1 ≤ m`. -/
theorem walkCountSum_strictMono_graph {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ < G₂) {m : ℕ} (hm : 1 ≤ m) :
    G₁.walkCountSum m < G₂.walkCountSum m := by
  obtain ⟨u, v, hn1, h2⟩ := exists_adj_of_lt h
  obtain ⟨w, _, hlt⟩ := exists_walk_entry_lt_of_adj h.le hn1 h2 m hm
  refine Finset.sum_lt_sum
    (fun x _ ↦ Finset.sum_le_sum fun y _ ↦ adjMatrix_pow_entry_le_of_le h.le m x y)
    ⟨u, Finset.mem_univ u, Finset.sum_lt_sum
      (fun y _ ↦ adjMatrix_pow_entry_le_of_le h.le m u y) ⟨w, Finset.mem_univ w, hlt⟩⟩

/-- Spectral conjugation formula `exp(β A) = U * diagonal(exp(β λ_i)) * star U` for the real
adjacency matrix `A` of `G`. -/
theorem exp_smul_adjMatrix_eq_conj_diagonal (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    NormedSpace.exp (β • G.adjMatrix ℝ) =
      ((Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvectorUnitary :
          Matrix V V ℝ) *
        Matrix.diagonal (fun i : V ↦ Real.exp (β *
          (Matrix.isHermitian_iff_isSymm.mpr
            (G.isSymm_adjMatrix (α := ℝ))).eigenvalues i)) *
        star ((Matrix.isHermitian_iff_isSymm.mpr
          (G.isSymm_adjMatrix (α := ℝ))).eigenvectorUnitary : Matrix V V ℝ) := by
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  let uUnit : (Matrix V V ℝ)ˣ := Unitary.toUnits hA.eigenvectorUnitary
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hspec : G.adjMatrix ℝ = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hu : (uUnit : Matrix V V ℝ) = U := rfl
  have hinv : (↑uUnit⁻¹ : Matrix V V ℝ) = star U := by simp [uUnit, U, Unitary.toUnits]
  have hsmul : β • G.adjMatrix ℝ =
      (uUnit : Matrix V V ℝ) * Matrix.diagonal (fun i : V ↦ β * hA.eigenvalues i) *
        (↑uUnit⁻¹ : Matrix V V ℝ) := by
    conv_lhs => rw [hspec]
    rw [hu, hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hdiag : NormedSpace.exp (fun i : V ↦ β * hA.eigenvalues i) =
      fun i : V ↦ Real.exp (β * hA.eigenvalues i) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ]
    ext i
    have hs : Summable fun n : ℕ ↦
        (n.factorial : ℝ)⁻¹ • (fun j : V ↦ β * hA.eigenvalues j) ^ n :=
      Pi.summable.mpr fun j ↦ by
        simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
          Real.summable_pow_div_factorial (β * hA.eigenvalues j)
    have hev := (hs.hasSum.map (Pi.evalAddMonoidHom (fun _ : V ↦ ℝ) i)
      (continuous_apply i)).tsum_eq
    exact hev.symm.trans
      (congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (β * hA.eigenvalues i)).symm
  conv_lhs => rw [hsmul]
  rw [Matrix.exp_units_conj uUnit, Matrix.exp_diagonal, hu, hinv, hdiag]

/-- The `β`-parameterized Estrada index `EE(G, β) = ∑ v, exp(β A)_{v,v}` of `G`. -/
@[expose] noncomputable def estradaIndexWith (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) : ℝ :=
  ∑ v : V, G.communicability β v v

/-- Definitional expansion of `SimpleGraph.estradaIndexWith`. -/
theorem estradaIndexWith_def (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    G.estradaIndexWith β = ∑ v : V, G.communicability β v v := rfl

/-- The `β`-parameterized Estrada index equals `tr(exp(β A))`. -/
theorem estradaIndexWith_eq_trace_exp (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    G.estradaIndexWith β = (NormedSpace.exp (β • G.adjMatrix ℝ)).trace := rfl

/-- Spectral formula `EE(G, β) = ∑ i, exp(β λ_i)` for the `β`-parameterized Estrada index. -/
theorem estradaIndexWith_eq_sum_exp_eigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    G.estradaIndexWith β =
      ∑ i : V, Real.exp (β *
        (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues i) := by
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  rw [G.estradaIndexWith_eq_trace_exp, G.exp_smul_adjMatrix_eq_conj_diagonal,
    Matrix.trace_mul_cycle]
  have hunit : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hunit, one_mul, Matrix.trace_diagonal]

/-- Total communicability `TC(G, β) = ∑ u, ∑ v, exp(β A)_{u,v}` of a finite simple graph `G`. -/
@[expose] noncomputable def totalCommunicability (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, G.communicability β u v

/-- Definitional expansion of `SimpleGraph.totalCommunicability`. -/
theorem totalCommunicability_def (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    G.totalCommunicability β = ∑ u : V, ∑ v : V, G.communicability β u v := rfl

/-- Total communicability is nonnegative for `0 ≤ β`. -/
theorem totalCommunicability_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ G.totalCommunicability β :=
  Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ G.communicability_nonneg hβ u v

/-- Power-series expansion of total communicability in terms of total walk counts. -/
theorem totalCommunicability_eq_tsum (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    G.totalCommunicability β =
      ∑' m : ℕ, (β ^ m / (m.factorial : ℝ)) * G.walkCountSum m := by
  simp_rw [totalCommunicability_def, G.communicability_eq_tsum]
  calc
    ∑ u : V, ∑ v : V, ∑' m : ℕ, (β ^ m / (m.factorial : ℝ)) * (G.adjMatrix ℝ ^ m) u v
      = ∑ u : V, ∑' m : ℕ, ∑ v : V,
          (β ^ m / (m.factorial : ℝ)) * (G.adjMatrix ℝ ^ m) u v := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          exact (Summable.tsum_finsetSum fun v _ ↦ G.summable_communicability_term β u v).symm
    _ = ∑' m : ℕ, ∑ u : V, ∑ v : V,
          (β ^ m / (m.factorial : ℝ)) * (G.adjMatrix ℝ ^ m) u v := by
          refine (Summable.tsum_finsetSum fun u _ ↦ ?_).symm
          exact summable_sum fun v _ ↦ G.summable_communicability_term β u v
    _ = ∑' m : ℕ, (β ^ m / (m.factorial : ℝ)) * G.walkCountSum m := by
          refine tsum_congr fun m ↦ ?_
          simp_rw [walkCountSum_def, Finset.mul_sum]

/-- Total communicability is monotone in the subgraph order for `0 ≤ β`. -/
theorem totalCommunicability_mono_graph {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) {β : ℝ} (hβ : 0 ≤ β) :
    G₁.totalCommunicability β ≤ G₂.totalCommunicability β :=
  Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ G₁.communicability_mono_graph h hβ u v

/-- Total communicability is strictly monotone in the subgraph order for `0 < β`. -/
theorem totalCommunicability_strictMono_graph {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ < G₂) {β : ℝ} (hβ : 0 < β) :
    G₁.totalCommunicability β < G₂.totalCommunicability β := by
  have hsum1 : Summable fun m : ℕ ↦ (β ^ m / (m.factorial : ℝ)) * G₁.walkCountSum m := by
    convert summable_sum (s := Finset.univ) fun u _ ↦
      summable_sum (s := Finset.univ) fun v _ ↦
        G₁.summable_communicability_term β u v using 1
    ext m; simp [walkCountSum_def, Finset.mul_sum]
  have hsum2 : Summable fun m : ℕ ↦ (β ^ m / (m.factorial : ℝ)) * G₂.walkCountSum m := by
    convert summable_sum (s := Finset.univ) fun u _ ↦
      summable_sum (s := Finset.univ) fun v _ ↦
        G₂.summable_communicability_term β u v using 1
    ext m; simp [walkCountSum_def, Finset.mul_sum]
  rw [G₁.totalCommunicability_eq_tsum, G₂.totalCommunicability_eq_tsum]
  refine hsum1.tsum_lt_tsum (fun m ↦ mul_le_mul_of_nonneg_left
    (walkCountSum_mono_graph h.le m) (div_nonneg (pow_nonneg hβ.le m) (Nat.cast_nonneg _)))
    (i := 1) ?_ hsum2
  simpa using mul_lt_mul_of_pos_left (walkCountSum_strictMono_graph h le_rfl) hβ

/-- Mean communicability `(1 / |V|^2) * TC(G, β)` of a finite simple graph `G`. -/
@[expose] noncomputable def meanCommunicability (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) ^ 2)) * G.totalCommunicability β

/-- Definitional expansion of `SimpleGraph.meanCommunicability`. -/
theorem meanCommunicability_def (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    G.meanCommunicability β = (1 / ((Fintype.card V : ℝ) ^ 2)) * G.totalCommunicability β := rfl

/-- Mean communicability is nonnegative for `0 ≤ β`. -/
theorem meanCommunicability_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ G.meanCommunicability β :=
  mul_nonneg (by positivity) (G.totalCommunicability_nonneg hβ)

/-- Mean communicability is monotone in the subgraph order for `0 ≤ β`. -/
theorem meanCommunicability_mono_graph {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) {β : ℝ} (hβ : 0 ≤ β) :
    G₁.meanCommunicability β ≤ G₂.meanCommunicability β :=
  mul_le_mul_of_nonneg_left (totalCommunicability_mono_graph h hβ) (by positivity)

/-- Mean communicability is strictly monotone in the subgraph order for `0 < β`. -/
theorem meanCommunicability_strictMono_graph {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ < G₂) {β : ℝ} (hβ : 0 < β) :
    G₁.meanCommunicability β < G₂.meanCommunicability β := by
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact ne_of_lt h (Subsingleton.elim G₁ G₂)
  have hpos : 0 < 1 / ((Fintype.card V : ℝ) ^ 2) := by positivity
  exact mul_lt_mul_of_pos_left (totalCommunicability_strictMono_graph h hβ) hpos

/-- Mean diagonal communicability `(1 / |V|^2) * EE(G, β)` of a finite simple graph `G`. -/
@[expose] noncomputable def meanDiagonalCommunicability (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) ^ 2)) * G.estradaIndexWith β

/-- Definitional expansion of `SimpleGraph.meanDiagonalCommunicability`. -/
theorem meanDiagonalCommunicability_def (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    G.meanDiagonalCommunicability β = (1 / ((Fintype.card V : ℝ) ^ 2)) * G.estradaIndexWith β :=
  rfl

/-- Spectral formula for mean diagonal communicability. -/
theorem meanDiagonalCommunicability_eq_sum_exp_eigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℝ) :
    G.meanDiagonalCommunicability β =
      (1 / ((Fintype.card V : ℝ) ^ 2)) * ∑ i : V, Real.exp (β *
        (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues i) := by
  rw [meanDiagonalCommunicability_def, G.estradaIndexWith_eq_sum_exp_eigenvalues]

/-- Whenever `G` has at least one edge and `0 < β`, mean diagonal communicability is strictly
smaller than mean communicability. -/
theorem meanDiagonalCommunicability_lt_meanCommunicability (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∃ u v, G.Adj u v) {β : ℝ} (hβ : 0 < β) :
    G.meanDiagonalCommunicability β < G.meanCommunicability β := by
  obtain ⟨u₀, v₀, huv⟩ := h
  have : Nonempty V := ⟨u₀⟩
  have hpos : 0 < 1 / ((Fintype.card V : ℝ) ^ 2) := by positivity
  rw [meanDiagonalCommunicability_def, meanCommunicability_def]
  refine mul_lt_mul_of_pos_left ?_ hpos
  have hsplit : G.totalCommunicability β =
      (∑ u : V, ∑ v ∈ Finset.univ.erase u, G.communicability β u v) + G.estradaIndexWith β := by
    simp only [totalCommunicability_def, estradaIndexWith_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [add_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  rw [hsplit]
  have hoff_pos : 0 < ∑ u : V, ∑ v ∈ Finset.univ.erase u, G.communicability β u v := by
    refine Finset.sum_pos'
      (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ G.communicability_nonneg hβ.le u v)
      ⟨u₀, Finset.mem_univ u₀, Finset.sum_pos'
        (fun v _ ↦ G.communicability_nonneg hβ.le u₀ v)
        ⟨v₀, Finset.mem_erase.mpr ⟨G.ne_of_adj huv.symm, Finset.mem_univ v₀⟩, ?_⟩⟩
    have h0 : G.communicability 0 u₀ v₀ = 0 := by simp [G.ne_of_adj huv]
    rw [← h0]
    exact G.communicability_strictMono_beta_of_adj huv le_rfl hβ
  linarith

/-! ### 4. Spectral Quadratic Expansion, Largest Eigenvalue, and Upper Bound -/

private lemma mul_diagonal_mul_star_apply (U : Matrix V V ℝ) (d : V → ℝ) (u v : V) :
    (U * Matrix.diagonal d * star U) u v = ∑ i : V, U u i * d i * U v i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]

/-- Spectral quadratic decomposition of mean communicability in the orthonormal eigenbasis of the
adjacency matrix. -/
theorem meanCommunicability_eq_spectral_quadratic (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) :
    G.meanCommunicability β =
      (1 / ((Fintype.card V : ℝ) ^ 2)) * ∑ i : V,
        Real.exp (β *
          (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues i) *
          (∑ u : V,
            (Matrix.isHermitian_iff_isSymm.mpr
              (G.isSymm_adjMatrix (α := ℝ))).eigenvectorBasis i u) ^ 2 := by
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  rw [meanCommunicability_def, totalCommunicability_def]
  congr 1
  simp_rw [communicability_apply, G.exp_smul_adjMatrix_eq_conj_diagonal,
    mul_diagonal_mul_star_apply]
  calc
    ∑ u : V, ∑ v : V, ∑ i : V, U u i * Real.exp (β * hA.eigenvalues i) * U v i
      = ∑ u : V, ∑ i : V, ∑ v : V,
          U u i * Real.exp (β * hA.eigenvalues i) * U v i :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ i : V, ∑ u : V, ∑ v : V,
          U u i * Real.exp (β * hA.eigenvalues i) * U v i := Finset.sum_comm
    _ = ∑ i : V, Real.exp (β * hA.eigenvalues i) * ((∑ u : V, U u i) * (∑ v : V, U v i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ = ∑ i : V, Real.exp (β * hA.eigenvalues i) * (∑ u : V, hA.eigenvectorBasis i u) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq]
          rfl

/-- Parseval identity `∑ i, (∑ u, v_i(u))^2 = |V|` for the orthonormal eigenbasis of the adjacency
matrix. -/
theorem sum_sq_eigenvectorBasis_sum_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : V,
      (∑ u : V,
        (Matrix.isHermitian_iff_isSymm.mpr
          (G.isSymm_adjMatrix (α := ℝ))).eigenvectorBasis i u) ^ 2 =
      (Fintype.card V : ℝ) := by
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  calc
    ∑ i : V, (∑ u : V, hA.eigenvectorBasis i u) ^ 2
      = ∑ i : V, (∑ u : V, U u i) * (∑ v : V, U v i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq]
          rfl
    _ = ∑ u : V, ∑ v : V, (U * star U) u v := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.star_apply,
            star_trivial]
          calc
            ∑ i : V, ∑ u : V, ∑ v : V, U u i * U v i
              = ∑ u : V, ∑ i : V, ∑ v : V, U u i * U v i := Finset.sum_comm
            _ = ∑ u : V, ∑ v : V, ∑ i : V, U u i * U v i :=
                  Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ u : V, ∑ v : V, (1 : Matrix V V ℝ) u v := by rw [hU]
    _ = (Fintype.card V : ℝ) := by simp [Matrix.one_apply]

/-- Largest eigenvalue `λ_max(G)` of the real adjacency matrix of a nonempty finite simple
graph `G`. -/
@[expose] noncomputable def maxEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues

/-- Definitional expansion of `SimpleGraph.maxEigenvalue`. -/
theorem maxEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    G.maxEigenvalue = Finset.univ.sup' Finset.univ_nonempty
      (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues := rfl

/-- Every eigenvalue of `G.adjMatrix ℝ` is at most `G.maxEigenvalue`. -/
theorem eigenvalues_le_maxEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (i : V) :
    (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues i ≤
      G.maxEigenvalue :=
  Finset.le_sup' _ (Finset.mem_univ i)

/-- Some index `i : V` attains `G.maxEigenvalue`. -/
theorem exists_eigenvalue_eq_maxEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    ∃ i : V,
      (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues i =
        G.maxEigenvalue := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues
  exact ⟨i, hi.symm⟩

/-- Rayleigh quotient upper bound `x ⬝ᵥ (A *ᵥ x) ≤ λ_max(G) * (x ⬝ᵥ x)` for all `x : V → ℝ`. -/
theorem dotProduct_adjMatrix_mulVec_le_maxEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ G.maxEigenvalue * (x ⬝ᵥ x) := by
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hspec : G.adjMatrix ℝ = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hunit : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let c : V → ℝ := star U *ᵥ x
  have hvec : x ᵥ* U = c := by
    ext i
    simp [c, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.star_apply, mul_comm]
  have hc_norm : c ⬝ᵥ c = x ⬝ᵥ x := by
    calc
      c ⬝ᵥ c = (x ᵥ* U) ⬝ᵥ (star U *ᵥ x) := by rw [hvec]
      _ = x ⬝ᵥ (U *ᵥ (star U *ᵥ x)) := (Matrix.dotProduct_mulVec x U (star U *ᵥ x)).symm
      _ = x ⬝ᵥ ((U * star U) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hunit, Matrix.one_mulVec]
  have hquad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ i : V, hA.eigenvalues i * (c i * c i) := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      hvec, dotProduct]
    simp only [Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c i * (hA.eigenvalues i * c i) = hA.eigenvalues i * (c i * c i)
    ring
  rw [hquad, ← hc_norm, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (G.eigenvalues_le_maxEigenvalue i) (mul_self_nonneg (c i))

/-- Existence of a unit eigenvector for `G.maxEigenvalue`. -/
theorem exists_unit_eigenvector_maxEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    :
    ∃ x : V → ℝ, x ⬝ᵥ x = 1 ∧ G.adjMatrix ℝ *ᵥ x = G.maxEigenvalue • x := by
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  obtain ⟨i, hi⟩ := G.exists_eigenvalue_eq_maxEigenvalue
  refine ⟨⇑(hA.eigenvectorBasis i), ?_, ?_⟩
  · have horth : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at horth
    simpa [Real.norm_eq_abs, sq_abs, dotProduct, sq] using horth
  · rw [hA.mulVec_eigenvectorBasis i, hi]

/-- Monotonicity of the largest adjacency eigenvalue under subgraph inclusion. -/
theorem maxEigenvalue_mono_graph {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [Nonempty V] (h : G₁ ≤ G₂) :
    G₁.maxEigenvalue ≤ G₂.maxEigenvalue := by
  obtain ⟨x, hx_norm, hx_eig⟩ := G₁.exists_unit_eigenvector_maxEigenvalue
  let y : V → ℝ := fun i ↦ |x i|
  have hy_norm : y ⬝ᵥ y = 1 := by
    simpa [y, dotProduct, sq_abs] using hx_norm
  have h1 : G₁.maxEigenvalue = x ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x) := by
    rw [hx_eig, dotProduct_smul, hx_norm, smul_eq_mul, mul_one]
  have h2 : x ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x) ≤ y ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    calc
      x u * (G₁.adjMatrix ℝ u v * x v)
        ≤ |x u * (G₁.adjMatrix ℝ u v * x v)| := le_abs_self _
      _ = |x u| * (G₁.adjMatrix ℝ u v * |x v|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (G₁.adjMatrix_entry_nonneg u v)]
  have h3 : y ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ y) ≤ y ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (adjMatrix_entry_le_of_le h u v) (abs_nonneg _)) (abs_nonneg _)
  have h4 := G₂.dotProduct_adjMatrix_mulVec_le_maxEigenvalue y
  rw [hy_norm, mul_one] at h4
  linarith

/-- Spectral upper bound `meanCommunicability G β ≤ exp(β * λ_max(G)) / |V|` for `0 ≤ β`. -/
theorem meanCommunicability_le_exp_maxEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] {β : ℝ} (hβ : 0 ≤ β) :
    G.meanCommunicability β ≤ Real.exp (β * G.maxEigenvalue) / (Fintype.card V : ℝ) := by
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  rw [G.meanCommunicability_eq_spectral_quadratic]
  have hle : ∑ i : V, Real.exp (β * hA.eigenvalues i) * (∑ u : V, hA.eigenvectorBasis i u) ^ 2 ≤
      Real.exp (β * G.maxEigenvalue) * (Fintype.card V : ℝ) := by
    calc
      ∑ i : V, Real.exp (β * hA.eigenvalues i) * (∑ u : V, hA.eigenvectorBasis i u) ^ 2
        ≤ ∑ i : V, Real.exp (β * G.maxEigenvalue) * (∑ u : V, hA.eigenvectorBasis i u) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (G.eigenvalues_le_maxEigenvalue i) hβ))
              (sq_nonneg _)
      _ = Real.exp (β * G.maxEigenvalue) * ∑ i : V, (∑ u : V, hA.eigenvectorBasis i u) ^ 2 := by
            rw [← Finset.mul_sum]
      _ = Real.exp (β * G.maxEigenvalue) * (Fintype.card V : ℝ) := by
            rw [G.sum_sq_eigenvectorBasis_sum_eq_card]
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    (1 / ((Fintype.card V : ℝ) ^ 2)) *
        ∑ i : V, Real.exp (β * hA.eigenvalues i) * (∑ u : V, hA.eigenvectorBasis i u) ^ 2
      ≤ (1 / ((Fintype.card V : ℝ) ^ 2)) *
          (Real.exp (β * G.maxEigenvalue) * (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Real.exp (β * G.maxEigenvalue) / (Fintype.card V : ℝ) := by
        field_simp [ne_of_gt hpos]

/-! ### 5. Giant Component Size -/

omit [DecidableEq V]

/-- Size (maximum vertex cardinality) of a connected component of a finite simple graph `G`. -/
@[expose] noncomputable def giantComponentSize (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun v ↦
    (@Finset.filter _ (fun u ↦ G.Reachable v u) (Classical.decPred _) Finset.univ).card

/-- Definitional expansion of `SimpleGraph.giantComponentSize`. -/
theorem giantComponentSize_def (G : SimpleGraph V) :
    G.giantComponentSize =
      Finset.univ.sup fun v ↦
        (@Finset.filter _ (fun u ↦ G.Reachable v u) (Classical.decPred _) Finset.univ).card :=
  rfl

/-- Giant component size is monotone with respect to the subgraph order. -/
theorem giantComponentSize_mono_graph {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₁.giantComponentSize ≤ G₂.giantComponentSize := by
  classical
  simp only [giantComponentSize_def]
  refine Finset.sup_le fun v _ ↦ le_trans ?_ (Finset.le_sup (Finset.mem_univ v))
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.mono h

/-- The giant component size is at most `Fintype.card V`. -/
theorem giantComponentSize_le_card (G : SimpleGraph V) :
    G.giantComponentSize ≤ Fintype.card V := by
  classical
  simp only [giantComponentSize_def]
  refine Finset.sup_le fun v _ ↦ ?_
  simpa using Finset.card_filter_le Finset.univ (fun u ↦ G.Reachable v u)

/-- On a nonempty vertex set, the giant component has size at least `1`. -/
theorem one_le_giantComponentSize (G : SimpleGraph V) [Nonempty V] :
    1 ≤ G.giantComponentSize := by
  classical
  simp only [giantComponentSize_def]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ v₀))
  exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, Reachable.refl v₀⟩⟩

/-- On a nonempty vertex set, `G.giantComponentSize = Fintype.card V` if and only if `G` is
connected. -/
theorem giantComponentSize_eq_card_iff_connected (G : SimpleGraph V) [Nonempty V] :
    G.giantComponentSize = Fintype.card V ↔ G.Connected := by
  classical
  simp only [giantComponentSize_def]
  constructor
  · intro hcard
    have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
    obtain ⟨v, _, hsup⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V) hne
      (fun v ↦ (Finset.univ.filter fun u ↦ G.Reachable v u).card)
    have hv : (Finset.univ.filter fun u ↦ G.Reachable v u).card = Fintype.card V :=
      hsup.symm.trans hcard
    have hall : ∀ u : V, G.Reachable v u := by
      have heq := Finset.eq_univ_of_card _ (by simpa using hv)
      intro u
      have hu : u ∈ Finset.univ.filter (fun u ↦ G.Reachable v u) := by
        rw [heq]; exact Finset.mem_univ u
      exact (Finset.mem_filter.mp hu).2
    refine ⟨fun u w ↦ (hall u).symm.trans (hall w)⟩
  · intro hconn
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun v _ ↦ ?_
      simpa using Finset.card_filter_le Finset.univ (fun u ↦ G.Reachable v u)
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ v₀))
      have heq : (Finset.univ.filter fun u ↦ G.Reachable v₀ u) = Finset.univ := by
        ext u
        simp [hconn.preconnected v₀ u]
      simp [heq]

/-- The giant component size of the empty graph `⊥` on a nonempty vertex set is `1`. -/
theorem giantComponentSize_bot [Nonempty V] :
    (⊥ : SimpleGraph V).giantComponentSize = 1 := by
  classical
  refine le_antisymm ?_ (one_le_giantComponentSize (⊥ : SimpleGraph V))
  simp only [giantComponentSize_def]
  refine Finset.sup_le fun v _ ↦ ?_
  have heq : (@Finset.filter _ (fun u ↦ (⊥ : SimpleGraph V).Reachable v u)
      (Classical.decPred _) Finset.univ) = {v} := by
    ext u
    simp [SimpleGraph.reachable_bot, eq_comm]
  rw [heq, Finset.card_singleton]

/-- The giant component size of the complete graph `⊤` is `Fintype.card V`. -/
theorem giantComponentSize_top :
    (⊤ : SimpleGraph V).giantComponentSize = Fintype.card V := by
  by_cases hV : Nonempty V
  · exact (giantComponentSize_eq_card_iff_connected (⊤ : SimpleGraph V)).mpr
      SimpleGraph.connected_top
  · rw [not_nonempty_iff] at hV
    simp [giantComponentSize_def]

end SimpleGraph
