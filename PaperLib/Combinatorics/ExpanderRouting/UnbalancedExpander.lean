module

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unbalanced Bipartite Expanders and Sparse Non-Negative Recovery

This module defines $(\alpha, \delta)$-unbalanced bipartite expanders on finite bipartite graphs
`BipartiteGraph A B` and establishes deterministic unique non-negative recovery for sparse vectors
in the nullspace of matrices whose support bipartite graph is an unbalanced expander.

## Main declarations

- `BipartiteGraph.topNeighborsFinset`, `BipartiteGraph.topDegree`: neighborhood and top degree of a
  top-part vertex in a finite bipartite graph.
- `BipartiteGraph.topNeighborSetFinset`, `BipartiteGraph.cutEdgeCount`: bottom neighborhood and
  incident cut-edge count of a subset of the top part.
- `BipartiteGraph.IsUnbalancedExpander`: $(\alpha, \delta)$-unbalanced bipartite expander predicate
  with top degrees bounded in `[dₗ, dᵤ]`.
- `BipartiteGraph.ofMatrixSupport`: the support bipartite graph on `n` and `m` induced by an
  `m × n` matrix.
- `BipartiteGraph.unique_nonneg_of_nullspace_negSupport_gt`: unique non-negative recovery when
  every nonzero nullspace vector has at least `k + 1` strictly negative coordinates.
- `BipartiteGraph.unique_nonneg_of_isUnbalancedExpander`: unique non-negative recovery for
  `k`-sparse non-negative vectors under $(\alpha, \delta)$-unbalanced expansion with
  `2 * (dₗ / dᵤ) * δ > √5 - 1` and `⌈(1 + (dₗ / dᵤ) * δ) * k⌉₊ ≤ α * |n|`.

## References

* Hoi-To Wai, Anna Scaglione, Uzi Harush, Baruch Barzel, Amir Leshem, *RIDS: Robust
  Identification of Sparse Gene Regulatory Networks from Perturbation Experiments*,
  arXiv:1612.06565 (2016) (source licensed under CC BY 4.0).
-/

public section

namespace BipartiteGraph

open Finset
open scoped Matrix

section FinsetDegree

variable {A B : Type*}

/-- The finite set of bottom neighbors $N_G(a) = \{b \in B \mid G.\mathrm{Adj}\;a\;b\}$ of a
top vertex $a \in A$. -/
@[expose] def topNeighborsFinset (G : BipartiteGraph A B) [Fintype B] [DecidableRel G.Adj]
    (a : A) : Finset B :=
  Finset.univ.filter fun b ↦ G.Adj a b

@[simp]
lemma mem_topNeighborsFinset (G : BipartiteGraph A B) [Fintype B] [DecidableRel G.Adj]
    (a : A) (b : B) : b ∈ G.topNeighborsFinset a ↔ G.Adj a b := by
  simp [topNeighborsFinset]

/-- The top degree $\deg_G^+(a) = |N_G(a)|$ of a vertex $a \in A$ in a bipartite graph. -/
@[expose] def topDegree (G : BipartiteGraph A B) [Fintype B] [DecidableRel G.Adj] (a : A) : ℕ :=
  #(G.topNeighborsFinset a)

/-- Definitional unfolding of `BipartiteGraph.topDegree`. -/
theorem topDegree_def (G : BipartiteGraph A B) [Fintype B] [DecidableRel G.Adj] (a : A) :
    G.topDegree a = #(G.topNeighborsFinset a) := rfl

/-- The finite bottom neighborhood $N_G(S) = \bigcup_{a \in S} N_G(a)$ of a top subset
$S \subseteq A$. -/
@[expose] def topNeighborSetFinset (G : BipartiteGraph A B) [Fintype B] [DecidableEq B]
    [DecidableRel G.Adj] (S : Finset A) : Finset B :=
  S.biUnion G.topNeighborsFinset

@[simp]
lemma mem_topNeighborSetFinset (G : BipartiteGraph A B) [Fintype B] [DecidableEq B]
    [DecidableRel G.Adj] (S : Finset A) (b : B) :
    b ∈ G.topNeighborSetFinset S ↔ ∃ a ∈ S, G.Adj a b := by
  simp [topNeighborSetFinset]

/-- Monotonicity of `BipartiteGraph.topNeighborSetFinset` with respect to subset inclusion. -/
theorem topNeighborSetFinset_mono (G : BipartiteGraph A B) [Fintype B] [DecidableEq B]
    [DecidableRel G.Adj] {S₁ S₂ : Finset A} (h : S₁ ⊆ S₂) :
    G.topNeighborSetFinset S₁ ⊆ G.topNeighborSetFinset S₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

@[simp]
lemma topNeighborSetFinset_empty (G : BipartiteGraph A B) [Fintype B] [DecidableEq B]
    [DecidableRel G.Adj] :
    G.topNeighborSetFinset ∅ = ∅ := by
  simp [topNeighborSetFinset]

lemma topNeighborSetFinset_union (G : BipartiteGraph A B) [Fintype B] [DecidableEq B]
    [DecidableRel G.Adj] [DecidableEq A] (S₁ S₂ : Finset A) :
    G.topNeighborSetFinset (S₁ ∪ S₂) =
      G.topNeighborSetFinset S₁ ∪ G.topNeighborSetFinset S₂ := by
  ext b
  simp only [mem_topNeighborSetFinset, Finset.mem_union]
  constructor
  · rintro ⟨a, ha | ha, hadj⟩
    · exact Or.inl ⟨a, ha, hadj⟩
    · exact Or.inr ⟨a, ha, hadj⟩
  · rintro (⟨a, ha, hadj⟩ | ⟨a, ha, hadj⟩)
    · exact ⟨a, Or.inl ha, hadj⟩
    · exact ⟨a, Or.inr ha, hadj⟩

/-- The total number of edges $e_G(S, B) = \sum_{a \in S} \deg_G^+(a)$ incident to a top subset
$S \subseteq A$. -/
@[expose] def cutEdgeCount (G : BipartiteGraph A B) [Fintype B] [DecidableRel G.Adj]
    (S : Finset A) : ℕ :=
  ∑ a ∈ S, G.topDegree a

/-- Definitional unfolding of `BipartiteGraph.cutEdgeCount`. -/
theorem cutEdgeCount_def (G : BipartiteGraph A B) [Fintype B] [DecidableRel G.Adj]
    (S : Finset A) :
    G.cutEdgeCount S = ∑ a ∈ S, G.topDegree a := rfl

/-- Lower bound on `cutEdgeCount S` when every vertex in `S` has top degree at least `dₗ`. -/
theorem cutEdgeCount_ge_mul_of_degree_ge (G : BipartiteGraph A B) [Fintype B] [DecidableRel G.Adj]
    {S : Finset A} {dₗ : ℕ} (hd : ∀ a ∈ S, dₗ ≤ G.topDegree a) :
    dₗ * #S ≤ G.cutEdgeCount S := by
  calc
    dₗ * #S = ∑ _a ∈ S, dₗ := by simp [mul_comm]
    _ ≤ ∑ a ∈ S, G.topDegree a := Finset.sum_le_sum hd
    _ = G.cutEdgeCount S := rfl

/-- Upper bound on `cutEdgeCount S` when every vertex in `S` has top degree at most `dᵤ`. -/
theorem cutEdgeCount_le_mul_of_degree_le (G : BipartiteGraph A B) [Fintype B] [DecidableRel G.Adj]
    {S : Finset A} {dᵤ : ℕ} (hd : ∀ a ∈ S, G.topDegree a ≤ dᵤ) :
    G.cutEdgeCount S ≤ dᵤ * #S := by
  calc
    G.cutEdgeCount S = ∑ a ∈ S, G.topDegree a := rfl
    _ ≤ ∑ _a ∈ S, dᵤ := Finset.sum_le_sum hd
    _ = dᵤ * #S := by simp [mul_comm]

/-- The bottom neighborhood of `S` has cardinality at most `cutEdgeCount S`. -/
theorem card_topNeighborSetFinset_le_cutEdgeCount (G : BipartiteGraph A B) [Fintype B]
    [DecidableEq B] [DecidableRel G.Adj] (S : Finset A) :
    #(G.topNeighborSetFinset S) ≤ G.cutEdgeCount S := by
  simpa [topNeighborSetFinset, cutEdgeCount, topDegree] using Finset.card_biUnion_le

end FinsetDegree

section UnbalancedExpander

variable {A B : Type*}

/-- A finite bipartite graph $G = (A, B, \mathcal{E})$ is an $(\alpha, \delta)$-unbalanced
expander with top degrees bounded in $[d_l, d_u]$ if every $a \in A$ has
$d_l \le \deg_G^+(a) \le d_u$ and every $S \subseteq A$ with $|S| \le \alpha |A|$ satisfies
$\delta e_G(S, B) \le |N_G(S)|$. -/
@[expose] def IsUnbalancedExpander (G : BipartiteGraph A B) [Fintype A] [Fintype B] [DecidableEq B]
    [DecidableRel G.Adj] (α δ : ℝ) (dₗ dᵤ : ℕ) : Prop :=
  (∀ a : A, dₗ ≤ G.topDegree a ∧ G.topDegree a ≤ dᵤ) ∧
    ∀ S : Finset A, (#S : ℝ) ≤ α * (Fintype.card A : ℝ) →
      δ * (G.cutEdgeCount S : ℝ) ≤ (#(G.topNeighborSetFinset S) : ℝ)

/-- Definitional equality for `BipartiteGraph.IsUnbalancedExpander`. -/
theorem isUnbalancedExpander_def (G : BipartiteGraph A B) [Fintype A] [Fintype B] [DecidableEq B]
    [DecidableRel G.Adj] (α δ : ℝ) (dₗ dᵤ : ℕ) :
    G.IsUnbalancedExpander α δ dₗ dᵤ =
      ((∀ a : A, dₗ ≤ G.topDegree a ∧ G.topDegree a ≤ dᵤ) ∧
        ∀ S : Finset A, (#S : ℝ) ≤ α * (Fintype.card A : ℝ) →
          δ * (G.cutEdgeCount S : ℝ) ≤ (#(G.topNeighborSetFinset S) : ℝ)) :=
  rfl

/-- Characterization of `BipartiteGraph.IsUnbalancedExpander`. -/
theorem isUnbalancedExpander_iff (G : BipartiteGraph A B) [Fintype A] [Fintype B] [DecidableEq B]
    [DecidableRel G.Adj] {α δ : ℝ} {dₗ dᵤ : ℕ} :
    G.IsUnbalancedExpander α δ dₗ dᵤ ↔
      (∀ a : A, dₗ ≤ G.topDegree a ∧ G.topDegree a ≤ dᵤ) ∧
        ∀ S : Finset A, (#S : ℝ) ≤ α * (Fintype.card A : ℝ) →
          δ * (G.cutEdgeCount S : ℝ) ≤ (#(G.topNeighborSetFinset S) : ℝ) :=
  Iff.rfl

/-- Monotonicity of `IsUnbalancedExpander` in the expansion factor `δ`. -/
theorem IsUnbalancedExpander.mono_delta {G : BipartiteGraph A B} [Fintype A] [Fintype B]
    [DecidableEq B] [DecidableRel G.Adj] {α δ₁ δ₂ : ℝ} {dₗ dᵤ : ℕ}
    (hδ : δ₁ ≤ δ₂) (h : G.IsUnbalancedExpander α δ₂ dₗ dᵤ) :
    G.IsUnbalancedExpander α δ₁ dₗ dᵤ := by
  refine ⟨h.1, fun S hS ↦ ?_⟩
  have hnonneg : (0 : ℝ) ≤ (G.cutEdgeCount S : ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right hδ hnonneg).trans (h.2 S hS)

/-- Monotonicity of `IsUnbalancedExpander` in the subset size threshold `α`. -/
theorem IsUnbalancedExpander.mono_alpha {G : BipartiteGraph A B} [Fintype A] [Fintype B]
    [DecidableEq B] [DecidableRel G.Adj] {α₁ α₂ δ : ℝ} {dₗ dᵤ : ℕ}
    (hα : α₁ ≤ α₂) (h : G.IsUnbalancedExpander α₂ δ dₗ dᵤ) :
    G.IsUnbalancedExpander α₁ δ dₗ dᵤ := by
  refine ⟨h.1, fun S hS ↦ h.2 S (hS.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)

/-- Lower bound on `|N_G(S)|` in terms of `δ * dₗ * |S|` for small subsets `S`. -/
theorem IsUnbalancedExpander.card_topNeighborSetFinset_ge {G : BipartiteGraph A B} [Fintype A]
    [Fintype B] [DecidableEq B] [DecidableRel G.Adj] {α δ : ℝ} {dₗ dᵤ : ℕ}
    (h : G.IsUnbalancedExpander α δ dₗ dᵤ) (hδ : 0 ≤ δ) {S : Finset A}
    (hS : (#S : ℝ) ≤ α * (Fintype.card A : ℝ)) :
    δ * (dₗ : ℝ) * (#S : ℝ) ≤ (#(G.topNeighborSetFinset S) : ℝ) := by
  have hcut : (dₗ : ℝ) * (#S : ℝ) ≤ (G.cutEdgeCount S : ℝ) := by
    exact_mod_cast G.cutEdgeCount_ge_mul_of_degree_ge (fun a _ ↦ (h.1 a).1)
  calc
    δ * (dₗ : ℝ) * (#S : ℝ) = δ * ((dₗ : ℝ) * (#S : ℝ)) := by ring
    _ ≤ δ * (G.cutEdgeCount S : ℝ) := mul_le_mul_of_nonneg_left hcut hδ
    _ ≤ (#(G.topNeighborSetFinset S) : ℝ) := h.2 S hS

/-- Benchmark positive instance: the complete bipartite graph `completeGraph A B` is an
`(α, δ)`-unbalanced expander with top degrees in `[|B|, |B|]` whenever
`δ * (α * |A|) ≤ 1`. -/
theorem isUnbalancedExpander_completeGraph (A B : Type*) [Fintype A] [Fintype B] [DecidableEq B]
    [DecidableRel (completeGraph A B).Adj] {α δ : ℝ}
    (hδα : δ * (α * (Fintype.card A : ℝ)) ≤ 1) :
    (completeGraph A B).IsUnbalancedExpander α δ (Fintype.card B) (Fintype.card B) := by
  have hdeg : ∀ a : A, (completeGraph A B).topDegree a = Fintype.card B := by
    intro a
    simp [topDegree, topNeighborsFinset]
  refine ⟨fun a ↦ by simp [hdeg a], fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [cutEdgeCount]
  · have hcut : ((completeGraph A B).cutEdgeCount S : ℝ) =
        (#S : ℝ) * (Fintype.card B : ℝ) := by
      simp [cutEdgeCount, hdeg]
    have hN : (completeGraph A B).topNeighborSetFinset S = Finset.univ := by
      ext b
      simp only [mem_topNeighborSetFinset, completeGraph_adj, and_true, Finset.mem_univ, iff_true]
      obtain ⟨a₀, ha₀⟩ := hSne
      exact ⟨a₀, ha₀⟩
    rw [hcut, hN, Finset.card_univ]
    have hB : (0 : ℝ) ≤ (Fintype.card B : ℝ) := Nat.cast_nonneg _
    have hδS : δ * (#S : ℝ) ≤ 1 := by
      rcases le_or_gt 0 δ with hδ0 | hδ0
      · exact (mul_le_mul_of_nonneg_left hS hδ0).trans hδα
      · have hneg : δ * (#S : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hδ0.le (Nat.cast_nonneg _)
        linarith
    calc
      δ * ((#S : ℝ) * (Fintype.card B : ℝ)) = (δ * (#S : ℝ)) * (Fintype.card B : ℝ) := by ring
      _ ≤ 1 * (Fintype.card B : ℝ) := mul_le_mul_of_nonneg_right hδS hB
      _ = (Fintype.card B : ℝ) := one_mul _

/-- Benchmark negative instance: on a nonempty top part `A`, the empty bipartite graph is not an
`(α, δ)`-unbalanced expander when `0 < dₗ`. -/
theorem not_isUnbalancedExpander_emptyGraph (A B : Type*) [Fintype A] [Fintype B] [DecidableEq B]
    [DecidableRel (emptyGraph A B).Adj] [Nonempty A] (α δ : ℝ) {dₗ : ℕ} (hd : 0 < dₗ) (dᵤ : ℕ) :
    ¬ (emptyGraph A B).IsUnbalancedExpander α δ dₗ dᵤ := by
  rintro ⟨hdeg, _⟩
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h0 : (emptyGraph A B).topDegree a₀ = 0 := by
    simp [topDegree, topNeighborsFinset]
  linarith [(hdeg a₀).1]

end UnbalancedExpander

section MatrixSupport

/-- The support bipartite graph $G(E)$ of an $m \times n$ matrix $E$, with top part $n$ (columns)
and bottom part $m$ (rows), where $(j, i)$ is an edge iff $E_{ij} \ne 0$. -/
@[expose] def ofMatrixSupport {m n R : Type*} [Zero R] (E : Matrix m n R) : BipartiteGraph n m :=
  ofAdj fun j i ↦ E i j ≠ 0

@[simp]
lemma ofMatrixSupport_adj {m n R : Type*} [Zero R] (E : Matrix m n R) (j : n) (i : m) :
    (ofMatrixSupport E).Adj j i ↔ E i j ≠ 0 :=
  Iff.rfl

/-- The negative support $S_-(w) = \{j \mid w_j < 0\}$ of a real vector $w : n \to \mathbb{R}$. -/
@[expose] noncomputable def negSupportFinset {n : Type*} [Fintype n] (w : n → ℝ) : Finset n :=
  Finset.univ.filter fun j ↦ w j < 0

/-- The positive support $S_+(w) = \{j \mid w_j > 0\}$ of a real vector $w : n \to \mathbb{R}$. -/
@[expose] noncomputable def posSupportFinset {n : Type*} [Fintype n] (w : n → ℝ) : Finset n :=
  Finset.univ.filter fun j ↦ 0 < w j

@[simp]
lemma mem_negSupportFinset {n : Type*} [Fintype n] (w : n → ℝ) (j : n) :
    j ∈ negSupportFinset w ↔ w j < 0 := by
  simp [negSupportFinset]

@[simp]
lemma mem_posSupportFinset {n : Type*} [Fintype n] (w : n → ℝ) (j : n) :
    j ∈ posSupportFinset w ↔ 0 < w j := by
  simp [posSupportFinset]

lemma disjoint_negSupportFinset_posSupportFinset {n : Type*} [Fintype n] (w : n → ℝ) :
    Disjoint (negSupportFinset w) (posSupportFinset w) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  simp only [mem_negSupportFinset, mem_posSupportFinset] at hj1 hj2
  linarith

/-- If $x_0 \ge 0$ is $k$-sparse and every nonzero $w \in \ker(E)$ has at least $k + 1$ strictly
negative coordinates, then $\{x \ge 0 \mid E(x - x_0) = 0\} = \{x_0\}$. -/
theorem unique_nonneg_of_nullspace_negSupport_gt {m n : Type*} [Fintype n]
    (E : Matrix m n ℝ) {x₀ : n → ℝ} (hx₀_nonneg : ∀ j, 0 ≤ x₀ j) {k : ℕ}
    (hx₀_sparse : #(Finset.univ.filter fun j ↦ x₀ j ≠ 0) ≤ k)
    (hnull : ∀ w : n → ℝ, E *ᵥ w = 0 → w ≠ 0 → k + 1 ≤ #(negSupportFinset w)) :
    {x | E *ᵥ (x - x₀) = 0 ∧ ∀ j, 0 ≤ x j} = {x₀} := by
  classical
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hEx, hx_nonneg⟩
    by_contra hne
    have hw_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
    have hcard : k + 1 ≤ #(negSupportFinset (x - x₀)) := hnull (x - x₀) hEx hw_ne
    have hdiff : (negSupportFinset (x - x₀) \ (Finset.univ.filter fun j ↦ x₀ j ≠ 0)).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hsub : negSupportFinset (x - x₀) ⊆ Finset.univ.filter fun j ↦ x₀ j ≠ 0 :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := (Finset.card_le_card hsub).trans hx₀_sparse
      omega
    obtain ⟨j, hj⟩ := hdiff
    simp only [Finset.mem_sdiff, mem_negSupportFinset, Pi.sub_apply, Finset.mem_filter,
      Finset.mem_univ, true_and, not_not] at hj
    have hxj : x j < 0 := by linarith [hj.1, hj.2]
    linarith [hx_nonneg j]
  · rintro rfl
    simp [hx₀_nonneg]

/-- For an entrywise non-negative matrix $E$ with $E w = 0$, the negative and positive supports of
$w$ have identical bottom neighborhoods in the support bipartite graph $G(E)$. -/
theorem topNeighborSetFinset_negSupport_eq_posSupport {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (E : Matrix m n ℝ) [DecidableRel (ofMatrixSupport E).Adj]
    (hE : ∀ i j, 0 ≤ E i j) {w : n → ℝ} (hw : E *ᵥ w = 0) :
    (ofMatrixSupport E).topNeighborSetFinset (negSupportFinset w) =
      (ofMatrixSupport E).topNeighborSetFinset (posSupportFinset w) := by
  ext i
  simp only [mem_topNeighborSetFinset, mem_negSupportFinset, mem_posSupportFinset,
    ofMatrixSupport_adj]
  constructor
  · rintro ⟨j₀, hw₀, hE₀⟩
    have hE₀_pos : 0 < E i j₀ := lt_of_le_of_ne (hE i j₀) (Ne.symm hE₀)
    have hterm_neg : E i j₀ * w j₀ < 0 := mul_neg_of_pos_of_neg hE₀_pos hw₀
    have hsum : ∑ j : n, E i j * w j = 0 := congr_fun hw i
    by_contra hno
    push Not at hno
    have hle : ∀ j : n, 0 ≤ -(E i j * w j) := by
      intro j
      rcases eq_or_ne (E i j) 0 with h0 | hne
      · simp [h0]
      · have hwle : w j ≤ 0 := by
          by_contra hwpos
          push Not at hwpos
          exact hne (hno j hwpos)
        have := mul_nonpos_of_nonneg_of_nonpos (hE i j) hwle
        linarith
    have hsingle := Finset.single_le_sum (fun j _ ↦ hle j) (Finset.mem_univ j₀)
    have hneg_sum : ∑ j : n, -(E i j * w j) = 0 := by
      simp [Finset.sum_neg_distrib, hsum]
    linarith
  · rintro ⟨j₀, hw₀, hE₀⟩
    have hE₀_pos : 0 < E i j₀ := lt_of_le_of_ne (hE i j₀) (Ne.symm hE₀)
    have hterm_pos : 0 < E i j₀ * w j₀ := mul_pos hE₀_pos hw₀
    have hsum : ∑ j : n, E i j * w j = 0 := congr_fun hw i
    by_contra hno
    push Not at hno
    have hge : ∀ j : n, 0 ≤ E i j * w j := by
      intro j
      rcases eq_or_ne (E i j) 0 with h0 | hne
      · simp [h0]
      · have hwge : 0 ≤ w j := by
          by_contra hwneg
          push Not at hwneg
          exact hne (hno j hwneg)
        exact mul_nonneg (hE i j) hwge
    have hsingle := Finset.single_le_sum (fun j _ ↦ hge j) (Finset.mem_univ j₀)
    linarith

private lemma golden_ratio_expander_quad {x : ℝ} (hx : Real.sqrt 5 - 1 < 2 * x) :
    1 < x * (1 + x) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt 5 < 2 * x + 1 := by linarith
  have h2 : (Real.sqrt 5) ^ 2 < (2 * x + 1) ^ 2 := by
    nlinarith
  rw [Real.sq_sqrt (by norm_num)] at h2
  nlinarith

/-- If $E \ge 0$ has support bipartite graph $G(E)$ an $(\alpha, \delta)$-unbalanced expander with
top degrees in $[d_l, d_u]$, $2(d_l/d_u)\delta > \sqrt{5} - 1$, and
$\lceil (1 + (d_l/d_u)\delta) k \rceil \le \alpha |n|$, then every nonzero $w \in \ker(E)$ has at
least $k + 1$ strictly negative entries. -/
theorem nullspace_negSupport_gt_of_isUnbalancedExpander {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (E : Matrix m n ℝ)
    [DecidableRel (ofMatrixSupport E).Adj] (hE : ∀ i j, 0 ≤ E i j)
    {α δ : ℝ} {dₗ dᵤ k : ℕ}
    (hexp : (ofMatrixSupport E).IsUnbalancedExpander α δ dₗ dᵤ)
    (hgold : Real.sqrt 5 - 1 < 2 * (((dₗ : ℝ) / (dᵤ : ℝ)) * δ))
    (hk : (⌈(1 + ((dₗ : ℝ) / (dᵤ : ℝ)) * δ) * (k : ℝ)⌉₊ : ℝ) ≤ α * (Fintype.card n : ℝ))
    {w : n → ℝ} (hw : E *ᵥ w = 0) (hw_ne : w ≠ 0) :
    k + 1 ≤ #(negSupportFinset w) := by
  classical
  set ρ : ℝ := (dₗ : ℝ) / (dᵤ : ℝ)
  have hsqrt2 : (2 : ℝ) < Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 < 5 := by norm_num
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_lt_sqrt (by norm_num) this
  have hρδ_pos : 0 < ρ * δ := by linarith
  have hquad : 1 < (ρ * δ) * (1 + ρ * δ) := golden_ratio_expander_quad hgold
  have hdₗ_pos : 0 < dₗ := by
    rcases Nat.eq_zero_or_pos dₗ with rfl | hpos
    · simp [ρ] at hρδ_pos
    · exact hpos
  have hdᵤ_pos : 0 < dᵤ := lt_of_lt_of_le hdₗ_pos (by
    rcases isEmpty_or_nonempty n with hemp | ⟨⟨j₀⟩⟩
    · exfalso; exact hw_ne (funext fun j ↦ hemp.elim j)
    · exact (hexp.1 j₀).1.trans (hexp.1 j₀).2)
  have hδ_pos : 0 < δ := by
    have hρ_pos : 0 < ρ := div_pos (Nat.cast_pos.mpr hdₗ_pos) (Nat.cast_pos.mpr hdᵤ_pos)
    exact pos_of_mul_pos_right hρδ_pos hρ_pos.le
  have hN_eq : (ofMatrixSupport E).topNeighborSetFinset (negSupportFinset w) =
      (ofMatrixSupport E).topNeighborSetFinset (posSupportFinset w) :=
    topNeighborSetFinset_negSupport_eq_posSupport E hE hw
  by_contra hlt
  push Not at hlt
  have hS_neg_le_k : #(negSupportFinset w) ≤ k := Nat.lt_succ_iff.mp hlt
  have hS_neg_pos : 0 < #(negSupportFinset w) := by
    rw [Finset.card_pos, ← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hw_nonneg : ∀ j, 0 ≤ w j := by
      intro j
      by_contra hneg
      push Not at hneg
      have : j ∈ negSupportFinset w := (mem_negSupportFinset w j).mpr hneg
      rw [hemp] at this
      simp at this
    have hj_pos : ∃ j, 0 < w j := by
      by_contra hall
      push Not at hall
      exact hw_ne (funext fun j ↦ le_antisymm (hall j) (hw_nonneg j))
    obtain ⟨j₀, hj₀⟩ := hj_pos
    have hdeg_pos : 0 < #((ofMatrixSupport E).topNeighborsFinset j₀) :=
      lt_of_lt_of_le hdₗ_pos (hexp.1 j₀).1
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hdeg_pos
    have hi_mem : i₀ ∈ (ofMatrixSupport E).topNeighborSetFinset (posSupportFinset w) :=
      (mem_topNeighborSetFinset (ofMatrixSupport E) _ i₀).mpr
        ⟨j₀, (mem_posSupportFinset w j₀).mpr hj₀,
          (mem_topNeighborsFinset (ofMatrixSupport E) j₀ i₀).mp hi₀⟩
    rw [← hN_eq, hemp, topNeighborSetFinset_empty] at hi_mem
    simp at hi_mem
  have hS_neg_small : (#(negSupportFinset w) : ℝ) ≤ α * (Fintype.card n : ℝ) := by
    have h1 : (k : ℝ) ≤ (1 + ρ * δ) * (k : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    have h2 : (1 + ρ * δ) * (k : ℝ) ≤ (⌈(1 + ρ * δ) * (k : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (#(negSupportFinset w) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hS_neg_le_k
    exact h3.trans (h1.trans (h2.trans hk))
  have hN_lower : δ * (dₗ : ℝ) * (#(negSupportFinset w) : ℝ) ≤
      (#((ofMatrixSupport E).topNeighborSetFinset (negSupportFinset w)) : ℝ) :=
    hexp.card_topNeighborSetFinset_ge hδ_pos.le hS_neg_small
  have hN_upper_pos : (#((ofMatrixSupport E).topNeighborSetFinset (posSupportFinset w)) : ℝ) ≤
      (dᵤ : ℝ) * (#(posSupportFinset w) : ℝ) := by
    have h1 : #((ofMatrixSupport E).topNeighborSetFinset (posSupportFinset w)) ≤
        (ofMatrixSupport E).cutEdgeCount (posSupportFinset w) :=
      (ofMatrixSupport E).card_topNeighborSetFinset_le_cutEdgeCount _
    have h2 : (ofMatrixSupport E).cutEdgeCount (posSupportFinset w) ≤
        dᵤ * #(posSupportFinset w) :=
      (ofMatrixSupport E).cutEdgeCount_le_mul_of_degree_le (fun j _ ↦ (hexp.1 j).2)
    exact_mod_cast h1.trans h2
  have hS_pos_ge : ρ * δ * (#(negSupportFinset w) : ℝ) ≤ (#(posSupportFinset w) : ℝ) := by
    rw [hN_eq] at hN_lower
    have hdᵤ_pos_r : (0 : ℝ) < (dᵤ : ℝ) := Nat.cast_pos.mpr hdᵤ_pos
    have hmul : δ * (dₗ : ℝ) * (#(negSupportFinset w) : ℝ) ≤
        (dᵤ : ℝ) * (#(posSupportFinset w) : ℝ) := hN_lower.trans hN_upper_pos
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hdᵤ_pos_r]
    linarith
  set S_union := negSupportFinset w ∪ posSupportFinset w
  have hunion_card : (#S_union : ℝ) =
      (#(negSupportFinset w) : ℝ) + (#(posSupportFinset w) : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint (disjoint_negSupportFinset_posSupportFinset w)
  have hunion_ge : (1 + ρ * δ) * (#(negSupportFinset w) : ℝ) ≤ (#S_union : ℝ) := by
    linarith
  set m₀ : ℕ := ⌈(1 + ρ * δ) * (#(negSupportFinset w) : ℝ)⌉₊
  have hm₀_le_union : m₀ ≤ #S_union := Nat.ceil_le.mpr hunion_ge
  have hm₀_le_k : m₀ ≤ ⌈(1 + ρ * δ) * (k : ℝ)⌉₊ := by
    apply Nat.ceil_mono
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact_mod_cast hS_neg_le_k
  obtain ⟨S_sub, hS_sub_subset, hS_sub_card⟩ := Finset.exists_subset_card_eq hm₀_le_union
  have hS_sub_small : (#S_sub : ℝ) ≤ α * (Fintype.card n : ℝ) := by
    rw [hS_sub_card]
    have hm₀_r : (m₀ : ℝ) ≤ (⌈(1 + ρ * δ) * (k : ℝ)⌉₊ : ℝ) := by exact_mod_cast hm₀_le_k
    exact hm₀_r.trans hk
  have hN_sub_lower : δ * (dₗ : ℝ) * (#S_sub : ℝ) ≤
      (#((ofMatrixSupport E).topNeighborSetFinset S_sub) : ℝ) :=
    hexp.card_topNeighborSetFinset_ge hδ_pos.le hS_sub_small
  have hN_sub_ge_expand : (1 + ρ * δ) * (#(negSupportFinset w) : ℝ) ≤ (#S_sub : ℝ) := by
    rw [hS_sub_card]
    exact Nat.le_ceil _
  have hN_sub_gt : (dᵤ : ℝ) * (#(negSupportFinset w) : ℝ) <
      (#((ofMatrixSupport E).topNeighborSetFinset S_sub) : ℝ) := by
    have hdᵤ_pos_r : (0 : ℝ) < (dᵤ : ℝ) := Nat.cast_pos.mpr hdᵤ_pos
    have hS_neg_pos_r : (0 : ℝ) < (#(negSupportFinset w) : ℝ) := Nat.cast_pos.mpr hS_neg_pos
    have hstep1 : δ * (dₗ : ℝ) * ((1 + ρ * δ) * (#(negSupportFinset w) : ℝ)) ≤
        δ * (dₗ : ℝ) * (#S_sub : ℝ) :=
      mul_le_mul_of_nonneg_left hN_sub_ge_expand (by positivity)
    have hstep2 : δ * (dₗ : ℝ) = (dᵤ : ℝ) * (ρ * δ) := by
      simp only [ρ]
      field_simp [hdᵤ_pos_r.ne']
    have hstep3 : (dᵤ : ℝ) * (#(negSupportFinset w) : ℝ) <
        (dᵤ : ℝ) * ((ρ * δ) * (1 + ρ * δ)) * (#(negSupportFinset w) : ℝ) := by
      have : 1 * (#(negSupportFinset w) : ℝ) <
          ((ρ * δ) * (1 + ρ * δ)) * (#(negSupportFinset w) : ℝ) :=
        mul_lt_mul_of_pos_right hquad hS_neg_pos_r
      nlinarith
    linarith [hstep1.trans hN_sub_lower,
      show δ * (dₗ : ℝ) * ((1 + ρ * δ) * (#(negSupportFinset w) : ℝ)) =
        (dᵤ : ℝ) * ((ρ * δ) * (1 + ρ * δ)) * (#(negSupportFinset w) : ℝ) by rw [hstep2]; ring]
  have hN_sub_le : (#((ofMatrixSupport E).topNeighborSetFinset S_sub) : ℝ) ≤
      (dᵤ : ℝ) * (#(negSupportFinset w) : ℝ) := by
    have hsub_N : (ofMatrixSupport E).topNeighborSetFinset S_sub ⊆
        (ofMatrixSupport E).topNeighborSetFinset (negSupportFinset w) := by
      calc
        (ofMatrixSupport E).topNeighborSetFinset S_sub ⊆
            (ofMatrixSupport E).topNeighborSetFinset S_union :=
          (ofMatrixSupport E).topNeighborSetFinset_mono hS_sub_subset
        _ = (ofMatrixSupport E).topNeighborSetFinset (negSupportFinset w) ∪
              (ofMatrixSupport E).topNeighborSetFinset (posSupportFinset w) :=
          (ofMatrixSupport E).topNeighborSetFinset_union _ _
        _ = (ofMatrixSupport E).topNeighborSetFinset (negSupportFinset w) := by
          rw [← hN_eq, Finset.union_self]
    have hcard_le : #((ofMatrixSupport E).topNeighborSetFinset S_sub) ≤
        #((ofMatrixSupport E).topNeighborSetFinset (negSupportFinset w)) :=
      Finset.card_le_card hsub_N
    have hcut_le : #((ofMatrixSupport E).topNeighborSetFinset (negSupportFinset w)) ≤
        dᵤ * #(negSupportFinset w) :=
      ((ofMatrixSupport E).card_topNeighborSetFinset_le_cutEdgeCount _).trans
        ((ofMatrixSupport E).cutEdgeCount_le_mul_of_degree_le (fun j _ ↦ (hexp.1 j).2))
    exact_mod_cast hcard_le.trans hcut_le
  linarith

/-- Unique non-negative recovery for `k`-sparse vectors when `E ≥ 0` has an unbalanced expander
support bipartite graph. -/
theorem unique_nonneg_of_isUnbalancedExpander {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (E : Matrix m n ℝ)
    [DecidableRel (ofMatrixSupport E).Adj] (hE : ∀ i j, 0 ≤ E i j)
    {α δ : ℝ} {dₗ dᵤ k : ℕ}
    (hexp : (ofMatrixSupport E).IsUnbalancedExpander α δ dₗ dᵤ)
    (hgold : Real.sqrt 5 - 1 < 2 * (((dₗ : ℝ) / (dᵤ : ℝ)) * δ))
    (hk : (⌈(1 + ((dₗ : ℝ) / (dᵤ : ℝ)) * δ) * (k : ℝ)⌉₊ : ℝ) ≤ α * (Fintype.card n : ℝ))
    {x₀ : n → ℝ} (hx₀_nonneg : ∀ j, 0 ≤ x₀ j)
    (hx₀_sparse : #(Finset.univ.filter fun j ↦ x₀ j ≠ 0) ≤ k) :
    {x | E *ᵥ (x - x₀) = 0 ∧ ∀ j, 0 ≤ x j} = {x₀} :=
  unique_nonneg_of_nullspace_negSupport_gt E hx₀_nonneg hx₀_sparse
    (fun _ hw hw_ne ↦
      nullspace_negSupport_gt_of_isUnbalancedExpander E hE hexp hgold hk hw hw_ne)

/-- Unique non-negative recovery when `-E ≥ 0` has an unbalanced expander support bipartite
graph. -/
theorem unique_nonneg_of_isUnbalancedExpander_nonpos {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (E : Matrix m n ℝ)
    [DecidableRel (ofMatrixSupport E).Adj] (hE : ∀ i j, E i j ≤ 0)
    {α δ : ℝ} {dₗ dᵤ k : ℕ}
    (hexp : (ofMatrixSupport E).IsUnbalancedExpander α δ dₗ dᵤ)
    (hgold : Real.sqrt 5 - 1 < 2 * (((dₗ : ℝ) / (dᵤ : ℝ)) * δ))
    (hk : (⌈(1 + ((dₗ : ℝ) / (dᵤ : ℝ)) * δ) * (k : ℝ)⌉₊ : ℝ) ≤ α * (Fintype.card n : ℝ))
    {x₀ : n → ℝ} (hx₀_nonneg : ∀ j, 0 ≤ x₀ j)
    (hx₀_sparse : #(Finset.univ.filter fun j ↦ x₀ j ≠ 0) ≤ k) :
    {x | E *ᵥ (x - x₀) = 0 ∧ ∀ j, 0 ≤ x j} = {x₀} := by
  have hneg_eq : ofMatrixSupport (-E) = ofMatrixSupport E :=
    ext_adj fun j i ↦ neg_ne_zero
  let instDec : DecidableRel (ofMatrixSupport (-E)).Adj :=
    fun j i ↦ by rw [hneg_eq]; infer_instance
  have hexp_neg : @IsUnbalancedExpander n m (ofMatrixSupport (-E)) _ _ _ instDec α δ dₗ dᵤ := by
    convert hexp using 1
  have hres := @unique_nonneg_of_isUnbalancedExpander m n _ _ _ (-E) instDec
    (fun i j ↦ neg_nonneg.mpr (hE i j)) α δ dₗ dᵤ k hexp_neg hgold hk x₀ hx₀_nonneg hx₀_sparse
  convert hres using 1
  ext x
  simp [Matrix.neg_mulVec]

end MatrixSupport

end BipartiteGraph
