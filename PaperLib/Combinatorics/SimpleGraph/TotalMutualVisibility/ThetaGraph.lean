/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ChainDecomposition
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.Basic

/-!
# Theta Graphs, Bypass Vertices, and Bypass Over-Visibility

This module develops the theta-graph carrier `PaperLib.SimpleGraph.thetaGraph`, the admissibility
predicate `PaperLib.SimpleGraph.IsThetaParams`, the exact bypass-vertex and $\mu_{\mathrm{t}} = 0$
classification for theta graphs, and the infinite bypass over-visible theta family $\Theta_i$, all
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theta graph carrier and admissibility** (`PaperLib.SimpleGraph.thetaGraph`,
   `PaperLib.SimpleGraph.IsThetaParams`):
   Realization of $\Theta(p_0, \ldots, p_{k-1})$ as a subdivided multigraph
   `SimpleGraph.chainGraph` on `Fin 2` branch vertices and `Fin k` chains, adjacency API,
   decidable adjacency, admissibility equivalence
   `PaperLib.SimpleGraph.isThetaParams_iff_of_two_le`, `IsSimpleSubdivision`, connectedness, and
   exact branch/internal degrees.
2. **Exact bypass-vertex and $\mu_{\mathrm{t}} = 0$ classification**:
   Non-bypass criteria for internal vertices (`4 ≤ p e`, `3 ≤ p e` with `2 ≤ p 0`, unique
   length-`2` arm) and branch vertices, positive bypass criteria when `p 0 = 1` with `p e ∈ {2, 3}`
   or when two arms have length `2`, and the full characterization
   `PaperLib.SimpleGraph.IsThetaParams.totalMutualVisibilityNumber_eq_zero_iff`:
   $\mu_{\mathrm{t}}(\Theta(p_0, \ldots, p_{k-1})) = 0$ iff $(p_0 = 1 \land p_1 \ge 4)$,
   $(p_0 = 2 \land p_1 \ge 3)$, or $p_0 \ge 3$.
3. **Bypass over-visible theta family $\Theta_i$ (`2 ≤ i < k`)**:
   When the first `i` arms have length `2` and the remaining `k - i` arms have length at least
   `3`, the bypass set consists precisely of the `i` internal vertices of the length-`2` arms, is
   independent, fails to be a total mutual-visibility set, becomes a total mutual-visibility set
   upon removing any single vertex, and witnesses `PaperLib.SimpleGraph.IsBypassOverVisible` with
   $\mu_{\mathrm{t}}(\Theta_i) = i - 1 < i = \mathrm{bp}(\Theta_i)$.
4. **Concrete witnesses**:
   $\mu_{\mathrm{t}}(\Theta(1, 4)) = 0$ (and non-over-visibility) and
   $\mu_{\mathrm{t}}(\Theta(2, 2, 4)) = 1$ with bypass over-visibility.

## Main declarations

- `PaperLib.SimpleGraph.thetaGraph`, `PaperLib.SimpleGraph.thetaGraph_def`,
  `PaperLib.SimpleGraph.thetaGraph_adj_inl_inl`, `PaperLib.SimpleGraph.thetaGraph_adj_inl_inr`,
  `PaperLib.SimpleGraph.thetaGraph_adj_inr_inl`, `PaperLib.SimpleGraph.thetaGraph_adj_inr_inr`,
  `PaperLib.SimpleGraph.instDecidableRelThetaGraphAdj`, `PaperLib.SimpleGraph.IsThetaParams`,
  `PaperLib.SimpleGraph.isThetaParams_def`, `PaperLib.SimpleGraph.isThetaParams_iff`,
  `PaperLib.SimpleGraph.isThetaParams_iff_of_two_le`,
  `PaperLib.SimpleGraph.IsThetaParams.isSimpleSubdivision`,
  `PaperLib.SimpleGraph.IsThetaParams.connected`,
  `PaperLib.SimpleGraph.IsThetaParams.degree_branch`,
  `PaperLib.SimpleGraph.IsThetaParams.degree_internal`
- `PaperLib.SimpleGraph.not_isBypassVertex_thetaGraph_inr_of_four_le`,
  `PaperLib.SimpleGraph.not_isBypassVertex_thetaGraph_inr_of_three_le`,
  `PaperLib.SimpleGraph.not_isBypassVertex_thetaGraph_inr_of_two_unique`,
  `PaperLib.SimpleGraph.isBypassVertex_thetaGraph_inr_of_one_two`,
  `PaperLib.SimpleGraph.isBypassVertex_thetaGraph_inr_of_one_three`,
  `PaperLib.SimpleGraph.isBypassVertex_thetaGraph_inr_of_two_two`,
  `PaperLib.SimpleGraph.not_isBypassVertex_thetaGraph_inl_of_one_four`,
  `PaperLib.SimpleGraph.not_isBypassVertex_thetaGraph_inl_of_two_le_three_le`,
  `PaperLib.SimpleGraph.bypassVerts_thetaGraph_eq_empty_of_zero_regime`,
  `PaperLib.SimpleGraph.IsThetaParams.totalMutualVisibilityNumber_eq_zero_iff`
- `PaperLib.SimpleGraph.bypassVerts_thetaGraph_of_prefix_two`,
  `PaperLib.SimpleGraph.bypassNumber_thetaGraph_of_prefix_two`,
  `PaperLib.SimpleGraph.isIndepSet_bypassVerts_thetaGraph_of_prefix_two`,
  `PaperLib.SimpleGraph.isTotalMutualVisibilitySet_bypassVerts_sdiff_singleton_of_prefix_two`,
  `PaperLib.SimpleGraph.ncard_bypassVerts_sdiff_singleton_of_prefix_two`,
  `PaperLib.SimpleGraph.not_isTotalMutualVisibilitySet_bypassVerts_of_prefix_two`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_thetaGraph_of_prefix_two`,
  `PaperLib.SimpleGraph.isBypassOverVisible_thetaGraph_of_prefix_two`
- `PaperLib.SimpleGraph.totalMutualVisibilityNumber_thetaGraph_one_four_eq_zero`,
  `PaperLib.SimpleGraph.not_isBypassOverVisible_thetaGraph_one_four`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_thetaGraph_two_two_four_eq_one`,
  `PaperLib.SimpleGraph.isBypassOverVisible_thetaGraph_two_two_four`

## References

* Jing Tian, Sandi Klavžar, *Graphs with total mutual-visibility number zero and total
  mutual-visibility in Cartesian products*, arXiv:2212.07193 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Theta Graph Carrier and Admissibility -/

section ThetaGraphCore

/-- The *theta graph* `thetaGraph p` ($\Theta(p_0, \ldots, p_{k-1})$) realized as the
subdivided multigraph `chainGraph` joining `Sum.inl 0` and `Sum.inl 1` by `k` internally disjoint
paths of lengths `p 0, ..., p (k - 1)`. -/
@[expose]
def thetaGraph {k : ℕ} (p : Fin k → ℕ) :
    SimpleGraph (Fin 2 ⊕ Σ e : Fin k, Fin (p e - 1)) :=
  chainGraph (fun _ : Fin k ↦ (0 : Fin 2)) (fun _ ↦ 1) p

/-- Definitional expansion of `PaperLib.SimpleGraph.thetaGraph`. -/
theorem thetaGraph_def {k : ℕ} (p : Fin k → ℕ) :
    thetaGraph p = chainGraph (fun _ : Fin k ↦ (0 : Fin 2)) (fun _ ↦ 1) p :=
  rfl

/-- Adjacency between two branch vertices in `PaperLib.SimpleGraph.thetaGraph`. -/
@[simp, grind =]
theorem thetaGraph_adj_inl_inl {k : ℕ} (p : Fin k → ℕ) (u v : Fin 2) :
    (thetaGraph p).Adj (Sum.inl u) (Sum.inl v) ↔ u ≠ v ∧ ∃ e : Fin k, p e = 1 := by
  rw [thetaGraph_def, chainGraph_adj_inl_inl]
  refine ⟨fun ⟨hne, e, he, _⟩ ↦ ⟨hne, e, he⟩, fun ⟨hne, e, he⟩ ↦ ⟨hne, e, he, ?_⟩⟩
  fin_cases u <;> fin_cases v
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne

/-- Adjacency between a branch vertex `Sum.inl u` and an internal vertex `Sum.inr q` in
`PaperLib.SimpleGraph.thetaGraph`. -/
@[simp, grind =]
theorem thetaGraph_adj_inl_inr {k : ℕ} (p : Fin k → ℕ) (u : Fin 2)
    (q : Σ e : Fin k, Fin (p e - 1)) :
    (thetaGraph p).Adj (Sum.inl u) (Sum.inr q) ↔
      (u = 0 ∧ q.2.val = 0) ∨ (u = 1 ∧ q.2.val + 1 = p q.1 - 1) := by
  rw [thetaGraph_def, chainGraph_adj_inl_inr]

/-- Adjacency between an internal vertex `Sum.inr q` and a branch vertex `Sum.inl u` in
`PaperLib.SimpleGraph.thetaGraph`. -/
@[simp, grind =]
theorem thetaGraph_adj_inr_inl {k : ℕ} (p : Fin k → ℕ) (q : Σ e : Fin k, Fin (p e - 1))
    (u : Fin 2) :
    (thetaGraph p).Adj (Sum.inr q) (Sum.inl u) ↔
      (u = 0 ∧ q.2.val = 0) ∨ (u = 1 ∧ q.2.val + 1 = p q.1 - 1) := by
  rw [thetaGraph_def, chainGraph_adj_inr_inl]

/-- Adjacency between two internal vertices in `PaperLib.SimpleGraph.thetaGraph`. -/
@[simp, grind =]
theorem thetaGraph_adj_inr_inr {k : ℕ} (p : Fin k → ℕ)
    (q₁ q₂ : Σ e : Fin k, Fin (p e - 1)) :
    (thetaGraph p).Adj (Sum.inr q₁) (Sum.inr q₂) ↔
      q₁.1 = q₂.1 ∧ (q₁.2.val + 1 = q₂.2.val ∨ q₂.2.val + 1 = q₁.2.val) := by
  rw [thetaGraph_def, chainGraph_adj_inr_inr]

/-- Decidable adjacency on `PaperLib.SimpleGraph.thetaGraph`. -/
instance instDecidableRelThetaGraphAdj {k : ℕ} (p : Fin k → ℕ) :
    DecidableRel (thetaGraph p).Adj
  | Sum.inl u, Sum.inl v => decidable_of_iff' _ (thetaGraph_adj_inl_inl p u v)
  | Sum.inl u, Sum.inr q => decidable_of_iff' _ (thetaGraph_adj_inl_inr p u q)
  | Sum.inr q, Sum.inl u => decidable_of_iff' _ (thetaGraph_adj_inr_inl p q u)
  | Sum.inr q₁, Sum.inr q₂ => decidable_of_iff' _ (thetaGraph_adj_inr_inr p q₁ q₂)

/-- Admissibility predicate for theta-graph arm lengths `p : Fin k → ℕ`: at least `2` arms
(`2 ≤ k`), monotone nondecreasing lengths `p 0 ≤ p 1 ≤ ...`, positive arm lengths `1 ≤ p e`, and
at most one arm of length `1` (any two distinct arms satisfy `2 ≤ p e₁ ∨ 2 ≤ p e₂`). -/
@[expose]
def IsThetaParams {k : ℕ} (p : Fin k → ℕ) : Prop :=
  2 ≤ k ∧ Monotone p ∧ (∀ e : Fin k, 1 ≤ p e) ∧
    ∀ e₁ e₂ : Fin k, e₁ ≠ e₂ → 2 ≤ p e₁ ∨ 2 ≤ p e₂

/-- Definitional expansion of `PaperLib.SimpleGraph.IsThetaParams`. -/
theorem isThetaParams_def {k : ℕ} (p : Fin k → ℕ) :
    IsThetaParams p ↔
      2 ≤ k ∧ Monotone p ∧ (∀ e : Fin k, 1 ≤ p e) ∧
        ∀ e₁ e₂ : Fin k, e₁ ≠ e₂ → 2 ≤ p e₁ ∨ 2 ≤ p e₂ :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsThetaParams`. -/
@[grind =]
theorem isThetaParams_iff {k : ℕ} {p : Fin k → ℕ} :
    IsThetaParams p ↔
      2 ≤ k ∧ Monotone p ∧ (∀ e : Fin k, 1 ≤ p e) ∧
        ∀ e₁ e₂ : Fin k, e₁ ≠ e₂ → 2 ≤ p e₁ ∨ 2 ≤ p e₂ :=
  Iff.rfl

/-- When `2 ≤ k`, `IsThetaParams p` is equivalent to monotonicity together with `1 ≤ p 0` and
`2 ≤ p 1`. -/
theorem isThetaParams_iff_of_two_le {k : ℕ} {p : Fin k → ℕ} (hk : 2 ≤ k) :
    IsThetaParams p ↔
      Monotone p ∧ 1 ≤ p ⟨0, by omega⟩ ∧ 2 ≤ p ⟨1, by omega⟩ := by
  rw [isThetaParams_iff]
  refine ⟨fun ⟨_, hmono, hpos, htwo⟩ ↦ ?_, fun ⟨hmono, hp0, hp1⟩ ↦ ?_⟩
  · refine ⟨hmono, hpos ⟨0, by omega⟩, ?_⟩
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    rcases htwo ⟨0, by omega⟩ ⟨1, by omega⟩ h01 with h0 | h1
    · exact h0.trans (hmono (Fin.le_def.mpr (by simp)))
    · exact h1
  · refine ⟨hk, hmono, fun e ↦ hp0.trans (hmono (Fin.le_def.mpr (Nat.zero_le e.val))), ?_⟩
    intro e₁ e₂ hne
    by_cases h1 : e₁.val = 0
    · have h2 : 1 ≤ e₂.val := Nat.pos_of_ne_zero fun h20 ↦ hne (Fin.ext (h1.trans h20.symm))
      exact Or.inr (hp1.trans (hmono (Fin.le_def.mpr h2)))
    · exact Or.inl (hp1.trans (hmono (Fin.le_def.mpr (Nat.pos_of_ne_zero h1))))

/-- Any admissible theta parameter family defines a simple subdivided multigraph. -/
theorem IsThetaParams.isSimpleSubdivision {k : ℕ} {p : Fin k → ℕ} (hp : IsThetaParams p) :
    IsSimpleSubdivision (fun _ : Fin k ↦ (0 : Fin 2)) (fun _ ↦ 1) p := by
  rw [isSimpleSubdivision_iff]
  refine ⟨hp.2.2.1, fun _ h01 ↦ absurd h01 (by decide), fun e₁ e₂ hne h1 h2 _ ↦ ?_⟩
  rcases hp.2.2.2 e₁ e₂ hne with ha | hb <;> omega

/-- Every admissible theta graph `thetaGraph p` is connected. -/
theorem IsThetaParams.connected {k : ℕ} {p : Fin k → ℕ} (hp : IsThetaParams p) :
    (thetaGraph p).Connected := by
  rw [thetaGraph_def, connected_chainGraph_iff hp.isSimpleSubdivision]
  intro u v
  let e₀ : Fin k := ⟨0, by have := hp.1; omega⟩
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨e₀, Or.inl ⟨rfl, rfl⟩⟩
  · exact Relation.ReflTransGen.single ⟨e₀, Or.inr ⟨rfl, rfl⟩⟩
  · exact Relation.ReflTransGen.refl

/-- Every branch vertex `Sum.inl b` of an admissible theta graph has degree `k`. -/
theorem IsThetaParams.degree_branch {k : ℕ} {p : Fin k → ℕ} (hp : IsThetaParams p) (b : Fin 2) :
    (thetaGraph p).degree (Sum.inl b) = k := by
  have hdeg := degree_chainGraph_inl hp.isSimpleSubdivision b
  have hcast : (thetaGraph p).degree (Sum.inl b) =
      (chainGraph (fun _ : Fin k ↦ (0 : Fin 2)) (fun _ ↦ 1) p).degree (Sum.inl b) := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [mem_neighborFinset]
    rw [thetaGraph_def]
  rw [hcast, hdeg]
  fin_cases b <;> simp

/-- Every internal vertex `Sum.inr ⟨e, i⟩` of an admissible theta graph has degree `2`. -/
theorem IsThetaParams.degree_internal {k : ℕ} {p : Fin k → ℕ} (hp : IsThetaParams p) (e : Fin k)
    (i : Fin (p e - 1)) :
    (thetaGraph p).degree (Sum.inr ⟨e, i⟩) = 2 := by
  have hdeg := degree_chainGraph_inr hp.isSimpleSubdivision e i
  have hcast : (thetaGraph p).degree (Sum.inr ⟨e, i⟩) =
      (chainGraph (fun _ : Fin k ↦ (0 : Fin 2)) (fun _ ↦ 1) p).degree (Sum.inr ⟨e, i⟩) := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [mem_neighborFinset]
    rw [thetaGraph_def]
  exact hcast.trans hdeg

end ThetaGraphCore

/-! ### 2. Exact Bypass-Vertex and $\mu_{\mathrm{t}} = 0$ Classification -/

section BypassAndZeroClassification

private lemma sum_inr_eq_of_val_eq {k : ℕ} {p : Fin k → ℕ} {e : Fin k}
    {i j : Fin (p e - 1)} (h : i.val = j.val) :
    (Sum.inr ⟨e, i⟩ : Fin 2 ⊕ Σ e' : Fin k, Fin (p e' - 1)) = Sum.inr ⟨e, j⟩ :=
  congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext h)))

private lemma thetaGraph_adj_inr_iff_mem {k : ℕ} {p : Fin k → ℕ} (e : Fin k)
    (i : Fin (p e - 1)) (w : Fin 2 ⊕ Σ e' : Fin k, Fin (p e' - 1)) :
    (thetaGraph p).Adj (Sum.inr ⟨e, i⟩) w ↔
      w = (if i.val = 0 then Sum.inl 0 else Sum.inr ⟨e, ⟨i.val - 1, by omega⟩⟩) ∨
      w = (if h1 : i.val + 1 = p e - 1 then Sum.inl 1 else Sum.inr ⟨e, ⟨i.val + 1, by omega⟩⟩) := by
  have hi := i.isLt
  rcases w with b | ⟨e', j⟩
  · rw [thetaGraph_adj_inr_inl]; dsimp only
    constructor
    · rintro (⟨rfl, hi0⟩ | ⟨rfl, hi1⟩)
      · left; simp only [hi0, ↓reduceIte]
      · right; rw [dite_eq_left hi1]
    · rintro (h | h)
      · by_cases h0 : i.val = 0 <;> simp only [h0, ↓reduceIte] at h <;> cases h
        exact Or.inl ⟨rfl, h0⟩
      · by_cases h1 : i.val + 1 = p e - 1
        · rw [dite_eq_left h1] at h; cases h; exact Or.inr ⟨rfl, h1⟩
        · rw [dite_eq_right h1] at h; cases h
  · rw [thetaGraph_adj_inr_inr]; dsimp only
    constructor
    · rintro ⟨heq, hij | hji⟩
      · cases heq; have hj := j.isLt; have h1 : i.val + 1 ≠ p e - 1 := by omega
        right; rw [dite_eq_right h1]; exact sum_inr_eq_of_val_eq (by dsimp; omega)
      · cases heq; have h0 : i.val ≠ 0 := by omega
        left; simp only [h0, ↓reduceIte]; exact sum_inr_eq_of_val_eq (by dsimp; omega)
    · rintro (h | h)
      · by_cases h0 : i.val = 0 <;> simp only [h0, ↓reduceIte] at h
        · cases h
        · obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
          have hv := congrArg Fin.val (eq_of_heq hj); dsimp only at hv
          exact ⟨rfl, Or.inr (by omega)⟩
      · by_cases h1 : i.val + 1 = p e - 1
        · rw [dite_eq_left h1] at h; cases h
        · rw [dite_eq_right h1] at h
          obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
          have hv := congrArg Fin.val (eq_of_heq hj); dsimp only at hv
          exact ⟨rfl, Or.inl (by omega)⟩

private lemma thetaGraph_adj_leftNbr {k : ℕ} {p : Fin k → ℕ} (e : Fin k) (i : Fin (p e - 1)) :
    (thetaGraph p).Adj
      (if i.val = 0 then Sum.inl 0 else Sum.inr ⟨e, ⟨i.val - 1, by omega⟩⟩)
      (Sum.inr ⟨e, i⟩) :=
  ((thetaGraph_adj_inr_iff_mem e i _).mpr (Or.inl rfl)).symm

private lemma thetaGraph_adj_rightNbr {k : ℕ} {p : Fin k → ℕ} (e : Fin k) (i : Fin (p e - 1)) :
    (thetaGraph p).Adj (Sum.inr ⟨e, i⟩)
      (if h1 : i.val + 1 = p e - 1 then Sum.inl 1 else Sum.inr ⟨e, ⟨i.val + 1, by omega⟩⟩) :=
  (thetaGraph_adj_inr_iff_mem e i _).mpr (Or.inr rfl)

private lemma thetaGraph_leftNbr_ne_rightNbr {k : ℕ} {p : Fin k → ℕ} (e : Fin k)
    (i : Fin (p e - 1)) :
    (if i.val = 0 then (Sum.inl 0 : Fin 2 ⊕ Σ e' : Fin k, Fin (p e' - 1))
      else Sum.inr ⟨e, ⟨i.val - 1, by omega⟩⟩) ≠
    (if h1 : i.val + 1 = p e - 1 then Sum.inl 1 else Sum.inr ⟨e, ⟨i.val + 1, by omega⟩⟩) := by
  by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 = p e - 1
  · rw [dite_eq_left h1]; simp only [h0, ↓reduceIte]; intro h; cases h
  · rw [dite_eq_right h1]; simp only [h0, ↓reduceIte]; intro h; cases h
  · rw [dite_eq_left h1]; simp only [h0, ↓reduceIte]; intro h; cases h
  · rw [dite_eq_right h1]; simp only [h0, ↓reduceIte]; intro h
    have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
    dsimp only at hv; omega

private lemma thetaGraph_adj_inr_of_eq_two {k : ℕ} {p : Fin k → ℕ} {e : Fin k} (he : p e = 2)
    (i : Fin (p e - 1)) (w : Fin 2 ⊕ Σ e' : Fin k, Fin (p e' - 1)) :
    (thetaGraph p).Adj (Sum.inr ⟨e, i⟩) w ↔ w = Sum.inl 0 ∨ w = Sum.inl 1 := by
  have hi0 : i.val = 0 := by have := i.isLt; omega
  have hi1 : i.val + 1 = p e - 1 := by omega
  rw [thetaGraph_adj_inr_iff_mem, dite_eq_left hi1]; simp only [hi0, ↓reduceIte]

/-- Any internal vertex on an arm of length at least `4` in `thetaGraph p` is not a bypass
vertex. -/
theorem not_isBypassVertex_thetaGraph_inr_of_four_le {k : ℕ} {p : Fin k → ℕ} (e : Fin k)
    (he : 4 ≤ p e) (i : Fin (p e - 1)) :
    ¬ IsBypassVertex (thetaGraph p) (Sum.inr ⟨e, i⟩) := by
  rw [isBypassVertex_iff]; push Not
  let x := if i.val = 0 then (Sum.inl 0 : Fin 2 ⊕ Σ e' : Fin k, Fin (p e' - 1))
    else Sum.inr ⟨e, ⟨i.val - 1, by omega⟩⟩
  let y := if h1 : i.val + 1 = p e - 1 then (Sum.inl 1 : Fin 2 ⊕ Σ e' : Fin k, Fin (p e' - 1))
    else Sum.inr ⟨e, ⟨i.val + 1, by omega⟩⟩
  refine ⟨x, y, thetaGraph_leftNbr_ne_rightNbr e i, thetaGraph_adj_leftNbr e i,
    thetaGraph_adj_rightNbr e i, ?_, ?_⟩
  · by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 = p e - 1
    · have := i.isLt; omega
    · simp only [x, y, h0, ↓reduceIte, dite_eq_right h1, thetaGraph_adj_inl_inr]; omega
    · simp only [x, y, h0, ↓reduceIte, dite_eq_left h1, thetaGraph_adj_inr_inl]; omega
    · simp only [x, y, h0, ↓reduceIte, dite_eq_right h1, thetaGraph_adj_inr_inr]; omega
  · intro u' hu' hxu' hu'y
    by_cases h0 : i.val = 0
    · have h1 : i.val + 1 ≠ p e - 1 := by omega
      have hy : y = Sum.inr ⟨e, ⟨1, by omega⟩⟩ := by
        simp only [y, dite_eq_right h1]; exact sum_inr_eq_of_val_eq (by dsimp; omega)
      rw [show x = Sum.inl 0 by simp [x, h0]] at hxu'; rw [hy] at hu'y
      rcases (thetaGraph_adj_inr_iff_mem e _ u').mp hu'y.symm with rfl | rfl
      · exact hu' (sum_inr_eq_of_val_eq (by dsimp; omega))
      · have hlt : (1 : ℕ) + 1 ≠ p e - 1 := by omega
        rw [dite_eq_right hlt, thetaGraph_adj_inl_inr] at hxu'; dsimp only at hxu'; omega
    · by_cases h1 : i.val + 1 = p e - 1
      · have hx : x = Sum.inr ⟨e, ⟨p e - 3, by omega⟩⟩ := by
          simp only [x, h0, ↓reduceIte]; exact sum_inr_eq_of_val_eq (by dsimp; omega)
        rw [hx] at hxu'; rw [show y = Sum.inl 1 by simp [y, h1]] at hu'y
        rcases (thetaGraph_adj_inr_iff_mem e _ u').mp hxu' with rfl | rfl
        · have hne0 : p e - 3 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, thetaGraph_adj_inr_inl] at hu'y; omega
        · have h1' : p e - 3 + 1 ≠ p e - 1 := by omega
          rw [dite_eq_right h1'] at hu'; exact hu' (sum_inr_eq_of_val_eq (by dsimp; omega))
      · have hx : x = Sum.inr ⟨e, ⟨i.val - 1, by omega⟩⟩ := by simp [x, h0]
        have hy : y = Sum.inr ⟨e, ⟨i.val + 1, by omega⟩⟩ := by simp [y, h1]
        rw [hx] at hxu'; rw [hy] at hu'y
        rcases (thetaGraph_adj_inr_iff_mem e _ u').mp hxu' with rfl | rfl
        · by_cases hi1 : i.val - 1 = 0
          · simp only [hi1, ↓reduceIte, thetaGraph_adj_inl_inr] at hu'y; omega
          · simp only [hi1, ↓reduceIte, thetaGraph_adj_inr_inr] at hu'y; omega
        · have h1' : i.val - 1 + 1 ≠ p e - 1 := by omega
          rw [dite_eq_right h1'] at hu'; exact hu' (sum_inr_eq_of_val_eq (by dsimp; omega))

/-- When no arm has length `1` (`2 ≤ p 0` under `IsThetaParams p`), any internal vertex on an arm
of length at least `3` is not a bypass vertex. (Note: if `p 0 = 1` and `p e = 3`, internal vertices
on arm `e` belong to a `4`-cycle and are bypass vertices; see
`PaperLib.SimpleGraph.isBypassVertex_thetaGraph_inr_of_one_three`.) -/
theorem not_isBypassVertex_thetaGraph_inr_of_three_le {k : ℕ} {p : Fin k → ℕ}
    (hp : IsThetaParams p) (h0 : 2 ≤ p ⟨0, by have := hp.1; omega⟩) {e : Fin k} (he : 3 ≤ p e)
    (i : Fin (p e - 1)) :
    ¬ IsBypassVertex (thetaGraph p) (Sum.inr ⟨e, i⟩) := by
  by_cases he4 : 4 ≤ p e
  · exact not_isBypassVertex_thetaGraph_inr_of_four_le e he4 i
  · have he3 : p e = 3 := by omega
    have hno1 : ∀ e' : Fin k, p e' ≠ 1 := fun e' h1 ↦ by
      have := h0.trans (hp.2.1 (Fin.le_def.mpr (Nat.zero_le e'.val))); omega
    rw [isBypassVertex_iff]; push Not
    rcases (by have := i.isLt; omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
    · refine ⟨Sum.inl 0, Sum.inr ⟨e, ⟨1, by omega⟩⟩, by simp, ?_, ?_, ?_, ?_⟩
      · simp [thetaGraph_adj_inl_inr, hi0]
      · simp [thetaGraph_adj_inr_inr, hi0]
      · simp [thetaGraph_adj_inl_inr]
      · intro u' hu' h0u' hu'1
        rcases (thetaGraph_adj_inr_iff_mem e _ u').mp hu'1.symm with rfl | rfl
        · exact hu' (sum_inr_eq_of_val_eq hi0.symm)
        · have h1' : (1 : ℕ) + 1 = p e - 1 := by omega
          rw [dite_eq_left h1', thetaGraph_adj_inl_inl] at h0u'
          obtain ⟨_, e', he'⟩ := h0u'; exact hno1 e' he'
    · refine ⟨Sum.inr ⟨e, ⟨0, by omega⟩⟩, Sum.inl 1, by simp, ?_, ?_, ?_, ?_⟩
      · simp [thetaGraph_adj_inr_inr, hi1]
      · simp [thetaGraph_adj_inr_inl, hi1, he3]
      · simp [thetaGraph_adj_inr_inl, he3]
      · intro u' hu' h0u' hu'1
        rcases (thetaGraph_adj_inr_iff_mem e _ u').mp h0u' with rfl | rfl
        · simp only [↓reduceIte, thetaGraph_adj_inl_inl] at hu'1
          obtain ⟨_, e', he'⟩ := hu'1; exact hno1 e' he'
        · have h1' : (0 : ℕ) + 1 ≠ p e - 1 := by omega
          rw [dite_eq_right h1'] at hu'; exact hu' (sum_inr_eq_of_val_eq (by dsimp; omega))

/-- If arm `e` has length `2` and every other arm has length at least `3`, then the unique
internal vertex on arm `e` is not a bypass vertex. -/
theorem not_isBypassVertex_thetaGraph_inr_of_two_unique {k : ℕ} {p : Fin k → ℕ} {e : Fin k}
    (he : p e = 2) (hother : ∀ e' : Fin k, e' ≠ e → 3 ≤ p e') (i : Fin (p e - 1)) :
    ¬ IsBypassVertex (thetaGraph p) (Sum.inr ⟨e, i⟩) := by
  rw [isBypassVertex_iff]; push Not
  refine ⟨Sum.inl 0, Sum.inl 1, by simp, ?_, ?_, ?_, ?_⟩
  · exact ((thetaGraph_adj_inr_of_eq_two he i _).mpr (Or.inl rfl)).symm
  · exact (thetaGraph_adj_inr_of_eq_two he i _).mpr (Or.inr rfl)
  · rw [thetaGraph_adj_inl_inl]; rintro ⟨_, e', he'⟩
    by_cases hee' : e' = e
    · subst hee'; omega
    · have := hother e' hee'; omega
  · rintro (b | ⟨e', j⟩) hu' h0u' hu'1
    · rw [thetaGraph_adj_inl_inl] at h0u'; rcases h0u' with ⟨_, e', he'⟩
      by_cases hee' : e' = e
      · subst hee'; omega
      · have := hother e' hee'; omega
    · rw [thetaGraph_adj_inl_inr] at h0u'; rw [thetaGraph_adj_inr_inl] at hu'1
      dsimp only at h0u' hu'1
      have hj0 : j.val = 0 := by rcases h0u' with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h; cases h]
      have hj1 : j.val + 1 = p e' - 1 := by rcases hu'1 with ⟨h, _⟩ | ⟨_, h⟩ <;> [cases h; exact h]
      have he'2 : p e' = 2 := by omega
      by_cases hee' : e' = e
      · subst hee'; have hi0 : i.val = 0 := by have := i.isLt; omega
        exact hu' (sum_inr_eq_of_val_eq (hj0.trans hi0.symm))
      · have := hother e' hee'; omega

/-- If some arm `e₀` has length `1` and arm `e` has length `2`, then the internal vertex on arm
`e` is a bypass vertex. -/
theorem isBypassVertex_thetaGraph_inr_of_one_two {k : ℕ} {p : Fin k → ℕ} {e₀ e : Fin k}
    (h1 : p e₀ = 1) (h2 : p e = 2) (i : Fin (p e - 1)) :
    IsBypassVertex (thetaGraph p) (Sum.inr ⟨e, i⟩) := by
  intro x y hxy hxu huy
  rcases (thetaGraph_adj_inr_of_eq_two h2 i x).mp hxu.symm with rfl | rfl <;>
    rcases (thetaGraph_adj_inr_of_eq_two h2 i y).mp huy with rfl | rfl
  · exact absurd rfl hxy
  · exact Or.inl ((thetaGraph_adj_inl_inl p 0 1).mpr ⟨by decide, e₀, h1⟩)
  · exact Or.inl ((thetaGraph_adj_inl_inl p 1 0).mpr ⟨by decide, e₀, h1⟩)
  · exact absurd rfl hxy

/-- If some arm `e₀` has length `1` and arm `e` has length `3`, then every internal vertex on arm
`e` is a bypass vertex. -/
theorem isBypassVertex_thetaGraph_inr_of_one_three {k : ℕ} {p : Fin k → ℕ} {e₀ e : Fin k}
    (h1 : p e₀ = 1) (h3 : p e = 3) (i : Fin (p e - 1)) :
    IsBypassVertex (thetaGraph p) (Sum.inr ⟨e, i⟩) := by
  intro x y hxy hxu huy; right
  rcases (by have := i.isLt; omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
  · have hadj : ∀ z, (thetaGraph p).Adj (Sum.inr ⟨e, i⟩) z ↔
        z = Sum.inl 0 ∨ z = Sum.inr ⟨e, ⟨1, by omega⟩⟩ := fun z ↦ by
      have h1' : i.val + 1 ≠ p e - 1 := by omega
      rw [thetaGraph_adj_inr_iff_mem, dite_eq_right h1']; simp [hi0]
    rcases (hadj x).mp hxu.symm with rfl | rfl <;> rcases (hadj y).mp huy with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨Sum.inl 1, by simp, (thetaGraph_adj_inl_inl p 0 1).mpr ⟨by decide, e₀, h1⟩,
        by simp [thetaGraph_adj_inl_inr, h3]⟩
    · exact ⟨Sum.inl 1, by simp, by simp [thetaGraph_adj_inr_inl, h3],
        (thetaGraph_adj_inl_inl p 1 0).mpr ⟨by decide, e₀, h1⟩⟩
    · exact absurd rfl hxy
  · have hadj : ∀ z, (thetaGraph p).Adj (Sum.inr ⟨e, i⟩) z ↔
        z = Sum.inr ⟨e, ⟨0, by omega⟩⟩ ∨ z = Sum.inl 1 := fun z ↦ by
      have h1' : i.val + 1 = p e - 1 := by omega
      have hne0 : i.val ≠ 0 := by omega
      rw [thetaGraph_adj_inr_iff_mem, dite_eq_left h1']; simp [hi1]
    rcases (hadj x).mp hxu.symm with rfl | rfl <;> rcases (hadj y).mp huy with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨Sum.inl 0, by simp, by simp [thetaGraph_adj_inr_inl],
        (thetaGraph_adj_inl_inl p 0 1).mpr ⟨by decide, e₀, h1⟩⟩
    · exact ⟨Sum.inl 0, by simp, (thetaGraph_adj_inl_inl p 1 0).mpr ⟨by decide, e₀, h1⟩,
        by simp [thetaGraph_adj_inl_inr]⟩
    · exact absurd rfl hxy

/-- If two distinct arms `e₁ ≠ e₂` both have length `2`, then the internal vertex on arm `e₁` is a
bypass vertex. -/
theorem isBypassVertex_thetaGraph_inr_of_two_two {k : ℕ} {p : Fin k → ℕ} {e₁ e₂ : Fin k}
    (hne : e₁ ≠ e₂) (h1 : p e₁ = 2) (h2 : p e₂ = 2) (i : Fin (p e₁ - 1)) :
    IsBypassVertex (thetaGraph p) (Sum.inr ⟨e₁, i⟩) := by
  intro x y hxy hxu huy; right
  let u' : Fin 2 ⊕ Σ e : Fin k, Fin (p e - 1) := Sum.inr ⟨e₂, ⟨0, by omega⟩⟩
  have hu'ne : u' ≠ Sum.inr ⟨e₁, i⟩ := fun h ↦ hne (congrArg Sigma.fst (Sum.inr.inj h)).symm
  have hu'0 : (thetaGraph p).Adj (Sum.inl 0) u' :=
    ((thetaGraph_adj_inr_of_eq_two h2 ⟨0, by omega⟩ (Sum.inl 0)).mpr (Or.inl rfl)).symm
  have hu'1 : (thetaGraph p).Adj (Sum.inl 1) u' :=
    ((thetaGraph_adj_inr_of_eq_two h2 ⟨0, by omega⟩ (Sum.inl 1)).mpr (Or.inr rfl)).symm
  rcases (thetaGraph_adj_inr_of_eq_two h1 i x).mp hxu.symm with rfl | rfl <;>
    rcases (thetaGraph_adj_inr_of_eq_two h1 i y).mp huy with rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨u', hu'ne, hu'0, hu'1.symm⟩
  · exact ⟨u', hu'ne, hu'1, hu'0.symm⟩
  · exact absurd rfl hxy

/-- If some arm `e₀` has length `1` and some arm `e` has length at least `4`, then neither branch
vertex `Sum.inl b` is a bypass vertex. -/
theorem not_isBypassVertex_thetaGraph_inl_of_one_four {k : ℕ} {p : Fin k → ℕ} {e₀ e : Fin k}
    (h1 : p e₀ = 1) (h4 : 4 ≤ p e) (b : Fin 2) :
    ¬ IsBypassVertex (thetaGraph p) (Sum.inl b) := by
  rw [isBypassVertex_iff]; push Not
  fin_cases b
  · refine ⟨Sum.inl 1, Sum.inr ⟨e, ⟨0, by omega⟩⟩, by simp,
      (thetaGraph_adj_inl_inl p 1 0).mpr ⟨by decide, e₀, h1⟩,
      by simp [thetaGraph_adj_inl_inr], by simp only [thetaGraph_adj_inl_inr]; omega, ?_⟩
    intro u' hu' h1u' hu'0
    rcases (thetaGraph_adj_inr_iff_mem e _ u').mp hu'0.symm with rfl | rfl
    · exact hu' rfl
    · have hne : (0 : ℕ) + 1 ≠ p e - 1 := by omega
      rw [dite_eq_right hne, thetaGraph_adj_inl_inr] at h1u'; dsimp only at h1u'; omega
  · refine ⟨Sum.inl 0, Sum.inr ⟨e, ⟨p e - 2, by omega⟩⟩, by simp,
      (thetaGraph_adj_inl_inl p 0 1).mpr ⟨by decide, e₀, h1⟩, ?_,
      by simp only [thetaGraph_adj_inl_inr]; omega, ?_⟩
    · simp only [thetaGraph_adj_inl_inr]; right; exact ⟨rfl, by omega⟩
    · intro u' hu' h0u' hu'1
      rcases (thetaGraph_adj_inr_iff_mem e _ u').mp hu'1.symm with rfl | rfl
      · have hne0 : p e - 2 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, thetaGraph_adj_inl_inr] at h0u'; omega
      · have h1' : p e - 2 + 1 = p e - 1 := by omega
        rw [dite_eq_left h1'] at hu'; exact hu' rfl

/-- If there are at least `2` arms, every arm has length at least `2`, and some arm `e` has length
at least `3`, then neither branch vertex `Sum.inl b` is a bypass vertex. -/
theorem not_isBypassVertex_thetaGraph_inl_of_two_le_three_le {k : ℕ} {p : Fin k → ℕ}
    (hk : 2 ≤ k) (hge2 : ∀ e' : Fin k, 2 ≤ p e') {e : Fin k} (h3 : 3 ≤ p e) (b : Fin 2) :
    ¬ IsBypassVertex (thetaGraph p) (Sum.inl b) := by
  let e' : Fin k := if e.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hee' : e' ≠ e := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [e'] at hv; split_ifs at hv <;> simp_all
  have he'2 : 2 ≤ p e' := hge2 e'
  rw [isBypassVertex_iff]; push Not
  fin_cases b
  · refine ⟨Sum.inr ⟨e', ⟨0, by omega⟩⟩, Sum.inr ⟨e, ⟨0, by omega⟩⟩,
      fun h ↦ hee' (congrArg Sigma.fst (Sum.inr.inj h)), by simp [thetaGraph_adj_inr_inl],
      by simp [thetaGraph_adj_inl_inr], by simp [thetaGraph_adj_inr_inr, hee'], ?_⟩
    rintro (c | ⟨e'', j⟩) hu' hxu' hu'y
    · have hc : c = 1 := by fin_cases c <;> [exact absurd rfl hu'; rfl]
      subst hc; rw [thetaGraph_adj_inl_inr] at hu'y; dsimp only at hu'y; omega
    · rw [thetaGraph_adj_inr_inr] at hxu' hu'y; dsimp only at hxu' hu'y
      exact hee' (hxu'.1.trans hu'y.1)
  · refine ⟨Sum.inr ⟨e', ⟨p e' - 2, by omega⟩⟩, Sum.inr ⟨e, ⟨p e - 2, by omega⟩⟩,
      fun h ↦ hee' (congrArg Sigma.fst (Sum.inr.inj h)), ?_, ?_,
      by simp [thetaGraph_adj_inr_inr, hee'], ?_⟩
    · simp only [thetaGraph_adj_inr_inl]; right; exact ⟨rfl, by omega⟩
    · simp only [thetaGraph_adj_inl_inr]; right; exact ⟨rfl, by omega⟩
    · rintro (c | ⟨e'', j⟩) hu' hxu' hu'y
      · have hc : c = 0 := by fin_cases c <;> [rfl; exact absurd rfl hu']
        subst hc; rw [thetaGraph_adj_inl_inr] at hu'y; dsimp only at hu'y; omega
      · rw [thetaGraph_adj_inr_inr] at hxu' hu'y; dsimp only at hxu' hu'y
        exact hee' (hxu'.1.trans hu'y.1)

/-- In each of the three zero regimes `(p 0 = 1 ∧ 4 ≤ p 1) ∨ (p 0 = 2 ∧ 3 ≤ p 1) ∨ 3 ≤ p 0`,
`thetaGraph p` has no bypass vertices. -/
theorem bypassVerts_thetaGraph_eq_empty_of_zero_regime {k : ℕ} {p : Fin k → ℕ}
    (hp : IsThetaParams p)
    (hreg : (p ⟨0, by have := hp.1; omega⟩ = 1 ∧ 4 ≤ p ⟨1, by have := hp.1; omega⟩) ∨
      (p ⟨0, by have := hp.1; omega⟩ = 2 ∧ 3 ≤ p ⟨1, by have := hp.1; omega⟩) ∨
      3 ≤ p ⟨0, by have := hp.1; omega⟩) :
    bypassVerts (thetaGraph p) = ∅ := by
  have hk := hp.1
  rw [Set.eq_empty_iff_forall_notMem]
  rintro (b | ⟨e, i⟩) hb
  · rw [mem_bypassVerts_iff] at hb
    rcases hreg with ⟨h01, h14⟩ | ⟨h02, h13⟩ | h03
    · exact not_isBypassVertex_thetaGraph_inl_of_one_four h01 h14 b hb
    · have hge2 : ∀ e' : Fin k, 2 ≤ p e' := fun e' ↦
        h02 ▸ hp.2.1 (Fin.le_def.mpr (Nat.zero_le e'.val))
      exact not_isBypassVertex_thetaGraph_inl_of_two_le_three_le hk hge2 h13 b hb
    · have hge2 : ∀ e' : Fin k, 2 ≤ p e' := fun e' ↦
        (by omega : 2 ≤ p ⟨0, by omega⟩).trans (hp.2.1 (Fin.le_def.mpr (Nat.zero_le e'.val)))
      exact not_isBypassVertex_thetaGraph_inl_of_two_le_three_le hk hge2 h03 b hb
  · rw [mem_bypassVerts_iff] at hb
    rcases hreg with ⟨h01, h14⟩ | ⟨h02, h13⟩ | h03
    · have he1 : 1 ≤ e.val := Nat.pos_of_ne_zero fun he0_val ↦ by
        have hpe1 : p e = 1 := (congrArg p (Fin.ext he0_val)).trans h01
        have := i.isLt; omega
      exact not_isBypassVertex_thetaGraph_inr_of_four_le e
        (h14.trans (hp.2.1 (Fin.le_def.mpr he1))) i hb
    · by_cases he0 : e.val = 0
      · have he2 : p e = 2 := (Fin.ext he0 : e = ⟨0, by omega⟩) ▸ h02
        have hother : ∀ e' : Fin k, e' ≠ e → 3 ≤ p e' := fun e' hee' ↦ h13.trans (hp.2.1
          (Fin.le_def.mpr (Nat.pos_of_ne_zero fun h ↦ hee' (Fin.ext (h.trans he0.symm)))))
        exact not_isBypassVertex_thetaGraph_inr_of_two_unique he2 hother i hb
      · exact not_isBypassVertex_thetaGraph_inr_of_three_le hp (by omega)
          (h13.trans (hp.2.1 (Fin.le_def.mpr (Nat.pos_of_ne_zero he0)))) i hb
    · exact not_isBypassVertex_thetaGraph_inr_of_three_le hp (by omega)
        (h03.trans (hp.2.1 (Fin.le_def.mpr (Nat.zero_le e.val)))) i hb

/-- Exact classification of theta graphs with $\mu_{\mathrm{t}} = 0$: for an admissible parameter
vector `p : Fin k → ℕ`, `totalMutualVisibilityNumber (thetaGraph p) = 0` if and only if
`(p 0 = 1 ∧ 4 ≤ p 1) ∨ (p 0 = 2 ∧ 3 ≤ p 1) ∨ 3 ≤ p 0`. -/
theorem IsThetaParams.totalMutualVisibilityNumber_eq_zero_iff {k : ℕ} {p : Fin k → ℕ}
    (hp : IsThetaParams p) :
    totalMutualVisibilityNumber (thetaGraph p) = 0 ↔
      (p ⟨0, by have := hp.1; omega⟩ = 1 ∧ 4 ≤ p ⟨1, by have := hp.1; omega⟩) ∨
        (p ⟨0, by have := hp.1; omega⟩ = 2 ∧ 3 ≤ p ⟨1, by have := hp.1; omega⟩) ∨
        3 ≤ p ⟨0, by have := hp.1; omega⟩ := by
  have hk := hp.1
  rw [Connected.totalMutualVisibilityNumber_eq_zero_iff_bypassNumber_eq_zero hp.connected,
    bypassNumber_def, Set.ncard_eq_zero (bypassVerts (thetaGraph p)).toFinite]
  refine ⟨fun hemp ↦ ?_, fun hreg ↦ bypassVerts_thetaGraph_eq_empty_of_zero_regime hp hreg⟩
  by_contra hnot
  have h10 : 1 ≤ p ⟨0, by omega⟩ := hp.2.2.1 ⟨0, by omega⟩
  have h21 : 2 ≤ p ⟨1, by omega⟩ := ((isThetaParams_iff_of_two_le hk).mp hp).2.2
  have hmem_empty : ∀ v, ¬ IsBypassVertex (thetaGraph p) v := fun v hv ↦ by
    have : v ∈ bypassVerts (thetaGraph p) := hv
    rw [hemp] at this; exact this
  rcases Nat.lt_or_ge (p ⟨0, by omega⟩) 3 with hlt3 | hge3
  · rcases (by omega : p ⟨0, by omega⟩ = 1 ∨ p ⟨0, by omega⟩ = 2) with h01 | h02
    · have hlt4 : p ⟨1, by omega⟩ ≤ 3 := by by_contra! h4; exact hnot (Or.inl ⟨h01, h4⟩)
      rcases (by omega : p ⟨1, by omega⟩ = 2 ∨ p ⟨1, by omega⟩ = 3) with h12 | h13
      · exact hmem_empty _ (isBypassVertex_thetaGraph_inr_of_one_two h01 h12 ⟨0, by omega⟩)
      · exact hmem_empty _ (isBypassVertex_thetaGraph_inr_of_one_three h01 h13 ⟨0, by omega⟩)
    · have h12 : p ⟨1, by omega⟩ = 2 := by
        by_contra hne; exact hnot (Or.inr (Or.inl ⟨h02, by omega⟩))
      have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      exact hmem_empty _ (isBypassVertex_thetaGraph_inr_of_two_two h01 h02 h12 ⟨0, by omega⟩)
  · exact hnot (Or.inr (Or.inr hge3))

end BypassAndZeroClassification

/-! ### 3. Bypass Over-Visible Theta Family $\Theta_i$ (`2 ≤ i < k`) -/

section OverVisibleThetaFamily

/-- In the theta family $\Theta_i$ (`2 ≤ i < k` with `p e = 2` for `e < i` and `3 ≤ p e` for
`i ≤ e`), the bypass vertices are precisely the `i` internal vertices of the length-`2` arms. -/
theorem bypassVerts_thetaGraph_of_prefix_two {k i : ℕ} {p : Fin k → ℕ} (hp : IsThetaParams p)
    (hi2 : 2 ≤ i) (hik : i < k) (hpref : ∀ e : Fin k, e.val < i → p e = 2)
    (hsuff : ∀ e : Fin k, i ≤ e.val → 3 ≤ p e) :
    bypassVerts (thetaGraph p) =
      {v | ∃ e : Fin k, e.val < i ∧ ∃ h : 0 < p e - 1, v = Sum.inr ⟨e, ⟨0, h⟩⟩} := by
  have hge2 : ∀ e' : Fin k, 2 ≤ p e' := fun e' ↦ by
    by_cases hlt : e'.val < i
    · have := hpref e' hlt; omega
    · have := hsuff e' (by omega); omega
  have hp0 : 2 ≤ p ⟨0, by omega⟩ := hge2 ⟨0, by omega⟩
  ext v
  simp only [mem_bypassVerts_iff, Set.mem_ofPred_eq]
  constructor
  · intro hv
    rcases v with b | ⟨e, j⟩
    · exact absurd hv (not_isBypassVertex_thetaGraph_inl_of_two_le_three_le (by omega) hge2
        (hsuff ⟨i, hik⟩ le_rfl) b)
    · by_cases he : e.val < i
      · have hpe : p e = 2 := hpref e he
        have hj0 : j.val = 0 := by have := j.isLt; omega
        exact ⟨e, he, by omega, sum_inr_eq_of_val_eq hj0⟩
      · exact absurd hv
          (not_isBypassVertex_thetaGraph_inr_of_three_le hp hp0 (hsuff e (by omega)) j)
  · rintro ⟨e, he, hpos, rfl⟩
    let e' : Fin k := if e.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hee' : e ≠ e' := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [e'] at hv; split_ifs at hv <;> simp_all
    have he' : e'.val < i := by
      by_cases he0 : e.val = 0
      · simp only [e', he0, ↓reduceIte, Fin.val_mk]; omega
      · simp only [e', he0, ↓reduceIte]; omega
    exact isBypassVertex_thetaGraph_inr_of_two_two hee' (hpref e he) (hpref e' he') ⟨0, hpos⟩

/-- In the theta family $\Theta_i$ (`2 ≤ i < k`), the bypass number equals `i`. -/
theorem bypassNumber_thetaGraph_of_prefix_two {k i : ℕ} {p : Fin k → ℕ} (hp : IsThetaParams p)
    (hi2 : 2 ≤ i) (hik : i < k) (hpref : ∀ e : Fin k, e.val < i → p e = 2)
    (hsuff : ∀ e : Fin k, i ≤ e.val → 3 ≤ p e) :
    bypassNumber (thetaGraph p) = i := by
  rw [bypassNumber_def, bypassVerts_thetaGraph_of_prefix_two hp hi2 hik hpref hsuff]
  let f : Fin i → Fin 2 ⊕ Σ e : Fin k, Fin (p e - 1) := fun j ↦
    Sum.inr ⟨⟨j.val, by omega⟩, ⟨0, by have := hpref ⟨j.val, by omega⟩ j.isLt; omega⟩⟩
  have hinj : Function.Injective f := fun j₁ j₂ h ↦
    Fin.ext (congrArg (fun x : Fin k ↦ x.val) (congrArg Sigma.fst (Sum.inr.inj h)))
  have hrange : Set.range f =
      {v | ∃ e : Fin k, e.val < i ∧ ∃ h : 0 < p e - 1, v = Sum.inr ⟨e, ⟨0, h⟩⟩} := by
    ext v; simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, j.isLt,
        by have := hpref ⟨j.val, by omega⟩ j.isLt; omega, hj.symm⟩,
      fun ⟨e, he, _, heq⟩ ↦ ⟨⟨e.val, he⟩, heq.symm⟩⟩
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_fin]

/-- In the theta family $\Theta_i$ (`2 ≤ i < k`), the bypass set `bypassVerts (thetaGraph p)` is
an independent set. -/
theorem isIndepSet_bypassVerts_thetaGraph_of_prefix_two {k i : ℕ} {p : Fin k → ℕ}
    (hp : IsThetaParams p) (hi2 : 2 ≤ i) (hik : i < k)
    (hpref : ∀ e : Fin k, e.val < i → p e = 2) (hsuff : ∀ e : Fin k, i ≤ e.val → 3 ≤ p e) :
    (thetaGraph p).IsIndepSet (bypassVerts (thetaGraph p)) := by
  rw [bypassVerts_thetaGraph_of_prefix_two hp hi2 hik hpref hsuff]
  rintro u ⟨e₁, _, _, rfl⟩ v ⟨e₂, _, _, rfl⟩ huv hadj
  rw [thetaGraph_adj_inr_inr] at hadj; dsimp only at hadj
  obtain ⟨rfl, h | h⟩ := hadj <;> omega

private lemma mem_support_of_mem_internalVertices {V : Type*} {G : SimpleGraph V} :
    ∀ {u v x : V} {w : G.Walk u v}, x ∈ w.internalVertices → x ∈ w.support
  | _, _, _, .nil, hx => by simp at hx
  | _, _, _, .cons _ .nil, hx => by simp at hx
  | _, _, _, .cons _ (.cons _ _), hx =>
    List.mem_of_mem_tail (List.mem_of_mem_dropLast (Walk.internalVertices_def _ ▸ hx))

private lemma mem_support_and_ne_of_mem_internalVertices_isPath {V : Type*} {G : SimpleGraph V}
    {u v x : V} {w : G.Walk u v} (hw : w.IsPath) (hx : x ∈ w.internalVertices) :
    x ∈ w.support ∧ x ≠ u ∧ x ≠ v := by
  refine ⟨mem_support_of_mem_internalVertices hx, ?_, ?_⟩
  · rintro rfl; rw [Walk.internalVertices_def] at hx
    exact hw.start_notMem_tail_support (List.mem_of_mem_dropLast hx)
  · rintro rfl
    have hxrev : x ∈ w.reverse.internalVertices := by
      rw [Walk.internalVertices_reverse, List.mem_reverse]; exact hx
    rw [Walk.internalVertices_def] at hxrev
    exact hw.reverse.start_notMem_tail_support (List.mem_of_mem_dropLast hxrev)

private lemma thetaGraph_inl_mem_support_of_deg2_internal {k : ℕ} {p : Fin k → ℕ}
    {u v : Fin 2 ⊕ Σ e : Fin k, Fin (p e - 1)} {w : (thetaGraph p).Walk u v} (hw : w.IsPath)
    {e : Fin k} (he : p e = 2) {h : 0 < p e - 1}
    (hz_supp : Sum.inr ⟨e, ⟨0, h⟩⟩ ∈ w.support) (hzu : Sum.inr ⟨e, ⟨0, h⟩⟩ ≠ u)
    (hzv : Sum.inr ⟨e, ⟨0, h⟩⟩ ≠ v) :
    Sum.inl 0 ∈ w.support ∧ Sum.inl 1 ∈ w.support := by
  classical
  let z : Fin 2 ⊕ Σ e' : Fin k, Fin (p e' - 1) := Sum.inr ⟨e, ⟨0, h⟩⟩
  let q := w.takeUntil z hz_supp
  let r := w.dropUntil z hz_supp
  have hqnil : ¬ q.Nil := (Walk.nil_takeUntil w hz_supp).not.mpr hzu.symm
  have hrnil : ¬ r.Nil := Walk.not_nil_of_ne hzv
  have hw_supp : w.support = q.dropLast.support ++ (z :: r.tail.support) := by
    have h1 : w.support = (q.append r).support :=
      congrArg Walk.support (Walk.take_spec w hz_supp).symm
    rw [h1, Walk.support_append, ← q.support_dropLast_concat hqnil,
      ← r.support_tail_of_not_nil hrnil, List.append_assoc, List.singleton_append]
  have hnd : (q.dropLast.support ++ (z :: r.tail.support)).Nodup := hw_supp ▸ hw.support_nodup
  have hdisj := List.disjoint_of_nodup_append hnd
  have hne : q.penultimate ≠ r.snd := fun heq ↦ hdisj q.dropLast.end_mem_support
    (List.mem_cons_of_mem _ (by rw [heq]; exact r.tail.start_mem_support))
  have ha_supp : q.penultimate ∈ w.support := by
    rw [hw_supp, List.mem_append]; exact Or.inl q.dropLast.end_mem_support
  have hb_supp : r.snd ∈ w.support := by
    rw [hw_supp, List.mem_append]; exact Or.inr (List.mem_cons_of_mem _ r.tail.start_mem_support)
  have ha_adj := (thetaGraph_adj_inr_of_eq_two he ⟨0, h⟩ q.penultimate).mp
    (q.adj_penultimate hqnil).symm
  have hb_adj := (thetaGraph_adj_inr_of_eq_two he ⟨0, h⟩ r.snd).mp (r.adj_snd hrnil)
  rcases ha_adj with ha0 | ha1 <;> rcases hb_adj with hb0 | hb1
  · exact absurd (ha0.trans hb0.symm) hne
  · exact ⟨ha0 ▸ ha_supp, hb1 ▸ hb_supp⟩
  · exact ⟨hb0 ▸ hb_supp, ha1 ▸ ha_supp⟩
  · exact absurd (ha1.trans hb1.symm) hne

/-- In the theta family $\Theta_i$ (`2 ≤ i < k`), removing any single bypass vertex
`Sum.inr ⟨e₀, ⟨0, _⟩⟩` (`e₀.val < i`) yields a total mutual-visibility set. -/
theorem isTotalMutualVisibilitySet_bypassVerts_sdiff_singleton_of_prefix_two
    {k i : ℕ} {p : Fin k → ℕ} (hp : IsThetaParams p) (hi2 : 2 ≤ i) (hik : i < k)
    (hpref : ∀ e : Fin k, e.val < i → p e = 2) (hsuff : ∀ e : Fin k, i ≤ e.val → 3 ≤ p e)
    (e₀ : Fin k) (he₀ : e₀.val < i) :
    IsTotalMutualVisibilitySet (thetaGraph p)
      (bypassVerts (thetaGraph p) \
        {Sum.inr ⟨e₀, ⟨0, by have := hpref e₀ he₀; omega⟩⟩}) := by
  classical
  have hbp := bypassVerts_thetaGraph_of_prefix_two hp hi2 hik hpref hsuff
  let v₀ : Fin 2 ⊕ Σ e : Fin k, Fin (p e - 1) :=
    Sum.inr ⟨e₀, ⟨0, by have := hpref e₀ he₀; omega⟩⟩
  let S := bypassVerts (thetaGraph p) \ {v₀}
  have hv₀0 : (thetaGraph p).Adj (Sum.inl 0) v₀ :=
    ((thetaGraph_adj_inr_of_eq_two (hpref e₀ he₀) ⟨0, _⟩ (Sum.inl 0)).mpr (Or.inl rfl)).symm
  have hv₀1 : (thetaGraph p).Adj (Sum.inl 1) v₀ :=
    ((thetaGraph_adj_inr_of_eq_two (hpref e₀ he₀) ⟨0, _⟩ (Sum.inl 1)).mpr (Or.inr rfl)).symm
  intro x y
  obtain ⟨p₀, hlen₀⟩ := (hp.connected x y).exists_walk_length_eq_edist
  by_cases hhit : ∃ s ∈ p₀.internalVertices, s ∈ S
  · obtain ⟨s, hs_int, hsS⟩ := hhit
    have hp₀ : p₀.IsPath := p₀.isPath_of_length_eq_edist hlen₀
    obtain ⟨hsp, hsx, hsy⟩ := mem_support_and_ne_of_mem_internalVertices_isPath hp₀ hs_int
    have hsbp : s ∈ bypassVerts (thetaGraph p) := hsS.1
    rw [hbp] at hsbp
    obtain ⟨e, he, hpe, rfl⟩ := hsbp
    let q := p₀.takeUntil (Sum.inr ⟨e, ⟨0, hpe⟩⟩) hsp
    let r := p₀.dropUntil (Sum.inr ⟨e, ⟨0, hpe⟩⟩) hsp
    have hqnil : ¬ q.Nil := (Walk.nil_takeUntil p₀ hsp).not.mpr hsx.symm
    have hrnil : ¬ r.Nil := Walk.not_nil_of_ne hsy
    have hqr_len : q.length + r.length = p₀.length := by rw [← Walk.length_append, Walk.take_spec]
    have hp₀_supp : p₀.support =
        q.dropLast.support ++ (Sum.inr ⟨e, ⟨0, hpe⟩⟩ :: r.tail.support) := by
      have h1 : p₀.support = (q.append r).support :=
        congrArg Walk.support (Walk.take_spec p₀ hsp).symm
      rw [h1, Walk.support_append, ← q.support_dropLast_concat hqnil,
        ← r.support_tail_of_not_nil hrnil, List.append_assoc, List.singleton_append]
    have hnd : (q.dropLast.support ++ (Sum.inr ⟨e, ⟨0, hpe⟩⟩ :: r.tail.support)).Nodup :=
      hp₀_supp ▸ hp₀.support_nodup
    have hdisj := List.disjoint_of_nodup_append hnd
    have hqp_inl : q.penultimate = Sum.inl 0 ∨ q.penultimate = Sum.inl 1 :=
      (thetaGraph_adj_inr_of_eq_two (hpref e he) ⟨0, hpe⟩ q.penultimate).mp
        (q.adj_penultimate hqnil).symm
    have hrs_inl : r.snd = Sum.inl 0 ∨ r.snd = Sum.inl 1 :=
      (thetaGraph_adj_inr_of_eq_two (hpref e he) ⟨0, hpe⟩ r.snd).mp (r.adj_snd hrnil)
    have hadj_v₀₁ : (thetaGraph p).Adj q.penultimate v₀ := by
      rcases hqp_inl with h | h <;> rw [h] <;> assumption
    have hadj_v₀₂ : (thetaGraph p).Adj v₀ r.snd := by
      rcases hrs_inl with h | h <;> rw [h] <;> [exact hv₀0.symm; exact hv₀1.symm]
    have hql := Walk.length_dropLast_add_one hqnil
    have hrl := Walk.length_tail_add_one hrnil
    have hv₀_q : v₀ ∉ q.dropLast.support := fun hv₀q ↦ by
      have hsp' := congrArg Walk.length (Walk.take_spec q.dropLast hv₀q)
      rw [Walk.length_append] at hsp'
      let p' : (thetaGraph p).Walk x y :=
        (q.dropLast.takeUntil v₀ hv₀q).append (Walk.cons hadj_v₀₂ r.tail)
      have hlt : p'.length < p₀.length := by
        simp only [p', Walk.length_append, Walk.length_cons]; omega
      exact not_lt_of_ge (Nat.cast_le.mp (hlen₀ ▸ edist_le p')) hlt
    have hv₀_r : v₀ ∉ r.tail.support := fun hv₀r ↦ by
      have hsp' := congrArg Walk.length (Walk.take_spec r.tail hv₀r)
      rw [Walk.length_append] at hsp'
      let p' : (thetaGraph p).Walk x y :=
        q.dropLast.append (Walk.cons hadj_v₀₁ (r.tail.dropUntil v₀ hv₀r))
      have hlt : p'.length < p₀.length := by
        simp only [p', Walk.length_append, Walk.length_cons]; omega
      exact not_lt_of_ge (Nat.cast_le.mp (hlen₀ ▸ edist_le p')) hlt
    let p₁ : (thetaGraph p).Walk x y :=
      q.dropLast.append (Walk.cons hadj_v₀₁ (Walk.cons hadj_v₀₂ r.tail))
    have hlen₁ : p₁.length = p₀.length := by
      simp only [p₁, Walk.length_append, Walk.length_cons]; omega
    have hlen₁_ed : (p₁.length : ℕ∞) = (thetaGraph p).edist x y := by rw [hlen₁, hlen₀]
    have hp₁ : p₁.IsPath := p₁.isPath_of_length_eq_edist hlen₁_ed
    have hqdrop_path : q.dropLast.IsPath := (Walk.isPath_def _).mpr (List.nodup_append.mp hnd).1
    have hrtail_path : r.tail.IsPath :=
      (Walk.isPath_def _).mpr (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
    refine ⟨p₁, hlen₁_ed, fun z hz hzS ↦ ?_⟩
    obtain ⟨hz_supp, hzx, hzy⟩ := mem_support_and_ne_of_mem_internalVertices_isPath hp₁ hz
    have hzbp : z ∈ bypassVerts (thetaGraph p) := hzS.1
    rw [hbp] at hzbp
    obtain ⟨ez, hez, hpez, rfl⟩ := hzbp
    simp only [p₁, Walk.support_append, Walk.support_cons, List.tail_cons,
      List.mem_append, List.mem_cons] at hz_supp
    rcases hz_supp with hzq | hzv₀ | hzr
    · have hza : Sum.inr ⟨ez, ⟨0, hpez⟩⟩ ≠ q.penultimate := by
        rcases hqp_inl with h | h <;> rw [h] <;> simp
      obtain ⟨_, _⟩ := thetaGraph_inl_mem_support_of_deg2_internal hqdrop_path
        (hpref ez hez) hzq hzx hza
      have hrs_in : r.snd ∈ q.dropLast.support := by
        rcases hrs_inl with h | h <;> rwa [h]
      exact hdisj hrs_in (List.mem_cons_of_mem _ r.tail.start_mem_support)
    · exact hzS.2 hzv₀
    · have hzb : Sum.inr ⟨ez, ⟨0, hpez⟩⟩ ≠ r.snd := by
        rcases hrs_inl with h | h <;> rw [h] <;> simp
      obtain ⟨_, _⟩ := thetaGraph_inl_mem_support_of_deg2_internal hrtail_path
        (hpref ez hez) hzr hzb hzy
      have hqp_in : q.penultimate ∈ r.tail.support := by
        rcases hqp_inl with h | h <;> rwa [h]
      exact hdisj q.dropLast.end_mem_support (List.mem_cons_of_mem _ hqp_in)
  · push Not at hhit
    exact ⟨p₀, hlen₀, hhit⟩

/-- Removing a single bypass vertex `Sum.inr ⟨e₀, ⟨0, _⟩⟩` (`e₀.val < i`) from
`bypassVerts (thetaGraph p)` in the theta family $\Theta_i$ leaves a set of cardinality `i - 1`. -/
theorem ncard_bypassVerts_sdiff_singleton_of_prefix_two
    {k i : ℕ} {p : Fin k → ℕ} (hp : IsThetaParams p) (hi2 : 2 ≤ i) (hik : i < k)
    (hpref : ∀ e : Fin k, e.val < i → p e = 2) (hsuff : ∀ e : Fin k, i ≤ e.val → 3 ≤ p e)
    (e₀ : Fin k) (he₀ : e₀.val < i) :
    (bypassVerts (thetaGraph p) \
      {Sum.inr ⟨e₀, ⟨0, by have := hpref e₀ he₀; omega⟩⟩}).ncard = i - 1 := by
  let v₀ : Fin 2 ⊕ Σ e : Fin k, Fin (p e - 1) :=
    Sum.inr ⟨e₀, ⟨0, by have := hpref e₀ he₀; omega⟩⟩
  have hv₀ : v₀ ∈ bypassVerts (thetaGraph p) := by
    rw [bypassVerts_thetaGraph_of_prefix_two hp hi2 hik hpref hsuff]
    exact ⟨e₀, he₀, by have := hpref e₀ he₀; omega, rfl⟩
  have hins : insert v₀ (bypassVerts (thetaGraph p) \ {v₀}) = bypassVerts (thetaGraph p) :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hv₀)
  have hcard_ins := Set.ncard_insert_of_notMem
    (show v₀ ∉ bypassVerts (thetaGraph p) \ {v₀} from fun h ↦ h.2 rfl)
    (bypassVerts (thetaGraph p) \ {v₀}).toFinite
  rw [hins, ← bypassNumber_def, bypassNumber_thetaGraph_of_prefix_two hp hi2 hik hpref hsuff]
    at hcard_ins
  change (bypassVerts (thetaGraph p) \ {v₀}).ncard = i - 1; omega

/-- In the theta family $\Theta_i$ (`2 ≤ i < k`), the full bypass set `bypassVerts (thetaGraph p)`
is not a total mutual-visibility set. -/
theorem not_isTotalMutualVisibilitySet_bypassVerts_of_prefix_two {k i : ℕ} {p : Fin k → ℕ}
    (hp : IsThetaParams p) (hi2 : 2 ≤ i) (hik : i < k)
    (hpref : ∀ e : Fin k, e.val < i → p e = 2) (hsuff : ∀ e : Fin k, i ≤ e.val → 3 ≤ p e) :
    ¬ IsTotalMutualVisibilitySet (thetaGraph p) (bypassVerts (thetaGraph p)) := by
  intro htot
  have hnadj : ¬ (thetaGraph p).Adj (Sum.inl 0) (Sum.inl 1) := by
    rw [thetaGraph_adj_inl_inl]
    rintro ⟨_, e, he⟩
    by_cases hlt : e.val < i
    · have := hpref e hlt; omega
    · have := hsuff e (by omega); omega
  have h0i : (⟨0, by omega⟩ : Fin k).val < i := by dsimp; omega
  have hp0 : p ⟨0, by omega⟩ = 2 := hpref ⟨0, by omega⟩ h0i
  let m₀ : Fin 2 ⊕ Σ e : Fin k, Fin (p e - 1) :=
    Sum.inr ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
  have hm₀_mem : m₀ ∈ (thetaGraph p).commonNeighbors (Sum.inl 0) (Sum.inl 1) := by
    rw [mem_commonNeighbors]
    refine ⟨?_, ?_⟩
    · simp only [m₀, thetaGraph_adj_inl_inr]; left; trivial
    · simp only [m₀, thetaGraph_adj_inl_inr]; right; exact ⟨trivial, by dsimp; omega⟩
  have hed : (thetaGraph p).edist (Sum.inl 0) (Sum.inl 1) = 2 :=
    edist_eq_two_iff.mpr ⟨by simp, hnadj, ⟨m₀, hm₀_mem⟩⟩
  obtain ⟨w, hlen, hint⟩ := htot (u := Sum.inl 0) (v := Sum.inl 1)
  obtain ⟨hlist, hmem⟩ := Walk.internalVertices_length_two (Nat.cast_injective (hlen.trans hed))
  rw [mem_commonNeighbors] at hmem
  have hm_bp : w.getVert 1 ∈ bypassVerts (thetaGraph p) := by
    rw [bypassVerts_thetaGraph_of_prefix_two hp hi2 hik hpref hsuff]
    rcases hget : w.getVert 1 with b | ⟨e, j⟩
    · exfalso; have h0b := hmem.1; rw [hget] at h0b
      fin_cases b
      · exact (thetaGraph p).ne_of_adj h0b rfl
      · exact hnadj h0b
    · have h0e := hmem.1; have h1e := hmem.2
      rw [hget, thetaGraph_adj_inl_inr] at h0e h1e; dsimp only at h0e h1e
      have hj0 : j.val = 0 := by rcases h0e with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h; cases h]
      have hj1 : j.val + 1 = p e - 1 := by rcases h1e with ⟨h, _⟩ | ⟨_, h⟩ <;> [cases h; exact h]
      have he2 : p e = 2 := by omega
      have hei : e.val < i := by by_contra hge; have := hsuff e (by omega); omega
      exact ⟨e, hei, by omega, sum_inr_eq_of_val_eq hj0⟩
  exact hint (w.getVert 1) (hlist ▸ List.mem_singleton_self _) hm_bp

/-- In the theta family $\Theta_i$ (`2 ≤ i < k`), the total mutual-visibility number equals
`i - 1`. -/
theorem totalMutualVisibilityNumber_thetaGraph_of_prefix_two {k i : ℕ} {p : Fin k → ℕ}
    (hp : IsThetaParams p) (hi2 : 2 ≤ i) (hik : i < k)
    (hpref : ∀ e : Fin k, e.val < i → p e = 2) (hsuff : ∀ e : Fin k, i ≤ e.val → 3 ≤ p e) :
    totalMutualVisibilityNumber (thetaGraph p) = i - 1 := by
  let e₀ : Fin k := ⟨0, by omega⟩
  have he₀ : e₀.val < i := by dsimp [e₀]; omega
  have hS := isTotalMutualVisibilitySet_bypassVerts_sdiff_singleton_of_prefix_two
    hp hi2 hik hpref hsuff e₀ he₀
  have hcardS := ncard_bypassVerts_sdiff_singleton_of_prefix_two
    hp hi2 hik hpref hsuff e₀ he₀
  have hge : i - 1 ≤ totalMutualVisibilityNumber (thetaGraph p) :=
    hcardS ▸ hS.ncard_le_totalMutualVisibilityNumber
  have hle_i : totalMutualVisibilityNumber (thetaGraph p) ≤ i := by
    rw [← bypassNumber_thetaGraph_of_prefix_two hp hi2 hik hpref hsuff]
    exact totalMutualVisibilityNumber_le_bypassNumber (thetaGraph p)
  refine le_antisymm ?_ hge
  by_contra! hgt
  have heq_i : totalMutualVisibilityNumber (thetaGraph p) = i := by omega
  obtain ⟨S, hStot, hScard⟩ := Connected.exists_isTotalMutualVisibilitySet_ncard_eq hp.connected
  rw [heq_i] at hScard
  have heq_bp : S = bypassVerts (thetaGraph p) := Set.eq_of_subset_of_ncard_le
    hStot.subset_bypassVerts
    (by rw [hScard, ← bypassNumber_def,
      bypassNumber_thetaGraph_of_prefix_two hp hi2 hik hpref hsuff])
    (bypassVerts (thetaGraph p)).toFinite
  exact not_isTotalMutualVisibilitySet_bypassVerts_of_prefix_two hp hi2 hik hpref hsuff
    (heq_bp ▸ hStot)

/-- Every theta graph $\Theta_i$ (`2 ≤ i < k` with `p e = 2` for `e < i` and `3 ≤ p e` for
`i ≤ e`) is bypass over-visible. -/
theorem isBypassOverVisible_thetaGraph_of_prefix_two {k i : ℕ} {p : Fin k → ℕ}
    (hp : IsThetaParams p) (hi2 : 2 ≤ i) (hik : i < k)
    (hpref : ∀ e : Fin k, e.val < i → p e = 2) (hsuff : ∀ e : Fin k, i ≤ e.val → 3 ≤ p e) :
    IsBypassOverVisible (thetaGraph p) := by
  let e₀ : Fin k := ⟨0, by omega⟩
  have he₀ : e₀.val < i := by dsimp [e₀]; omega
  let v₀ : Fin 2 ⊕ Σ e : Fin k, Fin (p e - 1) :=
    Sum.inr ⟨e₀, ⟨0, by have := hpref e₀ he₀; omega⟩⟩
  refine ⟨bypassVerts (thetaGraph p), bypassVerts (thetaGraph p) \ {v₀},
    isIndepSet_bypassVerts_thetaGraph_of_prefix_two hp hi2 hik hpref hsuff, Set.Subset.rfl, ?_,
    isTotalMutualVisibilitySet_bypassVerts_sdiff_singleton_of_prefix_two
      hp hi2 hik hpref hsuff e₀ he₀, ?_⟩
  · refine ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun heq ↦ ?_⟩
    have hv₀ : v₀ ∈ bypassVerts (thetaGraph p) := by
      rw [bypassVerts_thetaGraph_of_prefix_two hp hi2 hik hpref hsuff]
      exact ⟨e₀, he₀, by have := hpref e₀ he₀; omega, rfl⟩
    have hmem : v₀ ∈ bypassVerts (thetaGraph p) \ {v₀} := by rw [heq]; exact hv₀
    exact hmem.2 rfl
  · rw [ncard_bypassVerts_sdiff_singleton_of_prefix_two hp hi2 hik hpref hsuff e₀ he₀,
      totalMutualVisibilityNumber_thetaGraph_of_prefix_two hp hi2 hik hpref hsuff]

end OverVisibleThetaFamily

/-! ### 4. Concrete Witnesses -/

section Witnesses

private lemma isThetaParams_one_four : IsThetaParams ![1, 4] :=
  (isThetaParams_iff_of_two_le le_rfl).mpr ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;>
    simp_all, by decide, by decide⟩

private lemma isThetaParams_two_two_four : IsThetaParams ![2, 2, 4] :=
  (isThetaParams_iff_of_two_le (by decide)).mpr ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;>
    simp_all, by decide, by decide⟩

/-- Zero-regime witness: `totalMutualVisibilityNumber (thetaGraph ![1, 4]) = 0`. -/
theorem totalMutualVisibilityNumber_thetaGraph_one_four_eq_zero :
    totalMutualVisibilityNumber (thetaGraph ![1, 4]) = 0 :=
  isThetaParams_one_four.totalMutualVisibilityNumber_eq_zero_iff.mpr (Or.inl ⟨rfl, by decide⟩)

/-- Negative over-visibility witness: `thetaGraph ![1, 4]` is not bypass over-visible. -/
theorem not_isBypassOverVisible_thetaGraph_one_four :
    ¬ IsBypassOverVisible (thetaGraph ![1, 4]) := by
  rintro ⟨U, _, _, hBP, hSU, _, _⟩
  obtain ⟨u, huU, _⟩ := Set.exists_of_ssubset hSU
  have hmem := hBP huU
  rw [bypassVerts_thetaGraph_eq_empty_of_zero_regime isThetaParams_one_four
    (Or.inl ⟨rfl, by decide⟩)] at hmem
  exact hmem

/-- Over-visible theta witness: `totalMutualVisibilityNumber (thetaGraph ![2, 2, 4]) = 1`. -/
theorem totalMutualVisibilityNumber_thetaGraph_two_two_four_eq_one :
    totalMutualVisibilityNumber (thetaGraph ![2, 2, 4]) = 1 :=
  totalMutualVisibilityNumber_thetaGraph_of_prefix_two isThetaParams_two_two_four le_rfl (by decide)
    (fun e he ↦ by fin_cases e <;> simp_all) (fun e he ↦ by fin_cases e <;> simp_all)

/-- Positive witness for `IsBypassOverVisible`: `thetaGraph ![2, 2, 4]` ($\Theta(2, 2, 4)$) is
bypass over-visible. -/
theorem isBypassOverVisible_thetaGraph_two_two_four :
    IsBypassOverVisible (thetaGraph ![2, 2, 4]) :=
  isBypassOverVisible_thetaGraph_of_prefix_two isThetaParams_two_two_four le_rfl (by decide)
    (fun e he ↦ by fin_cases e <;> simp_all) (fun e he ↦ by fin_cases e <;> simp_all)

end Witnesses

end PaperLib.SimpleGraph
