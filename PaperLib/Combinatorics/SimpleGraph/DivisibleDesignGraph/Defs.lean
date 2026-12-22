/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.BlockDesign.GroupDivisible
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

/-!
# Deza Graphs, Divisible Design Graphs, and Canonical Quotient Matrices

This module develops Deza graphs, divisible design graphs (DDGs), proper DDGs, their parameter
and adjacency-matrix identities, their canonical equitable quotient matrices over $\mathbb{R}$,
and concrete positive and negative witnesses.

## Main definitions

- `PaperLib.SimpleGraph.IsDezaGraphWith`: Deza graphs with parameters `(v, k, b, a)`.
- `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith`: divisible design graphs with parameters
  `(nVerts, K, lam₁, lam₂; m, n)` relative to a group map `g : V → ι`.
- `PaperLib.SimpleGraph.IsProperDDG`: proper divisible design graphs (`1 < m`, `1 < n`,
  `lam₁ ≠ lam₂`).
- `PaperLib.SimpleGraph.ddgQuotientMatrix`: canonical quotient matrix over `ℝ` with respect to a
  group map `g : V → ι` and group size `n`.

## Main results

- **Deza graphs (`PaperLib.SimpleGraph`)**:
  - `PaperLib.SimpleGraph.isDezaGraphWith_def`, `PaperLib.SimpleGraph.isDezaGraphWith_iff`,
    `PaperLib.SimpleGraph.Iso.isDezaGraphWith`, `PaperLib.SimpleGraph.Iso.isDezaGraphWith_iff`.
- **Divisible design graphs (`PaperLib.SimpleGraph`)**:
  - `PaperLib.SimpleGraph.isDivisibleDesignGraphWith_def`,
    `PaperLib.SimpleGraph.isDivisibleDesignGraphWith_iff`,
    `PaperLib.SimpleGraph.isProperDDG_def`, `PaperLib.SimpleGraph.isProperDDG_iff`.
  - `PaperLib.SimpleGraph.Iso.isDivisibleDesignGraphWith`,
    `PaperLib.SimpleGraph.Iso.isDivisibleDesignGraphWith_iff`,
    `PaperLib.SimpleGraph.Iso.isDivisibleDesignGraphWith_symm_iff`,
    `PaperLib.SimpleGraph.Iso.isProperDDG`, `PaperLib.SimpleGraph.Iso.isProperDDG_iff`,
    `PaperLib.SimpleGraph.Iso.isProperDDG_symm_iff`.
  - `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.isDezaGraphWith`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.card_eq_mul`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.K_pos`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.K_add_one_lt_card`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.m_pos`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.n_pos`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.param_eq`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.adjMatrix_sq_eq`.
- **Canonical quotient matrix (`PaperLib.SimpleGraph`)**:
  - `PaperLib.SimpleGraph.ddgQuotientMatrix_def`, `PaperLib.SimpleGraph.ddgQuotientMatrix_apply`,
    `PaperLib.SimpleGraph.isSymm_ddgQuotientMatrix`,
    `PaperLib.SimpleGraph.sum_sq_ddgQuotientMatrix_eq_trace_sq`,
    `PaperLib.SimpleGraph.trace_ddgQuotientMatrix_nonneg`.
  - `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.adjMatrix_mul_groupBlockMatrix`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.isEquitablePartition_ddgQuotientMatrix`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.exists_nat_ddgQuotientMatrix`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.sum_row_ddgQuotientMatrix`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.trace_ddgQuotientMatrix_sq`,
    `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.trace_ddgQuotientMatrix_le`.
- **Positive and negative witnesses (`PaperLib.SimpleGraph`)**:
  - `PaperLib.SimpleGraph.isDezaGraphWith_cycleGraph_six`,
    `PaperLib.SimpleGraph.exists_not_isDezaGraphWith`,
    `PaperLib.SimpleGraph.isDivisibleDesignGraphWith_cycleGraph_six`,
    `PaperLib.SimpleGraph.isProperDDG_cycleGraph_six`,
    `PaperLib.SimpleGraph.not_isDivisibleDesignGraphWith_bot_fin_four`,
    `PaperLib.SimpleGraph.not_isProperDDG_bot_fin_four`,
    `PaperLib.SimpleGraph.not_isDivisibleDesignGraphWith_top_fin_four`,
    `PaperLib.SimpleGraph.not_isProperDDG_top_fin_four`.

## References

- M. Erickson, S. Fernando, W. H. Haemers, D. Hardy, and J. Hemmeter,
  *Deza graphs: A generalization of strongly regular graphs*,
  J. Combin. Des. 7 (1999), no. 6, 395–405,
  DOI `10.1002/(SICI)1520-6610(1999)7:6<395::AID-JCD1>3.0.CO;2-U`.
- W. H. Haemers, H. Kharaghani, and M. A. Meulenberg,
  *Divisible design graphs*,
  J. Combin. Theory Ser. A 118 (2011), no. 3, 978–992,
  DOI `10.1016/j.jcta.2010.10.003`.
- A. E. Brouwer and W. H. Haemers,
  *Spectra of Graphs*,
  Universitext, Springer, 2012,
  DOI `10.1007/978-1-4614-1939-6`, ISBN `978-1-4614-1938-9`.
* Alexander L. Gavrilyuk, Vladislav V. Kabanov, *Strongly regular graphs decomposable into a
  divisible design graph and a Hoffman coclique*, arXiv:2306.08369 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Section 1: Deza Graphs -/

section DezaGraph

/-- A finite simple graph `G` is a **Deza graph** with parameters `(v, k, b, a)` (`a ≤ b`) if
`|V| = v`, `G` is `k`-regular, and every pair of distinct vertices has either `b` or `a` common
neighbors. -/
structure IsDezaGraphWith {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v k b a : ℕ) : Prop where
  /-- The vertex set has cardinality `v`. -/
  card : Fintype.card V = v
  /-- Lower common-neighbor parameter `a` is at most upper parameter `b`. -/
  a_le_b : a ≤ b
  /-- The graph `G` is regular of degree `k`. -/
  regular : G.IsRegularOfDegree k
  /-- Any two distinct vertices have either `b` or `a` common neighbors. -/
  commonNeighbors_eq_or :
    Pairwise fun u w ↦
      Fintype.card (G.commonNeighbors u w) = b ∨ Fintype.card (G.commonNeighbors u w) = a

/-- Definitional characterization of `PaperLib.SimpleGraph.IsDezaGraphWith`. -/
theorem isDezaGraphWith_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v k b a : ℕ) :
    IsDezaGraphWith G v k b a ↔
      Fintype.card V = v ∧ a ≤ b ∧ G.IsRegularOfDegree k ∧
        Pairwise fun u w ↦
          Fintype.card (G.commonNeighbors u w) = b ∨
            Fintype.card (G.commonNeighbors u w) = a :=
  ⟨fun h ↦ ⟨h.card, h.a_le_b, h.regular, h.commonNeighbors_eq_or⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Logical equivalence unfolding `PaperLib.SimpleGraph.IsDezaGraphWith`. -/
@[grind =]
theorem isDezaGraphWith_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k b a : ℕ} :
    IsDezaGraphWith G v k b a ↔
      Fintype.card V = v ∧ a ≤ b ∧ G.IsRegularOfDegree k ∧
        Pairwise fun u w ↦
          Fintype.card (G.commonNeighbors u w) = b ∨
            Fintype.card (G.commonNeighbors u w) = a :=
  isDezaGraphWith_def G v k b a

private lemma iso_degree_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (w : W) :
    H.degree w = G.degree (φ.symm w) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun v _ ↦ φ v) ?_ ?_ ?_).symm
  · intro v hv
    rw [mem_neighborFinset] at hv ⊢
    rw [← φ.apply_symm_apply w]
    exact φ.map_adj_iff.mpr hv
  · intro v₁ _ v₂ _ hv
    exact φ.injective hv
  · intro u hu
    rw [mem_neighborFinset] at hu
    refine ⟨φ.symm u, ?_, φ.apply_symm_apply u⟩
    rw [mem_neighborFinset, ← φ.map_adj_iff, φ.apply_symm_apply, φ.apply_symm_apply]
    exact hu

private lemma iso_card_commonNeighbors {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (u' w' : W) :
    Fintype.card (H.commonNeighbors u' w') =
      Fintype.card (G.commonNeighbors (φ.symm u') (φ.symm w')) := by
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, ?_⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨φ x, ?_⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x) }
  · simp only [mem_commonNeighbors] at hy ⊢
    exact ⟨φ.symm.map_adj_iff.mpr hy.1, φ.symm.map_adj_iff.mpr hy.2⟩
  · simp only [mem_commonNeighbors] at hx ⊢
    rw [← φ.apply_symm_apply u', ← φ.apply_symm_apply w']
    exact ⟨φ.map_adj_iff.mpr hx.1, φ.map_adj_iff.mpr hx.2⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsDezaGraphWith`. -/
theorem Iso.isDezaGraphWith {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) {v k b a : ℕ}
    (h : IsDezaGraphWith G v k b a) : IsDezaGraphWith H v k b a where
  card := (Fintype.card_congr φ.toEquiv).symm.trans h.card
  a_le_b := h.a_le_b
  regular w := (iso_degree_eq φ w).trans (h.regular (φ.symm w))
  commonNeighbors_eq_or u' w' huw := by
    dsimp only
    rw [iso_card_commonNeighbors φ u' w']
    exact h.commonNeighbors_eq_or (fun hEq ↦ huw (φ.symm.injective hEq))

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsDezaGraphWith` in both directions. -/
theorem Iso.isDezaGraphWith_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) {v k b a : ℕ} :
    IsDezaGraphWith G v k b a ↔ IsDezaGraphWith H v k b a :=
  ⟨Iso.isDezaGraphWith φ, Iso.isDezaGraphWith φ.symm⟩

end DezaGraph

/-! ### Section 2: Divisible Design Graphs and Basic Identities -/

section DivisibleDesignGraph

/-- A finite simple graph `G` is a **divisible design graph** (DDG) with parameters
`(nVerts, K, lam₁, lam₂; m, n)` relative to a group map `g : V → ι` if `G` is neither complete nor
edgeless, `G` is `K`-regular on `nVerts` vertices, `g` partitions `V` into `m` classes of equal size
`n`, any two distinct vertices in the same class have `lam₁` common neighbors, and any two vertices
in distinct classes have `lam₂` common neighbors. -/
structure IsDivisibleDesignGraphWith {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ι) (nVerts K lam₁ lam₂ m n : ℕ) : Prop where
  /-- The vertex set has cardinality `nVerts`. -/
  card : Fintype.card V = nVerts
  /-- The graph is not complete. -/
  ne_top : G ≠ ⊤
  /-- The graph is not edgeless. -/
  ne_bot : G ≠ ⊥
  /-- The graph `G` is regular of degree `K`. -/
  regular : G.IsRegularOfDegree K
  /-- There are `m` group classes. -/
  card_groups : Fintype.card ι = m
  /-- Every group class has cardinality `n`. -/
  card_fiber : ∀ i : ι, (Finset.univ.filter fun v : V ↦ g v = i).card = n
  /-- Any two distinct vertices in the same group have `lam₁` common neighbors. -/
  same_group : ∀ u w : V, u ≠ w → g u = g w → Fintype.card (G.commonNeighbors u w) = lam₁
  /-- Any two vertices in distinct groups have `lam₂` common neighbors. -/
  diff_group : ∀ u w : V, g u ≠ g w → Fintype.card (G.commonNeighbors u w) = lam₂

/-- Definitional characterization of `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith`. -/
theorem isDivisibleDesignGraphWith_def {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ι) (nVerts K lam₁ lam₂ m n : ℕ) :
    IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n ↔
      Fintype.card V = nVerts ∧ G ≠ ⊤ ∧ G ≠ ⊥ ∧ G.IsRegularOfDegree K ∧
        Fintype.card ι = m ∧ (∀ i : ι, (Finset.univ.filter fun v : V ↦ g v = i).card = n) ∧
        (∀ u w : V, u ≠ w → g u = g w → Fintype.card (G.commonNeighbors u w) = lam₁) ∧
        (∀ u w : V, g u ≠ g w → Fintype.card (G.commonNeighbors u w) = lam₂) :=
  ⟨fun h ↦ ⟨h.card, h.ne_top, h.ne_bot, h.regular, h.card_groups, h.card_fiber, h.same_group,
      h.diff_group⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Logical equivalence unfolding `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith`. -/
@[grind =]
theorem isDivisibleDesignGraphWith_iff {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι} {nVerts K lam₁ lam₂ m n : ℕ} :
    IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n ↔
      Fintype.card V = nVerts ∧ G ≠ ⊤ ∧ G ≠ ⊥ ∧ G.IsRegularOfDegree K ∧
        Fintype.card ι = m ∧ (∀ i : ι, (Finset.univ.filter fun v : V ↦ g v = i).card = n) ∧
        (∀ u w : V, u ≠ w → g u = g w → Fintype.card (G.commonNeighbors u w) = lam₁) ∧
        (∀ u w : V, g u ≠ g w → Fintype.card (G.commonNeighbors u w) = lam₂) :=
  isDivisibleDesignGraphWith_def G g nVerts K lam₁ lam₂ m n

/-- A divisible design graph is **proper** if `1 < m`, `1 < n`, and `lam₁ ≠ lam₂`. -/
@[expose] def IsProperDDG {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ι) (nVerts K lam₁ lam₂ m n : ℕ) : Prop :=
  IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n ∧ 1 < m ∧ 1 < n ∧ lam₁ ≠ lam₂

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsProperDDG`. -/
theorem isProperDDG_def {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ι) (nVerts K lam₁ lam₂ m n : ℕ) :
    IsProperDDG G g nVerts K lam₁ lam₂ m n =
      (IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n ∧ 1 < m ∧ 1 < n ∧ lam₁ ≠ lam₂) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.SimpleGraph.IsProperDDG`. -/
@[grind =]
theorem isProperDDG_iff {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι} {nVerts K lam₁ lam₂ m n : ℕ} :
    IsProperDDG G g nVerts K lam₁ lam₂ m n ↔
      IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n ∧ 1 < m ∧ 1 < n ∧ lam₁ ≠ lam₂ :=
  Iff.rfl

private lemma iso_ne_top {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : G ≠ ⊤) : H ≠ ⊤ := by
  intro hH
  apply hG
  ext u v
  have h1 : G.Adj u v ↔ H.Adj (φ u) (φ v) := φ.map_adj_iff.symm
  have h2 : H.Adj (φ u) (φ v) ↔ (⊤ : SimpleGraph W).Adj (φ u) (φ v) := by simp [hH]
  rw [top_adj, φ.injective.ne_iff] at h2
  simpa [top_adj] using h1.trans h2

private lemma iso_ne_bot {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : G ≠ ⊥) : H ≠ ⊥ := by
  intro hH
  apply hG
  ext u v
  have h1 : G.Adj u v ↔ H.Adj (φ u) (φ v) := φ.map_adj_iff.symm
  have h2 : H.Adj (φ u) (φ v) ↔ False := by simp [hH]
  simpa [bot_adj] using h1.trans h2

/-- Transport `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith` forward along a graph isomorphism
`φ : G ≃g H`, replacing the group map `g` by `g ∘ φ.symm`. -/
theorem Iso.isDivisibleDesignGraphWith {V W ι : Type*} [Fintype V] [Fintype W] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (φ : G ≃g H) {g : V → ι} {nVerts K lam₁ lam₂ m n : ℕ}
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) :
    IsDivisibleDesignGraphWith H (g ∘ φ.symm) nVerts K lam₁ lam₂ m n where
  card := (Fintype.card_congr φ.toEquiv).symm.trans h.card
  ne_top := iso_ne_top φ h.ne_top
  ne_bot := iso_ne_bot φ h.ne_bot
  regular w := (iso_degree_eq φ w).trans (h.regular (φ.symm w))
  card_groups := h.card_groups
  card_fiber i := by
    rw [← h.card_fiber i]
    refine Finset.card_bij (fun w _ ↦ φ.symm w) ?_ ?_ ?_
    · intro w hw
      simpa using hw
    · intro w₁ _ w₂ _ hw
      exact φ.symm.injective hw
    · intro v hv
      refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      simpa using hv
  same_group u' w' huw hg := by
    rw [iso_card_commonNeighbors φ u' w']
    exact h.same_group (φ.symm u') (φ.symm w') (fun hEq ↦ huw (φ.symm.injective hEq)) hg
  diff_group u' w' hg := by
    rw [iso_card_commonNeighbors φ u' w']
    exact h.diff_group (φ.symm u') (φ.symm w') hg

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith` when pulling back
`g` along `φ`. -/
theorem Iso.isDivisibleDesignGraphWith_iff {V W ι : Type*} [Fintype V] [Fintype W] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (φ : G ≃g H) (g : W → ι) {nVerts K lam₁ lam₂ m n : ℕ} :
    IsDivisibleDesignGraphWith G (g ∘ φ) nVerts K lam₁ lam₂ m n ↔
      IsDivisibleDesignGraphWith H g nVerts K lam₁ lam₂ m n := by
  constructor
  · intro h
    have hcomp : (g ∘ φ) ∘ φ.symm = g := funext fun w ↦ congrArg g (φ.apply_symm_apply w)
    simpa [hcomp] using Iso.isDivisibleDesignGraphWith φ h
  · intro h
    exact Iso.isDivisibleDesignGraphWith φ.symm h

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith` when pushing `g`
forward along `φ.symm`. -/
theorem Iso.isDivisibleDesignGraphWith_symm_iff {V W ι : Type*} [Fintype V] [Fintype W]
    [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (φ : G ≃g H) (g : V → ι) {nVerts K lam₁ lam₂ m n : ℕ} :
    IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n ↔
      IsDivisibleDesignGraphWith H (g ∘ φ.symm) nVerts K lam₁ lam₂ m n :=
  (Iso.isDivisibleDesignGraphWith_iff φ.symm g).symm

/-- Transport `PaperLib.SimpleGraph.IsProperDDG` forward along a graph isomorphism
`φ : G ≃g H`. -/
theorem Iso.isProperDDG {V W ι : Type*} [Fintype V] [Fintype W] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) {g : V → ι} {nVerts K lam₁ lam₂ m n : ℕ}
    (h : IsProperDDG G g nVerts K lam₁ lam₂ m n) :
    IsProperDDG H (g ∘ φ.symm) nVerts K lam₁ lam₂ m n :=
  ⟨Iso.isDivisibleDesignGraphWith φ h.1, h.2⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsProperDDG` when pulling back `g`
along `φ`. -/
theorem Iso.isProperDDG_iff {V W ι : Type*} [Fintype V] [Fintype W] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (g : W → ι) {nVerts K lam₁ lam₂ m n : ℕ} :
    IsProperDDG G (g ∘ φ) nVerts K lam₁ lam₂ m n ↔ IsProperDDG H g nVerts K lam₁ lam₂ m n :=
  and_congr_left' (Iso.isDivisibleDesignGraphWith_iff φ g)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsProperDDG` when pushing `g` forward along
`φ.symm`. -/
theorem Iso.isProperDDG_symm_iff {V W ι : Type*} [Fintype V] [Fintype W] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (φ : G ≃g H) (g : V → ι) {nVerts K lam₁ lam₂ m n : ℕ} :
    IsProperDDG G g nVerts K lam₁ lam₂ m n ↔
      IsProperDDG H (g ∘ φ.symm) nVerts K lam₁ lam₂ m n :=
  and_congr_left' (Iso.isDivisibleDesignGraphWith_symm_iff φ g)

namespace IsDivisibleDesignGraphWith

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
variable {nVerts K lam₁ lam₂ m n : ℕ}

/-- Every divisible design graph is a Deza graph with parameters `(nVerts, K, max lam₁ lam₂,
min lam₁ lam₂)`. -/
theorem isDezaGraphWith (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) :
    IsDezaGraphWith G nVerts K (max lam₁ lam₂) (min lam₁ lam₂) where
  card := h.card
  a_le_b := min_le_max
  regular := h.regular
  commonNeighbors_eq_or u w huw := by
    dsimp only
    by_cases hg : g u = g w
    · rw [h.same_group u w huw hg]
      rcases le_total lam₁ lam₂ with hle | hle <;> simp [hle]
    · rw [h.diff_group u w hg]
      rcases le_total lam₁ lam₂ with hle | hle <;> simp [hle]

/-- The vertex count of a divisible design graph satisfies `nVerts = m * n`. -/
theorem card_eq_mul (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) :
    nVerts = m * n := by
  rw [← h.card, Matrix.card_eq_mul_of_card_fiber h.card_fiber, h.card_groups]

/-- Every divisible design graph has positive degree `0 < K`. -/
theorem K_pos (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) : 0 < K := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra! hno
    exact h.ne_bot (by ext u v; simpa using hno u v)
  obtain ⟨u, v, huv⟩ := hex
  rw [← h.regular u, ← card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr huv⟩

/-- In any divisible design graph, `K + 1 < nVerts`. -/
theorem K_add_one_lt_card (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) :
    K + 1 < nVerts := by
  classical
  have hna : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    exact h.ne_top (by ext u v; exact ⟨fun hadj ↦ hadj.ne, fun hne ↦ hall u v hne⟩)
  obtain ⟨u, v, huv, hnotadj⟩ := hna
  have hsub : G.neighborFinset u ⊆ Finset.univ \ {u, v} := by
    intro w hw
    rw [mem_neighborFinset] at hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hwu ↦ G.ne_of_adj hw hwu.symm, fun hwv ↦ hnotadj (hwv ▸ hw)⟩
  have hpair_sub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hpair_card : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hcard_le : (G.neighborFinset u).card ≤ Fintype.card V - 2 := by
    have hs := Finset.card_le_card hsub
    rwa [Finset.card_sdiff_of_subset hpair_sub, Finset.card_univ, hpair_card] at hs
  have htwo_le : 2 ≤ Fintype.card V := by
    calc 2 = ({u, v} : Finset V).card := hpair_card.symm
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card hpair_sub
      _ = Fintype.card V := Finset.card_univ
  rw [card_neighborFinset_eq_degree, h.regular u, h.card] at hcard_le
  rw [h.card] at htwo_le
  omega

/-- Every divisible design graph has at least one group (`0 < m`). -/
theorem m_pos (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) : 0 < m := by
  have hpos : 0 < m * n := by
    rw [← h.card_eq_mul]
    have := h.K_pos
    have := h.K_add_one_lt_card
    omega
  exact Nat.pos_of_mul_pos_right hpos

/-- Every divisible design graph has nonempty groups (`0 < n`). -/
theorem n_pos (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) : 0 < n := by
  have hpos : 0 < m * n := by
    rw [← h.card_eq_mul]
    have := h.K_pos
    have := h.K_add_one_lt_card
    omega
  exact Nat.pos_of_mul_pos_left hpos

private lemma card_commonNeighbors_eq_card_filter {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (u w : W) :
    Fintype.card (H.commonNeighbors u w) =
      (Finset.univ.filter fun x : W ↦ H.Adj u x ∧ H.Adj w x).card := by
  rw [← Set.toFinset_card]
  congr 1
  ext x
  simp [mem_commonNeighbors]

private lemma adjMatrix_sq_apply_eq_card_commonNeighbors {R : Type*} [Ring R] [DecidableEq V]
    (u w : V) :
    ((G.adjMatrix R) ^ 2) u w = (Fintype.card (G.commonNeighbors u w) : R) := by
  rw [sq, Matrix.mul_apply, card_commonNeighbors_eq_card_filter]
  have hterm :
      ∀ x : V, G.adjMatrix R u x * G.adjMatrix R x w =
        if G.Adj u x ∧ G.Adj w x then (1 : R) else 0 := fun x ↦ by
    by_cases hux : G.Adj u x <;> by_cases hwx : G.Adj w x <;>
      simp [adjMatrix_apply, hux, hwx, adj_comm]
  simp_rw [hterm, Finset.sum_boole]

/-- Matrix square identity for a divisible design graph over any ring `R`:
`A ^ 2 = (K - lam₁) • I + (lam₁ - lam₂) • H_g + lam₂ • J`. -/
theorem adjMatrix_sq_eq {R : Type*} [Ring R] [DecidableEq V]
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) :
    (G.adjMatrix R) ^ 2 =
      ((K : R) - lam₁) • (1 : Matrix V V R) +
        ((lam₁ : R) - lam₂) • Matrix.groupBlockMatrix g R +
        (lam₂ : R) • AssociationScheme.allOnes V R := by
  ext u w
  rw [adjMatrix_sq_apply_eq_card_commonNeighbors]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.groupBlockMatrix_apply, AssociationScheme.allOnes_apply]
  by_cases huw : u = w
  · subst huw
    have hdiag : Fintype.card (G.commonNeighbors u u) = K := by
      rw [card_commonNeighbors_eq_card_filter, ← h.regular u, ← card_neighborFinset_eq_degree]
      congr 1
      ext x
      simp [mem_neighborFinset]
    rw [hdiag]
    simp only [↓reduceIte, mul_one]
    abel
  · by_cases hg : g u = g w
    · rw [h.same_group u w huw hg]
      simp only [huw, ↓reduceIte, mul_zero, zero_add, hg, mul_one]
      abel
    · rw [h.diff_group u w hg]
      simp only [huw, ↓reduceIte, mul_zero, hg, add_zero, zero_add, mul_one]

/-- Parameter identity of a divisible design graph (`1 ≤ m`, `1 ≤ n`):
`K * (K - 1) = (n - 1) * lam₁ + n * (m - 1) * lam₂`. -/
theorem param_eq (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    K * (K - 1) = (n - 1) * lam₁ + n * (m - 1) * lam₂ := by
  classical
  have hV_pos : 0 < Fintype.card V := by
    rw [h.card, h.card_eq_mul]
    exact Nat.mul_pos hm hn
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hV_pos
  have hrow_adj : ∀ x : V, ∑ y : V, G.adjMatrix ℝ x y = (K : ℝ) := fun x ↦ by
    have hsum : ∑ y : V, G.adjMatrix ℝ x y = ((G.neighborFinset x).card : ℝ) := by
      simp [adjMatrix_apply, neighborFinset_eq_filter]
    rw [hsum, card_neighborFinset_eq_degree, h.regular x]
  have hLHS : ∑ w : V, ((G.adjMatrix ℝ) ^ 2) u w = (K : ℝ) * (K : ℝ) := by
    calc
      ∑ w : V, ((G.adjMatrix ℝ) ^ 2) u w
          = ∑ w : V, ∑ x : V, G.adjMatrix ℝ u x * G.adjMatrix ℝ x w := by
            simp [sq, Matrix.mul_apply]
      _ = ∑ x : V, G.adjMatrix ℝ u x * ∑ w : V, G.adjMatrix ℝ x w := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ x : V, G.adjMatrix ℝ u x * (K : ℝ) :=
            Finset.sum_congr rfl fun x _ ↦ by rw [hrow_adj x]
      _ = (∑ x : V, G.adjMatrix ℝ u x) * (K : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (K : ℝ) * (K : ℝ) := by rw [hrow_adj u]
  have h1 : ∑ w : V, (1 : Matrix V V ℝ) u w = 1 := by simp [Matrix.one_apply]
  have h2 : ∑ w : V, Matrix.groupBlockMatrix g ℝ u w = (n : ℝ) := by
    have hmul :=
      congr_fun (congr_fun (Matrix.groupBlockMatrix_mul_allOnes (R := ℝ) h.card_fiber) u) u
    simpa [Matrix.mul_apply, AssociationScheme.allOnes_apply] using hmul
  have h3 : ∑ w : V, AssociationScheme.allOnes V ℝ u w = ((m * n : ℕ) : ℝ) := by
    simp [AssociationScheme.allOnes_apply, h.card, h.card_eq_mul]
  have hRHS : ∑ w : V, ((G.adjMatrix ℝ) ^ 2) u w =
      (K : ℝ) + ((n - 1 : ℕ) : ℝ) * lam₁ + (n : ℝ) * ((m - 1 : ℕ) : ℝ) * lam₂ := by
    have hsum_eq : ∑ w : V, ((G.adjMatrix ℝ) ^ 2) u w =
        ((K : ℝ) - lam₁) * (∑ w : V, (1 : Matrix V V ℝ) u w) +
        ((lam₁ : ℝ) - lam₂) * (∑ w : V, Matrix.groupBlockMatrix g ℝ u w) +
        (lam₂ : ℝ) * (∑ w : V, AssociationScheme.allOnes V ℝ u w) := by
      simp_rw [h.adjMatrix_sq_eq (R := ℝ), Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_eq, h1, h2, h3, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_sub hm, Nat.cast_one]
    ring
  have hKK : K * K = K + (n - 1) * lam₁ + n * (m - 1) * lam₂ := by
    have hcast : ((K * K : ℕ) : ℝ) = ((K + (n - 1) * lam₁ + n * (m - 1) * lam₂ : ℕ) : ℝ) := by
      push_cast
      exact hLHS.symm.trans hRHS
    exact Nat.cast_injective hcast
  have hK1 : 1 ≤ K := h.K_pos
  have hmul : K * K = K + K * (K - 1) := by
    calc K * K = K * (1 + (K - 1)) := by rw [Nat.add_sub_of_le hK1]
      _ = K + K * (K - 1) := by ring
  omega

end IsDivisibleDesignGraphWith

end DivisibleDesignGraph

/-! ### Section 3: Canonical Quotient Matrix of a Divisible Design Graph -/

section QuotientMatrix

/-- The canonical quotient matrix `Q ∈ Mat_{ι × ι}(ℝ)` of a simple graph `G` with respect to a
group map `g : V → ι` and group size `n`, with `(i, j)`-entry equal to
`(1 / n) * ∑_{g x = i} ∑_{g y = j} A_{x, y}`. -/
@[expose] noncomputable def ddgQuotientMatrix {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V → ι) (n : ℕ) [Fintype V] [DecidableEq ι] : Matrix ι ι ℝ :=
  (1 / (n : ℝ)) • Matrix.of fun i j ↦
    ∑ x ∈ Finset.univ.filter (fun v : V ↦ g v = i),
      ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = j), G.adjMatrix ℝ x y

/-- Definitional unfolding of `PaperLib.SimpleGraph.ddgQuotientMatrix`. -/
theorem ddgQuotientMatrix_def {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V → ι) (n : ℕ) [Fintype V] [DecidableEq ι] :
    ddgQuotientMatrix G g n =
      (1 / (n : ℝ)) • Matrix.of fun i j ↦
        ∑ x ∈ Finset.univ.filter (fun v : V ↦ g v = i),
          ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = j), G.adjMatrix ℝ x y :=
  rfl

/-- Entrywise evaluation of `PaperLib.SimpleGraph.ddgQuotientMatrix`. -/
@[simp, grind =]
theorem ddgQuotientMatrix_apply {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V → ι) (n : ℕ) [Fintype V] [DecidableEq ι] (i j : ι) :
    ddgQuotientMatrix G g n i j =
      (1 / (n : ℝ)) *
        ∑ x ∈ Finset.univ.filter (fun v : V ↦ g v = i),
          ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = j), G.adjMatrix ℝ x y :=
  rfl

/-- The canonical quotient matrix `ddgQuotientMatrix G g n` is always symmetric. -/
theorem isSymm_ddgQuotientMatrix {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V → ι) (n : ℕ) [Fintype V] [DecidableEq ι] :
    (ddgQuotientMatrix G g n).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, ddgQuotientMatrix_apply, ddgQuotientMatrix_apply]
  congr 1
  rw [Finset.sum_comm (f := fun x y ↦ G.adjMatrix ℝ x y)]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  exact congr_fun (congr_fun (G.transpose_adjMatrix (α := ℝ)) y) x

/-- For any simple graph `G`, `∑ i, ∑ j, (Q i j) ^ 2 = Matrix.trace (Q ^ 2)` where
`Q = ddgQuotientMatrix G g n`. -/
theorem sum_sq_ddgQuotientMatrix_eq_trace_sq {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V → ι) (n : ℕ) [Fintype V] [Fintype ι] [DecidableEq ι] :
    ∑ i : ι, ∑ j : ι, (ddgQuotientMatrix G g n i j) ^ 2 =
      Matrix.trace ((ddgQuotientMatrix G g n) ^ 2) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, sq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym := congr_fun (congr_fun (isSymm_ddgQuotientMatrix G g n) j) i
  rw [Matrix.transpose_apply] at hsym
  rw [← hsym, sq]

/-- The trace of `ddgQuotientMatrix G g n` is nonnegative. -/
theorem trace_ddgQuotientMatrix_nonneg {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V → ι) (n : ℕ) [Fintype V] [Fintype ι] [DecidableEq ι] :
    0 ≤ Matrix.trace (ddgQuotientMatrix G g n) := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, ddgQuotientMatrix_apply]
  refine mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg n)) ?_
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hxy : G.Adj x y <;> simp [adjMatrix_apply, hxy]

private lemma adjMatrix_mul_groupBlockMatrix_apply {V ι : Type*} [Fintype V] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ι) (x y : V) :
    (G.adjMatrix ℝ * Matrix.groupBlockMatrix g ℝ) x y =
      ∑ z ∈ Finset.univ.filter (fun v : V ↦ g v = g y), G.adjMatrix ℝ x z := by
  rw [Matrix.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : g z = g y <;> simp [Matrix.groupBlockMatrix_apply, hz]

private lemma groupBlockMatrix_mul_adjMatrix_apply {V ι : Type*} [Fintype V] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ι) (x y : V) :
    (Matrix.groupBlockMatrix g ℝ * G.adjMatrix ℝ) x y =
      ∑ z ∈ Finset.univ.filter (fun v : V ↦ g v = g x), G.adjMatrix ℝ z y := by
  rw [Matrix.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : g x = g z <;> simp [Matrix.groupBlockMatrix_apply, hz, eq_comm]

namespace IsDivisibleDesignGraphWith

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
variable {nVerts K lam₁ lam₂ m n : ℕ}

private lemma adjMatrix_mul_allOnes (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) :
    G.adjMatrix ℝ * AssociationScheme.allOnes V ℝ =
      (K : ℝ) • AssociationScheme.allOnes V ℝ := by
  rw [← Matrix.rectAllOnes_eq_allOnes]
  refine Matrix.mul_rectAllOnes fun x ↦ ?_
  have hsum : ∑ y : V, G.adjMatrix ℝ x y = ((G.neighborFinset x).card : ℝ) := by
    simp [adjMatrix_apply, neighborFinset_eq_filter]
  rw [hsum, card_neighborFinset_eq_degree, h.regular x]

private lemma allOnes_mul_adjMatrix (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) :
    AssociationScheme.allOnes V ℝ * G.adjMatrix ℝ =
      (K : ℝ) • AssociationScheme.allOnes V ℝ := by
  rw [← Matrix.rectAllOnes_eq_allOnes]
  refine Matrix.rectAllOnes_mul fun y ↦ ?_
  have hsum : ∑ x : V, G.adjMatrix ℝ x y = ((G.neighborFinset y).card : ℝ) := by
    simp [adjMatrix_apply, neighborFinset_eq_filter, adj_comm]
  rw [hsum, card_neighborFinset_eq_degree, h.regular y]

/-- When `lam₁ ≠ lam₂`, the adjacency matrix of a DDG commutes with its group block matrix:
`A * H_g = H_g * A`. -/
theorem adjMatrix_mul_groupBlockMatrix
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) (hlam : lam₁ ≠ lam₂) :
    G.adjMatrix ℝ * Matrix.groupBlockMatrix g ℝ =
      Matrix.groupBlockMatrix g ℝ * G.adjMatrix ℝ := by
  classical
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let H : Matrix V V ℝ := Matrix.groupBlockMatrix g ℝ
  let J : Matrix V V ℝ := AssociationScheme.allOnes V ℝ
  have hcomm_sq : A * A ^ 2 = A ^ 2 * A := by
    rw [sq, Matrix.mul_assoc]
  rw [h.adjMatrix_sq_eq (R := ℝ)] at hcomm_sq
  have hLHS :
      A * (((K : ℝ) - lam₁) • (1 : Matrix V V ℝ) + ((lam₁ : ℝ) - lam₂) • H + (lam₂ : ℝ) • J) =
        ((K : ℝ) - lam₁) • A + ((lam₁ : ℝ) - lam₂) • (A * H) + (lam₂ : ℝ) • ((K : ℝ) • J) := by
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_smul, h.adjMatrix_mul_allOnes]
  have hRHS :
      (((K : ℝ) - lam₁) • (1 : Matrix V V ℝ) + ((lam₁ : ℝ) - lam₂) • H + (lam₂ : ℝ) • J) * A =
        ((K : ℝ) - lam₁) • A + ((lam₁ : ℝ) - lam₂) • (H * A) + (lam₂ : ℝ) • ((K : ℝ) • J) := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.smul_mul, h.allOnes_mul_adjMatrix]
  rw [hLHS, hRHS] at hcomm_sq
  have hscaled : ((lam₁ : ℝ) - lam₂) • (A * H) = ((lam₁ : ℝ) - lam₂) • (H * A) := by
    ext x y
    have he := congr_fun (congr_fun hcomm_sq x) y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at he ⊢
    linarith
  have hne : (lam₁ : ℝ) - lam₂ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hlam)
  exact (smul_right_inj hne).mp hscaled

/-- When `lam₁ ≠ lam₂` and `1 ≤ n`, the group partition `g` is equitable for `G.adjMatrix ℝ` with
quotient matrix `ddgQuotientMatrix G g n`. -/
theorem isEquitablePartition_ddgQuotientMatrix
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n)
    (hlam : lam₁ ≠ lam₂) (hn : 1 ≤ n) :
    Matrix.IsEquitablePartition g (ddgQuotientMatrix G g n) (G.adjMatrix ℝ) := by
  rw [Matrix.isEquitablePartition_iff]
  intro x₀ j
  have hfib_pos : 0 < (Finset.univ.filter fun v : V ↦ g v = j).card := by
    rw [h.card_fiber j]; exact hn
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hfib_pos
  have hy_eq : g y = j := (Finset.mem_filter.mp hy).2
  have hcomm := h.adjMatrix_mul_groupBlockMatrix hlam
  have hconst : ∀ x ∈ Finset.univ.filter (fun v : V ↦ g v = g x₀),
      ∑ z ∈ Finset.univ.filter (fun v : V ↦ g v = j), G.adjMatrix ℝ x z =
        ∑ z ∈ Finset.univ.filter (fun v : V ↦ g v = j), G.adjMatrix ℝ x₀ z := by
    intro x hx
    have hx_eq : g x = g x₀ := (Finset.mem_filter.mp hx).2
    have h1 : ∑ z ∈ Finset.univ.filter (fun v : V ↦ g v = j), G.adjMatrix ℝ x z =
        (G.adjMatrix ℝ * Matrix.groupBlockMatrix g ℝ) x y := by
      rw [adjMatrix_mul_groupBlockMatrix_apply, hy_eq]
    have h2 : ∑ z ∈ Finset.univ.filter (fun v : V ↦ g v = j), G.adjMatrix ℝ x₀ z =
        (G.adjMatrix ℝ * Matrix.groupBlockMatrix g ℝ) x₀ y := by
      rw [adjMatrix_mul_groupBlockMatrix_apply, hy_eq]
    rw [h1, h2, hcomm, groupBlockMatrix_mul_adjMatrix_apply, groupBlockMatrix_mul_adjMatrix_apply,
      hx_eq]
  rw [ddgQuotientMatrix_apply, Finset.sum_congr rfl hconst, Finset.sum_const,
    h.card_fiber (g x₀), nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- Every entry of `ddgQuotientMatrix G g n` is a natural number when `lam₁ ≠ lam₂` and
`1 ≤ n`. -/
theorem exists_nat_ddgQuotientMatrix
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n)
    (hlam : lam₁ ≠ lam₂) (hn : 1 ≤ n) (i j : ι) :
    ∃ r : ℕ, ddgQuotientMatrix G g n i j = r := by
  have hfib_pos : 0 < (Finset.univ.filter fun v : V ↦ g v = i).card := by
    rw [h.card_fiber i]; exact hn
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hfib_pos
  have hx_eq : g x = i := (Finset.mem_filter.mp hx).2
  have heq := (Matrix.isEquitablePartition_iff g (ddgQuotientMatrix G g n) (G.adjMatrix ℝ)).mp
    (h.isEquitablePartition_ddgQuotientMatrix hlam hn) x j
  rw [hx_eq] at heq
  refine ⟨(Finset.univ.filter fun z : V ↦ g z = j ∧ G.Adj x z).card, ?_⟩
  rw [← heq]
  have hsum :
      ∑ z ∈ Finset.univ.filter (fun v : V ↦ g v = j), G.adjMatrix ℝ x z =
        ∑ z ∈ Finset.univ.filter (fun v : V ↦ g v = j), if G.Adj x z then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun z _ ↦ rfl
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext z
  simp [Finset.mem_filter]

/-- Every row of `ddgQuotientMatrix G g n` sums to `K` when `1 ≤ n`. -/
theorem sum_row_ddgQuotientMatrix (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n)
    (hn : 1 ≤ n) (i : ι) :
    ∑ j : ι, ddgQuotientMatrix G g n i j = K := by
  simp_rw [ddgQuotientMatrix_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hfib_sum : ∀ x : V,
      ∑ j : ι, ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = j), G.adjMatrix ℝ x y = (K : ℝ) := by
    intro x
    rw [Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset ι))
      (fun y _ ↦ Finset.mem_univ (g y)) (fun y ↦ G.adjMatrix ℝ x y)]
    have hdeg : ∑ y : V, G.adjMatrix ℝ x y = ((G.neighborFinset x).card : ℝ) := by
      simp [adjMatrix_apply, neighborFinset_eq_filter]
    rw [hdeg, card_neighborFinset_eq_degree, h.regular x]
  rw [Finset.sum_congr rfl fun x _ ↦ hfib_sum x, Finset.sum_const, h.card_fiber i, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- Trace of the square of `ddgQuotientMatrix G g n` (`lam₁ ≠ lam₂`, `1 ≤ m`, `1 ≤ n`):
`tr(Q ^ 2) = m * K ^ 2 - (m - 1) * lam₂ * nVerts`. -/
theorem trace_ddgQuotientMatrix_sq (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n)
    (hlam : lam₁ ≠ lam₂) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Matrix.trace ((ddgQuotientMatrix G g n) ^ 2) =
      (m : ℝ) * (K : ℝ) ^ 2 - ((m : ℝ) - 1) * (lam₂ : ℝ) * (nVerts : ℝ) := by
  classical
  let Q : Matrix ι ι ℝ := ddgQuotientMatrix G g n
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have heq := (Matrix.isEquitablePartition_iff g Q A).mp
    (h.isEquitablePartition_ddgQuotientMatrix hlam hn)
  have hdiag : ∀ i : ι, (Q ^ 2) i i = (K : ℝ) + ((n : ℝ) - 1) * (lam₁ : ℝ) := by
    intro i
    have hfib_pos : 0 < (Finset.univ.filter fun v : V ↦ g v = i).card := by
      rw [h.card_fiber i]; exact hn
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hfib_pos
    have hx_eq : g x = i := (Finset.mem_filter.mp hx).2
    have hq_sq : (Q ^ 2) i i = ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i), (A ^ 2) x y := by
      calc (Q ^ 2) i i
          = ∑ j : ι, Q i j * Q j i := by rw [sq, Matrix.mul_apply]
        _ = ∑ j : ι, (∑ z ∈ Finset.univ.filter (fun v : V ↦ g v = j), A x z) * Q j i :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← hx_eq, heq x j]
        _ = ∑ j : ι, ∑ z ∈ Finset.univ.filter (fun v : V ↦ g v = j), A x z * Q (g z) i :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
        _ = ∑ z : V, A x z * Q (g z) i :=
              Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset ι))
                (fun z _ ↦ Finset.mem_univ (g z)) (fun z ↦ A x z * Q (g z) i)
        _ = ∑ z : V, A x z * ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i), A z y :=
              Finset.sum_congr rfl fun z _ ↦ by rw [heq z i]
        _ = ∑ z : V, ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i), A x z * A z y :=
              Finset.sum_congr rfl fun z _ ↦ Finset.mul_sum _ _ _
        _ = ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i), ∑ z : V, A x z * A z y :=
              Finset.sum_comm
        _ = ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i), (A ^ 2) x y :=
              Finset.sum_congr rfl fun y _ ↦ by rw [sq, Matrix.mul_apply]
    rw [hq_sq]
    have hsum_A2 :
        ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i), (A ^ 2) x y =
          ((K : ℝ) - lam₁) *
              (∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i), (1 : Matrix V V ℝ) x y) +
            ((lam₁ : ℝ) - lam₂) *
              (∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i), Matrix.groupBlockMatrix g ℝ x y) +
            (lam₂ : ℝ) *
              (∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i),
                AssociationScheme.allOnes V ℝ x y) := by
      simp_rw [A, h.adjMatrix_sq_eq (R := ℝ), Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hI : ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i), (1 : Matrix V V ℝ) x y = 1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [Ne.symm hyx]
      · intro hxmem; exact False.elim (hxmem hx)
    have hH :
        ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i), Matrix.groupBlockMatrix g ℝ x y =
          (n : ℝ) := by
      have hterm : ∀ y ∈ Finset.univ.filter (fun v : V ↦ g v = i),
          Matrix.groupBlockMatrix g ℝ x y = 1 := fun y hy ↦ by
        have hy_eq : g y = i := (Finset.mem_filter.mp hy).2
        simp [Matrix.groupBlockMatrix_apply, hx_eq, hy_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, h.card_fiber i, nsmul_eq_mul, mul_one]
    have hJ :
        ∑ y ∈ Finset.univ.filter (fun v : V ↦ g v = i), AssociationScheme.allOnes V ℝ x y =
          (n : ℝ) := by
      simp [AssociationScheme.allOnes_apply, h.card_fiber i]
    rw [hsum_A2, hI, hH, hJ]
    ring
  have hparam : (K : ℝ) ^ 2 =
      (K : ℝ) + ((n : ℝ) - 1) * (lam₁ : ℝ) + (n : ℝ) * ((m : ℝ) - 1) * (lam₂ : ℝ) := by
    have hnat := h.param_eq hm hn
    have hK1 : 1 ≤ K := h.K_pos
    have hKK : K * K = K + (n - 1) * lam₁ + n * (m - 1) * lam₂ := by
      calc K * K = K * (1 + (K - 1)) := by rw [Nat.add_sub_of_le hK1]
        _ = K + K * (K - 1) := by ring
        _ = K + ((n - 1) * lam₁ + n * (m - 1) * lam₂) := by rw [hnat]
        _ = K + (n - 1) * lam₁ + n * (m - 1) * lam₂ := by ring
    have hcast := congr_arg (Nat.cast (R := ℝ)) hKK
    push_cast at hcast
    rw [Nat.cast_sub hn, Nat.cast_sub hm, Nat.cast_one] at hcast
    linarith
  have hv : (nVerts : ℝ) = (m : ℝ) * (n : ℝ) := by exact_mod_cast h.card_eq_mul
  rw [Matrix.trace]
  have hdiag_sum :
      ∑ i : ι, (Q ^ 2).diag i =
        (m : ℝ) * ((K : ℝ) + ((n : ℝ) - 1) * (lam₁ : ℝ)) := by
    simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, h.card_groups,
      nsmul_eq_mul]
  rw [hdiag_sum, hv, hparam]
  ring

/-- Upper bound on the trace of `ddgQuotientMatrix G g n` (`1 ≤ n`):
`Matrix.trace (ddgQuotientMatrix G g n) ≤ m * (n - 1)`. -/
theorem trace_ddgQuotientMatrix_le (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n)
    (hn : 1 ≤ n) :
    Matrix.trace (ddgQuotientMatrix G g n) ≤ (m * (n - 1) : ℝ) := by
  classical
  rw [Matrix.trace]
  have hdiag_le : ∀ i : ι, (ddgQuotientMatrix G g n).diag i ≤ ((n - 1 : ℕ) : ℝ) := fun i ↦ by
    rw [Matrix.diag_apply, ddgQuotientMatrix_apply]
    let fib := Finset.univ.filter (fun v : V ↦ g v = i)
    have hrow_le : ∀ x ∈ fib, ∑ y ∈ fib, G.adjMatrix ℝ x y ≤ ((n - 1 : ℕ) : ℝ) := fun x hx ↦ by
      rw [← Finset.add_sum_erase fib (fun y ↦ G.adjMatrix ℝ x y) hx]
      have hself : G.adjMatrix ℝ x x = 0 := by simp [adjMatrix_apply]
      rw [hself, zero_add]
      have hterm_le : ∀ y ∈ fib.erase x, G.adjMatrix ℝ x y ≤ (1 : ℝ) := fun y _ ↦ by
        by_cases hxy : G.Adj x y <;> simp [adjMatrix_apply, hxy]
      calc
        ∑ y ∈ fib.erase x, G.adjMatrix ℝ x y
            ≤ ∑ _y ∈ fib.erase x, (1 : ℝ) := Finset.sum_le_sum hterm_le
        _ = ((fib.erase x).card : ℝ) := by simp
        _ = ((n - 1 : ℕ) : ℝ) := by
          rw [Finset.card_erase_of_mem hx, show fib.card = n from h.card_fiber i]
    have hsum_le :
        ∑ x ∈ fib, ∑ y ∈ fib, G.adjMatrix ℝ x y ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      calc
        ∑ x ∈ fib, ∑ y ∈ fib, G.adjMatrix ℝ x y
            ≤ ∑ _x ∈ fib, ((n - 1 : ℕ) : ℝ) := Finset.sum_le_sum hrow_le
        _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, show fib.card = n from h.card_fiber i, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      (1 / (n : ℝ)) * ∑ x ∈ fib, ∑ y ∈ fib, G.adjMatrix ℝ x y
          ≤ (1 / (n : ℝ)) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one (Nat.cast_nonneg n))
      _ = ((n - 1 : ℕ) : ℝ) := by field_simp [hn_ne]
  calc
    ∑ i : ι, (ddgQuotientMatrix G g n).diag i
        ≤ ∑ _i : ι, ((n - 1 : ℕ) : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag_le i
    _ = (m : ℝ) * ((n : ℝ) - 1) := by
      rw [Finset.sum_const, Finset.card_univ, h.card_groups, nsmul_eq_mul, Nat.cast_sub hn,
        Nat.cast_one]

end IsDivisibleDesignGraphWith

end QuotientMatrix

/-! ### Section 4: Positive and Negative Witnesses -/

section Witnesses

private lemma card_commonNeighbors_cycleSix (u w : Fin 6) :
    Fintype.card ((cycleGraph 6).commonNeighbors u w) =
      (Finset.univ.filter
        fun x : Fin 6 ↦ (cycleGraph 6).Adj u x ∧ (cycleGraph 6).Adj w x).card := by
  rw [← Set.toFinset_card]
  congr 1
  ext x
  simp [mem_commonNeighbors]

/-- Positive witness: `cycleGraph 6` with vertex parity is a `(6, 2, 1, 0; 2, 3)` divisible
design graph. -/
theorem isDivisibleDesignGraphWith_cycleGraph_six :
    IsDivisibleDesignGraphWith (cycleGraph 6)
      (fun i : Fin 6 ↦ (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) 6 2 1 0 2 3 where
  card := by simp
  ne_top := mt cycleGraph_eq_top_iff.mp (by decide)
  ne_bot hbot := by
    have hadj : (cycleGraph 6).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  regular _ := cycleGraph_degree_three_le
  card_groups := by simp
  card_fiber i := by fin_cases i <;> decide
  same_group u w huv hg := by
    rw [card_commonNeighbors_cycleSix]
    revert u w huv hg
    decide
  diff_group u w hg := by
    rw [card_commonNeighbors_cycleSix]
    revert u w hg
    decide

/-- Positive witness: `cycleGraph 6` with vertex parity is a proper `(6, 2, 1, 0; 2, 3)` DDG. -/
theorem isProperDDG_cycleGraph_six :
    IsProperDDG (cycleGraph 6)
      (fun i : Fin 6 ↦ (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) 6 2 1 0 2 3 :=
  ⟨isDivisibleDesignGraphWith_cycleGraph_six, by decide⟩

/-- Positive witness: `cycleGraph 6` is a `(6, 2, 1, 0)` Deza graph. -/
theorem isDezaGraphWith_cycleGraph_six : IsDezaGraphWith (cycleGraph 6) 6 2 1 0 :=
  isDivisibleDesignGraphWith_cycleGraph_six.isDezaGraphWith

/-- Negative witness: on `Fin 3`, a single-edge graph is not regular and hence is not a Deza
graph for any parameters. -/
theorem exists_not_isDezaGraphWith :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      ∀ v k b a : ℕ, ¬ IsDezaGraphWith G v k b a := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun u w ↦ (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> exact absurd (h0.symm.trans h1) (by decide)⟩ }
  refine ⟨Fin 3, inferInstance, inferInstance, G,
    fun u w ↦ inferInstanceAs (Decidable ((u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0))), ?_⟩
  intro v k b a h
  have h0 : G.degree 0 = k := h.regular 0
  have h2 : G.degree 2 = k := h.regular 2
  have hd0 : G.degree 0 = 1 := by decide
  have hd2 : G.degree 2 = 0 := by decide
  omega

/-- Negative witness: `⊥ : SimpleGraph (Fin 4)` is not a divisible design graph for any
parameters. -/
theorem not_isDivisibleDesignGraphWith_bot_fin_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Fin 4 → ι) (nVerts K lam₁ lam₂ m n : ℕ) :
    ¬ IsDivisibleDesignGraphWith (⊥ : SimpleGraph (Fin 4)) g nVerts K lam₁ lam₂ m n :=
  fun h ↦ h.ne_bot rfl

/-- Negative witness: `⊥ : SimpleGraph (Fin 4)` is not a proper divisible design graph for any
parameters. -/
theorem not_isProperDDG_bot_fin_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Fin 4 → ι) (nVerts K lam₁ lam₂ m n : ℕ) :
    ¬ IsProperDDG (⊥ : SimpleGraph (Fin 4)) g nVerts K lam₁ lam₂ m n :=
  fun h ↦ h.1.ne_bot rfl

/-- Negative witness: `⊤ : SimpleGraph (Fin 4)` is not a divisible design graph for any
parameters. -/
theorem not_isDivisibleDesignGraphWith_top_fin_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Fin 4 → ι) (nVerts K lam₁ lam₂ m n : ℕ) :
    ¬ IsDivisibleDesignGraphWith (⊤ : SimpleGraph (Fin 4)) g nVerts K lam₁ lam₂ m n :=
  fun h ↦ h.ne_top rfl

/-- Negative witness: `⊤ : SimpleGraph (Fin 4)` is not a proper divisible design graph for any
parameters. -/
theorem not_isProperDDG_top_fin_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Fin 4 → ι) (nVerts K lam₁ lam₂ m n : ℕ) :
    ¬ IsProperDDG (⊤ : SimpleGraph (Fin 4)) g nVerts K lam₁ lam₂ m n :=
  fun h ↦ h.1.ne_top rfl

end Witnesses

end PaperLib.SimpleGraph
