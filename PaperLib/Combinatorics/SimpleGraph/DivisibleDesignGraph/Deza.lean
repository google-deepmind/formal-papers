/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DivisibleDesignGraph.Defs
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Deza Graphs with `b = k` and Lexicographic Product Composition

This module develops the bridge between the lexicographic product `SimpleGraph.lexProd` and
graph substitution `SimpleGraph.subst`, computes exact degrees and common-neighbor counts for
compositions `G.lexProd (⊥ : SimpleGraph W)`, proves the characterization of Deza graphs with
`b = k` (`0 < k`, nonempty vertex set) as compositions `G₁.lexProd (⊥ : SimpleGraph (Fin v₂))`
with a strongly regular graph `G₁` satisfying `λ = μ`, derives the canonical-class composition
corollary for divisible design graphs with `K = lam₁`, and supplies concrete positive and
negative nontrivial witnesses on `Fin 2 × Fin 2`, `cycleGraph 4`, and `cycleGraph 6`.

## Main definitions

- `PaperLib.SimpleGraph.lexProdIsoSubst`: canonical graph isomorphism between `G.lexProd H` and
  `G.subst (fun _ ↦ H)`.
- `PaperLib.SimpleGraph.Iso.substCongrFiber`: fiberwise congruence isomorphism on graph
  substitutions.
- `PaperLib.SimpleGraph.Iso.lexProdBotOfModularPartition`: lexicographic product decomposition
  induced by a modular partition into independent sets.
- `PaperLib.SimpleGraph.neighborSetoid`: equivalence relation identifying vertices with the same
  open neighbor set (false twins).
- `PaperLib.SimpleGraph.cycleGraphFourIsoTopLexProdBot`: explicit graph isomorphism
  `cycleGraph 4 ≃g (⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))`.

## Main results

- **Lexicographic product and substitution bridge (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.lexProdIsoSubst_apply`, `PaperLib.SimpleGraph.lexProdIsoSubst_symm_apply`,
  `PaperLib.SimpleGraph.Iso.substCongrFiber_apply`,
  `PaperLib.SimpleGraph.Iso.substCongrFiber_symm_apply`,
  `PaperLib.SimpleGraph.Iso.mem_lexProdBotOfModularPartition_fst`,
  `PaperLib.SimpleGraph.Iso.lexProdBotOfModularPartition_symm_apply`,
  `PaperLib.SimpleGraph.neighborSet_lexProd_bot`,
  `PaperLib.SimpleGraph.commonNeighbors_lexProd_bot`, `PaperLib.SimpleGraph.degree_lexProd_bot`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.lexProd_bot`,
  `PaperLib.SimpleGraph.card_commonNeighbors_lexProd_bot`,
  `PaperLib.SimpleGraph.card_commonNeighbors_lexProd_bot_same_fst`,
  `PaperLib.SimpleGraph.IsSRGWith.lam_lt_k_of_pos`,
  `PaperLib.SimpleGraph.IsSRGWith.isDezaGraphWith_lexProd_bot`,
  `PaperLib.SimpleGraph.IsSRGWith.isDezaGraphWith_of_iso_lexProd_bot`,
  `PaperLib.SimpleGraph.IsSRGWith.isDivisibleDesignGraphWith_lexProd_bot`.
- **Characterization of Deza graphs with `b = k` (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.neighborSetoid_def`, `PaperLib.SimpleGraph.neighborSetoid_iff`,
  `PaperLib.SimpleGraph.not_adj_of_neighborSet_eq`,
  `PaperLib.SimpleGraph.isModularPartition_neighborSetoid`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.neighborSet_eq_iff_card_commonNeighbors_eq`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.sum_card_commonNeighbors`,
  `PaperLib.SimpleGraph.IsDezaGraphWith.a_lt_k_of_b_eq_k`,
  `PaperLib.SimpleGraph.IsDezaGraphWith.neighborSet_eq_iff_or`,
  `PaperLib.SimpleGraph.IsDezaGraphWith.card_commonNeighbors_eq_a_of_neighborSet_ne`,
  `PaperLib.SimpleGraph.IsDezaGraphWith.mul_ncard_neighborSet_fiber_add`,
  `PaperLib.SimpleGraph.IsDezaGraphWith.mul_ncard_neighborSet_fiber_eq`,
  `PaperLib.SimpleGraph.IsDezaGraphWith.k_sub_a_dvd_k_sq_sub_a_mul_v`,
  `PaperLib.SimpleGraph.IsDezaGraphWith.ncard_neighborSet_fiber_eq`,
  `PaperLib.SimpleGraph.IsDezaGraphWith.one_le_classSize_of_b_eq_k`,
  `PaperLib.SimpleGraph.IsDezaGraphWith.exists_srg_lexProd_bot_of_b_eq_k`,
  `PaperLib.SimpleGraph.IsDezaGraphWith.eq_bot_of_k_eq_zero`,
  `PaperLib.SimpleGraph.isDezaGraphWith_b_eq_k_iff_exists_iso_lexProd`.
- **DDG canonical-class composition (`K = lam₁`, `PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.lam₂_lt_K_of_lam₁_eq`,
  `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.group_eq_iff_neighborSet_eq`,
  `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith.exists_srg_lexProd_bot_of_lam₁_eq`.
- **Positive and negative witnesses (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.isSRGWith_top_fin_two`,
  `PaperLib.SimpleGraph.isDezaGraphWith_top_fin_two_lexProd_bot`,
  `PaperLib.SimpleGraph.ncard_neighborSet_fiber_top_fin_two_lexProd_bot`,
  `PaperLib.SimpleGraph.isDivisibleDesignGraphWith_top_fin_two_lexProd_bot`,
  `PaperLib.SimpleGraph.cycleGraphFourIsoTopLexProdBot_apply`,
  `PaperLib.SimpleGraph.cycleGraphFourIsoTopLexProdBot_symm_apply`,
  `PaperLib.SimpleGraph.isDezaGraphWith_cycleGraph_four`,
  `PaperLib.SimpleGraph.isDivisibleDesignGraphWith_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isDezaGraphWith_cycleGraph_six_b_eq_k`,
  `PaperLib.SimpleGraph.isDezaGraphWith_cycleGraph_six_sharp`,
  `PaperLib.SimpleGraph.not_exists_srg_lexProd_bot_iso_cycleGraph_six`.

## References

- M. Erickson, S. Fernando, W. H. Haemers, D. Hardy, and J. Hemmeter,
  *Deza graphs: A generalization of strongly regular graphs*,
  J. Combin. Des. 7 (1999), no. 6, 395–405,
  DOI `10.1002/(sici)1520-6610(1999)7:6<395::aid-jcd1>3.0.co;2-u`.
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

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Section 1: Lexicographic Product and Graph Substitution Bridge -/

section LexProdSubst

variable {V W ι : Type*}

/-- Canonical graph isomorphism between the lexicographic product `G.lexProd H` and the uniform
graph substitution `G.subst (fun _ ↦ H)`. -/
@[expose] def lexProdIsoSubst (G : SimpleGraph V) (H : SimpleGraph W) :
    G.lexProd H ≃g G.subst (fun _ ↦ H) where
  toFun p := ⟨p.1, p.2⟩
  invFun p := (p.1, p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨u₁, w₁⟩; rcases y with ⟨u₂, w₂⟩
    by_cases hu : u₁ = u₂
    · subst hu; simp [lexProd_adj, subst_adj_mk_same]
    · simp [lexProd_adj, subst_adj_mk_of_ne hu, hu]

/-- Evaluation of `PaperLib.SimpleGraph.lexProdIsoSubst`. -/
@[simp]
theorem lexProdIsoSubst_apply (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    lexProdIsoSubst G H p = ⟨p.1, p.2⟩ := rfl

/-- Evaluation of `(PaperLib.SimpleGraph.lexProdIsoSubst G H).symm`. -/
@[simp]
theorem lexProdIsoSubst_symm_apply (G : SimpleGraph V) (H : SimpleGraph W) (p : Σ _ : V, W) :
    (lexProdIsoSubst G H).symm p = (p.1, p.2) := rfl

/-- Fiberwise congruence isomorphism `Q.subst H₁ ≃g Q.subst H₂` induced by graph isomorphisms
`f i : H₁ i ≃g H₂ i` on each fiber. -/
@[expose] def Iso.substCongrFiber (Q : SimpleGraph ι) {W₁ W₂ : ι → Type*}
    {H₁ : ∀ i : ι, SimpleGraph (W₁ i)} {H₂ : ∀ i : ι, SimpleGraph (W₂ i)}
    (f : ∀ i : ι, H₁ i ≃g H₂ i) : Q.subst H₁ ≃g Q.subst H₂ where
  toFun p := ⟨p.1, f p.1 p.2⟩
  invFun p := ⟨p.1, (f p.1).symm p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    rcases eq_or_ne i j with rfl | hij
    · simp [subst_adj_mk_same, (f i).map_adj_iff]
    · simp [subst_adj_mk_of_ne hij]

/-- Evaluation of `PaperLib.SimpleGraph.Iso.substCongrFiber`. -/
@[simp]
theorem Iso.substCongrFiber_apply (Q : SimpleGraph ι) {W₁ W₂ : ι → Type*}
    {H₁ : ∀ i : ι, SimpleGraph (W₁ i)} {H₂ : ∀ i : ι, SimpleGraph (W₂ i)}
    (f : ∀ i : ι, H₁ i ≃g H₂ i) (p : Σ i : ι, W₁ i) :
    Iso.substCongrFiber Q f p = ⟨p.1, f p.1 p.2⟩ := rfl

/-- Evaluation of `(PaperLib.SimpleGraph.Iso.substCongrFiber Q f).symm`. -/
@[simp]
theorem Iso.substCongrFiber_symm_apply (Q : SimpleGraph ι) {W₁ W₂ : ι → Type*}
    {H₁ : ∀ i : ι, SimpleGraph (W₁ i)} {H₂ : ∀ i : ι, SimpleGraph (W₂ i)}
    (f : ∀ i : ι, H₁ i ≃g H₂ i) (p : Σ i : ι, W₂ i) :
    (Iso.substCongrFiber Q f).symm p = ⟨p.1, (f p.1).symm p.2⟩ := rfl

/-- Given a modular partition `P : ι → Set V` of `G` whose parts are independent sets equipped
with equivalences `e i : P i ≃ W`, `G` is isomorphic to `(G.modularQuotient P).lexProd ⊥`. -/
@[expose] noncomputable def Iso.lexProdBotOfModularPartition {G : SimpleGraph V} {P : ι → Set V}
    (hP : G.IsModularPartition P) (hInd : ∀ i : ι, ∀ u ∈ P i, ∀ w ∈ P i, ¬ G.Adj u w)
    (e : ∀ i : ι, P i ≃ W) :
    G ≃g (G.modularQuotient P).lexProd (⊥ : SimpleGraph W) :=
  (hP.substIso.symm.trans
    (Iso.substCongrFiber (G.modularQuotient P) fun i ↦
      { toEquiv := e i
        map_rel_iff' :=
            fun {x y} ↦ by simp [comap_adj, hInd i x.val x.property y.val y.property] })).trans
    (lexProdIsoSubst (G.modularQuotient P) (⊥ : SimpleGraph W)).symm

/-- Every vertex `v` is mapped into the fiber indexed by its part under
`PaperLib.SimpleGraph.Iso.lexProdBotOfModularPartition`. -/
theorem Iso.mem_lexProdBotOfModularPartition_fst {G : SimpleGraph V} {P : ι → Set V}
    (hP : G.IsModularPartition P) (hInd : ∀ i : ι, ∀ u ∈ P i, ∀ w ∈ P i, ¬ G.Adj u w)
    (e : ∀ i : ι, P i ≃ W) (v : V) :
    v ∈ P (Iso.lexProdBotOfModularPartition hP hInd e v).1 :=
  hP.substIso_symm_mem v

/-- Inverse evaluation of `PaperLib.SimpleGraph.Iso.lexProdBotOfModularPartition`. -/
@[simp]
theorem Iso.lexProdBotOfModularPartition_symm_apply {G : SimpleGraph V} {P : ι → Set V}
    (hP : G.IsModularPartition P) (hInd : ∀ i : ι, ∀ u ∈ P i, ∀ w ∈ P i, ¬ G.Adj u w)
    (e : ∀ i : ι, P i ≃ W) (p : ι × W) :
    (Iso.lexProdBotOfModularPartition hP hInd e).symm p = ((e p.1).symm p.2).val :=
  rfl

/-- Open neighborhood of a vertex `p` in `G.lexProd (⊥ : SimpleGraph W)`. -/
theorem neighborSet_lexProd_bot (G : SimpleGraph V) (W : Type*) (p : V × W) :
    (G.lexProd (⊥ : SimpleGraph W)).neighborSet p = G.neighborSet p.1 ×ˢ (Set.univ : Set W) := by
  rw [neighborSet_lexProd]
  have hbot : (⊥ : SimpleGraph W).neighborSet p.2 = ∅ := by ext w; simp
  rw [hbot, Set.prod_empty, Set.union_empty]

/-- Common neighbors of two vertices `p` and `q` in `G.lexProd (⊥ : SimpleGraph W)`. -/
theorem commonNeighbors_lexProd_bot (G : SimpleGraph V) (W : Type*) (p q : V × W) :
    (G.lexProd (⊥ : SimpleGraph W)).commonNeighbors p q =
      G.commonNeighbors p.1 q.1 ×ˢ (Set.univ : Set W) := by
  rw [commonNeighbors, neighborSet_lexProd_bot, neighborSet_lexProd_bot,
    Set.prod_inter_prod, Set.univ_inter]
  rfl

/-- Vertex degree in `G.lexProd (⊥ : SimpleGraph W)`. -/
theorem degree_lexProd_bot [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G.lexProd (⊥ : SimpleGraph W)).Adj] (p : V × W) :
    (G.lexProd (⊥ : SimpleGraph W)).degree p = G.degree p.1 * Fintype.card W := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  have heq : (G.lexProd (⊥ : SimpleGraph W)).neighborSet p ≃ G.neighborSet p.1 × W :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨⟨q.1, (neighborSet_lexProd_bot G W p ▸ hq).1⟩, q.2⟩
      invFun := fun ⟨⟨u, hu⟩, w⟩ ↦ ⟨(u, w), neighborSet_lexProd_bot G W p ▸ ⟨hu, trivial⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod]

/-- If `G` is `k`-regular, then `G.lexProd (⊥ : SimpleGraph W)` is `(k * Fintype.card W)`-regular.
-/
theorem IsRegularOfDegree.lexProd_bot [Fintype V] [Fintype W] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.lexProd (⊥ : SimpleGraph W)).Adj] {k : ℕ}
    (hG : G.IsRegularOfDegree k) :
    (G.lexProd (⊥ : SimpleGraph W)).IsRegularOfDegree (k * Fintype.card W) := fun p ↦ by
  rw [degree_lexProd_bot, hG p.1]

/-- Number of common neighbors of `p` and `q` in `G.lexProd (⊥ : SimpleGraph W)`. -/
theorem card_commonNeighbors_lexProd_bot [Fintype V] [Fintype W] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (G.lexProd (⊥ : SimpleGraph W)).Adj] (p q : V × W) :
    Fintype.card ((G.lexProd (⊥ : SimpleGraph W)).commonNeighbors p q) =
      Fintype.card (G.commonNeighbors p.1 q.1) * Fintype.card W := by
  have heq :
      (G.lexProd (⊥ : SimpleGraph W)).commonNeighbors p q ≃ G.commonNeighbors p.1 q.1 × W :=
    { toFun := fun ⟨r, hr⟩ ↦ ⟨⟨r.1, (commonNeighbors_lexProd_bot G W p q ▸ hr).1⟩, r.2⟩
      invFun := fun ⟨⟨x, hx⟩, w⟩ ↦ ⟨(x, w), commonNeighbors_lexProd_bot G W p q ▸ ⟨hx, trivial⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod]

/-- Two vertices in the same fiber of `G.lexProd (⊥ : SimpleGraph W)` have
`G.degree p.1 * Fintype.card W` common neighbors. -/
theorem card_commonNeighbors_lexProd_bot_same_fst [Fintype V] [Fintype W] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (G.lexProd (⊥ : SimpleGraph W)).Adj] {p q : V × W}
    (hpq : p.1 = q.1) :
    Fintype.card ((G.lexProd (⊥ : SimpleGraph W)).commonNeighbors p q) =
      G.degree p.1 * Fintype.card W := by
  rw [card_commonNeighbors_lexProd_bot, hpq, ← card_neighborSet_eq_degree]
  have hset : G.commonNeighbors q.1 q.1 = G.neighborSet q.1 := by
    ext x; simp [mem_commonNeighbors]
  congr 1
  exact Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hset ▸ hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, hset.symm ▸ hx⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- In a strongly regular graph on a nonempty vertex type with positive degree `0 < k₁`, the
adjacent common-neighbor parameter satisfies `ℓ < k₁`. -/
theorem IsSRGWith.lam_lt_k_of_pos {V₁ : Type*} [Fintype V₁] [Nonempty V₁]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {v₁ k₁ ℓ μ : ℕ}
    (hG₁ : G₁.IsSRGWith v₁ k₁ ℓ μ) (hk₁ : 0 < k₁) : ℓ < k₁ := by
  obtain ⟨u⟩ := ‹Nonempty V₁›
  obtain ⟨w, hw⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree, hG₁.regular u]; exact hk₁ :
      0 < (G₁.neighborFinset u).card)
  rw [mem_neighborFinset] at hw
  calc ℓ = Fintype.card (G₁.commonNeighbors u w) := (hG₁.of_adj u w hw).symm
    _ < G₁.degree u := hw.card_commonNeighbors_lt_degree
    _ = k₁ := hG₁.regular u

/-- Converse construction for `b = k` Deza graphs: if `G₁` is a `(v₁, k₁, lam, lam)` strongly
regular graph on a nonempty finite type with `0 < k₁` and `Fintype.card W = v₂`, then
`G₁.lexProd (⊥ : SimpleGraph W)` is a `(v₁ * v₂, k₁ * v₂, k₁ * v₂, lam * v₂)` Deza graph. -/
theorem IsSRGWith.isDezaGraphWith_lexProd_bot {V₁ W : Type*} [Fintype V₁] [Nonempty V₁]
    [Fintype W] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    [DecidableRel (G₁.lexProd (⊥ : SimpleGraph W)).Adj]
    {v₁ k₁ lam v₂ : ℕ} (hG₁ : G₁.IsSRGWith v₁ k₁ lam lam) (hk₁ : 0 < k₁)
    (hW : Fintype.card W = v₂) :
    IsDezaGraphWith (G₁.lexProd (⊥ : SimpleGraph W))
      (v₁ * v₂) (k₁ * v₂) (k₁ * v₂) (lam * v₂) where
  card := by rw [Fintype.card_prod, hG₁.card, hW]
  a_le_b := Nat.mul_le_mul_right v₂ (IsSRGWith.lam_lt_k_of_pos hG₁ hk₁).le
  regular := hW ▸ IsRegularOfDegree.lexProd_bot hG₁.regular
  commonNeighbors_eq_or p q _ := by
    dsimp only
    by_cases hpq : p.1 = q.1
    · left; rw [card_commonNeighbors_lexProd_bot_same_fst G₁ hpq, hG₁.regular p.1, hW]
    · right
      rw [card_commonNeighbors_lexProd_bot, hW]
      by_cases hadj : G₁.Adj p.1 q.1
      · rw [hG₁.of_adj p.1 q.1 hadj]
      · rw [hG₁.of_not_adj hpq hadj]

/-- Any graph isomorphic to `G₁.lexProd (⊥ : SimpleGraph W)` inherits the Deza graph parameters
`(v₁ * v₂, k₁ * v₂, k₁ * v₂, lam * v₂)` when `G₁.IsSRGWith v₁ k₁ lam lam` with `[Nonempty V₁]`
and `0 < k₁`. -/
theorem IsSRGWith.isDezaGraphWith_of_iso_lexProd_bot {V V₁ W : Type*} [Fintype V] [Fintype V₁]
    [Nonempty V₁] [Fintype W] {D : SimpleGraph V} {G₁ : SimpleGraph V₁}
    [DecidableRel D.Adj] [DecidableRel G₁.Adj]
    (φ : D ≃g G₁.lexProd (⊥ : SimpleGraph W)) {v₁ k₁ lam v₂ : ℕ}
    (hG₁ : G₁.IsSRGWith v₁ k₁ lam lam) (hk₁ : 0 < k₁) (hW : Fintype.card W = v₂) :
    IsDezaGraphWith D (v₁ * v₂) (k₁ * v₂) (k₁ * v₂) (lam * v₂) := by
  classical
  exact Iso.isDezaGraphWith φ.symm (IsSRGWith.isDezaGraphWith_lexProd_bot hG₁ hk₁ hW)

/-- If `G₁` is a `(v₁, k₁, lam, lam)` strongly regular graph on a nonempty finite type with
`0 < k₁`, `Fintype.card W = v₂` (`1 ≤ v₂`), and `2 ≤ v₂ ∨ G₁ ≠ ⊤`, then
`G₁.lexProd (⊥ : SimpleGraph W)` is a divisible design graph with parameters
`(v₁ * v₂, k₁ * v₂, k₁ * v₂, lam * v₂; v₁, v₂)` with respect to `Prod.fst`. -/
theorem IsSRGWith.isDivisibleDesignGraphWith_lexProd_bot {V₁ W : Type*} [Fintype V₁]
    [Nonempty V₁] [DecidableEq V₁] [Fintype W] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {v₁ k₁ lam v₂ : ℕ} (hG₁ : G₁.IsSRGWith v₁ k₁ lam lam) (hk₁ : 0 < k₁)
    (hW : Fintype.card W = v₂) (hv₂ : 1 ≤ v₂) (hne : 2 ≤ v₂ ∨ G₁ ≠ ⊤) :
    IsDivisibleDesignGraphWith (G₁.lexProd (⊥ : SimpleGraph W))
      Prod.fst (v₁ * v₂) (k₁ * v₂) (k₁ * v₂) (lam * v₂) v₁ v₂ where
  card := by rw [Fintype.card_prod, hG₁.card, hW]
  ne_top := by
    intro htop
    rcases hne with hv2 | hGtop
    · obtain ⟨w₁, w₂, hwne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card W)
      obtain ⟨u⟩ := ‹Nonempty V₁›
      have hadj : (G₁.lexProd (⊥ : SimpleGraph W)).Adj (u, w₁) (u, w₂) := by
        rw [htop]; exact fun h ↦ hwne (congrArg Prod.snd h)
      simp [lexProd_adj] at hadj
    · apply hGtop
      ext u₁ u₂
      refine ⟨fun h ↦ G₁.ne_of_adj h, fun hne_u ↦ ?_⟩
      obtain ⟨w⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
      have hadj : (G₁.lexProd (⊥ : SimpleGraph W)).Adj (u₁, w) (u₂, w) := by
        rw [htop]; exact fun h ↦ hne_u (congrArg Prod.fst h)
      simpa [lexProd_adj] using hadj
  ne_bot := by
    intro hbot
    obtain ⟨u⟩ := ‹Nonempty V₁›
    obtain ⟨u', hu'⟩ := Finset.card_pos.mp
      (by rw [card_neighborFinset_eq_degree, hG₁.regular u]; exact hk₁ :
        0 < (G₁.neighborFinset u).card)
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    have hadj : (G₁.lexProd (⊥ : SimpleGraph W)).Adj (u, w) (u', w) :=
      lexProd_adj.mpr (Or.inl ((mem_neighborFinset G₁ u u').mp hu'))
    rw [hbot] at hadj
    exact hadj
  regular := hW ▸ IsRegularOfDegree.lexProd_bot hG₁.regular
  card_groups := hG₁.card
  card_fiber u := by
    rw [← hW, ← Finset.card_univ]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_
      (fun w _ ↦ ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    intro p₁ hp₁ p₂ hp₂ heq
    exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
  same_group p q _ hpq := by
    rw [card_commonNeighbors_lexProd_bot_same_fst G₁ hpq, hG₁.regular p.1, hW]
  diff_group p q hpq := by
    rw [card_commonNeighbors_lexProd_bot, hW]
    by_cases hadj : G₁.Adj p.1 q.1
    · rw [hG₁.of_adj p.1 q.1 hadj]
    · rw [hG₁.of_not_adj hpq hadj]

end LexProdSubst

/-! ### Section 2: Characterization of `b = k` Deza Graphs -/

section DezaBEqK

variable {V : Type*}

/-- Equivalence relation on vertices identifying vertices with the same open neighbor set
`G.neighborSet u = G.neighborSet w` (false twins). -/
@[expose] def neighborSetoid (G : SimpleGraph V) : Setoid V :=
  Setoid.ker G.neighborSet

/-- Definitional characterization of `PaperLib.SimpleGraph.neighborSetoid`. -/
theorem neighborSetoid_def (G : SimpleGraph V) :
    neighborSetoid G = Setoid.ker G.neighborSet := rfl

/-- Logical equivalence unfolding `PaperLib.SimpleGraph.neighborSetoid`. -/
@[simp]
theorem neighborSetoid_iff {G : SimpleGraph V} {u w : V} :
    (neighborSetoid G).r u w ↔ G.neighborSet u = G.neighborSet w := Iff.rfl

/-- Vertices with equal open neighbor sets cannot be adjacent. -/
theorem not_adj_of_neighborSet_eq {G : SimpleGraph V} {u w : V}
    (h : G.neighborSet u = G.neighborSet w) : ¬ G.Adj u w := by
  intro hadj
  have hmem : w ∈ G.neighborSet u := hadj
  rw [h] at hmem
  exact G.loopless.irrefl w hmem

/-- The fibers of `PaperLib.SimpleGraph.neighborSetoid` form a modular partition of any simple
graph. -/
theorem isModularPartition_neighborSetoid (G : SimpleGraph V) :
    G.IsModularPartition
      (fun c : Quotient (neighborSetoid G) ↦ {u : V | Quotient.mk (neighborSetoid G) u = c}) := by
  rw [isModularPartition_iff]
  refine ⟨fun c ↦ Quotient.inductionOn c fun u ↦ ⟨u, rfl⟩,
    fun c₁ c₂ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂), ?_, ?_⟩
  · ext u; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Quotient.mk (neighborSetoid G) u, rfl⟩
  · intro c; rw [isModule_iff]; intro x _ u v hu hv
    have heq : G.neighborSet u = G.neighborSet v :=
      neighborSetoid_iff.mp (Quotient.exact (hu.trans hv.symm))
    rw [G.adj_comm x u, G.adj_comm x v, ← mem_neighborSet, ← mem_neighborSet, heq]

section RegularCommonNeighbors

variable [Fintype V]

/-- In a `k`-regular graph, two vertices have equal open neighbor sets if and only if they have
`k` common neighbors. -/
theorem IsRegularOfDegree.neighborSet_eq_iff_card_commonNeighbors_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (u w : V) :
    G.neighborSet u = G.neighborSet w ↔ Fintype.card (G.commonNeighbors u w) = k := by
  classical
  constructor
  · intro h
    have hcn : G.commonNeighbors u w = G.neighborSet u := by rw [commonNeighbors, h, Set.inter_self]
    have heq_equiv : G.commonNeighbors u w ≃ G.neighborSet u :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hcn ▸ hx⟩, invFun := fun ⟨x, hx⟩ ↦ ⟨x, hcn.symm ▸ hx⟩,
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr heq_equiv, card_neighborSet_eq_degree, hreg u]
  · intro hcard
    have hcard_inter : (G.neighborFinset u ∩ G.neighborFinset w).card = k := by
      rw [← Set.toFinset_card] at hcard
      convert hcard using 2
      ext x; simp [mem_commonNeighbors, mem_neighborFinset]
    have hu : G.neighborFinset u ∩ G.neighborFinset w = G.neighborFinset u :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [hcard_inter, card_neighborFinset_eq_degree, hreg u])
    have hw : G.neighborFinset u ∩ G.neighborFinset w = G.neighborFinset w :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [hcard_inter, card_neighborFinset_eq_degree, hreg w])
    ext x
    simpa [mem_neighborFinset, mem_neighborSet] using Finset.ext_iff.mp (hu.symm.trans hw) x

/-- Double-counting identity for a `k`-regular graph: summing `|N(u) ∩ N(w)|` over all `w : V`
equals `k ^ 2`. -/
theorem IsRegularOfDegree.sum_card_commonNeighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (u : V) :
    ∑ w : V, Fintype.card (G.commonNeighbors u w) = k ^ 2 := by
  classical
  have hterm : ∀ w : V, Fintype.card (G.commonNeighbors u w) =
      ∑ y : V, if G.Adj u y ∧ G.Adj w y then 1 else 0 := fun w ↦ by
    rw [← Set.toFinset_card, Finset.sum_boole]
    have heq : (G.commonNeighbors u w).toFinset =
        Finset.univ.filter fun y : V ↦ G.Adj u y ∧ G.Adj w y := by
      ext y; simp [mem_commonNeighbors]
    rw [heq, Finset.card_filter]; simp
  calc
    ∑ w : V, Fintype.card (G.commonNeighbors u w)
        = ∑ w : V, ∑ y : V, if G.Adj u y ∧ G.Adj w y then 1 else 0 :=
          Finset.sum_congr rfl fun w _ ↦ hterm w
    _ = ∑ y : V, ∑ w : V, if G.Adj u y ∧ G.Adj w y then 1 else 0 := Finset.sum_comm
    _ = ∑ y : V, if G.Adj u y then G.degree y else 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases huy : G.Adj u y
          · simp only [huy, true_and, ↓reduceIte, ← card_neighborFinset_eq_degree,
              neighborFinset_eq_filter, Finset.card_filter]
            exact Finset.sum_congr rfl fun w _ ↦ by simp [G.adj_comm]
          · simp [huy]
    _ = ∑ y ∈ G.neighborFinset u, k := by
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun y : V ↦ G.Adj u y) = G.neighborFinset u := by
            ext y; simp [mem_neighborFinset]
          rw [hfilt]
          exact Finset.sum_congr rfl fun y _ ↦ hreg y
    _ = k ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hreg u, sq]

end RegularCommonNeighbors

private lemma iso_card_commonNeighbors {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (u' w' : W) :
    Fintype.card (H.commonNeighbors u' w') =
      Fintype.card (G.commonNeighbors (φ.symm u') (φ.symm w')) := by
  refine Fintype.card_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, by
        simp only [mem_commonNeighbors] at hy ⊢
        exact ⟨φ.symm.map_adj_iff.mpr hy.1, φ.symm.map_adj_iff.mpr hy.2⟩⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨φ x, by
        simp only [mem_commonNeighbors] at hx ⊢
        rw [← φ.apply_symm_apply u', ← φ.apply_symm_apply w']
        exact ⟨φ.map_adj_iff.mpr hx.1, φ.map_adj_iff.mpr hx.2⟩⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x) }

private lemma iso_isSRGWith {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H)
    {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) : H.IsSRGWith n k ℓ μ where
  card := (Fintype.card_congr φ.toEquiv).symm.trans h.card
  regular w := by
    have heq := φ.degree_eq (φ.symm w)
    rw [φ.apply_symm_apply] at heq
    exact heq.trans (h.regular (φ.symm w))
  of_adj u w hadj := by
    rw [iso_card_commonNeighbors φ u w]
    exact h.of_adj (φ.symm u) (φ.symm w) (φ.symm.map_adj_iff.mpr hadj)
  of_not_adj u w hne hnadj := by
    rw [iso_card_commonNeighbors φ u w]
    exact h.of_not_adj (fun hEq ↦ hne (φ.symm.injective hEq)) (mt φ.symm.map_adj_iff.mp hnadj)

private lemma modularPartition_srg_of_uniform_fibers {V ι : Type*} [Fintype V] [Fintype ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ι → Set V}
    (hP : G.IsModularPartition P) (hInd : ∀ i : ι, ∀ u ∈ P i, ∀ w ∈ P i, ¬ G.Adj u w)
    {m n K lam₂ : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hCardI : Fintype.card ι = m)
    (hCardP : ∀ i : ι, (P i).ncard = n) (hreg : G.IsRegularOfDegree K)
    (hdiff : ∀ i j : ι, i ≠ j → ∀ u ∈ P i, ∀ w ∈ P j, Fintype.card (G.commonNeighbors u w) = lam₂) :
    ∃ (G₁ : SimpleGraph ι) (_ : DecidableRel G₁.Adj)
      (φ : G ≃g G₁.lexProd (⊥ : SimpleGraph (Fin n))),
      (∀ v : V, v ∈ P (φ v).1) ∧ n ∣ K ∧ n ∣ lam₂ ∧
      G₁.IsSRGWith m (K / n) (lam₂ / n) (lam₂ / n) := by
  classical
  have hP_card : ∀ i : ι, Fintype.card (P i) = n := fun i ↦ by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']; exact hCardP i
  let eFib : ∀ i : ι, P i ≃ Fin n := fun i ↦ Fintype.equivFinOfCardEq (hP_card i)
  let G₁ : SimpleGraph ι := G.modularQuotient P
  let φ : G ≃g G₁.lexProd (⊥ : SimpleGraph (Fin n)) :=
    Iso.lexProdBotOfModularPartition hP hInd eFib
  have hdeg_eq : ∀ i : ι, K = G₁.degree i * n := fun i ↦ by
    let p : ι × Fin n := (i, ⟨0, hn⟩)
    have hdeg_phi : (G₁.lexProd (⊥ : SimpleGraph (Fin n))).degree p = G₁.degree i * n := by
      rw [degree_lexProd_bot, Fintype.card_fin]
    have hiso : (G₁.lexProd (⊥ : SimpleGraph (Fin n))).degree p = G.degree (φ.symm p) := by
      convert φ.degree_eq (φ.symm p); exact (φ.apply_symm_apply p).symm
    rw [hiso, hreg (φ.symm p)] at hdeg_phi
    exact hdeg_phi
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by rw [hCardI]; omega : 0 < Fintype.card ι)
  have hn_dvd_K : n ∣ K := ⟨G₁.degree i₀, by linarith [hdeg_eq i₀]⟩
  have hcn_eq : ∀ i j : ι, i ≠ j → lam₂ = Fintype.card (G₁.commonNeighbors i j) * n := by
    intro i j hij
    let pi : ι × Fin n := (i, ⟨0, hn⟩)
    let pj : ι × Fin n := (j, ⟨0, hn⟩)
    have hfu : φ.symm pi ∈ P i := by
      rw [Iso.lexProdBotOfModularPartition_symm_apply]; exact ((eFib i).symm ⟨0, hn⟩).property
    have hfw : φ.symm pj ∈ P j := by
      rw [Iso.lexProdBotOfModularPartition_symm_apply]; exact ((eFib j).symm ⟨0, hn⟩).property
    have hlam_uw := hdiff i j hij _ hfu _ hfw
    rw [← hlam_uw, ← iso_card_commonNeighbors φ pi pj, card_commonNeighbors_lexProd_bot,
      Fintype.card_fin]
  obtain ⟨j₀, k₀, hjk⟩ := Fintype.one_lt_card_iff.mp (by rw [hCardI]; omega)
  have hn_dvd_lam₂ : n ∣ lam₂ :=
    ⟨Fintype.card (G₁.commonNeighbors j₀ k₀), by linarith [hcn_eq j₀ k₀ hjk]⟩
  have hG₁_cn : ∀ i j : ι, i ≠ j → Fintype.card (G₁.commonNeighbors i j) = lam₂ / n :=
    fun i j hij ↦ Nat.eq_of_mul_eq_mul_right hn
      (by rw [← hcn_eq i j hij, Nat.div_mul_cancel hn_dvd_lam₂])
  refine ⟨G₁, inferInstance, φ, Iso.mem_lexProdBotOfModularPartition_fst hP hInd eFib,
    hn_dvd_K, hn_dvd_lam₂,
    { card := hCardI
      regular := fun i ↦ Nat.eq_of_mul_eq_mul_right hn
        (by rw [← hdeg_eq i, Nat.div_mul_cancel hn_dvd_K])
      of_adj := fun i j hadj ↦ hG₁_cn i j (G₁.ne_of_adj hadj)
      of_not_adj := fun i j hij _ ↦ hG₁_cn i j hij }⟩

namespace IsDezaGraphWith

variable [Fintype V] {D : SimpleGraph V} [DecidableRel D.Adj] {v k a : ℕ}

/-- In a nonempty `(v, k, k, a)` Deza graph with `0 < k`, adjacent vertices have `a` common
neighbors, forcing `a < k`. -/
theorem a_lt_k_of_b_eq_k [Nonempty V] (hD : IsDezaGraphWith D v k k a) (hk : 0 < k) :
    a < k := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree, hD.regular u₀]; exact hk :
      0 < (D.neighborFinset u₀).card)
  rw [mem_neighborFinset] at hw₀
  have hlt : Fintype.card (D.commonNeighbors u₀ w₀) < k := by
    simpa [hD.regular u₀] using hw₀.card_commonNeighbors_lt_degree
  rcases hD.commonNeighbors_eq_or (D.ne_of_adj hw₀) with hbk | ha <;> omega

/-- In a `(v, k, k, a)` Deza graph, `D.neighborSet u = D.neighborSet w` is equivalent to
`u = w ∨ Fintype.card (D.commonNeighbors u w) = k`. -/
theorem neighborSet_eq_iff_or (hD : IsDezaGraphWith D v k k a) (u w : V) :
    D.neighborSet u = D.neighborSet w ↔ u = w ∨ Fintype.card (D.commonNeighbors u w) = k := by
  rw [IsRegularOfDegree.neighborSet_eq_iff_card_commonNeighbors_eq hD.regular]
  refine ⟨Or.inr, fun h ↦ h.elim (fun huw ↦ ?_) id⟩
  subst huw
  exact (IsRegularOfDegree.neighborSet_eq_iff_card_commonNeighbors_eq hD.regular u u).mp rfl

/-- Distinct vertices with unequal neighbor sets in a `(v, k, k, a)` Deza graph have `a` common
neighbors. -/
theorem card_commonNeighbors_eq_a_of_neighborSet_ne (hD : IsDezaGraphWith D v k k a) {u w : V}
    (hne : D.neighborSet u ≠ D.neighborSet w) :
    Fintype.card (D.commonNeighbors u w) = a := by
  rcases hD.commonNeighbors_eq_or (fun h ↦ hne (congrArg D.neighborSet h)) with hk | ha
  · exact absurd ((IsRegularOfDegree.neighborSet_eq_iff_card_commonNeighbors_eq hD.regular u w).mpr
      hk) hne
  · exact ha

/-- Double-counting equation for the common-neighborhood class `{w | D.neighborSet u =
D.neighborSet w}` in a nonempty `(v, k, k, a)` Deza graph with `0 < k`. -/
theorem mul_ncard_neighborSet_fiber_add [Nonempty V] (hD : IsDezaGraphWith D v k k a)
    (hk : 0 < k) (u : V) :
    (k - a) * {w : V | D.neighborSet u = D.neighborSet w}.ncard + a * v = k ^ 2 := by
  classical
  let s : Set V := {w : V | D.neighborSet u = D.neighborSet w}
  let C : Finset V := s.toFinset
  have hc_card : C.card = s.ncard := (Set.ncard_eq_toFinset_card' s).symm
  have hc_le : C.card ≤ v := by rw [← hD.card, ← Finset.card_univ]; exact Finset.card_le_univ C
  have hsum :
      ∑ w : V, Fintype.card (D.commonNeighbors u w) = C.card * k + (v - C.card) * a := by
    rw [← Finset.sum_add_sum_compl C (fun w ↦ Fintype.card (D.commonNeighbors u w))]
    have hC : ∑ w ∈ C, Fintype.card (D.commonNeighbors u w) = C.card * k := by
      have hconst : ∀ w ∈ C, Fintype.card (D.commonNeighbors u w) = k := fun w hw ↦
        (IsRegularOfDegree.neighborSet_eq_iff_card_commonNeighbors_eq hD.regular u w).mp
          (by simpa [C, s] using hw)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hCc : ∑ w ∈ Cᶜ, Fintype.card (D.commonNeighbors u w) = (v - C.card) * a := by
      have hconst : ∀ w ∈ Cᶜ, Fintype.card (D.commonNeighbors u w) = a := fun w hw ↦
        hD.card_commonNeighbors_eq_a_of_neighborSet_ne (by simpa [C, s] using hw)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_compl, hD.card, smul_eq_mul]
    rw [hC, hCc]
  have ha_lt : a < k := hD.a_lt_k_of_b_eq_k hk
  have hv : v = C.card + (v - C.card) := (Nat.add_sub_of_le hc_le).symm
  have hk_add : k = (k - a) + a := (Nat.sub_add_cancel ha_lt.le).symm
  rw [← hc_card]
  calc
    (k - a) * C.card + a * v
        = (k - a) * C.card + a * (C.card + (v - C.card)) := by rw [← hv]
    _ = ((k - a) + a) * C.card + (v - C.card) * a := by ring
    _ = C.card * k + (v - C.card) * a := by rw [← hk_add]; ring
    _ = k ^ 2 := hsum.symm.trans (IsRegularOfDegree.sum_card_commonNeighbors hD.regular u)

/-- Exact product formula `(k - a) * |[u]| = k ^ 2 - a * v` for every common-neighborhood class
in a nonempty `(v, k, k, a)` Deza graph with `0 < k`. -/
theorem mul_ncard_neighborSet_fiber_eq [Nonempty V] (hD : IsDezaGraphWith D v k k a)
    (hk : 0 < k) (u : V) :
    (k - a) * {w : V | D.neighborSet u = D.neighborSet w}.ncard = k ^ 2 - a * v :=
  Nat.eq_sub_of_add_eq (hD.mul_ncard_neighborSet_fiber_add hk u)

/-- Divisibility `(k - a) ∣ (k ^ 2 - a * v)` in a nonempty `(v, k, k, a)` Deza graph with
`0 < k`. -/
theorem k_sub_a_dvd_k_sq_sub_a_mul_v [Nonempty V] (hD : IsDezaGraphWith D v k k a)
    (hk : 0 < k) : (k - a) ∣ (k ^ 2 - a * v) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact ⟨{w : V | D.neighborSet u = D.neighborSet w}.ncard,
    (hD.mul_ncard_neighborSet_fiber_eq hk u).symm⟩

/-- Every common-neighborhood equivalence class in a nonempty `(v, k, k, a)` Deza graph with
`0 < k` has uniform cardinality `(k ^ 2 - a * v) / (k - a)`. -/
theorem ncard_neighborSet_fiber_eq [Nonempty V] (hD : IsDezaGraphWith D v k k a) (hk : 0 < k)
    (u : V) :
    {w : V | D.neighborSet u = D.neighborSet w}.ncard = (k ^ 2 - a * v) / (k - a) :=
  Nat.eq_div_of_mul_eq_right (Nat.sub_ne_zero_of_lt (hD.a_lt_k_of_b_eq_k hk))
    (hD.mul_ncard_neighborSet_fiber_eq hk u)

/-- The common-neighborhood class size `v₂ = (k ^ 2 - a * v) / (k - a)` satisfies `1 ≤ v₂` in
any nonempty `(v, k, k, a)` Deza graph with `0 < k`. -/
theorem one_le_classSize_of_b_eq_k [Nonempty V] (hD : IsDezaGraphWith D v k k a) (hk : 0 < k) :
    1 ≤ (k ^ 2 - a * v) / (k - a) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  rw [← hD.ncard_neighborSet_fiber_eq hk u]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, rfl⟩

/-- Forward characterization of Deza graphs with `b = k`: every nonempty `(v, k, k, a)` Deza
graph with `0 < k` has class size `v₂ = (k ^ 2 - a * v) / (k - a) ≥ 1`, quotient parameters
`v₁ = v / v₂ ≥ 2`, `k₁ = k / v₂ > 0`, `lam = a / v₂` satisfying exact divisibilities, a strongly
regular quotient graph `G₁` with parameters `(v₁, k₁, lam, lam)`, and an isomorphism
`D ≃g G₁.lexProd (⊥ : SimpleGraph (Fin v₂))`. -/
theorem exists_srg_lexProd_bot_of_b_eq_k [Nonempty V] (hD : IsDezaGraphWith D v k k a)
    (hk : 0 < k) :
    let v₂ := (k ^ 2 - a * v) / (k - a)
    let v₁ := v / v₂
    let k₁ := k / v₂
    let lam := a / v₂
    1 ≤ v₂ ∧ 2 ≤ v₁ ∧ 0 < k₁ ∧ a < k ∧ (k - a) ∣ (k ^ 2 - a * v) ∧
      v₂ ∣ v ∧ v₂ ∣ k ∧ v₂ ∣ a ∧
      ∃ (G₁ : SimpleGraph (Fin v₁)) (_ : DecidableRel G₁.Adj),
        G₁.IsSRGWith v₁ k₁ lam lam ∧ Nonempty (D ≃g G₁.lexProd (⊥ : SimpleGraph (Fin v₂))) := by
  classical
  let v₂ := (k ^ 2 - a * v) / (k - a)
  let v₁ := v / v₂
  let k₁ := k / v₂
  let lam := a / v₂
  have hv₂_pos : 1 ≤ v₂ := hD.one_le_classSize_of_b_eq_k hk
  have ha_lt : a < k := hD.a_lt_k_of_b_eq_k hk
  have hdvd_ka : (k - a) ∣ (k ^ 2 - a * v) := hD.k_sub_a_dvd_k_sq_sub_a_mul_v hk
  have hfib_card : ∀ c : Quotient (neighborSetoid D),
      {u : V | Quotient.mk (neighborSetoid D) u = c}.ncard = v₂ := fun c ↦
    Quotient.inductionOn c fun u ↦ by
      have hset :
          {w : V | Quotient.mk (neighborSetoid D) w = Quotient.mk (neighborSetoid D) u} =
            {w : V | D.neighborSet u = D.neighborSet w} := by
        ext w; simp only [Set.mem_ofPred_eq, Quotient.eq, neighborSetoid_iff, eq_comm]
      rw [hset]; exact hD.ncard_neighborSet_fiber_eq hk u
  have hcard_Q : Fintype.card (Quotient (neighborSetoid D)) * v₂ = v := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (neighborSetoid D)) (s := Finset.univ) (t := Finset.univ)
      (fun u _ ↦ Finset.mem_univ _)
    have hterm : ∀ c : Quotient (neighborSetoid D),
        (Finset.univ.filter fun u : V ↦ Quotient.mk (neighborSetoid D) u = c).card = v₂ :=
      fun c ↦ by
        rw [← hfib_card c, Set.ncard_eq_toFinset_card']
        congr 2; ext u; simp
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Finset.card_univ, hD.card] at hpart
    exact hpart.symm
  have hv₂_dvd_v : v₂ ∣ v := ⟨Fintype.card (Quotient (neighborSetoid D)), by linarith⟩
  have hQ_eq : Fintype.card (Quotient (neighborSetoid D)) = v₁ :=
    Nat.eq_div_of_mul_eq_left (by omega) hcard_Q
  have hv₁_two : 2 ≤ v₁ := by
    rw [← hQ_eq]
    obtain ⟨u₀⟩ := ‹Nonempty V›
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
      (by rw [card_neighborFinset_eq_degree, hD.regular u₀]; exact hk :
        0 < (D.neighborFinset u₀).card)
    have hne : Quotient.mk (neighborSetoid D) u₀ ≠ Quotient.mk (neighborSetoid D) w₀ :=
      fun heq ↦ not_adj_of_neighborSet_eq (neighborSetoid_iff.mp (Quotient.exact heq))
        ((mem_neighborFinset D u₀ w₀).mp hw₀)
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
  let P : Quotient (neighborSetoid D) → Set V :=
    fun c ↦ {u : V | Quotient.mk (neighborSetoid D) u = c}
  have hInd : ∀ c : Quotient (neighborSetoid D), ∀ u ∈ P c, ∀ w ∈ P c, ¬ D.Adj u w :=
    fun _ _ hu _ hw ↦ not_adj_of_neighborSet_eq (neighborSetoid_iff.mp (Quotient.exact
      (hu.trans hw.symm)))
  have hdiff : ∀ c₁ c₂ : Quotient (neighborSetoid D), c₁ ≠ c₂ → ∀ u ∈ P c₁, ∀ w ∈ P c₂,
      Fintype.card (D.commonNeighbors u w) = a := fun _ _ hne _ hu _ hw ↦
    hD.card_commonNeighbors_eq_a_of_neighborSet_ne fun heq ↦
      hne (hu.symm.trans ((Quotient.sound (neighborSetoid_iff.mpr heq)).trans hw))
  obtain ⟨G₁', _, φ', _, hv₂_dvd_k, hv₂_dvd_a, hG₁'_srg⟩ :=
    modularPartition_srg_of_uniform_fibers (isModularPartition_neighborSetoid D) hInd
      (m := v₁) hv₁_two hv₂_pos hQ_eq hfib_card hD.regular hdiff
  let eQ : Quotient (neighborSetoid D) ≃ Fin v₁ := Fintype.equivFinOfCardEq hQ_eq
  let G₁ : SimpleGraph (Fin v₁) := G₁'.comap eQ.symm
  let eIso : G₁' ≃g G₁ := { toEquiv := eQ, map_rel_iff' := fun {_ _} ↦ by simp [G₁, comap_adj] }
  let φ : D ≃g G₁.lexProd (⊥ : SimpleGraph (Fin v₂)) :=
    φ'.trans (Iso.lexProdCongr eIso (Iso.refl (G := (⊥ : SimpleGraph (Fin v₂)))))
  have hk₁_pos : 0 < k₁ := Nat.div_pos (Nat.le_of_dvd hk hv₂_dvd_k) hv₂_pos
  exact ⟨hv₂_pos, hv₁_two, hk₁_pos, ha_lt, hdvd_ka, hv₂_dvd_v, hv₂_dvd_k, hv₂_dvd_a,
    G₁, inferInstance, iso_isSRGWith eIso hG₁'_srg, ⟨φ⟩⟩

/-- Degenerate `k = 0` boundary behavior: any `(v, 0, b, a)` Deza graph is edgeless (`⊥`). -/
theorem eq_bot_of_k_eq_zero {b : ℕ} (hD : IsDezaGraphWith D v 0 b a) : D = ⊥ := by
  ext u w
  simp only [bot_adj, iff_false]
  intro hadj
  have hpos : 0 < D.degree u := by
    rw [← card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨w, (mem_neighborFinset D u w).mpr hadj⟩
  have hdeg : D.degree u = 0 := hD.regular u
  omega

end IsDezaGraphWith

/-- Full characterization of Deza graphs with `b = k` on nonempty finite vertex types (`0 < k`):
`D` is a `(v, k, k, a)` Deza graph if and only if `D ≃g G₁.lexProd (⊥ : SimpleGraph (Fin v₂))` for
some `(v₁, k₁, lam, lam)` strongly regular graph `G₁` on `Fin v₁` (`1 ≤ v₁`, `1 ≤ v₂`, `0 < k₁`,
`v = v₁ * v₂`, `k = k₁ * v₂`, `a = lam * v₂`). -/
theorem isDezaGraphWith_b_eq_k_iff_exists_iso_lexProd {V : Type*} [Fintype V] [Nonempty V]
    (D : SimpleGraph V) [DecidableRel D.Adj] {v k a : ℕ} (hk : 0 < k) :
    IsDezaGraphWith D v k k a ↔
      ∃ (v₁ v₂ k₁ lam : ℕ) (G₁ : SimpleGraph (Fin v₁)) (_ : DecidableRel G₁.Adj),
        1 ≤ v₁ ∧ 1 ≤ v₂ ∧ 0 < k₁ ∧
        v = v₁ * v₂ ∧ k = k₁ * v₂ ∧ a = lam * v₂ ∧
        G₁.IsSRGWith v₁ k₁ lam lam ∧
        Nonempty (D ≃g G₁.lexProd (⊥ : SimpleGraph (Fin v₂))) := by
  constructor
  · intro hD
    obtain ⟨hv₂, hv₁, hk₁, _, _, hdvd_v, hdvd_k, hdvd_a, G₁, hdec, hG₁, hφ⟩ :=
      hD.exists_srg_lexProd_bot_of_b_eq_k hk
    let v₂ := (k ^ 2 - a * v) / (k - a)
    exact ⟨v / v₂, v₂, k / v₂, a / v₂, G₁, hdec, Nat.le_trans (by decide) hv₁, hv₂, hk₁,
      (Nat.div_mul_cancel hdvd_v).symm, (Nat.div_mul_cancel hdvd_k).symm,
      (Nat.div_mul_cancel hdvd_a).symm, hG₁, hφ⟩
  · rintro ⟨v₁, v₂, k₁, lam, G₁, _, hv₁, _, hk₁, hv, hk_eq, ha_eq, hG₁, ⟨φ⟩⟩
    have : Nonempty (Fin v₁) := Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; omega)
    rw [hv, hk_eq, ha_eq]
    exact IsSRGWith.isDezaGraphWith_of_iso_lexProd_bot φ hG₁ hk₁ (Fintype.card_fin v₂)

/-! ### DDG Canonical-Class Composition Corollary (`K = lam₁`) -/

namespace IsDivisibleDesignGraphWith

variable {ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι} {nVerts K lam₂ m n : ℕ}

/-- In a divisible design graph with `K = lam₁`, the inter-group common-neighbor parameter
satisfies `lam₂ < K`. -/
theorem lam₂_lt_K_of_lam₁_eq (hG : IsDivisibleDesignGraphWith G g nVerts K K lam₂ m n) :
    lam₂ < K := by
  have hex : ∃ u w : V, G.Adj u w := by
    by_contra! hno; exact hG.ne_bot (by ext u w; simpa using hno u w)
  obtain ⟨u, w, huw⟩ := hex
  have hgne : g u ≠ g w := by
    intro hgeq
    have hcn := hG.same_group u w (G.ne_of_adj huw) hgeq
    have hlt : Fintype.card (G.commonNeighbors u w) < K := by
      simpa [hG.regular u] using huw.card_commonNeighbors_lt_degree
    omega
  rw [← hG.diff_group u w hgne, ← hG.regular u]
  exact huw.card_commonNeighbors_lt_degree

/-- In a divisible design graph with `K = lam₁`, the group partition fibers of `g` coincide with
the common-neighborhood equivalence classes: `g u = g w ↔ G.neighborSet u = G.neighborSet w`. -/
theorem group_eq_iff_neighborSet_eq (hG : IsDivisibleDesignGraphWith G g nVerts K K lam₂ m n)
    (u w : V) :
    g u = g w ↔ G.neighborSet u = G.neighborSet w := by
  constructor
  · intro hg
    by_cases huw : u = w
    · subst huw; rfl
    · exact (IsRegularOfDegree.neighborSet_eq_iff_card_commonNeighbors_eq hG.regular u w).mpr
        (hG.same_group u w huw hg)
  · intro hset
    by_contra hgne
    have hcn1 :=
      (IsRegularOfDegree.neighborSet_eq_iff_card_commonNeighbors_eq hG.regular u w).mp hset
    have hcn2 := hG.diff_group u w hgne
    have hlt := hG.lam₂_lt_K_of_lam₁_eq
    omega

/-- Canonical-class composition corollary for divisible design graphs with `K = lam₁`: the fibers
of `g` are the common-neighborhood classes, yielding a quotient strongly regular graph
`G₁ : SimpleGraph ι` with parameters `(m, K / n, lam₂ / n, lam₂ / n)`, exact divisibilities
`n ∣ K` and `n ∣ lam₂`, `2 ≤ m`, and a fiber-preserving isomorphism
`G ≃g G₁.lexProd (⊥ : SimpleGraph (Fin n))`. -/
theorem exists_srg_lexProd_bot_of_lam₁_eq
    (hG : IsDivisibleDesignGraphWith G g nVerts K K lam₂ m n) :
    ∃ (G₁ : SimpleGraph ι) (_ : DecidableRel G₁.Adj)
      (φ : G ≃g G₁.lexProd (⊥ : SimpleGraph (Fin n))),
      (∀ v : V, (φ v).1 = g v) ∧
      n ∣ K ∧ n ∣ lam₂ ∧ 2 ≤ m ∧
      G₁.IsSRGWith m (K / n) (lam₂ / n) (lam₂ / n) := by
  classical
  have hn_pos : 0 < n := hG.n_pos
  let P : ι → Set V := fun i ↦ {v : V | g v = i}
  have hP : G.IsModularPartition P := by
    rw [isModularPartition_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦
      hij (hi.symm.trans hj), by ext v; simp [P], fun i ↦ ?_⟩
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp
        (by rw [hG.card_fiber i]; exact hn_pos : 0 < (Finset.univ.filter fun v : V ↦ g v = i).card)
      exact ⟨v, (Finset.mem_filter.mp hv).2⟩
    · rw [isModule_iff]; intro x _ u w hu hw
      have heq := (hG.group_eq_iff_neighborSet_eq u w).mp (hu.trans hw.symm)
      rw [G.adj_comm x u, G.adj_comm x w, ← mem_neighborSet, ← mem_neighborSet, heq]
  have hInd : ∀ i : ι, ∀ u ∈ P i, ∀ w ∈ P i, ¬ G.Adj u w := fun _ u hu w hw ↦
    not_adj_of_neighborSet_eq ((hG.group_eq_iff_neighborSet_eq u w).mp (hu.trans hw.symm))
  have hP_card : ∀ i : ι, (P i).ncard = n := fun i ↦ by
    rw [Set.ncard_eq_toFinset_card']
    convert hG.card_fiber i using 2
    ext v; simp [P]
  have hm_two : 2 ≤ m := by
    rw [← hG.card_groups]
    have hex : ∃ u w : V, G.Adj u w := by
      by_contra! hno; exact hG.ne_bot (by ext u w; simpa using hno u w)
    obtain ⟨u, w, huw⟩ := hex
    have hgne : g u ≠ g w := fun hgeq ↦
      not_adj_of_neighborSet_eq ((hG.group_eq_iff_neighborSet_eq u w).mp hgeq) huw
    exact Fintype.one_lt_card_iff.mpr ⟨g u, g w, hgne⟩
  have hdiff : ∀ i j : ι, i ≠ j → ∀ u ∈ P i, ∀ w ∈ P j,
      Fintype.card (G.commonNeighbors u w) = lam₂ := fun i j hij u hu w hw ↦
    hG.diff_group u w (by rw [show g u = i from hu, show g w = j from hw]; exact hij)
  obtain ⟨G₁, hdec, φ, hmem, hn_dvd_K, hn_dvd_lam₂, hG₁_srg⟩ :=
    modularPartition_srg_of_uniform_fibers hP hInd hm_two hn_pos hG.card_groups
      hP_card hG.regular hdiff
  exact ⟨G₁, hdec, φ, fun v ↦ (hmem v).symm, hn_dvd_K, hn_dvd_lam₂, hm_two, hG₁_srg⟩

end IsDivisibleDesignGraphWith

end DezaBEqK

/-! ### Section 3: Concrete Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

/-- The complete graph `⊤ : SimpleGraph (Fin 2)` is strongly regular with parameters
`(2, 1, 0, 0)`. -/
theorem isSRGWith_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsSRGWith 2 1 0 0 := by
  simpa using (IsSRGWith.top (V := Fin 2) (μ := 0))

/-- Positive witness: `(⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))` is a
`(4, 2, 2, 0)` Deza graph (`b = k = 2`, class size `(2 ^ 2 - 0 * 4) / (2 - 0) = 2`). -/
theorem isDezaGraphWith_top_fin_two_lexProd_bot :
    IsDezaGraphWith ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))) 4 2 2 0 :=
  IsSRGWith.isDezaGraphWith_lexProd_bot isSRGWith_top_fin_two (by decide) (Fintype.card_fin 2)

/-- Positive witness: the common-neighborhood class of `(0, 0)` in
`(⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))` has cardinality
`v₂ = (2 ^ 2 - 0 * 4) / (2 - 0) = 2`. -/
theorem ncard_neighborSet_fiber_top_fin_two_lexProd_bot :
    {w : Fin 2 × Fin 2 |
      ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).neighborSet (0, 0) =
      ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).neighborSet w}.ncard = 2 := by
  rw [isDezaGraphWith_top_fin_two_lexProd_bot.ncard_neighborSet_fiber_eq (by decide) (0, 0)]
  norm_num

/-- Positive witness: `(⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))` is a
`(4, 2, 2, 0; 2, 2)` divisible design graph with respect to `Prod.fst`. -/
theorem isDivisibleDesignGraphWith_top_fin_two_lexProd_bot :
    IsDivisibleDesignGraphWith ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2)))
      Prod.fst 4 2 2 0 2 2 :=
  IsSRGWith.isDivisibleDesignGraphWith_lexProd_bot isSRGWith_top_fin_two (by decide)
    (Fintype.card_fin 2) (by decide) (Or.inl (by decide))

/-- Explicit graph isomorphism identifying `cycleGraph 4` with
`(⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))`. -/
@[expose] def cycleGraphFourIsoTopLexProdBot :
    cycleGraph 4 ≃g (⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2)) where
  toFun i := (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨i.val / 2, by omega⟩)
  invFun p := ⟨p.1.val + 2 * p.2.val, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- Evaluation of `PaperLib.SimpleGraph.cycleGraphFourIsoTopLexProdBot`. -/
@[simp]
theorem cycleGraphFourIsoTopLexProdBot_apply (i : Fin 4) :
    cycleGraphFourIsoTopLexProdBot i =
      (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨i.val / 2, by omega⟩) :=
  rfl

/-- Evaluation of `PaperLib.SimpleGraph.cycleGraphFourIsoTopLexProdBot.symm`. -/
@[simp]
theorem cycleGraphFourIsoTopLexProdBot_symm_apply (p : Fin 2 × Fin 2) :
    cycleGraphFourIsoTopLexProdBot.symm p = ⟨p.1.val + 2 * p.2.val, by omega⟩ :=
  rfl

/-- Positive witness: `cycleGraph 4` is a `(4, 2, 2, 0)` Deza graph (`b = k = 2`). -/
theorem isDezaGraphWith_cycleGraph_four : IsDezaGraphWith (cycleGraph 4) 4 2 2 0 :=
  IsSRGWith.isDezaGraphWith_of_iso_lexProd_bot cycleGraphFourIsoTopLexProdBot isSRGWith_top_fin_two
    (by decide) (Fintype.card_fin 2)

/-- Positive witness: `cycleGraph 4` is a `(4, 2, 2, 0; 2, 2)` divisible design graph with
respect to vertex parity. -/
theorem isDivisibleDesignGraphWith_cycleGraph_four :
    IsDivisibleDesignGraphWith (cycleGraph 4)
      (fun i : Fin 4 ↦ (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) 4 2 2 0 2 2 := by
  have hcomp :
      (Prod.fst ∘ cycleGraphFourIsoTopLexProdBot : Fin 4 → Fin 2) =
        (fun i : Fin 4 ↦ (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) := rfl
  rw [← hcomp]
  exact (Iso.isDivisibleDesignGraphWith_iff cycleGraphFourIsoTopLexProdBot Prod.fst).mpr
    isDivisibleDesignGraphWith_top_fin_two_lexProd_bot

private lemma card_commonNeighbors_cycleSix (u w : Fin 6) :
    Fintype.card ((cycleGraph 6).commonNeighbors u w) =
      (Finset.univ.filter
        fun x : Fin 6 ↦ (cycleGraph 6).Adj u x ∧ (cycleGraph 6).Adj w x).card := by
  rw [← Set.toFinset_card]
  congr 1; ext x; simp [mem_commonNeighbors]

/-- Negative witness: `cycleGraph 6` is not a `(6, 2, 2, a)` Deza graph for any `a`. -/
theorem not_isDezaGraphWith_cycleGraph_six_b_eq_k :
    ∀ a : ℕ, ¬ IsDezaGraphWith (cycleGraph 6) 6 2 2 a := by
  intro a h
  have h02 : Fintype.card ((cycleGraph 6).commonNeighbors 0 2) = 1 := by
    rw [card_commonNeighbors_cycleSix]; decide
  have h03 : Fintype.card ((cycleGraph 6).commonNeighbors 0 3) = 0 := by
    rw [card_commonNeighbors_cycleSix]; decide
  rcases h.commonNeighbors_eq_or (by decide : (0 : Fin 6) ≠ 2) with h2 | ha2
  · omega
  · rcases h.commonNeighbors_eq_or (by decide : (0 : Fin 6) ≠ 3) with h3 | ha3 <;> omega

/-- Sharpness witness for `b = k`: `cycleGraph 6` is a `(6, 2, 1, 0)` Deza graph with
`b = 1 ≠ 2 = k`, and does not satisfy `IsDezaGraphWith (cycleGraph 6) 6 2 2 a` for any `a`. -/
theorem isDezaGraphWith_cycleGraph_six_sharp :
    IsDezaGraphWith (cycleGraph 6) 6 2 1 0 ∧
      ∀ a : ℕ, ¬ IsDezaGraphWith (cycleGraph 6) 6 2 2 a :=
  ⟨isDezaGraphWith_cycleGraph_six, not_isDezaGraphWith_cycleGraph_six_b_eq_k⟩

/-- Sharpness witness: `cycleGraph 6` cannot be isomorphic to
`G₁.lexProd (⊥ : SimpleGraph (Fin v₂))` for any strongly regular graph `G₁` with parameters
`(v₁, k₁, lam, lam)` (`1 ≤ v₁`, `1 ≤ v₂`, `0 < k₁`). -/
theorem not_exists_srg_lexProd_bot_iso_cycleGraph_six :
    ¬ ∃ (v₁ v₂ k₁ lam : ℕ) (G₁ : SimpleGraph (Fin v₁)) (_ : DecidableRel G₁.Adj),
        1 ≤ v₁ ∧ 1 ≤ v₂ ∧ 0 < k₁ ∧ G₁.IsSRGWith v₁ k₁ lam lam ∧
          Nonempty (cycleGraph 6 ≃g G₁.lexProd (⊥ : SimpleGraph (Fin v₂))) := by
  rintro ⟨v₁, v₂, k₁, lam, G₁, _, hv₁, _, hk₁, hG₁, ⟨φ⟩⟩
  have hcard : 6 = v₁ * v₂ := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr φ.toEquiv
  have hdeg : 2 = k₁ * v₂ := by
    have hd : (cycleGraph 6).degree 0 = 2 := isDezaGraphWith_cycleGraph_six.regular 0
    have hdφ := φ.degree_eq 0
    classical
    have hd_prod : (G₁.lexProd (⊥ : SimpleGraph (Fin v₂))).degree (φ 0) = k₁ * v₂ := by
      rw [degree_lexProd_bot, hG₁.regular (φ 0).1, Fintype.card_fin]
    omega
  have : Nonempty (Fin v₁) := Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; omega)
  have hdeza := IsSRGWith.isDezaGraphWith_of_iso_lexProd_bot φ hG₁ hk₁ (Fintype.card_fin v₂)
  rw [← hcard, ← hdeg] at hdeza
  exact not_isDezaGraphWith_cycleGraph_six_b_eq_k (lam * v₂) hdeza

end Witnesses

end PaperLib.SimpleGraph
