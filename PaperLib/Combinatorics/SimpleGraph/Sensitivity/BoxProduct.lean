/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.Sensitivity.Basic
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Box Product Isomorphisms, Bipartite Matchings, and Imbalance Bounds

This module develops structural graph isomorphisms, bipartition character multiplication, perfect
matching replication and independence-number bounds, and the two-sided imbalance upper bound for
$t$-sensitivity on finite Cartesian box products (`SimpleGraph.piBoxProd`, `SimpleGraph.boxProd`,
and `SimpleGraph.boxPower`):

1. **Embedding monotonicity and box-product isomorphisms**:
   `SimpleGraph.Embedding.induceMaxDegree_le`, `SimpleGraph.piBoxProdCongrLeft`,
   `SimpleGraph.piBoxProdCongrRight`, `SimpleGraph.piBoxProdSumIso`,
   `SimpleGraph.piBoxProdSigmaIso`, `SimpleGraph.piBoxProdUniqueIso`,
   `SimpleGraph.boxPowerSuccIso`, `SimpleGraph.boxPowerCongr`,
   `SimpleGraph.boxPowerMulIso`, `SimpleGraph.pathGraphTwoIsoHypercubeOne`,
   `SimpleGraph.boxPowerPathGraphTwoIsoHypercubeGraph`, and
   `SimpleGraph.cycleGraphFourIsoHypercubeTwo`.
2. **Bipartition characters, perfect matchings, and independence numbers**:
   `SimpleGraph.IsBipartiteChar.boxProd`, `SimpleGraph.IsBipartiteChar.piBoxProd`,
   `SimpleGraph.IsBipartite.boxProd`, `SimpleGraph.IsBipartite.piBoxProd`,
   `SimpleGraph.Subgraph.IsPerfectMatching.mate`,
   `SimpleGraph.IsBipartiteChar.sum_eq_zero_of_isPerfectMatching`,
   `SimpleGraph.IsBipartite.not_isUnbalancedBipartite_of_isPerfectMatching`,
   `SimpleGraph.IsIndepSet.card_mul_two_le_of_isPerfectMatching`,
   `SimpleGraph.IsBipartite.card_eq_two_mul_indepNum_of_isPerfectMatching`,
   `SimpleGraph.IsBipartite.indepNum_eq_div_two_of_isPerfectMatching`,
   `SimpleGraph.Subgraph.IsPerfectMatching.exists_boxProd_left`, and
   `SimpleGraph.Subgraph.IsPerfectMatching.exists_piBoxProd`.
3. **Two-sided imbalance upper bound**: `SimpleGraph.excessSensitivity_le_of_twoSidedImbalance`.

## Main declarations

- `SimpleGraph.Embedding.induceMaxDegree_le`, `SimpleGraph.piBoxProdCongrLeft`,
  `SimpleGraph.piBoxProdCongrRight`, `SimpleGraph.piBoxProdSumIso`,
  `SimpleGraph.piBoxProdSigmaIso`, `SimpleGraph.piBoxProdUniqueIso`,
  `SimpleGraph.boxPowerSuccIso`, `SimpleGraph.boxPowerCongr`,
  `SimpleGraph.boxPowerMulIso`, `SimpleGraph.pathGraphTwoIsoHypercubeOne`,
  `SimpleGraph.boxPowerPathGraphTwoIsoHypercubeGraph`,
  `SimpleGraph.cycleGraphFourIsoHypercubeTwo`
- `SimpleGraph.IsBipartiteChar.boxProd`, `SimpleGraph.IsBipartiteChar.piBoxProd`,
  `SimpleGraph.IsBipartite.boxProd`, `SimpleGraph.IsBipartite.piBoxProd`,
  `SimpleGraph.Subgraph.IsPerfectMatching.mate`,
  `SimpleGraph.IsBipartiteChar.sum_eq_zero_of_isPerfectMatching`,
  `SimpleGraph.IsBipartite.not_isUnbalancedBipartite_of_isPerfectMatching`,
  `SimpleGraph.IsIndepSet.card_mul_two_le_of_isPerfectMatching`,
  `SimpleGraph.IsBipartite.card_eq_two_mul_indepNum_of_isPerfectMatching`,
  `SimpleGraph.IsBipartite.indepNum_eq_div_two_of_isPerfectMatching`,
  `SimpleGraph.Subgraph.IsPerfectMatching.exists_boxProd_left`,
  `SimpleGraph.Subgraph.IsPerfectMatching.exists_piBoxProd`
- `SimpleGraph.excessSensitivity_le_of_twoSidedImbalance`

## References

* Zhen-Mu Hong, Zi-Yi Wu, Zheng-Jiang Xia, *Graph Sensitivity of Cartesian Products with Matched
  Bridges*, arXiv:2610.09483 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section BoxProductIsos

universe u

/-- Graph embeddings preserve induced maximum degree upward: if `e` maps `S` into `U`, then
`G.induceMaxDegree S ≤ H.induceMaxDegree U`. -/
theorem Embedding.induceMaxDegree_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ↪g H) {S : Finset V} {U : Finset W}
    (hSU : ∀ v ∈ S, e v ∈ U) :
    G.induceMaxDegree S ≤ H.induceMaxDegree U := by
  refine induceMaxDegree_le_iff_card_filter.mpr fun v hv ↦ ?_
  have hcard :
      (S.filter fun w ↦ G.Adj v w).card ≤ (U.filter fun y ↦ H.Adj (e v) y).card := by
    refine Finset.card_le_card_of_injOn (fun w ↦ e w)
      (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    have hw' := Finset.mem_coe.mp hw
    obtain ⟨hwS, hvw⟩ := Finset.mem_filter.mp hw'
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hSU w hwS, e.map_adj_iff.mpr hvw⟩)
  exact hcard.trans (induceMaxDegree_le_iff_card_filter.mp le_rfl (e v) (hSU v hv))

/-- Reindexing the factors of `SimpleGraph.piBoxProd` along an index equivalence yields a
graph isomorphism. -/
def piBoxProdCongrLeft {ι₁ ι₂ : Type*} {V : ι₂ → Type*} (e : ι₁ ≃ ι₂)
    (G : ∀ j, SimpleGraph (V j)) :
    piBoxProd (fun i ↦ G (e i)) ≃g piBoxProd G where
  toEquiv := Equiv.piCongrLeft V e
  map_rel_iff' {x y} := by
    simp only [piBoxProd_adj]
    constructor
    · rintro ⟨j, hadj, heq⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      refine ⟨i, ?_, fun i' hi' ↦ ?_⟩
      · simpa only [Equiv.piCongrLeft_apply_apply] using hadj
      · have hei : e i' ≠ e i := fun h ↦ hi' (e.injective h)
        have hxy := heq (e i') hei
        rwa [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply] at hxy
    · rintro ⟨i, hadj, heq⟩
      refine ⟨e i, ?_, fun j hj ↦ ?_⟩
      · simpa only [Equiv.piCongrLeft_apply_apply] using hadj
      · obtain ⟨i', rfl⟩ := e.surjective j
        have hii' : i' ≠ i := fun h ↦ hj (congrArg e h)
        simpa only [Equiv.piCongrLeft_apply_apply] using heq i' hii'

@[simp, grind =]
lemma piBoxProdCongrLeft_symm_apply {ι₁ ι₂ : Type*} {V : ι₂ → Type*} (e : ι₁ ≃ ι₂)
    (G : ∀ j, SimpleGraph (V j)) (y : ∀ j, V j) (i : ι₁) :
    (piBoxProdCongrLeft e G).symm y i = y (e i) :=
  rfl

@[simp, grind =]
lemma piBoxProdCongrLeft_apply_apply {ι₁ ι₂ : Type*} {V : ι₂ → Type*} (e : ι₁ ≃ ι₂)
    (G : ∀ j, SimpleGraph (V j)) (x : ∀ i, V (e i)) (i : ι₁) :
    piBoxProdCongrLeft e G x (e i) = x i :=
  Equiv.piCongrLeft_apply_apply V e x i

/-- Fiberwise graph isomorphisms induce a graph isomorphism on `SimpleGraph.piBoxProd`. -/
def piBoxProdCongrRight {ι : Type*} {V₁ V₂ : ι → Type*} {G₁ : ∀ i, SimpleGraph (V₁ i)}
    {G₂ : ∀ i, SimpleGraph (V₂ i)} (φ : ∀ i, G₁ i ≃g G₂ i) :
    piBoxProd G₁ ≃g piBoxProd G₂ where
  toEquiv := Equiv.piCongrRight fun i ↦ (φ i).toEquiv
  map_rel_iff' {x y} := by
    simp only [Equiv.piCongrRight_apply, piBoxProd_adj]
    refine exists_congr fun i ↦ ?_
    exact and_congr (φ i).map_rel_iff (forall₂_congr fun j _ ↦ (φ j).toEquiv.apply_eq_iff_eq)

@[simp, grind =]
lemma piBoxProdCongrRight_apply {ι : Type*} {V₁ V₂ : ι → Type*} {G₁ : ∀ i, SimpleGraph (V₁ i)}
    {G₂ : ∀ i, SimpleGraph (V₂ i)} (φ : ∀ i, G₁ i ≃g G₂ i) (x : ∀ i, V₁ i) (i : ι) :
    piBoxProdCongrRight φ x i = φ i (x i) :=
  rfl

@[simp, grind =]
lemma piBoxProdCongrRight_symm_apply {ι : Type*} {V₁ V₂ : ι → Type*} {G₁ : ∀ i, SimpleGraph (V₁ i)}
    {G₂ : ∀ i, SimpleGraph (V₂ i)} (φ : ∀ i, G₁ i ≃g G₂ i) (y : ∀ i, V₂ i) (i : ι) :
    (piBoxProdCongrRight φ).symm y i = (φ i).symm (y i) :=
  rfl

/-- Splitting an indexed box product over `ι₁ ⊕ ι₂` as the binary box product `G₁ □ G₂`. -/
def piBoxProdSumIso {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (G₁ : ∀ i, SimpleGraph (V₁ i)) (G₂ : ∀ j, SimpleGraph (V₂ j)) :
    piBoxProd (V := Sum.elim V₁ V₂)
      (fun s ↦ match s with | Sum.inl i => G₁ i | Sum.inr j => G₂ j) ≃g
      piBoxProd G₁ □ piBoxProd G₂ where
  toEquiv := Equiv.sumPiEquivProdPi (Sum.elim V₁ V₂)
  map_rel_iff' {x y} := by
    simp only [Equiv.sumPiEquivProdPi, boxProd_adj, piBoxProd_adj]
    constructor
    · rintro (⟨⟨i, hadj, heq1⟩, heq2⟩ | ⟨⟨j, hadj, heq2⟩, heq1⟩)
      · refine ⟨Sum.inl i, hadj, fun s hs ↦ ?_⟩
        cases s with
        | inl i' => exact heq1 i' (fun h ↦ hs (congrArg Sum.inl h))
        | inr j' => exact congrFun heq2 j'
      · refine ⟨Sum.inr j, hadj, fun s hs ↦ ?_⟩
        cases s with
        | inl i' => exact congrFun heq1 i'
        | inr j' => exact heq2 j' (fun h ↦ hs (congrArg Sum.inr h))
    · rintro ⟨s, hadj, heq⟩
      cases s with
      | inl i =>
        left
        refine ⟨⟨i, hadj, fun i' hi' ↦ heq (Sum.inl i') (fun h ↦ hi' (Sum.inl.inj h))⟩, ?_⟩
        ext j
        exact heq (Sum.inr j) (by simp)
      | inr j =>
        right
        refine ⟨⟨j, hadj, fun j' hj' ↦ heq (Sum.inr j') (fun h ↦ hj' (Sum.inr.inj h))⟩, ?_⟩
        ext i
        exact heq (Sum.inl i) (by simp)

@[simp, grind =]
lemma piBoxProdSumIso_apply_fst {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (G₁ : ∀ i, SimpleGraph (V₁ i)) (G₂ : ∀ j, SimpleGraph (V₂ j))
    (x : ∀ s : ι₁ ⊕ ι₂, Sum.elim V₁ V₂ s) (i : ι₁) :
    (piBoxProdSumIso G₁ G₂ x).1 i = x (Sum.inl i) :=
  rfl

@[simp, grind =]
lemma piBoxProdSumIso_apply_snd {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (G₁ : ∀ i, SimpleGraph (V₁ i)) (G₂ : ∀ j, SimpleGraph (V₂ j))
    (x : ∀ s : ι₁ ⊕ ι₂, Sum.elim V₁ V₂ s) (j : ι₂) :
    (piBoxProdSumIso G₁ G₂ x).2 j = x (Sum.inr j) :=
  rfl

@[simp, grind =]
lemma piBoxProdSumIso_symm_apply_inl {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (G₁ : ∀ i, SimpleGraph (V₁ i)) (G₂ : ∀ j, SimpleGraph (V₂ j))
    (p : (∀ i, V₁ i) × (∀ j, V₂ j)) (i : ι₁) :
    (piBoxProdSumIso G₁ G₂).symm p (Sum.inl i) = p.1 i :=
  rfl

@[simp, grind =]
lemma piBoxProdSumIso_symm_apply_inr {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (G₁ : ∀ i, SimpleGraph (V₁ i)) (G₂ : ∀ j, SimpleGraph (V₂ j))
    (p : (∀ i, V₁ i) × (∀ j, V₂ j)) (j : ι₂) :
    (piBoxProdSumIso G₁ G₂).symm p (Sum.inr j) = p.2 j :=
  rfl

/-- Associating a partitioned Cartesian product `piBoxProd G` into a product of block subproducts
along an equivalence `e : (Σ j : κ, I j) ≃ ι`. -/
def piBoxProdSigmaIso {ι κ : Type*} {V : ι → Type*} {I : κ → Type*}
    (e : (Σ j : κ, I j) ≃ ι) (G : ∀ i, SimpleGraph (V i)) :
    piBoxProd G ≃g piBoxProd fun j : κ ↦ piBoxProd fun u : I j ↦ G (e ⟨j, u⟩) :=
  (piBoxProdCongrLeft e G).symm.trans
    { toEquiv :=
        { toFun := fun x j u ↦ x ⟨j, u⟩
          invFun := fun z p ↦ z p.1 p.2
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk, piBoxProd_adj]
        constructor
        · rintro ⟨j, ⟨u, hadj, hu_eq⟩, hj_eq⟩
          refine ⟨⟨j, u⟩, hadj, fun p hp ↦ ?_⟩
          rcases p with ⟨j', u'⟩
          by_cases hjj : j' = j
          · subst hjj
            have huu : u' ≠ u := fun h ↦ hp (by simp [h])
            exact hu_eq u' huu
          · exact congrFun (hj_eq j' hjj) u'
        · rintro ⟨⟨j, u⟩, hadj, hp_eq⟩
          refine ⟨j, ⟨u, hadj, fun u' hu' ↦ hp_eq ⟨j, u'⟩ (fun h ↦ hu' (by cases h; rfl))⟩,
            fun j' hj' ↦ ?_⟩
          ext u'
          exact hp_eq ⟨j', u'⟩ (fun h ↦ hj' (congrArg Sigma.fst h)) }

@[simp, grind =]
lemma piBoxProdSigmaIso_apply {ι κ : Type*} {V : ι → Type*} {I : κ → Type*}
    (e : (Σ j : κ, I j) ≃ ι) (G : ∀ i, SimpleGraph (V i))
    (x : ∀ i, V i) (j : κ) (u : I j) :
    piBoxProdSigmaIso e G x j u = x (e ⟨j, u⟩) :=
  rfl

@[simp, grind =]
lemma piBoxProdSigmaIso_symm_apply_apply {ι κ : Type*} {V : ι → Type*} {I : κ → Type*}
    (e : (Σ j : κ, I j) ≃ ι) (G : ∀ i, SimpleGraph (V i))
    (z : ∀ j : κ, ∀ u : I j, V (e ⟨j, u⟩)) (j : κ) (u : I j) :
    (piBoxProdSigmaIso e G).symm z (e ⟨j, u⟩) = z j u := by
  have h := congrFun (congrFun ((piBoxProdSigmaIso e G).apply_symm_apply z) j) u
  simpa only [piBoxProdSigmaIso_apply] using h

/-- A box product over a `Unique` index type is isomorphic to its single factor. -/
def piBoxProdUniqueIso {ι : Type*} [Unique ι] {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    piBoxProd G ≃g G default where
  toEquiv :=
    { toFun := fun x ↦ x default
      invFun := fun v i ↦ Unique.eq_default i ▸ v
      left_inv := fun x ↦ funext fun i ↦ by cases Unique.eq_default i; rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, piBoxProd_adj]
    constructor
    · intro hadj
      exact ⟨default, hadj, fun j hj ↦ False.elim (hj (Unique.eq_default j))⟩
    · rintro ⟨i, hadj, _⟩
      cases Unique.eq_default i
      exact hadj

@[simp, grind =]
lemma piBoxProdUniqueIso_apply {ι : Type*} [Unique ι] {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (x : ∀ i, V i) : piBoxProdUniqueIso G x = x default :=
  rfl

@[simp, grind =]
lemma piBoxProdUniqueIso_symm_apply_default {ι : Type*} [Unique ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (v : V default) :
    (piBoxProdUniqueIso G).symm v default = v :=
  rfl

/-- Inductive splitting `G^{\Box (n + 1)} \simeq_g G \Box G^{\Box n}` peeling off coordinate `0`. -/
def boxPowerSuccIso (n : ℕ) {V : Type*} (G : SimpleGraph V) :
    boxPower (n + 1) G ≃g G □ boxPower n G where
  toEquiv := (Fin.consEquiv fun _ ↦ V).symm
  map_rel_iff' {x y} := by
    simp only [boxProd_adj, boxPower_adj]
    constructor
    · rintro (⟨h0, htail⟩ | ⟨⟨i, hi, hne⟩, h0⟩)
      · refine ⟨0, h0, fun j hj ↦ ?_⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · exact (hj rfl).elim
        · exact congrFun htail k
      · refine ⟨i.succ, hi, fun j hj ↦ ?_⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · exact h0
        · exact hne k (fun h ↦ hj (congrArg Fin.succ h))
    · rintro ⟨i, hi, heq⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · left
        refine ⟨hi, funext fun k ↦ heq k.succ (Fin.succ_ne_zero k)⟩
      · right
        refine ⟨⟨k, hi, fun j hj ↦ heq j.succ (fun h ↦ hj (Fin.succ_injective _ h))⟩,
          heq 0 (Fin.succ_ne_zero k).symm⟩

@[simp, grind =]
lemma boxPowerSuccIso_apply (n : ℕ) {V : Type*} (G : SimpleGraph V) (x : Fin (n + 1) → V) :
    boxPowerSuccIso n G x = (x 0, Fin.tail x) :=
  rfl

@[simp, grind =]
lemma boxPowerSuccIso_symm_apply (n : ℕ) {V : Type*} (G : SimpleGraph V)
    (p : V × (Fin n → V)) :
    (boxPowerSuccIso n G).symm p = Fin.cons p.1 p.2 :=
  rfl

/-- Graph isomorphisms induce isomorphisms on `SimpleGraph.boxPower n`. -/
def boxPowerCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (n : ℕ) (e : G ≃g H) : boxPower n G ≃g boxPower n H :=
  piBoxProdCongrRight fun _ ↦ e

@[simp, grind =]
lemma boxPowerCongr_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (n : ℕ) (e : G ≃g H) (x : Fin n → V) (i : Fin n) :
    boxPowerCongr n e x i = e (x i) :=
  rfl

@[simp, grind =]
lemma boxPowerCongr_symm_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (n : ℕ) (e : G ≃g H) (y : Fin n → W) (i : Fin n) :
    (boxPowerCongr n e).symm y i = e.symm (y i) :=
  rfl

/-- Reindexing box powers along `Fin m × Fin n ≃ Fin (m * n)`:
`boxPower m (boxPower n G) ≃g boxPower (m * n) G`. -/
def boxPowerMulIso (m n : ℕ) {V : Type*} (G : SimpleGraph V) :
    boxPower m (boxPower n G) ≃g boxPower (m * n) G :=
  (piBoxProdSigmaIso
    ((Equiv.sigmaEquivProd (Fin m) (Fin n)).trans finProdFinEquiv)
    (fun _ : Fin (m * n) ↦ G)).symm

private lemma pathGraph_two_adj_iff {a b : Fin 2} : (pathGraph 2).Adj a b ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Canonical graph isomorphism identifying `pathGraph 2` ($K_2$) with `hypercubeGraph 1`
($Q_1$). -/
def pathGraphTwoIsoHypercubeOne : pathGraph 2 ≃g hypercubeGraph 1 where
  toEquiv :=
    { toFun := fun a _ ↦ decide (a = 1)
      invFun := fun f ↦ if f 0 then 1 else 0
      left_inv := fun a ↦ by fin_cases a <;> rfl
      right_inv := fun f ↦ by
        ext i
        rw [Fin.eq_zero i]
        cases h0 : f 0 <;> simp [h0] }
  map_rel_iff' {a b} := by
    rw [hypercubeGraph_adj, pathGraph_two_adj_iff]
    constructor
    · rintro ⟨i, hne, _⟩
      rw [Fin.eq_zero i] at hne
      fin_cases a <;> fin_cases b <;> simp_all
    · intro hab
      refine ⟨0, ?_, fun j hj ↦ (hj (Fin.eq_zero j)).elim⟩
      fin_cases a <;> fin_cases b <;> simp_all

/-- Canonical graph isomorphism `(pathGraph 2)^{\Box n} \simeq_g Q_n`. -/
def boxPowerPathGraphTwoIsoHypercubeGraph (n : ℕ) :
    boxPower n (pathGraph 2) ≃g hypercubeGraph n where
  toEquiv :=
    { toFun := fun x i ↦ decide (x i = 1)
      invFun := fun x i ↦ if x i then 1 else 0
      left_inv := fun x ↦ funext fun i ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (x i).isLt with h0 | h1
        · have hx : x i = 0 := Fin.ext (Nat.lt_one_iff.mp h0)
          simp [hx]
        · have hx : x i = 1 := Fin.ext h1
          simp [hx]
      right_inv := fun x ↦ funext fun i ↦ by cases hx : x i <;> simp [hx] }
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, hypercubeGraph_adj, boxPower_adj, pathGraph_two_adj_iff]
    refine exists_congr fun i ↦ and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
    · generalize hx : x i = a
      generalize hy : y i = b
      fin_cases a <;> fin_cases b <;> simp
    · generalize hx : x j = a
      generalize hy : y j = b
      fin_cases a <;> fin_cases b <;> simp

/-- Canonical graph isomorphism `cycleGraph 4 \simeq_g hypercubeGraph 2` ($C_4 \simeq_g Q_2$). -/
def cycleGraphFourIsoHypercubeTwo : cycleGraph 4 ≃g hypercubeGraph 2 where
  toEquiv :=
    { toFun := fun v ↦
        if v = 0 then fun _ ↦ false
        else if v = 1 then ![true, false]
        else if v = 2 then fun _ ↦ true
        else ![false, true]
      invFun := fun f ↦
        match f 0, f 1 with
        | false, false => 0
        | true, false => 1
        | true, true => 2
        | false, true => 3
      left_inv := fun v ↦ by fin_cases v <;> decide
      right_inv := fun f ↦ by
        ext i
        have h0 : f 0 = false ∨ f 0 = true := Bool.dichotomy (f 0)
        have h1 : f 1 = false ∨ f 1 = true := Bool.dichotomy (f 1)
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
          fin_cases i <;> simp [h0, h1] }
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

end BoxProductIsos

section BipartiteAndMatching

/-- Tensor product of bipartition characters on `G □ H`. -/
theorem IsBipartiteChar.boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {ρ₁ : V → ℤ} {ρ₂ : W → ℤ} (h₁ : G.IsBipartiteChar ρ₁) (h₂ : H.IsBipartiteChar ρ₂) :
    (G □ H).IsBipartiteChar fun p ↦ ρ₁ p.1 * ρ₂ p.2 := by
  refine ⟨fun ⟨u, v⟩ ↦ ?_, fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hadj ↦ ?_⟩
  · rcases h₁.1 u with hu | hu <;> rcases h₂.1 v with hv | hv <;> simp [hu, hv]
  · rcases boxProd_adj.mp hadj with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · dsimp only at hu hv ⊢
      rw [h₁.2 hu, hv]
      ring
    · dsimp only at hu hv ⊢
      rw [h₂.2 hv, hu]
      ring

/-- Product of bipartition characters on `piBoxProd G`. -/
theorem IsBipartiteChar.piBoxProd {ι : Type*} [Fintype ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {ρ : ∀ i, V i → ℤ} (hρ : ∀ i, (G i).IsBipartiteChar (ρ i)) :
    (piBoxProd G).IsBipartiteChar fun x ↦ ∏ i : ι, ρ i (x i) := by
  classical
  refine ⟨fun x ↦ ?_, fun x y hadj ↦ ?_⟩
  · have hmem : ∀ s : Finset ι, (∏ i ∈ s, ρ i (x i)) = 1 ∨ (∏ i ∈ s, ρ i (x i)) = -1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => left; simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        rcases (hρ i).1 (x i) with hi' | hi' <;> rcases ih with ih' | ih' <;>
          simp [hi', ih']
    exact hmem Finset.univ
  · obtain ⟨i₀, hadj₀, heq⟩ := piBoxProd_adj.mp hadj
    dsimp only
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ρ i (x i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ ρ i (y i)) (Finset.mem_univ i₀)]
    have hrest :
        ∏ i ∈ Finset.univ.erase i₀, ρ i (x i) = ∏ i ∈ Finset.univ.erase i₀, ρ i (y i) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [heq j (Finset.mem_erase.mp hj).1]
    rw [hrest, (hρ i₀).2 hadj₀]
    ring

/-- The binary box product of bipartite graphs is bipartite. -/
theorem IsBipartite.boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsBipartite) (hH : H.IsBipartite) : (G □ H).IsBipartite := by
  obtain ⟨ρ₁, hρ₁⟩ := isBipartite_iff_exists_isBipartiteChar.mp hG
  obtain ⟨ρ₂, hρ₂⟩ := isBipartite_iff_exists_isBipartiteChar.mp hH
  exact (hρ₁.boxProd hρ₂).isBipartite

/-- A finite Cartesian box product of bipartite graphs is bipartite. -/
theorem IsBipartite.piBoxProd {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).IsBipartite) : (piBoxProd G).IsBipartite := by
  have _ := Fintype.ofFinite ι
  choose ρ hρ using fun i ↦ isBipartite_iff_exists_isBipartiteChar.mp (hG i)
  exact (IsBipartiteChar.piBoxProd hρ).isBipartite

/-- The unique matching partner of a vertex `v` under a perfect matching `M`. -/
noncomputable def Subgraph.IsPerfectMatching.mate {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) : V :=
  (isPerfectMatching_iff.mp hM v).choose

/-- Each vertex is adjacent in `M` to its `mate`. -/
lemma Subgraph.IsPerfectMatching.mate_mem_adj {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) : M.Adj v (hM.mate v) :=
  (isPerfectMatching_iff.mp hM v).choose_spec.1

/-- Each vertex is adjacent in `G` to its `mate`. -/
lemma Subgraph.IsPerfectMatching.adj_mate {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) : G.Adj v (hM.mate v) :=
  M.adj_sub (hM.mate_mem_adj v)

/-- The `mate` map of a perfect matching is an involution. -/
@[simp]
lemma Subgraph.IsPerfectMatching.mate_mate {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) : hM.mate (hM.mate v) = v := by
  have h1 : M.Adj (hM.mate v) v := (hM.mate_mem_adj v).symm
  exact ((isPerfectMatching_iff.mp hM (hM.mate v)).choose_spec.2 v h1).symm

/-- `hM.mate` is an involutive function. -/
lemma Subgraph.IsPerfectMatching.mate_involutive {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) : Function.Involutive hM.mate :=
  hM.mate_mate

/-- No vertex equals its matching partner. -/
lemma Subgraph.IsPerfectMatching.mate_ne {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) : hM.mate v ≠ v :=
  (hM.adj_mate v).ne'

/-- `Equiv` induced by the involution `hM.mate`. -/
noncomputable def Subgraph.IsPerfectMatching.mateEquiv {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) : V ≃ V :=
  hM.mate_involutive.toPerm hM.mate

@[simp]
lemma Subgraph.IsPerfectMatching.mateEquiv_apply {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) : hM.mateEquiv v = hM.mate v :=
  rfl

/-- Any bipartition character of a finite graph with a perfect matching has sum zero (balanced). -/
theorem IsBipartiteChar.sum_eq_zero_of_isPerfectMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ρ : V → ℤ} (hρ : G.IsBipartiteChar ρ) {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : ∑ v : V, ρ v = 0 := by
  have hswap : ∑ v : V, ρ v = ∑ v : V, ρ (hM.mate v) :=
    (Equiv.sum_comp hM.mateEquiv ρ).symm
  have hneg : ∑ v : V, ρ (hM.mate v) = -∑ v : V, ρ v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact (hρ.2 (hM.adj_mate v).symm)
  omega

/-- A bipartite graph with a perfect matching cannot be unbalanced. -/
theorem IsBipartite.not_isUnbalancedBipartite_of_isPerfectMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    ¬ G.IsUnbalancedBipartite := by
  rintro ⟨ρ, hρ, hpos⟩
  have hzero := hρ.sum_eq_zero_of_isPerfectMatching hM
  omega

/-- Every independent set in a finite graph with a perfect matching has size at most `|V| / 2`. -/
theorem IsIndepSet.card_mul_two_le_of_isPerfectMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) : 2 * S.card ≤ Fintype.card V := by
  classical
  have hdisj : Disjoint S (S.image hM.mate) := by
    rw [Finset.disjoint_left]
    intro x hxS hxIm
    obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.mp hxIm
    have hadj : G.Adj y x := hyx ▸ hM.adj_mate y
    exact hS hyS hxS hadj.ne hadj
  have him : (S.image hM.mate).card = S.card :=
    Finset.card_image_of_injective S hM.mate_involutive.injective
  have hsub : (S ∪ S.image hM.mate).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, him] at hsub
  omega

/-- A finite bipartite graph with a perfect matching has `2 * G.indepNum = Fintype.card V`. -/
theorem IsBipartite.card_eq_two_mul_indepNum_of_isPerfectMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    2 * G.indepNum = Fintype.card V := by
  classical
  obtain ⟨ρ, hρ⟩ := isBipartite_iff_exists_isBipartiteChar.mp hG
  let P : Finset V := Finset.univ.filter fun v ↦ ρ v = 1
  let N : Finset V := Finset.univ.filter fun v ↦ ρ v = -1
  have hsum := hρ.sum_eq_zero_of_isPerfectMatching hM
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro v hvP hvN
    have h1 := (Finset.mem_filter.mp hvP).2
    have h2 := (Finset.mem_filter.mp hvN).2
    omega
  have huniv : P ∪ N = Finset.univ := by
    ext v
    simpa [P, N] using hρ.1 v
  have hcard_sum : P.card + N.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hsum_split : (P.card : ℤ) - (N.card : ℤ) = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
      (fun v ↦ ρ v = 1) (f := ρ)
    have hF_eq : Finset.univ.filter (fun v ↦ ¬ ρ v = 1) = N := by
      ext v
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hρ.1 v with h | h <;> simp [h]
    have hP_sum : ∑ v ∈ P, ρ v = (P.card : ℤ) := by
      calc
        ∑ v ∈ P, ρ v = ∑ _v ∈ P, (1 : ℤ) :=
          Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = (P.card : ℤ) := by simp
    have hN_sum : ∑ v ∈ N, ρ v = -(N.card : ℤ) := by
      calc
        ∑ v ∈ N, ρ v = ∑ _v ∈ N, (-1 : ℤ) :=
          Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = -(N.card : ℤ) := by simp
    change ∑ v ∈ P, ρ v + ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ ρ v = 1), ρ v = ∑ v : V, ρ v
      at hsplit
    rw [hF_eq, hP_sum, hN_sum, hsum] at hsplit
    omega
  have hP_indep : G.IsIndepSet (P : Set V) := by
    intro u hu v hv _ hadj
    have hcu : ρ u = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hcv : ρ v = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    have hs := hρ.2 hadj
    omega
  have hge : P.card ≤ G.indepNum := hP_indep.card_le_indepNum
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hle : 2 * G.indepNum ≤ Fintype.card V :=
    hI.card_eq ▸ hI.isIndepSet.card_mul_two_le_of_isPerfectMatching hM
  omega

/-- A finite bipartite graph with a perfect matching satisfies `G.indepNum = Fintype.card V / 2`. -/
theorem IsBipartite.indepNum_eq_div_two_of_isPerfectMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    G.indepNum = Fintype.card V / 2 := by
  have h := hG.card_eq_two_mul_indepNum_of_isPerfectMatching hM
  omega

/-- Replicating a perfect matching of `G` across `W` gives a perfect matching of `G □ H`. -/
theorem Subgraph.IsPerfectMatching.exists_boxProd_left {V W : Type*} {G : SimpleGraph V}
    (H : SimpleGraph W) {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    ∃ N : (G □ H).Subgraph, N.IsPerfectMatching := by
  let N : (G □ H).Subgraph :=
    { verts := Set.univ
      Adj := fun p q ↦ M.Adj p.1 q.1 ∧ p.2 = q.2
      adj_sub := fun ⟨hadj, heq⟩ ↦ boxProd_adj.mpr (Or.inl ⟨M.adj_sub hadj, heq⟩)
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ ⟨hadj, heq⟩ ↦ ⟨hadj.symm, heq.symm⟩⟩ }
  refine ⟨N, isPerfectMatching_iff.mpr fun ⟨u, w⟩ ↦ ?_⟩
  obtain ⟨v, hv, huniq⟩ := isPerfectMatching_iff.mp hM u
  refine ⟨(v, w), ⟨hv, rfl⟩, fun ⟨v', w'⟩ ⟨hv', hw'⟩ ↦ ?_⟩
  ext
  · exact huniq v' hv'
  · exact hw'.symm

/-- Replicating a perfect matching of a factor `G i₀` across all other coordinates yields a
perfect matching of `piBoxProd G`. -/
theorem Subgraph.IsPerfectMatching.exists_piBoxProd {ι : Type*}
    {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)} (i₀ : ι) {M : (G i₀).Subgraph}
    (hM : M.IsPerfectMatching) : ∃ N : (piBoxProd G).Subgraph, N.IsPerfectMatching := by
  classical
  let N : (piBoxProd G).Subgraph :=
    { verts := Set.univ
      Adj := fun x y ↦ M.Adj (x i₀) (y i₀) ∧ ∀ j, j ≠ i₀ → x j = y j
      adj_sub := fun ⟨hadj, heq⟩ ↦ piBoxProd_adj.mpr ⟨i₀, M.adj_sub hadj, heq⟩
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ ⟨hadj, heq⟩ ↦ ⟨hadj.symm, fun j hj ↦ (heq j hj).symm⟩⟩ }
  refine ⟨N, isPerfectMatching_iff.mpr fun x ↦ ?_⟩
  obtain ⟨v, hv, huniq⟩ := isPerfectMatching_iff.mp hM (x i₀)
  refine ⟨Function.update x i₀ v, ⟨by simpa using hv, fun j hj ↦ by simp [hj]⟩,
    fun y ⟨hy₀, hyeq⟩ ↦ ?_⟩
  ext j
  by_cases hj : j = i₀
  · subst hj
    simpa using huniq (y j) hy₀
  · simp [hj, (hyeq j hj).symm]

end BipartiteAndMatching

section TwoSidedImbalance

/-- Two-sided imbalance upper bound on $t$-sensitivity: whenever $2\,\alpha(G) = |V(G)|$ and
$1 \le t$ with $\iota_D(G) \ge 2t$, we have $f_t(G) \le D$. -/
theorem excessSensitivity_le_of_twoSidedImbalance {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hα : 2 * G.indepNum = Fintype.card V) {D t : ℕ}
    (ht : 1 ≤ t) (hι : 2 * t ≤ G.twoSidedImbalance D) :
    G.excessSensitivity t ≤ D := by
  classical
  let dec0 : DecidableRel G.Adj := Classical.decRel G.Adj
  have hpos : 0 < G.twoSidedImbalance D := by omega
  let S := {k : ℕ | ∃ A B : Finset V, Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
    @induceMaxDegree V G dec0 A ≤ D ∧ @induceMaxDegree V G dec0 B ≤ D ∧
    (B.card : ℤ) + (k : ℤ) = (A.card : ℤ)}
  have hne : S.Nonempty := by
    by_contra hem
    have h0 : G.twoSidedImbalance D = 0 := by
      rw [twoSidedImbalance_def]
      change sSup S = 0
      rw [Set.not_nonempty_iff_eq_empty.mp hem, sSup_empty]
      rfl
    omega
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card V, fun k ⟨A, B, hdisj, hcover, _, _, hdiff⟩ ↦ ?_⟩
    have huniv : A ∪ B = Finset.univ := by ext v; simpa using hcover v
    have hsum : A.card + B.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
    omega
  obtain ⟨A, B, hdisj, hcover, hAdeg, _, hdiff⟩ := Nat.sSup_mem hne hbdd
  have huniv : A ∪ B = Finset.univ := by ext v; simpa using hcover v
  have hsum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hdiff' : (B.card : ℤ) + (G.twoSidedImbalance D : ℤ) = (A.card : ℤ) := by
    rw [twoSidedImbalance_def]
    exact hdiff
  have hAcard : G.indepNum + t ≤ A.card := by omega
  have hle := @excessSensitivity_le_of_card_ge V G dec0 t A hAcard
  exact hle.trans hAdeg

end TwoSidedImbalance

end SimpleGraph
