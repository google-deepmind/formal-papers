/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphPebbling.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Combinatorics.GraphPebbling.WeightBound
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Classical Worst-Case Graph Pebbling Numbers and Reachability Barriers

This module develops classical worst-case demand $T$-pebbling and unit-demand pebbling numbers
$\pi_T(G), \pi(G) \in \mathbb{N} \cup \{\infty\}$ on finite simple graphs, together with general
neighborhood-barrier and bounded-stack perturbation theorems for target reachability on arbitrary
(possibly infinite) simple graphs:

1. **Sub-distribution extraction and universal pebbling predicates**: extraction of a
   sub-distribution `D₀ ≤ D` of any prescribed size `t ≤ pebblingSize D`
   (`SimpleGraph.exists_le_pebblingSize_eq`), universal `T`-pebbling and unit-demand pebbling
   predicates `SimpleGraph.IsDemandPebblingUniversal` and `SimpleGraph.IsPebblingUniversal`,
   equivalence between exact-size (`|D| = t`) and threshold (`t ≤ |D|`) formulations, upward size
   monotonicity, downward demand monotonicity, supergraph monotonicity, and graph isomorphism
   invariance.
2. **Classical worst-case pebbling numbers in `ℕ∞` and blocking characterization**:
   `SimpleGraph.demandPebblingNumber` ($\pi_T(G)$) and `SimpleGraph.pebblingNumber` ($\pi(G) =
   \pi_1(G)$), Galois connection lemmas (`demandPebblingNumber_le_coe_iff`,
   `pebblingNumber_le_coe_iff`), blocking predicates `SimpleGraph.IsDemandPebblingBlocking` and
   `SimpleGraph.IsPebblingBlocking`, and the blocking-supremum formulas
   `SimpleGraph.demandPebblingNumber_eq_sSup_blocking_add_one` and
   `SimpleGraph.pebblingNumber_eq_sSup_blocking_add_one`.
3. **Monotonicity, bounds, Pigeonhole connectivity characterization, and exact benchmarks**:
   zero-demand and empty-graph evaluations, monotonicity, comparisons
   `o_T(G) ≤ π_T(G)`, `|V| ≤ π(G)`, and `2 ^ G.dist u v ≤ π(G)` for reachable pairs, the Pigeonhole
   upper bound `SimpleGraph.pebblingNumber_le_of_preconnected`, the finiteness equivalences
   `SimpleGraph.pebblingNumber_lt_top_iff`, `SimpleGraph.pebblingNumber_lt_top_iff_connected`, and
   `SimpleGraph.pebblingNumber_eq_top_iff_not_connected`, and exact evaluations
   `π(K_V) = |V|` (`SimpleGraph.pebblingNumber_top`) and `π(⊥) = ⊤` on nontrivial vertex types
   (`SimpleGraph.pebblingNumber_bot_of_nontrivial`).
4. **Reachability barriers and bounded-stack perturbations**: the single-step vertex-increment bound
   `SimpleGraph.PebblingStep.apply_le_add_one`, the neighborhood-barrier theorem
   `SimpleGraph.not_pebblingReachable_add_of_forall_adj`, and the demand-`2` bounded single-stack
   perturbation theorems `SimpleGraph.not_canReachTarget_two_add_pebblingSingleStack_one` and
   `SimpleGraph.not_canReachTarget_two_add_pebblingSingleStack_two` on arbitrary `SimpleGraph V`
   (without `[Fintype V]`).

## Main declarations

- `SimpleGraph.exists_le_pebblingSize_eq`
- `SimpleGraph.IsDemandPebblingUniversal`, `SimpleGraph.IsPebblingUniversal`,
  `SimpleGraph.isDemandPebblingUniversal_iff_forall_le`,
  `SimpleGraph.isPebblingUniversal_iff_forall_le`
- `SimpleGraph.demandPebblingNumber`, `SimpleGraph.pebblingNumber`,
  `SimpleGraph.demandPebblingNumber_le_coe_iff`, `SimpleGraph.pebblingNumber_le_coe_iff`,
  `SimpleGraph.lt_demandPebblingNumber_iff`, `SimpleGraph.lt_pebblingNumber_iff`,
  `SimpleGraph.demandPebblingNumber_eq_top_iff`, `SimpleGraph.pebblingNumber_eq_top_iff`
- `SimpleGraph.IsDemandPebblingBlocking`, `SimpleGraph.IsPebblingBlocking`,
  `SimpleGraph.demandPebblingNumber_eq_sSup_blocking_add_one`,
  `SimpleGraph.pebblingNumber_eq_sSup_blocking_add_one`
- `SimpleGraph.optimalDemandPebblingNumber_le_demandPebblingNumber`,
  `SimpleGraph.optimalPebblingNumber_le_pebblingNumber`,
  `SimpleGraph.card_le_pebblingNumber`, `SimpleGraph.two_pow_dist_le_pebblingNumber`
- `SimpleGraph.pebblingNumber_le_of_preconnected`, `SimpleGraph.pebblingNumber_lt_top_iff`,
  `SimpleGraph.pebblingNumber_lt_top_iff_connected`,
  `SimpleGraph.pebblingNumber_eq_top_iff_not_connected`,
  `SimpleGraph.pebblingNumber_top`, `SimpleGraph.pebblingNumber_bot_of_nontrivial`
- `SimpleGraph.PebblingStep.apply_le_add_one`,
  `SimpleGraph.not_pebblingReachable_add_of_forall_adj`,
  `SimpleGraph.not_canReachTarget_two_add_pebblingSingleStack_one`,
  `SimpleGraph.not_canReachTarget_two_add_pebblingSingleStack_two`

## References

* Harmony Morris, *On the singular pebbling number of a graph*, arXiv:2307.08113 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Sub-Distribution Extraction and Universal Pebbling Predicates -/

section SubDistributionAndUniversal

/-- Every distribution `D : V → ℕ` on a finite vertex set `V` admits a pointwise sub-distribution
`D₀ ≤ D` of any prescribed pebble size `t ≤ pebblingSize D`. -/
theorem exists_le_pebblingSize_eq {V : Type*} [Fintype V] {D : V → ℕ} {t : ℕ}
    (ht : t ≤ pebblingSize D) : ∃ D₀ : V → ℕ, D₀ ≤ D ∧ pebblingSize D₀ = t := by
  classical
  suffices ∀ k : ℕ, ∀ D : V → ℕ, pebblingSize D - t = k → t ≤ pebblingSize D →
      ∃ D₀ : V → ℕ, D₀ ≤ D ∧ pebblingSize D₀ = t from
    this (pebblingSize D - t) D rfl ht
  intro k
  induction k with
  | zero =>
    intro D hk ht
    exact ⟨D, le_rfl, by omega⟩
  | succ k ih =>
    intro D hk ht
    have hpos : 0 < pebblingSize D := by omega
    obtain ⟨u₀, hu₀⟩ := pebblingSize_pos_iff.mp hpos
    let D₁ : V → ℕ := Function.update D u₀ (D u₀ - 1)
    have hD₁_le : D₁ ≤ D := fun w ↦ by
      obtain rfl | hne := eq_or_ne w u₀
      · simp only [D₁, Function.update_self]; omega
      · simp [D₁, Function.update_of_ne hne]
    have hD₁_size : pebblingSize D₁ + 1 = pebblingSize D := by
      have hsplit : ∀ f : V → ℕ, pebblingSize f = f u₀ + ∑ w ∈ Finset.univ.erase u₀, f w :=
        fun f ↦ by rw [pebblingSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
      have hrest : ∑ w ∈ Finset.univ.erase u₀, D₁ w = ∑ w ∈ Finset.univ.erase u₀, D w :=
        Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
      rw [hsplit D₁, hsplit D, hrest]
      simp only [D₁, Function.update_self]
      omega
    obtain ⟨D₀, hD₀_le, hD₀_sz⟩ := ih D₁ (by omega) (by omega)
    exact ⟨D₀, hD₀_le.trans hD₁_le, hD₀_sz⟩

/-- Universal `T`-pebbling predicate at size `t` on a finite graph `G`: every distribution `D` of
exact pebble count `pebblingSize D = t` reaches at least `T` pebbles on every target `v : V`. -/
def IsDemandPebblingUniversal {V : Type*} (G : SimpleGraph V) [Fintype V] (T t : ℕ) : Prop :=
  ∀ D : V → ℕ, pebblingSize D = t → ∀ v : V, G.CanReachTarget D v T

lemma isDemandPebblingUniversal_def {V : Type*} (G : SimpleGraph V) [Fintype V] (T t : ℕ) :
    G.IsDemandPebblingUniversal T t =
      (∀ D : V → ℕ, pebblingSize D = t → ∀ v : V, G.CanReachTarget D v T) := rfl

@[simp, grind =]
lemma isDemandPebblingUniversal_iff {V : Type*} {G : SimpleGraph V} [Fintype V] {T t : ℕ} :
    G.IsDemandPebblingUniversal T t ↔
      ∀ D : V → ℕ, pebblingSize D = t → ∀ v : V, G.CanReachTarget D v T := Iff.rfl

/-- Universal unit-demand (`T = 1`) pebbling predicate at size `t` on a finite graph `G`. -/
def IsPebblingUniversal {V : Type*} (G : SimpleGraph V) [Fintype V] (t : ℕ) : Prop :=
  G.IsDemandPebblingUniversal 1 t

lemma isPebblingUniversal_def {V : Type*} (G : SimpleGraph V) [Fintype V] (t : ℕ) :
    G.IsPebblingUniversal t = G.IsDemandPebblingUniversal 1 t := rfl

@[simp, grind =]
lemma isPebblingUniversal_iff {V : Type*} {G : SimpleGraph V} [Fintype V] {t : ℕ} :
    G.IsPebblingUniversal t ↔ G.IsDemandPebblingUniversal 1 t := Iff.rfl

/-- Explicit quantifier expansion of `SimpleGraph.IsPebblingUniversal` in terms of
`SimpleGraph.PebblingReachable`. -/
theorem isPebblingUniversal_iff_forall {V : Type*} {G : SimpleGraph V} [Fintype V] {t : ℕ} :
    G.IsPebblingUniversal t ↔
      ∀ D : V → ℕ, pebblingSize D = t → ∀ v : V, G.PebblingReachable D v := Iff.rfl

/-- `G.IsDemandPebblingUniversal T t` holds iff every distribution of size *at least* `t` reaches
`T` pebbles on every target `v : V`. -/
theorem isDemandPebblingUniversal_iff_forall_le {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T t : ℕ} :
    G.IsDemandPebblingUniversal T t ↔
      ∀ D : V → ℕ, t ≤ pebblingSize D → ∀ v : V, G.CanReachTarget D v T := by
  refine ⟨fun h D ht v ↦ ?_, fun h D hEq v ↦ h D hEq.symm.le v⟩
  obtain ⟨D₀, hle, hsz⟩ := exists_le_pebblingSize_eq ht
  exact (h D₀ hsz v).mono_dist hle

/-- `G.IsPebblingUniversal t` holds iff every distribution of size *at least* `t` `1`-reaches every
target `v : V`. -/
theorem isPebblingUniversal_iff_forall_le {V : Type*} {G : SimpleGraph V} [Fintype V] {t : ℕ} :
    G.IsPebblingUniversal t ↔
      ∀ D : V → ℕ, t ≤ pebblingSize D → ∀ v : V, G.PebblingReachable D v := by
  rw [isPebblingUniversal_iff, isDemandPebblingUniversal_iff_forall_le]
  rfl

/-- Upward monotonicity of `SimpleGraph.IsDemandPebblingUniversal` in the pebble size `t`. -/
theorem IsDemandPebblingUniversal.mono_size {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T t₁ t₂ : ℕ} (h : G.IsDemandPebblingUniversal T t₁) (hle : t₁ ≤ t₂) :
    G.IsDemandPebblingUniversal T t₂ :=
  isDemandPebblingUniversal_iff_forall_le.mpr fun D ht₂ v ↦
    isDemandPebblingUniversal_iff_forall_le.mp h D (hle.trans ht₂) v

/-- Upward monotonicity of `SimpleGraph.IsPebblingUniversal` in the pebble size `t`. -/
theorem IsPebblingUniversal.mono_size {V : Type*} {G : SimpleGraph V} [Fintype V]
    {t₁ t₂ : ℕ} (h : G.IsPebblingUniversal t₁) (hle : t₁ ≤ t₂) :
    G.IsPebblingUniversal t₂ :=
  IsDemandPebblingUniversal.mono_size h hle

/-- Downward monotonicity of `SimpleGraph.IsDemandPebblingUniversal` in the target demand `T`. -/
theorem IsDemandPebblingUniversal.mono_demand {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T₁ T₂ t : ℕ} (h : G.IsDemandPebblingUniversal T₂ t) (hle : T₁ ≤ T₂) :
    G.IsDemandPebblingUniversal T₁ t :=
  fun D hsz v ↦ (h D hsz v).mono_demand hle

/-- Supergraph monotonicity of `SimpleGraph.IsDemandPebblingUniversal`. -/
theorem IsDemandPebblingUniversal.mono_graph {V : Type*} {G G' : SimpleGraph V} [Fintype V]
    (hle : G ≤ G') {T t : ℕ} (h : G.IsDemandPebblingUniversal T t) :
    G'.IsDemandPebblingUniversal T t :=
  fun D hsz v ↦ (h D hsz v).mono_graph hle

/-- Supergraph monotonicity of `SimpleGraph.IsPebblingUniversal`. -/
theorem IsPebblingUniversal.mono_graph {V : Type*} {G G' : SimpleGraph V} [Fintype V]
    (hle : G ≤ G') {t : ℕ} (h : G.IsPebblingUniversal t) :
    G'.IsPebblingUniversal t :=
  IsDemandPebblingUniversal.mono_graph hle h

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsDemandPebblingUniversal`. -/
theorem Iso.isDemandPebblingUniversal_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {T t : ℕ} :
    G.IsDemandPebblingUniversal T t ↔ G'.IsDemandPebblingUniversal T t := by
  constructor
  · intro h E hE w
    have hcomp : ((E ∘ e) ∘ e.symm) = E := by ext x; simp
    have hsz : pebblingSize (E ∘ e) = t := (pebblingSize_comp_equiv e.toEquiv E).trans hE
    have hreach := (e.canReachTarget_iff (D := E ∘ e) (v := e.symm w) (T := T)).mpr
      (h (E ∘ e) hsz (e.symm w))
    simpa [hcomp, e.apply_symm_apply w] using hreach
  · intro h D hD v
    have hsz : pebblingSize (D ∘ e.symm) = t :=
      (pebblingSize_comp_equiv e.toEquiv.symm D).trans hD
    exact (e.canReachTarget_iff).mp (h (D ∘ e.symm) hsz (e v))

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsPebblingUniversal`. -/
theorem Iso.isPebblingUniversal_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {t : ℕ} :
    G.IsPebblingUniversal t ↔ G'.IsPebblingUniversal t :=
  e.isDemandPebblingUniversal_iff (T := 1)

end SubDistributionAndUniversal

/-! ### 2. Classical Worst-Case Pebbling Numbers in `ℕ∞` and Blocking Characterization -/

section PebblingNumberAndBlocking

/-- Classical worst-case `T`-demand pebbling number $\pi_T(G) \in \mathbb{N} \cup \{\infty\}$ of a
finite simple graph `G`, defined as the infimum in `ℕ∞` of all universal `T`-pebbling thresholds
`t : ℕ` (evaluating to `⊤` when no finite threshold exists). -/
noncomputable def demandPebblingNumber {V : Type*} (G : SimpleGraph V) [Fintype V] (T : ℕ) : ℕ∞ :=
  sInf ((Nat.cast '' {t : ℕ | G.IsDemandPebblingUniversal T t}) : Set ℕ∞)

lemma demandPebblingNumber_def {V : Type*} (G : SimpleGraph V) [Fintype V] (T : ℕ) :
    G.demandPebblingNumber T =
      sInf ((Nat.cast '' {t : ℕ | G.IsDemandPebblingUniversal T t}) : Set ℕ∞) := rfl

/-- Classical worst-case unit-demand pebbling number $\pi(G) = \pi_1(G) \in \mathbb{N} \cup
\{\infty\}$ of a finite simple graph `G`. -/
noncomputable def pebblingNumber {V : Type*} (G : SimpleGraph V) [Fintype V] : ℕ∞ :=
  G.demandPebblingNumber 1

lemma pebblingNumber_def {V : Type*} (G : SimpleGraph V) [Fintype V] :
    G.pebblingNumber = G.demandPebblingNumber 1 := rfl

/-- Galois connection for `SimpleGraph.demandPebblingNumber`: `G.demandPebblingNumber T ≤ (t : ℕ∞)`
holds iff `G.IsDemandPebblingUniversal T t`. -/
@[simp, grind =]
theorem demandPebblingNumber_le_coe_iff {V : Type*} {G : SimpleGraph V} [Fintype V] {T t : ℕ} :
    G.demandPebblingNumber T ≤ (t : ℕ∞) ↔ G.IsDemandPebblingUniversal T t := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le ⟨t, h, rfl⟩⟩
  by_contra hnot
  have hlt : G.demandPebblingNumber T < (t + 1 : ℕ) :=
    lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self t))
  obtain ⟨x, ⟨s, hs, rfl⟩, hxs⟩ := sInf_lt_iff.mp hlt
  have hst : s ≤ t := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hxs)
  exact hnot (hs.mono_size hst)

/-- Galois connection for `SimpleGraph.pebblingNumber`: `G.pebblingNumber ≤ (t : ℕ∞)` holds iff
`G.IsPebblingUniversal t`. -/
@[simp, grind =]
theorem pebblingNumber_le_coe_iff {V : Type*} {G : SimpleGraph V} [Fintype V] {t : ℕ} :
    G.pebblingNumber ≤ (t : ℕ∞) ↔ G.IsPebblingUniversal t := by
  rw [pebblingNumber_def, demandPebblingNumber_le_coe_iff, isPebblingUniversal_iff]

/-- Strict lower-bound characterization of `SimpleGraph.demandPebblingNumber`: `(t : ℕ∞) <
G.demandPebblingNumber T` iff `¬ G.IsDemandPebblingUniversal T t`, i.e. some distribution of size
`t` fails to `T`-reach some vertex. -/
theorem lt_demandPebblingNumber_iff {V : Type*} {G : SimpleGraph V} [Fintype V] {T t : ℕ} :
    (t : ℕ∞) < G.demandPebblingNumber T ↔
      ∃ D : V → ℕ, pebblingSize D = t ∧ ∃ v : V, ¬ G.CanReachTarget D v T := by
  rw [← not_le, demandPebblingNumber_le_coe_iff, isDemandPebblingUniversal_iff]
  push Not
  rfl

/-- Strict lower-bound characterization of `SimpleGraph.pebblingNumber`: `(t : ℕ∞) <
G.pebblingNumber` iff some distribution of size `t` fails to `1`-reach some vertex. -/
theorem lt_pebblingNumber_iff {V : Type*} {G : SimpleGraph V} [Fintype V] {t : ℕ} :
    (t : ℕ∞) < G.pebblingNumber ↔
      ∃ D : V → ℕ, pebblingSize D = t ∧ ∃ v : V, ¬ G.PebblingReachable D v := by
  rw [pebblingNumber_def, lt_demandPebblingNumber_iff]
  rfl

/-- `G.demandPebblingNumber T = ⊤` iff no finite size `t : ℕ` satisfies
`G.IsDemandPebblingUniversal T t`. -/
theorem demandPebblingNumber_eq_top_iff {V : Type*} {G : SimpleGraph V} [Fintype V] {T : ℕ} :
    G.demandPebblingNumber T = ⊤ ↔ ∀ t : ℕ, ¬ G.IsDemandPebblingUniversal T t := by
  rw [demandPebblingNumber_def, sInf_eq_top]
  constructor
  · intro h t ht
    exact ENat.natCast_ne_top t (h (t : ℕ∞) ⟨t, ht, rfl⟩)
  · rintro h _ ⟨t, ht, rfl⟩
    exact absurd ht (h t)

/-- `G.pebblingNumber = ⊤` iff no finite size `t : ℕ` satisfies `G.IsPebblingUniversal t`. -/
theorem pebblingNumber_eq_top_iff {V : Type*} {G : SimpleGraph V} [Fintype V] :
    G.pebblingNumber = ⊤ ↔ ∀ t : ℕ, ¬ G.IsPebblingUniversal t := by
  rw [pebblingNumber_def, demandPebblingNumber_eq_top_iff]
  rfl

/-- Blocking configuration predicate at demand `T`: target `v` is not `T`-reachable from `D` in
`G`. -/
def IsDemandPebblingBlocking {V : Type*} (G : SimpleGraph V) (T : ℕ) (D : V → ℕ) (v : V) : Prop :=
  ¬ G.CanReachTarget D v T

lemma isDemandPebblingBlocking_def {V : Type*} (G : SimpleGraph V) (T : ℕ) (D : V → ℕ) (v : V) :
    G.IsDemandPebblingBlocking T D v = ¬ G.CanReachTarget D v T := rfl

@[simp, grind =]
lemma isDemandPebblingBlocking_iff {V : Type*} {G : SimpleGraph V} {T : ℕ} {D : V → ℕ} {v : V} :
    G.IsDemandPebblingBlocking T D v ↔ ¬ G.CanReachTarget D v T := Iff.rfl

/-- Unit-demand blocking configuration predicate: target `v` is not `1`-reachable from `D` in
`G`. -/
def IsPebblingBlocking {V : Type*} (G : SimpleGraph V) (D : V → ℕ) (v : V) : Prop :=
  ¬ G.PebblingReachable D v

lemma isPebblingBlocking_def {V : Type*} (G : SimpleGraph V) (D : V → ℕ) (v : V) :
    G.IsPebblingBlocking D v = ¬ G.PebblingReachable D v := rfl

@[simp, grind =]
lemma isPebblingBlocking_iff {V : Type*} {G : SimpleGraph V} {D : V → ℕ} {v : V} :
    G.IsPebblingBlocking D v ↔ ¬ G.PebblingReachable D v := Iff.rfl

/-- Blocking-supremum formula for `SimpleGraph.demandPebblingNumber` when `V` is nonempty and
`1 ≤ T`: $\pi_T(G) = \sup \{|D| \mid \exists v,\, (D, v) \text{ is $T$-blocking}\} + 1$ in `ℕ∞`. -/
theorem demandPebblingNumber_eq_sSup_blocking_add_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {T : ℕ} (hT : 1 ≤ T) :
    G.demandPebblingNumber T =
      sSup ((Nat.cast '' {t : ℕ | ∃ D : V → ℕ, pebblingSize D = t ∧
        ∃ v : V, G.IsDemandPebblingBlocking T D v}) : Set ℕ∞) + 1 := by
  let S : Set ℕ∞ := Nat.cast '' {t : ℕ | ∃ D : V → ℕ, pebblingSize D = t ∧
    ∃ v : V, G.IsDemandPebblingBlocking T D v}
  change G.demandPebblingNumber T = sSup S + 1
  have hmem_iff : ∀ t : ℕ, (t : ℕ∞) ∈ S ↔ (t : ℕ∞) < G.demandPebblingNumber T := fun t ↦ by
    simp only [S, Set.mem_image, Set.mem_ofPred, Nat.cast_inj, exists_eq_right,
      isDemandPebblingBlocking_iff, lt_demandPebblingNumber_iff]
  have hzero_lt : (0 : ℕ∞) < G.demandPebblingNumber T := by
    rw [← Nat.cast_zero, lt_demandPebblingNumber_iff]
    let v₀ : V := Classical.arbitrary V
    refine ⟨0, pebblingSize_zero, v₀, ?_⟩
    rintro ⟨D', hsteps, hv₀⟩
    have hEq := hsteps.eq_of_forall_lt_two fun _ ↦ by simp
    rw [hEq] at hv₀
    simp only [Pi.zero_apply] at hv₀
    omega
  cases hπ : G.demandPebblingNumber T with
  | top =>
    have hSup : sSup S = ⊤ := by
      rw [sSup_eq_top]
      intro b hb
      cases b with
      | top => exact absurd hb (lt_irrefl ⊤)
      | coe n =>
        refine ⟨((n + 1 : ℕ) : ℕ∞), (hmem_iff (n + 1)).mpr (by simp [hπ]), ?_⟩
        exact_mod_cast Nat.lt_succ_self n
    rw [hSup, top_add]
  | coe m =>
    have hm_pos : 1 ≤ m := by
      rw [hπ] at hzero_lt
      exact_mod_cast hzero_lt
    have hm_pred_mem : ((m - 1 : ℕ) : ℕ∞) ∈ S := by
      rw [hmem_iff, hπ]
      exact_mod_cast Nat.sub_lt hm_pos zero_lt_one
    have hSup_le : sSup S ≤ ((m - 1 : ℕ) : ℕ∞) := by
      refine sSup_le ?_
      rintro _ ⟨t, ht, rfl⟩
      have hlt : (t : ℕ∞) < (m : ℕ∞) := by
        rw [← hπ, lt_demandPebblingNumber_iff]
        simpa [isDemandPebblingBlocking_iff] using ht
      have htm : t < m := Nat.cast_lt.mp hlt
      exact_mod_cast Nat.le_sub_one_of_lt htm
    have hSup_eq : sSup S = ((m - 1 : ℕ) : ℕ∞) := le_antisymm hSup_le (le_sSup hm_pred_mem)
    rw [hSup_eq]
    exact_mod_cast (Nat.sub_add_cancel hm_pos).symm

/-- Blocking-supremum formula for `SimpleGraph.pebblingNumber` on a nonempty finite vertex set:
$\pi(G) = \sup \{|D| \mid \exists v,\, (D, v) \text{ is pebbling-blocking}\} + 1$ in `ℕ∞`. -/
theorem pebblingNumber_eq_sSup_blocking_add_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    G.pebblingNumber =
      sSup ((Nat.cast '' {t : ℕ | ∃ D : V → ℕ, pebblingSize D = t ∧
        ∃ v : V, G.IsPebblingBlocking D v}) : Set ℕ∞) + 1 := by
  rw [pebblingNumber_def, G.demandPebblingNumber_eq_sSup_blocking_add_one le_rfl]
  rfl

end PebblingNumberAndBlocking

/-! ### 3. Monotonicity, Bounds, Pigeonhole Connectivity Characterization, and Benchmarks -/

section ConnectivityAndBenchmarks

/-- At demand `T = 0`, the classical demand pebbling number vanishes: $\pi_0(G) = 0$. -/
@[simp, grind =]
theorem demandPebblingNumber_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.demandPebblingNumber 0 = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (demandPebblingNumber_le_coe_iff (t := 0)).mpr fun D _ v ↦ G.canReachTarget_zero D v

/-- On an empty vertex type `[IsEmpty V]`, the classical pebbling number is `0`. -/
@[simp]
theorem pebblingNumber_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.pebblingNumber = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (pebblingNumber_le_coe_iff (t := 0)).mpr
    (isPebblingUniversal_iff_forall.mpr fun _ _ v ↦ isEmptyElim v)

/-- Monotonicity of `SimpleGraph.demandPebblingNumber` in the target demand `T`. -/
theorem demandPebblingNumber_mono_demand {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T₁ T₂ : ℕ} (hle : T₁ ≤ T₂) :
    G.demandPebblingNumber T₁ ≤ G.demandPebblingNumber T₂ := by
  cases h₂ : G.demandPebblingNumber T₂ with
  | top => exact le_top
  | coe t =>
    rw [demandPebblingNumber_le_coe_iff]
    exact (demandPebblingNumber_le_coe_iff.mp h₂.le).mono_demand hle

/-- Supergraph antitonicity of `SimpleGraph.demandPebblingNumber`: adding edges never increases
$\pi_T(G)$. -/
theorem demandPebblingNumber_anti_graph {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hle : G ≤ G') (T : ℕ) :
    G'.demandPebblingNumber T ≤ G.demandPebblingNumber T := by
  cases h : G.demandPebblingNumber T with
  | top => exact le_top
  | coe t =>
    rw [demandPebblingNumber_le_coe_iff]
    exact (demandPebblingNumber_le_coe_iff.mp h.le).mono_graph hle

/-- Supergraph antitonicity of `SimpleGraph.pebblingNumber`: adding edges never increases
$\pi(G)$. -/
theorem pebblingNumber_anti_graph {V : Type*} [Fintype V] {G G' : SimpleGraph V} (hle : G ≤ G') :
    G'.pebblingNumber ≤ G.pebblingNumber :=
  demandPebblingNumber_anti_graph hle 1

/-- Graph isomorphism invariance of `SimpleGraph.demandPebblingNumber`. -/
theorem Iso.demandPebblingNumber_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (T : ℕ) :
    G.demandPebblingNumber T = G'.demandPebblingNumber T := by
  simp only [demandPebblingNumber_def, e.isDemandPebblingUniversal_iff]

/-- Graph isomorphism invariance of `SimpleGraph.pebblingNumber`. -/
theorem Iso.pebblingNumber_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.pebblingNumber = G'.pebblingNumber :=
  e.demandPebblingNumber_eq 1

/-- The optimal `T`-pebbling number never exceeds the classical worst-case `T`-pebbling number:
$(o_T(G) : \mathbb{N}\infty) \le \pi_T(G)$. -/
theorem optimalDemandPebblingNumber_le_demandPebblingNumber {V : Type*}
    (G : SimpleGraph V) [Fintype V] (T : ℕ) :
    (G.optimalDemandPebblingNumber T : ℕ∞) ≤ G.demandPebblingNumber T := by
  cases h : G.demandPebblingNumber T with
  | top => exact le_top
  | coe t =>
    have huniv : G.IsDemandPebblingUniversal T t := demandPebblingNumber_le_coe_iff.mp h.le
    rcases isEmpty_or_nonempty V with hEmpty | hNonempty
    · have ho : G.optimalDemandPebblingNumber T = 0 := by
        have hle := G.optimalDemandPebblingNumber_le_card_mul T
        rw [Fintype.card_eq_zero, zero_mul] at hle
        exact Nat.eq_zero_of_le_zero hle
      simp [ho]
    · obtain ⟨v₀⟩ := hNonempty
      have hsolv : G.IsDemandSolvable T (pebblingSingleStack v₀ t) :=
        huniv (pebblingSingleStack v₀ t) (pebblingSize_pebblingSingleStack v₀ t)
      have hle : G.optimalDemandPebblingNumber T ≤ t := by
        simpa using G.optimalDemandPebblingNumber_le_of_isDemandSolvable hsolv
      exact_mod_cast hle

/-- The optimal pebbling number never exceeds the classical worst-case pebbling number:
$(o(G) : \mathbb{N}\infty) \le \pi(G)$. -/
theorem optimalPebblingNumber_le_pebblingNumber {V : Type*} (G : SimpleGraph V) [Fintype V] :
    (G.optimalPebblingNumber : ℕ∞) ≤ G.pebblingNumber :=
  G.optimalDemandPebblingNumber_le_demandPebblingNumber 1

/-- Vertex-count lower bound on the classical pebbling number: $|V| \le \pi(G)$. -/
theorem card_le_pebblingNumber {V : Type*} (G : SimpleGraph V) [Fintype V] :
    (Fintype.card V : ℕ∞) ≤ G.pebblingNumber := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · simp [Fintype.card_eq_zero]
  · obtain ⟨v₀⟩ := hNonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    have hlt : ((Fintype.card V - 1 : ℕ) : ℕ∞) < G.pebblingNumber := by
      rw [lt_pebblingNumber_iff]
      let D : V → ℕ := fun u ↦ if u = v₀ then 0 else 1
      have hsz : pebblingSize D = Fintype.card V - 1 := by
        rw [pebblingSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
        have hcongr : ∑ x ∈ Finset.univ.erase v₀, D x = ∑ _x ∈ Finset.univ.erase v₀, 1 :=
          Finset.sum_congr rfl fun x hx ↦ by simp [D, (Finset.mem_erase.mp hx).1]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀),
          Finset.card_univ, smul_eq_mul, mul_one]
        simp [D]
      refine ⟨D, hsz, v₀, ?_⟩
      rintro ⟨D', hsteps, hv₀⟩
      have hlt2 : ∀ u : V, D u < 2 := fun u ↦ by dsimp [D]; split_ifs <;> omega
      rw [hsteps.eq_of_forall_lt_two hlt2] at hv₀
      simp [D] at hv₀
    cases hπ : G.pebblingNumber with
    | top => exact le_top
    | coe m =>
      rw [hπ] at hlt
      have hlt_nat : Fintype.card V - 1 < m := Nat.cast_lt.mp hlt
      exact_mod_cast (by omega : Fintype.card V ≤ m)

/-- Distance-exponential lower bound: for any walk-connected pair `u, v` in `G`,
$2^{\mathrm{dist}_G(u, v)} \le \pi(G)$. -/
theorem two_pow_dist_le_pebblingNumber {V : Type*} (G : SimpleGraph V) [Fintype V]
    {u v : V} (h : G.Reachable u v) :
    ((2 ^ G.dist u v : ℕ) : ℕ∞) ≤ G.pebblingNumber := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have hpow_pos : 1 ≤ 2 ^ p.length := Nat.one_le_two_pow
  have hlt : ((2 ^ p.length - 1 : ℕ) : ℕ∞) < G.pebblingNumber := by
    rw [lt_pebblingNumber_iff]
    refine ⟨pebblingSingleStack u (2 ^ p.length - 1),
      pebblingSize_pebblingSingleStack u _, v, ?_⟩
    rw [pebblingReachable_pebblingSingleStack_iff, ← hp]
    intro hr
    have := hr.2
    omega
  rw [← hp]
  cases hπ : G.pebblingNumber with
  | top => exact le_top
  | coe m =>
    rw [hπ] at hlt
    have hlt_nat : 2 ^ p.length - 1 < m := Nat.cast_lt.mp hlt
    exact_mod_cast (by omega : 2 ^ p.length ≤ m)

/-- Pigeonhole upper bound on preconnected finite graphs: if `G.Preconnected`, then
$\pi(G) \le ((2^{|V| - 1} - 1) \cdot |V| + 1 : \mathbb{N}\infty) < \infty$. -/
theorem pebblingNumber_le_of_preconnected {V : Type*} {G : SimpleGraph V} [Fintype V]
    (hpre : G.Preconnected) :
    G.pebblingNumber ≤ (((2 ^ (Fintype.card V - 1) - 1) * Fintype.card V + 1 : ℕ) : ℕ∞) := by
  classical
  rw [pebblingNumber_le_coe_iff, isPebblingUniversal_iff_forall]
  intro D hD v
  have hpow_pos : 1 ≤ 2 ^ (Fintype.card V - 1) := Nat.one_le_two_pow
  by_contra hnot
  have hall : ∀ u : V, D u ≤ 2 ^ (Fintype.card V - 1) - 1 := fun u ↦ by
    by_contra hu
    have hDu : 2 ^ (Fintype.card V - 1) ≤ D u := by omega
    obtain ⟨p, hp_path, hp_len⟩ := (hpre u v).exists_path_of_dist
    have hdist_lt : G.dist u v < Fintype.card V := hp_len ▸ hp_path.length_lt
    have hdist_le : G.dist u v ≤ Fintype.card V - 1 := by omega
    have hpow_le : 2 ^ G.dist u v ≤ D u :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hdist_le).trans hDu
    have hreach : G.PebblingReachable (pebblingSingleStack u (D u)) v :=
      pebblingReachable_pebblingSingleStack_iff.mpr ⟨hpre u v, hpow_le⟩
    exact hnot (hreach.mono_dist (pebblingSingleStack_le_iff.mpr le_rfl))
  have hsum : pebblingSize D ≤ (2 ^ (Fintype.card V - 1) - 1) * Fintype.card V := by
    calc pebblingSize D
        = ∑ u : V, D u := pebblingSize_def D
      _ ≤ ∑ _u : V, (2 ^ (Fintype.card V - 1) - 1) := Finset.sum_le_sum fun u _ ↦ hall u
      _ = (2 ^ (Fintype.card V - 1) - 1) * Fintype.card V := by simp [mul_comm]
  omega

/-- Exact finiteness characterization of `SimpleGraph.pebblingNumber`: on any finite vertex type
`V`, `G.pebblingNumber < ⊤` holds iff `G.Preconnected`. -/
theorem pebblingNumber_lt_top_iff {V : Type*} (G : SimpleGraph V) [Fintype V] :
    G.pebblingNumber < ⊤ ↔ G.Preconnected := by
  refine ⟨fun hlt u v ↦ ?_, fun hpre ↦
    lt_of_le_of_lt (pebblingNumber_le_of_preconnected hpre) (ENat.natCast_lt_top _)⟩
  cases hπ : G.pebblingNumber with
  | top => rw [hπ] at hlt; exact absurd hlt (lt_irrefl ⊤)
  | coe t =>
    have huniv : G.IsPebblingUniversal t := pebblingNumber_le_coe_iff.mp hπ.le
    have hreach : G.PebblingReachable (pebblingSingleStack u t) v :=
      isPebblingUniversal_iff_forall.mp huniv (pebblingSingleStack u t)
        (pebblingSize_pebblingSingleStack u t) v
    exact (pebblingReachable_pebblingSingleStack_iff.mp hreach).1

/-- On a nonempty finite vertex set `V`, `G.pebblingNumber < ⊤` holds iff `G.Connected`. -/
theorem pebblingNumber_lt_top_iff_connected {V : Type*} (G : SimpleGraph V)
    [Fintype V] [Nonempty V] :
    G.pebblingNumber < ⊤ ↔ G.Connected := by
  rw [G.pebblingNumber_lt_top_iff, connected_iff]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

/-- On a nonempty finite vertex set `V`, `G.pebblingNumber = ⊤` holds iff `¬ G.Connected`. -/
theorem pebblingNumber_eq_top_iff_not_connected {V : Type*} (G : SimpleGraph V)
    [Fintype V] [Nonempty V] :
    G.pebblingNumber = ⊤ ↔ ¬ G.Connected := by
  rw [← G.pebblingNumber_lt_top_iff_connected, lt_top_iff_ne_top, not_not]

/-- Exact classical pebbling number of the complete graph $K_V$: $\pi(K_V) = |V|$. -/
@[simp]
theorem pebblingNumber_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).pebblingNumber = Fintype.card V := by
  classical
  refine le_antisymm ?_ (card_le_pebblingNumber (⊤ : SimpleGraph V))
  rw [pebblingNumber_le_coe_iff, isPebblingUniversal_iff_forall]
  intro D hD v
  by_cases hv : 1 ≤ D v
  · exact canReachTarget_of_le hv
  · have hv0 : D v = 0 := by omega
    by_contra hnot
    have hall : ∀ u ∈ Finset.univ.erase v, D u ≤ 1 := fun u hu ↦ by
      by_contra hu2
      have hne : u ≠ v := (Finset.mem_erase.mp hu).1
      have hadj : (⊤ : SimpleGraph V).Adj u v := hne
      have hreach : (⊤ : SimpleGraph V).PebblingReachable (pebblingSingleStack u 2) v :=
        hadj.toWalk.pebblingReachable_pebblingSingleStack (by simp)
      exact hnot (hreach.mono_dist (pebblingSingleStack_le_iff.mpr (by omega)))
    have hsum : Fintype.card V ≤ Fintype.card V - 1 := by
      calc Fintype.card V
          = pebblingSize D := hD.symm
        _ = D v + ∑ u ∈ Finset.univ.erase v, D u := by
            rw [pebblingSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        _ ≤ 0 + ∑ _u ∈ Finset.univ.erase v, 1 :=
            Nat.add_le_add hv0.le (Finset.sum_le_sum hall)
        _ = Fintype.card V - 1 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ v)]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega

/-- On a nontrivial finite vertex set `V` (`|V| ≥ 2`), the edgeless graph `⊥ : SimpleGraph V` has
classical pebbling number `⊤`. -/
@[simp]
theorem pebblingNumber_bot_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V] :
    (⊥ : SimpleGraph V).pebblingNumber = ⊤ := by
  rw [pebblingNumber_eq_top_iff_not_connected]
  intro hconn
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact huv (reachable_bot.mp (hconn u v))

end ConnectivityAndBenchmarks

/-! ### 4. Reachability Barriers and Bounded-Stack Perturbations -/

section ReachabilityBarriers

/-- Every single legal pebbling move increases the pebble count at any vertex `v` by at most `1`. -/
theorem PebblingStep.apply_le_add_one {V : Type*} {G : SimpleGraph V} {D D' : V → ℕ}
    (h : G.PebblingStep D D') (v : V) : D' v ≤ D v + 1 := by
  classical
  rcases h with ⟨x, y, _, _, hx', hy', hz'⟩
  obtain rfl | hvy := eq_or_ne v y
  · omega
  · obtain rfl | hvx := eq_or_ne v x
    · omega
    · rw [hz' v hvx hvy]; omega

private lemma eq_zero_of_steps_neighborhood_barrier {V : Type*} {G : SimpleGraph V}
    {v : V} {F F' : V → ℕ} (hsteps : G.PebblingSteps F F') :
    ∀ {D₀ E : V → ℕ}, F = D₀ + E →
      D₀ v = 0 →
      (∀ w : V, G.Adj v w → ¬ G.PebblingReachable D₀ w) →
      E v = 0 →
      (∀ z : V, ¬ G.Adj v z → E z = 0) →
      (∀ w : V, G.Adj v w → E w ≤ 1) →
      F' v = 0 := by
  classical
  induction hsteps using PebblingSteps.head_induction_on with
  | refl =>
    intro D₀ E hF hD₀v _ hEv _ _
    simp [hF, hD₀v, hEv]
  | @head F₁ F₂ hstep hrest ih =>
    intro D₀ E hF₁ hD₀v hD₀adj hEv hEnonadj hEadj
    subst hF₁
    rcases (pebblingStep_iff).mp hstep with ⟨x, y, hadj_xy, hx2, hx', hy', hz'⟩
    have hx_not_adj : ¬ G.Adj v x := fun hvx ↦ by
      have hD₀x : D₀ x = 0 := by
        by_contra hne
        exact hD₀adj x hvx (canReachTarget_of_le (Nat.pos_of_ne_zero hne))
      have hEx : E x ≤ 1 := hEadj x hvx
      simp only [Pi.add_apply] at hx2
      omega
    have hxv : x ≠ v := fun hEq ↦ by
      subst hEq
      simp only [Pi.add_apply, hD₀v, hEv] at hx2
      omega
    have hEx0 : E x = 0 := hEnonadj x hx_not_adj
    have hD₀x2 : 2 ≤ D₀ x := by
      simp only [Pi.add_apply, hEx0, add_zero] at hx2
      exact hx2
    have hyv : y ≠ v := fun hEq ↦ by
      subst hEq
      exact hx_not_adj hadj_xy.symm
    let D₀' : V → ℕ := pebblingMove D₀ x y
    have hstep_D₀ : G.PebblingStep D₀ D₀' := pebblingStep_pebblingMove hadj_xy hD₀x2
    have hy_not_adj : ¬ G.Adj v y := fun hvy ↦ by
      have hreach_y : G.PebblingReachable D₀ y :=
        ⟨D₀', .single hstep_D₀, by simp [D₀']⟩
      exact hD₀adj y hvy hreach_y
    have hEy0 : E y = 0 := hEnonadj y hy_not_adj
    have hF₂_eq : F₂ = D₀' + E := funext fun z ↦ by
      obtain rfl | hzy := eq_or_ne z y
      · simp only [D₀', Pi.add_apply, pebblingMove_apply_target, hy', hEy0, add_zero]
      · obtain rfl | hzx := eq_or_ne z x
        · simp only [D₀', Pi.add_apply, pebblingMove_apply_source D₀ hadj_xy.ne, hEx0, add_zero]
          simp only [Pi.add_apply, hEx0, add_zero] at hx'
          omega
        · simp only [D₀', Pi.add_apply, pebblingMove_apply_of_ne D₀ hzx hzy, hz' z hzx hzy]
    have hD₀'v : D₀' v = 0 := by
      dsimp only [D₀']
      rw [pebblingMove_apply_of_ne D₀ hxv.symm hyv.symm, hD₀v]
    have hD₀'adj : ∀ w : V, G.Adj v w → ¬ G.PebblingReachable D₀' w := fun w hvw hreach ↦
      hD₀adj w hvw ((PebblingSteps.single hstep_D₀).canReachTarget hreach)
    exact ih hF₂_eq hD₀'v hD₀'adj hEv hEnonadj hEadj

/-- Neighborhood-barrier theorem on arbitrary simple graphs: if `D₀ v = 0`, no neighbor `w` of `v`
is `1`-reachable from `D₀`, and `E` vanishes outside the open neighborhood of `v` (including at `v`)
with `E w ≤ 1` on every neighbor `w` of `v`, then `v` is not `1`-reachable from `D₀ + E`. -/
theorem not_pebblingReachable_add_of_forall_adj {V : Type*} {G : SimpleGraph V}
    {D₀ E : V → ℕ} {v : V}
    (hD₀v : D₀ v = 0)
    (hD₀adj : ∀ w : V, G.Adj v w → ¬ G.PebblingReachable D₀ w)
    (hEv : E v = 0)
    (hEnonadj : ∀ z : V, ¬ G.Adj v z → E z = 0)
    (hEadj : ∀ w : V, G.Adj v w → E w ≤ 1) :
    ¬ G.PebblingReachable (D₀ + E) v := by
  rintro ⟨F', hsteps, hF'v⟩
  have hzero := eq_zero_of_steps_neighborhood_barrier hsteps rfl hD₀v hD₀adj hEv hEnonadj hEadj
  omega

private lemma le_one_of_steps_le_add_singleStack_one {V : Type*} {G : SimpleGraph V}
    {w : V} {F F' : V → ℕ} (hsteps : G.PebblingSteps F F') :
    ∀ {B : V → ℕ} {y : V},
      ¬ G.PebblingReachable B w →
      F ≤ B + pebblingSingleStack y 1 →
      F' w ≤ 1 := by
  classical
  induction hsteps using PebblingSteps.head_induction_on with
  | refl =>
    intro B y hBw hle
    have hBw0 : B w = 0 := by
      by_contra hne
      exact hBw (canReachTarget_of_le (Nat.pos_of_ne_zero hne))
    have hFw := hle w
    have hsingle : pebblingSingleStack y 1 w ≤ 1 := by
      rw [pebblingSingleStack_apply]
      split_ifs <;> omega
    simp only [Pi.add_apply, hBw0, zero_add] at hFw
    exact hFw.trans hsingle
  | @head F₁ F₂ hstep hrest ih =>
    intro B y hBw hle
    rcases (pebblingStep_iff).mp hstep with ⟨x, z, hadj_xz, hx2, hx', hz', hq'⟩
    obtain rfl | hxy := eq_or_ne x y
    · have hF₂_le : F₂ ≤ B + pebblingSingleStack z 1 := fun q ↦ by
        obtain rfl | hqz := eq_or_ne q z
        · have hqx : q ≠ x := hadj_xz.ne.symm
          have h1 := hle q
          simp only [Pi.add_apply, pebblingSingleStack_of_ne 1 hqx, add_zero] at h1
          simp only [hz', Pi.add_apply, pebblingSingleStack_self]
          omega
        · obtain rfl | hqx := eq_or_ne q x
          · have h1 := hle q
            simp only [Pi.add_apply, pebblingSingleStack_self] at h1
            simp only [Pi.add_apply, pebblingSingleStack_of_ne 1 hadj_xz.ne, add_zero]
            omega
          · rw [hq' q hqx hqz]
            have h1 := hle q
            simp only [Pi.add_apply, pebblingSingleStack_of_ne 1 hqx,
              pebblingSingleStack_of_ne 1 hqz] at h1 ⊢
            exact h1
      exact ih hBw hF₂_le
    · have hBx2 : 2 ≤ B x := by
        have h1 := hle x
        simp only [Pi.add_apply, pebblingSingleStack_of_ne 1 hxy, add_zero] at h1
        omega
      let B' : V → ℕ := pebblingMove B x z
      have hstep_B : G.PebblingStep B B' := pebblingStep_pebblingMove hadj_xz hBx2
      have hB'w : ¬ G.PebblingReachable B' w := fun hr ↦
        hBw ((PebblingSteps.single hstep_B).canReachTarget hr)
      have hF₂_le : F₂ ≤ B' + pebblingSingleStack y 1 := fun q ↦ by
        obtain rfl | hqz := eq_or_ne q z
        · have h1 := hle q
          simp only [B', hz', Pi.add_apply, pebblingMove_apply_target] at h1 ⊢
          omega
        · obtain rfl | hqx := eq_or_ne q x
          · have h1 := hle q
            simp only [Pi.add_apply, pebblingSingleStack_of_ne 1 hxy, add_zero] at h1
            simp only [B', Pi.add_apply, pebblingMove_apply_source B hadj_xz.ne,
              pebblingSingleStack_of_ne 1 hxy, add_zero]
            omega
          · rw [hq' q hqx hqz]
            have h1 := hle q
            simp only [B', Pi.add_apply, pebblingMove_apply_of_ne B hqx hqz] at h1 ⊢
            exact h1
      exact ih hB'w hF₂_le

/-- Bounded single-stack perturbation theorem (size `1`): if target `w` is not `1`-reachable from
`D₀` in `G`, then adding a single pebble at any vertex `y : V` cannot make `w` `2`-reachable. -/
theorem not_canReachTarget_two_add_pebblingSingleStack_one {V : Type*} {G : SimpleGraph V}
    {D₀ : V → ℕ} {w : V} (hw : ¬ G.PebblingReachable D₀ w) (y : V) :
    ¬ G.CanReachTarget (D₀ + pebblingSingleStack y 1) w 2 := by
  rintro ⟨F', hsteps, hF'w⟩
  have hle1 := le_one_of_steps_le_add_singleStack_one hsteps hw le_rfl
  omega

private lemma le_one_of_steps_add_singleStack_two {V : Type*} {G : SimpleGraph V}
    {w : V} {F F' : V → ℕ} (hsteps : G.PebblingSteps F F') :
    ∀ {B : V → ℕ} {u : V},
      u ≠ w →
      ¬ G.PebblingReachable B w →
      F = B + pebblingSingleStack u 2 →
      F' w ≤ 1 := by
  classical
  induction hsteps using PebblingSteps.head_induction_on with
  | refl =>
    intro B u huw hBw hEq
    have hBw0 : B w = 0 := by
      by_contra hne
      exact hBw (canReachTarget_of_le (Nat.pos_of_ne_zero hne))
    simp [hEq, hBw0, pebblingSingleStack_of_ne 2 huw.symm]
  | @head F₁ F₂ hstep hrest ih =>
    intro B u huw hBw hEq
    subst hEq
    rcases (pebblingStep_iff).mp hstep with ⟨x, z, hadj_xz, hx2, hx', hz', hq'⟩
    obtain rfl | hxu := eq_or_ne x u
    · have hF₂_le : F₂ ≤ B + pebblingSingleStack z 1 := fun q ↦ by
        obtain rfl | hqz := eq_or_ne q z
        · simp only [hz', Pi.add_apply, pebblingSingleStack_self,
            pebblingSingleStack_of_ne 2 hadj_xz.ne.symm, add_zero]
          exact le_rfl
        · obtain rfl | hqx := eq_or_ne q x
          · simp only [Pi.add_apply, pebblingSingleStack_self] at hx'
            simp only [Pi.add_apply, pebblingSingleStack_of_ne 1 hadj_xz.ne, add_zero]
            omega
          · rw [hq' q hqx hqz]
            simp only [Pi.add_apply, pebblingSingleStack_of_ne 2 hqx,
              pebblingSingleStack_of_ne 1 hqz]
            exact le_rfl
      exact le_one_of_steps_le_add_singleStack_one hrest hBw hF₂_le
    · have hBx2 : 2 ≤ B x := by
        simp only [Pi.add_apply, pebblingSingleStack_of_ne 2 hxu, add_zero] at hx2
        exact hx2
      let B' : V → ℕ := pebblingMove B x z
      have hstep_B : G.PebblingStep B B' := pebblingStep_pebblingMove hadj_xz hBx2
      have hB'w : ¬ G.PebblingReachable B' w := fun hr ↦
        hBw ((PebblingSteps.single hstep_B).canReachTarget hr)
      have hF₂_eq : F₂ = B' + pebblingSingleStack u 2 := funext fun q ↦ by
        obtain rfl | hqz := eq_or_ne q z
        · simp only [B', hz', Pi.add_apply, pebblingMove_apply_target]
          omega
        · obtain rfl | hqx := eq_or_ne q x
          · simp only [B', Pi.add_apply, pebblingMove_apply_source B hadj_xz.ne,
              pebblingSingleStack_of_ne 2 hxu, add_zero]
            simp only [Pi.add_apply, pebblingSingleStack_of_ne 2 hxu, add_zero] at hx'
            omega
          · simp [B', pebblingMove_apply_of_ne B hqx hqz, hq' q hqx hqz]
      exact ih huw hB'w hF₂_eq

/-- Bounded single-stack perturbation theorem (size `2` away from target): if target `w` is not
`1`-reachable from `D₀` in `G` and `u ≠ w`, then adding `2` pebbles at `u` cannot make `w`
`2`-reachable. -/
theorem not_canReachTarget_two_add_pebblingSingleStack_two {V : Type*} {G : SimpleGraph V}
    {D₀ : V → ℕ} {u w : V} (hw : ¬ G.PebblingReachable D₀ w) (huw : u ≠ w) :
    ¬ G.CanReachTarget (D₀ + pebblingSingleStack u 2) w 2 := by
  rintro ⟨F', hsteps, hF'w⟩
  have hle1 := le_one_of_steps_add_singleStack_two hsteps huw hw rfl
  omega

end ReachabilityBarriers

end SimpleGraph
