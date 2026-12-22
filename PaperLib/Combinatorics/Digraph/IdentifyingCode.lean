/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Metric

/-!
# Directed Metric Balls, Distance Domination, Identifying Codes, and Resolving Sets

This module develops metric-ball covering, distance domination, identifying codes, and directed
resolving sets on canonical `Mathlib` `Digraph V` carriers under standard Lean axioms, reusing
`Digraph.edist`, `Digraph.dist`, and `Digraph.closedInNeighborhood` from
`PaperLib.Combinatorics.Digraph.{Connectivity,Metric,MetricGirth}`:

1. **Directed metric balls (`Digraph.inBall`, `Digraph.outBall`)**:
   `B_t^-(v) = {u | D.edist u v ≤ t}` and `B_t^+(v) = {u | D.edist v u ≤ t}`, with radius-`0`,
   radius-`1` (`closedInNeighborhood`), converse duality, monotonicity, isomorphism equivariance,
   and strongly connected finite-distance equivalence.
2. **Directed `t`-domination (`Digraph.IsDistDominatingSet`, `Digraph.distDomNum`)**:
   directed distance-`t` dominating sets `∀ v, (D.inBall t v ∩ S).Nonempty`, minimum cardinality
   `distDomNum` (taking the `ℕ` default `0` if none exists), monotonicity, isomorphism invariance,
   and a disjoint-ball packing lower bound.
3. **Directed `t`-identifying codes (`Digraph.identifyingSet`, `Digraph.IsIdentifyingCode`,
   `Digraph.IsIdentifiable`, `Digraph.identCodeNum`)**:
   `ID_S(v) = D.inBall t v ∩ S`, `t`-identifying codes (every vertex has nonempty and unique
   identifying set), `t`-identifiability (`∀ u v, D.inBall t u = D.inBall t v → u = v`), inclusion
   in `t`-dominating sets, superset closure, and isomorphism invariance.
4. **Directed resolving sets and metric dimension (`Digraph.IsDirectedResolvingSet`,
   `Digraph.directedMetricDim`)**:
   sets `S` distinguishing every pair `u ≠ v` via `∃ s ∈ S, D.edist s u ≠ D.edist s v`, minimum
   cardinality `directedMetricDim`, strongly connected finite-distance characterization, and
   isomorphism invariance.

## Main definitions

- `Digraph.inBall`, `Digraph.outBall`
- `Digraph.IsDistDominatingSet`, `Digraph.distDomNum`
- `Digraph.identifyingSet`, `Digraph.IsIdentifyingCode`, `Digraph.IsIdentifiable`,
  `Digraph.identCodeNum`
- `Digraph.IsDirectedResolvingSet`, `Digraph.directedMetricDim`

## Main results

- `Digraph.inBall_zero`, `Digraph.inBall_one`, `Digraph.inBall_reverse`,
  `Digraph.outBall_reverse`, `Digraph.Iso.image_inBall`
- `Digraph.exists_isDistDominatingSet_card_eq_distDomNum`,
  `Digraph.IsDistDominatingSet.card_le_of_pairwise_disjoint_inBall`, `Digraph.Iso.distDomNum_eq`
- `Digraph.IsIdentifyingCode.isDistDominatingSet`, `Digraph.IsIdentifyingCode.mono`,
  `Digraph.isIdentifiable_iff_forall_inBall_eq_imp_eq`,
  `Digraph.IsIdentifiable.distDomNum_le_identCodeNum`, `Digraph.Iso.identCodeNum_eq`
- `Digraph.IsStronglyConnected.isDirectedResolvingSet_iff_dist`,
  `Digraph.exists_finset_card_eq_directedMetricDim`, `Digraph.Iso.directedMetricDim_eq`

## References

* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, 2nd ed.,
  Springer, 2009.
* G. Chartrand, M. Raines, and P. Zhang, "The directed distance dimension of oriented graphs",
  *Math. Bohem.* 125 (2000), no. 2, 155–168.
* T. W. Haynes, S. T. Hedetniemi, and P. J. Slater, *Fundamentals of Domination in Graphs*,
  Marcel Dekker, 1998.
* M. G. Karpovsky, K. Chakrabarty, and L. B. Levitin, "On a new class of codes for identifying
  vertices in graphs", *IEEE Trans. Inform. Theory* 44 (1998), no. 2, 599–611.
* Debra Boutin, Victoria Horan Goliber, Mikko Pelto, *Identifying Codes on Directed De Bruijn
  Graphs*, arXiv:1412.5842 (2014) (source licensed under CC0 1.0).
-/

public section

open Finset

namespace Digraph

section Helpers

private lemma edist_le_one_iff_eq_or_adj {V : Type*} {D : Digraph V} {u v : V} :
    D.edist u v ≤ 1 ↔ u = v ∨ D.Adj u v := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le h with h1 | h0
    · exact Or.inr (Digraph.edist_eq_one_iff.mp h1).1
    · exact Or.inl (Digraph.edist_eq_zero_iff.mp (Order.lt_one_iff.mp h0))
  · rintro (rfl | hadj)
    · simp
    · exact Digraph.edist_le_of_adj hadj

private lemma sInf_finset_card_eq_of_equiv {V W : Type*}
    {P : Set V → Prop} {Q : Set W → Prop} (e : V ≃ W)
    (hPQ : ∀ S : Set V, Q (e '' S) ↔ P S) :
    sInf {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k} =
      sInf {k | ∃ T : Finset W, Q (T : Set W) ∧ T.card = k} := by
  congr 1
  ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (hPQ (S : Set V)).mpr hS
  · have himg : e '' ((T.map e.symm.toEmbedding : Finset V) : Set V) = (T : Set W) := by
      simp [Finset.coe_map, Set.image_image]
    exact (hPQ _).mp (himg ▸ hT)

end Helpers

section MetricBalls

variable {V W : Type*}

/-- The closed directed in-ball `B_t^-(v)` of radius `t : ℕ` centered at `v` in `D`,
consisting of all vertices `u` with `D.edist u v ≤ t`. -/
@[expose]
def inBall (D : Digraph V) (t : ℕ) (v : V) : Set V :=
  {u : V | D.edist u v ≤ t}

/-- Definitional unfolding of `Digraph.inBall`. -/
lemma inBall_def (D : Digraph V) (t : ℕ) (v : V) :
    inBall D t v = {u : V | D.edist u v ≤ t} := rfl

/-- Membership characterization for `Digraph.inBall`. -/
@[simp, grind =]
theorem mem_inBall_iff {D : Digraph V} {t : ℕ} {u v : V} :
    u ∈ inBall D t v ↔ D.edist u v ≤ t := Iff.rfl

/-- The closed directed out-ball `B_t^+(v)` of radius `t : ℕ` centered at `v` in `D`,
consisting of all vertices `u` with `D.edist v u ≤ t`. -/
@[expose]
def outBall (D : Digraph V) (t : ℕ) (v : V) : Set V :=
  {u : V | D.edist v u ≤ t}

/-- Definitional unfolding of `Digraph.outBall`. -/
lemma outBall_def (D : Digraph V) (t : ℕ) (v : V) :
    outBall D t v = {u : V | D.edist v u ≤ t} := rfl

/-- Membership characterization for `Digraph.outBall`. -/
@[simp, grind =]
theorem mem_outBall_iff {D : Digraph V} {t : ℕ} {u v : V} :
    u ∈ outBall D t v ↔ D.edist v u ≤ t := Iff.rfl

/-- Every vertex belongs to its own closed in-ball of radius `t`. -/
theorem self_mem_inBall (D : Digraph V) (t : ℕ) (v : V) : v ∈ inBall D t v := by
  simp

/-- Every vertex belongs to its own closed out-ball of radius `t`. -/
theorem self_mem_outBall (D : Digraph V) (t : ℕ) (v : V) : v ∈ outBall D t v := by
  simp

/-- The closed in-ball of radius `0` centered at `v` is the singleton `{v}`. -/
@[simp]
theorem inBall_zero (D : Digraph V) (v : V) : inBall D 0 v = {v} := by
  ext u
  simp

/-- The closed out-ball of radius `0` centered at `v` is the singleton `{v}`. -/
@[simp]
theorem outBall_zero (D : Digraph V) (v : V) : outBall D 0 v = {v} := by
  ext u
  simp [eq_comm]

/-- The closed in-ball of radius `1` centered at `v` coincides with `D.closedInNeighborhood v`. -/
@[simp]
theorem inBall_one (D : Digraph V) (v : V) :
    inBall D 1 v = D.closedInNeighborhood v := by
  ext u
  rw [mem_inBall_iff, Nat.cast_one, Digraph.mem_closedInNeighborhood_iff,
    edist_le_one_iff_eq_or_adj]

/-- The closed in-ball in `D.reverse` equals the closed out-ball in `D`. -/
@[simp]
theorem inBall_reverse (D : Digraph V) (t : ℕ) (v : V) :
    inBall D.reverse t v = outBall D t v := by
  ext u
  rw [mem_inBall_iff, mem_outBall_iff, Digraph.edist_reverse]

/-- The closed out-ball in `D.reverse` equals the closed in-ball in `D`. -/
@[simp]
theorem outBall_reverse (D : Digraph V) (t : ℕ) (v : V) :
    outBall D.reverse t v = inBall D t v := by
  ext u
  rw [mem_outBall_iff, mem_inBall_iff, Digraph.edist_reverse]

/-- Directed in-balls are monotone in the radius `t`. -/
@[gcongr, mono]
theorem inBall_mono_radius (D : Digraph V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (v : V) :
    inBall D t₁ v ⊆ inBall D t₂ v :=
  fun _ hu ↦ (mem_inBall_iff.mp hu).trans (Nat.cast_le.mpr ht)

/-- Directed out-balls are monotone in the radius `t`. -/
@[gcongr, mono]
theorem outBall_mono_radius (D : Digraph V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (v : V) :
    outBall D t₁ v ⊆ outBall D t₂ v :=
  fun _ hu ↦ (mem_outBall_iff.mp hu).trans (Nat.cast_le.mpr ht)

/-- Adding directed arcs enlarges closed in-balls. -/
@[gcongr, mono]
theorem inBall_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (t : ℕ) (v : V) :
    inBall D₁ t v ⊆ inBall D₂ t v :=
  fun u hu ↦ (Digraph.edist_anti h u v).trans hu

/-- Adding directed arcs enlarges closed out-balls. -/
@[gcongr, mono]
theorem outBall_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (t : ℕ) (v : V) :
    outBall D₁ t v ⊆ outBall D₂ t v :=
  fun u hu ↦ (Digraph.edist_anti h v u).trans hu

/-- Digraph isomorphisms map closed in-balls onto closed in-balls. -/
theorem Iso.image_inBall {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (t : ℕ) (v : V) : φ '' inBall D t v = inBall E t (φ v) := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_inBall_iff, φ.edist_eq]
    exact hu
  · obtain ⟨u, rfl⟩ := φ.surjective w
    refine ⟨u, ?_, rfl⟩
    rw [mem_inBall_iff] at hw ⊢
    rwa [← φ.edist_eq u v]

/-- Digraph isomorphisms map closed out-balls onto closed out-balls. -/
theorem Iso.image_outBall {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (t : ℕ) (v : V) : φ '' outBall D t v = outBall E t (φ v) := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_outBall_iff, φ.edist_eq]
    exact hu
  · obtain ⟨u, rfl⟩ := φ.surjective w
    refine ⟨u, ?_, rfl⟩
    rw [mem_outBall_iff] at hw ⊢
    rwa [← φ.edist_eq v u]

/-- In a strongly connected digraph, `u ∈ inBall D t v` if and only if `D.dist u v ≤ t`. -/
theorem IsStronglyConnected.mem_inBall_iff_dist {D : Digraph V}
    (hD : D.IsStronglyConnected) {t : ℕ} {u v : V} :
    u ∈ inBall D t v ↔ D.dist u v ≤ t := by
  rw [mem_inBall_iff, ← hD.natCast_dist_eq_edist u v, Nat.cast_le]

end MetricBalls

section DistDomination

variable {V W : Type*}

/-- A subset `S : Set V` is a *directed `t`-dominating set* of a digraph `D` if every vertex
`v : V` lies within directed distance at most `t` from some vertex in `S` (equivalently,
`(inBall D t v ∩ S).Nonempty`). -/
@[expose]
def IsDistDominatingSet (D : Digraph V) (t : ℕ) (S : Set V) : Prop :=
  ∀ v : V, (inBall D t v ∩ S).Nonempty

/-- Definitional unfolding of `Digraph.IsDistDominatingSet`. -/
lemma isDistDominatingSet_def (D : Digraph V) (t : ℕ) (S : Set V) :
    IsDistDominatingSet D t S = ∀ v : V, (inBall D t v ∩ S).Nonempty := rfl

/-- Distance characterization of `Digraph.IsDistDominatingSet`. -/
@[grind =]
theorem isDistDominatingSet_iff {D : Digraph V} {t : ℕ} {S : Set V} :
    IsDistDominatingSet D t S ↔ ∀ v : V, ∃ s ∈ S, D.edist s v ≤ t := by
  refine forall_congr' fun v ↦ ?_
  simp only [Set.Nonempty, Set.mem_inter_iff, mem_inBall_iff]
  exact ⟨fun ⟨s, hs1, hs2⟩ ↦ ⟨s, hs2, hs1⟩, fun ⟨s, hs1, hs2⟩ ↦ ⟨s, hs2, hs1⟩⟩

/-- `Set.univ` is `t`-dominating in every digraph. -/
@[simp]
theorem isDistDominatingSet_univ (D : Digraph V) (t : ℕ) :
    IsDistDominatingSet D t Set.univ := fun v ↦
  ⟨v, self_mem_inBall D t v, Set.mem_univ v⟩

/-- The empty set is `t`-dominating in `D` if and only if `V` is empty. -/
@[simp]
theorem isDistDominatingSet_empty_iff (D : Digraph V) (t : ℕ) :
    IsDistDominatingSet D t ∅ ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_⟩, fun _ v ↦ isEmptyElim v⟩
  obtain ⟨_, _, hmem⟩ := h v
  exact hmem

/-- Supersets of a `t`-dominating set are `t`-dominating. -/
theorem IsDistDominatingSet.mono {D : Digraph V} {t : ℕ} {S T : Set V}
    (hS : IsDistDominatingSet D t S) (hST : S ⊆ T) : IsDistDominatingSet D t T := fun v ↦
  let ⟨s, hs1, hs2⟩ := hS v
  ⟨s, hs1, hST hs2⟩

/-- Increasing the radius preserves directed `t`-domination. -/
theorem IsDistDominatingSet.mono_radius {D : Digraph V} {t₁ t₂ : ℕ} {S : Set V}
    (hS : IsDistDominatingSet D t₁ S) (ht : t₁ ≤ t₂) : IsDistDominatingSet D t₂ S := fun v ↦
  let ⟨s, hs1, hs2⟩ := hS v
  ⟨s, inBall_mono_radius D ht v hs1, hs2⟩

/-- Adding directed arcs preserves directed `t`-domination. -/
theorem IsDistDominatingSet.of_le {D E : Digraph V} {t : ℕ} {S : Set V}
    (hS : IsDistDominatingSet D t S) (hDE : D ≤ E) : IsDistDominatingSet E t S := fun v ↦
  let ⟨s, hs1, hs2⟩ := hS v
  ⟨s, inBall_mono hDE t v hs1, hs2⟩

/-- Digraph isomorphisms preserve and reflect `t`-dominating sets. -/
theorem Iso.isDistDominatingSet_image_iff {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (t : ℕ) (S : Set V) :
    IsDistDominatingSet E t (φ '' S) ↔ IsDistDominatingSet D t S := by
  simp only [isDistDominatingSet_iff]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩, hle⟩ := h (φ v)
    exact ⟨s, hs, (φ.edist_eq s v).symm.trans_le hle⟩
  · obtain ⟨u, rfl⟩ := φ.surjective w
    obtain ⟨s, hs, hle⟩ := h u
    exact ⟨φ s, ⟨s, hs, rfl⟩, (φ.edist_eq s u).trans_le hle⟩

/-- **Disjoint-ball packing lower bound for `t`-domination**: if a finite subset `A : Finset V`
has pairwise disjoint closed in-balls `inBall D t v` (`v ∈ A`), then every finite `t`-dominating
set `S : Finset V` satisfies `A.card ≤ S.card`. -/
theorem IsDistDominatingSet.card_le_of_pairwise_disjoint_inBall {D : Digraph V}
    {t : ℕ} {A S : Finset V} (hS : IsDistDominatingSet D t (S : Set V))
    (hdisj : (A : Set V).PairwiseDisjoint (inBall D t)) : A.card ≤ S.card := by
  classical
  have hf : ∀ v : V, ∃ s : V, (v ∈ A → s ∈ S ∧ s ∈ inBall D t v) := fun v ↦ by
    by_cases hv : v ∈ A
    · obtain ⟨s, hs1, hs2⟩ := hS v
      exact ⟨s, fun _ ↦ ⟨Finset.mem_coe.mp hs2, hs1⟩⟩
    · exact ⟨v, fun h ↦ absurd h hv⟩
  choose f hf_spec using hf
  refine Finset.card_le_card_of_injOn f (fun v hv ↦ (hf_spec v hv).1) fun u hu v hv heq ↦ ?_
  by_contra hne
  have hdis := hdisj hu hv hne
  exact Set.disjoint_left.mp hdis (hf_spec u hu).2 (heq ▸ (hf_spec v hv).2)

/-- The **directed `t`-domination number** `γ_t(D)` of a digraph `D`, defined as the minimum
cardinality of a finite directed `t`-dominating finset in `D` (taking `0` if none exists). -/
@[expose]
noncomputable def distDomNum (D : Digraph V) (t : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset V, IsDistDominatingSet D t (S : Set V) ∧ S.card = k}

/-- Definitional unfolding of `Digraph.distDomNum`. -/
lemma distDomNum_def (D : Digraph V) (t : ℕ) :
    distDomNum D t =
      sInf {k | ∃ S : Finset V, IsDistDominatingSet D t (S : Set V) ∧ S.card = k} := rfl

/-- Every finite digraph admits a `t`-dominating finset realizing `distDomNum D t`. -/
theorem exists_isDistDominatingSet_card_eq_distDomNum [Finite V] (D : Digraph V) (t : ℕ) :
    ∃ S : Finset V, IsDistDominatingSet D t (S : Set V) ∧ S.card = distDomNum D t := by
  have := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, IsDistDominatingSet D t (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

/-- The `t`-domination number of `D` is at most the cardinality of any `t`-dominating finset. -/
theorem distDomNum_le_of_isDistDominatingSet {D : Digraph V} {t : ℕ} {S : Finset V}
    (hS : IsDistDominatingSet D t (S : Set V)) : distDomNum D t ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- Lower bound on `distDomNum D t` from a uniform lower bound on all `t`-dominating sets. -/
theorem le_distDomNum_of_forall_le [Finite V] {D : Digraph V} {t m : ℕ}
    (h : ∀ S : Finset V, IsDistDominatingSet D t (S : Set V) → m ≤ S.card) :
    m ≤ distDomNum D t := by
  obtain ⟨S, hS, hcard⟩ := exists_isDistDominatingSet_card_eq_distDomNum D t
  exact hcard ▸ h S hS

/-- Disjoint-ball packing lower bound on `distDomNum D t`. -/
theorem card_le_distDomNum_of_pairwise_disjoint_inBall [Finite V]
    {D : Digraph V} {t : ℕ} {A : Finset V}
    (hdisj : (A : Set V).PairwiseDisjoint (inBall D t)) : A.card ≤ distDomNum D t :=
  le_distDomNum_of_forall_le fun _ hS ↦ hS.card_le_of_pairwise_disjoint_inBall hdisj

/-- Digraph isomorphisms preserve the directed `t`-domination number. -/
theorem Iso.distDomNum_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (t : ℕ) : distDomNum D t = distDomNum E t :=
  sInf_finset_card_eq_of_equiv φ.toEquiv fun S ↦ Iso.isDistDominatingSet_image_iff φ t S

end DistDomination

section IdentifyingCodes

variable {V W : Type*}

/-- The `t`-identifying set `ID_S^{(t)}(v) = B_t^-(v) ∩ S` of a vertex `v` in `D` relative to
`S : Set V`. -/
@[expose]
def identifyingSet (D : Digraph V) (t : ℕ) (S : Set V) (v : V) : Set V :=
  inBall D t v ∩ S

/-- Definitional unfolding of `Digraph.identifyingSet`. -/
lemma identifyingSet_def (D : Digraph V) (t : ℕ) (S : Set V) (v : V) :
    identifyingSet D t S v = inBall D t v ∩ S := rfl

/-- Membership characterization for `Digraph.identifyingSet`. -/
@[simp, grind =]
theorem mem_identifyingSet_iff {D : Digraph V} {t : ℕ} {S : Set V} {u v : V} :
    u ∈ identifyingSet D t S v ↔ D.edist u v ≤ t ∧ u ∈ S := Iff.rfl

/-- Intersecting a larger `t`-identifying set with `S` recovers the `t`-identifying set in `S`. -/
theorem identifyingSet_inter_eq {D : Digraph V} {t : ℕ} {S T : Set V}
    (hST : S ⊆ T) (v : V) :
    identifyingSet D t T v ∩ S = identifyingSet D t S v := by
  ext u
  simp only [Set.mem_inter_iff, mem_identifyingSet_iff]
  exact ⟨fun ⟨⟨hd, _⟩, huS⟩ ↦ ⟨hd, huS⟩, fun ⟨hd, huS⟩ ↦ ⟨⟨hd, hST huS⟩, huS⟩⟩

/-- A subset `S : Set V` is a *directed `t`-identifying code* of `D` if every vertex has a
nonempty `t`-identifying set and distinct vertices have distinct `t`-identifying sets. -/
@[expose]
def IsIdentifyingCode (D : Digraph V) (t : ℕ) (S : Set V) : Prop :=
  (∀ v : V, (identifyingSet D t S v).Nonempty) ∧
    ∀ ⦃u v : V⦄, identifyingSet D t S u = identifyingSet D t S v → u = v

/-- Definitional unfolding of `Digraph.IsIdentifyingCode`. -/
lemma isIdentifyingCode_def (D : Digraph V) (t : ℕ) (S : Set V) :
    IsIdentifyingCode D t S =
      ((∀ v : V, (identifyingSet D t S v).Nonempty) ∧
        ∀ ⦃u v : V⦄, identifyingSet D t S u = identifyingSet D t S v → u = v) := rfl

/-- Characterization of `Digraph.IsIdentifyingCode` via nonemptiness and pairwise
separation. -/
@[grind =]
theorem isIdentifyingCode_iff {D : Digraph V} {t : ℕ} {S : Set V} :
    IsIdentifyingCode D t S ↔
      (∀ v : V, (identifyingSet D t S v).Nonempty) ∧
        Pairwise fun u v ↦ identifyingSet D t S u ≠ identifyingSet D t S v := by
  rw [isIdentifyingCode_def]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h u v huv heq ↦ huv (h heq), fun h u v heq ↦ by_contra fun huv ↦ h huv heq⟩

/-- Every `t`-identifying code is a `t`-dominating set. -/
theorem IsIdentifyingCode.isDistDominatingSet {D : Digraph V} {t : ℕ} {S : Set V}
    (hS : IsIdentifyingCode D t S) : IsDistDominatingSet D t S := hS.1

/-- Supersets of a `t`-identifying code are `t`-identifying codes. -/
theorem IsIdentifyingCode.mono {D : Digraph V} {t : ℕ} {S T : Set V}
    (hS : IsIdentifyingCode D t S) (hST : S ⊆ T) : IsIdentifyingCode D t T := by
  refine ⟨fun v ↦ ?_, fun u v heq ↦ ?_⟩
  · obtain ⟨s, hs1, hs2⟩ := hS.1 v
    exact ⟨s, hs1, hST hs2⟩
  · apply hS.2
    rw [← identifyingSet_inter_eq hST u, ← identifyingSet_inter_eq hST v, heq]

/-- `Set.univ` is a `t`-identifying code of `D` if and only if no two distinct vertices share the
same closed `t`-in-ball. -/
theorem isIdentifyingCode_univ_iff (D : Digraph V) (t : ℕ) :
    IsIdentifyingCode D t Set.univ ↔ ∀ ⦃u v : V⦄, inBall D t u = inBall D t v → u = v := by
  simp only [isIdentifyingCode_def, identifyingSet_def, Set.inter_univ]
  exact and_iff_right fun v ↦ ⟨v, self_mem_inBall D t v⟩

/-- A digraph `D` is *`t`-identifiable* if it admits at least one `t`-identifying code. -/
@[expose]
def IsIdentifiable (D : Digraph V) (t : ℕ) : Prop :=
  ∃ S : Set V, IsIdentifyingCode D t S

/-- Definitional unfolding of `Digraph.IsIdentifiable`. -/
lemma isIdentifiable_def (D : Digraph V) (t : ℕ) :
    IsIdentifiable D t = ∃ S : Set V, IsIdentifyingCode D t S := rfl

/-- A digraph is `t`-identifiable if and only if `Set.univ` is a `t`-identifying code
(no `t`-twins). -/
theorem isIdentifiable_iff_forall_inBall_eq_imp_eq (D : Digraph V) (t : ℕ) :
    IsIdentifiable D t ↔ ∀ ⦃u v : V⦄, inBall D t u = inBall D t v → u = v := by
  rw [← isIdentifyingCode_univ_iff]
  exact ⟨fun ⟨_, hS⟩ ↦ hS.mono (Set.subset_univ _), fun h ↦ ⟨Set.univ, h⟩⟩

/-- Digraph isomorphisms preserve and reflect `t`-identifying sets. -/
theorem Iso.image_identifyingSet {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (t : ℕ) (S : Set V) (v : V) :
    φ '' identifyingSet D t S v = identifyingSet E t (φ '' S) (φ v) := by
  rw [identifyingSet, identifyingSet, ← Iso.image_inBall φ t v, Set.image_inter φ.injective]

/-- Digraph isomorphisms preserve and reflect `t`-identifying codes. -/
theorem Iso.isIdentifyingCode_image_iff {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (t : ℕ) (S : Set V) :
    IsIdentifyingCode E t (φ '' S) ↔ IsIdentifyingCode D t S := by
  refine ⟨fun ⟨hne, hinj⟩ ↦ ⟨fun v ↦ ?_, fun u v heq ↦ ?_⟩,
    fun ⟨hne, hinj⟩ ↦ ⟨fun w ↦ ?_, fun x y heq ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := hne (φ v)
    rw [← Iso.image_identifyingSet φ t S v] at hw
    obtain ⟨s, hs, _⟩ := hw
    exact ⟨s, hs⟩
  · have himg :
        identifyingSet E t (φ '' S) (φ u) = identifyingSet E t (φ '' S) (φ v) := by
      rw [← Iso.image_identifyingSet φ t S u, ← Iso.image_identifyingSet φ t S v, heq]
    exact φ.injective (hinj himg)
  · obtain ⟨v, rfl⟩ := φ.surjective w
    obtain ⟨s, hs⟩ := hne v
    exact ⟨φ s, by rw [← Iso.image_identifyingSet φ t S v]; exact ⟨s, hs, rfl⟩⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    rw [← Iso.image_identifyingSet φ t S u, ← Iso.image_identifyingSet φ t S v] at heq
    exact congrArg φ (hinj (Set.image_injective.mpr φ.injective heq))

/-- Digraph isomorphisms preserve and reflect `t`-identifiability. -/
theorem Iso.isIdentifiable_iff {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (t : ℕ) : IsIdentifiable D t ↔ IsIdentifiable E t := by
  rw [isIdentifiable_iff_forall_inBall_eq_imp_eq, isIdentifiable_iff_forall_inBall_eq_imp_eq]
  refine ⟨fun h x y heq ↦ ?_, fun h u v heq ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    rw [← Iso.image_inBall φ t u, ← Iso.image_inBall φ t v] at heq
    exact congrArg φ (h (Set.image_injective.mpr φ.injective heq))
  · exact φ.injective (h (by rw [← Iso.image_inBall φ t u, ← Iso.image_inBall φ t v, heq]))

/-- The minimum cardinality of a finite `t`-identifying code of a digraph `D` (taking `0` if
no finite `t`-identifying code exists). -/
@[expose]
noncomputable def identCodeNum (D : Digraph V) (t : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset V, IsIdentifyingCode D t (S : Set V) ∧ S.card = k}

/-- Definitional unfolding of `Digraph.identCodeNum`. -/
lemma identCodeNum_def (D : Digraph V) (t : ℕ) :
    identCodeNum D t =
      sInf {k | ∃ S : Finset V, IsIdentifyingCode D t (S : Set V) ∧ S.card = k} := rfl

/-- When a finite digraph `D` is `t`-identifiable, there exists a `t`-identifying code of
cardinality `identCodeNum D t`. -/
theorem IsIdentifiable.exists_finset_card_eq_identCodeNum [Finite V] {D : Digraph V}
    {t : ℕ} (hD : IsIdentifiable D t) :
    ∃ S : Finset V, IsIdentifyingCode D t (S : Set V) ∧ S.card = identCodeNum D t := by
  have := Fintype.ofFinite V
  have huniv : IsIdentifyingCode D t ((Finset.univ : Finset V) : Set V) := by
    rw [Finset.coe_univ, isIdentifyingCode_univ_iff]
    exact (isIdentifiable_iff_forall_inBall_eq_imp_eq D t).mp hD
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, IsIdentifyingCode D t (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, huniv, Finset.card_univ⟩

/-- The `t`-identifying code number is at most the cardinality of any finite `t`-identifying
code. -/
theorem identCodeNum_le_of_isIdentifyingCode {D : Digraph V} {t : ℕ} {S : Finset V}
    (hS : IsIdentifyingCode D t (S : Set V)) : identCodeNum D t ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- Lower bound on `identCodeNum D t` when `D` is `t`-identifiable. -/
theorem IsIdentifiable.le_identCodeNum_of_forall_le [Finite V] {D : Digraph V}
    {t m : ℕ} (hD : IsIdentifiable D t)
    (h : ∀ S : Finset V, IsIdentifyingCode D t (S : Set V) → m ≤ S.card) :
    m ≤ identCodeNum D t := by
  obtain ⟨S, hS, hcard⟩ := hD.exists_finset_card_eq_identCodeNum
  exact hcard ▸ h S hS

/-- When `D` is `t`-identifiable, `distDomNum D t ≤ identCodeNum D t`. -/
theorem IsIdentifiable.distDomNum_le_identCodeNum [Finite V] {D : Digraph V} {t : ℕ}
    (hD : IsIdentifiable D t) : distDomNum D t ≤ identCodeNum D t := by
  obtain ⟨S, hS, hcard⟩ := hD.exists_finset_card_eq_identCodeNum
  exact (distDomNum_le_of_isDistDominatingSet hS.isDistDominatingSet).trans_eq hcard

/-- Digraph isomorphisms preserve `Digraph.identCodeNum`. -/
theorem Iso.identCodeNum_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (t : ℕ) : identCodeNum D t = identCodeNum E t :=
  sInf_finset_card_eq_of_equiv φ.toEquiv fun S ↦ Iso.isIdentifyingCode_image_iff φ t S

end IdentifyingCodes

section DirectedResolvingSets

variable {V W : Type*}

/-- A subset `S : Set V` is a *directed resolving set* of `D` if every pair of distinct vertices
`u ≠ v` is distinguished by its directed distance `D.edist s u ≠ D.edist s v` from some
`s ∈ S`. -/
@[expose]
def IsDirectedResolvingSet (D : Digraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ s ∈ S, D.edist s u ≠ D.edist s v

/-- Definitional unfolding of `Digraph.IsDirectedResolvingSet`. -/
lemma isDirectedResolvingSet_def (D : Digraph V) (S : Set V) :
    IsDirectedResolvingSet D S = ∀ ⦃u v : V⦄, u ≠ v → ∃ s ∈ S, D.edist s u ≠ D.edist s v :=
  rfl

/-- Contrapositive characterization of `Digraph.IsDirectedResolvingSet`. -/
theorem isDirectedResolvingSet_iff (D : Digraph V) (S : Set V) :
    IsDirectedResolvingSet D S ↔ ∀ ⦃u v : V⦄, (∀ s ∈ S, D.edist s u = D.edist s v) → u = v :=
  ⟨fun h u v heq ↦ by_contra fun huv ↦ let ⟨s, hs, hne⟩ := h huv; hne (heq s hs),
   fun h u v huv ↦ by_contra fun hne ↦ by push Not at hne; exact huv (h hne)⟩

/-- In a strongly connected digraph, `IsDirectedResolvingSet` can be checked using finite directed
distances `D.dist`. -/
theorem IsStronglyConnected.isDirectedResolvingSet_iff_dist {D : Digraph V}
    (hD : D.IsStronglyConnected) (S : Set V) :
    IsDirectedResolvingSet D S ↔ ∀ ⦃u v : V⦄, u ≠ v → ∃ s ∈ S, D.dist s u ≠ D.dist s v := by
  refine forall₃_congr fun u v _ ↦ exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rw [← hD.natCast_dist_eq_edist s u, ← hD.natCast_dist_eq_edist s v, Nat.cast_injective.ne_iff]

/-- Supersets of a directed resolving set are directed resolving sets. -/
theorem IsDirectedResolvingSet.mono {D : Digraph V} {S T : Set V}
    (hS : IsDirectedResolvingSet D S) (hST : S ⊆ T) : IsDirectedResolvingSet D T :=
  fun _ _ huv ↦
    let ⟨s, hs, hne⟩ := hS huv
    ⟨s, hST hs, hne⟩

/-- `Set.univ` is always a directed resolving set. -/
@[simp]
theorem isDirectedResolvingSet_univ (D : Digraph V) :
    IsDirectedResolvingSet D Set.univ :=
  fun u v huv ↦ ⟨u, Set.mem_univ u, by simp [(Digraph.edist_pos_of_ne huv).ne]⟩

/-- Digraph isomorphisms preserve and reflect directed resolving sets. -/
theorem Iso.isDirectedResolvingSet_image_iff {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (S : Set V) :
    IsDirectedResolvingSet E (φ '' S) ↔ IsDirectedResolvingSet D S := by
  refine ⟨fun h u v huv ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩, hne⟩ := h (φ.injective.ne huv)
    exact ⟨s, hs, by simpa [φ.edist_eq] using hne⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    obtain ⟨s, hs, hne⟩ := h (fun heq ↦ hxy (congrArg φ heq))
    exact ⟨φ s, ⟨s, hs, rfl⟩, by simpa [φ.edist_eq] using hne⟩

/-- The *directed metric dimension* of a digraph `D`, defined as the minimum cardinality
of a finite directed resolving set of `D` (taking `0` if none exists). -/
@[expose]
noncomputable def directedMetricDim (D : Digraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsDirectedResolvingSet D (S : Set V) ∧ S.card = k}

/-- Definitional unfolding of `Digraph.directedMetricDim`. -/
lemma directedMetricDim_def (D : Digraph V) :
    directedMetricDim D =
      sInf {k | ∃ S : Finset V, IsDirectedResolvingSet D (S : Set V) ∧ S.card = k} := rfl

/-- Every finite digraph admits a directed resolving finset realizing `directedMetricDim D`. -/
theorem exists_finset_card_eq_directedMetricDim [Finite V] (D : Digraph V) :
    ∃ S : Finset V, IsDirectedResolvingSet D (S : Set V) ∧ S.card = directedMetricDim D := by
  have := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, IsDirectedResolvingSet D (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

/-- The directed metric dimension is at most the cardinality of any directed resolving finset. -/
theorem directedMetricDim_le_of_isDirectedResolvingSet {D : Digraph V} {S : Finset V}
    (hS : IsDirectedResolvingSet D (S : Set V)) : directedMetricDim D ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- Lower bound on `directedMetricDim D` from a uniform lower bound on resolving finsets. -/
theorem le_directedMetricDim_of_forall_le [Finite V] {D : Digraph V} {m : ℕ}
    (h : ∀ S : Finset V, IsDirectedResolvingSet D (S : Set V) → m ≤ S.card) :
    m ≤ directedMetricDim D := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_directedMetricDim D
  exact hcard ▸ h S hS

/-- Digraph isomorphisms preserve directed metric dimension. -/
theorem Iso.directedMetricDim_eq {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : directedMetricDim D = directedMetricDim E :=
  sInf_finset_card_eq_of_equiv φ.toEquiv fun S ↦ Iso.isDirectedResolvingSet_image_iff φ S

end DirectedResolvingSets

section Witnesses

/-- Positive and negative witnesses on `Fin 3` and `Fin 2`: the directed `3`-cycle
`0 → 1 → 2 → 0` is `1`-identifiable (with `{0}` as a `2`-dominating and directed resolving set),
whereas the complete looped digraph `⊤` on `Fin 2` is not `1`-identifiable. -/
theorem exists_identifyingCode_and_resolving_witness :
    (∃ D : Digraph (Fin 3),
      IsIdentifiable D 1 ∧ IsDistDominatingSet D 2 ({0} : Set (Fin 3)) ∧
      IsDirectedResolvingSet D ({0} : Set (Fin 3))) ∧
      ¬ IsIdentifiable (⊤ : Digraph (Fin 2)) 1 := by
  let D : Digraph (Fin 3) := Digraph.cycleFinThree
  have h01 : D.edist 0 1 = 1 :=
    Digraph.edist_eq_one_of_adj_of_ne (by simp [D]) (by decide)
  have h12 : D.edist 1 2 = 1 :=
    Digraph.edist_eq_one_of_adj_of_ne (by simp [D]) (by decide)
  have h02 : D.edist 0 2 = 2 := by
    refine le_antisymm ?_ ?_
    · calc D.edist 0 2 ≤ D.edist 0 1 + D.edist 1 2 := D.edist_triangle 0 1 2
        _ = 2 := by rw [h01, h12]; norm_num
    · by_contra hlt
      have hle1 : D.edist 0 2 ≤ 1 := Order.le_of_lt_add_one (lt_of_not_ge hlt)
      rcases edist_le_one_iff_eq_or_adj.mp hle1 with h02_eq | hadj
      · exact absurd h02_eq (by decide)
      · simp [D] at hadj
  have hdom : IsDistDominatingSet D 2 ({0} : Set (Fin 3)) := by
    rw [isDistDominatingSet_iff]
    intro v
    refine ⟨0, Set.mem_singleton 0, ?_⟩
    fin_cases v
    · simp
    · simp [h01]
    · simp [h02]
  have hres : IsDirectedResolvingSet D ({0} : Set (Fin 3)) := by
    intro u v huv
    refine ⟨0, Set.mem_singleton 0, ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all
  have hid : IsIdentifiable D 1 := by
    rw [isIdentifiable_iff_forall_inBall_eq_imp_eq]
    intro u v heq
    have hu : u ∈ inBall D 1 v := heq ▸ self_mem_inBall D 1 u
    have hv : v ∈ inBall D 1 u := heq.symm ▸ self_mem_inBall D 1 v
    rw [inBall_one, Digraph.mem_closedInNeighborhood_iff] at hu hv
    fin_cases u <;> fin_cases v <;> simp_all [D]
  have htop : ¬ IsIdentifiable (⊤ : Digraph (Fin 2)) 1 := by
    rw [isIdentifiable_iff_forall_inBall_eq_imp_eq]
    intro h
    have h01_ball :
        inBall (⊤ : Digraph (Fin 2)) 1 0 = inBall (⊤ : Digraph (Fin 2)) 1 1 := by
      rw [inBall_one, inBall_one, Digraph.closedInNeighborhood_top,
        Digraph.closedInNeighborhood_top]
    exact Fin.zero_ne_one (h h01_ball)
  exact ⟨⟨D, hid, hdom, hres⟩, htop⟩

end Witnesses

end Digraph
