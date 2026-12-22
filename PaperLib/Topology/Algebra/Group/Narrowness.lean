/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Algebra.Group.OmegaBounded
public import PaperLib.Topology.Cardinal.Tightness

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Zorn

/-!
# $\kappa$-Narrow Topological Groups and the Index of Narrowness

This module develops Arhangel'skii's $\kappa$-narrow topological groups
(`TopologicalGroup.IsNarrow`) and the index of narrowness $ib(G)$
(`TopologicalGroup.indexOfNarrowness`), together with their additive counterparts in
`TopologicalAddGroup`, connecting them to Guran's $\tau$-boundedness
(`TopologicalGroup.IsBoundedBelow`) and $\omega$-boundedness (`TopologicalGroup.IsOmegaBounded`).
All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `TopologicalGroup.IsNarrow` (and `TopologicalAddGroup.IsNarrow`): a group $G$ with a topology is
  $\kappa$-narrow if every neighborhood $U$ of the identity admits a subset $S \subseteq G$ of
  cardinality at most $\kappa$ with $U S = G$.
- `TopologicalGroup.indexOfNarrowness` (and `TopologicalAddGroup.indexOfNarrowness`): the index
  of narrowness $ib(G)$, defined as the least infinite cardinal $\kappa \ge \aleph_0$ for which
  $G$ is $\kappa$-narrow.

## Main results

- `TopologicalGroup.isNarrow_iff_isBoundedBelow_succ`,
  `TopologicalGroup.isNarrow_aleph0_iff_isOmegaBounded`,
  `TopologicalGroup.indexOfNarrowness_eq_aleph0_iff_isOmegaBounded`: equivalence of
  $\kappa$-narrowness with $\mathrm{succ}(\kappa)$-boundedness and of $\aleph_0$-narrowness with
  $\omega$-boundedness.
- `TopologicalGroup.indexOfNarrowness_of_discreteTopology`,
  `TopologicalGroup.indexOfNarrowness_of_compactSpace`: exact values on discrete and compact
  topological groups.
- `TopologicalGroup.IsNarrow.of_continuous_surjective`, `TopologicalGroup.IsNarrow.subgroup`,
  `TopologicalGroup.IsNarrow.prod`, `TopologicalGroup.indexOfNarrowness_prod_eq`,
  `ContinuousMulEquiv.isNarrow_iff`, `ContinuousMulEquiv.indexOfNarrowness_eq`: permanence under
  continuous surjective homomorphisms, subgroups, binary products, and topological group
  isomorphisms.
- `TopologicalGroup.indexOfNarrowness_le_max_aleph0_cellularity`,
  `TopologicalGroup.indexOfNarrowness_le_max_aleph0_lindelofDegree`,
  `TopologicalGroup.indexOfNarrowness_le_max_aleph0_topologicalDensity`: upper bounds by
  cellularity, Lindelöf degree, and topological density.
- `TopologicalGroup.topologicalWeight_le_spaceCharacter_mul_indexOfNarrowness` and the equalities
  $\max(\aleph_0, w(G)) = \max(\aleph_0, \chi(G)) \cdot ib(G) = \max(\aleph_0, \chi(G)) \cdot d(G)
  = \max(\aleph_0, \chi(G)) \cdot l(G)$: Arhangel'skii's weight–character–narrowness theorem and
  its density and Lindelöf variants.
- Concrete witnesses on $\mathbb{R}$, `UnitAddCircle`, `Multiplicative ℝ`, and discrete
  $\mathbb{R}$.

## References

- A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis
  Studies in Mathematics, Atlantis Press, 2008, doi:10.2991/978-94-91216-35-0.
- A. V. Arkhangel'skij, *Cardinal invariants of topological groups. Imbeddings and condensations*,
  Soviet Mathematics. Doklady **20** (1979), 783–787 (Zbl 0476.54001).
- M. Sanchis and M. Tkachenko, *Totally Lindelöf and totally $\omega$-narrow paratopological
  groups*, Topology and its Applications **155** (2007), no. 4, 322–334,
  doi:10.1016/j.topol.2007.05.017.
* Tarun Kumar Chauhan, Varun Jindal, *Cardinal Functions, Bornologies and Strong Whitney
  convergence*, arXiv:2202.02023 (2022) (source licensed under CC BY 4.0).

## Tags

topological group, narrow group, index of narrowness, cardinal invariant, weight, character
-/

public section

open Filter Set Topology TopologicalSpace
open scoped Cardinal Pointwise

universe u

namespace TopologicalGroup

section PrivateHelpers

private lemma lindelofDegree_ne_zero_of_nonempty {X : Type u} [TopologicalSpace X] [Nonempty X] :
    lindelofDegree X ≠ 0 := by
  intro h0
  obtain ⟨𝒱, -, h𝒱card, h𝒱cov⟩ := lindelofDegree_spec (Set.isOpenCover_singleton_univ X)
  obtain ⟨V, hV𝒱, -⟩ := Set.mem_sUnion.mp (h𝒱cov.symm ▸ Set.mem_univ (Classical.arbitrary X))
  exact (Cardinal.mk_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (h𝒱card.trans_eq h0))).false
    ⟨V, hV𝒱⟩

@[to_additive]
private lemma exists_symm_open_nhds_one_mul_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ (∀ ⦃x : G⦄, x ∈ V → x⁻¹ ∈ V) ∧ V * V ⊆ U := by
  obtain ⟨W, hWo, h1W, hWW⟩ := exists_open_nhds_one_mul_subset hU
  exact ⟨W ∩ W⁻¹, hWo.inter hWo.inv, ⟨h1W, by rw [Set.mem_inv, inv_one]; exact h1W⟩,
    fun _ hx ↦ ⟨hx.2, by rw [Set.mem_inv, inv_inv]; exact hx.1⟩,
    (Set.mul_subset_mul Set.inter_subset_left Set.inter_subset_left).trans hWW⟩

end PrivateHelpers

section Definitions

/-- A topological group $G$ is *$\kappa$-narrow* if for every neighborhood $U$ of the identity $1$
there exists a subset $S \subseteq G$ of cardinality at most $\kappa$ such that every $x \in G$
can be written as $x = u s$ with $u \in U$ and $s \in S$. -/
@[to_additive TopologicalAddGroup.IsNarrow
  /-- An additive topological group $G$ is *$\kappa$-narrow* if for every neighborhood $U$ of $0$
  there exists a subset $S \subseteq G$ of cardinality at most $\kappa$ such that every $x \in G$
  can be written as $x = u + s$ with $u \in U$ and $s \in S$. -/]
def IsNarrow (κ : Cardinal.{u}) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : Set G, U ∈ 𝓝 (1 : G) → ∃ S : Set G, #S ≤ κ ∧ ∀ x : G, ∃ u ∈ U, ∃ s ∈ S, x = u * s

/-- Definitional expansion of `TopologicalGroup.IsNarrow`. -/
@[to_additive TopologicalAddGroup.isNarrow_def
  /-- Definitional expansion of `TopologicalAddGroup.IsNarrow`. -/]
lemma isNarrow_def (κ : Cardinal.{u}) (G : Type u) [Group G] [TopologicalSpace G] :
    IsNarrow κ G =
      (∀ U : Set G, U ∈ 𝓝 (1 : G) →
        ∃ S : Set G, #S ≤ κ ∧ ∀ x : G, ∃ u ∈ U, ∃ s ∈ S, x = u * s) := by
  rfl

/-- Equivalence characterization of `TopologicalGroup.IsNarrow`. -/
@[to_additive (attr := simp, grind =) TopologicalAddGroup.isNarrow_iff
  /-- Equivalence characterization of `TopologicalAddGroup.IsNarrow`. -/]
theorem isNarrow_iff {κ : Cardinal.{u}} {G : Type u} [Group G] [TopologicalSpace G] :
    IsNarrow κ G ↔
      ∀ U : Set G, U ∈ 𝓝 (1 : G) → ∃ S : Set G, #S ≤ κ ∧ ∀ x : G, ∃ u ∈ U, ∃ s ∈ S, x = u * s :=
  Iff.rfl

/-- A topological group $G$ is $\kappa$-narrow if and only if every open neighborhood $U$ of $1$
admits a subset $S \subseteq G$ of cardinality at most $\kappa$ with
$\forall x \in G,\, \exists u \in U,\, \exists s \in S,\, x = u s$. -/
@[to_additive TopologicalAddGroup.isNarrow_iff_isOpen
  /-- An additive topological group $G$ is $\kappa$-narrow if and only if every open neighborhood
  $U$ of $0$ admits a subset $S \subseteq G$ of cardinality at most $\kappa$ with
  $\forall x \in G,\, \exists u \in U,\, \exists s \in S,\, x = u + s$. -/]
theorem isNarrow_iff_isOpen {κ : Cardinal.{u}} {G : Type u} [Group G] [TopologicalSpace G] :
    IsNarrow κ G ↔
      ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
        ∃ S : Set G, #S ≤ κ ∧ ∀ x : G, ∃ u ∈ U, ∃ s ∈ S, x = u * s := by
  refine ⟨fun h U hUo h1U ↦ h U (hUo.mem_nhds h1U), fun h U hU ↦ ?_⟩
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
  obtain ⟨S, hS, hcov⟩ := h V hVo h1V
  refine ⟨S, hS, fun x ↦ ?_⟩
  obtain ⟨v, hvV, s, hsS, rfl⟩ := hcov x
  exact ⟨v, hVU hvV, s, hsS, rfl⟩

/-- Monotonicity of `TopologicalGroup.IsNarrow` in the cardinal bound $\kappa$. -/
@[to_additive /-- Monotonicity of `TopologicalAddGroup.IsNarrow` in the cardinal bound
$\kappa$. -/]
theorem IsNarrow.mono {κ₁ κ₂ : Cardinal.{u}} {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsNarrow κ₁ G) (hκ : κ₁ ≤ κ₂) : IsNarrow κ₂ G := fun U hU ↦ by
  obtain ⟨S, hS, hcov⟩ := hG U hU
  exact ⟨S, hS.trans hκ, hcov⟩

/-- Under `[IsTopologicalGroup G]`, $\kappa$-narrowness is equivalent to being bounded below
$\mathrm{succ}(\kappa)$ in the sense of `TopologicalGroup.IsBoundedBelow`. -/
@[to_additive TopologicalAddGroup.isNarrow_iff_isBoundedBelow_succ
  /-- Under `[IsTopologicalAddGroup G]`, $\kappa$-narrowness is equivalent to being bounded below
  $\mathrm{succ}(\kappa)$ in the sense of `TopologicalAddGroup.IsBoundedBelow`. -/]
theorem isNarrow_iff_isBoundedBelow_succ {κ : Cardinal.{u}} {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    IsNarrow κ G ↔ IsBoundedBelow (Order.succ κ) G := by
  rw [isNarrow_iff_isOpen, isBoundedBelow_iff]
  refine ⟨fun h U hUo h1U ↦ ?_, fun h U hUo h1U ↦ ?_⟩
  · obtain ⟨S, hS, hcov⟩ := h U⁻¹ hUo.inv (by rw [Set.mem_inv, inv_one]; exact h1U)
    refine ⟨(fun g : G ↦ g⁻¹) '' S,
      (Cardinal.mk_image_le.trans hS).trans_lt (Order.lt_succ κ),
      Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    obtain ⟨v, hvU, s, hsS, hxs⟩ := hcov x⁻¹
    refine Set.mem_iUnion₂.mpr ⟨s⁻¹, ⟨s, hsS, rfl⟩, v⁻¹, Set.mem_inv.mp hvU, ?_⟩
    change s⁻¹ * v⁻¹ = x
    rw [← mul_inv_rev, ← hxs, inv_inv]
  · obtain ⟨F, hF, hcov⟩ := h U⁻¹ hUo.inv (by rw [Set.mem_inv, inv_one]; exact h1U)
    refine ⟨(fun g : G ↦ g⁻¹) '' F, Cardinal.mk_image_le.trans (Order.le_of_lt_succ hF),
      fun x ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ x⁻¹) with ⟨g, hgF, v, hvU, hgv⟩
    refine ⟨v⁻¹, Set.mem_inv.mp hvU, g⁻¹, ⟨g, hgF, rfl⟩, ?_⟩
    rw [← mul_inv_rev]
    dsimp only at hgv
    change x = (g • v)⁻¹
    rw [hgv, inv_inv]

/-- Under `[IsTopologicalGroup G]`, $\aleph_0$-narrowness coincides with $\omega$-boundedness. -/
@[to_additive TopologicalAddGroup.isNarrow_aleph0_iff_isOmegaBounded
  /-- Under `[IsTopologicalAddGroup G]`, $\aleph_0$-narrowness coincides with
  $\omega$-boundedness. -/]
theorem isNarrow_aleph0_iff_isOmegaBounded {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsNarrow Cardinal.aleph0 G ↔ IsOmegaBounded G := by
  rw [isNarrow_iff_isBoundedBelow_succ, isOmegaBounded_iff_isBoundedBelow_aleph1,
    ← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]

/-- A discrete topological group $G$ is $\kappa$-narrow if and only if $\#G \le \kappa$. -/
@[to_additive TopologicalAddGroup.isNarrow_iff_le_of_discreteTopology
  /-- A discrete additive topological group $G$ is $\kappa$-narrow if and only if
  $\#G \le \kappa$. -/]
theorem isNarrow_iff_le_of_discreteTopology {κ : Cardinal.{u}} {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] : IsNarrow κ G ↔ #G ≤ κ := by
  refine ⟨fun h ↦ ?_, fun hκ U hU ↦ ?_⟩
  · obtain ⟨S, hS, hcov⟩ := h ({(1 : G)} : Set G) ((isOpen_discrete _).mem_nhds rfl)
    have hSuniv : S = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨u, hu, s, hs, rfl⟩ := hcov x
      rwa [Set.mem_singleton_iff.mp hu, one_mul]
    exact (Cardinal.mk_univ (α := G)).symm.trans_le (hSuniv ▸ hS)
  · exact ⟨Set.univ, (Cardinal.mk_univ (α := G)).trans_le hκ,
      fun x ↦ ⟨1, mem_of_mem_nhds hU, x, Set.mem_univ x, (one_mul x).symm⟩⟩

/-- Every compact topological group is $\aleph_0$-narrow. -/
@[to_additive /-- Every compact additive topological group is $\aleph_0$-narrow. -/]
theorem IsNarrow.of_compactSpace {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] : IsNarrow Cardinal.aleph0 G :=
  isNarrow_aleph0_iff_isOmegaBounded.mpr IsOmegaBounded.of_compactSpace

end Definitions

section IndexOfNarrowness

/-- The *index of narrowness* $ib(G)$ of a topological group $G$, defined as the least infinite
cardinal $\kappa \ge \aleph_0$ such that $G$ is $\kappa$-narrow. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness
  /-- The *index of narrowness* $ib(G)$ of an additive topological group $G$, defined as the least
  infinite cardinal $\kappa \ge \aleph_0$ such that $G$ is $\kappa$-narrow. -/]
noncomputable def indexOfNarrowness (G : Type u) [Group G] [TopologicalSpace G] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧ IsNarrow κ G}

/-- Definitional expansion of `TopologicalGroup.indexOfNarrowness`. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_def
  /-- Definitional expansion of `TopologicalAddGroup.indexOfNarrowness`. -/]
lemma indexOfNarrowness_def (G : Type u) [Group G] [TopologicalSpace G] :
    indexOfNarrowness G = sInf {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧ IsNarrow κ G} := by
  rfl

/-- The defining cardinal set for `TopologicalGroup.indexOfNarrowness` is bounded below. -/
@[to_additive TopologicalAddGroup.bddBelow_indexOfNarrowness_set
  /-- The defining cardinal set for `TopologicalAddGroup.indexOfNarrowness` is bounded below. -/]
theorem bddBelow_indexOfNarrowness_set (G : Type u) [Group G] [TopologicalSpace G] :
    BddBelow {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧ IsNarrow κ G} :=
  OrderBot.bddBelow _

/-- The defining cardinal set for `TopologicalGroup.indexOfNarrowness` is nonempty, witnessed by
$\max(\aleph_0, \#G)$. -/
@[to_additive TopologicalAddGroup.nonempty_indexOfNarrowness_set
  /-- The defining cardinal set for `TopologicalAddGroup.indexOfNarrowness` is nonempty,
  witnessed by $\max(\aleph_0, \#G)$. -/]
theorem nonempty_indexOfNarrowness_set (G : Type u) [Group G] [TopologicalSpace G] :
    {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧ IsNarrow κ G}.Nonempty :=
  ⟨max Cardinal.aleph0 #G, le_max_left _ _, fun _ hU ↦
    ⟨Set.univ, Cardinal.mk_univ.trans_le (le_max_right _ _),
      fun x ↦ ⟨1, mem_of_mem_nhds hU, x, Set.mem_univ x, (one_mul x).symm⟩⟩⟩

/-- The index of narrowness of any topological group is at least $\aleph_0$. -/
@[to_additive TopologicalAddGroup.aleph0_le_indexOfNarrowness
  /-- The index of narrowness of any additive topological group is at least $\aleph_0$. -/]
theorem aleph0_le_indexOfNarrowness (G : Type u) [Group G] [TopologicalSpace G] :
    Cardinal.aleph0 ≤ indexOfNarrowness G :=
  le_csInf (nonempty_indexOfNarrowness_set G) fun _ h ↦ h.1

/-- Every topological group $G$ is `indexOfNarrowness G`-narrow. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_spec
  /-- Every additive topological group $G$ is `indexOfNarrowness G`-narrow. -/]
lemma indexOfNarrowness_spec (G : Type u) [Group G] [TopologicalSpace G] :
    IsNarrow (indexOfNarrowness G) G :=
  (csInf_mem (nonempty_indexOfNarrowness_set G)).2

/-- Threshold characterization of `TopologicalGroup.indexOfNarrowness`:
$ib(G) \le \kappa$ if and only if $\aleph_0 \le \kappa$ and $G$ is $\kappa$-narrow. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_le_iff
  /-- Threshold characterization of `TopologicalAddGroup.indexOfNarrowness`:
  $ib(G) \le \kappa$ if and only if $\aleph_0 \le \kappa$ and $G$ is $\kappa$-narrow. -/]
theorem indexOfNarrowness_le_iff {G : Type u} [Group G] [TopologicalSpace G]
    {κ : Cardinal.{u}} :
    indexOfNarrowness G ≤ κ ↔ Cardinal.aleph0 ≤ κ ∧ IsNarrow κ G :=
  ⟨fun h ↦ ⟨(aleph0_le_indexOfNarrowness G).trans h, (indexOfNarrowness_spec G).mono h⟩,
    fun h ↦ csInf_le (bddBelow_indexOfNarrowness_set G) h⟩

/-- If $G$ is $\kappa$-narrow, then $ib(G) \le \max(\aleph_0, \kappa)$. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_le_max_aleph0
  /-- If $G$ is $\kappa$-narrow, then $ib(G) \le \max(\aleph_0, \kappa)$. -/]
theorem indexOfNarrowness_le_max_aleph0 {G : Type u} [Group G] [TopologicalSpace G]
    {κ : Cardinal.{u}} (hG : IsNarrow κ G) :
    indexOfNarrowness G ≤ max Cardinal.aleph0 κ :=
  indexOfNarrowness_le_iff.mpr ⟨le_max_left _ _, hG.mono (le_max_right _ _)⟩

/-- The index of narrowness of any topological group $G$ is at most $\max(\aleph_0, \#G)$. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_le_max_aleph0_mk
  /-- The index of narrowness of any additive topological group $G$ is at most
  $\max(\aleph_0, \#G)$. -/]
theorem indexOfNarrowness_le_max_aleph0_mk (G : Type u) [Group G] [TopologicalSpace G] :
    indexOfNarrowness G ≤ max Cardinal.aleph0 #G :=
  csInf_le (bddBelow_indexOfNarrowness_set G) ⟨le_max_left _ _, fun _ hU ↦
    ⟨Set.univ, Cardinal.mk_univ.trans_le (le_max_right _ _),
      fun x ↦ ⟨1, mem_of_mem_nhds hU, x, Set.mem_univ x, (one_mul x).symm⟩⟩⟩

/-- Under `[IsTopologicalGroup G]`, $ib(G) = \aleph_0$ if and only if $G$ is $\omega$-bounded. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_eq_aleph0_iff_isOmegaBounded
  /-- Under `[IsTopologicalAddGroup G]`, $ib(G) = \aleph_0$ if and only if $G$ is
  $\omega$-bounded. -/]
theorem indexOfNarrowness_eq_aleph0_iff_isOmegaBounded (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    indexOfNarrowness G = Cardinal.aleph0 ↔ IsOmegaBounded G := by
  rw [← isNarrow_aleph0_iff_isOmegaBounded]
  refine ⟨fun h ↦ h ▸ indexOfNarrowness_spec G, fun h ↦ ?_⟩
  exact le_antisymm (indexOfNarrowness_le_iff.mpr ⟨le_rfl, h⟩) (aleph0_le_indexOfNarrowness G)

/-- A discrete topological group $G$ has index of narrowness $ib(G) = \max(\aleph_0, \#G)$. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_of_discreteTopology
  /-- A discrete additive topological group $G$ has index of narrowness
  $ib(G) = \max(\aleph_0, \#G)$. -/]
theorem indexOfNarrowness_of_discreteTopology (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    indexOfNarrowness G = max Cardinal.aleph0 #G :=
  le_antisymm (indexOfNarrowness_le_max_aleph0_mk G)
    (max_le (aleph0_le_indexOfNarrowness G)
      (isNarrow_iff_le_of_discreteTopology.mp (indexOfNarrowness_spec G)))

/-- Every compact topological group has index of narrowness $\aleph_0$. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_of_compactSpace
  /-- Every compact additive topological group has index of narrowness $\aleph_0$. -/]
theorem indexOfNarrowness_of_compactSpace (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] :
    indexOfNarrowness G = Cardinal.aleph0 :=
  (indexOfNarrowness_eq_aleph0_iff_isOmegaBounded G).mpr IsOmegaBounded.of_compactSpace

end IndexOfNarrowness

section Permanence

/-- Continuous surjective group homomorphisms preserve $\kappa$-narrowness. -/
@[to_additive /-- Continuous surjective additive group homomorphisms preserve
$\kappa$-narrowness. -/]
theorem IsNarrow.of_continuous_surjective {κ : Cardinal.{u}} {G H : Type u}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : IsNarrow κ G) {f : G →* H} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) : IsNarrow κ H := fun U hU ↦ by
  have hpre : f ⁻¹' U ∈ 𝓝 (1 : G) :=
    hf_cont.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hU)
  obtain ⟨S, hS, hcov⟩ := hG (f ⁻¹' U) hpre
  refine ⟨f '' S, Cardinal.mk_image_le.trans hS, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf_surj y
  obtain ⟨u, hu, s, hs, hxu⟩ := hcov x
  exact ⟨f u, hu, f s, ⟨s, hs, rfl⟩, by rw [← map_mul, hxu]⟩

/-- Continuous surjective homomorphisms do not increase the index of narrowness:
$ib(H) \le ib(G)$. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_le_of_continuous_surjective
  /-- Continuous surjective additive homomorphisms do not increase the index of narrowness:
  $ib(H) \le ib(G)$. -/]
theorem indexOfNarrowness_le_of_continuous_surjective {G H : Type u} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {f : G →* H} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) :
    indexOfNarrowness H ≤ indexOfNarrowness G :=
  indexOfNarrowness_le_iff.mpr
    ⟨aleph0_le_indexOfNarrowness G,
      (indexOfNarrowness_spec G).of_continuous_surjective hf_cont hf_surj⟩

/-- Every subgroup of a $\kappa$-narrow topological group is $\kappa$-narrow. -/
@[to_additive /-- Every additive subgroup of a $\kappa$-narrow additive topological group is
$\kappa$-narrow. -/]
theorem IsNarrow.subgroup {κ : Cardinal.{u}} {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsNarrow κ G) (H : Subgroup G) : IsNarrow κ H := by
  classical
  intro U_H hUH
  -- Step 1: Shrink an open ambient neighborhood of `1` to a symmetric `V` with `V * V ⊆ U`.
  obtain ⟨W_H, hWH_sub, hWHo, h1WH⟩ := mem_nhds_iff.mp hUH
  rcases isOpen_induced_iff.mp hWHo with ⟨U, hUo, hUeq⟩
  have h1U : (1 : G) ∈ U := by simpa [← hUeq] using h1WH
  obtain ⟨V, hVo, h1V, hVsymm, hVV⟩ := exists_symm_open_nhds_one_mul_subset (hUo.mem_nhds h1U)
  -- Step 2: Cover `G` by `≤ κ` right translates of `V` and pick one witness in `H ∩ V * s`.
  obtain ⟨S, hS, hcov⟩ := hG V (hVo.mem_nhds h1V)
  let P : Set G := {s : G | s ∈ S ∧ ∃ h : H, ∃ v ∈ V, (h : G) = v * s}
  let pick : P → H := fun p ↦ p.property.2.choose
  have hP_le : #P ≤ #S := Cardinal.mk_le_mk_of_subset fun _ hp ↦ hp.1
  refine ⟨Set.range pick, Cardinal.mk_range_le.trans (hP_le.trans hS), fun x ↦ ?_⟩
  -- Step 3: For `x ∈ H`, compare `x` with the chosen representative `pick p` in the same translate.
  obtain ⟨v, hvV, s, hsS, hxs⟩ := hcov (x : G)
  let p : P := ⟨s, hsS, x, v, hvV, hxs⟩
  obtain ⟨v', hv'V, hys⟩ := p.property.2.choose_spec
  have hmemU : ((x * (pick p)⁻¹ : H) : G) ∈ U := by
    have hEq : ((x * (pick p)⁻¹ : H) : G) = v * v'⁻¹ := by
      change (x : G) * (pick p : G)⁻¹ = v * v'⁻¹
      rw [hxs, hys, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    exact hEq ▸ hVV (Set.mul_mem_mul hvV (hVsymm hv'V))
  have hmemWH : x * (pick p)⁻¹ ∈ W_H := hUeq ▸ hmemU
  exact ⟨x * (pick p)⁻¹, hWH_sub hmemWH, pick p, ⟨p, rfl⟩,
    (inv_mul_cancel_right x (pick p)).symm⟩

/-- Every subgroup $H$ of a topological group $G$ satisfies $ib(H) \le ib(G)$. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_subgroup_le
  /-- Every additive subgroup $H$ of an additive topological group $G$ satisfies
  $ib(H) \le ib(G)$. -/]
theorem indexOfNarrowness_subgroup_le {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) :
    indexOfNarrowness H ≤ indexOfNarrowness G :=
  indexOfNarrowness_le_iff.mpr
    ⟨aleph0_le_indexOfNarrowness G, (indexOfNarrowness_spec G).subgroup H⟩

/-- If $G$ is $\kappa_1$-narrow and $H$ is $\kappa_2$-narrow, then $G \times H$ is
$(\kappa_1 \cdot \kappa_2)$-narrow. -/
@[to_additive /-- If $G$ is $\kappa_1$-narrow and $H$ is $\kappa_2$-narrow, then $G \times H$ is
$(\kappa_1 \cdot \kappa_2)$-narrow. -/]
theorem IsNarrow.prod {κ₁ κ₂ : Cardinal.{u}} {G H : Type u} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : IsNarrow κ₁ G) (hH : IsNarrow κ₂ H) :
    IsNarrow (κ₁ * κ₂) (G × H) := fun U hU ↦ by
  obtain ⟨W, hWU, hWo, h1W⟩ := mem_nhds_iff.mp hU
  obtain ⟨U₁, U₂, hU₁o, hU₂o, h1U₁, h1U₂, hsub⟩ := isOpen_prod_iff.mp hWo 1 1 h1W
  obtain ⟨S₁, hS₁, hcov₁⟩ := hG U₁ (hU₁o.mem_nhds h1U₁)
  obtain ⟨S₂, hS₂, hcov₂⟩ := hH U₂ (hU₂o.mem_nhds h1U₂)
  have hcard : #(S₁ ×ˢ S₂) ≤ κ₁ * κ₂ := by
    rw [Cardinal.mk_congr (Equiv.Set.prod S₁ S₂), ← Cardinal.mul_def]
    exact mul_le_mul' hS₁ hS₂
  refine ⟨S₁ ×ˢ S₂, hcard, fun ⟨x, y⟩ ↦ ?_⟩
  obtain ⟨u₁, hu₁, s₁, hs₁, rfl⟩ := hcov₁ x
  obtain ⟨u₂, hu₂, s₂, hs₂, rfl⟩ := hcov₂ y
  exact ⟨(u₁, u₂), hWU (hsub ⟨hu₁, hu₂⟩), (s₁, s₂), ⟨hs₁, hs₂⟩, rfl⟩

/-- The index of narrowness of a binary product of topological groups equals the maximum of the
factors: $ib(G \times H) = \max(ib(G), ib(H))$. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_prod_eq
  /-- The index of narrowness of a binary product of additive topological groups equals the maximum
  of the factors: $ib(G \times H) = \max(ib(G), ib(H))$. -/]
theorem indexOfNarrowness_prod_eq (G H : Type u) [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] :
    indexOfNarrowness (G × H) = max (indexOfNarrowness G) (indexOfNarrowness H) := by
  let μ := max (indexOfNarrowness G) (indexOfNarrowness H)
  have hμ_inf : Cardinal.aleph0 ≤ μ := (aleph0_le_indexOfNarrowness G).trans (le_max_left _ _)
  have hG_narrow : IsNarrow μ G := (indexOfNarrowness_spec G).mono (le_max_left _ _)
  have hH_narrow : IsNarrow μ H := (indexOfNarrowness_spec H).mono (le_max_right _ _)
  refine le_antisymm ?_ (max_le
    (indexOfNarrowness_le_of_continuous_surjective (f := MonoidHom.fst G H)
      continuous_fst Prod.fst_surjective)
    (indexOfNarrowness_le_of_continuous_surjective (f := MonoidHom.snd G H)
      continuous_snd Prod.snd_surjective))
  change indexOfNarrowness (G × H) ≤ μ
  rw [← Cardinal.mul_eq_self hμ_inf]
  exact indexOfNarrowness_le_iff.mpr
    ⟨hμ_inf.trans_eq (Cardinal.mul_eq_self hμ_inf).symm, hG_narrow.prod hH_narrow⟩

end Permanence

end TopologicalGroup

section EquivInvariance

/-- Continuous group isomorphisms preserve $\kappa$-narrowness. -/
@[to_additive /-- Continuous additive group isomorphisms preserve $\kappa$-narrowness. -/]
theorem ContinuousMulEquiv.isNarrow_iff {κ : Cardinal.{u}} {G H : Type u} [Group G]
    [TopologicalSpace G] [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    TopologicalGroup.IsNarrow κ G ↔ TopologicalGroup.IsNarrow κ H :=
  ⟨fun hG ↦ hG.of_continuous_surjective (f := e.toMonoidHom) e.continuous e.surjective,
    fun hH ↦ hH.of_continuous_surjective (f := e.symm.toMonoidHom) e.symm.continuous
      e.symm.surjective⟩

/-- Continuous group isomorphisms preserve the index of narrowness. -/
@[to_additive /-- Continuous additive group isomorphisms preserve the index of narrowness. -/]
theorem ContinuousMulEquiv.indexOfNarrowness_eq {G H : Type u} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    TopologicalGroup.indexOfNarrowness G = TopologicalGroup.indexOfNarrowness H := by
  simp only [TopologicalGroup.indexOfNarrowness_def, e.isNarrow_iff]

end EquivInvariance

namespace TopologicalGroup

section CardinalBounds

/-- Every topological group $G$ is $c(G)$-narrow, where $c(G)$ is the cellularity of $G$. -/
@[to_additive TopologicalAddGroup.isNarrow_cellularity
  /-- Every additive topological group $G$ is $c(G)$-narrow, where $c(G)$ is the cellularity of
  $G$. -/]
theorem isNarrow_cellularity (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsNarrow (cellularity G) G := fun U hU ↦ by
  -- Step 1: Take a symmetric open neighborhood `V` of `1` with `V * V ⊆ U` and apply Zorn's lemma
  -- to obtain a maximal subset `S` whose right translates `V * s` are pairwise disjoint.
  obtain ⟨V, hVo, h1V, hVsymm, hVV⟩ := exists_symm_open_nhds_one_mul_subset hU
  let P : Set G → Prop := fun S ↦
    S.Pairwise fun a b ↦ Disjoint ((· * a) '' V) ((· * b) '' V)
  have hzorn : ∀ c ⊆ {S : Set G | P S}, IsChain (· ⊆ ·) c →
      ∃ ub ∈ {S : Set G | P S}, ∀ s ∈ c, s ⊆ ub := fun c hc_sub hc_chain ↦ by
    refine ⟨⋃₀ c, fun a ha b hb hne ↦ ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rcases Set.mem_sUnion.mp ha with ⟨s₁, hs₁, has₁⟩
    rcases Set.mem_sUnion.mp hb with ⟨s₂, hs₂, hbs₂⟩
    rcases hc_chain.total hs₁ hs₂ with h12 | h21
    · exact hc_sub hs₂ (h12 has₁) hbs₂ hne
    · exact hc_sub hs₁ has₁ (h21 hbs₂) hne
  obtain ⟨S, hS_max⟩ := zorn_subset {S : Set G | P S} hzorn
  have hS_P : P S := hS_max.prop
  -- Step 2: Bound `#S ≤ c(G)` via the cellular family `{V * s | s ∈ S}`.
  let 𝒞 : Set (Set G) := (fun s : G ↦ (· * s) '' V) '' S
  have h𝒞_cell : IsCellularFamily 𝒞 := by
    refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨s, -, rfl⟩
      exact ⟨(Homeomorph.mulRight s).isOpen_image.mpr hVo, ⟨s, 1, h1V, one_mul s⟩⟩
    · rintro _ ⟨a, haS, rfl⟩ _ ⟨b, hbS, rfl⟩ hne
      exact hS_P haS hbS fun hab ↦ hne (congrArg (fun g : G ↦ (· * g) '' V) hab)
  have hinj : Set.InjOn (fun s : G ↦ (· * s) '' V) S := fun a haS b hbS hab ↦ by
    by_contra hne
    dsimp only at hab
    have ha_mem : a ∈ (· * b) '' V := hab ▸ ⟨1, h1V, one_mul a⟩
    exact Set.disjoint_left.mp (hS_P haS hbS hne) ⟨1, h1V, one_mul a⟩ ha_mem
  have hS_card : #S ≤ cellularity G := by
    calc
      #S = #𝒞 := (Cardinal.mk_image_eq_of_injOn _ _ hinj).symm
      _ ≤ cellularity G := card_le_cellularity_of_isCellularFamily h𝒞_cell
  -- Step 3: Maximality of `S` forces `V * x` to meet some `V * s`, giving `x ∈ V^2 * s ⊆ U * s`.
  refine ⟨S, hS_card, fun x ↦ ?_⟩
  by_cases hxS : x ∈ S
  · exact ⟨1, mem_of_mem_nhds hU, x, hxS, (one_mul x).symm⟩
  · have hnot : ¬ P (insert x S) := fun hins ↦ hxS (hS_max.mem_of_prop_insert hins)
    have hex : ∃ s ∈ S, ¬ Disjoint ((· * x) '' V) ((· * s) '' V) := by
      by_contra! hall
      refine hnot (Set.pairwise_insert.mpr ⟨hS_P, fun s hs hne ↦ ⟨hall s hs, ?_⟩⟩)
      exact (hall s hs).symm
    obtain ⟨s, hsS, hndisj⟩ := hex
    obtain ⟨y, ⟨v₁, hv₁V, hv₁x⟩, ⟨v₂, hv₂V, hv₂s⟩⟩ := Set.not_disjoint_iff.mp hndisj
    have hEq : v₁ * x = v₂ * s := hv₁x.trans hv₂s.symm
    refine ⟨v₁⁻¹ * v₂, hVV (Set.mul_mem_mul (hVsymm hv₁V) hv₂V), s, hsS, ?_⟩
    rw [mul_assoc, ← hEq, inv_mul_cancel_left]

/-- For every topological group $G$, the index of narrowness is bounded above by the cellularity:
$ib(G) \le \max(\aleph_0, c(G))$. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_le_max_aleph0_cellularity
  /-- For every additive topological group $G$, the index of narrowness is bounded above by the
  cellularity: $ib(G) \le \max(\aleph_0, c(G))$. -/]
theorem indexOfNarrowness_le_max_aleph0_cellularity (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    indexOfNarrowness G ≤ max Cardinal.aleph0 (cellularity G) :=
  indexOfNarrowness_le_max_aleph0 (isNarrow_cellularity G)

/-- Every topological group $G$ is $l(G)$-narrow, where $l(G)$ is the Lindelöf degree of $G$. -/
@[to_additive TopologicalAddGroup.isNarrow_lindelofDegree
  /-- Every additive topological group $G$ is $l(G)$-narrow, where $l(G)$ is the Lindelöf degree
  of $G$. -/]
theorem isNarrow_lindelofDegree (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsNarrow (lindelofDegree G) G := fun U hU ↦ by
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
  let 𝒰 : Set (Set G) := Set.range fun s : G ↦ (· * s) '' V
  have h𝒰 : 𝒰.IsOpenCover := by
    refine ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact (Homeomorph.mulRight s).isOpen_image.mpr hVo
    · exact Set.mem_sUnion.mpr ⟨(· * x) '' V, ⟨x, rfl⟩, 1, h1V, one_mul x⟩
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱cov⟩ := lindelofDegree_spec h𝒰
  choose pick hpick using fun W : 𝒱 ↦ h𝒱sub W.property
  refine ⟨Set.range pick, Cardinal.mk_range_le.trans h𝒱card, fun x ↦ ?_⟩
  rcases Set.mem_sUnion.mp (h𝒱cov.symm ▸ Set.mem_univ x) with ⟨W, hW𝒱, hxW⟩
  have hW_eq : (· * pick ⟨W, hW𝒱⟩) '' V = W := hpick ⟨W, hW𝒱⟩
  rw [← hW_eq] at hxW
  rcases hxW with ⟨v, hvV, rfl⟩
  exact ⟨v, hVU hvV, pick ⟨W, hW𝒱⟩, ⟨⟨W, hW𝒱⟩, rfl⟩, rfl⟩

/-- For every topological group $G$, the index of narrowness is bounded above by the Lindelöf
degree: $ib(G) \le \max(\aleph_0, l(G))$. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_le_max_aleph0_lindelofDegree
  /-- For every additive topological group $G$, the index of narrowness is bounded above by the
  Lindelöf degree: $ib(G) \le \max(\aleph_0, l(G))$. -/]
theorem indexOfNarrowness_le_max_aleph0_lindelofDegree (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    indexOfNarrowness G ≤ max Cardinal.aleph0 (lindelofDegree G) :=
  indexOfNarrowness_le_max_aleph0 (isNarrow_lindelofDegree G)

/-- Every topological group $G$ is $d(G)$-narrow, where $d(G)$ is the topological density of $G$. -/
@[to_additive TopologicalAddGroup.isNarrow_topologicalDensity
  /-- Every additive topological group $G$ is $d(G)$-narrow, where $d(G)$ is the topological
  density of $G$. -/]
theorem isNarrow_topologicalDensity (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsNarrow (topologicalDensity G) G := fun U hU ↦ by
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
  obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity G
  refine ⟨D, hDcard.le, fun x ↦ ?_⟩
  obtain ⟨s, hsV, hsD⟩ := hDdense.inter_open_nonempty ((fun y : G ↦ x * y⁻¹) ⁻¹' V)
    (hVo.preimage (continuous_const.mul continuous_inv))
    ⟨x, by change x * x⁻¹ ∈ V; rw [mul_inv_cancel]; exact h1V⟩
  exact ⟨x * s⁻¹, hVU hsV, s, hsD, (inv_mul_cancel_right x s).symm⟩

/-- For every topological group $G$, the index of narrowness is bounded above by the topological
density: $ib(G) \le \max(\aleph_0, d(G))$. -/
@[to_additive TopologicalAddGroup.indexOfNarrowness_le_max_aleph0_topologicalDensity
  /-- For every additive topological group $G$, the index of narrowness is bounded above by the
  topological density: $ib(G) \le \max(\aleph_0, d(G))$. -/]
theorem indexOfNarrowness_le_max_aleph0_topologicalDensity (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    indexOfNarrowness G ≤ max Cardinal.aleph0 (topologicalDensity G) :=
  indexOfNarrowness_le_max_aleph0 (isNarrow_topologicalDensity G)

/-- **Arhangel'skii's Weight–Character–Narrowness Bound**: for any topological group $G$, the
topological weight is bounded above by the product of the character and the index of narrowness:
$w(G) \le \chi(G) \cdot ib(G)$. -/
@[to_additive TopologicalAddGroup.topologicalWeight_le_spaceCharacter_mul_indexOfNarrowness
  /-- **Arhangel'skii's Weight–Character–Narrowness Bound**: for any additive topological group
  $G$, the topological weight is bounded above by the product of the character and the index of
  narrowness: $w(G) \le \chi(G) \cdot ib(G)$. -/]
theorem topologicalWeight_le_spaceCharacter_mul_indexOfNarrowness (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    topologicalWeight G ≤ spaceCharacter G * indexOfNarrowness G := by
  -- Step 1: Choose an open neighborhood base `ℬ₀` at `1` of size `χ(1, G)` and `≤ ib(G)` right
  -- translates covering `G` for each `U ∈ ℬ₀`.
  obtain ⟨ℬ₀, ⟨hℬ₀_sub, hℬ₀_base⟩, hℬ₀_card⟩ := exists_eq_pointCharacter (1 : G)
  have hS_ex : ∀ U : ℬ₀, ∃ S : Set G,
      #S ≤ indexOfNarrowness G ∧ ∀ x : G, ∃ u ∈ U.val, ∃ s ∈ S, x = u * s :=
    fun U ↦ indexOfNarrowness_spec G U.val ((hℬ₀_sub U.property).1.mem_nhds (hℬ₀_sub U.property).2)
  choose S hS_card hS_cov using hS_ex
  let Idx := Σ U : ℬ₀, S U
  let ℬ : Set (Set G) := Set.range fun p : Idx ↦ (· * p.2.val) '' p.1.val
  -- Step 2: Verify that `{U * s | U ∈ ℬ₀, s ∈ S U}` is a topological basis for `G`.
  have hℬ_basis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x O hxO hOo ↦ ?_
    · rintro _ ⟨⟨U, s⟩, rfl⟩
      exact (Homeomorph.mulRight s.val).isOpen_image.mpr (hℬ₀_sub U.property).1
    · have hO' : (· * x) ⁻¹' O ∈ openNhds (1 : G) :=
        ⟨hOo.preimage (Homeomorph.mulRight x).continuous, by change 1 * x ∈ O; rwa [one_mul]⟩
      obtain ⟨U₁, hU₁_mem, hU₁_sub⟩ := hℬ₀_base _ hO'
      obtain ⟨V, hVo, h1V, hVsymm, hVV⟩ :=
        exists_symm_open_nhds_one_mul_subset ((hℬ₀_sub hU₁_mem).1.mem_nhds (hℬ₀_sub hU₁_mem).2)
      obtain ⟨U, hU_mem, hUV⟩ := hℬ₀_base V ⟨hVo, h1V⟩
      obtain ⟨u, huU, s, hsS, hxs⟩ := hS_cov ⟨U, hU_mem⟩ x
      refine ⟨(· * s) '' U, ⟨⟨⟨U, hU_mem⟩, ⟨s, hsS⟩⟩, rfl⟩, ⟨u, huU, hxs.symm⟩, ?_⟩
      rintro _ ⟨u', hu'U, rfl⟩
      have hs_eq : s = u⁻¹ * x := eq_inv_mul_of_mul_eq hxs.symm
      have hprod : u' * s = (u' * u⁻¹) * x := by rw [hs_eq, mul_assoc]
      have hmem : u' * u⁻¹ ∈ U₁ := hVV (Set.mul_mem_mul (hUV hu'U) (hVsymm (hUV huU)))
      dsimp only
      rw [hprod]
      exact hU₁_sub hmem
  -- Step 3: Bound `w(G) ≤ #ℬ ≤ #Idx ≤ #ℬ₀ * ib(G) ≤ χ(G) * ib(G)`.
  have hIdx_le : #Idx ≤ #ℬ₀ * indexOfNarrowness G := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_mk_mul_iSup _).trans
      (mul_le_mul' le_rfl (ciSup_le' fun U ↦ hS_card U))
  calc
    topologicalWeight G ≤ #ℬ := topologicalWeight_le_card_of_isTopologicalBasis hℬ_basis
    _ ≤ #Idx := Cardinal.mk_range_le
    _ ≤ #ℬ₀ * indexOfNarrowness G := hIdx_le
    _ = pointCharacter (1 : G) * indexOfNarrowness G := by rw [hℬ₀_card]
    _ ≤ spaceCharacter G * indexOfNarrowness G :=
      mul_le_mul' (pointCharacter_le_spaceCharacter (1 : G)) le_rfl

/-- For every topological group $G$,
$\max(\aleph_0, w(G)) = \max(\aleph_0, \chi(G)) \cdot ib(G)$. -/
@[to_additive
TopologicalAddGroup.max_aleph0_topologicalWeight_eq_max_aleph0_spaceCharacter_mul_indexOfNarrowness
  /-- For every additive topological group $G$,
  $\max(\aleph_0, w(G)) = \max(\aleph_0, \chi(G)) \cdot ib(G)$. -/]
theorem max_aleph0_topologicalWeight_eq_max_aleph0_spaceCharacter_mul_indexOfNarrowness
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    max Cardinal.aleph0 (topologicalWeight G) =
      max Cardinal.aleph0 (spaceCharacter G) * indexOfNarrowness G := by
  refine le_antisymm ?_ ?_
  · have hχ_ne : max Cardinal.aleph0 (spaceCharacter G) ≠ 0 :=
      (Cardinal.aleph0_pos.trans_le (le_max_left _ _)).ne'
    exact max_le
      ((aleph0_le_indexOfNarrowness G).trans (Cardinal.le_mul_left hχ_ne))
      ((topologicalWeight_le_spaceCharacter_mul_indexOfNarrowness G).trans
        (mul_le_mul' (le_max_right _ _) le_rfl))
  · rw [Cardinal.mul_eq_max (le_max_left _ _) (aleph0_le_indexOfNarrowness G)]
    exact max_le
      (max_le (le_max_left _ _) ((spaceCharacter_le_topologicalWeight G).trans (le_max_right _ _)))
      ((indexOfNarrowness_le_max_aleph0_topologicalDensity G).trans
        (max_le (le_max_left _ _)
          (((topologicalDensity_le_piWeight G).trans (piWeight_le_topologicalWeight G)).trans
            (le_max_right _ _))))

@[to_additive]
private lemma max_aleph0_topologicalWeight_eq_max_aleph0_spaceCharacter_mul_of_bounds
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {κ : Cardinal.{u}}
    (hκ_ne : κ ≠ 0) (hib : indexOfNarrowness G ≤ max Cardinal.aleph0 κ)
    (hκ_le : κ ≤ topologicalWeight G) :
    max Cardinal.aleph0 (topologicalWeight G) = max Cardinal.aleph0 (spaceCharacter G) * κ := by
  rw [Cardinal.mul_eq_max_of_aleph0_le_left (le_max_left _ _) hκ_ne]
  refine le_antisymm ?_ ?_
  · rw [max_aleph0_topologicalWeight_eq_max_aleph0_spaceCharacter_mul_indexOfNarrowness]
    calc
      max Cardinal.aleph0 (spaceCharacter G) * indexOfNarrowness G
        ≤ max Cardinal.aleph0 (spaceCharacter G) * max Cardinal.aleph0 κ :=
          mul_le_mul' le_rfl hib
      _ = max (max Cardinal.aleph0 (spaceCharacter G)) (max Cardinal.aleph0 κ) :=
          Cardinal.mul_eq_max (le_max_left _ _) (le_max_left _ _)
      _ ≤ max (max Cardinal.aleph0 (spaceCharacter G)) κ :=
          max_le (le_max_left _ _) (max_le ((le_max_left _ _).trans (le_max_left _ _))
            (le_max_right _ _))
  · exact max_le
      (max_le (le_max_left _ _) ((spaceCharacter_le_topologicalWeight G).trans (le_max_right _ _)))
      (hκ_le.trans (le_max_right _ _))

/-- For every topological group $G$,
$\max(\aleph_0, w(G)) = \max(\aleph_0, \chi(G)) \cdot d(G)$. -/
@[to_additive
TopologicalAddGroup.max_aleph0_topologicalWeight_eq_max_aleph0_spaceCharacter_mul_topologicalDensity
  /-- For every additive topological group $G$,
  $\max(\aleph_0, w(G)) = \max(\aleph_0, \chi(G)) \cdot d(G)$. -/]
theorem max_aleph0_topologicalWeight_eq_max_aleph0_spaceCharacter_mul_topologicalDensity
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    max Cardinal.aleph0 (topologicalWeight G) =
      max Cardinal.aleph0 (spaceCharacter G) * topologicalDensity G := by
  have hd_ne : topologicalDensity G ≠ 0 :=
    (topologicalDensity_eq_zero_iff G).not.mpr fun h ↦ h.false (1 : G)
  exact max_aleph0_topologicalWeight_eq_max_aleph0_spaceCharacter_mul_of_bounds hd_ne
    (indexOfNarrowness_le_max_aleph0_topologicalDensity G)
    ((topologicalDensity_le_piWeight G).trans (piWeight_le_topologicalWeight G))

/-- For every topological group $G$,
$\max(\aleph_0, w(G)) = \max(\aleph_0, \chi(G)) \cdot l(G)$. -/
@[to_additive
TopologicalAddGroup.max_aleph0_topologicalWeight_eq_max_aleph0_spaceCharacter_mul_lindelofDegree
  /-- For every additive topological group $G$,
  $\max(\aleph_0, w(G)) = \max(\aleph_0, \chi(G)) \cdot l(G)$. -/]
theorem max_aleph0_topologicalWeight_eq_max_aleph0_spaceCharacter_mul_lindelofDegree
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    max Cardinal.aleph0 (topologicalWeight G) =
      max Cardinal.aleph0 (spaceCharacter G) * lindelofDegree G := by
  have _ : Nonempty G := ⟨(1 : G)⟩
  exact max_aleph0_topologicalWeight_eq_max_aleph0_spaceCharacter_mul_of_bounds
    lindelofDegree_ne_zero_of_nonempty
    (indexOfNarrowness_le_max_aleph0_lindelofDegree G)
    ((lindelofDegree_le_networkWeight G).trans (networkWeight_le_topologicalWeight G))

end CardinalBounds

end TopologicalGroup

section Witnesses

/-- Non-vacuity witness: the additive group $\mathbb{R}$ is $\aleph_0$-narrow. -/
theorem TopologicalAddGroup.isNarrow_aleph0_real :
    TopologicalAddGroup.IsNarrow Cardinal.aleph0 ℝ :=
  TopologicalAddGroup.isNarrow_aleph0_iff_isOmegaBounded.mpr TopologicalAddGroup.isOmegaBounded_real

/-- Non-tautology witness: the additive group $\mathbb{R}$ with the discrete topology is not
$\aleph_0$-narrow. -/
theorem TopologicalAddGroup.not_isNarrow_aleph0_discrete_real :
    ¬ @TopologicalAddGroup.IsNarrow Cardinal.aleph0 ℝ _ ⊥ := by
  let _ : TopologicalSpace ℝ := ⊥
  have _ : DiscreteTopology ℝ := ⟨rfl⟩
  rw [TopologicalAddGroup.isNarrow_iff_le_of_discreteTopology, not_le, Cardinal.mk_real]
  exact Cardinal.aleph0_lt_continuum

/-- The additive topological group $\mathbb{R}$ has index of narrowness $\aleph_0$. -/
theorem TopologicalAddGroup.indexOfNarrowness_real :
    TopologicalAddGroup.indexOfNarrowness ℝ = Cardinal.aleph0 :=
  (TopologicalAddGroup.indexOfNarrowness_eq_aleph0_iff_isOmegaBounded ℝ).mpr
    TopologicalAddGroup.isOmegaBounded_real

/-- The compact additive circle group `UnitAddCircle` has index of narrowness $\aleph_0$. -/
theorem TopologicalAddGroup.indexOfNarrowness_unitAddCircle :
    TopologicalAddGroup.indexOfNarrowness UnitAddCircle = Cardinal.aleph0 :=
  TopologicalAddGroup.indexOfNarrowness_of_compactSpace UnitAddCircle

/-- The multiplicative topological group `Multiplicative ℝ` has index of narrowness $\aleph_0$. -/
theorem TopologicalGroup.indexOfNarrowness_multiplicative_real :
    TopologicalGroup.indexOfNarrowness (Multiplicative ℝ) = Cardinal.aleph0 :=
  (TopologicalGroup.indexOfNarrowness_eq_aleph0_iff_isOmegaBounded (Multiplicative ℝ)).mpr
    TopologicalGroup.isOmegaBounded_multiplicative_real

/-- The compact multiplicative group `Multiplicative UnitAddCircle` has index of narrowness
$\aleph_0$. -/
theorem TopologicalGroup.indexOfNarrowness_multiplicative_unitAddCircle :
    TopologicalGroup.indexOfNarrowness (Multiplicative UnitAddCircle) = Cardinal.aleph0 :=
  TopologicalGroup.indexOfNarrowness_of_compactSpace (Multiplicative UnitAddCircle)

/-- Equipped with the discrete topology `⊥`, the additive group $\mathbb{R}$ has index of
narrowness $\#\mathbb{R}$. -/
theorem TopologicalAddGroup.indexOfNarrowness_discrete_real :
    @TopologicalAddGroup.indexOfNarrowness ℝ _ ⊥ = #ℝ := by
  let _ : TopologicalSpace ℝ := ⊥
  have _ : DiscreteTopology ℝ := ⟨rfl⟩
  rw [TopologicalAddGroup.indexOfNarrowness_of_discreteTopology]
  exact max_eq_right (Cardinal.mk_real ▸ Cardinal.aleph0_lt_continuum.le)

/-- Equipped with the discrete topology `⊥`, the multiplicative group `Multiplicative ℝ` has
index of narrowness $\#\mathbb{R}$. -/
theorem TopologicalGroup.indexOfNarrowness_discrete_multiplicative_real :
    @TopologicalGroup.indexOfNarrowness (Multiplicative ℝ) _ ⊥ = #ℝ := by
  let _ : TopologicalSpace (Multiplicative ℝ) := ⊥
  have _ : DiscreteTopology (Multiplicative ℝ) := ⟨rfl⟩
  rw [TopologicalGroup.indexOfNarrowness_of_discreteTopology]
  have hmk : #(Multiplicative ℝ) = #ℝ := Cardinal.mk_congr Multiplicative.toAdd
  rw [hmk]
  exact max_eq_right (Cardinal.mk_real ▸ Cardinal.aleph0_lt_continuum.le)

end Witnesses
