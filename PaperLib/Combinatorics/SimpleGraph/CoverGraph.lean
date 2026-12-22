module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Cover Graphs, Bipartite Covers, and Independent Transversals

Canonical foundations for vertex-partitioned simple graphs, independent transversals, total
domination, cover graphs, bipartite covers, correspondence covers, and list covers on `SimpleGraph`:

1. **Vertex partitions and independent transversals** (`SimpleGraph.IsPartitionMap`,
   `SimpleGraph.IsIndepTransversal`, `SimpleGraph.HasIndepTransversal`): indexed set partitions of a
   vertex type and independent sets meeting every part uniquely, with monotonicity, part-shrinking,
   isomorphism transport, and choice-function characterizations.
2. **Total domination** (`SimpleGraph.IsTotalDominating`): vertex sets `U` such that every vertex
   of `T` has a neighbor in `U`, together with degree-sum cardinality bounds and bipartite
   endpoint estimates for edge sets.
3. **Cover graphs and subclasses** (`SimpleGraph.IsCoverGraph`,
   `SimpleGraph.IsBipartiteCoverGraph`, `SimpleGraph.IsCorrespondenceCoverGraph`,
   `SimpleGraph.IsListCoverGraph`, `SimpleGraph.maximalListCoverGraph`,
   `SimpleGraph.minCoveredGraph`): cover graphs, aligned bipartite covers `H(A, B, G, L)`,
   correspondence covers, list covers, the minimal covered graph, and canonical concrete witnesses.

## Main declarations

- `SimpleGraph.IsPartitionMap`, `SimpleGraph.IsIndepTransversal`,
  `SimpleGraph.HasIndepTransversal`, `SimpleGraph.hasIndepTransversal_iff_exists_choice`.
- `SimpleGraph.IsTotalDominating`, `SimpleGraph.IsTotalDominating.ncard_le_sum_degree`,
  `SimpleGraph.IsTotalDominating.ncard_le_ncard_mul`.
- `SimpleGraph.IsCoverGraph`, `SimpleGraph.IsBipartiteCoverGraph`,
  `SimpleGraph.IsCorrespondenceCoverGraph`, `SimpleGraph.IsListCoverGraph`.
- `SimpleGraph.maximalListCoverGraph`, `SimpleGraph.listCoverPartition`,
  `SimpleGraph.minCoveredGraph`.

## References

* Stijn Cambie, Penny Haxell, Ross J. Kang, Ronen Wdowinski, *A precise condition for
  independent transversals in bipartite covers*, arXiv:2308.14778 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

section PartitionAndTransversal

variable {V W W' ι ι' : Type*}

/-- An indexed family `L : ι → Set W` is a **partition map** of `W` if its parts are nonempty,
pairwise disjoint, and cover `Set.univ`. -/
def IsPartitionMap (L : ι → Set W) : Prop :=
  (Pairwise fun i j ↦ Disjoint (L i) (L j)) ∧
    (∀ i : ι, (L i).Nonempty) ∧ (⋃ i : ι, L i) = Set.univ

/-- Definitional expansion of `SimpleGraph.IsPartitionMap`. -/
lemma isPartitionMap_def (L : ι → Set W) :
    IsPartitionMap L =
      ((Pairwise fun i j ↦ Disjoint (L i) (L j)) ∧
        (∀ i : ι, (L i).Nonempty) ∧ (⋃ i : ι, L i) = Set.univ) := by
  unfold IsPartitionMap
  rfl

/-- Logical characterization of `SimpleGraph.IsPartitionMap`. -/
@[grind =]
theorem isPartitionMap_iff (L : ι → Set W) :
    IsPartitionMap L ↔
      (Pairwise fun i j ↦ Disjoint (L i) (L j)) ∧
        (∀ i : ι, (L i).Nonempty) ∧ (⋃ i : ι, L i) = Set.univ := by
  unfold IsPartitionMap
  rfl

theorem IsPartitionMap.pairwiseDisjoint {L : ι → Set W} (hL : IsPartitionMap L) :
    Pairwise fun i j ↦ Disjoint (L i) (L j) :=
  hL.1

theorem IsPartitionMap.nonempty {L : ι → Set W} (hL : IsPartitionMap L) (i : ι) :
    (L i).Nonempty :=
  hL.2.1 i

theorem IsPartitionMap.iUnion_eq_univ {L : ι → Set W} (hL : IsPartitionMap L) :
    (⋃ i : ι, L i) = Set.univ :=
  hL.2.2

/-- Every vertex belongs to a unique part of a partition map `L`. -/
theorem IsPartitionMap.existsUnique_mem {L : ι → Set W} (hL : IsPartitionMap L) (x : W) :
    ∃! i : ι, x ∈ L i := by
  have hx : x ∈ ⋃ i : ι, L i := by
    rw [hL.iUnion_eq_univ]
    trivial
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Set.disjoint_left.mp (hL.pairwiseDisjoint hji) hj hi

/-- Distinct indices of a partition map cannot contain a common vertex. -/
theorem IsPartitionMap.eq_of_mem {L : ι → Set W} (hL : IsPartitionMap L) {i j : ι} {x : W}
    (hi : x ∈ L i) (hj : x ∈ L j) : i = j :=
  (hL.existsUnique_mem x).unique hi hj

/-- A partition map is injective on indices. -/
theorem IsPartitionMap.injective {L : ι → Set W} (hL : IsPartitionMap L) :
    Function.Injective L := by
  intro i j hij
  obtain ⟨x, hx⟩ := hL.nonempty i
  have hj : x ∈ L j := hij ▸ hx
  exact hL.eq_of_mem hx hj

/-- The range of a partition map forms a `Setoid.IsPartition` of `W`. -/
theorem IsPartitionMap.isPartition_range {L : ι → Set W} (hL : IsPartitionMap L) :
    Setoid.IsPartition (Set.range L) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro ⟨i, hi⟩
    obtain ⟨x, hx⟩ := hL.nonempty i
    rw [hi] at hx
    exact Set.notMem_empty x hx
  · obtain ⟨i, hi, huniq⟩ := hL.existsUnique_mem x
    refine ⟨L i, ⟨⟨i, rfl⟩, hi⟩, ?_⟩
    rintro s ⟨⟨j, rfl⟩, hj⟩
    rw [huniq j hj]

/-- Image of a partition map along a bijection is again a partition map. -/
theorem IsPartitionMap.image_equiv {L : ι → Set W} (hL : IsPartitionMap L) (e : W ≃ W') :
    IsPartitionMap (fun i ↦ e '' L i) := by
  refine ⟨fun i j hij ↦ Set.disjoint_image_of_injective e.injective (hL.pairwiseDisjoint hij),
    fun i ↦ (hL.nonempty i).image e, ?_⟩
  ext y
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨i, hi, _⟩ := hL.existsUnique_mem (e.symm y)
  exact ⟨i, e.symm y, hi, e.apply_symm_apply y⟩

/-- Cardinality of a finite union of parts under a partition map. -/
theorem IsPartitionMap.ncard_biUnion [Finite W] {L : ι → Set W} (hL : IsPartitionMap L)
    (S : Finset ι) : (⋃ i ∈ S, L i).ncard = ∑ i ∈ S, (L i).ncard := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    have hEq : (⋃ i ∈ insert a S, L i) = L a ∪ (⋃ i ∈ S, L i) := by
      ext x
      simp [Finset.mem_insert]
    rw [hEq, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
    rw [Set.disjoint_left]
    intro x hxa hxS
    rw [Set.mem_iUnion₂] at hxS
    obtain ⟨b, hbS, hxb⟩ := hxS
    exact ha ((hL.eq_of_mem hxa hxb) ▸ hbS)

/-- A subset `I : Set W` is an **independent transversal** of `H` with respect to `L` if `I` is
an independent set of `H`, is contained in `⋃ i, L i`, and intersects each `L i` in a unique
vertex. -/
def IsIndepTransversal (H : SimpleGraph W) (L : ι → Set W) (I : Set W) : Prop :=
  H.IsIndepSet I ∧ I ⊆ (⋃ i : ι, L i) ∧ ∀ i : ι, ∃! x : W, x ∈ I ∧ x ∈ L i

/-- Definitional expansion of `SimpleGraph.IsIndepTransversal`. -/
lemma isIndepTransversal_def (H : SimpleGraph W) (L : ι → Set W) (I : Set W) :
    H.IsIndepTransversal L I =
      (H.IsIndepSet I ∧ I ⊆ (⋃ i : ι, L i) ∧ ∀ i : ι, ∃! x : W, x ∈ I ∧ x ∈ L i) := by
  unfold IsIndepTransversal
  rfl

/-- Logical characterization of `SimpleGraph.IsIndepTransversal`. -/
@[simp, grind =]
theorem isIndepTransversal_iff {H : SimpleGraph W} {L : ι → Set W} {I : Set W} :
    H.IsIndepTransversal L I ↔
      H.IsIndepSet I ∧ I ⊆ (⋃ i : ι, L i) ∧ ∀ i : ι, ∃! x : W, x ∈ I ∧ x ∈ L i := by
  unfold IsIndepTransversal
  rfl

/-- `H` admits an independent transversal with respect to `L`. -/
def HasIndepTransversal (H : SimpleGraph W) (L : ι → Set W) : Prop :=
  ∃ I : Set W, H.IsIndepTransversal L I

/-- Definitional expansion of `SimpleGraph.HasIndepTransversal`. -/
lemma hasIndepTransversal_def (H : SimpleGraph W) (L : ι → Set W) :
    H.HasIndepTransversal L = ∃ I : Set W, H.IsIndepTransversal L I := by
  unfold HasIndepTransversal
  rfl

/-- Logical characterization of `SimpleGraph.HasIndepTransversal`. -/
@[simp, grind =]
theorem hasIndepTransversal_iff {H : SimpleGraph W} {L : ι → Set W} :
    H.HasIndepTransversal L ↔ ∃ I : Set W, H.IsIndepTransversal L I := by
  unfold HasIndepTransversal
  rfl

theorem IsIndepTransversal.isIndepSet {H : SimpleGraph W} {L : ι → Set W} {I : Set W}
    (hI : H.IsIndepTransversal L I) : H.IsIndepSet I :=
  (isIndepTransversal_iff.mp hI).1

theorem IsIndepTransversal.subset_iUnion {H : SimpleGraph W} {L : ι → Set W} {I : Set W}
    (hI : H.IsIndepTransversal L I) : I ⊆ ⋃ i : ι, L i :=
  (isIndepTransversal_iff.mp hI).2.1

theorem IsIndepTransversal.existsUnique {H : SimpleGraph W} {L : ι → Set W} {I : Set W}
    (hI : H.IsIndepTransversal L I) (i : ι) : ∃! x : W, x ∈ I ∧ x ∈ L i :=
  (isIndepTransversal_iff.mp hI).2.2 i

/-- Antitonicity of independent transversals under graph inclusion. -/
theorem IsIndepTransversal.anti {H₁ H₂ : SimpleGraph W} (hle : H₁ ≤ H₂) {L : ι → Set W}
    {I : Set W} (hI : H₂.IsIndepTransversal L I) : H₁.IsIndepTransversal L I := by
  rw [isIndepTransversal_iff] at hI ⊢
  exact ⟨fun _ hx _ hy hne hadj ↦ hI.1 hx hy hne (hle hadj), hI.2⟩

/-- Antitonicity of `HasIndepTransversal` under graph inclusion. -/
theorem HasIndepTransversal.anti {H₁ H₂ : SimpleGraph W} (hle : H₁ ≤ H₂) {L : ι → Set W}
    (h : H₂.HasIndepTransversal L) : H₁.HasIndepTransversal L :=
  let ⟨I, hI⟩ := h
  ⟨I, hI.anti hle⟩

/-- Enlarging parts preserves existence of an independent transversal when the larger family is
pairwise disjoint. -/
theorem HasIndepTransversal.of_subset {H : SimpleGraph W} {L₁ L₂ : ι → Set W}
    (hdisj : Pairwise fun i j ↦ Disjoint (L₂ i) (L₂ j)) (hsub : ∀ i, L₁ i ⊆ L₂ i)
    (h : H.HasIndepTransversal L₁) : H.HasIndepTransversal L₂ := by
  obtain ⟨I, hIndep, hIsub, hIuniq⟩ := h
  refine ⟨I, hIndep, hIsub.trans (Set.iUnion_mono hsub), fun i ↦ ?_⟩
  obtain ⟨x, ⟨hxI, hxL₁⟩, huniq⟩ := hIuniq i
  refine ⟨x, ⟨hxI, hsub i hxL₁⟩, fun y ⟨hyI, hyL₂⟩ ↦ ?_⟩
  have hyU : y ∈ ⋃ j : ι, L₁ j := hIsub hyI
  obtain ⟨j, hyL₁⟩ := Set.mem_iUnion.mp hyU
  have hij : j = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hsub j hyL₁) hyL₂
  subst hij
  exact huniq y ⟨hyI, hyL₁⟩

/-- Graph isomorphisms preserve independent transversals. -/
theorem Iso.hasIndepTransversal_iff {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'}
    (e : H₁ ≃g H₂) (L : ι → Set W) :
    H₁.HasIndepTransversal L ↔ H₂.HasIndepTransversal (fun i ↦ e '' L i) := by
  constructor
  · rintro ⟨I, hIndep, hsub, huniq⟩
    refine ⟨e '' I, ?_, ?_, fun i ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
      exact hIndep hx hy (fun hxy ↦ hne (congrArg e hxy)) (e.map_adj_iff.mp hadj)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hx)
      exact Set.mem_iUnion.mpr ⟨i, x, hi, rfl⟩
    · obtain ⟨x, ⟨hxI, hxL⟩, hxuniq⟩ := huniq i
      refine ⟨e x, ⟨⟨x, hxI, rfl⟩, ⟨x, hxL, rfl⟩⟩, ?_⟩
      rintro _ ⟨⟨y, hyI, rfl⟩, ⟨z, hzL, hzy⟩⟩
      have hyz : y = z := e.injective hzy.symm
      rw [hxuniq y ⟨hyI, hyz ▸ hzL⟩]
  · rintro ⟨I, hIndep, hsub, huniq⟩
    refine ⟨e.symm '' I, ?_, ?_, fun i ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
      exact hIndep hx hy (fun hxy ↦ hne (congrArg e.symm hxy))
        (e.symm.map_adj_iff.mp hadj)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, y, hyL, hyx⟩ := Set.mem_iUnion.mp (hsub hx)
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      simpa [← hyx] using hyL
    · obtain ⟨x, ⟨hxI, y, hyL, hyx⟩, hxuniq⟩ := huniq i
      refine ⟨y, ⟨⟨x, hxI, by simp [← hyx]⟩, hyL⟩, ?_⟩
      rintro z ⟨⟨w, hwI, hwz⟩, hzL⟩
      have hw : w = x := hxuniq w ⟨hwI, ⟨z, hzL, by simp [← hwz]⟩⟩
      exact e.injective (by simp [← hwz, hw, hyx])

/-- Choice-function characterization of `HasIndepTransversal` for pairwise-disjoint families. -/
theorem hasIndepTransversal_iff_exists_choice {H : SimpleGraph W} {L : ι → Set W}
    (hdisj : Pairwise fun i j ↦ Disjoint (L i) (L j)) :
    H.HasIndepTransversal L ↔
      ∃ f : ι → W, (∀ i : ι, f i ∈ L i) ∧ ∀ ⦃i j : ι⦄, ¬ H.Adj (f i) (f j) := by
  classical
  constructor
  · rintro ⟨I, hIndep, _, huniq⟩
    refine ⟨fun i ↦ (huniq i).choose, fun i ↦ (huniq i).choose_spec.1.2, fun i j hadj ↦ ?_⟩
    have hi := (huniq i).choose_spec.1.1
    have hj := (huniq j).choose_spec.1.1
    exact hIndep hi hj (fun heq ↦ H.ne_of_adj hadj heq) hadj
  · rintro ⟨f, hfmem, hfindep⟩
    refine ⟨Set.range f, ?_, ?_, fun i ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ hadj
      exact hfindep hadj
    · rintro _ ⟨i, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i, hfmem i⟩
    · refine ⟨f i, ⟨⟨i, rfl⟩, hfmem i⟩, ?_⟩
      rintro _ ⟨⟨j, rfl⟩, hjmem⟩
      by_cases hij : j = i
      · rw [hij]
      · exact (Set.disjoint_left.mp (hdisj hij) (hfmem j) hjmem).elim

/-- Reindexing a partition map along a bijection preserves `HasIndepTransversal`. -/
theorem hasIndepTransversal_comp_equiv_iff {H : SimpleGraph W} {L : ι → Set W} (e : ι' ≃ ι) :
    H.HasIndepTransversal (L ∘ e) ↔ H.HasIndepTransversal L := by
  constructor
  · rintro ⟨I, hIndep, hsub, huniq⟩
    refine ⟨I, hIndep, ?_, fun i ↦ ?_⟩
    · exact hsub.trans (Set.iUnion_subset fun j ↦ Set.subset_iUnion L (e j))
    · simpa using huniq (e.symm i)
  · rintro ⟨I, hIndep, hsub, huniq⟩
    refine ⟨I, hIndep, ?_, fun j ↦ huniq (e j)⟩
    · refine hsub.trans (Set.iUnion_subset fun i ↦ ?_)
      have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
      rw [hi]
      exact Set.subset_iUnion (L ∘ e) (e.symm i)

end PartitionAndTransversal

section TotalDomination

variable {W W' : Type*}

/-- A vertex set `U : Set W` **totally dominates** `T : Set W` in `H` if every vertex of `T`
(including vertices of `U ∩ T`) has at least one neighbor in `U`. -/
def IsTotalDominating (H : SimpleGraph W) (U T : Set W) : Prop :=
  ∀ w ∈ T, ∃ u ∈ U, H.Adj u w

/-- Definitional expansion of `SimpleGraph.IsTotalDominating`. -/
lemma isTotalDominating_def (H : SimpleGraph W) (U T : Set W) :
    H.IsTotalDominating U T = ∀ w ∈ T, ∃ u ∈ U, H.Adj u w := by
  unfold IsTotalDominating
  rfl

/-- Logical characterization of `SimpleGraph.IsTotalDominating`. -/
@[simp, grind =]
theorem isTotalDominating_iff {H : SimpleGraph W} {U T : Set W} :
    H.IsTotalDominating U T ↔ ∀ w ∈ T, ∃ u ∈ U, H.Adj u w := by
  unfold IsTotalDominating
  rfl

theorem IsTotalDominating.mono_left {H : SimpleGraph W} {U₁ U₂ T : Set W} (hU : U₁ ⊆ U₂)
    (h : H.IsTotalDominating U₁ T) : H.IsTotalDominating U₂ T :=
  fun w hw ↦ let ⟨u, hu, hadj⟩ := h w hw; ⟨u, hU hu, hadj⟩

theorem IsTotalDominating.anti_right {H : SimpleGraph W} {U T₁ T₂ : Set W} (hT : T₁ ⊆ T₂)
    (h : H.IsTotalDominating U T₂) : H.IsTotalDominating U T₁ :=
  fun w hw ↦ h w (hT hw)

theorem IsTotalDominating.mono_graph {H₁ H₂ : SimpleGraph W} (hle : H₁ ≤ H₂) {U T : Set W}
    (h : H₁.IsTotalDominating U T) : H₂.IsTotalDominating U T :=
  fun w hw ↦ let ⟨u, hu, hadj⟩ := h w hw; ⟨u, hu, hle hadj⟩

theorem Iso.isTotalDominating_iff {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'} (e : H₁ ≃g H₂)
    (U T : Set W) :
    H₁.IsTotalDominating U T ↔ H₂.IsTotalDominating (e '' U) (e '' T) := by
  constructor
  · rintro h _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, hadj⟩ := h w hw
    exact ⟨e u, ⟨u, hu, rfl⟩, e.map_adj_iff.mpr hadj⟩
  · rintro h w hw
    obtain ⟨_, ⟨u, hu, rfl⟩, hadj⟩ := h (e w) ⟨w, hw, rfl⟩
    exact ⟨u, hu, e.map_adj_iff.mp hadj⟩

/-- Any subset `T` totally dominated by `U` has cardinality at most the sum of degrees in `U`. -/
theorem IsTotalDominating.ncard_le_sum_degree [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {U T : Set W} (hdom : H.IsTotalDominating U T) :
    T.ncard ≤ ∑ u ∈ (Set.toFinite U).toFinset, H.degree u := by
  classical
  let Ufin := (Set.toFinite U).toFinset
  let Tfin := (Set.toFinite T).toFinset
  have hsub : Tfin ⊆ Ufin.biUnion fun u ↦ H.neighborFinset u := by
    intro w hw
    obtain ⟨u, hu, hadj⟩ := hdom w ((Set.Finite.mem_toFinset _).mp hw)
    exact Finset.mem_biUnion.mpr ⟨u, (Set.Finite.mem_toFinset _).mpr hu,
      (H.mem_neighborFinset u w).mpr hadj⟩
  calc
    T.ncard = Tfin.card := (Set.ncard_eq_toFinset_card T (Set.toFinite T))
    _ ≤ (Ufin.biUnion fun u ↦ H.neighborFinset u).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ Ufin, (H.neighborFinset u).card := Finset.card_biUnion_le
    _ = ∑ u ∈ Ufin, H.degree u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [SimpleGraph.card_neighborFinset_eq_degree]

/-- Degree-bounded total domination cardinality bound. -/
theorem IsTotalDominating.ncard_le_ncard_mul [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {U T : Set W} {D : ℕ} (hdom : H.IsTotalDominating U T) (hdeg : ∀ u ∈ U, H.degree u ≤ D) :
    T.ncard ≤ U.ncard * D := by
  let Ufin := (Set.toFinite U).toFinset
  calc
    T.ncard ≤ ∑ u ∈ Ufin, H.degree u := hdom.ncard_le_sum_degree
    _ ≤ ∑ _u ∈ Ufin, D :=
      Finset.sum_le_sum fun u hu ↦ hdeg u ((Set.Finite.mem_toFinset _).mp hu)
    _ = Ufin.card * D := by simp
    _ = U.ncard * D := by rw [← Set.ncard_eq_toFinset_card U (Set.toFinite U)]

/-- In a bipartite graph `(A, B)`, if `U` totally dominates `T ⊆ A`, then `U ∩ B` already totally
dominates `T`. -/
theorem IsTotalDominating.inter_right_of_isBipartiteWith {H : SimpleGraph W} {A B U T : Set W}
    (hbip : H.IsBipartiteWith A B) (hTA : T ⊆ A) (hdom : H.IsTotalDominating U T) :
    H.IsTotalDominating (U ∩ B) T := by
  intro w hw
  obtain ⟨u, hu, hadj⟩ := hdom w hw
  exact ⟨u, ⟨hu, hbip.mem_of_mem_adj (hTA hw) hadj.symm⟩, hadj⟩

/-- Each edge `e ∈ Z` in a bipartite graph `(A, B)` contributes at most one endpoint to `A`, so the
set of `A`-endpoints of `Z` has cardinality at most `|Z|`. -/
theorem ncard_inter_edgeEndpoints_le_of_isBipartiteWith [Finite W] {H : SimpleGraph W} {A B : Set W}
    (hbip : H.IsBipartiteWith A B) (Z : Finset (Sym2 W)) (hZ : ∀ e ∈ Z, e ∈ H.edgeSet) :
    ({x : W | ∃ e ∈ Z, x ∈ e} ∩ A).ncard ≤ Z.card := by
  classical
  have huniq : ∀ e ∈ Z, ∃ u : W, ∀ x : W, x ∈ e → x ∈ A → x = u := by
    intro e heZ
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := (H.mem_edgeSet).mp (hZ s(a, b) heZ)
      rcases hbip.mem_of_adj hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · refine ⟨a, fun x hxe hxA ↦ ?_⟩
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · rfl
        · exact (Set.disjoint_left.mp hbip.disjoint hxA hb).elim
      · refine ⟨b, fun x hxe hxA ↦ ?_⟩
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact (Set.disjoint_left.mp hbip.disjoint hxA hb).elim
        · rfl
  choose f hf using fun e : {e // e ∈ Z} ↦ huniq e.val e.property
  let S := {x : W | ∃ e ∈ Z, x ∈ e} ∩ A
  let Sfin := (Set.toFinite S).toFinset
  have hsub : Sfin ⊆ Z.attach.image f := by
    intro x hx
    obtain ⟨⟨e, heZ, hxe⟩, hxA⟩ := (Set.Finite.mem_toFinset _).mp hx
    refine Finset.mem_image.mpr ⟨⟨e, heZ⟩, Finset.mem_attach _ _, ?_⟩
    exact (hf ⟨e, heZ⟩ x hxe hxA).symm
  calc
    S.ncard = Sfin.card := Set.ncard_eq_toFinset_card S (Set.toFinite S)
    _ ≤ (Z.attach.image f).card := Finset.card_le_card hsub
    _ ≤ Z.attach.card := Finset.card_image_le
    _ = Z.card := Finset.card_attach

end TotalDomination

section CoverGraphs

variable {V W : Type*}

/-- `H` is a **cover graph** of `G` with respect to `L : V → Set W` if `L` is a partition map of
`W` and no edge of `H` joins `L u` to `L v` when `¬ G.Adj u v`. -/
def IsCoverGraph (H : SimpleGraph W) (G : SimpleGraph V) (L : V → Set W) : Prop :=
  IsPartitionMap L ∧ ∀ ⦃u v : V⦄, ¬ G.Adj u v → ∀ x ∈ L u, ∀ y ∈ L v, ¬ H.Adj x y

/-- Definitional expansion of `SimpleGraph.IsCoverGraph`. -/
lemma isCoverGraph_def (H : SimpleGraph W) (G : SimpleGraph V) (L : V → Set W) :
    H.IsCoverGraph G L =
      (IsPartitionMap L ∧ ∀ ⦃u v : V⦄, ¬ G.Adj u v → ∀ x ∈ L u, ∀ y ∈ L v, ¬ H.Adj x y) := by
  unfold IsCoverGraph
  rfl

/-- Logical characterization of `SimpleGraph.IsCoverGraph`. -/
@[grind =]
theorem isCoverGraph_iff {H : SimpleGraph W} {G : SimpleGraph V} {L : V → Set W} :
    H.IsCoverGraph G L ↔
      IsPartitionMap L ∧ ∀ ⦃u v : V⦄, ¬ G.Adj u v → ∀ x ∈ L u, ∀ y ∈ L v, ¬ H.Adj x y := by
  unfold IsCoverGraph
  rfl

theorem IsCoverGraph.isPartitionMap {H : SimpleGraph W} {G : SimpleGraph V} {L : V → Set W}
    (h : H.IsCoverGraph G L) : IsPartitionMap L :=
  h.1

theorem IsCoverGraph.adj_of_adj {H : SimpleGraph W} {G : SimpleGraph V} {L : V → Set W}
    (h : H.IsCoverGraph G L) {u v : V} {x y : W} (hx : x ∈ L u) (hy : y ∈ L v)
    (hxy : H.Adj x y) : G.Adj u v := by
  by_contra hnot
  exact h.2 hnot x hx y hy hxy

theorem IsCoverGraph.anti_cover {H₁ H₂ : SimpleGraph W} {G : SimpleGraph V} {L : V → Set W}
    (hle : H₁ ≤ H₂) (h : H₂.IsCoverGraph G L) : H₁.IsCoverGraph G L :=
  ⟨h.1, fun _ _ huv x hx y hy hadj ↦ h.2 huv x hx y hy (hle hadj)⟩

theorem IsCoverGraph.mono_base {H : SimpleGraph W} {G₁ G₂ : SimpleGraph V} {L : V → Set W}
    (hle : G₁ ≤ G₂) (h : H.IsCoverGraph G₁ L) : H.IsCoverGraph G₂ L :=
  ⟨h.1, fun _ _ huv ↦ h.2 fun h1 ↦ huv (hle h1)⟩

/-- `H` is a **bipartite-cover graph** (`(A, B)`-cover) of `G` with respect to `L`, written
`H = H(A, B, G, L)`, if `H` covers `G` via `L`, both `G` and `H` are bipartite with partitions
`(A_G, B_G)` and `(A_H, B_H)` covering all vertices, and `L` maps `A_G` into `A_H` and `B_G` into
`B_H`. -/
def IsBipartiteCoverGraph (H : SimpleGraph W) (G : SimpleGraph V)
    (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W) : Prop :=
  H.IsCoverGraph G L ∧
    G.IsBipartiteWith A_G B_G ∧ A_G ∪ B_G = Set.univ ∧
    H.IsBipartiteWith A_H B_H ∧ A_H ∪ B_H = Set.univ ∧
    (∀ v ∈ A_G, L v ⊆ A_H) ∧ (∀ w ∈ B_G, L w ⊆ B_H)

/-- Definitional expansion of `SimpleGraph.IsBipartiteCoverGraph`. -/
lemma isBipartiteCoverGraph_def (H : SimpleGraph W) (G : SimpleGraph V)
    (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W) :
    H.IsBipartiteCoverGraph G A_G B_G A_H B_H L =
      (H.IsCoverGraph G L ∧
        G.IsBipartiteWith A_G B_G ∧ A_G ∪ B_G = Set.univ ∧
        H.IsBipartiteWith A_H B_H ∧ A_H ∪ B_H = Set.univ ∧
        (∀ v ∈ A_G, L v ⊆ A_H) ∧ (∀ w ∈ B_G, L w ⊆ B_H)) := by
  unfold IsBipartiteCoverGraph
  rfl

/-- Logical characterization of `SimpleGraph.IsBipartiteCoverGraph`. -/
@[grind =]
theorem isBipartiteCoverGraph_iff {H : SimpleGraph W} {G : SimpleGraph V}
    {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W} :
    H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ↔
      H.IsCoverGraph G L ∧
        G.IsBipartiteWith A_G B_G ∧ A_G ∪ B_G = Set.univ ∧
        H.IsBipartiteWith A_H B_H ∧ A_H ∪ B_H = Set.univ ∧
        (∀ v ∈ A_G, L v ⊆ A_H) ∧ (∀ w ∈ B_G, L w ⊆ B_H) := by
  unfold IsBipartiteCoverGraph
  rfl

theorem IsBipartiteCoverGraph.isCoverGraph {H : SimpleGraph W} {G : SimpleGraph V}
    {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (h : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L) : H.IsCoverGraph G L :=
  h.1

theorem IsBipartiteCoverGraph.symm {H : SimpleGraph W} {G : SimpleGraph V}
    {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (h : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L) :
    H.IsBipartiteCoverGraph G B_G A_G B_H A_H L :=
  ⟨h.1, h.2.1.symm, by rw [Set.union_comm, h.2.2.1],
    h.2.2.2.1.symm, by rw [Set.union_comm, h.2.2.2.2.1],
    h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩

theorem IsBipartiteCoverGraph.anti_cover {H₁ H₂ : SimpleGraph W} {G : SimpleGraph V}
    {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W} (hle : H₁ ≤ H₂)
    (h : H₂.IsBipartiteCoverGraph G A_G B_G A_H B_H L) :
    H₁.IsBipartiteCoverGraph G A_G B_G A_H B_H L :=
  ⟨h.1.anti_cover hle, h.2.1, h.2.2.1,
    ⟨h.2.2.2.1.disjoint, fun _ _ hadj ↦ h.2.2.2.1.mem_of_adj (hle hadj)⟩,
    h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem IsBipartiteCoverGraph.mem_left_iff {H : SimpleGraph W} {G : SimpleGraph V}
    {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (h : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L) {v : V} {x : W} (hx : x ∈ L v) :
    x ∈ A_H ↔ v ∈ A_G := by
  constructor
  · intro hxA
    have hv : v ∈ A_G ∪ B_G := by rw [h.2.2.1]; trivial
    rcases hv with hvA | hvB
    · exact hvA
    · exact (Set.disjoint_left.mp h.2.2.2.1.disjoint hxA (h.2.2.2.2.2.2 v hvB hx)).elim
  · intro hvA
    exact h.2.2.2.2.2.1 v hvA hx

theorem IsBipartiteCoverGraph.mem_right_iff {H : SimpleGraph W} {G : SimpleGraph V}
    {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (h : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L) {v : V} {x : W} (hx : x ∈ L v) :
    x ∈ B_H ↔ v ∈ B_G :=
  h.symm.mem_left_iff hx

/-- In a bipartite-cover graph, `A_H` is the union of `L v` over `v ∈ A_G`. -/
theorem IsBipartiteCoverGraph.iUnion_left_eq {H : SimpleGraph W} {G : SimpleGraph V}
    {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (h : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L) : (⋃ v ∈ A_G, L v) = A_H := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨v, hv, hx⟩
    exact h.2.2.2.2.2.1 v hv hx
  · intro hxA
    obtain ⟨v, hxv, _⟩ := h.1.1.existsUnique_mem x
    exact ⟨v, (h.mem_left_iff hxv).mp hxA, hxv⟩

/-- In a bipartite-cover graph, `B_H` is the union of `L w` over `w ∈ B_G`. -/
theorem IsBipartiteCoverGraph.iUnion_right_eq {H : SimpleGraph W} {G : SimpleGraph V}
    {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (h : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L) : (⋃ w ∈ B_G, L w) = B_H :=
  h.symm.iUnion_left_eq

/-- `H` is a **correspondence-cover** of `G` with respect to `L` if `H` is a cover graph of `G`
and the subgraph induced between any two distinct parts `L u` and `L v` is a matching (every
vertex of `L u` has at most one neighbor in `L v`). -/
def IsCorrespondenceCoverGraph (H : SimpleGraph W) (G : SimpleGraph V) (L : V → Set W) : Prop :=
  H.IsCoverGraph G L ∧
    ∀ ⦃u v : V⦄, u ≠ v → ∀ x ∈ L u, ∀ y₁ ∈ L v, ∀ y₂ ∈ L v, H.Adj x y₁ → H.Adj x y₂ → y₁ = y₂

/-- Definitional expansion of `SimpleGraph.IsCorrespondenceCoverGraph`. -/
lemma isCorrespondenceCoverGraph_def (H : SimpleGraph W) (G : SimpleGraph V) (L : V → Set W) :
    H.IsCorrespondenceCoverGraph G L =
      (H.IsCoverGraph G L ∧
        ∀ ⦃u v : V⦄, u ≠ v → ∀ x ∈ L u, ∀ y₁ ∈ L v, ∀ y₂ ∈ L v,
          H.Adj x y₁ → H.Adj x y₂ → y₁ = y₂) := by
  unfold IsCorrespondenceCoverGraph
  rfl

/-- Logical characterization of `SimpleGraph.IsCorrespondenceCoverGraph`. -/
@[grind =]
theorem isCorrespondenceCoverGraph_iff {H : SimpleGraph W} {G : SimpleGraph V} {L : V → Set W} :
    H.IsCorrespondenceCoverGraph G L ↔
      H.IsCoverGraph G L ∧
        ∀ ⦃u v : V⦄, u ≠ v → ∀ x ∈ L u, ∀ y₁ ∈ L v, ∀ y₂ ∈ L v,
          H.Adj x y₁ → H.Adj x y₂ → y₁ = y₂ := by
  unfold IsCorrespondenceCoverGraph
  rfl

theorem IsCorrespondenceCoverGraph.isCoverGraph {H : SimpleGraph W} {G : SimpleGraph V}
    {L : V → Set W} (h : H.IsCorrespondenceCoverGraph G L) : H.IsCoverGraph G L :=
  h.1

/-- `H` is a **list-cover** of `G` with respect to `L` if `H` is a cover graph of `G` admitting
a coloring `col : W → ℕ` injective on every part `L v` such that every edge of `H` joins
equal-colored vertices. -/
def IsListCoverGraph (H : SimpleGraph W) (G : SimpleGraph V) (L : V → Set W) : Prop :=
  H.IsCoverGraph G L ∧
    ∃ col : W → ℕ, (∀ v : V, Set.InjOn col (L v)) ∧ ∀ ⦃x y : W⦄, H.Adj x y → col x = col y

/-- Definitional expansion of `SimpleGraph.IsListCoverGraph`. -/
lemma isListCoverGraph_def (H : SimpleGraph W) (G : SimpleGraph V) (L : V → Set W) :
    H.IsListCoverGraph G L =
      (H.IsCoverGraph G L ∧
        ∃ col : W → ℕ,
          (∀ v : V, Set.InjOn col (L v)) ∧ ∀ ⦃x y : W⦄, H.Adj x y → col x = col y) := by
  unfold IsListCoverGraph
  rfl

/-- Logical characterization of `SimpleGraph.IsListCoverGraph`. -/
@[grind =]
theorem isListCoverGraph_iff {H : SimpleGraph W} {G : SimpleGraph V} {L : V → Set W} :
    H.IsListCoverGraph G L ↔
      H.IsCoverGraph G L ∧
        ∃ col : W → ℕ,
          (∀ v : V, Set.InjOn col (L v)) ∧ ∀ ⦃x y : W⦄, H.Adj x y → col x = col y := by
  unfold IsListCoverGraph
  rfl

theorem IsListCoverGraph.isCoverGraph {H : SimpleGraph W} {G : SimpleGraph V} {L : V → Set W}
    (h : H.IsListCoverGraph G L) : H.IsCoverGraph G L :=
  h.1

/-- Every list-cover graph is a correspondence-cover graph. -/
theorem IsListCoverGraph.isCorrespondenceCoverGraph {H : SimpleGraph W} {G : SimpleGraph V}
    {L : V → Set W} (h : H.IsListCoverGraph G L) : H.IsCorrespondenceCoverGraph G L := by
  obtain ⟨hcov, col, hinj, hcol⟩ := h
  refine ⟨hcov, fun u v _ x _ y₁ hy₁ y₂ hy₂ h₁ h₂ ↦ ?_⟩
  exact hinj v hy₁ hy₂ ((hcol h₁).symm.trans (hcol h₂))

/-- Canonical maximal list-cover graph of `G` with respect to list assignment `L₀ : V → Finset ℕ`:
vertices are pairs `⟨v, x⟩` with `x ∈ L₀ v`, and two vertices are adjacent iff their base
vertices are adjacent in `G` and their color components agree. -/
def maximalListCoverGraph (G : SimpleGraph V) (L₀ : V → Finset ℕ) :
    SimpleGraph (Σ v : V, L₀ v) :=
  SimpleGraph.mk (fun p q ↦ G.Adj p.1 q.1 ∧ (p.2 : ℕ) = (q.2 : ℕ))
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

@[simp, grind =]
theorem maximalListCoverGraph_adj {G : SimpleGraph V} {L₀ : V → Finset ℕ}
    {p q : Σ v : V, L₀ v} :
    (G.maximalListCoverGraph L₀).Adj p q ↔ G.Adj p.1 q.1 ∧ (p.2 : ℕ) = (q.2 : ℕ) := by
  unfold maximalListCoverGraph
  rfl

/-- Fiber partition of `Σ u : V, L₀ u` indexed by `v : V`. -/
def listCoverPartition (L₀ : V → Finset ℕ) (v : V) : Set (Σ u : V, L₀ u) :=
  {p | p.1 = v}

@[simp, grind =]
theorem mem_listCoverPartition {L₀ : V → Finset ℕ} {v : V} {p : Σ u : V, L₀ u} :
    p ∈ listCoverPartition L₀ v ↔ p.1 = v := by
  unfold listCoverPartition
  rfl

theorem isPartitionMap_listCoverPartition {L₀ : V → Finset ℕ}
    (hne : ∀ v : V, (L₀ v).Nonempty) : IsPartitionMap (listCoverPartition L₀) := by
  refine ⟨fun u v huv ↦ Set.disjoint_left.mpr fun p hpu hpv ↦ huv (hpu.symm.trans hpv),
    fun v ↦ let ⟨c, hc⟩ := hne v; ⟨⟨v, ⟨c, hc⟩⟩, rfl⟩, ?_⟩
  ext p
  simp

theorem maximalListCoverGraph_isListCoverGraph (G : SimpleGraph V) {L₀ : V → Finset ℕ}
    (hne : ∀ v : V, (L₀ v).Nonempty) :
    (G.maximalListCoverGraph L₀).IsListCoverGraph G (listCoverPartition L₀) := by
  refine ⟨⟨isPartitionMap_listCoverPartition hne, fun u v huv x hx y hy hadj ↦ ?_⟩,
    fun p ↦ (p.2 : ℕ), fun v p _ q _ hpq ↦ ?_, fun _ _ hadj ↦ hadj.2⟩
  · rw [mem_listCoverPartition] at hx hy
    rw [maximalListCoverGraph_adj] at hadj
    exact huv (hx ▸ hy ▸ hadj.1)
  · rcases p with ⟨u, ⟨c, hc⟩⟩
    rcases q with ⟨w, ⟨d, hd⟩⟩
    change u = v at *; change w = v at *
    subst u; subst w
    have hcd : c = d := hpq
    subst hcd
    rfl

/-- The **minimal covered graph** of a vertex-partitioned graph `(H, L)` on `V`: two distinct
vertices `u ≠ v` are adjacent iff `H` has at least one edge between `L u` and `L v`. -/
def minCoveredGraph (H : SimpleGraph W) (L : V → Set W) : SimpleGraph V :=
  SimpleGraph.mk (fun u v ↦ u ≠ v ∧ ∃ x ∈ L u, ∃ y ∈ L v, H.Adj x y)
    ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨x, hx, y, hy, hxy⟩ := h.2; ⟨y, hy, x, hx, hxy.symm⟩⟩⟩
    ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem minCoveredGraph_adj {H : SimpleGraph W} {L : V → Set W} {u v : V} :
    (minCoveredGraph H L).Adj u v ↔ u ≠ v ∧ ∃ x ∈ L u, ∃ y ∈ L v, H.Adj x y := by
  unfold minCoveredGraph
  rfl

/-- If `H` covers `G` via `L`, then `minCoveredGraph H L ≤ G`. -/
theorem IsCoverGraph.minCoveredGraph_le {H : SimpleGraph W} {G : SimpleGraph V} {L : V → Set W}
    (h : H.IsCoverGraph G L) : minCoveredGraph H L ≤ G :=
  fun _ _ hadj ↦
    let ⟨_, _, hx, _, hy, hxy⟩ := minCoveredGraph_adj.mp hadj
    h.adj_of_adj hx hy hxy

/-- In a bipartite-cover graph, `minCoveredGraph H L` inherits bipartiteness `(A_G, B_G)`. -/
theorem IsBipartiteCoverGraph.minCoveredGraph_isBipartiteWith {H : SimpleGraph W}
    {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (h : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L) :
    (minCoveredGraph H L).IsBipartiteWith A_G B_G :=
  ⟨h.2.1.disjoint, fun _ _ hadj ↦ h.2.1.mem_of_adj (h.1.minCoveredGraph_le hadj)⟩

/-- If every vertex in `L v` has degree at most `D` in `H` and `|L v| ≤ k`, then `v` has degree at
most `k * D` in `minCoveredGraph H L`. -/
theorem minCoveredGraph_degree_le [Fintype V] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {L : V → Set W} (hpart : IsPartitionMap L) [DecidableRel (minCoveredGraph H L).Adj]
    {v : V} {k D : ℕ}
    (hsize : (L v).ncard ≤ k) (hdeg : ∀ x ∈ L v, H.degree x ≤ D) :
    (minCoveredGraph H L).degree v ≤ k * D := by
  classical
  let proj : W → V := fun y ↦ (hpart.existsUnique_mem y).choose
  have hproj_mem : ∀ y : W, y ∈ L (proj y) := fun y ↦ (hpart.existsUnique_mem y).choose_spec.1
  let LvFin := (Set.toFinite (L v)).toFinset
  have hsub : (minCoveredGraph H L).neighborFinset v ⊆
      (LvFin.biUnion fun x ↦ H.neighborFinset x).image proj := by
    intro w hw
    obtain ⟨_, x, hx, y, hy, hxy⟩ :=
      minCoveredGraph_adj.mp (((minCoveredGraph H L).mem_neighborFinset v w).mp hw)
    refine Finset.mem_image.mpr ⟨y, Finset.mem_biUnion.mpr ⟨x, (Set.Finite.mem_toFinset _).mpr hx,
      (H.mem_neighborFinset x y).mpr hxy⟩, ?_⟩
    exact hpart.eq_of_mem (hproj_mem y) hy
  calc
    (minCoveredGraph H L).degree v
        = ((minCoveredGraph H L).neighborFinset v).card :=
          (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ ≤ ((LvFin.biUnion fun x ↦ H.neighborFinset x).image proj).card := Finset.card_le_card hsub
    _ ≤ (LvFin.biUnion fun x ↦ H.neighborFinset x).card := Finset.card_image_le
    _ ≤ ∑ x ∈ LvFin, (H.neighborFinset x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ LvFin, D := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hdeg x ((Set.Finite.mem_toFinset _).mp hx)
    _ = LvFin.card * D := by simp
    _ = (L v).ncard * D := by rw [← Set.ncard_eq_toFinset_card (L v) (Set.toFinite (L v))]
    _ ≤ k * D := Nat.mul_le_mul_right D hsize

end CoverGraphs

section Examples

/-- Concrete positive witness: `K_{2,2}` admits a `2`-fold bipartite-cover with an independent
transversal (matching the complete bipartite graph `K_{1,1}` as base). -/
theorem exists_bipartiteCoverGraph_hasIndepTransversal :
    ∃ (G : SimpleGraph Bool) (H : SimpleGraph (Bool × Fin 2))
      (A_G B_G : Set Bool) (A_H B_H : Set (Bool × Fin 2))
      (L : Bool → Set (Bool × Fin 2)),
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        (∀ v, (L v).ncard = 2) ∧ H.HasIndepTransversal L := by
  let G : SimpleGraph Bool := SimpleGraph.mk (fun a b ↦ a ≠ b) ⟨fun _ _ h ↦ h.symm⟩
    ⟨fun _ h ↦ h rfl⟩
  let H : SimpleGraph (Bool × Fin 2) :=
    SimpleGraph.mk (fun p q ↦ p.1 ≠ q.1 ∧ p.2 = q.2) ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      ⟨fun _ h ↦ h.1 rfl⟩
  let L : Bool → Set (Bool × Fin 2) := fun b ↦ {p | p.1 = b}
  refine ⟨G, H, {false}, {true}, {p | p.1 = false}, {p | p.1 = true}, L, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      rw [Set.disjoint_left]
      intro p ha hb
      exact hab (ha.symm.trans hb)
    · intro b
      exact ⟨(b, 0), rfl⟩
    · ext p
      simp [L]
    · intro u v huv x hx y hy hadj
      exact huv (hx ▸ hy ▸ hadj.1)
    · refine ⟨by simp, ?_⟩
      intro u v huv
      cases u <;> cases v <;> simp_all [G]
    · ext b
      cases b <;> simp
    · refine ⟨Set.disjoint_left.mpr fun p h1 h2 ↦ Bool.false_ne_true (h1.symm.trans h2), ?_⟩
      intro p q hadj
      rcases p with ⟨⟨_ | _⟩, _⟩ <;> rcases q with ⟨⟨_ | _⟩, _⟩ <;> simp_all [H]
    · ext p
      cases p.1 <;> simp
    · intro v hv p hp
      rw [Set.mem_singleton_iff.mp hv] at hp
      exact hp
    · intro w hw p hp
      rw [Set.mem_singleton_iff.mp hw] at hp
      exact hp
  · intro b
    have hcard : (Set.toFinite (L b)).toFinset =
        Finset.univ.map ⟨fun i : Fin 2 ↦ (b, i), fun i j hij ↦ by simpa using hij⟩ := by
      ext p
      simp only [Set.Finite.mem_toFinset, Finset.mem_map, Finset.mem_univ, true_and, L,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨p.2, Prod.ext h.symm rfl⟩, fun ⟨i, hi⟩ ↦ by subst hi; rfl⟩
    rw [Set.ncard_eq_toFinset_card (L b) (Set.toFinite (L b)), hcard, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
  · refine ⟨{(false, 0), (true, 1)}, ?_, ?_, fun b ↦ ?_⟩
    · rintro x hx y hy hne hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [H]
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;> exact Set.mem_iUnion.mpr ⟨_, rfl⟩
    · cases b
      · refine ⟨(false, 0), ⟨by simp, rfl⟩, fun p ⟨hp1, hp2⟩ ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp1
        rcases hp1 with rfl | rfl
        · rfl
        · cases hp2
      · refine ⟨(true, 1), ⟨by simp, rfl⟩, fun p ⟨hp1, hp2⟩ ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp1
        rcases hp1 with rfl | rfl
        · cases hp2
        · rfl

/-- Concrete negative witness: `K_{1,1}` is a `1`-fold bipartite-cover with no independent
transversal. -/
theorem exists_bipartiteCoverGraph_not_hasIndepTransversal :
    ∃ (G H : SimpleGraph Bool) (A_G B_G A_H B_H : Set Bool) (L : Bool → Set Bool),
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        (∀ v, (L v).ncard = 1) ∧ ¬ H.HasIndepTransversal L := by
  let G : SimpleGraph Bool := SimpleGraph.mk (fun a b ↦ a ≠ b) ⟨fun _ _ h ↦ h.symm⟩
    ⟨fun _ h ↦ h rfl⟩
  let L : Bool → Set Bool := fun b ↦ {b}
  refine ⟨G, G, {false}, {true}, {false}, {true}, L, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      simp [L, hab]
    · intro b
      exact ⟨b, rfl⟩
    · ext b
      cases b <;> simp [L]
    · intro u v huv x hx y hy hadj
      exact huv (hx ▸ hy ▸ hadj)
    · refine ⟨by simp, ?_⟩
      intro u v huv
      cases u <;> cases v <;> simp_all [G]
    · ext b; cases b <;> simp
    · refine ⟨by simp, ?_⟩
      intro u v huv
      cases u <;> cases v <;> simp_all [G]
    · ext b; cases b <;> simp
    · intro v hv; simp [L, Set.mem_singleton_iff.mp hv]
    · intro w hw; simp [L, Set.mem_singleton_iff.mp hw]
  · intro b
    simp [L]
  · rintro ⟨I, hIndep, _, huniq⟩
    obtain ⟨x₀, ⟨hx₀I, hx₀L⟩, _⟩ := huniq false
    obtain ⟨x₁, ⟨hx₁I, hx₁L⟩, _⟩ := huniq true
    have h0 : x₀ = false := Set.mem_singleton_iff.mp hx₀L
    have h1 : x₁ = true := Set.mem_singleton_iff.mp hx₁L
    subst h0; subst h1
    exact hIndep hx₀I hx₁I (by decide) (by simp [G])

end Examples

end SimpleGraph
