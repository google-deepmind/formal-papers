module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Instances.ENat

/-!
# Majority Colorings of Digraphs, Simple Graphs, and Edge-Weighted Multigraphs

This module develops the theory of majority colorings and majority $k$-colorability on digraphs of
arbitrary cardinality, simple undirected graphs, and edge-weighted undirected multigraphs:

1. **Monochromatic and bichromatic out-neighborhoods and majority colorings of digraphs**:
   `Digraph.sameColorOutNeighborSet`, `Digraph.diffColorOutNeighborSet`,
   `Digraph.IsMajorityColoring`, and `Digraph.IsMajorityColorable` on arbitrary universe-polymorphic
   vertex types `V` and color types `α`; disjoint out-neighborhood decomposition, injective color
   relabeling, monotonicity in the color count `k`, digraph isomorphism invariance, `Set.ncard`
   characterizations on finite out-neighborhoods, low-outdegree structural rules (outdegree `1`
   inversion and outdegree `3` majority exclusion), and acyclicity preservation under adjoining a
   sink vertex (`Digraph.IsAcyclic.of_induce_compl_singleton_isSink`).
2. **Reverse topological majority $2$-colorability of finite acyclic digraphs**:
   `Digraph.IsAcyclic.isMajorityColorable_two` proving by reverse topological greedy coloring that
   every finite acyclic digraph is majority $2$-colorable, paired with the sharpness witness
   `Digraph.exists_fin_three_not_isMajorityColorable_two_and_isMajorityColorable_three` on the
   directed $3$-cycle.
3. **Simple graphs, edge-weighted undirected multigraphs, max-cut majority $2$-colorability, and
   open conjectures**:
   `SimpleGraph.sameColorNeighborSet`, `SimpleGraph.diffColorNeighborSet`,
   `SimpleGraph.IsMajorityColoring`, `SimpleGraph.IsMajorityColorable`, equivalence with
   `G.toDigraph`, `SimpleGraph.UnfriendlyPartitionConjecture`, edge-weighted multigraph majority
   colorings `SimpleGraph.EdgeLabeling.IsMajorityColoring` and
   `SimpleGraph.EdgeLabeling.IsMajorityColorable` valued in `ℕ∞`, the max-cut proof that every
   finite edge-weighted undirected multigraph (`SimpleGraph.EdgeLabeling.isMajorityColorable_two`)
   and every finite simple graph (`SimpleGraph.isMajorityColorable_two`) is majority $2$-colorable,
   and `SimpleGraph.CountableMultigraphNotMajorityThreeColorableConjecture`.

## Main declarations

- `Digraph.sameColorOutNeighborSet`, `Digraph.diffColorOutNeighborSet`,
  `Digraph.IsMajorityColoring`, `Digraph.IsMajorityColorable`
- `Digraph.IsMajorityColoring.ncard_le_ncard`, `Digraph.isMajorityColoring_of_forall_ncard_le`,
  `Digraph.IsMajorityColoring.ne_of_outNeighborSet_eq_singleton`,
  `Digraph.IsMajorityColoring.not_eq_and_eq_of_outNeighborSet_eq_insert_pair`
- `Digraph.IsAcyclic.of_induce_compl_singleton_isSink`,
  `Digraph.IsAcyclic.isMajorityColorable_two`,
  `Digraph.exists_fin_three_not_isMajorityColorable_two_and_isMajorityColorable_three`
- `SimpleGraph.sameColorNeighborSet`, `SimpleGraph.diffColorNeighborSet`,
  `SimpleGraph.IsMajorityColoring`, `SimpleGraph.IsMajorityColorable`,
  `SimpleGraph.UnfriendlyPartitionConjecture`
- `SimpleGraph.EdgeLabeling.sameColorWeight`, `SimpleGraph.EdgeLabeling.diffColorWeight`,
  `SimpleGraph.EdgeLabeling.IsMajorityColoring`, `SimpleGraph.EdgeLabeling.IsMajorityColorable`,
  `SimpleGraph.EdgeLabeling.isMajorityColorable_two`, `SimpleGraph.isMajorityColorable_two`,
  `SimpleGraph.CountableMultigraphNotMajorityThreeColorableConjecture`

## References

* Bartłomiej Bosek, Aleksander Katan, *A Note About Majority Colorings of Countable DAGs*,
  arXiv:2406.04189 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Relation
open scoped Cardinal Finset

namespace Digraph

section MajorityColoring

universe u₁ u₂
variable {V : Type u₁} {W : Type u₂} {α β : Type*}

/-- The monochromatic out-neighborhood `{u | D.Adj v u ∧ φ u = φ v}` of a vertex `v` in a digraph
`D` under a vertex coloring `φ : V → α`. -/
def sameColorOutNeighborSet (D : Digraph V) (φ : V → α) (v : V) : Set V :=
  {u : V | D.Adj v u ∧ φ u = φ v}

/-- Definitional unfolding of `Digraph.sameColorOutNeighborSet`. -/
lemma sameColorOutNeighborSet_def (D : Digraph V) (φ : V → α) (v : V) :
    D.sameColorOutNeighborSet φ v = {u : V | D.Adj v u ∧ φ u = φ v} := rfl

/-- Membership characterization for `Digraph.sameColorOutNeighborSet`. -/
@[simp, grind =] theorem mem_sameColorOutNeighborSet_iff {D : Digraph V} {φ : V → α} {v u : V} :
    u ∈ D.sameColorOutNeighborSet φ v ↔ D.Adj v u ∧ φ u = φ v := .rfl

/-- The monochromatic out-neighborhood of `v` is a subset of `D.outNeighborSet v`. -/
theorem sameColorOutNeighborSet_subset_outNeighborSet (D : Digraph V) (φ : V → α) (v : V) :
    D.sameColorOutNeighborSet φ v ⊆ D.outNeighborSet v := fun _ hu ↦ hu.1

/-- In the empty digraph `⊥`, every monochromatic out-neighborhood is empty. -/
@[simp] theorem sameColorOutNeighborSet_bot (φ : V → α) (v : V) :
    (⊥ : Digraph V).sameColorOutNeighborSet φ v = ∅ := by ext; simp

/-- At a sink vertex `v`, the monochromatic out-neighborhood is empty. -/
theorem sameColorOutNeighborSet_eq_empty_of_isSink {D : Digraph V} {v : V} (hv : D.IsSink v)
    (φ : V → α) : D.sameColorOutNeighborSet φ v = ∅ :=
  Set.eq_empty_of_subset (D.sameColorOutNeighborSet_subset_outNeighborSet φ v)
    (D.isSink_iff_outNeighborSet_eq_empty.mp hv)

/-- The bichromatic out-neighborhood `{u | D.Adj v u ∧ φ u ≠ φ v}` of a vertex `v` in a digraph `D`
under a vertex coloring `φ : V → α`. -/
def diffColorOutNeighborSet (D : Digraph V) (φ : V → α) (v : V) : Set V :=
  {u : V | D.Adj v u ∧ φ u ≠ φ v}

/-- Definitional unfolding of `Digraph.diffColorOutNeighborSet`. -/
lemma diffColorOutNeighborSet_def (D : Digraph V) (φ : V → α) (v : V) :
    D.diffColorOutNeighborSet φ v = {u : V | D.Adj v u ∧ φ u ≠ φ v} := rfl

/-- Membership characterization for `Digraph.diffColorOutNeighborSet`. -/
@[simp, grind =] theorem mem_diffColorOutNeighborSet_iff {D : Digraph V} {φ : V → α} {v u : V} :
    u ∈ D.diffColorOutNeighborSet φ v ↔ D.Adj v u ∧ φ u ≠ φ v := .rfl

/-- The bichromatic out-neighborhood of `v` is a subset of `D.outNeighborSet v`. -/
theorem diffColorOutNeighborSet_subset_outNeighborSet (D : Digraph V) (φ : V → α) (v : V) :
    D.diffColorOutNeighborSet φ v ⊆ D.outNeighborSet v := fun _ hu ↦ hu.1

/-- In the empty digraph `⊥`, every bichromatic out-neighborhood is empty. -/
@[simp] theorem diffColorOutNeighborSet_bot (φ : V → α) (v : V) :
    (⊥ : Digraph V).diffColorOutNeighborSet φ v = ∅ := by ext; simp

/-- At a sink vertex `v`, the bichromatic out-neighborhood is empty. -/
theorem diffColorOutNeighborSet_eq_empty_of_isSink {D : Digraph V} {v : V} (hv : D.IsSink v)
    (φ : V → α) : D.diffColorOutNeighborSet φ v = ∅ :=
  Set.eq_empty_of_subset (D.diffColorOutNeighborSet_subset_outNeighborSet φ v)
    (D.isSink_iff_outNeighborSet_eq_empty.mp hv)

/-- The monochromatic and bichromatic out-neighborhoods of `v` are disjoint. -/
theorem disjoint_sameColorOutNeighborSet_diffColorOutNeighborSet (D : Digraph V) (φ : V → α)
    (v : V) : Disjoint (D.sameColorOutNeighborSet φ v) (D.diffColorOutNeighborSet φ v) :=
  Set.disjoint_left.mpr fun _ hs hd ↦ hd.2 hs.2

/-- The monochromatic and bichromatic out-neighborhoods partition `D.outNeighborSet v`. -/
theorem sameColorOutNeighborSet_union_diffColorOutNeighborSet (D : Digraph V) (φ : V → α) (v : V) :
    D.sameColorOutNeighborSet φ v ∪ D.diffColorOutNeighborSet φ v = D.outNeighborSet v := by
  ext u
  simp only [Set.mem_union, mem_sameColorOutNeighborSet_iff, mem_diffColorOutNeighborSet_iff,
    mem_outNeighborSet_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by by_cases hc : φ u = φ v <;> tauto⟩

/-- A vertex coloring `φ : V → α` of a digraph `D` is a *majority coloring* if for every vertex
`v : V`, the cardinal of monochromatic out-neighbors of `v` is at most the cardinal of bichromatic
out-neighbors of `v`. -/
def IsMajorityColoring (D : Digraph V) (φ : V → α) : Prop :=
  ∀ v : V, #(D.sameColorOutNeighborSet φ v) ≤ #(D.diffColorOutNeighborSet φ v)

/-- Definitional unfolding of `Digraph.IsMajorityColoring`. -/
lemma isMajorityColoring_def (D : Digraph V) (φ : V → α) :
    D.IsMajorityColoring φ =
      ∀ v : V, #(D.sameColorOutNeighborSet φ v) ≤ #(D.diffColorOutNeighborSet φ v) := rfl

/-- Characterization of `Digraph.IsMajorityColoring`. -/
@[grind =] theorem isMajorityColoring_iff {D : Digraph V} {φ : V → α} :
    D.IsMajorityColoring φ ↔
      ∀ v : V, #(D.sameColorOutNeighborSet φ v) ≤ #(D.diffColorOutNeighborSet φ v) := .rfl

/-- Every coloring of the empty digraph `⊥` is a majority coloring. -/
@[simp] theorem isMajorityColoring_bot (φ : V → α) : (⊥ : Digraph V).IsMajorityColoring φ := by
  intro v; simp

/-- Post-composing a majority coloring with an injective function preserves the majority coloring
property. -/
theorem IsMajorityColoring.comp_injective {D : Digraph V} {φ : V → α} (hφ : D.IsMajorityColoring φ)
    {f : α → β} (hf : Injective f) : D.IsMajorityColoring (f ∘ φ) := by
  intro v
  have hs : D.sameColorOutNeighborSet (f ∘ φ) v = D.sameColorOutNeighborSet φ v := by
    ext u; simp [hf.eq_iff]
  have hd : D.diffColorOutNeighborSet (f ∘ φ) v = D.diffColorOutNeighborSet φ v := by
    ext u; simp [hf.eq_iff]
  rw [hs, hd]
  exact hφ v

private def isoSameColorEquiv {D : Digraph V} {E : Digraph W} (e : D.Iso E) (φ : W → α) (x : V) :
    D.sameColorOutNeighborSet (φ ∘ e) x ≃ E.sameColorOutNeighborSet φ (e x) where
  toFun a := ⟨e a.val, (e.map_rel_iff).mpr a.property.1, a.property.2⟩
  invFun b := ⟨e.symm b.val,
    (e.map_rel_iff).mp (by simpa using b.property.1),
    by simpa [Function.comp_apply] using b.property.2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

private def isoDiffColorEquiv {D : Digraph V} {E : Digraph W} (e : D.Iso E) (φ : W → α) (x : V) :
    D.diffColorOutNeighborSet (φ ∘ e) x ≃ E.diffColorOutNeighborSet φ (e x) where
  toFun a := ⟨e a.val, (e.map_rel_iff).mpr a.property.1, a.property.2⟩
  invFun b := ⟨e.symm b.val,
    (e.map_rel_iff).mp (by simpa using b.property.1),
    by simpa [Function.comp_apply] using b.property.2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

/-- Pullback of majority colorings along a digraph isomorphism `e : D.Iso E`. -/
theorem Iso.isMajorityColoring_iff {D : Digraph V} {E : Digraph W} (e : D.Iso E) {φ : W → α} :
    D.IsMajorityColoring (φ ∘ e) ↔ E.IsMajorityColoring φ := by
  have hpoint : ∀ x : V,
      (#(D.sameColorOutNeighborSet (φ ∘ e) x) ≤ #(D.diffColorOutNeighborSet (φ ∘ e) x)) ↔
        (#(E.sameColorOutNeighborSet φ (e x)) ≤ #(E.diffColorOutNeighborSet φ (e x))) := by
    intro x
    rw [← Cardinal.lift_le.{u₂},
      Cardinal.lift_mk_eq'.mpr ⟨isoSameColorEquiv e φ x⟩,
      Cardinal.lift_mk_eq'.mpr ⟨isoDiffColorEquiv e φ x⟩,
      Cardinal.lift_le.{u₁}]
  constructor
  · intro h w
    have hw := (hpoint (e.symm w)).mp (h (e.symm w))
    simpa [e.apply_symm_apply] using hw
  · intro h x
    exact (hpoint x).mpr (h (e x))

/-- If `φ` is a majority coloring of `D` and `v` has finite out-neighborhood, then the `Set.ncard`
of monochromatic out-neighbors of `v` is at most that of bichromatic out-neighbors of `v`. -/
theorem IsMajorityColoring.ncard_le_ncard {D : Digraph V} {φ : V → α} (hφ : D.IsMajorityColoring φ)
    {v : V} (hfin : (D.outNeighborSet v).Finite) :
    (D.sameColorOutNeighborSet φ v).ncard ≤ (D.diffColorOutNeighborSet φ v).ncard := by
  have hfs : (D.sameColorOutNeighborSet φ v).Finite :=
    hfin.subset (D.sameColorOutNeighborSet_subset_outNeighborSet φ v)
  have hfd : (D.diffColorOutNeighborSet φ v).Finite :=
    hfin.subset (D.diffColorOutNeighborSet_subset_outNeighborSet φ v)
  have hcard := hφ v
  rw [← Set.cast_ncard hfs, ← Set.cast_ncard hfd, Nat.cast_le] at hcard
  exact hcard

/-- If at every vertex `v`, the out-neighborhood of `v` is finite and
`(sameColorOutNeighborSet).ncard ≤ (diffColorOutNeighborSet).ncard`, then `φ` is a majority
coloring of `D`. -/
theorem isMajorityColoring_of_forall_ncard_le {D : Digraph V} {φ : V → α}
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (hle : ∀ v : V,
      (D.sameColorOutNeighborSet φ v).ncard ≤ (D.diffColorOutNeighborSet φ v).ncard) :
    D.IsMajorityColoring φ := by
  intro v
  have hfs : (D.sameColorOutNeighborSet φ v).Finite :=
    (hfin v).subset (D.sameColorOutNeighborSet_subset_outNeighborSet φ v)
  have hfd : (D.diffColorOutNeighborSet φ v).Finite :=
    (hfin v).subset (D.diffColorOutNeighborSet_subset_outNeighborSet φ v)
  rw [← Set.cast_ncard hfs, ← Set.cast_ncard hfd, Nat.cast_le]
  exact hle v

/-- **Outdegree-$1$ inversion rule**: if `v` has a single out-neighbor `u` (`D.outNeighborSet v =
{u}`) and `φ` is a majority coloring of `D`, then `φ u ≠ φ v`. -/
theorem IsMajorityColoring.ne_of_outNeighborSet_eq_singleton {D : Digraph V} {φ : V → α}
    (hφ : D.IsMajorityColoring φ) {v u : V} (hout : D.outNeighborSet v = {u}) :
    φ u ≠ φ v := by
  intro heq
  have hfin : (D.outNeighborSet v).Finite := by rw [hout]; exact Set.finite_singleton u
  have hle := hφ.ncard_le_ncard hfin
  have hs : D.sameColorOutNeighborSet φ v = {u} := by
    ext x
    simp only [mem_sameColorOutNeighborSet_iff, ← mem_outNeighborSet_iff, hout,
      Set.mem_singleton_iff]
    exact ⟨And.left, fun h ↦ ⟨h, h ▸ heq⟩⟩
  have hd : D.diffColorOutNeighborSet φ v = ∅ := by
    ext x
    simp only [mem_diffColorOutNeighborSet_iff, ← mem_outNeighborSet_iff, hout,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    exact not_not.mpr heq
  rw [hs, hd, Set.ncard_singleton, Set.ncard_empty] at hle
  omega

/-- **Outdegree-$3$ majority exclusion rule**: if `D.outNeighborSet v = {u₁, u₂, u₃}` and `u₁ ≠ u₂`,
then under any majority coloring `φ` of `D`, `u₁` and `u₂` cannot both have color `φ v`. -/
theorem IsMajorityColoring.not_eq_and_eq_of_outNeighborSet_eq_insert_pair {D : Digraph V}
    {φ : V → α} (hφ : D.IsMajorityColoring φ) {v u₁ u₂ u₃ : V}
    (hout : D.outNeighborSet v = {u₁, u₂, u₃}) (h12 : u₁ ≠ u₂) :
    ¬ (φ u₁ = φ v ∧ φ u₂ = φ v) := by
  rintro ⟨hc1, hc2⟩
  have hfin : (D.outNeighborSet v).Finite := by
    rw [hout]; exact ((Set.finite_singleton u₃).insert u₂).insert u₁
  have hle := hφ.ncard_le_ncard hfin
  have hfs : (D.sameColorOutNeighborSet φ v).Finite :=
    hfin.subset (D.sameColorOutNeighborSet_subset_outNeighborSet φ v)
  have hfd : (D.diffColorOutNeighborSet φ v).Finite :=
    hfin.subset (D.diffColorOutNeighborSet_subset_outNeighborSet φ v)
  have hunion := D.sameColorOutNeighborSet_union_diffColorOutNeighborSet φ v
  have hdisj := D.disjoint_sameColorOutNeighborSet_diffColorOutNeighborSet φ v
  have hsum : (D.sameColorOutNeighborSet φ v).ncard + (D.diffColorOutNeighborSet φ v).ncard =
      (D.outNeighborSet v).ncard := by
    rw [← Set.ncard_union_eq hdisj hfs hfd, hunion]
  have hcard3 : (D.outNeighborSet v).ncard ≤ 3 := by
    rw [hout]
    exact (Set.ncard_insert_le u₁ _).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le u₂ _).trans
        (by rw [Set.ncard_singleton])) 1)
  have hpair : ({u₁, u₂} : Set V) ⊆ D.sameColorOutNeighborSet φ v := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨by rw [← mem_outNeighborSet_iff, hout]; simp, hc1⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨by rw [← mem_outNeighborSet_iff, hout]; simp, hc2⟩
  have h2 : 2 ≤ (D.sameColorOutNeighborSet φ v).ncard := by
    have h := Set.ncard_le_ncard hpair hfs
    rwa [Set.ncard_pair h12] at h
  omega

/-- A digraph `D` is *majority $k$-colorable* if it admits a majority coloring with values in
`Fin k`. -/
def IsMajorityColorable (D : Digraph V) (k : ℕ) : Prop :=
  ∃ φ : V → Fin k, D.IsMajorityColoring φ

/-- Definitional unfolding of `Digraph.IsMajorityColorable`. -/
lemma isMajorityColorable_def (D : Digraph V) (k : ℕ) :
    D.IsMajorityColorable k = ∃ φ : V → Fin k, D.IsMajorityColoring φ := rfl

/-- Characterization of `Digraph.IsMajorityColorable`. -/
@[grind =] theorem isMajorityColorable_iff {D : Digraph V} {k : ℕ} :
    D.IsMajorityColorable k ↔ ∃ φ : V → Fin k, D.IsMajorityColoring φ := .rfl

/-- The empty digraph `⊥` is majority $k$-colorable for every `k ≥ 1`. -/
theorem isMajorityColorable_bot {k : ℕ} (hk : 0 < k) :
    (⊥ : Digraph V).IsMajorityColorable k :=
  ⟨fun _ ↦ ⟨0, hk⟩, isMajorityColoring_bot _⟩

/-- Majority $k$-colorability is monotone in the number of colors `k`. -/
theorem IsMajorityColorable.mono {D : Digraph V} {k l : ℕ} (h : D.IsMajorityColorable k)
    (hkl : k ≤ l) : D.IsMajorityColorable l := by
  rcases h with ⟨φ, hφ⟩
  exact ⟨Fin.castLE hkl ∘ φ, hφ.comp_injective (Fin.castLE_injective hkl)⟩

/-- Majority $k$-colorability is invariant under digraph isomorphism. -/
theorem Iso.isMajorityColorable_iff {D : Digraph V} {E : Digraph W} (e : D.Iso E) {k : ℕ} :
    D.IsMajorityColorable k ↔ E.IsMajorityColorable k := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ ∘ e.symm, (Iso.isMajorityColoring_iff (e := (e.symm : E.Iso D))).mpr hφ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ ∘ e, (e.isMajorityColoring_iff).mpr hφ⟩

/-- A digraph `D` on `V` is majority $0$-colorable if and only if `V` is empty. -/
@[simp] theorem isMajorityColorable_zero_iff {D : Digraph V} :
    D.IsMajorityColorable 0 ↔ IsEmpty V := by
  constructor
  · rintro ⟨φ, _⟩
    exact ⟨fun v ↦ Fin.elim0 (φ v)⟩
  · intro h
    exact ⟨fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v⟩

/-- If `T` is a sink of `D` (`D.IsSink T`) and the induced subdigraph on `{v | v ≠ T}` is acyclic,
then `D` itself is acyclic. -/
theorem IsAcyclic.of_induce_compl_singleton_isSink {D : Digraph V} {T : V} (hT : D.IsSink T)
    (hsub : (D.induce {v : V | v ≠ T}).IsAcyclic) : D.IsAcyclic := by
  have hne : ∀ {u v : V}, TransGen D.Adj u v → u ≠ T := by
    intro u v huv
    induction huv with
    | @single b h => exact fun hu ↦ hT.not_adj b (hu ▸ h)
    | tail _ _ ih => exact ih
  have lift : ∀ {u v : V}, TransGen D.Adj u v → (hu : u ≠ T) → (hv : v ≠ T) →
      TransGen (D.induce {x : V | x ≠ T}).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | single h =>
      intro hu hv
      exact .single (D.induce_adj.mpr h)
    | @tail b c hab hbc ih =>
      intro hu hc
      have hb : b ≠ T := fun h ↦ hT.not_adj c (h ▸ hbc)
      exact .tail (ih hu hb) (D.induce_adj.mpr hbc)
  intro v hv
  exact hsub ⟨v, hne hv⟩ (lift hv (hne hv) (hne hv))

end MajorityColoring

section FiniteAcyclicMajorityTwo

variable {V : Type*}

private theorem fin2_ne_zero_iff (c : Fin 2) : c ≠ 0 ↔ c = 1 := by
  revert c; decide

private theorem fin2_ne_one_iff (c : Fin 2) : c ≠ 1 ↔ c = 0 := by
  revert c; decide

/-- Recursive step coloring vertices of `Fin n` in reverse order `n - 1, n - 2, ..., 0`: at step
`k`, if `i = n - 1 - k < n`, we color vertex `i` with `0` when at least half of its higher-indexed
out-neighbors have color `1`, and with `1` otherwise. -/
private noncomputable def greedyDagColorAux {n : ℕ} (E : Digraph (Fin n)) : ℕ → Fin n → Fin 2
  | 0 => fun _ ↦ 0
  | k + 1 =>
    let prev := greedyDagColorAux E k
    if hk : k < n then
      let v : Fin n := ⟨n - 1 - k, by omega⟩
      let s0 := (E.outNeighborSet v ∩ {u : Fin n | prev u = 0}).ncard
      let s1 := (E.outNeighborSet v ∩ {u : Fin n | prev u = 1}).ncard
      let c : Fin 2 := if s0 ≤ s1 then 0 else 1
      Function.update prev v c
    else
      prev

private theorem greedyDagColorAux_eq_of_lt {n : ℕ} (E : Digraph (Fin n)) (k : ℕ) (hk : k ≤ n)
    (u : Fin n) (hu : n - k ≤ u.val) : greedyDagColorAux E k u = greedyDagColorAux E n u := by
  have hstep : ∀ m : ℕ, k ≤ m → greedyDagColorAux E m u = greedyDagColorAux E k u := by
    intro m hkm
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hkm ih =>
      simp only [greedyDagColorAux]
      by_cases hm : m < n
      · simp only [dite_eq_left hm]
        have hne : u ≠ ⟨n - 1 - m, by omega⟩ := by
          intro h
          have hval : u.val = n - 1 - m := congrArg Fin.val h
          omega
        rw [Function.update_of_ne hne, ih]
      · simp only [dite_eq_right hm, ih]
  exact (hstep n hk).symm

/-- Any digraph `E` on `Fin n` whose arcs strictly increase indices (`E.Adj i j → i < j`) admits a
majority $2$-coloring. -/
private theorem isMajorityColorable_two_of_lt {n : ℕ} (E : Digraph (Fin n))
    (hlt : ∀ ⦃i j : Fin n⦄, E.Adj i j → i < j) : E.IsMajorityColorable 2 := by
  let φ := greedyDagColorAux E n
  refine ⟨φ, isMajorityColoring_of_forall_ncard_le (fun _ ↦ Set.toFinite _) fun v ↦ ?_⟩
  let k := n - 1 - v.val
  have hk : k < n := by omega
  have hv_eq : (⟨n - 1 - k, by omega⟩ : Fin n) = v := by ext; dsimp [k]; omega
  let prev := greedyDagColorAux E k
  have hprev_out : ∀ u ∈ E.outNeighborSet v, prev u = φ u := by
    intro u hu
    have huv : v.val < u.val := hlt hu
    exact greedyDagColorAux_eq_of_lt E k (by omega) u (by omega)
  have hφv : φ v = greedyDagColorAux E (k + 1) v :=
    (greedyDagColorAux_eq_of_lt E (k + 1) (by omega) v (by omega)).symm
  have hstep : greedyDagColorAux E (k + 1) v =
      if (E.outNeighborSet v ∩ {u : Fin n | prev u = 0}).ncard ≤
          (E.outNeighborSet v ∩ {u : Fin n | prev u = 1}).ncard
      then (0 : Fin 2) else 1 := by
    simp only [greedyDagColorAux, dite_eq_left hk, hv_eq, Function.update_self]
    rfl
  have heq0 : E.outNeighborSet v ∩ {u : Fin n | prev u = 0} =
      E.outNeighborSet v ∩ {u : Fin n | φ u = 0} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
    intro hu
    rw [hprev_out u hu]
  have heq1 : E.outNeighborSet v ∩ {u : Fin n | prev u = 1} =
      E.outNeighborSet v ∩ {u : Fin n | φ u = 1} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
    intro hu
    rw [hprev_out u hu]
  rw [heq0, heq1] at hstep
  rw [hstep] at hφv
  split_ifs at hφv with hle
  · have hs : E.sameColorOutNeighborSet φ v = E.outNeighborSet v ∩ {u : Fin n | φ u = 0} := by
      ext u; simp [sameColorOutNeighborSet, hφv]
    have hd : E.diffColorOutNeighborSet φ v = E.outNeighborSet v ∩ {u : Fin n | φ u = 1} := by
      ext u
      simp [diffColorOutNeighborSet, hφv, fin2_ne_zero_iff]
    rw [hs, hd]
    exact hle
  · have hs : E.sameColorOutNeighborSet φ v = E.outNeighborSet v ∩ {u : Fin n | φ u = 1} := by
      ext u; simp [sameColorOutNeighborSet, hφv]
    have hd : E.diffColorOutNeighborSet φ v = E.outNeighborSet v ∩ {u : Fin n | φ u = 0} := by
      ext u
      simp [diffColorOutNeighborSet, hφv, fin2_ne_one_iff]
    rw [hs, hd]
    omega

/-- **Every finite acyclic digraph is majority $2$-colorable**: proved by sorting the digraph
topologically and coloring vertices greedily in reverse topological order. -/
theorem IsAcyclic.isMajorityColorable_two [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.IsMajorityColorable 2 := by
  cases nonempty_fintype V
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hD
  let E : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ D.Adj (σ.symm i) (σ.symm j)⟩
  have hIso : D.Iso E :=
    { toEquiv := σ
      map_rel_iff' := by
        intro u v
        change D.Adj (σ.symm (σ u)) (σ.symm (σ v)) ↔ D.Adj u v
        simp }
  refine (hIso.isMajorityColorable_iff).mpr (isMajorityColorable_two_of_lt E fun i j hij ↦ ?_)
  simpa using hσ hij

/-- **Sharpness witness**: the directed $3$-cycle on `Fin 3` (`0 → 1 → 2 → 0`) is loopless and
oriented, is not majority $2$-colorable, and is majority $3$-colorable. -/
theorem exists_fin_three_not_isMajorityColorable_two_and_isMajorityColorable_three :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ D.IsOriented ∧
      ¬ D.IsMajorityColorable 2 ∧ D.IsMajorityColorable 3 := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro v
    revert v
    decide
  · intro u v
    revert u v
    decide
  · rintro ⟨φ, hφ⟩
    have h0 : D.outNeighborSet 0 = {1} := by
      ext x; simp only [mem_outNeighborSet_iff, Set.mem_singleton_iff, D]; revert x; decide
    have h1 : D.outNeighborSet 1 = {2} := by
      ext x; simp only [mem_outNeighborSet_iff, Set.mem_singleton_iff, D]; revert x; decide
    have h2 : D.outNeighborSet 2 = {0} := by
      ext x; simp only [mem_outNeighborSet_iff, Set.mem_singleton_iff, D]; revert x; decide
    have hne01 : φ 1 ≠ φ 0 := hφ.ne_of_outNeighborSet_eq_singleton h0
    have hne12 : φ 2 ≠ φ 1 := hφ.ne_of_outNeighborSet_eq_singleton h1
    have hne20 : φ 0 ≠ φ 2 := hφ.ne_of_outNeighborSet_eq_singleton h2
    have hval0 := (φ 0).isLt
    have hval1 := (φ 1).isLt
    have hval2 := (φ 2).isLt
    have hv01 : (φ 1).val ≠ (φ 0).val := fun h ↦ hne01 (Fin.ext h)
    have hv12 : (φ 2).val ≠ (φ 1).val := fun h ↦ hne12 (Fin.ext h)
    have hv20 : (φ 0).val ≠ (φ 2).val := fun h ↦ hne20 (Fin.ext h)
    omega
  · refine ⟨id, isMajorityColoring_of_forall_ncard_le (fun _ ↦ Set.toFinite _) fun v ↦ ?_⟩
    have hs : D.sameColorOutNeighborSet id v = ∅ := by
      ext u
      simp only [mem_sameColorOutNeighborSet_iff, id_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      revert u v
      decide
    rw [hs, Set.ncard_empty]
    exact Nat.zero_le _

end FiniteAcyclicMajorityTwo

end Digraph

namespace SimpleGraph

section SimpleGraphMajority

variable {V α : Type*}

/-- The monochromatic neighborhood `{u | G.Adj v u ∧ φ u = φ v}` of a vertex `v` in a simple graph
`G` under a coloring `φ : V → α`. -/
def sameColorNeighborSet (G : SimpleGraph V) (φ : V → α) (v : V) : Set V :=
  {u : V | G.Adj v u ∧ φ u = φ v}

/-- Definitional unfolding of `SimpleGraph.sameColorNeighborSet`. -/
lemma sameColorNeighborSet_def (G : SimpleGraph V) (φ : V → α) (v : V) :
    G.sameColorNeighborSet φ v = {u : V | G.Adj v u ∧ φ u = φ v} := rfl

/-- Membership characterization for `SimpleGraph.sameColorNeighborSet`. -/
@[simp, grind =] theorem mem_sameColorNeighborSet_iff {G : SimpleGraph V} {φ : V → α} {v u : V} :
    u ∈ G.sameColorNeighborSet φ v ↔ G.Adj v u ∧ φ u = φ v := .rfl

/-- The bichromatic neighborhood `{u | G.Adj v u ∧ φ u ≠ φ v}` of a vertex `v` in a simple graph
`G` under a coloring `φ : V → α`. -/
def diffColorNeighborSet (G : SimpleGraph V) (φ : V → α) (v : V) : Set V :=
  {u : V | G.Adj v u ∧ φ u ≠ φ v}

/-- Definitional unfolding of `SimpleGraph.diffColorNeighborSet`. -/
lemma diffColorNeighborSet_def (G : SimpleGraph V) (φ : V → α) (v : V) :
    G.diffColorNeighborSet φ v = {u : V | G.Adj v u ∧ φ u ≠ φ v} := rfl

/-- Membership characterization for `SimpleGraph.diffColorNeighborSet`. -/
@[simp, grind =] theorem mem_diffColorNeighborSet_iff {G : SimpleGraph V} {φ : V → α} {v u : V} :
    u ∈ G.diffColorNeighborSet φ v ↔ G.Adj v u ∧ φ u ≠ φ v := .rfl

/-- A coloring `φ : V → α` of a simple graph `G` is a *majority coloring* if for every vertex
`v : V`, `#(G.sameColorNeighborSet φ v) ≤ #(G.diffColorNeighborSet φ v)`. -/
def IsMajorityColoring (G : SimpleGraph V) (φ : V → α) : Prop :=
  ∀ v : V, #(G.sameColorNeighborSet φ v) ≤ #(G.diffColorNeighborSet φ v)

/-- Definitional unfolding of `SimpleGraph.IsMajorityColoring`. -/
lemma isMajorityColoring_def (G : SimpleGraph V) (φ : V → α) :
    G.IsMajorityColoring φ =
      ∀ v : V, #(G.sameColorNeighborSet φ v) ≤ #(G.diffColorNeighborSet φ v) := rfl

/-- Characterization of `SimpleGraph.IsMajorityColoring`. -/
@[grind =] theorem isMajorityColoring_iff {G : SimpleGraph V} {φ : V → α} :
    G.IsMajorityColoring φ ↔
      ∀ v : V, #(G.sameColorNeighborSet φ v) ≤ #(G.diffColorNeighborSet φ v) := .rfl

/-- A coloring `φ` is a majority coloring of `G.toDigraph` if and only if it is a majority coloring
of `G`. -/
@[simp] theorem isMajorityColoring_toDigraph_iff {G : SimpleGraph V} {φ : V → α} :
    G.toDigraph.IsMajorityColoring φ ↔ G.IsMajorityColoring φ := .rfl

/-- A simple graph `G` is *majority $k$-colorable* if it admits a majority coloring `V → Fin k`. -/
def IsMajorityColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ φ : V → Fin k, G.IsMajorityColoring φ

/-- Definitional unfolding of `SimpleGraph.IsMajorityColorable`. -/
lemma isMajorityColorable_def (G : SimpleGraph V) (k : ℕ) :
    G.IsMajorityColorable k = ∃ φ : V → Fin k, G.IsMajorityColoring φ := rfl

/-- Characterization of `SimpleGraph.IsMajorityColorable`. -/
@[grind =] theorem isMajorityColorable_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsMajorityColorable k ↔ ∃ φ : V → Fin k, G.IsMajorityColoring φ := .rfl

/-- `G.toDigraph` is majority $k$-colorable if and only if `G` is majority $k$-colorable. -/
@[simp] theorem isMajorityColorable_toDigraph_iff {G : SimpleGraph V} {k : ℕ} :
    G.toDigraph.IsMajorityColorable k ↔ G.IsMajorityColorable k := .rfl

/-- Majority $k$-colorability of simple graphs is monotone in `k`. -/
theorem IsMajorityColorable.mono {G : SimpleGraph V} {k l : ℕ} (h : G.IsMajorityColorable k)
    (hkl : k ≤ l) : G.IsMajorityColorable l :=
  isMajorityColorable_toDigraph_iff.mp
    (Digraph.IsMajorityColorable.mono (isMajorityColorable_toDigraph_iff.mpr h) hkl)

/-- **The Unfriendly Partition Conjecture**: every countable simple graph admits a majority
$2$-coloring. -/
def UnfriendlyPartitionConjecture : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V), G.IsMajorityColorable 2

/-- Definitional unfolding of `SimpleGraph.UnfriendlyPartitionConjecture`. -/
lemma unfriendlyPartitionConjecture_def :
    UnfriendlyPartitionConjecture =
      ∀ (V : Type) [Countable V] (G : SimpleGraph V), G.IsMajorityColorable 2 := rfl

/-- Characterization of `SimpleGraph.UnfriendlyPartitionConjecture`. -/
theorem unfriendlyPartitionConjecture_iff :
    UnfriendlyPartitionConjecture ↔
      ∀ (V : Type) [Countable V] (G : SimpleGraph V), G.IsMajorityColorable 2 := .rfl

end SimpleGraphMajority

namespace EdgeLabeling

section MultigraphMajority

variable {V α : Type*} {G : SimpleGraph V}

/-- Total weight in `ℕ∞` of monochromatic edges incident to `v` under a vertex coloring `φ : V → α`
and an edge-weight function `ω : G.EdgeLabeling ℕ`. -/
noncomputable def sameColorWeight (ω : G.EdgeLabeling ℕ) (φ : V → α) (v : V) : ℕ∞ := by
  classical exact ∑' u : V, if h : G.Adj v u ∧ φ u = φ v then (ω.get v u h.1 : ℕ∞) else 0

/-- Definitional unfolding of `SimpleGraph.EdgeLabeling.sameColorWeight`. -/
lemma sameColorWeight_def (ω : G.EdgeLabeling ℕ) (φ : V → α) (v : V) :
    ω.sameColorWeight φ v =
      by classical exact ∑' u : V, if h : G.Adj v u ∧ φ u = φ v then (ω.get v u h.1 : ℕ∞) else 0 :=
  rfl

/-- Total weight in `ℕ∞` of bichromatic edges incident to `v` under a vertex coloring `φ : V → α`
and an edge-weight function `ω : G.EdgeLabeling ℕ`. -/
noncomputable def diffColorWeight (ω : G.EdgeLabeling ℕ) (φ : V → α) (v : V) : ℕ∞ := by
  classical exact ∑' u : V, if h : G.Adj v u ∧ φ u ≠ φ v then (ω.get v u h.1 : ℕ∞) else 0

/-- Definitional unfolding of `SimpleGraph.EdgeLabeling.diffColorWeight`. -/
lemma diffColorWeight_def (ω : G.EdgeLabeling ℕ) (φ : V → α) (v : V) :
    ω.diffColorWeight φ v =
      by classical exact ∑' u : V, if h : G.Adj v u ∧ φ u ≠ φ v then (ω.get v u h.1 : ℕ∞) else 0 :=
  rfl

/-- A vertex coloring `φ : V → α` is a *majority coloring* of an edge-weighted undirected multigraph
`(G, ω)` if at every vertex `v`, the total weight of monochromatic incident edges is at most the
total weight of bichromatic incident edges. -/
def IsMajorityColoring (ω : G.EdgeLabeling ℕ) (φ : V → α) : Prop :=
  ∀ v : V, ω.sameColorWeight φ v ≤ ω.diffColorWeight φ v

/-- Definitional unfolding of `SimpleGraph.EdgeLabeling.IsMajorityColoring`. -/
lemma isMajorityColoring_def (ω : G.EdgeLabeling ℕ) (φ : V → α) :
    ω.IsMajorityColoring φ = ∀ v : V, ω.sameColorWeight φ v ≤ ω.diffColorWeight φ v := rfl

/-- Characterization of `SimpleGraph.EdgeLabeling.IsMajorityColoring`. -/
@[grind =] theorem isMajorityColoring_iff {ω : G.EdgeLabeling ℕ} {φ : V → α} :
    ω.IsMajorityColoring φ ↔ ∀ v : V, ω.sameColorWeight φ v ≤ ω.diffColorWeight φ v := .rfl

/-- An edge-weighted undirected multigraph `(G, ω)` is *majority $k$-colorable* if it admits a
majority coloring `V → Fin k`. -/
def IsMajorityColorable (ω : G.EdgeLabeling ℕ) (k : ℕ) : Prop :=
  ∃ φ : V → Fin k, ω.IsMajorityColoring φ

/-- Definitional unfolding of `SimpleGraph.EdgeLabeling.IsMajorityColorable`. -/
lemma isMajorityColorable_def (ω : G.EdgeLabeling ℕ) (k : ℕ) :
    ω.IsMajorityColorable k = ∃ φ : V → Fin k, ω.IsMajorityColoring φ := rfl

/-- Characterization of `SimpleGraph.EdgeLabeling.IsMajorityColorable`. -/
@[grind =] theorem isMajorityColorable_iff {ω : G.EdgeLabeling ℕ} {k : ℕ} :
    ω.IsMajorityColorable k ↔ ∃ φ : V → Fin k, ω.IsMajorityColoring φ := .rfl

/-- Monotonicity of `SimpleGraph.EdgeLabeling.IsMajorityColorable` in the number of colors `k`. -/
theorem IsMajorityColorable.mono {ω : G.EdgeLabeling ℕ} {k l : ℕ} (h : ω.IsMajorityColorable k)
    (hkl : k ≤ l) : ω.IsMajorityColorable l := by
  rcases h with ⟨φ, hφ⟩
  refine ⟨Fin.castLE hkl ∘ φ, fun v ↦ ?_⟩
  have hsw : ω.sameColorWeight (Fin.castLE hkl ∘ φ) v = ω.sameColorWeight φ v := by
    classical
    dsimp [sameColorWeight]
    congr 1
    ext u
    by_cases hadj : G.Adj v u <;> by_cases hcol : φ u = φ v <;>
      simp [hadj, hcol, (Fin.castLE_injective hkl).eq_iff]
  have hdw : ω.diffColorWeight (Fin.castLE hkl ∘ φ) v = ω.diffColorWeight φ v := by
    classical
    dsimp [diffColorWeight]
    congr 1
    ext u
    by_cases hadj : G.Adj v u <;> by_cases hcol : φ u = φ v <;>
      simp [hadj, hcol, (Fin.castLE_injective hkl).eq_iff]
  rw [hsw, hdw]
  exact hφ v

private noncomputable def edgeWeightOrZero (ω : G.EdgeLabeling ℕ) (x y : V) : ℕ := by
  classical exact if h : G.Adj x y then ω.get x y h else 0

private theorem edgeWeightOrZero_self (ω : G.EdgeLabeling ℕ) (x : V) :
    edgeWeightOrZero ω x x = 0 := by
  classical
  dsimp [edgeWeightOrZero]
  exact dite_eq_right (G.loopless.irrefl x)

private theorem edgeWeightOrZero_comm (ω : G.EdgeLabeling ℕ) (x y : V) :
    edgeWeightOrZero ω x y = edgeWeightOrZero ω y x := by
  classical
  dsimp [edgeWeightOrZero]
  by_cases h : G.Adj x y
  · rw [dite_eq_left h, dite_eq_left h.symm, ω.get_comm]
  · have h' : ¬ G.Adj y x := fun hyx ↦ h hyx.symm
    rw [dite_eq_right h, dite_eq_right h']

private theorem sameColorWeight_eq_natCast_sum [Fintype V] (ω : G.EdgeLabeling ℕ) (φ : V → Fin 2)
    (v : V) :
    ω.sameColorWeight φ v =
      ((∑ u : V, if φ u = φ v then edgeWeightOrZero ω v u else 0 : ℕ) : ℕ∞) := by
  classical
  rw [sameColorWeight_def, tsum_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp [edgeWeightOrZero]
  by_cases hadj : G.Adj v u <;> by_cases hcol : φ u = φ v <;>
    simp [hadj, hcol]

private theorem diffColorWeight_eq_natCast_sum [Fintype V] (ω : G.EdgeLabeling ℕ) (φ : V → Fin 2)
    (v : V) :
    ω.diffColorWeight φ v =
      ((∑ u : V, if φ u ≠ φ v then edgeWeightOrZero ω v u else 0 : ℕ) : ℕ∞) := by
  classical
  rw [diffColorWeight_def, tsum_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp [edgeWeightOrZero]
  by_cases hadj : G.Adj v u <;> by_cases hcol : φ u = φ v <;>
    simp [hadj, hcol]

private theorem fin2_sub_one_ne_iff (a b : Fin 2) : (b ≠ 1 - a) ↔ (b = a) := by
  revert a b; decide

private theorem fin2_one_sub_ne_iff (a b : Fin 2) : (1 - b ≠ a) ↔ (a = b) := by
  revert a b; decide

/-- **Every finite edge-weighted undirected multigraph is majority $2$-colorable**: proved by
selecting a $2$-coloring that maximizes the total weight of bichromatic edges. -/
theorem isMajorityColorable_two [Finite V] (ω : G.EdgeLabeling ℕ) :
    ω.IsMajorityColorable 2 := by
  classical
  cases nonempty_fintype V
  let b (φ : V → Fin 2) (x y : V) : ℕ := if φ y ≠ φ x then edgeWeightOrZero ω x y else 0
  let m (φ : V → Fin 2) (x y : V) : ℕ := if φ y = φ x then edgeWeightOrZero ω x y else 0
  let totalB (φ : V → Fin 2) : ℕ := ∑ x : V, ∑ y : V, b φ x y
  obtain ⟨φ, _, hmax⟩ := Finset.exists_max_image Finset.univ totalB Finset.univ_nonempty
  refine ⟨φ, fun v₀ ↦ ?_⟩
  rw [sameColorWeight_eq_natCast_sum, diffColorWeight_eq_natCast_sum, Nat.cast_le]
  let φ' : V → Fin 2 := Function.update φ v₀ (1 - φ v₀)
  have hpt : ∀ x y : V,
      b φ' x y + (if x = v₀ then b φ v₀ y else 0) + (if y = v₀ then b φ v₀ x else 0) =
        b φ x y + (if x = v₀ then m φ v₀ y else 0) + (if y = v₀ then m φ v₀ x else 0) := by
    intro x y
    by_cases hx : x = v₀ <;> by_cases hy : y = v₀
    · subst hx hy
      simp [b, m, edgeWeightOrZero_self]
    · subst hx
      have h1 : b φ' x y = m φ x y := by
        dsimp [b, m, φ']
        rw [Function.update_self, Function.update_of_ne hy]
        exact if_congr (fin2_sub_one_ne_iff (φ x) (φ y)) rfl rfl
      rw [ite_eq_left rfl, ite_eq_right hy, ite_eq_left rfl, ite_eq_right hy, h1]
      omega
    · subst hy
      have h1 : b φ' x y = m φ y x := by
        dsimp [b, m, φ']
        rw [Function.update_self, Function.update_of_ne hx, edgeWeightOrZero_comm ω x y]
        exact if_congr (fin2_one_sub_ne_iff (φ x) (φ y)) rfl rfl
      have h2 : b φ x y = b φ y x := by
        dsimp [b]
        rw [edgeWeightOrZero_comm ω x y]
        exact if_congr ne_comm rfl rfl
      rw [ite_eq_right hx, ite_eq_left rfl, ite_eq_right hx, ite_eq_left rfl, h1, h2]
      omega
    · have h1 : b φ' x y = b φ x y := by
        dsimp [b, φ']
        rw [Function.update_of_ne hx, Function.update_of_ne hy]
      rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hx, ite_eq_right hy, h1]
  have hsum := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦
    Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) ↦ hpt x y
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  have hcomm_b : (∑ x : V, ∑ y : V, if x = v₀ then b φ v₀ y else 0) = ∑ y : V, b φ v₀ y := by
    rw [Finset.sum_comm]; simp
  have hcomm_m : (∑ x : V, ∑ y : V, if x = v₀ then m φ v₀ y else 0) = ∑ y : V, m φ v₀ y := by
    rw [Finset.sum_comm]; simp
  rw [hcomm_b, hcomm_m] at hsum
  have hle : totalB φ' ≤ totalB φ := hmax φ' (Finset.mem_univ _)
  dsimp [totalB, b, m] at hsum hle ⊢
  omega

end MultigraphMajority

end EdgeLabeling

section FiniteSimpleGraphMajorityTwo

variable {V : Type*}

/-- **Every finite simple graph is majority $2$-colorable**: immediate corollary of the max-cut
majority $2$-coloring theorem for finite edge-weighted multigraphs with unit edge weights. -/
theorem isMajorityColorable_two [Finite V] (G : SimpleGraph V) :
    G.IsMajorityColorable 2 := by
  classical
  cases nonempty_fintype V
  let ω : G.EdgeLabeling ℕ := EdgeLabeling.mk (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)
  obtain ⟨φ, hφ⟩ := ω.isMajorityColorable_two
  refine ⟨φ, isMajorityColoring_toDigraph_iff.mp
    (Digraph.isMajorityColoring_of_forall_ncard_le (fun _ ↦ Set.toFinite _) fun v ↦ ?_)⟩
  have hle := hφ v
  have hs : ω.sameColorWeight φ v = ((G.toDigraph.sameColorOutNeighborSet φ v).ncard : ℕ∞) := by
    rw [EdgeLabeling.sameColorWeight_def, tsum_fintype,
      Set.ncard_eq_toFinset_card' (G.toDigraph.sameColorOutNeighborSet φ v)]
    trans ∑ u : V,
      if u ∈ (G.toDigraph.sameColorOutNeighborSet φ v).toFinset then (1 : ℕ∞) else 0
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases h : G.Adj v u ∧ φ u = φ v
      · simp only [Set.mem_toFinset, Digraph.mem_sameColorOutNeighborSet_iff,
          SimpleGraph.toDigraph_adj, h, and_self, ↓reduceIte]
        rfl
      · simp [h]
    · rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hd : ω.diffColorWeight φ v = ((G.toDigraph.diffColorOutNeighborSet φ v).ncard : ℕ∞) := by
    rw [EdgeLabeling.diffColorWeight_def, tsum_fintype,
      Set.ncard_eq_toFinset_card' (G.toDigraph.diffColorOutNeighborSet φ v)]
    trans ∑ u : V,
      if u ∈ (G.toDigraph.diffColorOutNeighborSet φ v).toFinset then (1 : ℕ∞) else 0
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases h : G.Adj v u ∧ φ u ≠ φ v
      · simp only [Set.mem_toFinset, Digraph.mem_diffColorOutNeighborSet_iff,
          SimpleGraph.toDigraph_adj, h]
        rfl
      · simp [h]
    · rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hs, hd, Nat.cast_le] at hle
  exact hle

/-- **Countable multigraph majority $3$-coloring conjecture**: there exists a countable undirected
edge-weighted multigraph `(G, ω)` that is not majority $3$-colorable. -/
def CountableMultigraphNotMajorityThreeColorableConjecture : Prop :=
  ∃ (V : Type) (_ : Countable V) (G : SimpleGraph V) (ω : G.EdgeLabeling ℕ),
    ¬ ω.IsMajorityColorable 3

/-- Definitional unfolding of
`SimpleGraph.CountableMultigraphNotMajorityThreeColorableConjecture`. -/
lemma countableMultigraphNotMajorityThreeColorableConjecture_def :
    CountableMultigraphNotMajorityThreeColorableConjecture =
      ∃ (V : Type) (_ : Countable V) (G : SimpleGraph V) (ω : G.EdgeLabeling ℕ),
        ¬ ω.IsMajorityColorable 3 := rfl

/-- Characterization of `SimpleGraph.CountableMultigraphNotMajorityThreeColorableConjecture`. -/
theorem countableMultigraphNotMajorityThreeColorableConjecture_iff :
    CountableMultigraphNotMajorityThreeColorableConjecture ↔
      ∃ (V : Type) (_ : Countable V) (G : SimpleGraph V) (ω : G.EdgeLabeling ℕ),
        ¬ ω.IsMajorityColorable 3 := .rfl

end FiniteSimpleGraphMajorityTwo

end SimpleGraph
