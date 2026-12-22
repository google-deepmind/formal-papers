module

public import PaperLib.Combinatorics.Hypergraph.TightPath
public import PaperLib.Combinatorics.Hypergraph.Degeneracy
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Shadow and Tight Trees in Finite Uniform Hypergraphs

This module develops the `(r - 1)`-shadow operator and the theory of tight `r`-trees on finite
`r`-uniform hypergraphs (`TauCeti.UniformHypergraph`):

1. **Hypergraph `(r - 1)`-shadow (`shadow`)**: `shadow`, `shadow_def`, `shadow_empty`,
   `mem_shadow_iff_exists_erase`, `erase_mem_shadow`, `card_eq_of_mem_shadow`, `mem_shadow_iff`,
   `card_shadow_le`, `shadow_mono`, `shadow_mapEquiv`, `card_shadow_mapEquiv`, and
   `Iso.card_shadow_eq`.
2. **Tight `r`-trees (`IsTightTreeOrdering`, `IsTightTree`)**: tight-tree edge orderings,
   injectivity and exact edge count (`IsTightTreeOrdering.injective`,
   `IsTightTreeOrdering.card_edges_eq`), nonemptiness and positive rank for `≥ 2` edges
   (`IsTightTree.edges_nonempty`, `IsTightTree.one_le_card_edges`,
   `IsTightTree.one_le_rank_of_two_le_card_edges`), the tight-tree vertex-count formula
   `IsTightTree.card_biUnion_eq`, single-edge tight trees (`isTightTree_singleton`), and
   equivalence/isomorphism invariance (`IsTightTree.mapEquiv`, `IsTightTree.congr`).
3. **Canonical instances and graph-tree equivalence**: tight paths (`tightPath_isTightTree`,
   `biUnion_tightPath_eq_univ`), finite simple-graph trees
   (`SimpleGraph.IsTree.toUniformHypergraph_isTightTree`,
   `SimpleGraph.IsTree.biUnion_toUniformHypergraph_eq_univ`), and the converse for `r = 2`
   (`toSimpleGraph`, `IsTightTree.isTree_toSimpleGraph`).
4. **Tight-tree decomposition (`IsTightTree.decomp`)**: every tight `r`-tree with at least two edges
   and a chosen edge `e` decomposes either by leaf-edge removal (`#S.edges + 1 = #T.edges`) or by
   splitting at `e` into two strictly smaller tight `r`-trees sharing only `e` in both edges and
   vertex support.
5. **Non-vacuity and sharpness witnesses**: path and branching `4`-edge tight `3`-trees on `Fin 6`,
   separation of the two decomposition cases, non-tight-tree witnesses (`tightCycle 2 3`,
   `complete 2 (Fin 3)`, `empty 3 (Fin 4)`), and sharpness of `1 ≤ r` in `mem_shadow_iff`.

## Main declarations

- `TauCeti.UniformHypergraph.shadow`, `shadow_def`, `shadow_empty`,
  `mem_shadow_iff_exists_erase`, `mem_shadow_iff`, `card_shadow_le`, `shadow_mono`,
  `shadow_mapEquiv`, `card_shadow_mapEquiv`
- `TauCeti.UniformHypergraph.IsTightTreeOrdering`, `IsTightTree`, `IsTightTreeOrdering.injective`,
  `IsTightTreeOrdering.card_edges_eq`, `IsTightTree.edges_nonempty`,
  `IsTightTree.one_le_card_edges`, `IsTightTree.one_le_rank_of_two_le_card_edges`,
  `IsTightTree.card_biUnion_eq`, `IsTightTree.mapEquiv`, `IsTightTree.congr`
- `TauCeti.UniformHypergraph.biUnion_tightPath_eq_univ`,
  `TauCeti.UniformHypergraph.tightPath_isTightTree`,
  `SimpleGraph.IsTree.biUnion_toUniformHypergraph_eq_univ`,
  `SimpleGraph.IsTree.toUniformHypergraph_isTightTree`, `TauCeti.UniformHypergraph.toSimpleGraph`,
  `TauCeti.UniformHypergraph.IsTightTree.isTree_toSimpleGraph`
- `TauCeti.UniformHypergraph.IsTightTree.decomp`
- `TauCeti.UniformHypergraph.branchingTightTreeThreeFin6`,
  `TauCeti.UniformHypergraph.tightPath_three_six_isTightTree`,
  `TauCeti.UniformHypergraph.branchingTightTreeThreeFin6_isTightTree`,
  `TauCeti.UniformHypergraph.not_tightCycle_two_three_isTightTree`,
  `TauCeti.UniformHypergraph.not_complete_two_fin3_isTightTree`,
  `TauCeti.UniformHypergraph.not_empty_three_fin4_isTightTree`

## References

* Dhruv Mubayi, Jacques Verstraete, *Kalai's Conjecture for Tight Trees*, arXiv:2609.08012
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Hypergraph `(r - 1)`-shadow -/

section Shadow

variable {r : ℕ} {U V : Type*}

/-- The `(r - 1)`-shadow `∂H` of an `r`-uniform hypergraph `H`, consisting of all subsets obtained
by deleting one vertex from a hyperedge of `H`. -/
def shadow [DecidableEq V] (H : UniformHypergraph r V) : Finset (Finset V) :=
  Finset.shadow H.edges

/-- Definitional unfolding of `H.shadow`. -/
lemma shadow_def [DecidableEq V] (H : UniformHypergraph r V) :
    H.shadow = Finset.shadow H.edges := by rfl

/-- The shadow of the empty `r`-uniform hypergraph is empty. -/
@[simp, grind =] lemma shadow_empty [DecidableEq V] : (empty r V).shadow = ∅ := by
  rw [shadow_def, edges_empty, Finset.shadow_empty]

/-- Every member of `H.shadow` arises by erasing one element from a hyperedge of `H`. -/
lemma mem_shadow_iff_exists_erase [DecidableEq V] {H : UniformHypergraph r V} {A : Finset V} :
    A ∈ H.shadow ↔ ∃ e ∈ H.edges, ∃ x ∈ e, e.erase x = A :=
  Finset.mem_shadow_iff

/-- Erasing a vertex from a hyperedge of `H` produces a member of `H.shadow`. -/
lemma erase_mem_shadow [DecidableEq V] {H : UniformHypergraph r V} {e : Finset V} {x : V}
    (he : e ∈ H.edges) (hx : x ∈ e) : e.erase x ∈ H.shadow :=
  Finset.erase_mem_shadow he hx

/-- Every element of `H.shadow` has cardinality `r - 1`. -/
lemma card_eq_of_mem_shadow [DecidableEq V] {H : UniformHypergraph r V} {A : Finset V}
    (hA : A ∈ H.shadow) : #A = r - 1 :=
  H.sized_edges.shadow hA

/-- For `1 ≤ r`, `A ∈ H.shadow` if and only if `#A = r - 1` and `A` is contained in some hyperedge
of `H`. -/
theorem mem_shadow_iff [DecidableEq V] {H : UniformHypergraph r V} (hr : 1 ≤ r) {A : Finset V} :
    A ∈ H.shadow ↔ #A = r - 1 ∧ ∃ e ∈ H.edges, A ⊆ e := by
  rw [shadow_def, Finset.mem_shadow_iff_exists_mem_card_add_one]
  refine ⟨fun ⟨e, he, hAe, _⟩ ↦ ⟨by have := H.edge_card e he; omega, e, he, hAe⟩, ?_⟩
  rintro ⟨hA, e, he, hAe⟩
  exact ⟨e, he, hAe, by rw [H.edge_card e he, hA]; omega⟩

/-- On a finite vertex type `V`, the `(r - 1)`-shadow of `H` has size at most
`(|V|).choose (r - 1)`. -/
theorem card_shadow_le [DecidableEq V] [Fintype V] (H : UniformHypergraph r V) :
    #H.shadow ≤ (Fintype.card V).choose (r - 1) :=
  H.sized_edges.shadow.card_le

/-- Hyperedge inclusion induces inclusion of shadows. -/
lemma shadow_mono [DecidableEq V] {H₁ H₂ : UniformHypergraph r V} (h : H₁.edges ⊆ H₂.edges) :
    H₁.shadow ⊆ H₂.shadow :=
  Finset.shadow_mono h

/-- Pushing forward along a bijection `φ : U ≃ V` commutes with taking the `(r - 1)`-shadow. -/
theorem shadow_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (H : UniformHypergraph r U) :
    (H.mapEquiv φ).shadow = H.shadow.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding := by
  ext B
  simp only [mem_shadow_iff_exists_erase, mem_mapEquiv_edges_iff, mem_map]
  constructor
  · rintro ⟨e', he', y, hy, rfl⟩
    refine ⟨(e'.map φ.symm.toEmbedding).erase (φ.symm y),
      ⟨e'.map φ.symm.toEmbedding, he', φ.symm y, mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    change ((e'.map φ.symm.toEmbedding).erase (φ.symm y)).map φ.toEmbedding = e'.erase y
    rw [Finset.map_erase, Equiv.coe_toEmbedding, φ.apply_symm_apply]
    ext v; simp
  · rintro ⟨A, ⟨e, he, x, hx, rfl⟩, rfl⟩
    refine ⟨e.map φ.toEmbedding, ?_, φ x, mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    · have hback : (e.map φ.toEmbedding).map φ.symm.toEmbedding = e := by ext u; simp
      rwa [hback]
    · change (e.map φ.toEmbedding).erase (φ x) = (e.erase x).map φ.toEmbedding
      rw [Finset.map_erase, Equiv.coe_toEmbedding]

/-- Pushing forward along a bijection preserves the cardinality of the `(r - 1)`-shadow. -/
@[simp, grind =] theorem card_shadow_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (H : UniformHypergraph r U) : #(H.mapEquiv φ).shadow = #H.shadow := by
  rw [shadow_mapEquiv, card_map]

/-- Isomorphic `r`-uniform hypergraphs have equal shadow cardinalities. -/
theorem Iso.card_shadow_eq [DecidableEq U] [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) : #F.shadow = #H.shadow := by
  rw [← φ.mapEquiv_eq, card_shadow_mapEquiv]

end Shadow

/-! ### Tight `r`-trees and ordering properties -/

section TightTree

variable {r : ℕ} {U V : Type*}

/-- An edge sequence `e : Fin t → Finset U` is a **tight-tree ordering** of an `r`-uniform
hypergraph `T` if `1 ≤ t`, the image of `e` is `T.edges`, and every edge `e i` (`0 < i.1`) adds
one fresh vertex `z ∈ e i` absent from all earlier edges while `(e i).erase z ⊆ e p` for some
earlier parent index `p < i`. -/
def IsTightTreeOrdering [DecidableEq U] (T : UniformHypergraph r U) {t : ℕ}
    (e : Fin t → Finset U) : Prop :=
  1 ≤ t ∧ Finset.univ.image e = T.edges ∧
    ∀ i : Fin t, 0 < i.val →
      ∃ (z : U) (p : Fin t), p < i ∧ z ∈ e i ∧ (∀ h : Fin t, h < i → z ∉ e h) ∧
        (e i).erase z ⊆ e p

/-- Definitional unfolding of `T.IsTightTreeOrdering e`. -/
lemma isTightTreeOrdering_def [DecidableEq U] (T : UniformHypergraph r U) {t : ℕ}
    (e : Fin t → Finset U) :
    T.IsTightTreeOrdering e =
      (1 ≤ t ∧ Finset.univ.image e = T.edges ∧
        ∀ i : Fin t, 0 < i.val →
          ∃ (z : U) (p : Fin t), p < i ∧ z ∈ e i ∧ (∀ h : Fin t, h < i → z ∉ e h) ∧
            (e i).erase z ⊆ e p) := by rfl

/-- Logical characterization of `T.IsTightTreeOrdering e`. -/
@[grind =] lemma isTightTreeOrdering_iff [DecidableEq U] {T : UniformHypergraph r U} {t : ℕ}
    {e : Fin t → Finset U} :
    T.IsTightTreeOrdering e ↔
      1 ≤ t ∧ Finset.univ.image e = T.edges ∧
        ∀ i : Fin t, 0 < i.val →
          ∃ (z : U) (p : Fin t), p < i ∧ z ∈ e i ∧ (∀ h : Fin t, h < i → z ∉ e h) ∧
            (e i).erase z ⊆ e p := Iff.rfl

/-- Every edge in a tight-tree ordering belongs to `T.edges`. -/
lemma IsTightTreeOrdering.mem_edges [DecidableEq U] {T : UniformHypergraph r U} {t : ℕ}
    {e : Fin t → Finset U} (h : T.IsTightTreeOrdering e) (i : Fin t) : e i ∈ T.edges := by
  rw [← h.2.1]; exact mem_image_of_mem e (mem_univ i)

/-- A tight-tree edge ordering `e : Fin t → Finset U` is injective. -/
theorem IsTightTreeOrdering.injective [DecidableEq U] {T : UniformHypergraph r U} {t : ℕ}
    {e : Fin t → Finset U} (h : T.IsTightTreeOrdering e) : Function.Injective e := by
  intro i j hEq
  rcases lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨z, _, _, hzi, hfresh, _⟩ := h.2.2 j (Nat.zero_lt_of_lt hij)
    exact absurd (hEq ▸ hzi) (hfresh i hij)
  · rfl
  · obtain ⟨z, _, _, hzi, hfresh, _⟩ := h.2.2 i (Nat.zero_lt_of_lt hji)
    exact absurd (hEq.symm ▸ hzi) (hfresh j hji)

/-- A tight-tree edge ordering `e : Fin t → Finset U` witnesses `#T.edges = t`. -/
theorem IsTightTreeOrdering.card_edges_eq [DecidableEq U] {T : UniformHypergraph r U} {t : ℕ}
    {e : Fin t → Finset U} (h : T.IsTightTreeOrdering e) : #T.edges = t := by
  rw [← h.2.1, card_image_of_injective _ h.injective, card_univ, Fintype.card_fin]

/-- An `r`-uniform hypergraph `T` is a **tight `r`-tree** (`T.IsTightTree`) if it admits a
tight-tree edge ordering `e : Fin t → Finset U`. -/
def IsTightTree [DecidableEq U] (T : UniformHypergraph r U) : Prop :=
  ∃ (t : ℕ) (e : Fin t → Finset U), T.IsTightTreeOrdering e

/-- Definitional unfolding of `T.IsTightTree`. -/
lemma isTightTree_def [DecidableEq U] (T : UniformHypergraph r U) :
    T.IsTightTree = ∃ (t : ℕ) (e : Fin t → Finset U), T.IsTightTreeOrdering e := by rfl

/-- Logical characterization of `T.IsTightTree`. -/
@[grind =] lemma isTightTree_iff [DecidableEq U] {T : UniformHypergraph r U} :
    T.IsTightTree ↔ ∃ (t : ℕ) (e : Fin t → Finset U), T.IsTightTreeOrdering e := Iff.rfl

/-- Every tight `r`-tree has at least one hyperedge. -/
theorem IsTightTree.edges_nonempty [DecidableEq U] {T : UniformHypergraph r U}
    (hT : T.IsTightTree) : T.edges.Nonempty := by
  rcases hT with ⟨t, e, ht, himg, _⟩
  exact ⟨e ⟨0, ht⟩, himg ▸ mem_image_of_mem e (mem_univ _)⟩

/-- Every tight `r`-tree satisfies `1 ≤ #T.edges`. -/
theorem IsTightTree.one_le_card_edges [DecidableEq U] {T : UniformHypergraph r U}
    (hT : T.IsTightTree) : 1 ≤ #T.edges :=
  Finset.card_pos.mpr hT.edges_nonempty

/-- Any tight `r`-tree with at least two edges has positive rank `1 ≤ r`. -/
theorem IsTightTree.one_le_rank_of_two_le_card_edges [DecidableEq U] {T : UniformHypergraph r U}
    (hT : T.IsTightTree) (ht : 2 ≤ #T.edges) : 1 ≤ r := by
  rcases hT with ⟨t, e, hord⟩
  have ht2 : 2 ≤ t := by rwa [← hord.card_edges_eq]
  obtain ⟨z, _, _, hz, _, _⟩ := hord.2.2 ⟨1, ht2⟩ Nat.zero_lt_one
  rw [← T.edge_card _ (hord.mem_edges ⟨1, ht2⟩)]
  exact Finset.card_pos.mpr ⟨z, hz⟩

/-- **Tight-tree vertex-count formula**: the vertex support `T.edges.biUnion id` of any tight
`r`-tree `T` has cardinality `#T.edges + r - 1`. -/
theorem IsTightTree.card_biUnion_eq [DecidableEq U] {T : UniformHypergraph r U}
    (hT : T.IsTightTree) : #(T.edges.biUnion id) = #T.edges + r - 1 := by
  rcases hT with ⟨t, e, hord⟩
  rw [hord.card_edges_eq]
  have ht1 : 1 ≤ t := hord.1
  have hpref : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      #(((Finset.univ : Finset (Fin t)).filter (·.val < k)).biUnion e) = k + r - 1 := by
    intro k hk1 hkt
    induction k, hk1 using Nat.le_induction with
    | base =>
      have hfilt : (Finset.univ : Finset (Fin t)).filter (·.val < 1) = {⟨0, ht1⟩} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
        exact ⟨fun hi ↦ by omega, fun hi ↦ by simp [hi]⟩
      rw [hfilt, singleton_biUnion, T.edge_card _ (hord.mem_edges ⟨0, ht1⟩)]; omega
    | @succ m hm ih =>
      have hmt : m ≤ t := Nat.le_of_succ_le hkt
      let i : Fin t := ⟨m, hkt⟩
      let S : Finset (Fin t) := (Finset.univ : Finset (Fin t)).filter (·.val < m)
      have hfilt : (Finset.univ : Finset (Fin t)).filter (·.val < m + 1) = insert i S := by
        ext j; simp only [S, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        dsimp [i]; omega
      obtain ⟨z, p, hpi, hzi, hfresh, hsub⟩ := hord.2.2 i (by dsimp [i]; omega)
      have he_sub : (e i).erase z ⊆ S.biUnion e :=
        hsub.trans (subset_biUnion_of_mem e (mem_filter.mpr ⟨mem_univ p, hpi⟩))
      have hz_not : z ∉ S.biUnion e := by
        rw [mem_biUnion]; rintro ⟨h, hhS, hzh⟩; exact hfresh h (mem_filter.mp hhS).2 hzh
      have hunion : e i ∪ S.biUnion e = insert z (S.biUnion e) := by
        ext u; simp only [mem_union, mem_insert]
        refine ⟨fun h ↦ h.elim (fun hui ↦ if huz : u = z then Or.inl huz
            else Or.inr (he_sub (mem_erase.mpr ⟨huz, hui⟩))) Or.inr,
          fun h ↦ h.elim (· ▸ Or.inl hzi) Or.inr⟩
      rw [hfilt, biUnion_insert, hunion, card_insert_of_notMem hz_not, ih hmt]; omega
  have hall : T.edges.biUnion id =
      ((Finset.univ : Finset (Fin t)).filter (·.val < t)).biUnion e := by
    rw [← hord.2.1]; ext v
    simp only [mem_biUnion, mem_image, mem_univ, true_and, mem_filter, id_eq]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hv⟩ ↦ ⟨i, i.isLt, hv⟩, fun ⟨i, _, hv⟩ ↦ ⟨e i, ⟨i, rfl⟩, hv⟩⟩
  rw [hall]; exact hpref t ht1 le_rfl

/-- Any single-edge `r`-uniform hypergraph `insertEdge (empty r U) e he` is a tight `r`-tree. -/
theorem isTightTree_singleton [DecidableEq U] {e : Finset U} (he : #e = r) :
    ((empty r U).insertEdge e he).IsTightTree := by
  refine ⟨1, fun _ ↦ e, le_rfl, ?_, fun i hi ↦ by omega⟩
  ext f; simp

/-- Transporting a tight-tree edge ordering along a bijection `φ : U ≃ V`. -/
theorem IsTightTreeOrdering.mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    {T : UniformHypergraph r U} {t : ℕ} {e : Fin t → Finset U}
    (h : T.IsTightTreeOrdering e) :
    (T.mapEquiv φ).IsTightTreeOrdering (fun i ↦ (e i).map φ.toEmbedding) := by
  refine ⟨h.1, ?_, fun i hi ↦ ?_⟩
  · ext f; simp only [mem_image, mem_univ, true_and, mem_mapEquiv_edges_iff]
    rw [← h.2.1]; simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, by rw [← hj]; ext u; simp⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, by rw [hj]; ext v; simp⟩⟩
  · obtain ⟨z, p, hpi, hzi, hfresh, hsub⟩ := h.2.2 i hi
    refine ⟨φ z, p, hpi, mem_map.mpr ⟨z, hzi, rfl⟩, fun k hki hmem ↦ ?_, ?_⟩
    · rcases mem_map.mp hmem with ⟨u, hu, hu_eq⟩; exact hfresh k hki (φ.injective hu_eq ▸ hu)
    · intro v hv; dsimp only at hv ⊢
      rw [← Equiv.coe_toEmbedding, ← Finset.map_erase] at hv
      rcases mem_map.mp hv with ⟨u, hu, rfl⟩; exact mem_map.mpr ⟨u, hsub hu, rfl⟩

/-- Pushing forward a tight `r`-tree along a bijection `φ : U ≃ V` preserves `IsTightTree`. -/
theorem IsTightTree.mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    {T : UniformHypergraph r U} (hT : T.IsTightTree) : (T.mapEquiv φ).IsTightTree :=
  let ⟨t, e, he⟩ := hT; ⟨t, fun i ↦ (e i).map φ.toEmbedding, he.mapEquiv φ⟩

/-- Equivalence transport for `IsTightTree`. -/
theorem IsTightTree.mapEquiv_iff [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    {T : UniformHypergraph r U} : (T.mapEquiv φ).IsTightTree ↔ T.IsTightTree := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv φ⟩
  have heq : ((T.mapEquiv φ).mapEquiv φ.symm) = T := by
    rw [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id]
  rw [← heq]; exact h.mapEquiv φ.symm

/-- Isomorphic `r`-uniform hypergraphs are simultaneously tight `r`-trees. -/
theorem IsTightTree.congr [DecidableEq U] [DecidableEq V] {T₁ : UniformHypergraph r U}
    {T₂ : UniformHypergraph r V} (φ : T₁.Iso T₂) : T₁.IsTightTree ↔ T₂.IsTightTree := by
  rw [← φ.mapEquiv_eq]; exact (IsTightTree.mapEquiv_iff φ.toEquiv).symm

end TightTree

/-! ### Canonical tight-tree instances: tight paths -/

section TightPathInstances

/-- For `1 ≤ r ≤ l`, every vertex of `Fin l` belongs to some hyperedge of `tightPath r l`. -/
theorem biUnion_tightPath_eq_univ {r l : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) :
    (tightPath r l).edges.biUnion id = Finset.univ := by
  ext x; simp only [mem_biUnion, id_eq, mem_tightPath_edges_iff, mem_univ, iff_true]
  by_cases hx : x.val + r ≤ l
  · exact ⟨tightPathEdge r l x.val, ⟨x.val, hx, rfl⟩, mem_tightPathEdge_iff.mpr ⟨le_rfl, by omega⟩⟩
  · have hxlt : x.val < l := x.isLt
    exact ⟨tightPathEdge r l (l - r), ⟨l - r, by omega, rfl⟩,
      mem_tightPathEdge_iff.mpr ⟨by omega, by omega⟩⟩

/-- Every `r`-uniform tight path `tightPath r l` with `1 ≤ r ≤ l` is a tight `r`-tree. -/
theorem tightPath_isTightTree {r l : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) :
    (tightPath r l).IsTightTree := by
  refine ⟨l + 1 - r, fun i ↦ tightPathEdge r l i.val, by omega, ?_, fun i hi ↦ ?_⟩
  · ext f; simp only [mem_image, mem_univ, true_and, mem_tightPath_edges_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, by omega, hi.symm⟩, fun ⟨k, hk, heq⟩ ↦ ⟨⟨k, by omega⟩, heq.symm⟩⟩
  · refine ⟨⟨i.val + r - 1, by omega⟩, ⟨i.val - 1, by omega⟩, Fin.mk_lt_mk.mpr (by omega),
      mem_tightPathEdge_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩, fun h hhi hmem ↦ ?_, ?_⟩
    · have hmem' := (mem_tightPathEdge_iff.mp hmem).2; have hlt : h.val < i.val := hhi
      dsimp at hmem'; omega
    · intro x hx; rcases mem_erase.mp hx with ⟨hxne, hxi⟩
      have hx' := mem_tightPathEdge_iff.mp hxi
      have hxval : x.val ≠ i.val + r - 1 := fun hEq ↦ hxne (Fin.ext hEq)
      have hlt : x.val < i.val + r - 1 := lt_of_le_of_ne (by omega) hxval
      exact mem_tightPathEdge_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩

end TightPathInstances

/-! ### Finite-tree distance ordering helper -/

section TreeOrderHelper

private lemma dist_penultimate_add_one {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {root u : V} (hne : u ≠ root) :
    ∃ p : V, G.Adj p u ∧ G.dist root p + 1 = G.dist root u := by
  obtain ⟨π, _, _⟩ := hG.connected.exists_path_of_dist root u
  have hnil : ¬ π.Nil := SimpleGraph.Walk.not_nil_of_ne hne.symm
  have hadj : G.Adj π.penultimate u := π.adj_penultimate hnil
  have hdist_le : G.dist root π.penultimate ≤ G.dist root u - 1 := by
    let tailW := π.reverse.tail
    have hlen_tail : tailW.length + 1 = π.reverse.length :=
      SimpleGraph.Walk.length_tail_add_one (by simpa using hnil)
    have hdist_tail := G.dist_le (tailW.copy (SimpleGraph.Walk.snd_reverse π) rfl).reverse
    simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy]
      at hdist_tail hlen_tail
    omega
  have hpos : 0 < G.dist root u := hG.connected.pos_dist_of_ne hne.symm
  rcases hG.dist_eq_dist_add_one_of_adj root hadj with h1 | h2
  · omega
  · exact ⟨π.penultimate, hadj, h2.symm⟩

private lemma exists_dist_equiv_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) :
    ∃ (ord : Fin (Fintype.card V) ≃ V),
      ord ⟨0, Fintype.card_pos_iff.mpr hG.connected.nonempty⟩ = root ∧
      (∀ {i j : Fin (Fintype.card V)}, i ≤ j → G.dist root (ord i) ≤ G.dist root (ord j)) ∧
      (∀ i : Fin (Fintype.card V), 0 < i.val →
        ∃ p : Fin (Fintype.card V), p < i ∧ G.Adj (ord p) (ord i) ∧
          G.dist root (ord p) + 1 = G.dist root (ord i)) := by
  classical
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr hG.connected.nonempty
  let ψ : V ≃ Fin n := Fintype.equivFin V
  let key : V → ℕ := fun v ↦ G.dist root v * n + (ψ v).val
  have hkey_lt : ∀ v : V, key v < (G.dist root v + 1) * n := fun v ↦ by
    dsimp [key]; rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left (ψ v).isLt _
  have key_inj : Function.Injective key := by
    intro a b hEq
    have hdiv : G.dist root a = G.dist root b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hle : (G.dist root a + 1) * n ≤ G.dist root b * n := Nat.mul_le_mul_right n hab
        have ha := hkey_lt a; have hb : G.dist root b * n ≤ key b := Nat.le_add_right _ _; omega
      · have hle : (G.dist root b + 1) * n ≤ G.dist root a * n := Nat.mul_le_mul_right n hba
        have hb := hkey_lt b; have ha : G.dist root a * n ≤ key a := Nat.le_add_right _ _; omega
    exact ψ.injective (Fin.ext (by
      have : G.dist root a * n + (ψ a).val = G.dist root b * n + (ψ b).val := hEq
      rw [hdiv] at this; omega))
  have hdist_le : ∀ {a b : V}, key a ≤ key b → G.dist root a ≤ G.dist root b := by
    intro a b hle; by_contra hgt
    have hmul : (G.dist root b + 1) * n ≤ G.dist root a * n :=
      Nat.mul_le_mul_right n (Nat.lt_of_not_ge hgt)
    have hb := hkey_lt b; have ha : G.dist root a * n ≤ key a := Nat.le_add_right _ _; omega
  have himg_card : #((Finset.univ : Finset V).image key) = n := by
    rw [card_image_of_injective _ key_inj, card_univ]
  let f : Fin n ↪o ℕ := ((Finset.univ : Finset V).image key).orderEmbOfFin himg_card
  have hf_mem : ∀ i : Fin n, ∃ v : V, key v = f i := fun i ↦ by
    rcases mem_image.mp (orderEmbOfFin_mem ((Finset.univ : Finset V).image key) himg_card i)
      with ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  let toFun : Fin n → V := fun i ↦ (hf_mem i).choose
  have hto_key : ∀ i : Fin n, key (toFun i) = f i := fun i ↦ (hf_mem i).choose_spec
  have hto_inj : Function.Injective toFun := fun i j hEq ↦
    f.injective ((hto_key i).symm.trans (congrArg key hEq |>.trans (hto_key j)))
  have hsurj : ∀ v : V, ∃ i : Fin n, toFun i = v := fun v ↦ by
    have hrange : key v ∈ Set.range f := by
      rw [range_orderEmbOfFin]; exact mem_coe.mpr (mem_image_of_mem key (mem_univ v))
    rcases hrange with ⟨i, hi⟩; exact ⟨i, key_inj ((hto_key i).trans hi)⟩
  let ord : Fin n ≃ V := ⟨toFun, fun v ↦ (hsurj v).choose,
    fun i ↦ hto_inj ((hsurj (toFun i)).choose_spec), fun v ↦ (hsurj v).choose_spec⟩
  have hord_key : ∀ i : Fin n, key (ord i) = f i := hto_key
  have hmono : ∀ {i j : Fin n}, i ≤ j → G.dist root (ord i) ≤ G.dist root (ord j) :=
    fun {i j} hij ↦ hdist_le (by rw [hord_key i, hord_key j]; exact f.monotone hij)
  have hord0 : ord ⟨0, hn⟩ = root := by
    obtain ⟨i₀, hi₀⟩ := hsurj root
    have hi₀' : ord i₀ = root := hi₀
    have hle : key (ord ⟨0, hn⟩) ≤ key (ord i₀) := by
      rw [hord_key _, hord_key _]; exact f.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hdl : G.dist root (ord ⟨0, hn⟩) ≤ G.dist root root := by
      have := hdist_le hle; rwa [hi₀'] at this
    rw [SimpleGraph.dist_self] at hdl
    exact (hG.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hdl)).symm
  refine ⟨ord, hord0, hmono, fun i hi ↦ ?_⟩
  have hne : ord i ≠ root := fun hEq ↦ by
    have hi0 : i = ⟨0, hn⟩ := ord.injective (hEq.trans hord0.symm)
    rw [hi0] at hi; exact Nat.lt_irrefl 0 hi
  obtain ⟨pv, hpv_adj, hpv_dist⟩ := dist_penultimate_add_one hG hne
  have hp_lt : ord.symm pv < i := by
    by_contra hge
    have hle := hmono (le_of_not_gt hge)
    change G.dist root (ord i) ≤ G.dist root (ord (ord.symm pv)) at hle
    rw [ord.apply_symm_apply] at hle; omega
  exact ⟨ord.symm pv, hp_lt, by simpa using hpv_adj, by simpa using hpv_dist⟩

private lemma dist_add_one_parent_unique {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {root u x y : V} (hx_adj : G.Adj x u) (hx_dist : G.dist root x + 1 = G.dist root u)
    (hy_adj : G.Adj y u) (hy_dist : G.dist root y + 1 = G.dist root u) : x = y := by
  classical
  obtain ⟨qx, hqx_path, _⟩ := hG.connected.exists_path_of_dist root x
  obtain ⟨qy, hqy_path, _⟩ := hG.connected.exists_path_of_dist root y
  have hu_not_x : u ∉ qx.support := fun hux ↦ by
    have h1 : G.dist root u ≤ (qx.takeUntil u hux).length := G.dist_le _
    have h2 : (qx.takeUntil u hux).length ≤ qx.length := qx.length_takeUntil_le_length hux
    omega
  have hu_not_y : u ∉ qy.support := fun huy ↦ by
    have h1 : G.dist root u ≤ (qy.takeUntil u huy).length := G.dist_le _
    have h2 : (qy.takeUntil u huy).length ≤ qy.length := qy.length_takeUntil_le_length huy
    omega
  have hpath_eq := hG.isAcyclic.subsingleton_path root u |>.elim
    ⟨qx.concat hx_adj, hqx_path.concat hu_not_x hx_adj⟩
    ⟨qy.concat hy_adj, hqy_path.concat hu_not_y hy_adj⟩
  simpa using congrArg (fun p : G.Path root u ↦ (p : G.Walk root u).penultimate) hpath_eq

private lemma exists_path_through_parent_of_dist_le {V : Type*}
    {G : SimpleGraph V} (hG : G.IsTree) {root w y x : V} (hwx : w ≠ x)
    (hw_dist : G.dist root w ≤ G.dist root x) (hy_adj : G.Adj y x)
    (hy_dist : G.dist root y + 1 = G.dist root x) :
    ∃ q : G.Walk w x, q.IsPath ∧ y ∈ q.support := by
  classical
  obtain ⟨πw, _, _⟩ := hG.connected.exists_path_of_dist root w
  obtain ⟨πy, _, _⟩ := hG.connected.exists_path_of_dist root y
  have hx_not_w : x ∉ πw.support := fun hxw ↦ by
    have h1 : G.dist root x ≤ (πw.takeUntil x hxw).length := G.dist_le _
    have hdrop_pos : 0 < (πw.dropUntil x hxw).length :=
      SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne (Ne.symm hwx))
    have hspec := congrArg SimpleGraph.Walk.length (πw.take_spec hxw)
    rw [SimpleGraph.Walk.length_append] at hspec; omega
  have hx_not_y : x ∉ πy.support := fun hxy ↦ by
    have h1 : G.dist root x ≤ (πy.takeUntil x hxy).length := G.dist_le _
    have h2 : (πy.takeUntil x hxy).length ≤ πy.length := πy.length_takeUntil_le_length hxy
    omega
  let u_wy : G.Walk w y := πw.reverse.append πy
  have hx_not_u : x ∉ u_wy.support := fun hxu ↦ by
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hxu
    rcases hxu with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hx_not_w h1
    · exact hx_not_y (List.tail_subset _ h2)
  let q_wy := u_wy.toPath
  have hx_not_q : x ∉ (q_wy : G.Walk w y).support :=
    fun hxq ↦ hx_not_u (u_wy.support_toPath_subset_support hxq)
  refine ⟨(q_wy : G.Walk w y).concat hy_adj, q_wy.isPath.concat hx_not_q hy_adj, ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append]
  exact Or.inl (q_wy : G.Walk w y).end_mem_support

end TreeOrderHelper

end TauCeti.UniformHypergraph

namespace SimpleGraph

open Finset TauCeti.UniformHypergraph

section TreeToTightTree

variable {U : Type*}

/-- Every finite tree `G` on at least two vertices has no isolated vertices, so its hyperedges
cover `Finset.univ`. -/
theorem IsTree.biUnion_toUniformHypergraph_eq_univ [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 2 ≤ Fintype.card U) :
    G.toUniformHypergraph.edges.biUnion id = Finset.univ := by
  have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  ext u; simp only [mem_biUnion, id_eq, mem_univ, iff_true]
  obtain ⟨v, huv⟩ := hG.connected.preconnected.exists_adj_of_nontrivial u
  exact ⟨{u, v}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr huv, mem_insert_self u {v}⟩

/-- Every finite simple-graph tree `G` on at least two vertices yields a tight `2`-tree
`G.toUniformHypergraph`. -/
theorem IsTree.toUniformHypergraph_isTightTree [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 2 ≤ Fintype.card U) :
    G.toUniformHypergraph.IsTightTree := by
  classical
  let n := Fintype.card U
  have hn2 : 2 ≤ n := hcard
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  let root : U := Classical.arbitrary U
  obtain ⟨ord, hord0, hmono, hparent_ex⟩ := exists_dist_equiv_of_isTree hG root
  let pFun : Fin n → Fin n := fun i ↦
    if hi : 0 < i.val then (hparent_ex i hi).choose else i
  have hp_lt : ∀ i : Fin n, 0 < i.val → pFun i < i := fun i hi ↦ by
    simp only [pFun, hi, ↓reduceDIte]; exact (hparent_ex i hi).choose_spec.1
  have hp_adj : ∀ i : Fin n, 0 < i.val → G.Adj (ord (pFun i)) (ord i) := fun i hi ↦ by
    simp only [pFun, hi, ↓reduceDIte]; exact (hparent_ex i hi).choose_spec.2.1
  have hp_dist : ∀ i : Fin n, 0 < i.val → G.dist root (ord (pFun i)) + 1 = G.dist root (ord i) :=
    fun i hi ↦ by simp only [pFun, hi, ↓reduceDIte]; exact (hparent_ex i hi).choose_spec.2.2
  let t : ℕ := n - 1
  have ht_eq : t = n - 1 := rfl
  have ht : 1 ≤ t := by omega
  let succN : Fin t → Fin n := fun k ↦ ⟨k.val + 1, by have := k.isLt; omega⟩
  have hsuccN_inj : Function.Injective succN := fun a b hEq ↦
    Fin.ext (by have := congrArg Fin.val hEq; dsimp [succN] at this; omega)
  let e : Fin t → Finset U := fun k ↦ {ord (pFun (succN k)), ord (succN k)}
  have hord1_dist : G.dist root (ord ⟨1, by omega⟩) = 1 := by
    have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v₁, hv₁⟩ := hG.connected.preconnected.exists_adj_of_nontrivial root
    have hj₁_pos : 0 < (ord.symm v₁).val := by
      by_contra h0
      have h0' : (ord.symm v₁).val = 0 := by omega
      have hEq0 : ord.symm v₁ = ⟨0, by omega⟩ := Fin.ext h0'
      exact hv₁.ne.symm (by rw [← ord.apply_symm_apply v₁, hEq0, hord0])
    have hdl : G.dist root (ord ⟨1, by omega⟩) ≤ 1 := by
      calc G.dist root (ord ⟨1, by omega⟩) ≤ G.dist root (ord (ord.symm v₁)) :=
            hmono (Fin.mk_le_mk.mpr hj₁_pos)
        _ = 1 := by rw [ord.apply_symm_apply, dist_eq_one_iff_adj.mpr hv₁]
    have hne1 : ord ⟨1, by omega⟩ ≠ root := fun hEq ↦ by
      have hval := congrArg Fin.val (ord.injective (hEq.trans hord0.symm))
      change 1 = 0 at hval
      omega
    have hpos : 0 < G.dist root (ord ⟨1, by omega⟩) := hG.connected.pos_dist_of_ne hne1.symm
    omega
  have hp1_eq : pFun ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by
    have hlt1 : (pFun ⟨1, by omega⟩).val < 1 := hp_lt ⟨1, by omega⟩ Nat.zero_lt_one
    change (pFun ⟨1, by omega⟩).val = 0
    omega)
  refine ⟨t, e, ht, ?_, fun k hk ↦ ?_⟩
  · ext f; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr
        (hp_adj (succN k) (by dsimp [succN]; omega))
    · intro hf
      obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card _ hf)
      have hadj : G.Adj a b := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hf
      have hpair : ∀ {u v : U}, G.Adj u v → G.dist root v = G.dist root u + 1 →
          ∃ k : Fin t, e k = {u, v} := fun {u v} huv hdist ↦ by
        have hv_ne : v ≠ root := fun h0 ↦ by rw [h0, dist_self] at hdist; omega
        have hi_pos : 0 < (ord.symm v).val := by
          by_contra h0
          have h0' : (ord.symm v).val = 0 := by omega
          have hEq0 : ord.symm v = ⟨0, by omega⟩ := Fin.ext h0'
          exact hv_ne (by rw [← ord.apply_symm_apply v, hEq0, hord0])
        have hi_lt : (ord.symm v).val < n := (ord.symm v).isLt
        let k : Fin t := ⟨(ord.symm v).val - 1, by omega⟩
        have hk_succ : succN k = ord.symm v := Fin.ext (by dsimp [succN, k]; omega)
        have hadj_v : G.Adj (ord (pFun (ord.symm v))) v := by
          have h := hp_adj (succN k) (by dsimp [succN]; omega)
          rwa [hk_succ, ord.apply_symm_apply] at h
        have hdist_v : G.dist root (ord (pFun (ord.symm v))) + 1 = G.dist root v := by
          have h := hp_dist (succN k) (by dsimp [succN]; omega)
          rwa [hk_succ, ord.apply_symm_apply] at h
        have huniq := dist_add_one_parent_unique hG huv hdist.symm hadj_v hdist_v
        exact ⟨k, by simp only [e]; rw [hk_succ, ord.apply_symm_apply, huniq]⟩
      rcases hG.dist_eq_dist_add_one_of_adj root hadj with h1 | h2
      · obtain ⟨k, hk⟩ := hpair hadj.symm h1; exact ⟨k, hk.trans (Finset.pair_comm b a)⟩
      · exact hpair hadj h2
  · have hp_lt_k : pFun (succN k) < succN k := hp_lt (succN k) (by dsimp [succN]; omega)
    obtain ⟨q, hqk, hq_mem⟩ : ∃ q : Fin t, q < k ∧ ord (pFun (succN k)) ∈ e q := by
      by_cases hp0 : (pFun (succN k)).val = 0
      · refine ⟨⟨0, ht⟩, Fin.mk_lt_mk.mpr hk, ?_⟩
        have h0_succ : succN ⟨0, ht⟩ = ⟨1, by omega⟩ := Fin.ext rfl
        have hp_eq0 : pFun (succN k) = ⟨0, by omega⟩ := Fin.ext hp0
        simp only [e]; rw [h0_succ, hp1_eq, hp_eq0]; exact mem_insert_self _ _
      · have hsucc_val : (succN k).val = k.val + 1 := rfl
        have hlt_v : (pFun (succN k)).val < k.val + 1 := hsucc_val ▸ hp_lt_k
        have hk_lt : k.val < t := k.isLt
        let q : Fin t := ⟨(pFun (succN k)).val - 1, by omega⟩
        have hq_succ : succN q = pFun (succN k) := Fin.ext (by
          change (pFun (succN k)).val - 1 + 1 = (pFun (succN k)).val; omega)
        refine ⟨q, Fin.mk_lt_mk.mpr (by omega), ?_⟩
        simp only [e]; rw [hq_succ]; exact mem_insert_of_mem (mem_singleton_self _)
    refine ⟨ord (succN k), q, hqk, mem_insert_of_mem (mem_singleton_self _),
      fun h hhk hmem ↦ ?_, ?_⟩
    · simp only [e] at hmem
      rcases mem_insert.mp hmem with h1 | h2
      · have hd1 := hp_dist (succN h) (by dsimp [succN]; omega)
        rw [← h1] at hd1
        have hs_le : succN h ≤ succN k := Fin.mk_le_mk.mpr (Nat.add_le_add_right hhk.le 1)
        have hd2 := hmono hs_le
        omega
      · exact (ne_of_lt hhk) (hsuccN_inj (ord.injective (mem_singleton.mp h2).symm))
    · intro x hx; rcases mem_erase.mp hx with ⟨hxne, hxi⟩
      simp only [e] at hxi
      rcases mem_insert.mp hxi with rfl | hxw
      · exact hq_mem
      · exact absurd (mem_singleton.mp hxw) hxne

end TreeToTightTree

end SimpleGraph

namespace TauCeti.UniformHypergraph

/-! ### Converse equivalence for `r = 2` -/

section GraphConverse

/-- View a `2`-uniform hypergraph `T` on `U` as a simple graph on its vertex support
`↥(T.edges.biUnion id)`, with `u` and `v` adjacent iff `{u.1, v.1} ∈ T.edges`. -/
def toSimpleGraph {U : Type*} [DecidableEq U] (T : UniformHypergraph 2 U) :
    SimpleGraph ↥(T.edges.biUnion id) where
  Adj u v := ({u.val, v.val} : Finset U) ∈ T.edges
  symm := ⟨fun _ _ h ↦ by rwa [Finset.pair_comm]⟩
  loopless := ⟨fun u h ↦ by have hcard := T.edge_card _ h; simp at hcard⟩

/-- Definitional unfolding of `T.toSimpleGraph`. -/
lemma toSimpleGraph_def {U : Type*} [DecidableEq U] (T : UniformHypergraph 2 U) :
    T.toSimpleGraph =
      ⟨fun u v ↦ ({u.val, v.val} : Finset U) ∈ T.edges,
        ⟨fun _ _ h ↦ by rwa [Finset.pair_comm]⟩,
        ⟨fun u h ↦ by have hcard := T.edge_card _ h; simp at hcard⟩⟩ := by rfl

/-- Adjacency characterization of `T.toSimpleGraph`. -/
@[simp, grind =] lemma toSimpleGraph_adj {U : Type*} [DecidableEq U]
    {T : UniformHypergraph 2 U} {u v : ↥(T.edges.biUnion id)} :
    T.toSimpleGraph.Adj u v ↔ ({u.val, v.val} : Finset U) ∈ T.edges := Iff.rfl

private lemma ncard_toSimpleGraph_edgeSet {U : Type*} [DecidableEq U]
    (T : UniformHypergraph 2 U) : T.toSimpleGraph.edgeSet.ncard = #T.edges := by
  classical
  have : Fintype T.toSimpleGraph.edgeSet := inferInstance
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset]
  refine Finset.card_bij (fun s _ ↦ s.toFinset.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro s hs; rw [SimpleGraph.mem_edgeFinset] at hs
    induction s using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, toSimpleGraph_adj] at hs
      have hmap : s(u, v).toFinset.map (Function.Embedding.subtype _) = {u.val, v.val} := by
        ext x; simp only [mem_map, Sym2.mem_toFinset, Sym2.mem_iff, Function.Embedding.coe_subtype,
          mem_insert, mem_singleton]
        refine ⟨by rintro ⟨w, rfl | rfl, rfl⟩ <;> simp, fun h ↦ h.elim (fun hx ↦ ⟨u, Or.inl rfl,
          hx.symm⟩) (fun hx ↦ ⟨v, Or.inr rfl, hx.symm⟩)⟩
      rwa [hmap]
  · intro s₁ hs₁ s₂ hs₂ hEq; rw [SimpleGraph.mem_edgeFinset] at hs₁ hs₂
    induction s₁ using Sym2.ind with | _ u₁ v₁ => induction s₂ using Sym2.ind with | _ u₂ v₂ =>
      rw [SimpleGraph.mem_edgeSet, toSimpleGraph_adj] at hs₁ hs₂
      have hu₁ : u₁.val ∈ s(u₂, v₂).toFinset.map (Function.Embedding.subtype _) :=
        hEq ▸ mem_map.mpr ⟨u₁, by simp, rfl⟩
      have hv₁ : v₁.val ∈ s(u₂, v₂).toFinset.map (Function.Embedding.subtype _) :=
        hEq ▸ mem_map.mpr ⟨v₁, by simp, rfl⟩
      simp only [mem_map, Sym2.mem_toFinset, Sym2.mem_iff, Function.Embedding.coe_subtype]
        at hu₁ hv₁
      rcases hu₁ with ⟨a, ha, ha_eq⟩; rcases hv₁ with ⟨b, hb, hb_eq⟩
      have hne1 : u₁ ≠ v₁ := fun hEq' ↦ by subst hEq'; exact T.toSimpleGraph.loopless.irrefl u₁ hs₁
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd (Subtype.ext (ha_eq.symm.trans hb_eq)) hne1
      · rw [Subtype.ext ha_eq.symm, Subtype.ext hb_eq.symm]
      · rw [Subtype.ext ha_eq.symm, Subtype.ext hb_eq.symm, Sym2.eq_swap]
      · exact absurd (Subtype.ext (ha_eq.symm.trans hb_eq)) hne1
  · intro f hf; obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (T.edge_card f hf)
    have ha : a ∈ T.edges.biUnion id := mem_biUnion.mpr ⟨{a, b}, hf, mem_insert_self a {b}⟩
    have hb : b ∈ T.edges.biUnion id :=
      mem_biUnion.mpr ⟨{a, b}, hf, mem_insert_of_mem (mem_singleton_self b)⟩
    refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      toSimpleGraph_adj], ?_⟩
    ext x; simp only [mem_map, Sym2.mem_toFinset, Sym2.mem_iff, Function.Embedding.coe_subtype,
      mem_insert, mem_singleton]
    exact ⟨by rintro ⟨w, rfl | rfl, rfl⟩ <;> simp, fun h ↦ h.elim
      (fun hx ↦ ⟨⟨a, ha⟩, Or.inl rfl, hx.symm⟩) (fun hx ↦ ⟨⟨b, hb⟩, Or.inr rfl, hx.symm⟩)⟩

/-- Converse graph-tree equivalence for `r = 2`: if a `2`-uniform hypergraph `T` is a tight
`2`-tree, then `T.toSimpleGraph` on `↥(T.edges.biUnion id)` is a `SimpleGraph.IsTree`. -/
theorem IsTightTree.isTree_toSimpleGraph {U : Type*} [DecidableEq U]
    {T : UniformHypergraph 2 U} (hT : T.IsTightTree) : T.toSimpleGraph.IsTree := by
  have hcard : Nat.card T.toSimpleGraph.edgeSet + 1 = Nat.card ↥(T.edges.biUnion id) := by
    have he := ncard_toSimpleGraph_edgeSet T
    have hv : Nat.card ↥(T.edges.biUnion id) = #(T.edges.biUnion id) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have hbi := hT.card_biUnion_eq; have h1 := hT.one_le_card_edges
    change T.toSimpleGraph.edgeSet.ncard + 1 = Nat.card ↥(T.edges.biUnion id)
    rw [he, hv, hbi]; omega
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, hcard⟩
  rcases hT with ⟨t, e, ht, himg, hstep⟩
  have he0_card : #(e ⟨0, ht⟩) = 2 := T.edge_card _ (himg ▸ mem_image_of_mem e (mem_univ _))
  obtain ⟨x₀, y₀, _, hxy₀⟩ := Finset.card_eq_two.mp he0_card
  have hx₀_supp : x₀ ∈ T.edges.biUnion id := by
    refine mem_biUnion.mpr ⟨e ⟨0, ht⟩, himg ▸ mem_image_of_mem e (mem_univ _), ?_⟩
    rw [hxy₀]; exact mem_insert_self _ _
  let root : ↥(T.edges.biUnion id) := ⟨x₀, hx₀_supp⟩
  have hreach_edge : ∀ (k : ℕ) (hk : k < t) (v : U), v ∈ e ⟨k, hk⟩ →
      ∀ hv : v ∈ T.edges.biUnion id, T.toSimpleGraph.Reachable root ⟨v, hv⟩ :=
    fun k ↦ Nat.strongRecOn k fun k ih hkt v hv hv_supp ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [hxy₀] at hv
      rcases mem_insert.mp hv with rfl | hvy
      · exact SimpleGraph.Reachable.rfl
      · rcases mem_singleton.mp hvy with rfl
        refine SimpleGraph.Adj.reachable ?_
        rw [toSimpleGraph_adj]
        have hmem : e ⟨0, hkt⟩ ∈ T.edges := himg ▸ mem_image_of_mem e (mem_univ _)
        rwa [hxy₀] at hmem
    · obtain ⟨z, p, hpi, hzi, _, hsub⟩ := hstep ⟨k, hkt⟩ hkpos
      have hei_card : #(e ⟨k, hkt⟩) = 2 :=
        T.edge_card _ (himg ▸ mem_image_of_mem e (mem_univ _))
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by rw [card_erase_of_mem hzi, hei_card])
      have hu_ep : u ∈ e p := hsub (hu_eq ▸ mem_singleton_self u)
      have hu_supp : u ∈ T.edges.biUnion id :=
        mem_biUnion.mpr ⟨e p, himg ▸ mem_image_of_mem e (mem_univ p), hu_ep⟩
      have hreach_u := ih p.val hpi p.isLt u hu_ep hu_supp
      have he_eq : e ⟨k, hkt⟩ = {u, z} := by rw [← insert_erase hzi, hu_eq, Finset.pair_comm]
      rw [he_eq] at hv
      rcases mem_insert.mp hv with rfl | hvz
      · exact hreach_u
      · rcases mem_singleton.mp hvz with rfl
        refine hreach_u.trans (SimpleGraph.Adj.reachable ?_)
        rw [toSimpleGraph_adj]
        have hmem : e ⟨k, hkt⟩ ∈ T.edges := himg ▸ mem_image_of_mem e (mem_univ _)
        rwa [he_eq] at hmem
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root, fun w ↦ ?_⟩
  rcases mem_biUnion.mp w.property with ⟨f, hf, hwf⟩; rw [← himg] at hf
  rcases mem_image.mp hf with ⟨i, _, rfl⟩
  exact hreach_edge i.val i.isLt w.val hwf w.property

end GraphConverse

/-! ### Tight-tree decomposition theorem -/

section Decomposition

private def parentGraph {t : ℕ} (p : Fin t → Fin t) : SimpleGraph (Fin t) where
  Adj i j := (i < j ∧ p j = i) ∨ (j < i ∧ p i = j)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl i h⟩

private lemma parentGraph_adj_iff {t : ℕ} {p : Fin t → Fin t} {i j : Fin t} :
    (parentGraph p).Adj i j ↔ (i < j ∧ p j = i) ∨ (j < i ∧ p i = j) := Iff.rfl

private lemma parentGraph_isTree {t : ℕ} (ht : 1 ≤ t) {p : Fin t → Fin t}
    (hp : ∀ i : Fin t, 0 < i.val → p i < i) : (parentGraph p).IsTree := by
  classical
  have hconn : (parentGraph p).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨0, ht⟩, fun i ↦ ?_⟩
    have hrec : ∀ (k : ℕ) (hk : k < t), (parentGraph p).Reachable ⟨0, ht⟩ ⟨k, hk⟩ :=
      fun k ↦ Nat.strongRecOn k fun k ih hkt ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact SimpleGraph.Reachable.rfl
        · let j : Fin t := ⟨k, hkt⟩
          have hadj : (parentGraph p).Adj (p j) j :=
            parentGraph_adj_iff.mpr (Or.inl ⟨hp j hkpos, rfl⟩)
          exact (ih (p j).val (hp j hkpos) (p j).isLt).trans hadj.reachable
    exact hrec i.val i.isLt
  have hedge : Nat.card (parentGraph p).edgeSet + 1 = Nat.card (Fin t) := by
    have : Fintype (parentGraph p).edgeSet := inferInstance
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      Fintype.card_fin]
    have hbij : #(parentGraph p).edgeFinset = #((Finset.univ : Finset (Fin t)).erase ⟨0, ht⟩) := by
      symm
      refine Finset.card_bij (fun i _ ↦ s(p i, i)) ?_ ?_ ?_
      · intro i hi
        have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h0 ↦ (mem_erase.mp hi).1 (Fin.ext h0))
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, parentGraph_adj_iff]
        exact Or.inl ⟨hp i hi0, rfl⟩
      · intro i₁ hi₁ i₂ hi₂ hEq
        have hi₁0 : 0 < i₁.val := Nat.pos_of_ne_zero (fun h0 ↦ (mem_erase.mp hi₁).1 (Fin.ext h0))
        have hi₂0 : 0 < i₂.val := Nat.pos_of_ne_zero (fun h0 ↦ (mem_erase.mp hi₂).1 (Fin.ext h0))
        rcases Sym2.eq_iff.mp hEq with ⟨_, hii⟩ | ⟨hpi₁, hpi₂⟩
        · exact hii
        · have h1 := hp i₁ hi₁0; have h2 := hp i₂ hi₂0
          rw [hpi₁] at h1; rw [← hpi₂] at h2; exact absurd (h1.trans h2) (lt_irrefl i₂)
      · intro s hs; rw [SimpleGraph.mem_edgeFinset] at hs
        induction s using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeSet, parentGraph_adj_iff] at hs
          rcases hs with ⟨hab, rfl⟩ | ⟨hba, rfl⟩
          · exact ⟨b, mem_erase.mpr ⟨Fin.ne_of_gt (lt_of_le_of_lt (Fin.mk_le_mk.mpr
              (Nat.zero_le _)) hab), mem_univ b⟩, rfl⟩
          · exact ⟨a, mem_erase.mpr ⟨Fin.ne_of_gt (lt_of_le_of_lt (Fin.mk_le_mk.mpr
              (Nat.zero_le _)) hba), mem_univ a⟩, Sym2.eq_swap⟩
    rw [hbij, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hedge⟩

private lemma mem_of_mem_support_path_of_occ_preconnected {t : ℕ} {U : Type*}
    {D : SimpleGraph (Fin t)} (hD : D.IsTree) {g : Fin t → Finset U}
    (hocc : ∀ v : U, (D.induce {i : Fin t | v ∈ g i}).Preconnected)
    {a b k : Fin t} {q : D.Walk a b} (hq : q.IsPath) {v : U} (ha : v ∈ g a) (hb : v ∈ g b)
    (hk : k ∈ q.support) : v ∈ g k := by
  obtain ⟨q', hq'_path⟩ := (hocc v ⟨a, ha⟩ ⟨b, hb⟩).exists_isPath
  let emb := SimpleGraph.Embedding.induce (G := D) {i : Fin t | v ∈ g i}
  let q_mapped : D.Walk a b := q'.map emb.toHom
  have hq_mapped_path : q_mapped.IsPath := hq'_path.map emb.injective
  have hpath_eq := hD.isAcyclic.subsingleton_path a b |>.elim ⟨q, hq⟩ ⟨q_mapped, hq_mapped_path⟩
  have hmem : k ∈ (q'.map emb.toHom).support := by
    have := congrArg (fun p : D.Path a b ↦ (p : D.Walk a b).support) hpath_eq
    change q.support = (q'.map emb.toHom).support at this
    rw [← this]; exact hk
  rw [SimpleGraph.Walk.support_map] at hmem
  rcases List.mem_map.mp hmem with ⟨⟨u, hu⟩, _, hu_eq⟩
  exact hu_eq ▸ hu

private lemma isTightTree_of_connected_subtree {r t : ℕ} {U : Type*} [DecidableEq U]
    {D : SimpleGraph (Fin t)} (hD : D.IsTree) {g : Fin t → Finset U}
    (hr : 1 ≤ r) (hcard : ∀ i : Fin t, #(g i) = r)
    (hadj_inter : ∀ {a b : Fin t}, D.Adj a b → #(g a ∩ g b) = r - 1)
    (hocc : ∀ v : U, (D.induce {i : Fin t | v ∈ g i}).Preconnected)
    {K : Finset (Fin t)} (hKne : K.Nonempty)
    (hKconn : (D.induce (K : Set (Fin t))).Connected) :
    (⟨K.image g, fun _ he ↦ by rcases mem_image.mp he with ⟨i, _, rfl⟩; exact hcard i⟩ :
      UniformHypergraph r U).IsTightTree := by
  classical
  let D_K : SimpleGraph ↥(K : Set (Fin t)) := D.induce (K : Set (Fin t))
  have hDK_tree : D_K.IsTree := ⟨hKconn, hD.isAcyclic.induce _⟩
  let root : ↥(K : Set (Fin t)) := ⟨hKne.choose, hKne.choose_spec⟩
  obtain ⟨ord, hord0, hmono, hparent_ex⟩ := exists_dist_equiv_of_isTree hDK_tree root
  have hm : 1 ≤ Fintype.card ↥(K : Set (Fin t)) := Fintype.card_pos_iff.mpr hKconn.nonempty
  refine ⟨Fintype.card ↥(K : Set (Fin t)), fun s ↦ g (ord s).val, hm, ?_, fun s hs ↦ ?_⟩
  · ext e; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨(ord s).val, (ord s).property, hs⟩,
      fun ⟨k, hk, he⟩ ↦ ⟨ord.symm ⟨k, hk⟩, by rw [ord.apply_symm_apply]; exact he⟩⟩
  · let x := ord s
    obtain ⟨p, hps, hadj_yx, hdist_yx⟩ := hparent_ex s hs
    let y := ord p
    have hinter_card : #(g x.val ∩ g y.val) = r - 1 := by rw [inter_comm]; exact hadj_inter hadj_yx
    have hsdiff_card : #(g x.val \ g y.val) = 1 := by
      have : g x.val \ g y.val = g x.val \ (g x.val ∩ g y.val) := by ext u; simp
      rw [this, card_sdiff_of_subset inter_subset_left, hcard x.val, hinter_card]; omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hz_mem_sdiff : z ∈ g x.val \ g y.val := hz_eq ▸ mem_singleton_self z
    have hzx : z ∈ g x.val := (mem_sdiff.mp hz_mem_sdiff).1
    have hzy : z ∉ g y.val := (mem_sdiff.mp hz_mem_sdiff).2
    refine ⟨z, p, hps, hzx, fun h hhs hzw ↦ ?_, ?_⟩
    · let w := ord h
      have hwx : w ≠ x := fun hEq ↦ (ne_of_lt hhs) (ord.injective hEq)
      obtain ⟨q_wx, hq_wx_path, hy_supp⟩ := exists_path_through_parent_of_dist_le hDK_tree
        hwx (hmono hhs.le) hadj_yx hdist_yx
      let emb := SimpleGraph.Embedding.induce (G := D) (K : Set (Fin t))
      have hqD_path : (q_wx.map emb.toHom).IsPath := hq_wx_path.map emb.injective
      have hy_suppD : y.val ∈ (q_wx.map emb.toHom).support := by
        rw [SimpleGraph.Walk.support_map]; exact List.mem_map.mpr ⟨y, hy_supp, rfl⟩
      exact hzy (mem_of_mem_support_path_of_occ_preconnected hD hocc hqD_path hzw hzx hy_suppD)
    · intro u hu; rcases mem_erase.mp hu with ⟨huz, hux⟩
      by_contra huy
      have hu_mem : u ∈ g x.val \ g y.val := mem_sdiff.mpr ⟨hux, huy⟩
      rw [hz_eq, mem_singleton] at hu_mem; exact huz hu_mem

private lemma decomp_leaf {r t : ℕ} {U : Type*} [DecidableEq U]
    {T : UniformHypergraph r U} {g : Fin t → Finset U} (hord : T.IsTightTreeOrdering g)
    (hr : 1 ≤ r) (hg_card : ∀ i : Fin t, #(g i) = r)
    {D : SimpleGraph (Fin t)} (hD : D.IsTree)
    (hadj_inter : ∀ {a b : Fin t}, D.Adj a b → #(g a ∩ g b) = r - 1)
    (hocc : ∀ v : U, (D.induce {i : Fin t | v ∈ g i}).Preconnected)
    (i₀ : Fin t) (ht2 : 2 ≤ t)
    [Fintype ↑(D.neighborSet i₀)] (hdeg1 : D.degree i₀ = 1) :
    ∃ (S : UniformHypergraph r U) (f F : Finset U) (z : U),
      S.IsTightTree ∧ #S.edges + 1 = #T.edges ∧ f ∈ S.edges ∧ F ⊆ f ∧ #F = r - 1 ∧
        z ∉ S.edges.biUnion id ∧ g i₀ = insert z F ∧ T.edges = insert (g i₀) S.edges := by
  classical
  obtain ⟨j₀, hadj₀, hj₀_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg1
  let K : Finset (Fin t) := (Finset.univ : Finset (Fin t)).erase i₀
  have hKne : K.Nonempty := Finset.card_pos.mp (by
    rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]; omega)
  have hKconn : (D.induce (K : Set (Fin t))).Connected := by
    have hK_set : (K : Set (Fin t)) = {i₀}ᶜ := by ext i; simp [K]
    rw [hK_set]; exact hD.connected.induce_compl_singleton_of_degree_eq_one hdeg1
  let S : UniformHypergraph r U :=
    ⟨K.image g, fun _ hf ↦ by rcases mem_image.mp hf with ⟨i, _, rfl⟩; exact hg_card i⟩
  have hS_tree : S.IsTightTree :=
    isTightTree_of_connected_subtree hD hr hg_card hadj_inter hocc hKne hKconn
  have hS_card : #S.edges + 1 = #T.edges := by
    rw [hord.card_edges_eq]; change #(K.image g) + 1 = t
    rw [card_image_of_injective _ hord.injective, card_erase_of_mem (mem_univ i₀),
      card_univ, Fintype.card_fin]; omega
  have hj₀K : j₀ ∈ K := mem_erase.mpr ⟨hadj₀.ne.symm, mem_univ j₀⟩
  have hinter : #(g i₀ ∩ g j₀) = r - 1 := hadj_inter hadj₀
  have hsdiff_card : #(g i₀ \ g j₀) = 1 := by
    have : g i₀ \ g j₀ = g i₀ \ (g i₀ ∩ g j₀) := by ext u; simp
    rw [this, card_sdiff_of_subset inter_subset_left, hg_card i₀, hinter]; omega
  obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hz₀_mem : z₀ ∈ g i₀ \ g j₀ := hz₀_eq ▸ mem_singleton_self z₀
  have hz₀_gi : z₀ ∈ g i₀ := (mem_sdiff.mp hz₀_mem).1
  have hz₀_gj : z₀ ∉ g j₀ := (mem_sdiff.mp hz₀_mem).2
  have hz₀_notS : z₀ ∉ S.edges.biUnion id := by
    rw [mem_biUnion]; rintro ⟨f', hf', hz₀_f'⟩
    rcases mem_image.mp hf' with ⟨k, hkK, rfl⟩
    obtain ⟨q, hq_path⟩ := hD.connected.exists_isPath k i₀
    have hpen_eq : q.penultimate = j₀ := hj₀_uniq q.penultimate
      (q.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne (mem_erase.mp hkK).1)).symm
    exact hz₀_gj (mem_of_mem_support_path_of_occ_preconnected hD hocc hq_path hz₀_f' hz₀_gi
      (hpen_eq ▸ q.getVert_mem_support (q.length - 1)))
  have he_ins : g i₀ = insert z₀ (g i₀ ∩ g j₀) := by
    ext u; simp only [mem_insert, mem_inter]
    refine ⟨fun hui ↦ if huj : u ∈ g j₀ then Or.inr ⟨hui, huj⟩ else Or.inl (by
      have hu_sdiff : u ∈ g i₀ \ g j₀ := mem_sdiff.mpr ⟨hui, huj⟩
      rwa [hz₀_eq, mem_singleton] at hu_sdiff), fun h ↦ h.elim (· ▸ hz₀_gi) And.left⟩
  have hT_ins : T.edges = insert (g i₀) S.edges := by
    rw [← hord.2.1]; change Finset.univ.image g = insert (g i₀) (K.image g)
    rw [← image_insert, insert_erase (mem_univ i₀)]
  exact ⟨S, g j₀, g i₀ ∩ g j₀, z₀, hS_tree, hS_card, mem_image_of_mem g hj₀K,
    inter_subset_right, hinter, hz₀_notS, he_ins, hT_ins⟩

private lemma not_induce_compl_reachable_of_adj {t : ℕ} {D : SimpleGraph (Fin t)}
    (hD : D.IsTree) {i₀ j₁ j₂ : Fin t} (hadj₁ : D.Adj i₀ j₁) (hadj₂ : D.Adj i₀ j₂)
    (hj₂₁ : j₂ ≠ j₁) :
    ¬ (D.induce ({i₀}ᶜ : Set (Fin t))).Reachable ⟨j₁, hadj₁.ne.symm⟩ ⟨j₂, hadj₂.ne.symm⟩ := by
  intro hreach
  obtain ⟨q', hq'_path⟩ := hreach.exists_isPath
  let emb := SimpleGraph.Embedding.induce (G := D) ({i₀}ᶜ : Set (Fin t))
  have hi₀_not_q₁ : i₀ ∉ (q'.map emb.toHom).support := fun hi₀_mem ↦ by
    rw [SimpleGraph.Walk.support_map] at hi₀_mem
    rcases List.mem_map.mp hi₀_mem with ⟨⟨u, hu⟩, _, hu_eq⟩
    exact hu (Set.mem_singleton_iff.mp hu_eq)
  let q₂ : D.Walk j₁ j₂ := SimpleGraph.Walk.cons hadj₁.symm
    (SimpleGraph.Walk.cons hadj₂ SimpleGraph.Walk.nil)
  have hq₂_path : q₂.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨⟨SimpleGraph.Walk.IsPath.nil, by simp [hadj₂.ne]⟩,
      by simp [hadj₁.ne.symm, hj₂₁.symm]⟩
  have hpath_eq := hD.isAcyclic.subsingleton_path j₁ j₂ |>.elim
    ⟨q'.map emb.toHom, hq'_path.map emb.injective⟩ ⟨q₂, hq₂_path⟩
  have hi₀_mem_q₁ : i₀ ∈ (q'.map emb.toHom).support := by
    have hsupp := congrArg (fun p : D.Path j₁ j₂ ↦ (p : D.Walk j₁ j₂).support) hpath_eq
    have hmem : i₀ ∈ q₂.support := by simp [q₂]
    change (q'.map emb.toHom).support = q₂.support at hsupp
    rwa [hsupp]
  exact hi₀_not_q₁ hi₀_mem_q₁

private lemma gluing_K_connected {t : ℕ} {D : SimpleGraph (Fin t)} (hD : D.IsTree)
    {i₀ j₁ : Fin t} (hadj₁ : D.Adj i₀ j₁) {K₁ K₂ : Finset (Fin t)}
    (hK₁ : ∀ k : Fin t, k ∈ K₁ ↔ k = i₀ ∨
      ∃ hk : k ≠ i₀, (D.induce ({i₀}ᶜ : Set (Fin t))).Reachable ⟨j₁, hadj₁.ne.symm⟩ ⟨k, hk⟩)
    (hK₂ : ∀ k : Fin t, k ∈ K₂ ↔ k = i₀ ∨ k ∉ K₁) :
    (D.induce (K₁ : Set (Fin t))).Connected ∧ (D.induce (K₂ : Set (Fin t))).Connected := by
  classical
  let D' : SimpleGraph ↥({i₀}ᶜ : Set (Fin t)) := D.induce ({i₀}ᶜ : Set (Fin t))
  have hi₀K₁ : i₀ ∈ K₁ := (hK₁ i₀).mpr (Or.inl rfl)
  have hi₀K₂ : i₀ ∈ K₂ := (hK₂ i₀).mpr (Or.inl rfl)
  have hj₁K₁ : j₁ ∈ K₁ := (hK₁ j₁).mpr (Or.inr ⟨hadj₁.ne.symm, SimpleGraph.Reachable.rfl⟩)
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨i₀, hi₀K₁⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    by_cases hki : k = i₀
    · subst hki; exact SimpleGraph.Reachable.rfl
    · obtain ⟨_, hreach⟩ := ((hK₁ k).mp hk).elim (fun h0 ↦ absurd h0 hki) id
      obtain ⟨q'⟩ := hreach
      let emb := SimpleGraph.Embedding.induce (G := D) ({i₀}ᶜ : Set (Fin t))
      have hq₁_K₁ : ∀ u ∈ (q'.map emb.toHom).support, u ∈ K₁ := fun u hu ↦ by
        rw [SimpleGraph.Walk.support_map] at hu
        rcases List.mem_map.mp hu with ⟨⟨w, hw⟩, hw_supp, rfl⟩
        exact (hK₁ w).mpr (Or.inr ⟨hw,
          SimpleGraph.Walk.reachable_of_mem_support q'.start_mem_support hw_supp⟩)
      have hw : (D.induce (K₁ : Set (Fin t))).Walk ⟨j₁, hj₁K₁⟩ ⟨k, hk⟩ :=
        (q'.map emb.toHom).induce (K₁ : Set (Fin t)) hq₁_K₁
      have hadj_ij : (D.induce (K₁ : Set (Fin t))).Adj ⟨i₀, hi₀K₁⟩ ⟨j₁, hj₁K₁⟩ := hadj₁
      exact hadj_ij.reachable.trans ⟨hw⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨i₀, hi₀K₂⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    by_cases hki : k = i₀
    · subst hki; exact SimpleGraph.Reachable.rfl
    · have hk_not_K₁ : k ∉ K₁ := ((hK₂ k).mp hk).elim (fun h0 ↦ absurd h0 hki) id
      obtain ⟨q, hq_path⟩ := hD.connected.exists_isPath i₀ k
      have hq_K₂ : ∀ u ∈ q.support, u ∈ K₂ := fun u hu ↦ by
        by_cases hui : u = i₀
        · subst hui; exact hi₀K₂
        · refine (hK₂ u).mpr (Or.inr fun huK₁ ↦ ?_)
          obtain ⟨_, hu_reach⟩ := ((hK₁ u).mp huK₁).elim (fun h0 ↦ absurd h0 hui) id
          by_cases huk : u = k
          · exact hk_not_K₁ (huk ▸ huK₁)
          · have hnot_i₀ : i₀ ∉ (q.dropUntil u hu).support := fun hi₀_mem ↦ by
              have hdisj := (q.take_spec hu ▸ hq_path).disjoint_support_of_append
                (SimpleGraph.Walk.not_nil_of_ne huk)
              have htail : i₀ ∈ (q.dropUntil u hu).tail.support := by
                rw [SimpleGraph.Walk.support_tail_of_not_nil _ (SimpleGraph.Walk.not_nil_of_ne huk)]
                exact ((SimpleGraph.Walk.mem_support_iff _).mp hi₀_mem).resolve_left (Ne.symm hui)
              exact hdisj (q.takeUntil u hu).start_mem_support htail
            have huk_reach : D'.Reachable ⟨u, hui⟩ ⟨k, hki⟩ :=
              ⟨(q.dropUntil u hu).induce ({i₀}ᶜ : Set (Fin t)) fun w hw hw0 ↦
                hnot_i₀ ((Set.mem_singleton_iff.mp hw0) ▸ hw)⟩
            exact hk_not_K₁ ((hK₁ k).mpr (Or.inr ⟨hki, hu_reach.trans huk_reach⟩))
      have hw : (D.induce (K₂ : Set (Fin t))).Walk ⟨i₀, hi₀K₂⟩ ⟨k, hk⟩ :=
        q.induce (K₂ : Set (Fin t)) hq_K₂
      exact ⟨hw⟩

private lemma decomp_gluing {r t : ℕ} {U : Type*} [DecidableEq U]
    {T : UniformHypergraph r U} {g : Fin t → Finset U} (hord : T.IsTightTreeOrdering g)
    (hr : 1 ≤ r) (hg_card : ∀ i : Fin t, #(g i) = r)
    {D : SimpleGraph (Fin t)} (hD : D.IsTree)
    (hadj_inter : ∀ {a b : Fin t}, D.Adj a b → #(g a ∩ g b) = r - 1)
    (hocc : ∀ v : U, (D.induce {i : Fin t | v ∈ g i}).Preconnected)
    (i₀ : Fin t) [Fintype ↑(D.neighborSet i₀)] (hdeg2 : 2 ≤ D.degree i₀) :
    ∃ (T₁ T₂ : UniformHypergraph r U),
      T₁.IsTightTree ∧ T₂.IsTightTree ∧ #T₁.edges < #T.edges ∧ #T₂.edges < #T.edges ∧
        T.edges = T₁.edges ∪ T₂.edges ∧ T₁.edges ∩ T₂.edges = {g i₀} ∧
        T₁.edges.biUnion id ∩ T₂.edges.biUnion id = g i₀ := by
  classical
  have hdegN : 2 ≤ #(D.neighborFinset i₀) := by simpa using hdeg2
  obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < #(D.neighborFinset i₀))
  have hadj₁ : D.Adj i₀ j₁ := (D.mem_neighborFinset i₀ j₁).mp hj₁
  obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp (by
    rw [card_erase_of_mem hj₁]; omega : 0 < #((D.neighborFinset i₀).erase j₁))
  have hj₂₁ : j₂ ≠ j₁ := (mem_erase.mp hj₂).1
  have hadj₂ : D.Adj i₀ j₂ := (D.mem_neighborFinset i₀ j₂).mp (mem_erase.mp hj₂).2
  let D' : SimpleGraph ↥({i₀}ᶜ : Set (Fin t)) := D.induce ({i₀}ᶜ : Set (Fin t))
  let K₁ : Finset (Fin t) := insert i₀
    (Finset.univ.filter fun k : Fin t ↦ ∃ hk : k ≠ i₀, D'.Reachable ⟨j₁, hadj₁.ne.symm⟩ ⟨k, hk⟩)
  let K₂ : Finset (Fin t) := insert i₀ (Finset.univ \ K₁)
  have hi₀K₁ : i₀ ∈ K₁ := mem_insert_self _ _
  have hi₀K₂ : i₀ ∈ K₂ := mem_insert_self _ _
  have hj₁K₁ : j₁ ∈ K₁ :=
    mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hadj₁.ne.symm, SimpleGraph.Reachable.rfl⟩)
  have hj₂_not_K₁ : j₂ ∉ K₁ := fun hj₂mem ↦
    (mem_insert.mp hj₂mem).elim hadj₂.ne.symm fun hj₂f ↦
      not_induce_compl_reachable_of_adj hD hadj₁ hadj₂ hj₂₁ (mem_filter.mp hj₂f).2.2
  have hK₁_lt : #K₁ < t := by
    have : K₁ ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ K₁, fun hEq ↦ hj₂_not_K₁ (hEq ▸ mem_univ j₂)⟩
    simpa using Finset.card_lt_card this
  have hK₂_lt : #K₂ < t := by
    have hj₁_not_K₂ : j₁ ∉ K₂ := fun hm ↦
      (mem_insert.mp hm).elim (fun h0 ↦ hadj₁.ne.symm h0) (fun hd ↦ (mem_sdiff.mp hd).2 hj₁K₁)
    have : K₂ ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ K₂, fun hEq ↦ hj₁_not_K₂ (hEq ▸ mem_univ j₁)⟩
    simpa using Finset.card_lt_card this
  have hK₁_mem : ∀ k : Fin t, k ∈ K₁ ↔ k = i₀ ∨
      ∃ hk : k ≠ i₀, D'.Reachable ⟨j₁, hadj₁.ne.symm⟩ ⟨k, hk⟩ := by
    intro k; simp [K₁]
  have hK₂_mem : ∀ k : Fin t, k ∈ K₂ ↔ k = i₀ ∨ k ∉ K₁ := by
    intro k; simp [K₂]
  obtain ⟨hK₁_conn, hK₂_conn⟩ := gluing_K_connected hD hadj₁ hK₁_mem hK₂_mem
  let T₁ : UniformHypergraph r U :=
    ⟨K₁.image g, fun _ hf ↦ by rcases mem_image.mp hf with ⟨i, _, rfl⟩; exact hg_card i⟩
  let T₂ : UniformHypergraph r U :=
    ⟨K₂.image g, fun _ hf ↦ by rcases mem_image.mp hf with ⟨i, _, rfl⟩; exact hg_card i⟩
  have hK_union : K₁ ∪ K₂ = Finset.univ := by
    ext k; simp only [mem_union, mem_univ, iff_true, K₂, mem_insert, mem_sdiff]
    by_cases hk : k ∈ K₁ <;> simp [hk]
  have hK_inter : K₁ ∩ K₂ = {i₀} := by
    ext k; simp only [mem_inter, mem_singleton, K₂, mem_insert, mem_sdiff, mem_univ, true_and]
    exact ⟨fun ⟨hk₁, h⟩ ↦ h.elim id (fun hn ↦ absurd hk₁ hn),
      fun hk ↦ ⟨hk ▸ hi₀K₁, Or.inl hk⟩⟩
  refine ⟨T₁, T₂,
    isTightTree_of_connected_subtree hD hr hg_card hadj_inter hocc ⟨i₀, hi₀K₁⟩ hK₁_conn,
    isTightTree_of_connected_subtree hD hr hg_card hadj_inter hocc ⟨i₀, hi₀K₂⟩ hK₂_conn,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hord.card_edges_eq]; change #(K₁.image g) < t
    rwa [card_image_of_injective _ hord.injective]
  · rw [hord.card_edges_eq]; change #(K₂.image g) < t
    rwa [card_image_of_injective _ hord.injective]
  · rw [← hord.2.1]; change Finset.univ.image g = K₁.image g ∪ K₂.image g
    rw [← image_union, hK_union]
  · change K₁.image g ∩ K₂.image g = {g i₀}
    rw [← Finset.image_inter _ _ hord.injective, hK_inter, image_singleton]
  · ext v; simp only [mem_inter, mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨f₁, hf₁, hvf₁⟩, ⟨f₂, hf₂, hvf₂⟩⟩
      rcases mem_image.mp hf₁ with ⟨a, haK₁, rfl⟩
      rcases mem_image.mp hf₂ with ⟨b, hbK₂, rfl⟩
      obtain ⟨q, hq_path⟩ := hD.connected.exists_isPath a b
      have hi₀_supp : i₀ ∈ q.support := by
        by_contra hi₀_not
        have ha0 : a ≠ i₀ := fun hEq ↦ hi₀_not (hEq ▸ q.start_mem_support)
        have hb0 : b ≠ i₀ := fun hEq ↦ hi₀_not (hEq ▸ q.end_mem_support)
        have ha_reach : D'.Reachable ⟨j₁, hadj₁.ne.symm⟩ ⟨a, ha0⟩ :=
          (mem_insert.mp haK₁).elim (fun h0 ↦ absurd h0 ha0) (fun hf ↦ (mem_filter.mp hf).2.2)
        have hab_reach : D'.Reachable ⟨a, ha0⟩ ⟨b, hb0⟩ :=
          ⟨q.induce ({i₀}ᶜ : Set (Fin t)) fun w hw hw0 ↦
            hi₀_not ((Set.mem_singleton_iff.mp hw0) ▸ hw)⟩
        have hb_K₁ : b ∈ K₁ :=
          mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hb0, ha_reach.trans hab_reach⟩)
        have hb_inter : b ∈ K₁ ∩ K₂ := mem_inter.mpr ⟨hb_K₁, hbK₂⟩
        rw [hK_inter, mem_singleton] at hb_inter; exact hb0 hb_inter
      exact mem_of_mem_support_path_of_occ_preconnected hD hocc hq_path hvf₁ hvf₂ hi₀_supp
    · intro hv
      exact ⟨⟨g i₀, mem_image_of_mem g hi₀K₁, hv⟩, ⟨g i₀, mem_image_of_mem g hi₀K₂, hv⟩⟩

/-- **Tight-tree decomposition theorem**: every tight `r`-tree `T` with at least two hyperedges
and a distinguished edge `e ∈ T.edges` either arises from a strictly smaller tight `r`-tree `S`
by attaching `e = insert z F` along an `(r - 1)`-subset `F` of some `f ∈ S.edges` using a new
vertex `z ∉ S.edges.biUnion id`, or decomposes as `T = T₁ ∪ T₂` into two strictly smaller tight
`r`-trees meeting precisely at `e` in both hyperedges and vertex supports. -/
theorem IsTightTree.decomp {r : ℕ} {U : Type*} [DecidableEq U]
    {T : UniformHypergraph r U} (hT : T.IsTightTree) (ht : 2 ≤ #T.edges)
    {e : Finset U} (he : e ∈ T.edges) :
    (∃ (S : UniformHypergraph r U) (f F : Finset U) (z : U),
      S.IsTightTree ∧ #S.edges + 1 = #T.edges ∧ f ∈ S.edges ∧ F ⊆ f ∧ #F = r - 1 ∧
        z ∉ S.edges.biUnion id ∧ e = insert z F ∧ T.edges = insert e S.edges) ∨
    (∃ (T₁ T₂ : UniformHypergraph r U),
      T₁.IsTightTree ∧ T₂.IsTightTree ∧ #T₁.edges < #T.edges ∧ #T₂.edges < #T.edges ∧
        T.edges = T₁.edges ∪ T₂.edges ∧ T₁.edges ∩ T₂.edges = {e} ∧
        T₁.edges.biUnion id ∩ T₂.edges.biUnion id = e) := by
  classical
  have hr : 1 ≤ r := hT.one_le_rank_of_two_le_card_edges ht
  rcases hT with ⟨t, g, hord⟩
  have ht2 : 2 ≤ t := by rwa [← hord.card_edges_eq]
  have h1t : 1 ≤ t := by omega
  have hg_card : ∀ i : Fin t, #(g i) = r := fun i ↦ T.edge_card _ (hord.mem_edges i)
  have hpz_ex : ∀ i : Fin t, ∃ zp : U × Fin t,
      0 < i.val → zp.2 < i ∧ zp.1 ∈ g i ∧ (∀ h : Fin t, h < i → zp.1 ∉ g h) ∧
        (g i).erase zp.1 ⊆ g zp.2 := fun i ↦ by
    by_cases hi : 0 < i.val
    · obtain ⟨z, p, hpi, hzi, hfresh, hsub⟩ := hord.2.2 i hi
      exact ⟨(z, p), fun _ ↦ ⟨hpi, hzi, hfresh, hsub⟩⟩
    · have hne : (g i).Nonempty := card_pos.mp (by rw [hg_card i]; omega)
      exact ⟨(hne.choose, i), fun h ↦ absurd h hi⟩
  let z : Fin t → U := fun i ↦ (hpz_ex i).choose.1
  let p : Fin t → Fin t := fun i ↦ (hpz_ex i).choose.2
  have hp_lt : ∀ i : Fin t, 0 < i.val → p i < i := fun i hi ↦ ((hpz_ex i).choose_spec hi).1
  have hz_mem : ∀ i : Fin t, 0 < i.val → z i ∈ g i := fun i hi ↦ ((hpz_ex i).choose_spec hi).2.1
  have hz_fresh : ∀ i : Fin t, 0 < i.val → ∀ h : Fin t, h < i → z i ∉ g h :=
    fun i hi ↦ ((hpz_ex i).choose_spec hi).2.2.1
  have hsub_parent : ∀ i : Fin t, 0 < i.val → (g i).erase (z i) ⊆ g (p i) :=
    fun i hi ↦ ((hpz_ex i).choose_spec hi).2.2.2
  let D : SimpleGraph (Fin t) := parentGraph p
  have hD : D.IsTree := parentGraph_isTree h1t hp_lt
  have hadj_inter : ∀ {a b : Fin t}, D.Adj a b → #(g a ∩ g b) = r - 1 := fun {a b} hadj ↦ by
    have hstep : ∀ {u v : Fin t}, u < v → p v = u → #(g v ∩ g u) = r - 1 :=
      fun {u v} huv hpv ↦ by
        have hv0 : 0 < v.val := Nat.zero_lt_of_lt huv
        have heq : g v ∩ g u = (g v).erase (z v) := by
          ext x; simp only [mem_inter, mem_erase]
          exact ⟨fun ⟨hxv, hxu⟩ ↦ ⟨fun hxz ↦ hz_fresh v hv0 u huv (hxz ▸ hxu), hxv⟩,
            fun ⟨hxz, hxv⟩ ↦ ⟨hxv, hpv ▸ hsub_parent v hv0 (mem_erase.mpr ⟨hxz, hxv⟩)⟩⟩
        rw [heq, card_erase_of_mem (hz_mem v hv0), hg_card v]
    rcases parentGraph_adj_iff.mp hadj with ⟨hab, hpb⟩ | ⟨hba, hpa⟩
    · rw [inter_comm]; exact hstep hab hpb
    · exact hstep hba hpa
  have hocc : ∀ v : U, (D.induce {i : Fin t | v ∈ g i}).Preconnected := by
    intro v ⟨a, ha⟩ ⟨b, hb⟩
    let Occ : Finset (Fin t) := Finset.univ.filter (fun i ↦ v ∈ g i)
    let r₀ := Occ.min' ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩
    have hr₀_mem : v ∈ g r₀ := (mem_filter.mp (Occ.min'_mem _)).2
    have hreach_r₀ : ∀ k : ℕ, ∀ hk : k < t, ∀ hk_mem : v ∈ g ⟨k, hk⟩,
        (D.induce {j : Fin t | v ∈ g j}).Reachable ⟨r₀, hr₀_mem⟩ ⟨⟨k, hk⟩, hk_mem⟩ :=
      fun k ↦ Nat.strongRecOn k fun k ih hkt hk_mem ↦ by
        let j : Fin t := ⟨k, hkt⟩
        have hr₀_le : r₀ ≤ j := Occ.min'_le j (mem_filter.mpr ⟨mem_univ j, hk_mem⟩)
        rcases eq_or_lt_of_le hr₀_le with hEq | hlt
        · have hsub_eq : (⟨r₀, hr₀_mem⟩ : ↥{j : Fin t | v ∈ g j}) = ⟨j, hk_mem⟩ := Subtype.ext hEq
          rw [hsub_eq]
        · have hj0 : 0 < j.val := Nat.zero_lt_of_lt hlt
          have hv_ne : v ≠ z j := fun hEq ↦ hz_fresh j hj0 r₀ hlt (hEq ▸ hr₀_mem)
          have hv_parent : v ∈ g (p j) := hsub_parent j hj0 (mem_erase.mpr ⟨hv_ne, hk_mem⟩)
          have hadj_pj : (D.induce {j : Fin t | v ∈ g j}).Adj ⟨p j, hv_parent⟩ ⟨j, hk_mem⟩ :=
            parentGraph_adj_iff.mpr (Or.inl ⟨hp_lt j hj0, rfl⟩)
          exact (ih (p j).val (hp_lt j hj0) (p j).isLt hv_parent).trans hadj_pj.reachable
    exact (hreach_r₀ a.val a.isLt ha).symm.trans (hreach_r₀ b.val b.isLt hb)
  have he_im : e ∈ Finset.univ.image g := by rwa [hord.2.1]
  rcases mem_image.mp he_im with ⟨i₀, _, hi₀_eq⟩
  subst hi₀_eq
  by_cases hdeg1 : D.degree i₀ = 1
  · exact Or.inl (decomp_leaf hord hr hg_card hD hadj_inter hocc i₀ ht2 hdeg1)
  · have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht2
    have hdeg_pos : 0 < D.degree i₀ := hD.connected.preconnected.degree_pos_of_nontrivial i₀
    exact Or.inr (decomp_gluing hord hr hg_card hD hadj_inter hocc i₀ (by omega))

end Decomposition

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Branching `4`-edge tight `3`-tree on `Fin 6` with center `{0, 1, 2}` and three pendant
edges `{0, 1, 3}`, `{0, 2, 4}`, and `{1, 2, 5}`. -/
def branchingTightTreeThreeFin6 : UniformHypergraph 3 (Fin 6) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {1, 2, 5}}
  edge_card e he := by fin_cases he <;> decide

/-- The hyperedge finset of `branchingTightTreeThreeFin6`. -/
@[simp] lemma edges_branchingTightTreeThreeFin6 :
    branchingTightTreeThreeFin6.edges = {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {1, 2, 5}} := rfl

/-- Non-vacuity witness: the `4`-edge tight path `tightPath 3 6` on `Fin 6` is a tight `3`-tree
covering all vertices of `Fin 6`. -/
theorem tightPath_three_six_isTightTree :
    (tightPath 3 6).IsTightTree ∧ #(tightPath 3 6).edges = 4 ∧
      (tightPath 3 6).edges.biUnion id = Finset.univ :=
  ⟨tightPath_isTightTree (by decide) (by decide),
    card_edges_tightPath (by decide) (by decide),
    biUnion_tightPath_eq_univ (by decide) (by decide)⟩

/-- Non-vacuity witness: `branchingTightTreeThreeFin6` is a `4`-edge tight `3`-tree on `Fin 6`
covering `Fin 6` and is not isomorphic to the tight path `tightPath 3 6`. -/
theorem branchingTightTreeThreeFin6_isTightTree :
    branchingTightTreeThreeFin6.IsTightTree ∧ #branchingTightTreeThreeFin6.edges = 4 ∧
      branchingTightTreeThreeFin6.edges.biUnion id = Finset.univ ∧
      ¬ branchingTightTreeThreeFin6.IsIso (tightPath 3 6) := by
  let seq : Fin 4 → Finset (Fin 6) := fun i ↦ match i with
    | ⟨0, _⟩ => {0, 1, 2}
    | ⟨1, _⟩ => {0, 1, 3}
    | ⟨2, _⟩ => {0, 2, 4}
    | ⟨3, _⟩ => {1, 2, 5}
  refine ⟨⟨4, seq, by decide, ?_, fun i hi ↦ ?_⟩,
    by rw [edges_branchingTightTreeThreeFin6]; decide, ?_, ?_⟩
  · ext e; rw [edges_branchingTightTreeThreeFin6]
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi, seq], fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · fin_cases i
    · exact absurd hi (Nat.lt_irrefl 0)
    · refine ⟨3, 0, by decide, by decide, fun h hh ↦ ?_, by decide⟩
      fin_cases h <;> first | exact absurd hh (by decide) | decide
    · refine ⟨4, 0, by decide, by decide, fun h hh ↦ ?_, by decide⟩
      fin_cases h <;> first | exact absurd hh (by decide) | decide
    · refine ⟨5, 0, by decide, by decide, fun h hh ↦ ?_, by decide⟩
      fin_cases h <;> first | exact absurd hh (by decide) | decide
  · rw [edges_branchingTightTreeThreeFin6]; decide
  · rw [isIso_iff]; rintro ⟨φ⟩
    have hdeg : ∀ u : Fin 6, branchingTightTreeThreeFin6.degree u = 3 ∨
        branchingTightTreeThreeFin6.degree u = 1 := fun u ↦ by
      rw [degree_def, incEdges_def, edges_branchingTightTreeThreeFin6]; fin_cases u <;> decide
    have hinc : (tightPath 3 6).incEdges 1 = {tightPathEdge 3 6 0, tightPathEdge 3 6 1} := by
      ext f; simp only [mem_incEdges_iff, mem_tightPath_edges_iff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, h1f⟩
        have hk' := mem_tightPathEdge_iff.mp h1f
        rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> simp
      · rintro (rfl | rfl) <;>
          exact ⟨_, by omega, rfl⟩ |> fun h ↦ ⟨h, mem_tightPathEdge_iff.mpr ⟨by omega, by omega⟩⟩
    have hne01 : tightPathEdge 3 6 0 ≠ tightPathEdge 3 6 1 := fun hEq ↦ by
      have := tightPathEdge_injective (by omega : 1 ≤ 3) (by omega) (by omega) hEq; omega
    have hdeg1 : (tightPath 3 6).degree 1 = 2 := by
      rw [degree_def, hinc, card_pair hne01]
    have hiso := φ.degree_eq (φ.toEquiv.symm 1)
    rw [← Iso.coe_toEquiv, φ.toEquiv.apply_symm_apply, hdeg1] at hiso
    rcases hdeg (φ.toEquiv.symm 1) with h3 | h1 <;> omega

/-- Separation witness for `IsTightTree.decomp`: at the end edge `{0, 1, 2}` of `tightPath 3 6`,
only the leaf case holds and the gluing case fails. -/
theorem tightPath_three_six_not_gluing_at_end :
    ¬ ∃ (T₁ T₂ : UniformHypergraph 3 (Fin 6)),
      T₁.IsTightTree ∧ T₂.IsTightTree ∧
        #T₁.edges < #(tightPath 3 6).edges ∧ #T₂.edges < #(tightPath 3 6).edges ∧
        (tightPath 3 6).edges = T₁.edges ∪ T₂.edges ∧
        T₁.edges ∩ T₂.edges = {tightPathEdge 3 6 0} ∧
        T₁.edges.biUnion id ∩ T₂.edges.biUnion id = tightPathEdge 3 6 0 := by
  rintro ⟨T₁, T₂, _, _, _, _, hunion, hinter, hVinter⟩
  have hcardP : #(tightPath 3 6).edges = 4 := card_edges_tightPath (by decide) (by decide)
  have hsum : #T₁.edges + #T₂.edges = 5 := by
    have h := card_union_add_card_inter T₁.edges T₂.edges
    rw [← hunion, hinter, hcardP, card_singleton] at h; exact h.symm
  have h2₁ : 2 ≤ #T₁.edges := by omega
  have h2₂ : 2 ≤ #T₂.edges := by omega
  have he₁_mem : tightPathEdge 3 6 1 ∈ T₁.edges ∪ T₂.edges :=
    hunion ▸ mem_tightPath_edges_iff.mpr ⟨1, by decide, rfl⟩
  have h3_in_e : ∀ (A B : UniformHypergraph 3 (Fin 6)), 2 ≤ #B.edges →
      (tightPath 3 6).edges = A.edges ∪ B.edges → A.edges ∩ B.edges = {tightPathEdge 3 6 0} →
      A.edges.biUnion id ∩ B.edges.biUnion id = tightPathEdge 3 6 0 →
      tightPathEdge 3 6 1 ∈ A.edges → False := by
    intro A B h2B hU hI hVI h1A
    have hcard_erase : 0 < #(B.edges.erase (tightPathEdge 3 6 0)) := by
      by_cases hm : tightPathEdge 3 6 0 ∈ B.edges
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    rcases Finset.card_pos.mp hcard_erase with ⟨g, hg⟩
    have hgP : g ∈ (tightPath 3 6).edges := hU ▸ mem_union_right _ (mem_of_mem_erase hg)
    rcases mem_tightPath_edges_iff.mp hgP with ⟨k, hk, rfl⟩
    have hk_ne_0 : k ≠ 0 := fun h0 ↦ (mem_erase.mp hg).1 (by rw [h0])
    have hk_ne_1 : k ≠ 1 := fun h1 ↦ by
      have hmemI : tightPathEdge 3 6 1 ∈ A.edges ∩ B.edges :=
        mem_inter.mpr ⟨h1A, h1 ▸ mem_of_mem_erase hg⟩
      rw [hI, mem_singleton] at hmemI
      have h01 := tightPathEdge_injective (by omega : 1 ≤ 3) (by omega) (by omega) hmemI
      omega
    have hk23 : k = 2 ∨ k = 3 := by omega
    have h3_A : (3 : Fin 6) ∈ A.edges.biUnion id :=
      mem_biUnion.mpr ⟨tightPathEdge 3 6 1, h1A, mem_tightPathEdge_iff.mpr ⟨by omega, by omega⟩⟩
    have h3_B : (3 : Fin 6) ∈ B.edges.biUnion id := by
      refine mem_biUnion.mpr
        ⟨tightPathEdge 3 6 k, mem_of_mem_erase hg, mem_tightPathEdge_iff.mpr ?_⟩
      rcases hk23 with rfl | rfl <;> exact ⟨by omega, by omega⟩
    have h3_e : (3 : Fin 6) ∈ tightPathEdge 3 6 0 := hVI ▸ mem_inter.mpr ⟨h3_A, h3_B⟩
    have hlt := (mem_tightPathEdge_iff.mp h3_e).2
    change (3 : Fin 6).val < 0 + 3 at hlt
    omega
  rcases mem_union.mp he₁_mem with h1 | h2
  · exact h3_in_e T₁ T₂ h2₂ hunion hinter hVinter h1
  · exact h3_in_e T₂ T₁ h2₁ (hunion.trans (Finset.union_comm T₁.edges T₂.edges))
      ((Finset.inter_comm T₂.edges T₁.edges).trans hinter)
      ((Finset.inter_comm (T₂.edges.biUnion id) (T₁.edges.biUnion id)).trans hVinter) h2

/-- Separation witness for `IsTightTree.decomp`: at the central edge `{0, 1, 2}` of
`branchingTightTreeThreeFin6`, only the gluing case holds and the leaf case fails. -/
theorem not_leaf_decomp_branchingTightTreeThreeFin6 :
    ¬ ∃ (S : UniformHypergraph 3 (Fin 6)) (f F : Finset (Fin 6)) (z : Fin 6),
      S.IsTightTree ∧ #S.edges + 1 = #branchingTightTreeThreeFin6.edges ∧ f ∈ S.edges ∧
        F ⊆ f ∧ #F = 3 - 1 ∧ z ∉ S.edges.biUnion id ∧
        ({0, 1, 2} : Finset (Fin 6)) = insert z F ∧
        branchingTightTreeThreeFin6.edges = insert ({0, 1, 2} : Finset (Fin 6)) S.edges := by
  rintro ⟨S, _, F, z, _, hcard, _, _, _, hz_not, hz_ins, hT_ins⟩
  have hcardB : #branchingTightTreeThreeFin6.edges = 4 := by
    rw [edges_branchingTightTreeThreeFin6]; decide
  have hS_not_e : ({0, 1, 2} : Finset (Fin 6)) ∉ S.edges := fun hmem ↦ by
    have hEq : branchingTightTreeThreeFin6.edges = S.edges := by
      rw [hT_ins, insert_eq_of_mem hmem]
    have hS4 : #S.edges = 4 := hEq ▸ hcardB
    omega
  have hS_eq : S.edges = {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}} := by
    have heq := congrArg (fun A : Finset (Finset (Fin 6)) ↦ A.erase {0, 1, 2}) hT_ins
    rw [erase_insert hS_not_e, edges_branchingTightTreeThreeFin6] at heq
    rw [← heq]; decide
  have hbi : ({0, 1, 2} : Finset (Fin 6)) ⊆ S.edges.biUnion id := by rw [hS_eq]; decide
  exact hz_not (hbi (hz_ins ▸ mem_insert_self z F))

/-- Non-tight-tree witness: the `2`-uniform tight cycle `tightCycle 2 3` is not a tight `2`-tree.
-/
theorem not_tightCycle_two_three_isTightTree :
    ¬ (tightCycle 2 3 (by decide)).IsTightTree := by
  intro hT
  have hbi := hT.card_biUnion_eq
  have hcard : #(tightCycle 2 3 (by decide)).edges = 3 :=
    card_edges_tightCycle (by decide) (by decide)
  have hle : #((tightCycle 2 3 (by decide)).edges.biUnion id) ≤ 3 :=
    (card_le_univ _).trans_eq (Fintype.card_fin 3)
  omega

/-- Non-tight-tree witness: the complete `2`-uniform hypergraph `complete 2 (Fin 3)` is not a
tight `2`-tree. -/
theorem not_complete_two_fin3_isTightTree :
    ¬ (complete 2 (Fin 3)).IsTightTree := by
  intro hT
  have hbi := hT.card_biUnion_eq
  have hcard : #(complete 2 (Fin 3)).edges = 3 := by
    rw [card_edges_complete, Fintype.card_fin]; decide
  have hle : #((complete 2 (Fin 3)).edges.biUnion id) ≤ 3 :=
    (card_le_univ _).trans_eq (Fintype.card_fin 3)
  omega

/-- Non-tight-tree witness: the empty `3`-uniform hypergraph `empty 3 (Fin 4)` is not a tight
`3`-tree. -/
theorem not_empty_three_fin4_isTightTree : ¬ (empty 3 (Fin 4)).IsTightTree := by
  intro hT
  have h1 := hT.one_le_card_edges
  rw [edges_empty, card_empty] at h1; omega

/-- Sharpness witness for `mem_shadow_iff`: when `r = 0`, the single-edge hypergraph with edge `∅`
has `#∅ = 0 - 1` and `∅ ⊆ ∅`, yet `∅` does not lie in its shadow (which is empty). -/
theorem not_mem_shadow_zero_uniform :
    let H := (empty 0 (Fin 2)).insertEdge (∅ : Finset (Fin 2)) card_empty
    (∅ : Finset (Fin 2)) ∈ H.edges ∧ #(∅ : Finset (Fin 2)) = 0 - 1 ∧
      (∅ : Finset (Fin 2)) ∉ H.shadow := by
  refine ⟨by simp, by simp, ?_⟩
  simp [mem_shadow_iff_exists_erase]

/-- Graph-tree equivalence witness: the `4`-vertex path graph `SimpleGraph.pathGraph 4` converts
to a tight `2`-tree covering `Fin 4`, and the `2`-uniform tight path `tightPath 2 4` converts
back to a simple-graph tree on `↥((tightPath 2 4).edges.biUnion id)`. -/
theorem pathGraph_four_graph_tree_witness :
    (SimpleGraph.pathGraph 4).toUniformHypergraph.IsTightTree ∧
      (tightPath 2 4).toSimpleGraph.IsTree ∧
      ¬ (⊥ : SimpleGraph (Fin 1)).toUniformHypergraph.IsTightTree := by
  refine ⟨(SimpleGraph.isTree_pathGraph.mpr (by decide)).toUniformHypergraph_isTightTree
      (by simp),
    (tightPath_isTightTree (by decide) (by decide)).isTree_toSimpleGraph, fun hT ↦ ?_⟩
  have h1 := hT.one_le_card_edges
  have hem : (⊥ : SimpleGraph (Fin 1)).toUniformHypergraph.edges = ∅ := by
    ext e
    simp only [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
      SimpleGraph.isClique_iff, Set.Pairwise, mem_coe, SimpleGraph.bot_adj, notMem_empty,
      iff_false, not_and]
    intro hpair hcard
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    exact hpair (mem_insert_self a {b}) (mem_insert_of_mem (mem_singleton_self b)) hab
  rw [hem, card_empty] at h1
  omega

end Witnesses

end TauCeti.UniformHypergraph
