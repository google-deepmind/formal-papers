/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PairStability.ProductCvn
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# The Cartesian Skeleton of a Graph and Its Direct-Product Factorization

This module formalizes Hammack–Imrich–Klavžar's Cartesian skeleton `SimpleGraph.cartesianSkeleton`
for simple graphs on arbitrary (not necessarily finite) vertex types, proves its isomorphism
equivariance `Iso.cartesianSkeletonCongr` and exact box-product factorization
`cartesianSkeleton_tensorProd` on twin-free non-isolated graphs, and establishes its connectivity
and bipartite two-component decomposition on finite graphs
(`cartesianSkeleton_connected_of_not_isBipartite`, `cartesianSkeletonIsoSum`).

## Main declarations

* `SimpleGraph.cartesianSkeleton`, `SimpleGraph.cartesianSkeleton_def`,
  `SimpleGraph.cartesianSkeleton_adj`, `SimpleGraph.Iso.cartesianSkeletonCongr`:
  the Cartesian skeleton `S(G)` keeping non-dispensable common-neighbor pairs (`¬(D1) ∧ ¬(D2)`) and
  its functorial graph isomorphism invariance.
* `SimpleGraph.cartesianSkeleton_bot`, `SimpleGraph.cartesianSkeleton_completeGraph`,
  `SimpleGraph.cartesianSkeleton_tensorProd`: computation on empty and complete graphs, and the
  exact box-product identity
  `(G.tensorProd H).cartesianSkeleton = G.cartesianSkeleton □ H.cartesianSkeleton`
  on twin-free graphs without isolated vertices.
* `SimpleGraph.cartesianSkeleton_reachable_of_commonNeighbors_nonempty`,
  `SimpleGraph.cartesianSkeleton_reachable_of_even_walk`,
  `SimpleGraph.cartesianSkeleton_connected_of_not_isBipartite`,
  `SimpleGraph.cartesianSkeleton_induce_connected_of_isBipartite`,
  `SimpleGraph.cartesianSkeletonIsoSum`, `SimpleGraph.cartesianSkeletonIsoSum_symm_apply`:
  potential-descent connectivity of `S(G)` on finite connected non-bipartite graphs and the
  two-connected-component sum decomposition on finite connected bipartite graphs.
* Witnesses: `SimpleGraph.cartesianSkeleton_completeGraph_fin_three`,
  `SimpleGraph.cartesianSkeleton_cycleGraph_four`,
  `SimpleGraph.not_cartesianSkeleton_tensorProd_cycleGraph_four_completeGraph_fin_three`.

## References

* Yan-Li Qin, Binzhou Xia, Sanming Zhou, *Stability of graph pairs involving vertex-transitive
  graphs*, arXiv:2210.06777 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Cartesian Skeleton Definition, API, and Functoriality -/

section Definition

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The Hammack–Imrich–Klavžar Cartesian skeleton `S(G)` of a simple graph `G`: distinct vertices
`u ≠ v` having at least one common neighbor in `G` and avoiding both dispensability obstructions
`(D1)` (`∃ w, N(u) ∩ N(v) ⊂ N(u) ∩ N(w)` and `N(u) ∩ N(v) ⊂ N(v) ∩ N(w)`) and `(D2)`
(`∃ w, N(u) ⊂ N(w) ⊂ N(v) ∨ N(v) ⊂ N(w) ⊂ N(u)`). -/
def cartesianSkeleton (G : SimpleGraph V) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧ (G.commonNeighbors u v).Nonempty ∧
      ¬ (∃ w : V, G.commonNeighbors u v ⊂ G.commonNeighbors u w ∧
        G.commonNeighbors u v ⊂ G.commonNeighbors v w) ∧
      ¬ (∃ w : V, (G.neighborSet u ⊂ G.neighborSet w ∧ G.neighborSet w ⊂ G.neighborSet v) ∨
        (G.neighborSet v ⊂ G.neighborSet w ∧ G.neighborSet w ⊂ G.neighborSet u))
  symm := ⟨fun u v ⟨hne, hcm, hd1, hd2⟩ ↦ by
    refine ⟨hne.symm, ?_, fun ⟨w, h1, h2⟩ ↦ hd1 ⟨w, ?_, ?_⟩, fun ⟨w, h⟩ ↦ hd2 ⟨w, h.symm⟩⟩
    · rwa [commonNeighbors_symm]
    · rw [commonNeighbors_symm]; exact h2
    · rw [commonNeighbors_symm]; exact h1⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of adjacency in `SimpleGraph.cartesianSkeleton`. -/
lemma cartesianSkeleton_def (G : SimpleGraph V) (u v : V) :
    G.cartesianSkeleton.Adj u v =
      (u ≠ v ∧ (G.commonNeighbors u v).Nonempty ∧
        ¬ (∃ w : V, G.commonNeighbors u v ⊂ G.commonNeighbors u w ∧
          G.commonNeighbors u v ⊂ G.commonNeighbors v w) ∧
        ¬ (∃ w : V, (G.neighborSet u ⊂ G.neighborSet w ∧ G.neighborSet w ⊂ G.neighborSet v) ∨
          (G.neighborSet v ⊂ G.neighborSet w ∧ G.neighborSet w ⊂ G.neighborSet u))) := rfl

/-- Adjacency characterization for `SimpleGraph.cartesianSkeleton`. -/
@[simp, grind =]
theorem cartesianSkeleton_adj (G : SimpleGraph V) (u v : V) :
    G.cartesianSkeleton.Adj u v ↔
      u ≠ v ∧ (G.commonNeighbors u v).Nonempty ∧
        ¬ (∃ w : V, G.commonNeighbors u v ⊂ G.commonNeighbors u w ∧
          G.commonNeighbors u v ⊂ G.commonNeighbors v w) ∧
        ¬ (∃ w : V, (G.neighborSet u ⊂ G.neighborSet w ∧ G.neighborSet w ⊂ G.neighborSet v) ∨
          (G.neighborSet v ⊂ G.neighborSet w ∧ G.neighborSet w ⊂ G.neighborSet u)) := Iff.rfl

private lemma neighborSet_image_iso (e : G ≃g H) (u : V) :
    e '' G.neighborSet u = H.neighborSet (e u) := by
  ext y
  simp only [Set.mem_image, mem_neighborSet]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ e.map_rel_iff.mpr hx,
    fun hy ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa using hy), e.apply_symm_apply y⟩⟩

private lemma commonNeighbors_image_iso (e : G ≃g H) (u v : V) :
    e '' G.commonNeighbors u v = H.commonNeighbors (e u) (e v) := by
  rw [commonNeighbors_eq, commonNeighbors_eq, Set.image_inter e.injective,
    neighborSet_image_iso e u, neighborSet_image_iso e v]

private lemma ssubset_image_iff_of_iso (e : G ≃g H) {s t : Set V} :
    e '' s ⊂ e '' t ↔ s ⊂ t :=
  ⟨fun ⟨hsub, hnsub⟩ ↦ ⟨(Set.image_subset_image_iff e.injective).mp hsub,
      fun h ↦ hnsub (Set.image_mono h)⟩,
   fun ⟨hsub, hnsub⟩ ↦ ⟨Set.image_mono hsub,
      fun h ↦ hnsub ((Set.image_subset_image_iff e.injective).mp h)⟩⟩

/-- Graph isomorphism between Cartesian skeletons induced by a graph isomorphism `G ≃g H`. -/
def Iso.cartesianSkeletonCongr (e : G ≃g H) :
    G.cartesianSkeleton ≃g H.cartesianSkeleton where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change H.cartesianSkeleton.Adj (e u) (e v) ↔ G.cartesianSkeleton.Adj u v
    simp only [cartesianSkeleton_adj, e.injective.ne_iff]
    refine and_congr_right fun _ ↦ ?_
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [← commonNeighbors_image_iso e u v, Set.image_nonempty]
    · rw [not_iff_not]
      constructor
      · rintro ⟨w', h1, h2⟩
        refine ⟨e.symm w', ?_, ?_⟩
        · rw [← ssubset_image_iff_of_iso e, commonNeighbors_image_iso, commonNeighbors_image_iso,
            e.apply_symm_apply]
          exact h1
        · rw [← ssubset_image_iff_of_iso e, commonNeighbors_image_iso, commonNeighbors_image_iso,
            e.apply_symm_apply]
          exact h2
      · rintro ⟨w, h1, h2⟩
        refine ⟨e w, ?_, ?_⟩
        · rwa [← commonNeighbors_image_iso, ← commonNeighbors_image_iso, ssubset_image_iff_of_iso]
        · rwa [← commonNeighbors_image_iso, ← commonNeighbors_image_iso, ssubset_image_iff_of_iso]
    · rw [not_iff_not]
      constructor
      · rintro ⟨w', h | h⟩
        · refine ⟨e.symm w', Or.inl ⟨?_, ?_⟩⟩
          · rw [← ssubset_image_iff_of_iso e, neighborSet_image_iso, neighborSet_image_iso,
              e.apply_symm_apply]
            exact h.1
          · rw [← ssubset_image_iff_of_iso e, neighborSet_image_iso, neighborSet_image_iso,
              e.apply_symm_apply]
            exact h.2
        · refine ⟨e.symm w', Or.inr ⟨?_, ?_⟩⟩
          · rw [← ssubset_image_iff_of_iso e, neighborSet_image_iso, neighborSet_image_iso,
              e.apply_symm_apply]
            exact h.1
          · rw [← ssubset_image_iff_of_iso e, neighborSet_image_iso, neighborSet_image_iso,
              e.apply_symm_apply]
            exact h.2
      · rintro ⟨w, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · refine ⟨e w, Or.inl ⟨?_, ?_⟩⟩
          · rwa [← neighborSet_image_iso, ← neighborSet_image_iso, ssubset_image_iff_of_iso]
          · rwa [← neighborSet_image_iso, ← neighborSet_image_iso, ssubset_image_iff_of_iso]
        · refine ⟨e w, Or.inr ⟨?_, ?_⟩⟩
          · rwa [← neighborSet_image_iso, ← neighborSet_image_iso, ssubset_image_iff_of_iso]
          · rwa [← neighborSet_image_iso, ← neighborSet_image_iso, ssubset_image_iff_of_iso]

@[simp, grind =]
theorem Iso.cartesianSkeletonCongr_apply (e : G ≃g H) (v : V) :
    Iso.cartesianSkeletonCongr e v = e v := rfl

@[simp, grind =]
theorem Iso.cartesianSkeletonCongr_symm_apply (e : G ≃g H) (w : W) :
    (Iso.cartesianSkeletonCongr e).symm w = e.symm w := rfl

/-- The Cartesian skeleton of the edgeless graph `⊥` is `⊥`. -/
@[simp]
theorem cartesianSkeleton_bot (V : Type*) : (⊥ : SimpleGraph V).cartesianSkeleton = ⊥ := by
  ext u v
  simp only [cartesianSkeleton_adj, bot_adj, iff_false, not_and]
  rintro _ ⟨x, hx⟩ _ _
  rw [mem_commonNeighbors] at hx
  exact hx.1

/-- On any type with at least three distinct vertices, the Cartesian skeleton of
`completeGraph V` equals `completeGraph V` (on `Fin 2`, common neighbors are empty so `S(K_2) = ⊥`).
-/
theorem cartesianSkeleton_completeGraph {V : Type*} (h3 : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    (completeGraph V).cartesianSkeleton = completeGraph V := by
  ext u v
  simp only [cartesianSkeleton_adj, top_adj]
  refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_, ?_, ?_⟩⟩
  · obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
    by_cases hau : a = u
    · by_cases hbv : b = v
      · refine ⟨c, (mem_commonNeighbors _).mpr ?_⟩
        rw [top_adj, top_adj]
        exact ⟨hau ▸ hac, hbv ▸ hbc⟩
      · by_cases hbu : b = u
        · exact absurd (hau.trans hbu.symm) hab
        · refine ⟨b, (mem_commonNeighbors _).mpr ?_⟩
          rw [top_adj, top_adj]
          exact ⟨Ne.symm hbu, Ne.symm hbv⟩
    · by_cases hav : a = v
      · by_cases hbu : b = u
        · refine ⟨c, (mem_commonNeighbors _).mpr ?_⟩
          rw [top_adj, top_adj]
          exact ⟨hbu ▸ hbc, hav ▸ hac⟩
        · refine ⟨b, (mem_commonNeighbors _).mpr ?_⟩
          rw [top_adj, top_adj]
          exact ⟨Ne.symm hbu, hav ▸ hab⟩
      · refine ⟨a, (mem_commonNeighbors _).mpr ?_⟩
        rw [top_adj, top_adj]
        exact ⟨Ne.symm hau, Ne.symm hav⟩
  · rintro ⟨w, h1, h2⟩
    have hnw : w ≠ u ∧ w ≠ v := by
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · rw [heq, commonNeighbors_symm] at h2
        exact h2.ne rfl
      · rw [heq] at h1
        exact h1.ne rfl
    have hw_uv : w ∈ (completeGraph V).commonNeighbors u v :=
      (mem_commonNeighbors _).mpr ⟨hnw.1.symm, hnw.2.symm⟩
    exact absurd ((mem_commonNeighbors _).mp (h1.subset hw_uv)).2 (fun h ↦ h rfl)
  · rintro ⟨w, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · obtain ⟨x, hxw, hxu⟩ := Set.exists_of_ssubset h1
      rw [mem_neighborSet, top_adj] at hxw hxu
      have hne : w ≠ u := by rw [not_ne_iff] at hxu; exact hxu ▸ hxw
      have hw_in : w ∈ (completeGraph V).neighborSet u := (mem_neighborSet _ _ _).mpr hne.symm
      exact absurd (h1.subset hw_in) (by simp)
    · obtain ⟨x, hxw, hxv⟩ := Set.exists_of_ssubset h1
      rw [mem_neighborSet, top_adj] at hxw hxv
      have hne : w ≠ v := by rw [not_ne_iff] at hxv; exact hxv ▸ hxw
      have hw_in : w ∈ (completeGraph V).neighborSet v := (mem_neighborSet _ _ _).mpr hne.symm
      exact absurd (h1.subset hw_in) (by simp)

end Definition

/-! ### 2. Box-Product Factorization of `cartesianSkeleton (G.tensorProd H)` -/

section TensorFactorization

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma neighborSet_tensorProd (u : V) (w : W) :
    (G.tensorProd H).neighborSet (u, w) = G.neighborSet u ×ˢ H.neighborSet w := by
  ext ⟨u', w'⟩
  simp [mem_neighborSet, tensorProd_adj]

private lemma commonNeighbors_tensorProd (u₁ u₂ : V) (w₁ w₂ : W) :
    (G.tensorProd H).commonNeighbors (u₁, w₁) (u₂, w₂) =
      G.commonNeighbors u₁ u₂ ×ˢ H.commonNeighbors w₁ w₂ := by
  rw [commonNeighbors_eq, commonNeighbors_eq, commonNeighbors_eq, neighborSet_tensorProd,
    neighborSet_tensorProd, Set.prod_inter_prod]

private lemma set_prod_ssubset_left {α β : Type*} {A₁ A₂ : Set α} {B : Set β}
    (hB : B.Nonempty) (hA : A₁ ⊂ A₂) : A₁ ×ˢ B ⊂ A₂ ×ˢ B := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨a, ha2, ha1⟩ := Set.exists_of_ssubset hA
  refine ⟨Set.prod_mono hA.subset Set.Subset.rfl, fun hsub ↦ ?_⟩
  exact ha1 (hsub (Set.mk_mem_prod ha2 hb)).1

private lemma set_prod_ssubset_right {α β : Type*} {A : Set α} {B₁ B₂ : Set β}
    (hA : A.Nonempty) (hB : B₁ ⊂ B₂) : A ×ˢ B₁ ⊂ A ×ˢ B₂ := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb2, hb1⟩ := Set.exists_of_ssubset hB
  refine ⟨Set.prod_mono Set.Subset.rfl hB.subset, fun hsub ↦ ?_⟩
  exact hb1 (hsub (Set.mk_mem_prod ha hb2)).2

private lemma commonNeighbors_self_eq {α : Type*} (G' : SimpleGraph α) (a : α) :
    G'.commonNeighbors a a = G'.neighborSet a := by
  rw [commonNeighbors_eq, Set.inter_self]

private lemma commonNeighbors_eq_left_of_ssubset {α : Type*} {G' : SimpleGraph α} {a b : α}
    (h : G'.neighborSet a ⊂ G'.neighborSet b) :
    G'.commonNeighbors a b = G'.neighborSet a := by
  rw [commonNeighbors_eq, Set.inter_eq_left.mpr h.subset]

private lemma commonNeighbors_eq_right_of_ssubset {α : Type*} {G' : SimpleGraph α} {a b : α}
    (h : G'.neighborSet b ⊂ G'.neighborSet a) :
    G'.commonNeighbors a b = G'.neighborSet b := by
  rw [commonNeighbors_eq, Set.inter_eq_right.mpr h.subset]

private lemma tensorProd_no_diagonal_cartesianSkeleton
    (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree)
    (hGne : ∀ v : V, (G.neighborSet v).Nonempty)
    (hHne : ∀ w : W, (H.neighborSet w).Nonempty)
    {u₁ u₂ : V} {w₁ w₂ : W} (hu : u₁ ≠ u₂) (hw : w₁ ≠ w₂) :
    ¬ (G.tensorProd H).cartesianSkeleton.Adj (u₁, w₁) (u₂, w₂) := by
  rintro ⟨_, hcm, hd1, hd2⟩
  rw [commonNeighbors_tensorProd] at hcm
  have hcmG : (G.commonNeighbors u₁ u₂).Nonempty := (Set.prod_nonempty_iff.mp hcm).1
  have hcmH : (H.commonNeighbors w₁ w₂).Nonempty := (Set.prod_nonempty_iff.mp hcm).2
  have hGne_eq : G.neighborSet u₁ ≠ G.neighborSet u₂ := fun heq ↦ hu (hGtf heq)
  have hHne_eq : H.neighborSet w₁ ≠ H.neighborSet w₂ := fun heq ↦ hw (hHtf heq)
  have hd1_witness : ∀ (z₁ : V) (z₂ : W),
      G.commonNeighbors u₁ u₂ ×ˢ H.commonNeighbors w₁ w₂ ⊂
        G.commonNeighbors u₁ z₁ ×ˢ H.commonNeighbors w₁ z₂ →
      G.commonNeighbors u₁ u₂ ×ˢ H.commonNeighbors w₁ w₂ ⊂
        G.commonNeighbors u₂ z₁ ×ˢ H.commonNeighbors w₂ z₂ → False := fun z₁ z₂ h1 h2 ↦
    hd1 ⟨(z₁, z₂), by simpa only [commonNeighbors_tensorProd] using h1,
      by simpa only [commonNeighbors_tensorProd] using h2⟩
  have hGcases : G.neighborSet u₁ ⊂ G.neighborSet u₂ ∨ G.neighborSet u₂ ⊂ G.neighborSet u₁ ∨
      (G.commonNeighbors u₁ u₂ ⊂ G.neighborSet u₁ ∧
        G.commonNeighbors u₁ u₂ ⊂ G.neighborSet u₂) := by
    by_cases h12 : G.neighborSet u₁ ⊆ G.neighborSet u₂
    · exact Or.inl ⟨h12, fun h21 ↦ hGne_eq (Set.Subset.antisymm h12 h21)⟩
    · by_cases h21 : G.neighborSet u₂ ⊆ G.neighborSet u₁
      · exact Or.inr (Or.inl ⟨h21, fun h ↦ hGne_eq (Set.Subset.antisymm h h21)⟩)
      · exact Or.inr (Or.inr
          ⟨⟨commonNeighbors_subset_neighborSet_left _ _ _,
              fun h ↦ h12 (h.trans (commonNeighbors_subset_neighborSet_right _ _ _))⟩,
           ⟨commonNeighbors_subset_neighborSet_right _ _ _,
              fun h ↦ h21 (h.trans (commonNeighbors_subset_neighborSet_left _ _ _))⟩⟩)
  have hHcases : H.neighborSet w₁ ⊂ H.neighborSet w₂ ∨ H.neighborSet w₂ ⊂ H.neighborSet w₁ ∨
      (H.commonNeighbors w₁ w₂ ⊂ H.neighborSet w₁ ∧
        H.commonNeighbors w₁ w₂ ⊂ H.neighborSet w₂) := by
    by_cases h12 : H.neighborSet w₁ ⊆ H.neighborSet w₂
    · exact Or.inl ⟨h12, fun h21 ↦ hHne_eq (Set.Subset.antisymm h12 h21)⟩
    · by_cases h21 : H.neighborSet w₂ ⊆ H.neighborSet w₁
      · exact Or.inr (Or.inl ⟨h21, fun h ↦ hHne_eq (Set.Subset.antisymm h h21)⟩)
      · exact Or.inr (Or.inr
          ⟨⟨commonNeighbors_subset_neighborSet_left _ _ _,
              fun h ↦ h12 (h.trans (commonNeighbors_subset_neighborSet_right _ _ _))⟩,
           ⟨commonNeighbors_subset_neighborSet_right _ _ _,
              fun h ↦ h21 (h.trans (commonNeighbors_subset_neighborSet_left _ _ _))⟩⟩)
  rcases hGcases with hGu12 | hGu21 | ⟨hGu1, hGu2⟩ <;>
    rcases hHcases with hHw12 | hHw21 | ⟨hHw1, hHw2⟩
  · refine hd2 ⟨(u₁, w₂), Or.inl ⟨?_, ?_⟩⟩
    · rw [neighborSet_tensorProd, neighborSet_tensorProd]
      exact set_prod_ssubset_right (hGne u₁) hHw12
    · rw [neighborSet_tensorProd, neighborSet_tensorProd]
      exact set_prod_ssubset_left (hHne w₂) hGu12
  · refine hd1_witness u₂ w₁ ?_ ?_
    · rw [commonNeighbors_eq_right_of_ssubset hHw21, commonNeighbors_self_eq]
      exact set_prod_ssubset_right hcmG hHw21
    · rw [commonNeighbors_eq_left_of_ssubset hGu12, commonNeighbors_self_eq,
        commonNeighbors_symm H w₂ w₁]
      exact set_prod_ssubset_left hcmH hGu12
  · refine hd1_witness u₂ w₁ ?_ ?_
    · rw [commonNeighbors_self_eq]
      exact set_prod_ssubset_right hcmG hHw1
    · rw [commonNeighbors_eq_left_of_ssubset hGu12, commonNeighbors_self_eq,
        commonNeighbors_symm H w₂ w₁]
      exact set_prod_ssubset_left hcmH hGu12
  · refine hd1_witness u₁ w₂ ?_ ?_
    · rw [commonNeighbors_eq_right_of_ssubset hGu21, commonNeighbors_self_eq]
      exact set_prod_ssubset_left hcmH hGu21
    · rw [commonNeighbors_symm G u₂ u₁, commonNeighbors_eq_left_of_ssubset hHw12,
        commonNeighbors_self_eq]
      exact set_prod_ssubset_right hcmG hHw12
  · refine hd2 ⟨(u₂, w₁), Or.inr ⟨?_, ?_⟩⟩
    · rw [neighborSet_tensorProd, neighborSet_tensorProd]
      exact set_prod_ssubset_right (hGne u₂) hHw21
    · rw [neighborSet_tensorProd, neighborSet_tensorProd]
      exact set_prod_ssubset_left (hHne w₁) hGu21
  · refine hd1_witness u₁ w₂ ?_ ?_
    · rw [commonNeighbors_eq_right_of_ssubset hGu21, commonNeighbors_self_eq]
      exact set_prod_ssubset_left hcmH hGu21
    · rw [commonNeighbors_symm G u₂ u₁, commonNeighbors_self_eq]
      exact set_prod_ssubset_right hcmG hHw2
  · refine hd1_witness u₁ w₂ ?_ ?_
    · rw [commonNeighbors_self_eq]
      exact set_prod_ssubset_left hcmH hGu1
    · rw [commonNeighbors_symm G u₂ u₁, commonNeighbors_eq_left_of_ssubset hHw12,
        commonNeighbors_self_eq]
      exact set_prod_ssubset_right hcmG hHw12
  · refine hd1_witness u₂ w₁ ?_ ?_
    · rw [commonNeighbors_eq_right_of_ssubset hHw21, commonNeighbors_self_eq]
      exact set_prod_ssubset_right hcmG hHw21
    · rw [commonNeighbors_self_eq, commonNeighbors_symm H w₂ w₁]
      exact set_prod_ssubset_left hcmH hGu2
  · refine hd1_witness u₁ w₂ ?_ ?_
    · rw [commonNeighbors_self_eq]
      exact set_prod_ssubset_left hcmH hGu1
    · rw [commonNeighbors_symm G u₂ u₁, commonNeighbors_self_eq]
      exact set_prod_ssubset_right hcmG hHw2

private lemma prod_ssubset_prod_left_eq {α β : Type*} {A B : Set α} {C₁ C₂ : Set β}
    (hA : A.Nonempty) (hC1 : C₁.Nonempty) (h1 : A ×ˢ C₁ ⊂ B ×ˢ C₂) (hBA : B ⊆ A) :
    C₁ ⊂ C₂ := by
  have h1sub : A ×ˢ C₁ ⊆ B ×ˢ C₂ := h1.subset
  have hAB : A ⊆ B := fun a ha ↦ (h1sub (Set.mk_mem_prod ha hC1.some_mem)).1
  have hEq : A = B := Set.Subset.antisymm hAB hBA
  subst hEq
  refine ⟨fun c hc ↦ (h1sub (Set.mk_mem_prod hA.some_mem hc)).2, fun hC21 ↦ h1.ne ?_⟩
  ext ⟨a, c⟩
  exact ⟨fun hx ↦ h1sub hx, fun hx ↦ ⟨hx.1, hC21 hx.2⟩⟩

private lemma cartesianSkeleton_tensorProd_vertical
    (hGne : ∀ v : V, (G.neighborSet v).Nonempty)
    (u : V) {w₁ w₂ : W} :
    (G.tensorProd H).cartesianSkeleton.Adj (u, w₁) (u, w₂) ↔ H.cartesianSkeleton.Adj w₁ w₂ := by
  simp only [cartesianSkeleton_adj, ne_eq, Prod.mk.injEq, true_and]
  simp only [commonNeighbors_eq, neighborSet_tensorProd, Set.prod_inter_prod, Set.inter_self]
  rw [Set.prod_nonempty_iff, and_iff_right (hGne u)]
  refine and_congr_right fun _ ↦ and_congr_right fun hcm ↦ ?_
  have hw1 : (H.neighborSet w₁).Nonempty := hcm.mono Set.inter_subset_left
  have hw2 : (H.neighborSet w₂).Nonempty := hcm.mono Set.inter_subset_right
  have hd1_iff : (∃ z : V × W,
      G.neighborSet u ×ˢ (H.neighborSet w₁ ∩ H.neighborSet w₂) ⊂
        (G.neighborSet u ×ˢ H.neighborSet w₁) ∩ (G.tensorProd H).neighborSet z ∧
      G.neighborSet u ×ˢ (H.neighborSet w₁ ∩ H.neighborSet w₂) ⊂
        (G.neighborSet u ×ˢ H.neighborSet w₂) ∩ (G.tensorProd H).neighborSet z) ↔
      ∃ w' : W,
        H.neighborSet w₁ ∩ H.neighborSet w₂ ⊂ H.neighborSet w₁ ∩ H.neighborSet w' ∧
        H.neighborSet w₁ ∩ H.neighborSet w₂ ⊂ H.neighborSet w₂ ∩ H.neighborSet w' := by
    constructor
    · rintro ⟨⟨u', w'⟩, h1, h2⟩
      rw [neighborSet_tensorProd, Set.prod_inter_prod] at h1 h2
      exact ⟨w', prod_ssubset_prod_left_eq (hGne u) hcm h1 Set.inter_subset_left,
        prod_ssubset_prod_left_eq (hGne u) hcm h2 Set.inter_subset_left⟩
    · rintro ⟨w', h1, h2⟩
      refine ⟨(u, w'), ?_, ?_⟩
      · rw [neighborSet_tensorProd, Set.prod_inter_prod, Set.inter_self]
        exact set_prod_ssubset_right (hGne u) h1
      · rw [neighborSet_tensorProd, Set.prod_inter_prod, Set.inter_self]
        exact set_prod_ssubset_right (hGne u) h2
  have hd2_iff : (∃ z : V × W,
      (G.neighborSet u ×ˢ H.neighborSet w₁ ⊂ (G.tensorProd H).neighborSet z ∧
        (G.tensorProd H).neighborSet z ⊂ G.neighborSet u ×ˢ H.neighborSet w₂) ∨
      (G.neighborSet u ×ˢ H.neighborSet w₂ ⊂ (G.tensorProd H).neighborSet z ∧
        (G.tensorProd H).neighborSet z ⊂ G.neighborSet u ×ˢ H.neighborSet w₁)) ↔
      ∃ w' : W, (H.neighborSet w₁ ⊂ H.neighborSet w' ∧ H.neighborSet w' ⊂ H.neighborSet w₂) ∨
        (H.neighborSet w₂ ⊂ H.neighborSet w' ∧ H.neighborSet w' ⊂ H.neighborSet w₁) := by
    constructor
    · rintro ⟨⟨u', w'⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [neighborSet_tensorProd] at h1 h2
        have hu1 : G.neighborSet u ⊆ G.neighborSet u' := fun a ha ↦
          (h1.subset (Set.mk_mem_prod ha hw1.some_mem)).1
        have hu2 : G.neighborSet u' ⊆ G.neighborSet u := fun a ha ↦
          (h2.subset (Set.mk_mem_prod ha
            (h1.subset (Set.mk_mem_prod (hGne u).some_mem hw1.some_mem)).2)).1
        have hu_eq : G.neighborSet u' = G.neighborSet u := Set.Subset.antisymm hu2 hu1
        refine ⟨w', Or.inl ⟨?_, ?_⟩⟩
        · exact prod_ssubset_prod_left_eq (hGne u) hw1 h1 hu_eq.subset
        · rw [hu_eq] at h2
          exact prod_ssubset_prod_left_eq (hGne u)
            (hw1.mono fun b hb ↦ (h1.subset (Set.mk_mem_prod (hGne u).some_mem hb)).2)
            h2 Set.Subset.rfl
      · rw [neighborSet_tensorProd] at h1 h2
        have hu1 : G.neighborSet u ⊆ G.neighborSet u' := fun a ha ↦
          (h1.subset (Set.mk_mem_prod ha hw2.some_mem)).1
        have hu2 : G.neighborSet u' ⊆ G.neighborSet u := fun a ha ↦
          (h2.subset (Set.mk_mem_prod ha
            (h1.subset (Set.mk_mem_prod (hGne u).some_mem hw2.some_mem)).2)).1
        have hu_eq : G.neighborSet u' = G.neighborSet u := Set.Subset.antisymm hu2 hu1
        refine ⟨w', Or.inr ⟨?_, ?_⟩⟩
        · exact prod_ssubset_prod_left_eq (hGne u) hw2 h1 hu_eq.subset
        · rw [hu_eq] at h2
          exact prod_ssubset_prod_left_eq (hGne u)
            (hw2.mono fun b hb ↦ (h1.subset (Set.mk_mem_prod (hGne u).some_mem hb)).2)
            h2 Set.Subset.rfl
    · rintro ⟨w', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨(u, w'), Or.inl ⟨?_, ?_⟩⟩
        · rw [neighborSet_tensorProd]
          exact set_prod_ssubset_right (hGne u) h1
        · rw [neighborSet_tensorProd]
          exact set_prod_ssubset_right (hGne u) h2
      · refine ⟨(u, w'), Or.inr ⟨?_, ?_⟩⟩
        · rw [neighborSet_tensorProd]
          exact set_prod_ssubset_right (hGne u) h1
        · rw [neighborSet_tensorProd]
          exact set_prod_ssubset_right (hGne u) h2
  rw [hd1_iff, hd2_iff]

/-- **Box-product factorization of the Cartesian skeleton**: when `G` and `H` are twin-free and
have no isolated vertices, the Cartesian skeleton of the direct product `G.tensorProd H` equals
the box product of their Cartesian skeletons `G.cartesianSkeleton □ H.cartesianSkeleton`. -/
theorem cartesianSkeleton_tensorProd (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree)
    (hGne : ∀ v : V, (G.neighborSet v).Nonempty)
    (hHne : ∀ w : W, (H.neighborSet w).Nonempty) :
    (G.tensorProd H).cartesianSkeleton = G.cartesianSkeleton □ H.cartesianSkeleton := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  rw [boxProd_adj]
  by_cases hu : u₁ = u₂
  · subst hu
    have hleft : ¬ G.cartesianSkeleton.Adj u₁ u₁ := G.cartesianSkeleton.loopless.irrefl u₁
    simp only [hleft, false_and, false_or, and_true]
    exact cartesianSkeleton_tensorProd_vertical (G := G) (H := H) hGne u₁
  · by_cases hw : w₁ = w₂
    · subst hw
      have hright : ¬ H.cartesianSkeleton.Adj w₁ w₁ := H.cartesianSkeleton.loopless.irrefl w₁
      simp only [hright, false_and, or_false, and_true]
      let hswap :=
        Iso.cartesianSkeletonCongr (Iso.tensorProdComm : G.tensorProd H ≃g H.tensorProd G)
      rw [← hswap.map_rel_iff]
      change (H.tensorProd G).cartesianSkeleton.Adj (w₁, u₁) (w₁, u₂) ↔
        G.cartesianSkeleton.Adj u₁ u₂
      exact cartesianSkeleton_tensorProd_vertical (G := H) (H := G) hHne w₁
    · simp only [hu, hw, and_false, or_false, iff_false]
      exact tensorProd_no_diagonal_cartesianSkeleton hGtf hHtf hGne hHne hu hw

end TensorFactorization

/-! ### 3. Connectivity and Bipartite Decomposition on Finite Graphs -/

section Connectivity

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def skelPotential (G : SimpleGraph V) (u v : V) : ℕ :=
  (Nat.card V + 1) * (Nat.card V - (G.commonNeighbors u v).ncard) +
    ((G.neighborSet u \ G.neighborSet v) ∪ (G.neighborSet v \ G.neighborSet u)).ncard

private lemma ncard_le_nat_card [Finite V] (s : Set V) : s.ncard ≤ Nat.card V := by
  rw [← Set.ncard_univ V]
  exact Set.ncard_le_ncard (Set.subset_univ s) (Set.toFinite _)

private lemma skelPotential_lt_of_ssubset_commonNeighbors [Finite V] {u v x y : V}
    (hssub : G.commonNeighbors u v ⊂ G.commonNeighbors x y) :
    skelPotential G x y < skelPotential G u v := by
  have hlt : (G.commonNeighbors u v).ncard < (G.commonNeighbors x y).ncard :=
    Set.ncard_lt_ncard hssub (Set.toFinite _)
  have hle_xy : (G.commonNeighbors x y).ncard ≤ Nat.card V := ncard_le_nat_card _
  have hd_xy : ((G.neighborSet x \ G.neighborSet y) ∪
      (G.neighborSet y \ G.neighborSet x)).ncard ≤ Nat.card V := ncard_le_nat_card _
  have hmul : (Nat.card V + 1) * (Nat.card V - (G.commonNeighbors x y).ncard) +
      (Nat.card V + 1) ≤
      (Nat.card V + 1) * (Nat.card V - (G.commonNeighbors u v).ncard) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold skelPotential
  omega

private lemma sdiff_union_ssubset_of_chain {α : Type*} {A B C : Set α}
    (hAB : A ⊂ B) (hBC : B ⊂ C) :
    ((A \ B) ∪ (B \ A) ⊂ (A \ C) ∪ (C \ A)) ∧
      ((B \ C) ∪ (C \ B) ⊂ (A \ C) ∪ (C \ A)) := by
  have hAC : A ⊂ C := hAB.trans hBC
  rw [Set.sdiff_eq_empty.mpr hAB.subset, Set.empty_union,
    Set.sdiff_eq_empty.mpr hBC.subset, Set.empty_union,
    Set.sdiff_eq_empty.mpr hAC.subset, Set.empty_union]
  refine ⟨⟨Set.sdiff_subset_sdiff hBC.subset Set.Subset.rfl, fun hsub ↦ ?_⟩,
    ⟨Set.sdiff_subset_sdiff Set.Subset.rfl hAB.subset, fun hsub ↦ ?_⟩⟩
  · obtain ⟨c, hcC, hcB⟩ := Set.exists_of_ssubset hBC
    have hcA : c ∉ A := fun hm ↦ hcB (hAB.subset hm)
    exact hcB (hsub ⟨hcC, hcA⟩).1
  · obtain ⟨b, hbB, hbA⟩ := Set.exists_of_ssubset hAB
    have hbC : b ∈ C := hBC.subset hbB
    exact (hsub ⟨hbC, hbA⟩).2 hbB

private lemma skelPotential_step [Finite V] {u v : V} (hne : u ≠ v)
    (hcm : (G.commonNeighbors u v).Nonempty) (hnadj : ¬ G.cartesianSkeleton.Adj u v) :
    ∃ w : V, (G.commonNeighbors u w).Nonempty ∧ (G.commonNeighbors w v).Nonempty ∧
      skelPotential G u w < skelPotential G u v ∧
      skelPotential G w v < skelPotential G u v := by
  simp only [cartesianSkeleton_adj, hne, ne_eq, not_false_eq_true, hcm, true_and,
    not_and, not_not] at hnadj
  by_cases hd1 : ∃ w : V, G.commonNeighbors u v ⊂ G.commonNeighbors u w ∧
      G.commonNeighbors u v ⊂ G.commonNeighbors v w
  · obtain ⟨w, h1, h2⟩ := hd1
    have h2' : G.commonNeighbors u v ⊂ G.commonNeighbors w v := by
      rwa [commonNeighbors_symm G w v]
    exact ⟨w, hcm.mono h1.subset, hcm.mono h2'.subset,
      skelPotential_lt_of_ssubset_commonNeighbors h1,
      skelPotential_lt_of_ssubset_commonNeighbors h2'⟩
  · obtain ⟨w, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hnadj hd1
    · have hcm_uv_eq : G.commonNeighbors u v = G.neighborSet u := by
        rw [commonNeighbors_eq, Set.inter_eq_left.mpr (h1.subset.trans h2.subset)]
      have hu_ne : (G.neighborSet u).Nonempty := hcm_uv_eq ▸ hcm
      have huw_eq : G.commonNeighbors u w = G.neighborSet u := by
        rw [commonNeighbors_eq, Set.inter_eq_left.mpr h1.subset]
      have hwv_eq : G.commonNeighbors w v = G.neighborSet w := by
        rw [commonNeighbors_eq, Set.inter_eq_left.mpr h2.subset]
      have ⟨hs1, hs2⟩ := sdiff_union_ssubset_of_chain h1 h2
      refine ⟨w, huw_eq ▸ hu_ne, hwv_eq ▸ (hu_ne.mono h1.subset), ?_, ?_⟩
      · unfold skelPotential
        rw [huw_eq, hcm_uv_eq]
        exact Nat.add_lt_add_left (Set.ncard_lt_ncard hs1 (Set.toFinite _)) _
      · unfold skelPotential
        rw [hwv_eq, hcm_uv_eq]
        have hle_cn : (G.neighborSet u).ncard ≤ (G.neighborSet w).ncard :=
          Set.ncard_le_ncard h1.subset (Set.toFinite _)
        have hmul : (Nat.card V + 1) * (Nat.card V - (G.neighborSet w).ncard) ≤
            (Nat.card V + 1) * (Nat.card V - (G.neighborSet u).ncard) :=
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hle_cn _)
        exact Nat.add_lt_add_of_le_of_lt hmul (Set.ncard_lt_ncard hs2 (Set.toFinite _))
    · have hcm_uv_eq : G.commonNeighbors u v = G.neighborSet v := by
        rw [commonNeighbors_eq, Set.inter_eq_right.mpr (h1.subset.trans h2.subset)]
      have hv_ne : (G.neighborSet v).Nonempty := hcm_uv_eq ▸ hcm
      have hvw_eq : G.commonNeighbors w v = G.neighborSet v := by
        rw [commonNeighbors_eq, Set.inter_eq_right.mpr h1.subset]
      have huw_eq : G.commonNeighbors u w = G.neighborSet w := by
        rw [commonNeighbors_eq, Set.inter_eq_right.mpr h2.subset]
      have ⟨hs1, hs2⟩ := sdiff_union_ssubset_of_chain h1 h2
      have hdiff_symm : ∀ a b : V, ((G.neighborSet a \ G.neighborSet b) ∪
          (G.neighborSet b \ G.neighborSet a)) =
          ((G.neighborSet b \ G.neighborSet a) ∪ (G.neighborSet a \ G.neighborSet b)) :=
        fun _ _ ↦ Set.union_comm _ _
      refine ⟨w, huw_eq ▸ (hv_ne.mono h1.subset), hvw_eq ▸ hv_ne, ?_, ?_⟩
      · unfold skelPotential
        rw [huw_eq, hcm_uv_eq, hdiff_symm u w, hdiff_symm u v]
        have hle_cn : (G.neighborSet v).ncard ≤ (G.neighborSet w).ncard :=
          Set.ncard_le_ncard h1.subset (Set.toFinite _)
        have hmul : (Nat.card V + 1) * (Nat.card V - (G.neighborSet w).ncard) ≤
            (Nat.card V + 1) * (Nat.card V - (G.neighborSet v).ncard) :=
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hle_cn _)
        exact Nat.add_lt_add_of_le_of_lt hmul (Set.ncard_lt_ncard hs2 (Set.toFinite _))
      · unfold skelPotential
        rw [hvw_eq, hcm_uv_eq, hdiff_symm w v, hdiff_symm u v]
        exact Nat.add_lt_add_left (Set.ncard_lt_ncard hs1 (Set.toFinite _)) _

/-- In any finite graph `G`, two vertices sharing at least one common neighbor are reachable in the
Cartesian skeleton `G.cartesianSkeleton`. -/
theorem cartesianSkeleton_reachable_of_commonNeighbors_nonempty [Finite V]
    {u v : V} (hcm : (G.commonNeighbors u v).Nonempty) :
    G.cartesianSkeleton.Reachable u v := by
  suffices h : ∀ k : ℕ, ∀ u v : V, (G.commonNeighbors u v).Nonempty →
      skelPotential G u v ≤ k → G.cartesianSkeleton.Reachable u v from
    h (skelPotential G u v) u v hcm le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v hcm hk
    by_cases huv : u = v
    · exact huv ▸ .refl u
    · by_cases hadj : G.cartesianSkeleton.Adj u v
      · exact hadj.reachable
      · obtain ⟨w, h1, h2, hlt1, hlt2⟩ := skelPotential_step huv hcm hadj
        exact (ih _ (lt_of_lt_of_le hlt1 hk) u w h1 le_rfl).trans
          (ih _ (lt_of_lt_of_le hlt2 hk) w v h2 le_rfl)

private lemma reachable_of_even_walk_aux [Finite V] :
    ∀ {u v : V} (p : G.Walk u v), Even p.length → G.cartesianSkeleton.Reachable u v
  | _, _, .nil, _ => .refl _
  | _, _, .cons _ .nil, hp => by simp at hp
  | _, _, .cons (v := b) hab (.cons hbd r), hp =>
    have hev : Even r.length := by
      simpa [Walk.length_cons, Nat.even_add] using hp
    (cartesianSkeleton_reachable_of_commonNeighbors_nonempty
      ⟨b, (mem_commonNeighbors G).mpr ⟨hab, hbd.symm⟩⟩).trans
      (reachable_of_even_walk_aux r hev)

/-- In any finite graph `G`, the endpoints of any walk of even length are reachable in
`G.cartesianSkeleton`. -/
theorem cartesianSkeleton_reachable_of_even_walk [Finite V] {u v : V}
    (p : G.Walk u v) (hp : Even p.length) :
    G.cartesianSkeleton.Reachable u v :=
  reachable_of_even_walk_aux p hp

/-- The Cartesian skeleton of a finite connected non-bipartite graph is connected. -/
theorem cartesianSkeleton_connected_of_not_isBipartite [Finite V]
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    G.cartesianSkeleton.Connected := by
  have : Nonempty V := hconn.nonempty
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected u v
  rcases Nat.even_or_odd p.length with hp | hp
  · exact cartesianSkeleton_reachable_of_even_walk p hp
  · obtain ⟨c, hc⟩ := hconn.exists_odd_closed_walk hnb u
    have hev : Even (c.append p).length := by
      rw [Walk.length_append]
      exact hc.add_odd hp
    exact cartesianSkeleton_reachable_of_even_walk (c.append p) hev

/-- For any two-coloring `c : G.Coloring Bool` of a finite connected graph `G`, the Cartesian
skeleton induced on either non-empty color class `{v | c v = b}` is connected. -/
theorem cartesianSkeleton_induce_connected_of_isBipartite [Finite V] [Nontrivial V]
    (hconn : G.Connected) (c : G.Coloring Bool) (b : Bool) :
    (G.cartesianSkeleton.induce {v : V | c v = b}).Connected := by
  have hne_class : ∃ v₀ : V, c v₀ = b := by
    obtain ⟨u⟩ := hconn.nonempty
    obtain ⟨w, huw⟩ := hconn.neighborSet_nonempty u
    have hcne : c u ≠ c w := c.valid huw
    cases hb : b <;> cases hcu : c u <;> cases hcw : c w
    all_goals first | exact absurd (hcu.trans hcw.symm) hcne | exact ⟨u, hcu⟩ | exact ⟨w, hcw⟩
  obtain ⟨v₀, hv₀⟩ := hne_class
  refine connected_iff _ |>.mpr ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨v₀, hv₀⟩⟩⟩
  obtain ⟨p⟩ := hconn.preconnected u v
  have hp_even : Even p.length := (c.even_length_iff_congr p).mpr (by rw [hu, hv])
  obtain ⟨q⟩ := cartesianSkeleton_reachable_of_even_walk p hp_even
  have hq_color : ∀ {x y : V}, G.cartesianSkeleton.Walk x y → c x = c y := by
    intro x y r
    induction r with
    | nil => rfl
    | @cons x₁ y₁ _ hxy _ ih =>
      obtain ⟨_, ⟨z, hz⟩, _⟩ := hxy
      rw [mem_commonNeighbors] at hz
      have h1 : c x₁ ≠ c z := c.valid hz.1
      have h2 : c y₁ ≠ c z := c.valid hz.2
      have hxy_eq : c x₁ = c y₁ := by
        cases hx1 : c x₁ <;> cases hy1 : c y₁ <;> cases hzz : c z <;> simp_all
      exact hxy_eq.trans ih
  have walk_lift : ∀ {x y : V}, G.cartesianSkeleton.Walk x y →
      ∀ (hx : c x = b) (hy : c y = b),
      (G.cartesianSkeleton.induce {v : V | c v = b}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y r hx hy
    induction r with
    | nil => exact .refl _
    | @cons x₁ y₁ _ hxy r' ih =>
      have hy1 : c y₁ = b := (hq_color r').trans hy
      exact Reachable.trans (Adj.reachable (by exact hxy)) (ih hy1 hy)
  exact walk_lift q hu hv

/-- For a connected or general bipartite graph `G` with `Bool`-coloring `c`, the Cartesian skeleton
`G.cartesianSkeleton` is isomorphic to the disjoint union of the two induced subgraphs on its
color classes `{v | c v = true}` and `{v | c v = false}`. -/
def cartesianSkeletonIsoSum (G : SimpleGraph V) (c : G.Coloring Bool) :
    G.cartesianSkeleton ≃g
      (G.cartesianSkeleton.induce {v : V | c v = true}) ⊕g
        (G.cartesianSkeleton.induce {v : V | c v = false}) where
  toFun v := if hv : c v = true then .inl ⟨v, hv⟩ else .inr ⟨v, Bool.eq_false_iff.mpr hv⟩
  invFun s := Sum.elim Subtype.val Subtype.val s
  left_inv v := by by_cases hv : c v = true <;> simp [hv]
  right_inv s := by
    rcases s with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hv' : c v = true := hv
      dsimp only [Sum.elim_inl]
      split_ifs; rfl
    · have hv' : c v = false := hv
      dsimp only [Sum.elim_inr]
      split_ifs <;> simp_all
  map_rel_iff' := by
    intro u v
    have hsame : ∀ x y : V, G.cartesianSkeleton.Adj x y → c x = c y := by
      intro x y hxy
      obtain ⟨_, ⟨z, hz⟩, _⟩ := hxy
      rw [mem_commonNeighbors] at hz
      have h1 : c x ≠ c z := c.valid hz.1
      have h2 : c y ≠ c z := c.valid hz.2
      cases hx : c x <;> cases hy : c y <;> cases hzz : c z <;> simp_all
    simp only [Equiv.coe_fn_mk]
    split_ifs <;> simp only [sum_adj, induce_adj, false_iff]
    · intro h; exact absurd (hsame u v h) (by simp_all)
    · intro h; exact absurd (hsame u v h) (by simp_all)

@[simp, grind =]
theorem cartesianSkeletonIsoSum_symm_apply (G : SimpleGraph V) (c : G.Coloring Bool)
    (s : {v : V | c v = true} ⊕ {v : V | c v = false}) :
    (G.cartesianSkeletonIsoSum c).symm s = Sum.elim Subtype.val Subtype.val s := rfl

@[simp, grind =]
theorem cartesianSkeletonIsoSum_apply_of_true (G : SimpleGraph V) (c : G.Coloring Bool)
    {v : V} (hv : c v = true) :
    G.cartesianSkeletonIsoSum c v = .inl ⟨v, hv⟩ := by
  dsimp [cartesianSkeletonIsoSum]
  split_ifs; rfl

@[simp, grind =]
theorem cartesianSkeletonIsoSum_apply_of_false (G : SimpleGraph V) (c : G.Coloring Bool)
    {v : V} (hv : c v = false) :
    G.cartesianSkeletonIsoSum c v = .inr ⟨v, hv⟩ := by
  dsimp [cartesianSkeletonIsoSum]
  split_ifs <;> simp_all

end Connectivity

/-! ### 4. Concrete Witnesses -/

section Witness

/-- Non-vacuity witness: `cartesianSkeleton (completeGraph (Fin 3)) = completeGraph (Fin 3)`. -/
theorem cartesianSkeleton_completeGraph_fin_three :
    (completeGraph (Fin 3)).cartesianSkeleton = completeGraph (Fin 3) :=
  cartesianSkeleton_completeGraph ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- Sharpness witness for `cartesianSkeleton_connected_of_not_isBipartite`: on the bipartite
twin-bearing 4-cycle `cycleGraph 4`, `S(C_4)` has edges `{0, 2}` and `{1, 3}` and is therefore
disconnected (`S(C_4)` breaks into two `K_2` components). -/
theorem cartesianSkeleton_cycleGraph_four :
    (cycleGraph 4).cartesianSkeleton.Adj 0 2 ∧
      ¬ (cycleGraph 4).cartesianSkeleton.Reachable 0 1 := by
  have hadj02 : (cycleGraph 4).cartesianSkeleton.Adj 0 2 := by
    refine ⟨by decide, ⟨1, by decide⟩, ?_, ?_⟩
    · rintro ⟨w, h1, h2⟩
      fin_cases w
      · have : (cycleGraph 4).commonNeighbors 0 2 ⊂ (cycleGraph 4).commonNeighbors 2 0 := h2
        rw [commonNeighbors_symm] at this
        exact this.ne rfl
      · obtain ⟨z, hz1, hz2⟩ := Set.exists_of_ssubset h1
        rw [mem_commonNeighbors] at hz1 hz2
        fin_cases z <;> revert hz1 hz2 <;> decide
      · exact h1.ne rfl
      · obtain ⟨z, hz1, hz2⟩ := Set.exists_of_ssubset h1
        rw [mem_commonNeighbors] at hz1 hz2
        fin_cases z <;> revert hz1 hz2 <;> decide
    · rintro ⟨w, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · fin_cases w
        · exact h1.ne rfl
        · have hm : (1 : Fin 4) ∈ (cycleGraph 4).neighborSet 0 := by decide
          exact absurd (h1.subset hm) (by decide)
        · have heq : (cycleGraph 4).neighborSet 0 = (cycleGraph 4).neighborSet 2 := by
            ext z; fin_cases z <;> decide
          exact h1.trans h2 |>.ne heq
        · have hm : (3 : Fin 4) ∈ (cycleGraph 4).neighborSet 0 := by decide
          exact absurd (h1.subset hm) (by decide)
      · fin_cases w
        · exact h2.ne rfl
        · have hm : (1 : Fin 4) ∈ (cycleGraph 4).neighborSet 2 := by decide
          exact absurd (h1.subset hm) (by decide)
        · exact h1.ne rfl
        · have hm : (3 : Fin 4) ∈ (cycleGraph 4).neighborSet 2 := by decide
          exact absurd (h1.subset hm) (by decide)
  have hc : (cycleGraph 4).Coloring Bool :=
    Coloring.mk (fun i ↦ decide (i.val % 2 = 0)) (by
      intro u v huv; fin_cases u <;> fin_cases v <;> revert huv <;> decide)
  have hno : ¬ (cycleGraph 4).cartesianSkeleton.Reachable 0 1 := fun ⟨r⟩ ↦ by
    have hcol : ∀ {x y : Fin 4}, (cycleGraph 4).cartesianSkeleton.Walk x y → hc x = hc y := by
      intro x y w
      induction w with
      | nil => rfl
      | @cons x' y' _ hxy _ ih =>
        obtain ⟨_, ⟨z, hz⟩, _⟩ := hxy
        rw [mem_commonNeighbors] at hz
        have h1 : hc x' ≠ hc z := hc.valid hz.1
        have h2 : hc y' ≠ hc z := hc.valid hz.2
        have hxy_eq : hc x' = hc y' := by
          cases hx' : hc x' <;> cases hy' : hc y' <;> cases hzz : hc z <;> simp_all
        exact hxy_eq.trans ih
    exact (hc.valid (by decide : (cycleGraph 4).Adj 0 1)) (hcol r)
  exact ⟨hadj02, hno⟩

/-- Sharpness witness for `cartesianSkeleton_tensorProd`: without `IsTwinFree`,
`C_4` and `K_3` are connected with no isolated vertices, yet
`((cycleGraph 4).tensorProd (completeGraph (Fin 3))).cartesianSkeleton ≠
  (cycleGraph 4).cartesianSkeleton □ (completeGraph (Fin 3)).cartesianSkeleton`
because `((0, 0), (2, 1))` is an edge of the left side and not of the right side. -/
theorem not_cartesianSkeleton_tensorProd_cycleGraph_four_completeGraph_fin_three :
    ((cycleGraph 4).tensorProd (completeGraph (Fin 3))).cartesianSkeleton ≠
      (cycleGraph 4).cartesianSkeleton □ (completeGraph (Fin 3)).cartesianSkeleton := by
  intro heq
  have hlhs : ((cycleGraph 4).tensorProd (completeGraph (Fin 3))).cartesianSkeleton.Adj
      ((0 : Fin 4), (0 : Fin 3)) ((2 : Fin 4), (1 : Fin 3)) := by
    refine ⟨by decide, ⟨((1 : Fin 4), (2 : Fin 3)), by decide⟩, ?_, ?_⟩
    · rintro ⟨⟨u, w⟩, h1, h2⟩
      obtain ⟨⟨a₁, a₂⟩, ha_in, ha_not⟩ := Set.exists_of_ssubset h1
      obtain ⟨⟨b₁, b₂⟩, hb_in, hb_not⟩ := Set.exists_of_ssubset h2
      have h12 : ((1 : Fin 4), (2 : Fin 3)) ∈
          ((cycleGraph 4).tensorProd (completeGraph (Fin 3))).commonNeighbors (0, 0) (u, w) :=
        h1.subset (by decide)
      rw [mem_commonNeighbors, tensorProd_adj, tensorProd_adj] at ha_in ha_not hb_in hb_not h12
      have hw2 : w ≠ 2 := h12.2.2
      have ha2 : a₂ = 1 := by
        have hc0 : (cycleGraph 4).Adj 0 a₁ := ha_in.1.1
        have hc2 : (cycleGraph 4).Adj 2 a₁ := by fin_cases a₁ <;> revert hc0 <;> decide
        have hk0 : (completeGraph (Fin 3)).Adj 0 a₂ := ha_in.1.2
        have hk1 : ¬ (completeGraph (Fin 3)).Adj 1 a₂ := fun hk1' ↦
          ha_not ⟨⟨hc0, hk0⟩, ⟨hc2, hk1'⟩⟩
        rw [top_adj, not_not] at hk1
        exact hk1.symm
      have hw1 : w ≠ 1 := ha2 ▸ ha_in.2.2
      have hb2 : b₂ = 0 := by
        have hc2 : (cycleGraph 4).Adj 2 b₁ := hb_in.1.1
        have hc0 : (cycleGraph 4).Adj 0 b₁ := by fin_cases b₁ <;> revert hc2 <;> decide
        have hk1 : (completeGraph (Fin 3)).Adj 1 b₂ := hb_in.1.2
        have hk0 : ¬ (completeGraph (Fin 3)).Adj 0 b₂ := fun hk0' ↦
          hb_not ⟨⟨hc0, hk0'⟩, ⟨hc2, hk1⟩⟩
        rw [top_adj, not_not] at hk0
        exact hk0.symm
      have hw0 : w ≠ 0 := hb2 ▸ hb_in.2.2
      fin_cases w <;> contradiction
    · rintro ⟨z, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hm : ((1 : Fin 4), (1 : Fin 3)) ∈
            ((cycleGraph 4).tensorProd (completeGraph (Fin 3))).neighborSet (2, 1) :=
          h2.subset (h1.subset (by decide))
        rw [mem_neighborSet, tensorProd_adj] at hm
        exact absurd hm (by decide)
      · have hm : ((1 : Fin 4), (0 : Fin 3)) ∈
            ((cycleGraph 4).tensorProd (completeGraph (Fin 3))).neighborSet (0, 0) :=
          h2.subset (h1.subset (by decide))
        rw [mem_neighborSet, tensorProd_adj] at hm
        exact absurd hm (by decide)
  have hrhs : ¬ ((cycleGraph 4).cartesianSkeleton □ (completeGraph (Fin 3)).cartesianSkeleton).Adj
      ((0 : Fin 4), (0 : Fin 3)) ((2 : Fin 4), (1 : Fin 3)) := by
    simp [boxProd_adj]
  exact hrhs (heq ▸ hlhs)

end Witness

end SimpleGraph
