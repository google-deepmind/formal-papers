module

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Geodesic Covers, Edge Geodesic Partitions, and Even Isometric Cycle Splitting

1. **Geodesic walk families and vertex geodesic covers**: `geodesicWalks`, `maximalGeodesicWalks`,
   `Iso.walkEquiv`, `IsGeodesicCoverOn`, `IsGeodesicCover`, `eGeodesicCoverNumOn`,
   `geodesicCoverNumOn`, `eGeodesicCoverNum`, `geodesicCoverNum`, attainment, bounds, isomorphism
   invariance, and cover transfer (`eGeodesicCoverNumOn_le_of_map`, `geodesicCoverNumOn_le_of_map`).
2. **Monotonicity and maximal-geodesic reduction**: `eGeodesicCoverNumOn_mono_left`,
   `geodesicCoverNumOn_mono_left`, `eGeodesicCoverNumOn_anti_right`,
   `geodesicCoverNumOn_anti_right`, `eGeodesicCoverNum_eq_maximalGeodesicWalks`, and
   `geodesicCoverNum_eq_maximalGeodesicWalks`.
3. **Edge geodesic covers and partitions**: `IsEdgeGeodesicCover`, `IsEdgeGeodesicPartition`,
   `eEdgeGeodesicCoverNum`, `edgeGeodesicCoverNum`, `eEdgeGeodesicPartitionNum`,
   `edgeGeodesicPartitionNum`, `edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum`,
   `edgeGeodesicPartitionNum_le_card_edgeFinset`, isomorphism invariance, and
   `sum_length_eq_card_edgeFinset_of_isEdgeGeodesicPartition`.
4. **Isometric cycles and even cycle splitting**: `Walk.IsIsometricCycle`, half-cycle geodesic
   splitting via `Walk.take`/`Walk.drop`, and cycle-partition upper bounds.
5. **Balanced complete bipartite graphs**: `ceil_two_thirds_mul_eq`,
   `length_eq_two_of_isMaximalGeodesic_completeBipartiteGraph`,
   `completeBipartiteGraph_isMaximalGeodesic_length_eq_two`,
   `geodesicCoverNum_completeBipartiteGraph_fin`, and `geodesicCoverNum_completeBipartiteGraph`.
6. **Non-vacuity `[Nontrivial]` witnesses** on `starGraph (0 : Fin 3)` and
   `completeBipartiteGraph (Fin 2) (Fin 2)`.

## Main declarations

* `geodesicWalks`, `maximalGeodesicWalks`, `maximalGeodesicWalks_subset_geodesicWalks`,
  `Iso.walkEquiv`, `IsGeodesicCoverOn`, `IsGeodesicCover`, `Iso.isGeodesicCoverOn_iff`,
  `Iso.isGeodesicCover_iff`, `eGeodesicCoverNumOn`, `geodesicCoverNumOn`, `eGeodesicCoverNum`,
  `geodesicCoverNum`, `eGeodesicCoverNumOn_ne_top_iff`, `coe_geodesicCoverNumOn`,
  `exists_finset_card_eq_geodesicCoverNumOn`, `geodesicCoverNumOn_le_of_isGeodesicCoverOn`,
  `le_geodesicCoverNumOn`, `eGeodesicCoverNum_ne_top_of_finite`, `coe_geodesicCoverNum`,
  `exists_finset_card_eq_geodesicCoverNum`, `geodesicCoverNum_le_of_isGeodesicCover`,
  `geodesicCoverNum_le_card`, `one_le_geodesicCoverNum`, `Iso.eGeodesicCoverNum_eq`,
  `Iso.geodesicCoverNum_eq`, `eGeodesicCoverNumOn_le_of_map`, `geodesicCoverNumOn_le_of_map`,
  `eGeodesicCoverNumOn_mono_left`, `geodesicCoverNumOn_mono_left`,
  `eGeodesicCoverNumOn_anti_right`, `geodesicCoverNumOn_anti_right`,
  `eGeodesicCoverNum_eq_maximalGeodesicWalks`, `geodesicCoverNum_eq_maximalGeodesicWalks`.
* `IsEdgeGeodesicCover`, `IsEdgeGeodesicPartition`, `eEdgeGeodesicCoverNum`,
  `edgeGeodesicCoverNum`, `eEdgeGeodesicPartitionNum`, `edgeGeodesicPartitionNum`,
  `eEdgeGeodesicCoverNum_ne_top_of_finite`, `eEdgeGeodesicPartitionNum_ne_top_of_finite`,
  `edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum`, `edgeGeodesicPartitionNum_le_card_edgeFinset`,
  `Iso.edgeGeodesicCoverNum_eq`, `Iso.edgeGeodesicPartitionNum_eq`,
  `sum_length_eq_card_edgeFinset_of_isEdgeGeodesicPartition`, `Walk.IsIsometricCycle`,
  `Iso.isIsometricCycle_iff`, `Walk.IsIsometricCycle.isGeodesic_take`,
  `Walk.IsIsometricCycle.isGeodesic_drop`, `Walk.IsIsometricCycle.disjoint_edges_take_drop`,
  `eEdgeGeodesicPartitionNum_le_two_mul_of_cycle_partition`,
  `edgeGeodesicPartitionNum_le_two_mul_of_cycle_partition`,
  `edgeGeodesicPartitionNum_le_two_mul_of_finset_cycle_partition`.
* `ceil_two_thirds_mul_eq`, `length_eq_two_of_isMaximalGeodesic_completeBipartiteGraph`,
  `completeBipartiteGraph_isMaximalGeodesic_length_eq_two`,
  `geodesicCoverNum_completeBipartiteGraph_fin`, `geodesicCoverNum_completeBipartiteGraph`,
  `isGeodesicCover_starGraph_fin_three_witness`, `not_isGeodesicCover_starGraph_fin_three_edge`,
  `isEdgeGeodesicCover_starGraph_fin_three_witness`,
  `not_isEdgeGeodesicCover_starGraph_fin_three_edge`,
  `isEdgeGeodesicPartition_starGraph_fin_three_witness`,
  `not_isEdgeGeodesicPartition_starGraph_fin_three_overlap`,
  `isGeodesicCover_completeBipartiteGraph_two_witness`,
  `not_isGeodesicCover_completeBipartiteGraph_two_singleton`,
  `isEdgeGeodesicPartition_completeBipartiteGraph_two_witness`,
  `not_isEdgeGeodesicCover_completeBipartiteGraph_two_singleton`,
  `not_isEdgeGeodesicPartition_completeBipartiteGraph_two_overlap`.

## References

* Paul Manuel, Sandi Klavzar, R. Prabha, Andrew Arokiaraj, *The geodesic cover problem for
  butterfly networks*, arXiv:2210.12675 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Geodesic Walk Families, Vertex Geodesic Covers, and Cover Numbers -/

section GeodesicCoverCore
variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

private lemma sInf_finset_card_ne_top_iff {α : Type*} (P : Set α → Prop) :
    sInf {k : ℕ∞ | ∃ 𝒞 : Finset α, (𝒞.card : ℕ∞) = k ∧ P (𝒞 : Set _)} ≠ ⊤ ↔
      ∃ 𝒞 : Finset α, P (𝒞 : Set _) := by
  refine ⟨fun hne ↦ ?_, fun ⟨𝒞, h𝒞⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top 𝒞.card) (sInf_le ⟨𝒞, rfl, h𝒞⟩)⟩
  have hne_set : {k : ℕ∞ | ∃ 𝒞 : Finset α, (𝒞.card : ℕ∞) = k ∧ P (𝒞 : Set _)}.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hne (by rw [hempty, sInf_empty])
  obtain ⟨𝒞, -, h𝒞⟩ := csInf_mem hne_set; exact ⟨𝒞, h𝒞⟩

private lemma exists_finset_card_eq_toNat_sInf {α : Type*} (P : Set α → Prop)
    (h : sInf {k : ℕ∞ | ∃ 𝒞 : Finset α, (𝒞.card : ℕ∞) = k ∧ P (𝒞 : Set _)} ≠ ⊤) :
    ∃ 𝒞 : Finset α, 𝒞.card =
      (sInf {k : ℕ∞ | ∃ 𝒞 : Finset α, (𝒞.card : ℕ∞) = k ∧ P (𝒞 : Set _)}).toNat ∧
      P (𝒞 : Set _) := by
  obtain ⟨𝒞₀, h𝒞₀⟩ := (sInf_finset_card_ne_top_iff P).mp h
  obtain ⟨𝒞, hcard, h𝒞⟩ := csInf_mem
    (s := {k : ℕ∞ | ∃ 𝒞 : Finset α, (𝒞.card : ℕ∞) = k ∧ P (𝒞 : Set _)})
    ⟨(𝒞₀.card : ℕ∞), 𝒞₀, rfl, h𝒞₀⟩
  exact ⟨𝒞, Nat.cast_injective (hcard.trans (ENat.natCast_toNat h).symm), h𝒞⟩

private lemma sInf_finset_card_eq_of_equiv {α β : Type*} (e : α ≃ β)
    (P : Set α → Prop) (Q : Set β → Prop) (hPQ : ∀ S : Set α, Q (e '' S) ↔ P S) :
    sInf {k : ℕ∞ | ∃ 𝒞 : Finset α, (𝒞.card : ℕ∞) = k ∧ P (𝒞 : Set _)} =
      sInf {k : ℕ∞ | ∃ 𝒟 : Finset β, (𝒟.card : ℕ∞) = k ∧ Q (𝒟 : Set _)} := by
  classical
  congr 1; ext k; constructor
  · rintro ⟨𝒞, rfl, h𝒞⟩; refine ⟨𝒞.map e.toEmbedding, by simp, ?_⟩
    have himg : ((𝒞.map e.toEmbedding : Finset β) : Set β) = e '' (𝒞 : Set α) := by ext; simp
    exact himg ▸ (hPQ _).mpr h𝒞
  · rintro ⟨𝒟, rfl, h𝒟⟩; refine ⟨𝒟.map e.symm.toEmbedding, by simp, ?_⟩
    have himg : e '' ((𝒟.map e.symm.toEmbedding : Finset α) : Set α) = (𝒟 : Set β) := by
      ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨y', hy', hxy⟩, hyx⟩ ↦ by rw [← hyx, ← hxy, e.apply_symm_apply]; exact hy',
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    exact (hPQ _).mp (himg ▸ h𝒟)

/-- The set of all geodesic walks of `G`, packaged in `Σ u v : V, G.Walk u v`. -/
def geodesicWalks (G : SimpleGraph V) : Set (Σ u v : V, G.Walk u v) := {p | p.2.2.IsGeodesic}
theorem geodesicWalks_def (G : SimpleGraph V) :
    G.geodesicWalks = {p : Σ u v : V, G.Walk u v | p.2.2.IsGeodesic} := rfl
@[simp, grind =] theorem mem_geodesicWalks_iff {p : Σ u v : V, G.Walk u v} :
    p ∈ G.geodesicWalks ↔ p.2.2.IsGeodesic := Iff.rfl
/-- The set of all maximal geodesic walks of `G`, packaged in `Σ u v : V, G.Walk u v`. -/
def maximalGeodesicWalks (G : SimpleGraph V) : Set (Σ u v : V, G.Walk u v) :=
  {p | p.2.2.IsMaximalGeodesic}
theorem maximalGeodesicWalks_def (G : SimpleGraph V) :
    G.maximalGeodesicWalks = {p : Σ u v : V, G.Walk u v | p.2.2.IsMaximalGeodesic} := rfl
@[simp, grind =] theorem mem_maximalGeodesicWalks_iff {p : Σ u v : V, G.Walk u v} :
    p ∈ G.maximalGeodesicWalks ↔ p.2.2.IsMaximalGeodesic := Iff.rfl
/-- Every maximal geodesic walk is a geodesic walk. -/
theorem maximalGeodesicWalks_subset_geodesicWalks (G : SimpleGraph V) :
    G.maximalGeodesicWalks ⊆ G.geodesicWalks := fun _ hp ↦ hp.isGeodesic

private lemma sigma_walk_copy_eq {u v u' v' : V} (hu : u = u') (hv : v = v')
    (p : G.Walk u v) : (⟨u', v', p.copy hu hv⟩ : Σ x y : V, G.Walk x y) = ⟨u, v, p⟩ := by
  subst hu; subst hv; rfl

/-- The equivalence on packaged walks `(Σ u v : V, G.Walk u v) ≃ (Σ x y : W, H.Walk x y)`
induced by a graph isomorphism `e : G ≃g H`. -/
def Iso.walkEquiv (e : G ≃g H) : (Σ u v : V, G.Walk u v) ≃ (Σ x y : W, H.Walk x y) where
  toFun p := ⟨e p.1, e p.2.1, p.2.2.map e.toHom⟩
  invFun q := ⟨e.symm q.1, e.symm q.2.1, q.2.2.map e.symm.toHom⟩
  left_inv p := by
    have hcomp : e.symm.toHom.comp e.toHom = Hom.id := by ext x; exact e.symm_apply_apply x
    dsimp only; rw [show (p.2.2.map e.toHom).map e.symm.toHom =
        p.2.2.copy (e.symm_apply_apply p.1).symm (e.symm_apply_apply p.2.1).symm by
      rw [Walk.map_map, Walk.map_eq_of_eq (p := p.2.2) Hom.id hcomp, Walk.map_id]; rfl]
    exact sigma_walk_copy_eq _ _ p.2.2
  right_inv q := by
    have hcomp : e.toHom.comp e.symm.toHom = Hom.id := by ext x; exact e.apply_symm_apply x
    dsimp only; rw [show (q.2.2.map e.symm.toHom).map e.toHom =
        q.2.2.copy (e.apply_symm_apply q.1).symm (e.apply_symm_apply q.2.1).symm by
      rw [Walk.map_map, Walk.map_eq_of_eq (p := q.2.2) Hom.id hcomp, Walk.map_id]; rfl]
    exact sigma_walk_copy_eq _ _ q.2.2

theorem Iso.walkEquiv_def (e : G ≃g H) : e.walkEquiv =
    ⟨fun p ↦ ⟨e p.1, e p.2.1, p.2.2.map e.toHom⟩,
     fun q ↦ ⟨e.symm q.1, e.symm q.2.1, q.2.2.map e.symm.toHom⟩,
     e.walkEquiv.left_inv, e.walkEquiv.right_inv⟩ := rfl
@[simp, grind =] theorem Iso.walkEquiv_apply (e : G ≃g H) (p : Σ u v : V, G.Walk u v) :
    e.walkEquiv p = ⟨e p.1, e p.2.1, p.2.2.map e.toHom⟩ := rfl
@[simp] theorem Iso.walkEquiv_symm (e : G ≃g H) : e.walkEquiv.symm = e.symm.walkEquiv := rfl
@[simp] theorem Iso.walkEquiv_refl (G : SimpleGraph V) :
    (Iso.refl : G ≃g G).walkEquiv = Equiv.refl _ := by
  refine Equiv.ext fun ⟨u, v, p⟩ ↦ ?_
  have hp : ∀ {a b : V} (q : G.Walk a b), q.map (Iso.refl : G ≃g G).toHom = q := fun q ↦ by
    induction q with | nil => rfl | cons _ _ ih => rw [Walk.map_cons, ih]; rfl
  change (⟨u, v, p.map (Iso.refl : G ≃g G).toHom⟩ : Σ x y : V, G.Walk x y) = ⟨u, v, p⟩
  rw [hp p]
theorem Iso.walkEquiv_trans (e : G ≃g H) (f : H ≃g K) :
    Iso.walkEquiv (e.trans f) = e.walkEquiv.trans f.walkEquiv :=
  Equiv.ext fun ⟨_, _, p⟩ ↦ by simp [Iso.walkEquiv_apply, Walk.map_map]; rfl
theorem Iso.isGeodesic_walkEquiv_iff (e : G ≃g H) (p : Σ u v : V, G.Walk u v) :
    (e.walkEquiv p).2.2.IsGeodesic ↔ p.2.2.IsGeodesic := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso e⟩
  have h' : (e.walkEquiv.symm (e.walkEquiv p)).2.2.IsGeodesic := by
    rw [Iso.walkEquiv_symm]; exact h.map_iso e.symm
  rwa [e.walkEquiv.symm_apply_apply] at h'
theorem Iso.isMaximalGeodesic_walkEquiv_iff (e : G ≃g H) (p : Σ u v : V, G.Walk u v) :
    (e.walkEquiv p).2.2.IsMaximalGeodesic ↔ p.2.2.IsMaximalGeodesic := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso e⟩
  have h' : (e.walkEquiv.symm (e.walkEquiv p)).2.2.IsMaximalGeodesic := by
    rw [Iso.walkEquiv_symm]; exact h.map_iso e.symm
  rwa [e.walkEquiv.symm_apply_apply] at h'
theorem Iso.image_geodesicWalks (e : G ≃g H) :
    e.walkEquiv '' G.geodesicWalks = H.geodesicWalks := by
  ext q; refine ⟨fun ⟨p, hp, hq⟩ ↦ hq ▸ (e.isGeodesic_walkEquiv_iff p).mpr hp, fun hq ↦
    ⟨e.walkEquiv.symm q,
      by rw [Iso.walkEquiv_symm]; exact (e.symm.isGeodesic_walkEquiv_iff q).mpr hq,
      e.walkEquiv.apply_symm_apply q⟩⟩
theorem Iso.image_maximalGeodesicWalks (e : G ≃g H) :
    e.walkEquiv '' G.maximalGeodesicWalks = H.maximalGeodesicWalks := by
  ext q; refine ⟨fun ⟨p, hp, hq⟩ ↦ hq ▸ (e.isMaximalGeodesic_walkEquiv_iff p).mpr hp, fun hq ↦
    ⟨e.walkEquiv.symm q,
      by rw [Iso.walkEquiv_symm]; exact (e.symm.isMaximalGeodesic_walkEquiv_iff q).mpr hq,
      e.walkEquiv.apply_symm_apply q⟩⟩

/-- A family `𝒞` of walks in `G` is a **restricted geodesic cover** of `S` by walks from `Y`
if every `p ∈ 𝒞` lies in `Y` and is a geodesic, and every `v ∈ S` lies in `p.2.2.support`
for some `p ∈ 𝒞`. -/
def IsGeodesicCoverOn (G : SimpleGraph V) (Y : Set (Σ u v : V, G.Walk u v)) (S : Set V)
    (𝒞 : Set (Σ u v : V, G.Walk u v)) : Prop :=
  (∀ p ∈ 𝒞, p ∈ Y ∧ p.2.2.IsGeodesic) ∧ ∀ v ∈ S, ∃ p ∈ 𝒞, v ∈ p.2.2.support
theorem isGeodesicCoverOn_def (G : SimpleGraph V) (Y : Set (Σ u v : V, G.Walk u v)) (S : Set V)
    (𝒞 : Set (Σ u v : V, G.Walk u v)) : G.IsGeodesicCoverOn Y S 𝒞 =
      ((∀ p ∈ 𝒞, p ∈ Y ∧ p.2.2.IsGeodesic) ∧ ∀ v ∈ S, ∃ p ∈ 𝒞, v ∈ p.2.2.support) := rfl
@[simp, grind =] theorem isGeodesicCoverOn_iff (G : SimpleGraph V)
    (Y : Set (Σ u v : V, G.Walk u v)) (S : Set V) (𝒞 : Set (Σ u v : V, G.Walk u v)) :
    G.IsGeodesicCoverOn Y S 𝒞 ↔
      (∀ p ∈ 𝒞, p ∈ Y ∧ p.2.2.IsGeodesic) ∧ ∀ v ∈ S, ∃ p ∈ 𝒞, v ∈ p.2.2.support := Iff.rfl
/-- Enlarging `Y` preserves `IsGeodesicCoverOn`. -/
theorem IsGeodesicCoverOn.mono_walks {Y₁ Y₂ : Set (Σ u v : V, G.Walk u v)} {S : Set V}
    {𝒞 : Set (Σ u v : V, G.Walk u v)} (hY : Y₁ ⊆ Y₂) (h𝒞 : G.IsGeodesicCoverOn Y₁ S 𝒞) :
    G.IsGeodesicCoverOn Y₂ S 𝒞 := ⟨fun p hp ↦ ⟨hY (h𝒞.1 p hp).1, (h𝒞.1 p hp).2⟩, h𝒞.2⟩
/-- Shrinking `S` preserves `IsGeodesicCoverOn`. -/
theorem IsGeodesicCoverOn.anti_target {Y : Set (Σ u v : V, G.Walk u v)} {S₁ S₂ : Set V}
    {𝒞 : Set (Σ u v : V, G.Walk u v)} (hS : S₁ ⊆ S₂) (h𝒞 : G.IsGeodesicCoverOn Y S₂ 𝒞) :
    G.IsGeodesicCoverOn Y S₁ 𝒞 := ⟨h𝒞.1, fun v hv ↦ h𝒞.2 v (hS hv)⟩
/-- Graph isomorphisms preserve and reflect `IsGeodesicCoverOn`. -/
theorem Iso.isGeodesicCoverOn_iff (e : G ≃g H) {Y : Set (Σ u v : V, G.Walk u v)} {S : Set V}
    {𝒞 : Set (Σ u v : V, G.Walk u v)} :
    H.IsGeodesicCoverOn (e.walkEquiv '' Y) (e '' S) (e.walkEquiv '' 𝒞) ↔
      G.IsGeodesicCoverOn Y S 𝒞 := by
  refine ⟨fun ⟨hmem, hcov⟩ ↦ ⟨?_, ?_⟩, fun ⟨hmem, hcov⟩ ↦ ⟨?_, ?_⟩⟩
  · intro p hp; obtain ⟨⟨p', hp'Y, hp'eq⟩, hgeo⟩ := hmem (e.walkEquiv p) ⟨p, hp, rfl⟩
    exact ⟨e.walkEquiv.injective hp'eq ▸ hp'Y, (e.isGeodesic_walkEquiv_iff p).mp hgeo⟩
  · intro v hv; obtain ⟨q, ⟨p, hp𝒞, rfl⟩, hvq⟩ := hcov (e v) ⟨v, hv, rfl⟩
    rw [Iso.walkEquiv_apply, Walk.support_map, List.mem_map] at hvq
    obtain ⟨w, hwp, hweq⟩ := hvq; exact ⟨p, hp𝒞, e.injective hweq ▸ hwp⟩
  · rintro q ⟨p, hp𝒞, rfl⟩
    exact ⟨⟨p, (hmem p hp𝒞).1, rfl⟩, (e.isGeodesic_walkEquiv_iff p).mpr (hmem p hp𝒞).2⟩
  · rintro w ⟨v, hv, rfl⟩; obtain ⟨p, hp𝒞, hvp⟩ := hcov v hv
    exact ⟨e.walkEquiv p, ⟨p, hp𝒞, rfl⟩, by
      rw [Iso.walkEquiv_apply, Walk.support_map, List.mem_map]; exact ⟨v, hvp, rfl⟩⟩

/-- A family `𝒞` of walks in `G` is a **(vertex) geodesic cover** of `G` if every walk in `𝒞`
is a geodesic and every vertex of `G` belongs to the support of some walk in `𝒞`. -/
def IsGeodesicCover (G : SimpleGraph V) (𝒞 : Set (Σ u v : V, G.Walk u v)) : Prop :=
  G.IsGeodesicCoverOn G.geodesicWalks Set.univ 𝒞
theorem isGeodesicCover_def (G : SimpleGraph V) (𝒞 : Set (Σ u v : V, G.Walk u v)) :
    G.IsGeodesicCover 𝒞 = G.IsGeodesicCoverOn G.geodesicWalks Set.univ 𝒞 := rfl
@[simp, grind =] theorem isGeodesicCover_iff (G : SimpleGraph V)
    (𝒞 : Set (Σ u v : V, G.Walk u v)) : G.IsGeodesicCover 𝒞 ↔
      (∀ p ∈ 𝒞, p.2.2.IsGeodesic) ∧ ∀ v : V, ∃ p ∈ 𝒞, v ∈ p.2.2.support := by simp [IsGeodesicCover]
/-- Every restricted geodesic cover of `Set.univ` is a geodesic cover. -/
theorem IsGeodesicCoverOn.isGeodesicCover {Y : Set (Σ u v : V, G.Walk u v)}
    {𝒞 : Set (Σ u v : V, G.Walk u v)} (h𝒞 : G.IsGeodesicCoverOn Y Set.univ 𝒞) :
    G.IsGeodesicCover 𝒞 :=
  (isGeodesicCover_iff G 𝒞).mpr ⟨fun p hp ↦ (h𝒞.1 p hp).2, fun v ↦ h𝒞.2 v (Set.mem_univ v)⟩
/-- Graph isomorphisms preserve and reflect `IsGeodesicCover`. -/
theorem Iso.isGeodesicCover_iff (e : G ≃g H) {𝒞 : Set (Σ u v : V, G.Walk u v)} :
    H.IsGeodesicCover (e.walkEquiv '' 𝒞) ↔ G.IsGeodesicCover 𝒞 := by
  have himg := e.isGeodesicCoverOn_iff (Y := G.geodesicWalks) (S := Set.univ) (𝒞 := 𝒞)
  rwa [e.image_geodesicWalks, Set.image_univ_of_surjective e.surjective] at himg

/-- The **extended restricted geodesic cover number** of `(Y, S)` in `G`, valued in `ℕ∞`. -/
noncomputable def eGeodesicCoverNumOn (G : SimpleGraph V) (Y : Set (Σ u v : V, G.Walk u v))
    (S : Set V) : ℕ∞ := sInf {k : ℕ∞ | ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v),
  (𝒞.card : ℕ∞) = k ∧ G.IsGeodesicCoverOn Y S (𝒞 : Set _)}
theorem eGeodesicCoverNumOn_def (G : SimpleGraph V) (Y : Set (Σ u v : V, G.Walk u v)) (S : Set V) :
    G.eGeodesicCoverNumOn Y S = sInf {k : ℕ∞ | ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v),
      (𝒞.card : ℕ∞) = k ∧ G.IsGeodesicCoverOn Y S (𝒞 : Set _)} := rfl
/-- The **finite restricted geodesic cover number** of `(Y, S)` in `G` (totalized to `0` at `⊤`). -/
noncomputable def geodesicCoverNumOn (G : SimpleGraph V) (Y : Set (Σ u v : V, G.Walk u v))
    (S : Set V) : ℕ := (G.eGeodesicCoverNumOn Y S).toNat
theorem geodesicCoverNumOn_def (G : SimpleGraph V) (Y : Set (Σ u v : V, G.Walk u v)) (S : Set V) :
    G.geodesicCoverNumOn Y S = (G.eGeodesicCoverNumOn Y S).toNat := rfl
/-- The **extended geodesic cover number** of `G`, valued in `ℕ∞`. -/
noncomputable def eGeodesicCoverNum (G : SimpleGraph V) : ℕ∞ :=
  G.eGeodesicCoverNumOn G.geodesicWalks Set.univ
theorem eGeodesicCoverNum_def (G : SimpleGraph V) :
    G.eGeodesicCoverNum = G.eGeodesicCoverNumOn G.geodesicWalks Set.univ := rfl
/-- The **geodesic cover number** of `G`, defined as `(G.eGeodesicCoverNum).toNat`. -/
noncomputable def geodesicCoverNum (G : SimpleGraph V) : ℕ :=
  G.geodesicCoverNumOn G.geodesicWalks Set.univ
theorem geodesicCoverNum_def (G : SimpleGraph V) :
    G.geodesicCoverNum = G.geodesicCoverNumOn G.geodesicWalks Set.univ := rfl

/-- `G.eGeodesicCoverNumOn Y S ≠ ⊤` iff some finite `Y`-geodesic cover of `S` exists. -/
theorem eGeodesicCoverNumOn_ne_top_iff (G : SimpleGraph V) (Y : Set (Σ u v : V, G.Walk u v))
    (S : Set V) : G.eGeodesicCoverNumOn Y S ≠ ⊤ ↔
      ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v), G.IsGeodesicCoverOn Y S (𝒞 : Set _) :=
  sInf_finset_card_ne_top_iff _
/-- Casting `G.geodesicCoverNumOn Y S` to `ℕ∞` recovers `G.eGeodesicCoverNumOn Y S` when finite. -/
theorem coe_geodesicCoverNumOn {Y : Set (Σ u v : V, G.Walk u v)} {S : Set V}
    (h : G.eGeodesicCoverNumOn Y S ≠ ⊤) :
    (G.geodesicCoverNumOn Y S : ℕ∞) = G.eGeodesicCoverNumOn Y S := ENat.natCast_toNat h
/-- Whenever `G.eGeodesicCoverNumOn Y S ≠ ⊤`, a finite cover attains `G.geodesicCoverNumOn Y S`. -/
theorem exists_finset_card_eq_geodesicCoverNumOn {Y : Set (Σ u v : V, G.Walk u v)} {S : Set V}
    (h : G.eGeodesicCoverNumOn Y S ≠ ⊤) : ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v),
      𝒞.card = G.geodesicCoverNumOn Y S ∧ G.IsGeodesicCoverOn Y S (𝒞 : Set _) :=
  exists_finset_card_eq_toNat_sInf _ h
/-- Any finite restricted geodesic cover `𝒞` satisfies `G.eGeodesicCoverNumOn Y S ≤ 𝒞.card`. -/
theorem eGeodesicCoverNumOn_le_of_isGeodesicCoverOn {Y : Set (Σ u v : V, G.Walk u v)} {S : Set V}
    {𝒞 : Finset (Σ u v : V, G.Walk u v)} (h𝒞 : G.IsGeodesicCoverOn Y S (𝒞 : Set _)) :
    G.eGeodesicCoverNumOn Y S ≤ 𝒞.card := sInf_le ⟨𝒞, rfl, h𝒞⟩
/-- Any finite restricted geodesic cover `𝒞` satisfies `G.geodesicCoverNumOn Y S ≤ 𝒞.card`. -/
theorem geodesicCoverNumOn_le_of_isGeodesicCoverOn {Y : Set (Σ u v : V, G.Walk u v)} {S : Set V}
    {𝒞 : Finset (Σ u v : V, G.Walk u v)} (h𝒞 : G.IsGeodesicCoverOn Y S (𝒞 : Set _)) :
    G.geodesicCoverNumOn Y S ≤ 𝒞.card :=
  ENat.toNat_le_of_le_natCast (eGeodesicCoverNumOn_le_of_isGeodesicCoverOn h𝒞)
/-- Lower bound for `G.eGeodesicCoverNumOn Y S` from a uniform lower bound on finite covers. -/
theorem le_eGeodesicCoverNumOn {Y : Set (Σ u v : V, G.Walk u v)} {S : Set V} {k : ℕ∞}
    (hk : ∀ 𝒞 : Finset (Σ u v : V, G.Walk u v),
      G.IsGeodesicCoverOn Y S (𝒞 : Set _) → k ≤ 𝒞.card) : k ≤ G.eGeodesicCoverNumOn Y S :=
  le_sInf fun _ ⟨_, hcard, h𝒞⟩ ↦ hcard ▸ hk _ h𝒞
/-- Lower bound for `G.geodesicCoverNumOn Y S` when `G.eGeodesicCoverNumOn Y S ≠ ⊤`. -/
theorem le_geodesicCoverNumOn {Y : Set (Σ u v : V, G.Walk u v)} {S : Set V} {k : ℕ}
    (hne : G.eGeodesicCoverNumOn Y S ≠ ⊤) (hk : ∀ 𝒞 : Finset (Σ u v : V, G.Walk u v),
      G.IsGeodesicCoverOn Y S (𝒞 : Set _) → k ≤ 𝒞.card) : k ≤ G.geodesicCoverNumOn Y S := by
  obtain ⟨𝒞, hcard, h𝒞⟩ := exists_finset_card_eq_geodesicCoverNumOn hne; exact hcard ▸ hk 𝒞 h𝒞
/-- `G.eGeodesicCoverNum ≠ ⊤` iff some finite geodesic cover of `G` exists. -/
theorem eGeodesicCoverNum_ne_top_iff (G : SimpleGraph V) : G.eGeodesicCoverNum ≠ ⊤ ↔
    ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v), G.IsGeodesicCover (𝒞 : Set _) :=
  eGeodesicCoverNumOn_ne_top_iff G G.geodesicWalks Set.univ

private noncomputable def nilCoverFinset (G : SimpleGraph V) [Fintype V] :
    Finset (Σ u v : V, G.Walk u v) := by
  classical exact Finset.univ.image fun v : V ↦ (⟨v, v, Walk.nil⟩ : Σ u w : V, G.Walk u w)

private lemma isGeodesicCover_nilCoverFinset (G : SimpleGraph V) [Fintype V] :
    G.IsGeodesicCover (nilCoverFinset G : Set _) := by
  classical
  refine (isGeodesicCover_iff G _).mpr ⟨fun p hp ↦ ?_, fun v ↦ ?_⟩
  · rw [Finset.mem_coe, nilCoverFinset, Finset.mem_image] at hp
    obtain ⟨v, -, rfl⟩ := hp; exact Walk.isGeodesic_nil
  · exact ⟨⟨v, v, Walk.nil⟩, Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨v, Finset.mem_univ v, rfl⟩), Walk.start_mem_support _⟩

/-- Every finite simple graph has finite extended geodesic cover number. -/
theorem eGeodesicCoverNum_ne_top_of_finite (G : SimpleGraph V) [Finite V] :
    G.eGeodesicCoverNum ≠ ⊤ := by
  let _ := Fintype.ofFinite V
  exact (G.eGeodesicCoverNum_ne_top_iff).mpr ⟨nilCoverFinset G, isGeodesicCover_nilCoverFinset G⟩
/-- On a finite graph, casting `G.geodesicCoverNum` to `ℕ∞` recovers `G.eGeodesicCoverNum`. -/
theorem coe_geodesicCoverNum (G : SimpleGraph V) [Finite V] :
    (G.geodesicCoverNum : ℕ∞) = G.eGeodesicCoverNum :=
  coe_geodesicCoverNumOn G.eGeodesicCoverNum_ne_top_of_finite
/-- Every finite graph admits a finite geodesic cover of cardinality `G.geodesicCoverNum`. -/
theorem exists_finset_card_eq_geodesicCoverNum (G : SimpleGraph V) [Finite V] :
    ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v),
      𝒞.card = G.geodesicCoverNum ∧ G.IsGeodesicCover (𝒞 : Set _) :=
  exists_finset_card_eq_geodesicCoverNumOn G.eGeodesicCoverNum_ne_top_of_finite
/-- Any finite geodesic cover `𝒞` satisfies `G.geodesicCoverNum ≤ 𝒞.card`. -/
theorem geodesicCoverNum_le_of_isGeodesicCover {𝒞 : Finset (Σ u v : V, G.Walk u v)}
    (h𝒞 : G.IsGeodesicCover (𝒞 : Set _)) : G.geodesicCoverNum ≤ 𝒞.card :=
  geodesicCoverNumOn_le_of_isGeodesicCoverOn h𝒞
/-- Lower bound for `G.geodesicCoverNum` on a finite graph. -/
theorem le_geodesicCoverNum [Finite V] {k : ℕ} (hk : ∀ 𝒞 : Finset (Σ u v : V, G.Walk u v),
    G.IsGeodesicCover (𝒞 : Set _) → k ≤ 𝒞.card) : k ≤ G.geodesicCoverNum :=
  le_geodesicCoverNumOn G.eGeodesicCoverNum_ne_top_of_finite hk
/-- The geodesic cover number of a finite graph is at most the number of vertices. -/
theorem geodesicCoverNum_le_card (G : SimpleGraph V) [Fintype V] :
    G.geodesicCoverNum ≤ Fintype.card V := by
  classical
  exact (geodesicCoverNum_le_of_isGeodesicCover (isGeodesicCover_nilCoverFinset G)).trans
    (Finset.card_image_le.trans_eq Finset.card_univ)
/-- Every nonempty simple graph has extended geodesic cover number at least `1`. -/
theorem one_le_eGeodesicCoverNum (G : SimpleGraph V) [Nonempty V] : 1 ≤ G.eGeodesicCoverNum := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; refine le_eGeodesicCoverNumOn fun 𝒞 h𝒞 ↦ ?_
  obtain ⟨p, hp, -⟩ := (isGeodesicCover_iff G _).mp h𝒞 |>.2 v₀
  exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
/-- Every finite nonempty simple graph has geodesic cover number at least `1`. -/
theorem one_le_geodesicCoverNum (G : SimpleGraph V) [Finite V] [Nonempty V] :
    1 ≤ G.geodesicCoverNum := by
  rw [← ENat.natCast_le_natCast, Nat.cast_one, G.coe_geodesicCoverNum]
  exact G.one_le_eGeodesicCoverNum

/-- **General extended cover-transfer inequality**: a map `f` taking `Y₁`-geodesics in `G` to
`Y₂`-geodesics in `H` preserving vertex coverage gives
`H.eGeodesicCoverNumOn Y₂ S₂ ≤ G.eGeodesicCoverNumOn Y₁ S₁`. -/
theorem eGeodesicCoverNumOn_le_of_map {Y₁ : Set (Σ u v : V, G.Walk u v)} {S₁ : Set V}
    {Y₂ : Set (Σ x y : W, H.Walk x y)} {S₂ : Set W}
    (f : (Σ u v : V, G.Walk u v) → (Σ x y : W, H.Walk x y))
    (hfY : ∀ p ∈ Y₁, p.2.2.IsGeodesic → f p ∈ Y₂ ∧ (f p).2.2.IsGeodesic)
    (hfS : ∀ v ∈ S₂, ∃ u ∈ S₁,
      ∀ p ∈ Y₁, p.2.2.IsGeodesic → u ∈ p.2.2.support → v ∈ (f p).2.2.support) :
    H.eGeodesicCoverNumOn Y₂ S₂ ≤ G.eGeodesicCoverNumOn Y₁ S₁ := by
  classical
  refine le_sInf ?_; rintro k ⟨𝒞, rfl, h𝒞⟩
  have hcov : H.IsGeodesicCoverOn Y₂ S₂ ((𝒞.image f : Finset _) : Set _) := by
    refine (isGeodesicCoverOn_iff H Y₂ S₂ _).mpr ⟨?_, ?_⟩
    · intro q hq; rw [Finset.mem_coe, Finset.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq; exact hfY p (h𝒞.1 p hp).1 (h𝒞.1 p hp).2
    · intro v hv; obtain ⟨u, huS₁, hfu⟩ := hfS v hv; obtain ⟨p, hp𝒞, hup⟩ := h𝒞.2 u huS₁
      exact ⟨f p, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp𝒞, rfl⟩),
        hfu p (h𝒞.1 p hp𝒞).1 (h𝒞.1 p hp𝒞).2 hup⟩
  exact (eGeodesicCoverNumOn_le_of_isGeodesicCoverOn hcov).trans
    (Nat.cast_le.mpr Finset.card_image_le)
/-- **General finite cover-transfer inequality**: under `G.eGeodesicCoverNumOn Y₁ S₁ ≠ ⊤`,
cover transfer yields `H.geodesicCoverNumOn Y₂ S₂ ≤ G.geodesicCoverNumOn Y₁ S₁`. -/
theorem geodesicCoverNumOn_le_of_map {Y₁ : Set (Σ u v : V, G.Walk u v)} {S₁ : Set V}
    {Y₂ : Set (Σ x y : W, H.Walk x y)} {S₂ : Set W}
    (f : (Σ u v : V, G.Walk u v) → (Σ x y : W, H.Walk x y))
    (hfY : ∀ p ∈ Y₁, p.2.2.IsGeodesic → f p ∈ Y₂ ∧ (f p).2.2.IsGeodesic)
    (hfS : ∀ v ∈ S₂, ∃ u ∈ S₁,
      ∀ p ∈ Y₁, p.2.2.IsGeodesic → u ∈ p.2.2.support → v ∈ (f p).2.2.support)
    (hne : G.eGeodesicCoverNumOn Y₁ S₁ ≠ ⊤) :
    H.geodesicCoverNumOn Y₂ S₂ ≤ G.geodesicCoverNumOn Y₁ S₁ :=
  ENat.toNat_le_toNat (eGeodesicCoverNumOn_le_of_map f hfY hfS) hne
/-- Graph isomorphisms preserve `eGeodesicCoverNumOn`. -/
theorem Iso.eGeodesicCoverNumOn_eq (e : G ≃g H) {Y : Set (Σ u v : V, G.Walk u v)} {S : Set V} :
    H.eGeodesicCoverNumOn (e.walkEquiv '' Y) (e '' S) = G.eGeodesicCoverNumOn Y S :=
  (sInf_finset_card_eq_of_equiv e.walkEquiv _ _ fun 𝒞 ↦
    e.isGeodesicCoverOn_iff (Y := Y) (S := S) (𝒞 := 𝒞)).symm
/-- Graph isomorphisms preserve `geodesicCoverNumOn`. -/
theorem Iso.geodesicCoverNumOn_eq (e : G ≃g H) {Y : Set (Σ u v : V, G.Walk u v)} {S : Set V} :
    H.geodesicCoverNumOn (e.walkEquiv '' Y) (e '' S) = G.geodesicCoverNumOn Y S :=
  congrArg ENat.toNat (e.eGeodesicCoverNumOn_eq (Y := Y) (S := S))
/-- Graph isomorphisms preserve `eGeodesicCoverNum`. -/
theorem Iso.eGeodesicCoverNum_eq (e : G ≃g H) : G.eGeodesicCoverNum = H.eGeodesicCoverNum := by
  have h := (e.eGeodesicCoverNumOn_eq (Y := G.geodesicWalks) (S := Set.univ)).symm
  rwa [e.image_geodesicWalks, Set.image_univ_of_surjective e.surjective] at h
/-- Graph isomorphisms preserve `geodesicCoverNum`. -/
theorem Iso.geodesicCoverNum_eq (e : G ≃g H) : G.geodesicCoverNum = H.geodesicCoverNum :=
  congrArg ENat.toNat e.eGeodesicCoverNum_eq
end GeodesicCoverCore

/-! ### 2. Monotonicity and Maximal-Geodesic Reduction -/

section MonotonicityAndMaximalReduction
variable {V : Type*} {G : SimpleGraph V}

/-- Monotonicity of `eGeodesicCoverNumOn` in the covered vertex set `S`. -/
theorem eGeodesicCoverNumOn_mono_left {Y : Set (Σ u v : V, G.Walk u v)} {S₁ S₂ : Set V}
    (hS : S₁ ⊆ S₂) : G.eGeodesicCoverNumOn Y S₁ ≤ G.eGeodesicCoverNumOn Y S₂ :=
  le_sInf fun _ ⟨_, hcard, h𝒞⟩ ↦ hcard ▸ eGeodesicCoverNumOn_le_of_isGeodesicCoverOn
    (h𝒞.anti_target hS)
/-- Monotonicity of `geodesicCoverNumOn` in `S` when `S₂` has finite cover number. -/
theorem geodesicCoverNumOn_mono_left {Y : Set (Σ u v : V, G.Walk u v)} {S₁ S₂ : Set V}
    (hS : S₁ ⊆ S₂) (hne : G.eGeodesicCoverNumOn Y S₂ ≠ ⊤) :
    G.geodesicCoverNumOn Y S₁ ≤ G.geodesicCoverNumOn Y S₂ :=
  ENat.toNat_le_toNat (eGeodesicCoverNumOn_mono_left hS) hne
/-- Antitonicity of `eGeodesicCoverNumOn` in the allowed walk family `Y`. -/
theorem eGeodesicCoverNumOn_anti_right {Y₁ Y₂ : Set (Σ u v : V, G.Walk u v)} {S : Set V}
    (hY : Y₁ ⊆ Y₂) : G.eGeodesicCoverNumOn Y₂ S ≤ G.eGeodesicCoverNumOn Y₁ S :=
  le_sInf fun _ ⟨_, hcard, h𝒞⟩ ↦ hcard ▸ eGeodesicCoverNumOn_le_of_isGeodesicCoverOn
    (h𝒞.mono_walks hY)
/-- Antitonicity of `geodesicCoverNumOn` in `Y` when `Y₁` has finite cover number. -/
theorem geodesicCoverNumOn_anti_right {Y₁ Y₂ : Set (Σ u v : V, G.Walk u v)} {S : Set V}
    (hY : Y₁ ⊆ Y₂) (hne : G.eGeodesicCoverNumOn Y₁ S ≠ ⊤) :
    G.geodesicCoverNumOn Y₂ S ≤ G.geodesicCoverNumOn Y₁ S :=
  ENat.toNat_le_toNat (eGeodesicCoverNumOn_anti_right hY) hne
/-- **Maximal-geodesic reduction**: unconditionally for any simple graph `G`,
`G.eGeodesicCoverNum = G.eGeodesicCoverNumOn G.maximalGeodesicWalks Set.univ`. -/
theorem eGeodesicCoverNum_eq_maximalGeodesicWalks (G : SimpleGraph V) :
    G.eGeodesicCoverNum = G.eGeodesicCoverNumOn G.maximalGeodesicWalks Set.univ := by
  refine le_antisymm
    (eGeodesicCoverNumOn_anti_right G.maximalGeodesicWalks_subset_geodesicWalks) (le_sInf ?_)
  rintro k ⟨𝒞, rfl, h𝒞⟩
  have hfin_univ : (Set.univ : Set V).Finite := by
    have hsub : (Set.univ : Set V) ⊆ ⋃ p ∈ (𝒞 : Set (Σ u v : V, G.Walk u v)),
        {w : V | w ∈ p.2.2.support} := fun v _ ↦
      let ⟨p, hp, hvp⟩ := h𝒞.2 v (Set.mem_univ v); Set.mem_iUnion₂.mpr ⟨p, hp, hvp⟩
    exact (𝒞.finite_toSet.biUnion fun p _ ↦ List.finite_toSet p.2.2.support).subset hsub
  have hfinV : Finite V := Set.finite_univ_iff.mp hfin_univ
  classical
  let extWalk : (Σ u v : V, G.Walk u v) → (Σ x y : V, G.Walk x y) := fun p ↦
    if hp : p.2.2.IsGeodesic then
      let h := @Walk.IsGeodesic.exists_isMaximalGeodesic_isSubwalk _ G hfinV _ _ p.2.2 hp
      ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩
    else p
  have hcov : G.IsGeodesicCoverOn G.maximalGeodesicWalks Set.univ
      ((𝒞.image extWalk : Finset _) : Set _) := by
    refine (isGeodesicCoverOn_iff G G.maximalGeodesicWalks Set.univ _).mpr ⟨?_, ?_⟩
    · intro q hq; rw [Finset.mem_coe, Finset.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
      have hp' := (h𝒞.1 p hp).2
      have hmax : (extWalk p).2.2.IsMaximalGeodesic := by
        dsimp [extWalk]; rw [dite_eq_left hp']
        exact (@Walk.IsGeodesic.exists_isMaximalGeodesic_isSubwalk
          _ G hfinV _ _ p.2.2 hp').choose_spec.choose_spec.choose_spec.1
      exact ⟨hmax, hmax.isGeodesic⟩
    · intro v _; obtain ⟨p, hp, hvp⟩ := h𝒞.2 v (Set.mem_univ v); have hp' := (h𝒞.1 p hp).2
      have hsub : p.2.2.IsSubwalk (extWalk p).2.2 := by
        dsimp [extWalk]; rw [dite_eq_left hp']
        exact (@Walk.IsGeodesic.exists_isMaximalGeodesic_isSubwalk
          _ G hfinV _ _ p.2.2 hp').choose_spec.choose_spec.choose_spec.2
      exact ⟨extWalk p, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
        (Walk.isSubwalk_iff_support_isInfix.mp hsub).subset hvp⟩
  exact (eGeodesicCoverNumOn_le_of_isGeodesicCoverOn hcov).trans
    (Nat.cast_le.mpr Finset.card_image_le)
/-- **Finite maximal-geodesic reduction**: `G.geodesicCoverNum` equals the finite cover number
restricted to `G.maximalGeodesicWalks`. -/
theorem geodesicCoverNum_eq_maximalGeodesicWalks (G : SimpleGraph V) :
    G.geodesicCoverNum = G.geodesicCoverNumOn G.maximalGeodesicWalks Set.univ :=
  congrArg ENat.toNat G.eGeodesicCoverNum_eq_maximalGeodesicWalks
end MonotonicityAndMaximalReduction

/-! ### 3. Edge Geodesic Covers and Edge Geodesic Partitions -/

section EdgeGeodesicCover
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A family `𝒞` of walks in `G` is an **edge geodesic cover** of `G` if every walk in `𝒞` is a
geodesic and every edge in `G.edgeSet` appears in `p.2.2.edges` for some `p ∈ 𝒞`. -/
def IsEdgeGeodesicCover (G : SimpleGraph V) (𝒞 : Set (Σ u v : V, G.Walk u v)) : Prop :=
  (∀ p ∈ 𝒞, p.2.2.IsGeodesic) ∧ ∀ e ∈ G.edgeSet, ∃ p ∈ 𝒞, e ∈ p.2.2.edges
theorem isEdgeGeodesicCover_def (G : SimpleGraph V) (𝒞 : Set (Σ u v : V, G.Walk u v)) :
    G.IsEdgeGeodesicCover 𝒞 =
      ((∀ p ∈ 𝒞, p.2.2.IsGeodesic) ∧ ∀ e ∈ G.edgeSet, ∃ p ∈ 𝒞, e ∈ p.2.2.edges) := rfl
@[simp, grind =] theorem isEdgeGeodesicCover_iff (G : SimpleGraph V)
    (𝒞 : Set (Σ u v : V, G.Walk u v)) : G.IsEdgeGeodesicCover 𝒞 ↔
      (∀ p ∈ 𝒞, p.2.2.IsGeodesic) ∧ ∀ e ∈ G.edgeSet, ∃ p ∈ 𝒞, e ∈ p.2.2.edges := Iff.rfl

private lemma mem_edgeSet_map_iso_iff (e : G ≃g H) (ed : Sym2 V) :
    Sym2.map e ed ∈ H.edgeSet ↔ ed ∈ G.edgeSet := by
  induction ed using Sym2.ind with | _ u v => simp [e.map_adj_iff]

/-- Graph isomorphisms preserve and reflect edge geodesic covers. -/
theorem Iso.isEdgeGeodesicCover_iff (e : G ≃g H) {𝒞 : Set (Σ u v : V, G.Walk u v)} :
    H.IsEdgeGeodesicCover (e.walkEquiv '' 𝒞) ↔ G.IsEdgeGeodesicCover 𝒞 := by
  refine ⟨fun ⟨hgeo, hcov⟩ ↦ ⟨?_, ?_⟩, fun ⟨hgeo, hcov⟩ ↦ ⟨?_, ?_⟩⟩
  · intro p hp; exact (e.isGeodesic_walkEquiv_iff p).mp (hgeo (e.walkEquiv p) ⟨p, hp, rfl⟩)
  · intro ed hed
    obtain ⟨q, ⟨p, hp𝒞, rfl⟩, hmem⟩ := hcov (Sym2.map e ed) ((mem_edgeSet_map_iso_iff e ed).mpr hed)
    rw [Iso.walkEquiv_apply, Walk.edges_map, List.mem_map] at hmem
    obtain ⟨ed₀, hed₀, hedeq⟩ := hmem; exact ⟨p, hp𝒞, (Sym2.map.injective e.injective hedeq) ▸ hed₀⟩
  · rintro q ⟨p, hp𝒞, rfl⟩; exact (e.isGeodesic_walkEquiv_iff p).mpr (hgeo p hp𝒞)
  · intro ed hed
    obtain ⟨p, hp𝒞, hmem⟩ := hcov (Sym2.map e.symm ed) ((mem_edgeSet_map_iso_iff e.symm ed).mpr hed)
    refine ⟨e.walkEquiv p, ⟨p, hp𝒞, rfl⟩, ?_⟩
    rw [Iso.walkEquiv_apply, Walk.edges_map, List.mem_map]
    exact ⟨Sym2.map e.symm ed, hmem, by induction ed using Sym2.ind with | _ x y => simp⟩

/-- A family `𝒞` of walks in `G` is an **edge geodesic partition** of `G` if every walk in `𝒞`
is a geodesic of positive length, every edge of `G` is covered, and distinct walks in `𝒞` are
edge-disjoint. -/
def IsEdgeGeodesicPartition (G : SimpleGraph V) (𝒞 : Set (Σ u v : V, G.Walk u v)) : Prop :=
  (∀ p ∈ 𝒞, p.2.2.IsGeodesic ∧ 0 < p.2.2.length) ∧
    (∀ e ∈ G.edgeSet, ∃ p ∈ 𝒞, e ∈ p.2.2.edges) ∧
    𝒞.Pairwise fun p q ↦ List.Disjoint p.2.2.edges q.2.2.edges
theorem isEdgeGeodesicPartition_def (G : SimpleGraph V) (𝒞 : Set (Σ u v : V, G.Walk u v)) :
    G.IsEdgeGeodesicPartition 𝒞 = ((∀ p ∈ 𝒞, p.2.2.IsGeodesic ∧ 0 < p.2.2.length) ∧
      (∀ e ∈ G.edgeSet, ∃ p ∈ 𝒞, e ∈ p.2.2.edges) ∧
      𝒞.Pairwise fun p q ↦ List.Disjoint p.2.2.edges q.2.2.edges) := rfl
@[simp, grind =] theorem isEdgeGeodesicPartition_iff (G : SimpleGraph V)
    (𝒞 : Set (Σ u v : V, G.Walk u v)) : G.IsEdgeGeodesicPartition 𝒞 ↔
      (∀ p ∈ 𝒞, p.2.2.IsGeodesic ∧ 0 < p.2.2.length) ∧
        (∀ e ∈ G.edgeSet, ∃ p ∈ 𝒞, e ∈ p.2.2.edges) ∧
        𝒞.Pairwise fun p q ↦ List.Disjoint p.2.2.edges q.2.2.edges := Iff.rfl
/-- Every edge geodesic partition is an edge geodesic cover. -/
theorem IsEdgeGeodesicPartition.isEdgeGeodesicCover {𝒞 : Set (Σ u v : V, G.Walk u v)}
    (h𝒞 : G.IsEdgeGeodesicPartition 𝒞) : G.IsEdgeGeodesicCover 𝒞 :=
  ⟨fun p hp ↦ (h𝒞.1 p hp).1, h𝒞.2.1⟩
/-- Graph isomorphisms preserve and reflect edge geodesic partitions. -/
theorem Iso.isEdgeGeodesicPartition_iff (e : G ≃g H) {𝒞 : Set (Σ u v : V, G.Walk u v)} :
    H.IsEdgeGeodesicPartition (e.walkEquiv '' 𝒞) ↔ G.IsEdgeGeodesicPartition 𝒞 := by
  refine ⟨fun ⟨hpos, hcov, hdisj⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hpos, hcov, hdisj⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro p hp; obtain ⟨hgeo, hlen⟩ := hpos (e.walkEquiv p) ⟨p, hp, rfl⟩
    exact ⟨(e.isGeodesic_walkEquiv_iff p).mp hgeo, by simpa using hlen⟩
  · exact ((e.isEdgeGeodesicCover_iff).mp ⟨fun q hq ↦ (hpos q hq).1, hcov⟩).2
  · intro p₁ hp₁ p₂ hp₂ hne ed hed₁ hed₂
    exact hdisj ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩ (fun h ↦ hne (e.walkEquiv.injective h))
      (by rw [Iso.walkEquiv_apply, Walk.edges_map, List.mem_map]; exact ⟨ed, hed₁, rfl⟩)
      (by rw [Iso.walkEquiv_apply, Walk.edges_map, List.mem_map]; exact ⟨ed, hed₂, rfl⟩)
  · rintro q ⟨p, hp𝒞, rfl⟩
    exact ⟨(e.isGeodesic_walkEquiv_iff p).mpr (hpos p hp𝒞).1, by simpa using (hpos p hp𝒞).2⟩
  · exact ((e.isEdgeGeodesicCover_iff).mpr ⟨fun p hp ↦ (hpos p hp).1, hcov⟩).2
  · rintro q₁ ⟨p₁, hp₁, rfl⟩ q₂ ⟨p₂, hp₂, rfl⟩ hne ed hed₁ hed₂
    rw [Iso.walkEquiv_apply, Walk.edges_map, List.mem_map] at hed₁ hed₂
    obtain ⟨ed₁, hed₁₀, h1⟩ := hed₁; obtain ⟨ed₂, hed₂₀, h2⟩ := hed₂
    exact hdisj hp₁ hp₂ (fun h ↦ hne (congrArg e.walkEquiv h)) hed₁₀
      ((Sym2.map.injective e.injective (h1.trans h2.symm)) ▸ hed₂₀)

/-- The **extended edge geodesic cover number** of `G`, valued in `ℕ∞`. -/
noncomputable def eEdgeGeodesicCoverNum (G : SimpleGraph V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v),
    (𝒞.card : ℕ∞) = k ∧ G.IsEdgeGeodesicCover (𝒞 : Set _)}
theorem eEdgeGeodesicCoverNum_def (G : SimpleGraph V) :
    G.eEdgeGeodesicCoverNum = sInf {k : ℕ∞ | ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v),
      (𝒞.card : ℕ∞) = k ∧ G.IsEdgeGeodesicCover (𝒞 : Set _)} := rfl
/-- The **edge geodesic cover number** of `G`, defined as `G.eEdgeGeodesicCoverNum.toNat`. -/
noncomputable def edgeGeodesicCoverNum (G : SimpleGraph V) : ℕ := G.eEdgeGeodesicCoverNum.toNat
theorem edgeGeodesicCoverNum_def (G : SimpleGraph V) :
    G.edgeGeodesicCoverNum = G.eEdgeGeodesicCoverNum.toNat := rfl
/-- The **extended edge geodesic partition number** of `G`, valued in `ℕ∞`. -/
noncomputable def eEdgeGeodesicPartitionNum (G : SimpleGraph V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v),
    (𝒞.card : ℕ∞) = k ∧ G.IsEdgeGeodesicPartition (𝒞 : Set _)}
theorem eEdgeGeodesicPartitionNum_def (G : SimpleGraph V) :
    G.eEdgeGeodesicPartitionNum = sInf {k : ℕ∞ | ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v),
      (𝒞.card : ℕ∞) = k ∧ G.IsEdgeGeodesicPartition (𝒞 : Set _)} := rfl
/-- The **edge geodesic partition number** of `G`, defined as
`G.eEdgeGeodesicPartitionNum.toNat`. -/
noncomputable def edgeGeodesicPartitionNum (G : SimpleGraph V) : ℕ :=
  G.eEdgeGeodesicPartitionNum.toNat
theorem edgeGeodesicPartitionNum_def (G : SimpleGraph V) :
    G.edgeGeodesicPartitionNum = G.eEdgeGeodesicPartitionNum.toNat := rfl

private lemma sym2_mk_out (e : Sym2 V) : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e

private noncomputable def edgeSingletonWalk (G : SimpleGraph V) (e : Sym2 V)
    (he : e ∈ G.edgeSet) : Σ u v : V, G.Walk u v :=
  ⟨(Quot.out e).1, (Quot.out e).2,
    Walk.cons (G.mem_edgeSet.mp ((sym2_mk_out e).symm ▸ he)) Walk.nil⟩

private lemma edgeSingletonWalk_spec (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (edgeSingletonWalk G e he).2.2.IsGeodesic ∧ (edgeSingletonWalk G e he).2.2.length = 1 ∧
      (edgeSingletonWalk G e he).2.2.edges = [e] :=
  ⟨Walk.isGeodesic_cons_nil _, rfl, by
    change [s((Quot.out e).1, (Quot.out e).2)] = [e]; rw [sym2_mk_out]⟩

private noncomputable def edgeSingletonFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    Finset (Σ u v : V, G.Walk u v) := by
  classical
  exact G.edgeFinset.attach.image fun e ↦ edgeSingletonWalk G e.val (mem_edgeFinset.mp e.property)

private lemma isEdgeGeodesicPartition_edgeSingletonFinset (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.IsEdgeGeodesicPartition (edgeSingletonFinset G : Set _) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p hp; rw [Finset.mem_coe, edgeSingletonFinset, Finset.mem_image] at hp
    obtain ⟨e, -, rfl⟩ := hp
    obtain ⟨hgeo, hlen, -⟩ := edgeSingletonWalk_spec G e.val (mem_edgeFinset.mp e.property)
    exact ⟨hgeo, by omega⟩
  · intro e he
    refine ⟨edgeSingletonWalk G e he, Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨e, mem_edgeFinset.mpr he⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
    rw [(edgeSingletonWalk_spec G e he).2.2]; simp
  · intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.mem_coe, edgeSingletonFinset, Finset.mem_image] at hp₁ hp₂
    obtain ⟨e₁, -, rfl⟩ := hp₁; obtain ⟨e₂, -, rfl⟩ := hp₂
    have hene : e₁.val ≠ e₂.val := fun h ↦ by
      have : e₁ = e₂ := Subtype.ext h; subst this; exact hne rfl
    rw [(edgeSingletonWalk_spec G e₁.val _).2.2, (edgeSingletonWalk_spec G e₂.val _).2.2]
    simpa [List.disjoint_singleton] using hene.symm

/-- `G.eEdgeGeodesicCoverNum ≠ ⊤` iff `G` admits a finite edge geodesic cover. -/
theorem eEdgeGeodesicCoverNum_ne_top_iff (G : SimpleGraph V) : G.eEdgeGeodesicCoverNum ≠ ⊤ ↔
    ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v), G.IsEdgeGeodesicCover (𝒞 : Set _) :=
  sInf_finset_card_ne_top_iff _
/-- `G.eEdgeGeodesicPartitionNum ≠ ⊤` iff `G` admits a finite edge geodesic partition. -/
theorem eEdgeGeodesicPartitionNum_ne_top_iff (G : SimpleGraph V) : G.eEdgeGeodesicPartitionNum ≠ ⊤ ↔
    ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v), G.IsEdgeGeodesicPartition (𝒞 : Set _) :=
  sInf_finset_card_ne_top_iff _
/-- Every graph with a finite edge set has finite extended edge geodesic partition number. -/
theorem eEdgeGeodesicPartitionNum_ne_top_of_finite (G : SimpleGraph V) [Finite G.edgeSet] :
    G.eEdgeGeodesicPartitionNum ≠ ⊤ := by
  let _ := Fintype.ofFinite G.edgeSet
  exact (G.eEdgeGeodesicPartitionNum_ne_top_iff).mpr
    ⟨edgeSingletonFinset G, isEdgeGeodesicPartition_edgeSingletonFinset G⟩
/-- Every graph with a finite edge set has finite extended edge geodesic cover number. -/
theorem eEdgeGeodesicCoverNum_ne_top_of_finite (G : SimpleGraph V) [Finite G.edgeSet] :
    G.eEdgeGeodesicCoverNum ≠ ⊤ := by
  let _ := Fintype.ofFinite G.edgeSet
  exact (G.eEdgeGeodesicCoverNum_ne_top_iff).mpr
    ⟨edgeSingletonFinset G, (isEdgeGeodesicPartition_edgeSingletonFinset G).isEdgeGeodesicCover⟩
theorem coe_edgeGeodesicCoverNum (G : SimpleGraph V) [Finite G.edgeSet] :
    (G.edgeGeodesicCoverNum : ℕ∞) = G.eEdgeGeodesicCoverNum :=
  ENat.natCast_toNat G.eEdgeGeodesicCoverNum_ne_top_of_finite
theorem exists_finset_card_eq_edgeGeodesicCoverNum (G : SimpleGraph V) [Finite G.edgeSet] :
    ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v),
      𝒞.card = G.edgeGeodesicCoverNum ∧ G.IsEdgeGeodesicCover (𝒞 : Set _) :=
  exists_finset_card_eq_toNat_sInf _ G.eEdgeGeodesicCoverNum_ne_top_of_finite
theorem edgeGeodesicCoverNum_le_of_isEdgeGeodesicCover {𝒞 : Finset (Σ u v : V, G.Walk u v)}
    (h𝒞 : G.IsEdgeGeodesicCover (𝒞 : Set _)) : G.edgeGeodesicCoverNum ≤ 𝒞.card :=
  ENat.toNat_le_of_le_natCast (sInf_le ⟨𝒞, rfl, h𝒞⟩)
theorem le_edgeGeodesicCoverNum (G : SimpleGraph V) [Finite G.edgeSet] {k : ℕ}
    (hk : ∀ 𝒞 : Finset (Σ u v : V, G.Walk u v),
      G.IsEdgeGeodesicCover (𝒞 : Set _) → k ≤ 𝒞.card) : k ≤ G.edgeGeodesicCoverNum := by
  obtain ⟨𝒞, hcard, h𝒞⟩ := G.exists_finset_card_eq_edgeGeodesicCoverNum; exact hcard ▸ hk 𝒞 h𝒞
theorem coe_edgeGeodesicPartitionNum (G : SimpleGraph V) [Finite G.edgeSet] :
    (G.edgeGeodesicPartitionNum : ℕ∞) = G.eEdgeGeodesicPartitionNum :=
  ENat.natCast_toNat G.eEdgeGeodesicPartitionNum_ne_top_of_finite
theorem exists_finset_card_eq_edgeGeodesicPartitionNum (G : SimpleGraph V) [Finite G.edgeSet] :
    ∃ 𝒞 : Finset (Σ u v : V, G.Walk u v),
      𝒞.card = G.edgeGeodesicPartitionNum ∧ G.IsEdgeGeodesicPartition (𝒞 : Set _) :=
  exists_finset_card_eq_toNat_sInf _ G.eEdgeGeodesicPartitionNum_ne_top_of_finite
theorem edgeGeodesicPartitionNum_le_of_isEdgeGeodesicPartition
    {𝒞 : Finset (Σ u v : V, G.Walk u v)} (h𝒞 : G.IsEdgeGeodesicPartition (𝒞 : Set _)) :
    G.edgeGeodesicPartitionNum ≤ 𝒞.card :=
  ENat.toNat_le_of_le_natCast (sInf_le ⟨𝒞, rfl, h𝒞⟩)
theorem le_edgeGeodesicPartitionNum (G : SimpleGraph V) [Finite G.edgeSet] {k : ℕ}
    (hk : ∀ 𝒞 : Finset (Σ u v : V, G.Walk u v),
      G.IsEdgeGeodesicPartition (𝒞 : Set _) → k ≤ 𝒞.card) : k ≤ G.edgeGeodesicPartitionNum := by
  obtain ⟨𝒞, hcard, h𝒞⟩ := G.exists_finset_card_eq_edgeGeodesicPartitionNum; exact hcard ▸ hk 𝒞 h𝒞
/-- `G.eEdgeGeodesicCoverNum ≤ G.eEdgeGeodesicPartitionNum`. -/
theorem eEdgeGeodesicCoverNum_le_eEdgeGeodesicPartitionNum (G : SimpleGraph V) :
    G.eEdgeGeodesicCoverNum ≤ G.eEdgeGeodesicPartitionNum :=
  le_sInf fun _ ⟨_, hcard, h𝒞⟩ ↦ hcard ▸ sInf_le ⟨_, rfl, h𝒞.isEdgeGeodesicCover⟩
/-- `G.edgeGeodesicCoverNum ≤ G.edgeGeodesicPartitionNum` unconditionally on any graph. -/
theorem edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum (G : SimpleGraph V) :
    G.edgeGeodesicCoverNum ≤ G.edgeGeodesicPartitionNum := by
  by_cases hpart : G.eEdgeGeodesicPartitionNum = ⊤
  · have hcov : G.eEdgeGeodesicCoverNum = ⊤ := by
      by_contra hne; obtain ⟨𝒞, h𝒞⟩ := (G.eEdgeGeodesicCoverNum_ne_top_iff).mp hne
      have hfinE : G.edgeSet.Finite := by
        have hsub : G.edgeSet ⊆ ⋃ p ∈ (𝒞 : Set (Σ u v : V, G.Walk u v)),
            {e : Sym2 V | e ∈ p.2.2.edges} := fun e he ↦
          let ⟨p, hp, hep⟩ := h𝒞.2 e he; Set.mem_iUnion₂.mpr ⟨p, hp, hep⟩
        exact (𝒞.finite_toSet.biUnion fun p _ ↦ List.finite_toSet p.2.2.edges).subset hsub
      have _ : Finite G.edgeSet := Set.Finite.to_subtype hfinE
      exact absurd (eEdgeGeodesicPartitionNum_ne_top_of_finite G) (not_not.mpr hpart)
    rw [edgeGeodesicCoverNum, edgeGeodesicPartitionNum, hcov, hpart]
  · exact ENat.toNat_le_toNat G.eEdgeGeodesicCoverNum_le_eEdgeGeodesicPartitionNum hpart
/-- `G.edgeGeodesicPartitionNum ≤ G.edgeFinset.card` when `Fintype G.edgeSet`. -/
theorem edgeGeodesicPartitionNum_le_card_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeGeodesicPartitionNum ≤ G.edgeFinset.card := by
  classical
  exact (edgeGeodesicPartitionNum_le_of_isEdgeGeodesicPartition
    (isEdgeGeodesicPartition_edgeSingletonFinset G)).trans
    (Finset.card_image_le.trans_eq Finset.card_attach)
theorem Iso.eEdgeGeodesicCoverNum_eq (e : G ≃g H) :
    G.eEdgeGeodesicCoverNum = H.eEdgeGeodesicCoverNum :=
  sInf_finset_card_eq_of_equiv e.walkEquiv _ _ fun _ ↦ e.isEdgeGeodesicCover_iff
theorem Iso.edgeGeodesicCoverNum_eq (e : G ≃g H) :
    G.edgeGeodesicCoverNum = H.edgeGeodesicCoverNum :=
  congrArg ENat.toNat e.eEdgeGeodesicCoverNum_eq
theorem Iso.eEdgeGeodesicPartitionNum_eq (e : G ≃g H) :
    G.eEdgeGeodesicPartitionNum = H.eEdgeGeodesicPartitionNum :=
  sInf_finset_card_eq_of_equiv e.walkEquiv _ _ fun _ ↦ e.isEdgeGeodesicPartition_iff
theorem Iso.edgeGeodesicPartitionNum_eq (e : G ≃g H) :
    G.edgeGeodesicPartitionNum = H.edgeGeodesicPartitionNum :=
  congrArg ENat.toNat e.eEdgeGeodesicPartitionNum_eq
/-- The sum of walk lengths in any finite edge geodesic partition equals `G.edgeFinset.card`. -/
theorem sum_length_eq_card_edgeFinset_of_isEdgeGeodesicPartition (G : SimpleGraph V)
    [Fintype G.edgeSet] {𝒞 : Finset (Σ u v : V, G.Walk u v)}
    (h𝒞 : G.IsEdgeGeodesicPartition (𝒞 : Set _)) :
    ∑ p ∈ 𝒞, p.2.2.length = G.edgeFinset.card := by
  classical
  let E : (Σ u v : V, G.Walk u v) → Finset (Sym2 V) := fun p ↦ p.2.2.edges.toFinset
  have hcard : ∀ p ∈ 𝒞, p.2.2.length = (E p).card := fun p hp ↦ by
    rw [← Walk.length_edges, List.toFinset_card_of_nodup (h𝒞.1 p hp).1.isPath.isTrail.edges_nodup]
  have hdisj : (𝒞 : Set _).PairwiseDisjoint E := fun p hp q hq hpq ↦
    Finset.disjoint_left.mpr fun e hep heq ↦
      h𝒞.2.2 hp hq hpq (List.mem_toFinset.mp hep) (List.mem_toFinset.mp heq)
  have hbi : 𝒞.biUnion E = G.edgeFinset := by
    ext e; simp only [E, Finset.mem_biUnion, List.mem_toFinset, mem_edgeFinset]
    exact ⟨fun ⟨p, _, hep⟩ ↦ p.2.2.edges_subset_edgeSet hep, fun he ↦ h𝒞.2.1 e he⟩
  calc ∑ p ∈ 𝒞, p.2.2.length = ∑ p ∈ 𝒞, (E p).card := Finset.sum_congr rfl hcard
    _ = (𝒞.biUnion E).card := (Finset.card_biUnion hdisj).symm
    _ = G.edgeFinset.card := by rw [hbi]
end EdgeGeodesicCover

/-! ### 4. Isometric Cycles and Even Cycle Splitting -/

section IsometricCycleSplitting
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A closed walk `c : G.Walk u u` is an **isometric cycle** if it is a simple cycle and for
`i ≤ j ≤ c.length`, `G.dist (c.getVert i) (c.getVert j) = min (j - i) (c.length - (j - i))`. -/
def Walk.IsIsometricCycle {u : V} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ ∀ i j : ℕ, i ≤ j → j ≤ c.length →
    G.dist (c.getVert i) (c.getVert j) = min (j - i) (c.length - (j - i))
theorem Walk.isIsometricCycle_def {u : V} (c : G.Walk u u) :
    c.IsIsometricCycle = (c.IsCycle ∧ ∀ i j : ℕ, i ≤ j → j ≤ c.length →
      G.dist (c.getVert i) (c.getVert j) = min (j - i) (c.length - (j - i))) := rfl
@[simp, grind =] theorem Walk.isIsometricCycle_iff {u : V} (c : G.Walk u u) :
    c.IsIsometricCycle ↔ c.IsCycle ∧ ∀ i j : ℕ, i ≤ j → j ≤ c.length →
      G.dist (c.getVert i) (c.getVert j) = min (j - i) (c.length - (j - i)) := Iff.rfl
theorem Walk.IsIsometricCycle.isCycle {u : V} {c : G.Walk u u} (hc : c.IsIsometricCycle) :
    c.IsCycle := hc.1
theorem Walk.IsIsometricCycle.map_iso {u : V} {c : G.Walk u u} (hc : c.IsIsometricCycle)
    (e : G ≃g H) : (c.map e.toHom).IsIsometricCycle := by
  refine ⟨hc.1.map e.injective, fun i j hij hj ↦ ?_⟩
  rw [Walk.length_map] at hj ⊢; rw [Walk.getVert_map, Walk.getVert_map]
  simpa using (e.dist_eq (c.getVert i) (c.getVert j)).trans (hc.2 i j hij hj)

private lemma isIsometricCycle_copy_iff {u u' : V} (hu : u = u') (c : G.Walk u u) :
    (c.copy hu hu).IsIsometricCycle ↔ c.IsIsometricCycle := by subst hu; rfl

theorem Iso.isIsometricCycle_iff (e : G ≃g H) {u : V} (c : G.Walk u u) :
    (c.map e.toHom).IsIsometricCycle ↔ c.IsIsometricCycle := by
  refine ⟨fun h ↦ ?_, fun hc ↦ hc.map_iso e⟩
  have h' : ((c.map e.toHom).map e.symm.toHom).IsIsometricCycle := h.map_iso e.symm
  have hcomp : e.symm.toHom.comp e.toHom = Hom.id := by ext x; exact e.symm_apply_apply x
  have hmap : (c.map e.toHom).map e.symm.toHom =
      c.copy (e.symm_apply_apply u).symm (e.symm_apply_apply u).symm := by
    rw [Walk.map_map, Walk.map_eq_of_eq (p := c) Hom.id hcomp, Walk.map_id]; rfl
  rwa [hmap, isIsometricCycle_copy_iff] at h'
/-- The first half `c.take d` of an isometric cycle `c` of length `2 * d` is a geodesic. -/
theorem Walk.IsIsometricCycle.isGeodesic_take {u : V} {c : G.Walk u u}
    (hc : c.IsIsometricCycle) {d : ℕ} (hlen : c.length = 2 * d) : (c.take d).IsGeodesic := by
  rw [Walk.isGeodesic_iff, Walk.take_length, hlen, min_eq_left (by omega)]
  have hdist := hc.2 0 d (Nat.zero_le d) (by omega); rw [Walk.getVert_zero, hlen] at hdist; omega
/-- The second half `c.drop d` of an isometric cycle `c` of length `2 * d` is a geodesic. -/
theorem Walk.IsIsometricCycle.isGeodesic_drop {u : V} {c : G.Walk u u}
    (hc : c.IsIsometricCycle) {d : ℕ} (hlen : c.length = 2 * d) : (c.drop d).IsGeodesic := by
  rw [Walk.isGeodesic_iff, Walk.drop_length, hlen]
  have hdist := hc.2 d c.length (by omega) le_rfl; rw [Walk.getVert_length, hlen] at hdist; omega
/-- For any isometric cycle `c` and cut index `d`, `c.take d` and `c.drop d` are edge-disjoint. -/
theorem Walk.IsIsometricCycle.disjoint_edges_take_drop {u : V} {c : G.Walk u u}
    (hc : c.IsIsometricCycle) (d : ℕ) : List.Disjoint (c.take d).edges (c.drop d).edges := by
  rw [Walk.edges_take, Walk.edges_drop]
  have hnodup : (c.edges.take d ++ c.edges.drop d).Nodup := by
    rw [List.take_append_drop]; exact hc.1.isTrail.edges_nodup
  exact List.disjoint_iff_ne.mpr (List.nodup_append.mp hnodup).2.2
/-- **Even isometric cycle splitting bound (`ℕ∞`)**: if `G.edgeSet` is covered by `k` pairwise
edge-disjoint even isometric cycles, then `G.eEdgeGeodesicPartitionNum ≤ 2 * k`. -/
theorem eEdgeGeodesicPartitionNum_le_two_mul_of_cycle_partition {k : ℕ}
    (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i))
    (hc : ∀ i, (c i).IsIsometricCycle) (heven : ∀ i, Even (c i).length)
    (hdisj : Pairwise fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet)
    (hcov : G.edgeSet ⊆ ⋃ i, (c i).edgeSet) : G.eEdgeGeodesicPartitionNum ≤ 2 * k := by
  classical
  let d : Fin k → ℕ := fun i ↦ (c i).length / 2
  have hd_mul : ∀ i, (c i).length = 2 * d i := fun i ↦ by
    obtain ⟨m, hm⟩ := heven i; dsimp [d]; omega
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by
    have := (hc i).1.three_le_length; have := hd_mul i; omega
  let pL : Fin k → Σ x y : V, G.Walk x y := fun i ↦ ⟨u i, (c i).getVert (d i), (c i).take (d i)⟩
  let pR : Fin k → Σ x y : V, G.Walk x y := fun i ↦ ⟨(c i).getVert (d i), u i, (c i).drop (d i)⟩
  let 𝒞 : Finset (Σ x y : V, G.Walk x y) := (Finset.univ.image pL) ∪ (Finset.univ.image pR)
  have hpart : G.IsEdgeGeodesicPartition (𝒞 : Set _) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
      rcases hp with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      · exact ⟨(hc i).isGeodesic_take (hd_mul i),
          by rw [Walk.take_length, hd_mul i, min_eq_left (by omega)]; exact hd_pos i⟩
      · exact ⟨(hc i).isGeodesic_drop (hd_mul i),
          by rw [Walk.drop_length, hd_mul i]; have := hd_pos i; omega⟩
    · intro e he; obtain ⟨i, hei⟩ := Set.mem_iUnion.mp (hcov he)
      rw [Walk.mem_edgeSet, ← List.take_append_drop (d i) (c i).edges, List.mem_append,
        ← Walk.edges_take, ← Walk.edges_drop] at hei
      rcases hei with hL | hR
      · exact ⟨pL i, Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)), hL⟩
      · exact ⟨pR i, Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)), hR⟩
    · have hsub : ∀ p ∈ 𝒞, ∃ i : Fin k, (p = pL i ∨ p = pR i) ∧ p.2.2.edges ⊆ (c i).edges := by
        intro p hp; rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
        rcases hp with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
        · exact ⟨i, Or.inl rfl, by rw [Walk.edges_take]; exact List.take_subset _ _⟩
        · exact ⟨i, Or.inr rfl, by rw [Walk.edges_drop]; exact List.drop_subset _ _⟩
      intro p hp q hq hpq e hep heq
      obtain ⟨i, hi, hpi⟩ := hsub p hp; obtain ⟨j, hj, hqj⟩ := hsub q hq
      by_cases hij : i = j
      · subst hij; rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact hpq rfl
        · exact (hc i).disjoint_edges_take_drop (d i) hep heq
        · exact (hc i).disjoint_edges_take_drop (d i) heq hep
        · exact hpq rfl
      · exact Set.disjoint_left.mp (hdisj hij)
          (Walk.mem_edgeSet.mpr (hpi hep)) (Walk.mem_edgeSet.mpr (hqj heq))
  have hcard : 𝒞.card ≤ 2 * k := (Finset.card_union_le _ _).trans
    ((add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by simp [two_mul]))
  exact (sInf_le ⟨𝒞, rfl, hpart⟩ :
    G.eEdgeGeodesicPartitionNum ≤ (𝒞.card : ℕ∞)).trans (Nat.cast_le.mpr hcard)
/-- **Even isometric cycle splitting bound (`ℕ`)**: if `G.edgeSet` is covered by `k` pairwise
edge-disjoint even isometric cycles, then `G.edgeGeodesicPartitionNum ≤ 2 * k`. -/
theorem edgeGeodesicPartitionNum_le_two_mul_of_cycle_partition {k : ℕ}
    (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i))
    (hc : ∀ i, (c i).IsIsometricCycle) (heven : ∀ i, Even (c i).length)
    (hdisj : Pairwise fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet)
    (hcov : G.edgeSet ⊆ ⋃ i, (c i).edgeSet) : G.edgeGeodesicPartitionNum ≤ 2 * k :=
  ENat.toNat_le_of_le_natCast
    (eEdgeGeodesicPartitionNum_le_two_mul_of_cycle_partition u c hc heven hdisj hcov)
/-- **Even isometric cycle splitting bound (`Finset`)**: if a finite set `S` of pairwise
edge-disjoint even isometric cycles covers `G.edgeSet`, then
`G.edgeGeodesicPartitionNum ≤ 2 * S.card`. -/
theorem edgeGeodesicPartitionNum_le_two_mul_of_finset_cycle_partition
    (S : Finset (Σ u : V, G.Walk u u)) (hS : ∀ x ∈ S, x.2.IsIsometricCycle ∧ Even x.2.length)
    (hdisj : (S : Set (Σ u : V, G.Walk u u)).Pairwise fun x y ↦ Disjoint x.2.edgeSet y.2.edgeSet)
    (hcov : G.edgeSet ⊆ ⋃ x ∈ S, x.2.edgeSet) : G.edgeGeodesicPartitionNum ≤ 2 * S.card := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine edgeGeodesicPartitionNum_le_two_mul_of_cycle_partition (fun i ↦ (e i).val.1)
    (fun i ↦ (e i).val.2) (fun i ↦ (hS _ (e i).property).1) (fun i ↦ (hS _ (e i).property).2)
    (fun i j hij ↦ hdisj (e i).property (e j).property
      (fun h ↦ hij (e.injective (Subtype.ext h)))) ?_
  intro ed hed; obtain ⟨x, hxS, hex⟩ := Set.mem_iUnion₂.mp (hcov hed)
  exact Set.mem_iUnion.mpr ⟨e.symm ⟨x, hxS⟩,
    (congrArg (fun z : S ↦ z.val.2.edgeSet) (e.apply_symm_apply ⟨x, hxS⟩)).symm ▸ hex⟩
end IsometricCycleSplitting

/-! ### 5. Complete Bipartite Graph Geodesic Cover Number -/

section CompleteBipartiteGeodesicCover

/-- Closed-form natural-number division identity for `⌈(2 : ℚ) / 3 * n⌉₊`. -/
theorem ceil_two_thirds_mul_eq (n : ℕ) : ⌈(2 : ℚ) / 3 * n⌉₊ = (2 * n + 2) / 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.ceil_eq_iff (by omega)]; constructor
    · have hlt : ((3 * ((2 * n + 2) / 3 - 1) : ℕ) : ℚ) < ((2 * n : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 3 * ((2 * n + 2) / 3 - 1) < 2 * n)
      push_cast at hlt; linarith
    · have hle : ((2 * n : ℕ) : ℚ) ≤ ((3 * ((2 * n + 2) / 3) : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 2 * n ≤ 3 * ((2 * n + 2) / 3))
      push_cast at hle; linarith

/-- In `completeBipartiteGraph α β` with both parts nontrivial, every maximal geodesic has
length `2`. -/
theorem length_eq_two_of_isMaximalGeodesic_completeBipartiteGraph {α β : Type*}
    [Nontrivial α] [Nontrivial β] {u v : α ⊕ β}
    {p : (completeBipartiteGraph α β).Walk u v} (hp : p.IsMaximalGeodesic) : p.length = 2 := by
  have ⟨hgeo, hleft, hright⟩ := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  cases u with
  | inl a₁ => cases v with
    | inl a₂ =>
      by_cases ha : a₁ = a₂
      · subst ha; obtain ⟨b⟩ := ‹Nontrivial β›.to_nonempty
        have hle := hleft (.inr b) (by simp)
        rw [dist_completeBipartiteGraph_inr_inl, dist_self] at hle; omega
      · rw [Walk.isGeodesic_iff.mp hgeo, dist_completeBipartiteGraph_inl_inl_of_ne ha]
    | inr _ =>
      obtain ⟨a', ha'⟩ := exists_ne a₁; have hle := hright (.inl a') (by simp)
      rw [dist_completeBipartiteGraph_inl_inl_of_ne ha'.symm,
        dist_completeBipartiteGraph_inl_inr] at hle; omega
  | inr b₁ => cases v with
    | inl _ =>
      obtain ⟨b', hb'⟩ := exists_ne b₁; have hle := hright (.inr b') (by simp)
      rw [dist_completeBipartiteGraph_inr_inr_of_ne hb'.symm,
        dist_completeBipartiteGraph_inr_inl] at hle; omega
    | inr b₂ =>
      by_cases hb : b₁ = b₂
      · subst hb; obtain ⟨a⟩ := ‹Nontrivial α›.to_nonempty
        have hle := hleft (.inl a) (by simp)
        rw [dist_completeBipartiteGraph_inl_inr, dist_self] at hle; omega
      · rw [Walk.isGeodesic_iff.mp hgeo, dist_completeBipartiteGraph_inr_inr_of_ne hb]

/-- In a finite complete bipartite graph `completeBipartiteGraph α β` with both parts of size at
least `2`, every maximal geodesic has exact length `2`. -/
theorem completeBipartiteGraph_isMaximalGeodesic_length_eq_two {α β : Type*}
    [Fintype α] [Fintype β] (hα : 2 ≤ Fintype.card α) (hβ : 2 ≤ Fintype.card β)
    {u v : α ⊕ β} {p : (completeBipartiteGraph α β).Walk u v} (hp : p.IsMaximalGeodesic) :
    p.length = 2 := by
  have _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have _ : Nontrivial β := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact length_eq_two_of_isMaximalGeodesic_completeBipartiteGraph hp

private def krrLRLWalk {r : ℕ} (a₁ a₂ b : Fin r) :
    (completeBipartiteGraph (Fin r) (Fin r)).Walk (.inl a₁) (.inl a₂) :=
  Walk.cons (v := .inr b) (by simp) (Walk.cons (v := .inl a₂) (by simp) Walk.nil)

private lemma krrLRLWalk_isGeodesic {r : ℕ} {a₁ a₂ b : Fin r} (h : a₁ ≠ a₂) :
    (krrLRLWalk a₁ a₂ b).IsGeodesic := by
  have _ : Nonempty (Fin r) := ⟨b⟩
  rw [Walk.isGeodesic_iff, dist_completeBipartiteGraph_inl_inl_of_ne h]; simp [krrLRLWalk]

private def krrRLRWalk {r : ℕ} (b₁ b₂ a : Fin r) :
    (completeBipartiteGraph (Fin r) (Fin r)).Walk (.inr b₁) (.inr b₂) :=
  Walk.cons (v := .inl a) (by simp) (Walk.cons (v := .inr b₂) (by simp) Walk.nil)

private lemma krrRLRWalk_isGeodesic {r : ℕ} {b₁ b₂ a : Fin r} (h : b₁ ≠ b₂) :
    (krrRLRWalk b₁ b₂ a).IsGeodesic := by
  have _ : Nonempty (Fin r) := ⟨a⟩
  rw [Walk.isGeodesic_iff, dist_completeBipartiteGraph_inr_inr_of_ne h]; simp [krrRLRWalk]

private def krrBlockL {r : ℕ} (k : Fin (r / 3)) :
    Σ u v : Fin r ⊕ Fin r, (completeBipartiteGraph (Fin r) (Fin r)).Walk u v :=
  ⟨.inl ⟨3 * k.val, by omega⟩, .inl ⟨3 * k.val + 1, by omega⟩,
    krrLRLWalk ⟨3 * k.val, by omega⟩ ⟨3 * k.val + 1, by omega⟩ ⟨3 * k.val, by omega⟩⟩

private def krrBlockR {r : ℕ} (k : Fin (r / 3)) :
    Σ u v : Fin r ⊕ Fin r, (completeBipartiteGraph (Fin r) (Fin r)).Walk u v :=
  ⟨.inr ⟨3 * k.val + 1, by omega⟩, .inr ⟨3 * k.val + 2, by omega⟩,
    krrRLRWalk ⟨3 * k.val + 1, by omega⟩ ⟨3 * k.val + 2, by omega⟩ ⟨3 * k.val + 2, by omega⟩⟩

private lemma krrBlock_covers_lt {r : ℕ} (v : Fin r ⊕ Fin r)
    (hv : Sum.elim Fin.val Fin.val v < 3 * (r / 3)) :
    ∃ p ∈ ((Finset.univ.image (krrBlockL (r := r))) ∪
        (Finset.univ.image (krrBlockR (r := r))) :
        Finset (Σ x y : Fin r ⊕ Fin r, (completeBipartiteGraph (Fin r) (Fin r)).Walk x y)),
      v ∈ p.2.2.support := by
  classical
  rcases v with x | y
  · dsimp only [Sum.elim_inl] at hv
    let k : Fin (r / 3) := ⟨x.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    rcases (by omega : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2) with h0 | h1 | h2
    · exact ⟨krrBlockL k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
        (Fin.ext (by dsimp [k]; omega) : x = ⟨3 * k.val, by omega⟩) ▸
          by simp [krrBlockL, krrLRLWalk]⟩
    · exact ⟨krrBlockL k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
        (Fin.ext (by dsimp [k]; omega) : x = ⟨3 * k.val + 1, by omega⟩) ▸
          by simp [krrBlockL, krrLRLWalk]⟩
    · exact ⟨krrBlockR k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
        (Fin.ext (by dsimp [k]; omega) : x = ⟨3 * k.val + 2, by omega⟩) ▸
          by simp [krrBlockR, krrRLRWalk]⟩
  · dsimp only [Sum.elim_inr] at hv
    let k : Fin (r / 3) := ⟨y.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    rcases (by omega : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2) with h0 | h1 | h2
    · exact ⟨krrBlockL k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
        (Fin.ext (by dsimp [k]; omega) : y = ⟨3 * k.val, by omega⟩) ▸
          by simp [krrBlockL, krrLRLWalk]⟩
    · exact ⟨krrBlockR k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
        (Fin.ext (by dsimp [k]; omega) : y = ⟨3 * k.val + 1, by omega⟩) ▸
          by simp [krrBlockR, krrRLRWalk]⟩
    · exact ⟨krrBlockR k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
        (Fin.ext (by dsimp [k]; omega) : y = ⟨3 * k.val + 2, by omega⟩) ▸
          by simp [krrBlockR, krrRLRWalk]⟩

/-- Exact geodesic cover number of the balanced complete bipartite graph `K_{r, r}` (`r ≥ 2`):
`(completeBipartiteGraph (Fin r) (Fin r)).geodesicCoverNum = ⌈(2 : ℚ) / 3 * r⌉₊`. -/
theorem geodesicCoverNum_completeBipartiteGraph_fin (r : ℕ) (hr : 2 ≤ r) :
    (completeBipartiteGraph (Fin r) (Fin r)).geodesicCoverNum = ⌈(2 : ℚ) / 3 * r⌉₊ := by
  classical
  rw [ceil_two_thirds_mul_eq]
  let G := completeBipartiteGraph (Fin r) (Fin r)
  refine le_antisymm ?_ ?_
  · let 𝒞₀ : Finset (Σ u v : Fin r ⊕ Fin r, G.Walk u v) :=
      (Finset.univ.image (krrBlockL (r := r))) ∪ (Finset.univ.image (krrBlockR (r := r)))
    have h𝒞₀_geo : ∀ p ∈ 𝒞₀, p.2.2.IsGeodesic := fun p hp ↦ by
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
      rcases hp with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩
      · exact krrLRLWalk_isGeodesic (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      · exact krrRLRWalk_isGeodesic (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have h𝒞₀_card : 𝒞₀.card ≤ 2 * (r / 3) := (Finset.card_union_le _ _).trans
      ((add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by simp [two_mul]))
    rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h0 | h1 | h2
    · have hcov : G.IsGeodesicCover (𝒞₀ : Set _) := (isGeodesicCover_iff G _).mpr
        ⟨fun p hp ↦ h𝒞₀_geo p hp,
          fun v ↦ krrBlock_covers_lt v (by cases v <;> dsimp <;> omega)⟩
      exact (geodesicCoverNum_le_of_isGeodesicCover hcov).trans (by omega)
    · let a : Fin r := ⟨3 * (r / 3), by omega⟩
      let w : Σ u v : Fin r ⊕ Fin r, G.Walk u v :=
        ⟨.inl a, .inl ⟨0, by omega⟩, krrLRLWalk a ⟨0, by omega⟩ a⟩
      have hcov : G.IsGeodesicCover ((insert w 𝒞₀ : Finset _) : Set _) := by
        refine (isGeodesicCover_iff G _).mpr ⟨?_, fun v ↦ ?_⟩
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp₀
          · exact krrLRLWalk_isGeodesic
              (by intro h; have := congrArg Fin.val h; dsimp [a] at this; omega)
          · exact h𝒞₀_geo p hp₀
        · by_cases hv : Sum.elim Fin.val Fin.val v < 3 * (r / 3)
          · obtain ⟨p, hp, hvp⟩ := krrBlock_covers_lt v hv
            exact ⟨p, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp), hvp⟩
          · refine ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_self w 𝒞₀), ?_⟩
            cases v with
            | inl x =>
              have hx : x = a := Fin.ext (by dsimp [a] at *; omega); simp [hx, w, krrLRLWalk]
            | inr y =>
              have hy : y = a := Fin.ext (by dsimp [a] at *; omega); simp [hy, w, krrLRLWalk]
      have hcard := Finset.card_insert_le w 𝒞₀
      exact (geodesicCoverNum_le_of_isGeodesicCover hcov).trans (by omega)
    · let a₀ : Fin r := ⟨3 * (r / 3), by omega⟩
      let a₁ : Fin r := ⟨3 * (r / 3) + 1, by omega⟩
      let wL : Σ u v : Fin r ⊕ Fin r, G.Walk u v := ⟨.inl a₀, .inl a₁, krrLRLWalk a₀ a₁ a₀⟩
      let wR : Σ u v : Fin r ⊕ Fin r, G.Walk u v := ⟨.inr a₀, .inr a₁, krrRLRWalk a₀ a₁ a₀⟩
      have hcov : G.IsGeodesicCover ((insert wL (insert wR 𝒞₀) : Finset _) : Set _) := by
        refine (isGeodesicCover_iff G _).mpr ⟨?_, fun v ↦ ?_⟩
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact krrLRLWalk_isGeodesic
              (by intro h; have := congrArg Fin.val h; dsimp [a₀, a₁] at this; omega)
          · rcases Finset.mem_insert.mp hp' with rfl | hp₀
            · exact krrRLRWalk_isGeodesic
                (by intro h; have := congrArg Fin.val h; dsimp [a₀, a₁] at this; omega)
            · exact h𝒞₀_geo p hp₀
        · by_cases hv : Sum.elim Fin.val Fin.val v < 3 * (r / 3)
          · obtain ⟨p, hp, hvp⟩ := krrBlock_covers_lt v hv
            exact ⟨p, Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)), hvp⟩
          · cases v with
            | inl x =>
              dsimp only [Sum.elim_inl] at hv
              refine ⟨wL, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
              rcases (by omega : x.val = 3 * (r / 3) ∨ x.val = 3 * (r / 3) + 1) with hx | hx
              · exact (Fin.ext hx : x = a₀) ▸ by simp [wL, krrLRLWalk]
              · exact (Fin.ext hx : x = a₁) ▸ by simp [wL, krrLRLWalk]
            | inr y =>
              dsimp only [Sum.elim_inr] at hv
              refine ⟨wR, Finset.mem_coe.mpr
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ?_⟩
              rcases (by omega : y.val = 3 * (r / 3) ∨ y.val = 3 * (r / 3) + 1) with hy | hy
              · exact (Fin.ext hy : y = a₀) ▸ by simp [wR, krrRLRWalk]
              · exact (Fin.ext hy : y = a₁) ▸ by simp [wR, krrRLRWalk]
      have h1 := Finset.card_insert_le wL (insert wR 𝒞₀)
      have h2' := Finset.card_insert_le wR 𝒞₀
      exact (geodesicCoverNum_le_of_isGeodesicCover hcov).trans (by omega)
  · rw [G.geodesicCoverNum_eq_maximalGeodesicWalks]
    have hne : G.eGeodesicCoverNumOn G.maximalGeodesicWalks Set.univ ≠ ⊤ := by
      rw [← G.eGeodesicCoverNum_eq_maximalGeodesicWalks]; exact G.eGeodesicCoverNum_ne_top_of_finite
    obtain ⟨𝒞, hcard, h𝒞⟩ := exists_finset_card_eq_geodesicCoverNumOn hne
    have hlen : ∀ p ∈ 𝒞, p.2.2.support.toFinset.card ≤ 3 := fun p hp ↦ by
      have h2 := completeBipartiteGraph_isMaximalGeodesic_length_eq_two
        (by simpa using hr) (by simpa using hr) (h𝒞.1 p hp).1
      calc p.2.2.support.toFinset.card ≤ p.2.2.support.length := List.toFinset_card_le _
        _ = p.2.2.length + 1 := p.2.2.length_support
        _ = 3 := by omega
    have huniv : (Finset.univ : Finset (Fin r ⊕ Fin r)) ⊆
        𝒞.biUnion fun p ↦ p.2.2.support.toFinset := fun v _ ↦
      let ⟨p, hp, hvp⟩ := h𝒞.2 v (Set.mem_univ v)
      Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hvp⟩
    have hbound : 2 * r ≤ 3 * G.geodesicCoverNum := calc
      2 * r = Fintype.card (Fin r ⊕ Fin r) := by simp [two_mul]
      _ = (Finset.univ : Finset (Fin r ⊕ Fin r)).card := Finset.card_univ.symm
      _ ≤ (𝒞.biUnion fun p ↦ p.2.2.support.toFinset).card := Finset.card_le_card huniv
      _ ≤ ∑ p ∈ 𝒞, p.2.2.support.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ 𝒞, 3 := Finset.sum_le_sum hlen
      _ = 3 * 𝒞.card := by simp [mul_comm]
      _ = 3 * G.geodesicCoverNum := by rw [hcard, ← G.geodesicCoverNum_eq_maximalGeodesicWalks]
    rw [← G.geodesicCoverNum_eq_maximalGeodesicWalks]; omega

/-- Exact geodesic cover number for any finite balanced complete bipartite graph
`completeBipartiteGraph α β` with `Fintype.card α = Fintype.card β ≥ 2`. -/
theorem geodesicCoverNum_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = Fintype.card β) (hα : 2 ≤ Fintype.card α) :
    (completeBipartiteGraph α β).geodesicCoverNum = ⌈(2 : ℚ) / 3 * Fintype.card α⌉₊ :=
  (completeBipartiteGraphCongr (Fintype.equivFinOfCardEq rfl)
    (Fintype.equivFinOfCardEq hcard.symm)).geodesicCoverNum_eq.trans
    (geodesicCoverNum_completeBipartiteGraph_fin (Fintype.card α) hα)

end CompleteBipartiteGeodesicCover

/-! ### 6. Non-Vacuity `[Nontrivial]` Witnesses -/

section Witnesses

private lemma starThreePath_isGeodesic :
    (Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
      (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil)).IsGeodesic := by
  have h12 : ¬ (starGraph (0 : Fin 3)).Adj 1 2 := by simp [starGraph_adj]
  have hle : (starGraph (0 : Fin 3)).dist 1 2 ≤ 2 := (dist_le (Walk.cons
    (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
    (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil))).trans_eq rfl
  have hpos : 0 < (starGraph (0 : Fin 3)).dist 1 2 :=
    ((connected_starGraph (0 : Fin 3)) 1 2).pos_dist_of_ne (by decide)
  have hne1 : (starGraph (0 : Fin 3)).dist 1 2 ≠ 1 := fun h1 ↦ h12 (dist_eq_one_iff_adj.mp h1)
  rw [Walk.isGeodesic_iff]; change 2 = _; omega

/-- **Positive `[Nontrivial]` geodesic cover witness** on `starGraph (0 : Fin 3)`. -/
theorem isGeodesicCover_starGraph_fin_three_witness :
    Nontrivial (Fin 3) ∧
      (starGraph (0 : Fin 3)).IsGeodesicCover
        {⟨1, 2, Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
          (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil)⟩} ∧
      (starGraph (0 : Fin 3)).geodesicCoverNum = 1 := by
  let p := Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
    (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil)
  have hcov : (starGraph (0 : Fin 3)).IsGeodesicCover {⟨1, 2, p⟩} :=
    (isGeodesicCover_iff _ _).mpr ⟨by rintro q rfl; exact starThreePath_isGeodesic,
      fun v ↦ ⟨⟨1, 2, p⟩, rfl, by fin_cases v <;> simp [p]⟩⟩
  refine ⟨inferInstance, hcov, le_antisymm ?_ (one_le_geodesicCoverNum _)⟩
  simpa using geodesicCoverNum_le_of_isGeodesicCover (𝒞 := {⟨1, 2, p⟩}) (by simpa using hcov)

/-- **Negative `[Nontrivial]` geodesic cover witness** on `starGraph (0 : Fin 3)`. -/
theorem not_isGeodesicCover_starGraph_fin_three_edge :
    Nontrivial (Fin 3) ∧ ¬ (starGraph (0 : Fin 3)).IsGeodesicCover
      {⟨0, 1, Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 1)) Walk.nil⟩} := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨p, hp, h2⟩ := (isGeodesicCover_iff _ _).mp h |>.2 2
  rcases Set.mem_singleton_iff.mp hp with rfl; simp at h2

/-- **Positive `[Nontrivial]` edge geodesic cover witness** on `starGraph (0 : Fin 3)`. -/
theorem isEdgeGeodesicCover_starGraph_fin_three_witness :
    Nontrivial (Fin 3) ∧
      (starGraph (0 : Fin 3)).IsEdgeGeodesicCover
        {⟨1, 2, Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
          (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil)⟩} ∧
      (starGraph (0 : Fin 3)).edgeGeodesicCoverNum = 1 := by
  let p := Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
    (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil)
  have hcov : (starGraph (0 : Fin 3)).IsEdgeGeodesicCover {⟨1, 2, p⟩} := by
    refine (isEdgeGeodesicCover_iff _ _).mpr
      ⟨by rintro q rfl; exact starThreePath_isGeodesic, fun e he ↦ ?_⟩
    induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet, starGraph_adj] at he; refine ⟨⟨1, 2, p⟩, rfl, ?_⟩
      rcases he with ⟨_, rfl | rfl⟩
      · rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl <;> simp [p, Sym2.eq_swap]
      · rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl <;> simp [p, Sym2.eq_swap]
  refine ⟨inferInstance, hcov, le_antisymm ?_ (le_edgeGeodesicCoverNum _ fun 𝒞 h𝒞 ↦ ?_)⟩
  · simpa using edgeGeodesicCoverNum_le_of_isEdgeGeodesicCover
      (𝒞 := {⟨1, 2, p⟩}) (by simpa using hcov)
  · obtain ⟨q, hq, -⟩ := h𝒞.2 s(0, 1) (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 1))
    exact Finset.card_pos.mpr ⟨q, hq⟩

/-- **Negative `[Nontrivial]` edge geodesic cover witness** on `starGraph (0 : Fin 3)`. -/
theorem not_isEdgeGeodesicCover_starGraph_fin_three_edge :
    Nontrivial (Fin 3) ∧ ¬ (starGraph (0 : Fin 3)).IsEdgeGeodesicCover
      {⟨0, 1, Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 1)) Walk.nil⟩} := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨p, hp, hmem⟩ := h.2 s(0, 2) (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2))
  rcases Set.mem_singleton_iff.mp hp with rfl; simp at hmem

/-- **Positive `[Nontrivial]` edge geodesic partition witness** on `starGraph (0 : Fin 3)`. -/
theorem isEdgeGeodesicPartition_starGraph_fin_three_witness :
    Nontrivial (Fin 3) ∧
      (starGraph (0 : Fin 3)).IsEdgeGeodesicPartition
        {⟨1, 2, Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
          (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil)⟩} ∧
      (starGraph (0 : Fin 3)).edgeGeodesicPartitionNum = 1 := by
  have hcov := isEdgeGeodesicCover_starGraph_fin_three_witness.2.1
  let p := Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
    (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil)
  have hpart : (starGraph (0 : Fin 3)).IsEdgeGeodesicPartition {⟨1, 2, p⟩} :=
    ⟨by rintro q rfl; exact ⟨hcov.1 ⟨1, 2, p⟩ rfl, by decide⟩, hcov.2, Set.pairwise_singleton _ _⟩
  refine ⟨inferInstance, hpart, le_antisymm ?_ ?_⟩
  · simpa using edgeGeodesicPartitionNum_le_of_isEdgeGeodesicPartition
      (𝒞 := {⟨1, 2, p⟩}) (by simpa using hpart)
  · calc 1 = (starGraph (0 : Fin 3)).edgeGeodesicCoverNum :=
        isEdgeGeodesicCover_starGraph_fin_three_witness.2.2.symm
      _ ≤ (starGraph (0 : Fin 3)).edgeGeodesicPartitionNum :=
        edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum _

/-- **Negative `[Nontrivial]` edge geodesic partition witness** on `starGraph (0 : Fin 3)`. -/
theorem not_isEdgeGeodesicPartition_starGraph_fin_three_overlap :
    Nontrivial (Fin 3) ∧
      (starGraph (0 : Fin 3)).IsEdgeGeodesicCover
        {⟨0, 1, Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 1)) Walk.nil⟩,
         ⟨1, 2, Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
          (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil)⟩} ∧
      ¬ (starGraph (0 : Fin 3)).IsEdgeGeodesicPartition
        {⟨0, 1, Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 1)) Walk.nil⟩,
         ⟨1, 2, Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
          (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil)⟩} := by
  have hcov1 := isEdgeGeodesicCover_starGraph_fin_three_witness.2.1
  let p₁ : Σ u v : Fin 3, (starGraph (0 : Fin 3)).Walk u v :=
    ⟨0, 1, Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 1)) Walk.nil⟩
  let p₂ : Σ u v : Fin 3, (starGraph (0 : Fin 3)).Walk u v :=
    ⟨1, 2, Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
      (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil)⟩
  have hcov : (starGraph (0 : Fin 3)).IsEdgeGeodesicCover {p₁, p₂} := by
    refine ⟨?_, fun e he ↦ let ⟨q, hq, heq⟩ := hcov1.2 e he; ⟨q, Set.mem_insert_of_mem _ hq, heq⟩⟩
    rintro q (rfl | hq)
    · exact Walk.isGeodesic_cons_nil _
    · exact hcov1.1 q hq
  refine ⟨inferInstance, hcov, fun hpart ↦ ?_⟩
  have hne : p₁ ≠ p₂ := by intro h; have := congrArg Sigma.fst h; simp [p₁, p₂] at this
  have he₁ : s(0, 1) ∈ p₁.2.2.edges := by simp [p₁]
  have he₂ : s(0, 1) ∈ p₂.2.2.edges := by simp [p₂, Sym2.eq_swap]
  exact hpart.2.2 (Set.mem_insert p₁ _) (Set.mem_insert_of_mem _ (Set.mem_singleton p₂)) hne he₁ he₂

private lemma k22FourCycle_isIsometricCycle :
    (Walk.cons (v := (.inr 0 : Fin 2 ⊕ Fin 2)) (by simp)
      (Walk.cons (v := (.inl 1 : Fin 2 ⊕ Fin 2)) (by simp)
        (Walk.cons (v := (.inr 1 : Fin 2 ⊕ Fin 2)) (by simp)
          (Walk.cons (v := (.inl 0 : Fin 2 ⊕ Fin 2)) (by simp) Walk.nil))) :
      (completeBipartiteGraph (Fin 2) (Fin 2)).Walk (.inl 0) (.inl 0)).IsIsometricCycle := by
  let c : (completeBipartiteGraph (Fin 2) (Fin 2)).Walk (.inl 0) (.inl 0) :=
    Walk.cons (v := .inr 0) (by simp) (Walk.cons (v := .inl 1) (by simp)
      (Walk.cons (v := .inr 1) (by simp) (Walk.cons (v := .inl 0) (by simp) Walk.nil)))
  refine ⟨⟨⟨by rw [Walk.isTrail_def]; decide, by simp⟩, by simp⟩, ?_⟩
  intro i j hij hj; have hlen : c.length = 4 := rfl; rw [hlen] at hj ⊢
  have hi : i ≤ 4 := hij.trans hj
  interval_cases i <;> interval_cases j <;>
    simp [dist_completeBipartiteGraph_inl_inl_of_ne, dist_completeBipartiteGraph_inr_inr_of_ne]

private lemma k22FourCycle_covers_edges :
    (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet ⊆
      (Walk.cons (v := (.inr 0 : Fin 2 ⊕ Fin 2)) (by simp)
        (Walk.cons (v := (.inl 1 : Fin 2 ⊕ Fin 2)) (by simp)
          (Walk.cons (v := (.inr 1 : Fin 2 ⊕ Fin 2)) (by simp)
            (Walk.cons (v := (.inl 0 : Fin 2 ⊕ Fin 2)) (by simp) Walk.nil))) :
        (completeBipartiteGraph (Fin 2) (Fin 2)).Walk (.inl 0) (.inl 0)).edgeSet := by
  intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, completeBipartiteGraph_adj] at he; rw [Walk.mem_edgeSet]
    cases u with
    | inl a => cases v with
      | inl _ => simp at he
      | inr b => fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
    | inr b => cases v with
      | inl a => fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
      | inr _ => simp at he

/-- **Positive `[Nontrivial]` geodesic cover witness** on `K_{2, 2}`. -/
theorem isGeodesicCover_completeBipartiteGraph_two_witness :
    Nontrivial (Fin 2 ⊕ Fin 2) ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsGeodesicCover
        {⟨.inl 0, .inl 1, Walk.cons (v := .inr 0) (by simp)
            (Walk.cons (v := .inl 1) (by simp) Walk.nil)⟩,
         ⟨.inr 0, .inr 1, Walk.cons (v := .inl 0) (by simp)
            (Walk.cons (v := .inr 1) (by simp) Walk.nil)⟩} ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).geodesicCoverNum = 2 := by
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  let pL : G.Walk (.inl 0) (.inl 1) :=
    Walk.cons (v := .inr 0) (by simp [G]) (Walk.cons (v := .inl 1) (by simp [G]) Walk.nil)
  let pR : G.Walk (.inr 0) (.inr 1) :=
    Walk.cons (v := .inl 0) (by simp [G]) (Walk.cons (v := .inr 1) (by simp [G]) Walk.nil)
  refine ⟨inferInstance, (isGeodesicCover_iff _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · rintro q (rfl | hq)
    · rw [Walk.isGeodesic_iff, dist_completeBipartiteGraph_inl_inl_of_ne (by decide)]; rfl
    · rcases Set.mem_singleton_iff.mp hq with rfl
      rw [Walk.isGeodesic_iff, dist_completeBipartiteGraph_inr_inr_of_ne (by decide)]; rfl
  · rintro (a | b)
    · exact ⟨⟨.inl 0, .inl 1, pL⟩, Set.mem_insert _ _, by fin_cases a <;> simp [pL]⟩
    · exact ⟨⟨.inr 0, .inr 1, pR⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _),
        by fin_cases b <;> simp [pR]⟩
  · have h2 := geodesicCoverNum_completeBipartiteGraph_fin 2 (by decide)
    rwa [ceil_two_thirds_mul_eq] at h2

/-- **Negative `[Nontrivial]` geodesic cover witness** on `K_{2, 2}`. -/
theorem not_isGeodesicCover_completeBipartiteGraph_two_singleton :
    Nontrivial (Fin 2 ⊕ Fin 2) ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsGeodesicCover
        {⟨.inl 0, .inl 1, Walk.cons (v := .inr 0) (by simp)
            (Walk.cons (v := .inl 1) (by simp) Walk.nil)⟩} := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨p, hp, hmem⟩ := (isGeodesicCover_iff _ _).mp h |>.2 (.inr 1)
  rcases Set.mem_singleton_iff.mp hp with rfl; simp at hmem

private lemma k22_dist_le_two (u v : Fin 2 ⊕ Fin 2) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).dist u v ≤ 2 := by
  rcases u with a | b <;> rcases v with a' | b'
  · by_cases h : a = a'; · subst h; simp
    · rw [dist_completeBipartiteGraph_inl_inl_of_ne h]
  · rw [dist_completeBipartiteGraph_inl_inr]; omega
  · rw [dist_completeBipartiteGraph_inr_inl]; omega
  · by_cases h : b = b'; · subst h; simp
    · rw [dist_completeBipartiteGraph_inr_inr_of_ne h]

/-- **Positive `[Nontrivial]` edge geodesic partition witness** on `K_{2, 2}` via even isometric
cycle splitting: `edgeGeodesicCoverNum = 2` and `edgeGeodesicPartitionNum = 2`. -/
theorem isEdgeGeodesicPartition_completeBipartiteGraph_two_witness :
    Nontrivial (Fin 2 ⊕ Fin 2) ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsEdgeGeodesicPartition
        {⟨.inl 0, .inl 1, Walk.cons (v := .inr 0) (by simp)
            (Walk.cons (v := .inl 1) (by simp) Walk.nil)⟩,
         ⟨.inl 1, .inl 0, Walk.cons (v := .inr 1) (by simp)
            (Walk.cons (v := .inl 0) (by simp) Walk.nil)⟩} ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).edgeGeodesicCoverNum = 2 ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).edgeGeodesicPartitionNum = 2 := by
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  let _ := Fintype.ofFinite G.edgeSet
  let p₁ : Σ u v : Fin 2 ⊕ Fin 2, G.Walk u v :=
    ⟨.inl 0, .inl 1, Walk.cons (v := .inr 0) (by simp [G])
      (Walk.cons (v := .inl 1) (by simp [G]) Walk.nil)⟩
  let p₂ : Σ u v : Fin 2 ⊕ Fin 2, G.Walk u v :=
    ⟨.inl 1, .inl 0, Walk.cons (v := .inr 1) (by simp [G])
      (Walk.cons (v := .inl 0) (by simp [G]) Walk.nil)⟩
  have hpart : G.IsEdgeGeodesicPartition {p₁, p₂} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro p (rfl | hp)
      · exact ⟨by rw [Walk.isGeodesic_iff,
          dist_completeBipartiteGraph_inl_inl_of_ne (by decide)]; rfl, by decide⟩
      · rcases Set.mem_singleton_iff.mp hp with rfl
        exact ⟨by rw [Walk.isGeodesic_iff,
          dist_completeBipartiteGraph_inl_inl_of_ne (by decide)]; rfl, by decide⟩
    · intro e he
      rcases List.mem_cons.mp (Walk.mem_edgeSet.mp (k22FourCycle_covers_edges he)) with
        rfl | h1
      · exact ⟨p₁, Set.mem_insert _ _, by simp [p₁]⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨p₁, Set.mem_insert _ _, by simp [p₁]⟩
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact ⟨p₂, Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp [p₂]⟩
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact ⟨p₂, Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp [p₂]⟩
            · simp at h4
    · rw [Set.pairwise_pair]; intro _
      refine ⟨fun e he1 he2 ↦ ?_, fun e he1 he2 ↦ ?_⟩
      · have h1 : e = s(.inl 0, .inr 0) ∨ e = s(.inr 0, .inl 1) := by simpa [p₁] using he1
        rcases h1 with rfl | rfl <;> simp [p₂] at he2
      · have h1 : e = s(.inl 1, .inr 1) ∨ e = s(.inr 1, .inl 0) := by simpa [p₂] using he1
        rcases h1 with rfl | rfl <;> simp [p₁] at he2
  have hpart_le : G.edgeGeodesicPartitionNum ≤ 2 := by
    refine edgeGeodesicPartitionNum_le_two_mul_of_cycle_partition
      (fun _ : Fin 1 ↦ (.inl 0 : Fin 2 ⊕ Fin 2)) _
      (fun _ ↦ k22FourCycle_isIsometricCycle) (fun _ ↦ ⟨2, rfl⟩)
      (fun i j hij ↦ (hij (Fin.ext (by omega))).elim)
      (fun e he ↦ Set.mem_iUnion.mpr ⟨0, k22FourCycle_covers_edges he⟩)
  have hle_cov : 2 ≤ G.edgeGeodesicCoverNum := by
    refine le_edgeGeodesicCoverNum G fun 𝒞 h𝒞 ↦ ?_
    let E : (Σ u v : Fin 2 ⊕ Fin 2, G.Walk u v) → Finset (Sym2 (Fin 2 ⊕ Fin 2)) :=
      fun p ↦ p.2.2.edges.toFinset
    have hlen : ∀ p ∈ 𝒞, (E p).card ≤ 2 := fun p hp ↦ (List.toFinset_card_le _).trans
      (by simpa [Walk.length_edges, Walk.isGeodesic_iff.mp (h𝒞.1 p hp)] using
        k22_dist_le_two p.1 p.2.1)
    have huniv : G.edgeFinset ⊆ 𝒞.biUnion E := fun e he ↦
      let ⟨p, hp, hep⟩ := h𝒞.2 e (mem_edgeFinset.mp he)
      Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hep⟩
    have hcard_edges : G.edgeFinset.card = 4 := by
      have heq : G.edgeFinset =
          {s(.inl 0, .inr 0), s(.inl 0, .inr 1), s(.inl 1, .inr 0), s(.inl 1, .inr 1)} := by
        ext e; induction e using Sym2.ind with | _ u v =>
          rcases u with a | b <;> rcases v with a' | b'
          · simp [G]
          · fin_cases a <;> fin_cases b' <;> simp [G]
          · fin_cases b <;> fin_cases a' <;> simp [G, Sym2.eq_swap]
          · simp [G]
      rw [heq]; decide
    have hmul : 4 ≤ 2 * 𝒞.card := calc
      4 = G.edgeFinset.card := hcard_edges.symm
      _ ≤ (𝒞.biUnion E).card := Finset.card_le_card huniv
      _ ≤ ∑ p ∈ 𝒞, (E p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ 𝒞, 2 := Finset.sum_le_sum hlen
      _ = 2 * 𝒞.card := by simp [mul_comm]
    omega
  have hcov_eq : G.edgeGeodesicCoverNum = 2 :=
    le_antisymm ((edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum G).trans hpart_le) hle_cov
  have hpart_eq : G.edgeGeodesicPartitionNum = 2 := le_antisymm hpart_le (by
    calc 2 = G.edgeGeodesicCoverNum := hcov_eq.symm
      _ ≤ G.edgeGeodesicPartitionNum := G.edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum)
  exact ⟨inferInstance, hpart, hcov_eq, hpart_eq⟩

/-- **Negative `[Nontrivial]` edge geodesic cover witness** on `K_{2, 2}`. -/
theorem not_isEdgeGeodesicCover_completeBipartiteGraph_two_singleton :
    Nontrivial (Fin 2 ⊕ Fin 2) ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsEdgeGeodesicCover
        {⟨.inl 0, .inl 1, Walk.cons (v := .inr 0) (by simp)
            (Walk.cons (v := .inl 1) (by simp) Walk.nil)⟩} := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨p, hp, hmem⟩ := h.2 s(.inl 1, .inr 1) (by simp)
  rcases Set.mem_singleton_iff.mp hp with rfl; simp at hmem

/-- **Negative `[Nontrivial]` edge geodesic partition witness** on `K_{2, 2}`. -/
theorem not_isEdgeGeodesicPartition_completeBipartiteGraph_two_overlap :
    Nontrivial (Fin 2 ⊕ Fin 2) ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsEdgeGeodesicCover
        {⟨.inl 0, .inr 0, Walk.cons (v := .inr 0) (by simp) Walk.nil⟩,
         ⟨.inl 0, .inl 1, Walk.cons (v := .inr 0) (by simp)
            (Walk.cons (v := .inl 1) (by simp) Walk.nil)⟩,
         ⟨.inl 1, .inl 0, Walk.cons (v := .inr 1) (by simp)
            (Walk.cons (v := .inl 0) (by simp) Walk.nil)⟩} ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsEdgeGeodesicPartition
        {⟨.inl 0, .inr 0, Walk.cons (v := .inr 0) (by simp) Walk.nil⟩,
         ⟨.inl 0, .inl 1, Walk.cons (v := .inr 0) (by simp)
            (Walk.cons (v := .inl 1) (by simp) Walk.nil)⟩,
         ⟨.inl 1, .inl 0, Walk.cons (v := .inr 1) (by simp)
            (Walk.cons (v := .inl 0) (by simp) Walk.nil)⟩} := by
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  let p₀ : Σ u v : Fin 2 ⊕ Fin 2, G.Walk u v :=
    ⟨.inl 0, .inr 0, Walk.cons (v := .inr 0) (by simp [G]) Walk.nil⟩
  let p₁ : Σ u v : Fin 2 ⊕ Fin 2, G.Walk u v :=
    ⟨.inl 0, .inl 1, Walk.cons (v := .inr 0) (by simp [G])
      (Walk.cons (v := .inl 1) (by simp [G]) Walk.nil)⟩
  let p₂ : Σ u v : Fin 2 ⊕ Fin 2, G.Walk u v :=
    ⟨.inl 1, .inl 0, Walk.cons (v := .inr 1) (by simp [G])
      (Walk.cons (v := .inl 0) (by simp [G]) Walk.nil)⟩
  have hpart := isEdgeGeodesicPartition_completeBipartiteGraph_two_witness.2.1
  have hcov : G.IsEdgeGeodesicCover {p₀, p₁, p₂} := by
    refine ⟨?_, fun e he ↦ let ⟨q, hq, heq⟩ := hpart.2.1 e he; ⟨q, Set.mem_insert_of_mem _ hq, heq⟩⟩
    rintro q (rfl | hq)
    · have h00 : G.Adj (.inl 0) (.inr 0) := by simp [G]
      exact Walk.isGeodesic_cons_nil h00
    · exact hpart.isEdgeGeodesicCover.1 q hq
  refine ⟨inferInstance, hcov, fun hbad ↦ ?_⟩
  have hne : p₀ ≠ p₁ := by
    intro h; have := congrArg Sigma.fst (eq_of_heq (Sigma.ext_iff.mp h).2); simp [p₀, p₁] at this
  have he₀ : s(.inl 0, .inr 0) ∈ p₀.2.2.edges := by simp [p₀]
  have he₁ : s(.inl 0, .inr 0) ∈ p₁.2.2.edges := by simp [p₁]
  exact hbad.2.2 (Set.mem_insert p₀ _) (Set.mem_insert_of_mem _ (Set.mem_insert p₁ _)) hne he₀ he₁

end Witnesses

end SimpleGraph
