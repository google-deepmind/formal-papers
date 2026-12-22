module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Cables

import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Models

/-!
# Edge Shrinking on Surface Triangulations

Combinatorial edge shrinking (`edgeShrink`) on `AbstractSimplicialComplex`, the non-colliding
and shrinkability predicates (`IsNonCollidingShrink`, `IsShrinkableClosed`,
`IsShrinkableOncePunctured`), face-count and Euler characteristic formulas under `edgeShrink`,
vertex-link preservation lemmas away from the contracted edge, and nontrivial positive and
negative separation witnesses.

## Main declarations

- `AbstractSimplicialComplex.edgeShrinkMap`, `AbstractSimplicialComplex.edgeShrink`,
  `AbstractSimplicialComplex.IsNonCollidingShrink`,
  `AbstractSimplicialComplex.IsShrinkableClosed`,
  `AbstractSimplicialComplex.IsShrinkableOncePunctured`.
- `AbstractSimplicialComplex.edgeShrink_faceCount_one`,
  `AbstractSimplicialComplex.edgeShrink_faceCount_two`,
  `AbstractSimplicialComplex.edgeShrink_eulerChar_eq_iff`.
- `AbstractSimplicialComplex.edgeShrink_deg_val`,
  `AbstractSimplicialComplex.edgeShrink_vertexLink_isPure_one`,
  `AbstractSimplicialComplex.edgeShrink_link_ne`.
- `AbstractSimplicialComplex.exists_isNonCollidingShrink_and_not_fin_four`,
  `AbstractSimplicialComplex.exists_isShrinkableClosed_and_not`,
  `AbstractSimplicialComplex.exists_isShrinkableOncePunctured_and_not`.
-/

public section

namespace AbstractSimplicialComplex

/-! ### 1. Graph, link, and boundary helpers -/

section Helpers

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

private lemma triple_swap12 [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {b, a, c} := by ext; simp [or_left_comm]

private lemma triple_swap23 [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {a, c, b} := by ext; simp [or_comm]

private lemma triple_swap13 [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {c, b, a} := by ext; simp [or_comm, or_left_comm]

private lemma triple_rot [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {b, c, a} := by ext; simp [or_comm, or_left_comm]

private lemma triple_rot2 [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {c, a, b} := by ext; simp [or_comm, or_left_comm]

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma exists_third_of_card_three [DecidableEq ι] {a b : ι} {σ : Finset ι}
    (hab : a ≠ b) (hsub : ({a, b} : Finset ι) ⊆ σ) (hcard : σ.card = 3) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset ι) = σ := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab] :
      (σ \ {a, b}).card = 1)
  obtain ⟨hcσ, hcnot⟩ := Finset.mem_sdiff.mp (hc.symm ▸ Finset.mem_singleton_self c)
  have hca : c ≠ a := fun h ↦ hcnot (by simp [h])
  have hcb : c ≠ b := fun h ↦ hcnot (by simp [h])
  refine ⟨c, hca, hcb, Finset.eq_of_subset_of_card_le ?_
    (by rw [hcard, card_triple hab hca.symm hcb.symm])⟩
  rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
  exact ⟨hsub.1, hsub.2, hcσ⟩

private lemma adj_of_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b)
    (h : ({a, b, c} : Finset ι) ∈ K) : K.oneSkeleton.Adj a b :=
  oneSkeleton_adj.mpr ⟨hab, (K.isRelLowerSet_faces h).2
    (Finset.insert_subset_iff.mpr ⟨by simp, Finset.singleton_subset_iff.mpr (by simp)⟩)
    (Finset.insert_nonempty a {b})⟩

/-- A pre-abstract simplicial complex whose faces all have cardinality at most `2` and whose
vertices each have a neighbor in the `1`-skeleton is pure of dimension `1`. -/
theorem isPure_one_of_card_le_two {L : PreAbstractSimplicialComplex ι}
    (hle : ∀ σ ∈ L, σ.card ≤ 2) (hdeg : ∀ v ∈ L.vertices, ∃ w, L.oneSkeleton.Adj v w) :
    L.IsPure 1 := by
  classical
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  have hpos : 0 < σ.card := Finset.card_pos.mpr (L.isRelLowerSet_faces hσ).1
  have hle2 := hle σ hσ
  by_cases h2 : σ.card = 2
  · exact ⟨σ, hσ, Finset.Subset.refl σ, h2⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : σ.card = 1)
    obtain ⟨w, hvw⟩ := hdeg v (PreAbstractSimplicialComplex.mem_vertices.mpr hσ)
    obtain ⟨hne, hmem⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp hvw
    exact ⟨{v, w}, hmem, Finset.singleton_subset_iff.mpr (by simp), Finset.card_pair hne⟩

/-- In a surface triangulation, adjacency in the `1`-skeleton of the pseudomanifold boundary
coincides with `IsBoundaryEdge`. -/
theorem IsSurfaceTriangulation.boundary_oneSkeleton_adj_iff (hK : K.IsSurfaceTriangulation)
    {u v : ι} : (K.pseudomanifoldBoundary 2).oneSkeleton.Adj u v ↔ K.IsBoundaryEdge u v := by
  classical
  have _ := hK.finite
  rw [PreAbstractSimplicialComplex.oneSkeleton_adj,
    ← pseudomanifoldBoundary_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff,
    isBoundaryEdge_iff_isBoundaryRidge]
  refine ⟨fun ⟨huv, _, ρ, hρ, hsub⟩ ↦ (Finset.eq_of_subset_of_card_le hsub
      (by rw [(PreAbstractSimplicialComplex.isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ).1).2,
        Finset.card_pair huv])) ▸ hρ,
    fun h ↦ ⟨fun heq ↦ by
      have hc := (PreAbstractSimplicialComplex.isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp h).1).2
      subst heq; simp at hc, Finset.insert_nonempty u {v}, {u, v}, h, Finset.Subset.refl _⟩⟩

/-- In a surface triangulation, the vertices of the pseudomanifold boundary coincide with
`IsBoundaryVertex`. -/
theorem IsSurfaceTriangulation.mem_vertices_boundary_iff (hK : K.IsSurfaceTriangulation)
    {v : ι} : v ∈ (K.pseudomanifoldBoundary 2).vertices ↔ K.IsBoundaryVertex v := by
  classical
  rw [PreAbstractSimplicialComplex.mem_vertices,
    ← pseudomanifoldBoundary_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff]; constructor
  · rintro ⟨_, ρ, hρ, hsub⟩
    obtain ⟨hρr, hinc1⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ
    obtain ⟨hρK, hρc⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρr
    have hvρ : v ∈ ρ := Finset.singleton_subset_iff.mp hsub
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem hvρ, hρc] : (ρ.erase v).card = 1)
    have huρ := Finset.mem_of_mem_erase (hu.symm ▸ Finset.mem_singleton_self u)
    have huv := Finset.ne_of_mem_erase (hu.symm ▸ Finset.mem_singleton_self u)
    have hρeq : ({v, u} : Finset ι) = ρ := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hvρ, huρ]) (by rw [hρc, Finset.card_pair huv.symm])
    have hdeg1 : ({w : ι | (K.vertexLink v).oneSkeleton.Adj u w}).encard = 1 := by
      rw [encard_neighbors_vertexLink_eq_incidentFacets huv.symm, hρeq]; exact hinc1
    exact isBoundaryVertex_iff.mpr ((hK.vertexLink_isLinkCycle_or_isLinkPath v).resolve_left
      fun hc ↦ absurd (hdeg1.symm.trans (hc.encard_neighbors_eq_two
        (mem_vertices_vertexLink_iff.mpr (oneSkeleton_adj.mpr ⟨huv.symm, hρeq ▸ hρK⟩))))
        (by decide))
  · intro hbv
    obtain ⟨hfin, -, -, -, -, hdeg1_c⟩ :=
      PreAbstractSimplicialComplex.isLinkPath_iff.mp (isBoundaryVertex_iff.mp hbv)
    obtain ⟨u, hu, hdeg1⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hdeg1_c]; decide)
    obtain ⟨hvu, hedge⟩ := oneSkeleton_adj.mp (mem_vertices_vertexLink_iff.mp hu)
    refine ⟨Finset.singleton_nonempty v, {v, u},
      PreAbstractSimplicialComplex.isBoundaryRidge_iff.mpr
        ⟨PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hedge, Finset.card_pair hvu⟩, ?_⟩,
      Finset.singleton_subset_iff.mpr (by simp)⟩
    rw [← encard_neighbors_vertexLink_eq_incidentFacets hvu,
      ← (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfin u).cast_ncard_eq, hdeg1]
    rfl

/-- An interior vertex of a surface triangulation is not incident to any boundary edge. -/
theorem IsSurfaceTriangulation.not_isBoundaryEdge_of_isInteriorVertex
    (hK : K.IsSurfaceTriangulation) {p w : ι} (hp : K.IsInteriorVertex p)
    (hw : K.IsBoundaryEdge p w) : False :=
  hp.not_isBoundaryVertex (hK.mem_vertices_boundary_iff.mp
    (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
      (hK.boundary_oneSkeleton_adj_iff.mpr hw).symm))

/-- An edge `{u, v}` of a surface triangulation is a boundary edge iff `v` has degree `1` in
`K.vertexLink u`. -/
theorem IsSurfaceTriangulation.isBoundaryEdge_iff_link_deg_one (hK : K.IsSurfaceTriangulation)
    {u v : ι} (huv : K.oneSkeleton.Adj u v) :
    K.IsBoundaryEdge u v ↔ ({w : ι | (K.vertexLink u).oneSkeleton.Adj v w}).ncard = 1 := by
  classical
  have _ : Finite ι := hK.finite
  rw [isBoundaryEdge_iff_isBoundaryRidge, PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    PreAbstractSimplicialComplex.isRidge_iff,
    ← encard_neighbors_vertexLink_eq_incidentFacets huv.ne, ← (Set.toFinite _).cast_ncard_eq]
  have h1 : ({u, v} : Finset ι) ∈ K ∧ ({u, v} : Finset ι).card = 2 :=
    ⟨(oneSkeleton_adj.mp huv).2, Finset.card_pair huv.ne⟩
  exact ⟨fun ⟨_, h⟩ ↦ Nat.cast_injective (R := ℕ∞) h, fun h ↦ ⟨h1, by exact_mod_cast h⟩⟩

/-- In a surface triangulation, every vertex `v` in `K.vertexLink u` has link degree `1` or `2`. -/
theorem IsSurfaceTriangulation.link_deg_one_or_two (hK : K.IsSurfaceTriangulation) {u v : ι}
    (huv : K.oneSkeleton.Adj u v) :
    ({w : ι | (K.vertexLink u).oneSkeleton.Adj v w}).ncard = 1 ∨
      ({w : ι | (K.vertexLink u).oneSkeleton.Adj v w}).ncard = 2 := by
  rcases hK.vertexLink_isLinkCycle_or_isLinkPath u with hc | hp
  · exact Or.inr ((PreAbstractSimplicialComplex.isLinkCycle_iff.mp hc).2.2.2.2 v
      (mem_vertices_vertexLink_iff.mpr huv))
  · exact (PreAbstractSimplicialComplex.isLinkPath_iff.mp hp).2.2.2.2.1 v
      (mem_vertices_vertexLink_iff.mpr huv)

/-- Every edge `{a, b}` of a surface triangulation lies in either a unique facial triangle
(when `{a, b}` is a boundary edge) or exactly two distinct facial triangles (when `{a, b}` is
an interior edge). -/
theorem IsSurfaceTriangulation.exists_facial_neighbors [DecidableEq ι]
    (hK : K.IsSurfaceTriangulation) {a b : ι} (hadj : K.oneSkeleton.Adj a b) :
    (K.IsBoundaryEdge a b ∧ ∃ u, u ≠ a ∧ u ≠ b ∧ ({a, b, u} : Finset ι) ∈ K ∧
      ∀ z, z ≠ a → z ≠ b → ({a, b, z} : Finset ι) ∈ K → z = u) ∨
    (¬ K.IsBoundaryEdge a b ∧ ∃ u w, u ≠ w ∧ u ≠ a ∧ u ≠ b ∧ w ≠ a ∧ w ≠ b ∧
      ({a, b, u} : Finset ι) ∈ K ∧ ({a, b, w} : Finset ι) ∈ K ∧
      ∀ z, z ≠ a → z ≠ b → ({a, b, z} : Finset ι) ∈ K → z = u ∨ z = w) := by
  have _ : Finite ι := hK.finite
  rcases hK.link_deg_one_or_two hadj with h1 | h2
  · left; refine ⟨(hK.isBoundaryEdge_iff_link_deg_one hadj).mpr h1, ?_⟩
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp h1
    obtain ⟨hbu, _, hau, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp
      (show u ∈ {w | (K.vertexLink a).oneSkeleton.Adj b w} by rw [hu]; simp)
    exact ⟨u, hau.symm, hbu.symm, hmem, fun z hza hzb hzm ↦
      Set.mem_singleton_iff.mp
        (hu ▸ oneSkeleton_vertexLink_adj_iff.mpr ⟨hzb.symm, hadj.ne, hza.symm, hzm⟩)⟩
  · right
    refine ⟨fun hbe ↦ by have := (hK.isBoundaryEdge_iff_link_deg_one hadj).mp hbe; omega, ?_⟩
    obtain ⟨u, w, huw, hpair⟩ := Set.ncard_eq_two.mp h2
    obtain ⟨hbu, _, hau, hmu⟩ := oneSkeleton_vertexLink_adj_iff.mp
      (show u ∈ {x | (K.vertexLink a).oneSkeleton.Adj b x} by rw [hpair]; simp)
    obtain ⟨hbw, _, haw, hmw⟩ := oneSkeleton_vertexLink_adj_iff.mp
      (show w ∈ {x | (K.vertexLink a).oneSkeleton.Adj b x} by rw [hpair]; simp)
    exact ⟨u, w, huw, hau.symm, hbu.symm, haw.symm, hbw.symm, hmu, hmw, fun z hza hzb hzm ↦
      (hpair ▸ oneSkeleton_vertexLink_adj_iff.mpr ⟨hzb.symm, hadj.ne, hza.symm, hzm⟩ :
        z ∈ ({u, w} : Set ι)).elim Or.inl (fun h ↦ Or.inr (Set.mem_singleton_iff.mp h))⟩

private lemma natCard_ne_add_one [Finite ι] (b : ι) :
    Nat.card {y : ι // y ≠ b} + 1 = Nat.card ι := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_option, Fintype.card_congr (Equiv.optionSubtypeNe b)]

end Helpers

/-! ### 2. Edge shrinking and shrinkability predicates -/

section EdgeShrinkDefs

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- Vertex contraction map sending `b` to `⟨a, hab⟩` and fixing every other vertex `x ≠ b`. -/
noncomputable def edgeShrinkMap (a b : ι) (hab : a ≠ b) (x : ι) : {y : ι // y ≠ b} := by
  classical exact if h : x = b then ⟨a, hab⟩ else ⟨x, h⟩

theorem edgeShrinkMap_def (a b : ι) (hab : a ≠ b) (x : ι) :
    edgeShrinkMap a b hab x =
      @dite _ (x = b) (Classical.propDecidable _) (fun _ ↦ ⟨a, hab⟩) (fun h ↦ ⟨x, h⟩) := by rfl

@[simp, grind =]
theorem edgeShrinkMap_right (a b : ι) (hab : a ≠ b) :
    edgeShrinkMap a b hab b = ⟨a, hab⟩ := by classical simp [edgeShrinkMap]

@[simp, grind =]
theorem edgeShrinkMap_of_ne {a b x : ι} (hab : a ≠ b) (hx : x ≠ b) :
    edgeShrinkMap a b hab x = ⟨x, hx⟩ := by classical simp [edgeShrinkMap, hx]

@[simp high, grind =]
theorem edgeShrinkMap_left (a b : ι) (hab : a ≠ b) :
    edgeShrinkMap a b hab a = ⟨a, hab⟩ := edgeShrinkMap_of_ne hab hab

/-- Characterization of fibers of `edgeShrinkMap a b hab`. -/
theorem edgeShrinkMap_eq_iff {a b x : ι} (hab : a ≠ b) (y : {z : ι // z ≠ b}) :
    edgeShrinkMap a b hab x = y ↔ x = y.val ∨ (x = b ∧ y.val = a) := by
  by_cases hxb : x = b
  · subst hxb; simp [Subtype.ext_iff, eq_comm, y.property.symm]
  · simp [hxb, Subtype.ext_iff]

/-- Away from the contracted vertex `⟨a, hab⟩`, `edgeShrinkMap` is injective onto `x.1`. -/
theorem eq_of_edgeShrinkMap_eq_ne {a b u : ι} {hab : a ≠ b} {x : {y : ι // y ≠ b}}
    (hx : x ≠ ⟨a, hab⟩) (h : edgeShrinkMap a b hab u = x) : u = x.val :=
  ((edgeShrinkMap_eq_iff hab x).mp h).resolve_right fun ⟨_, hxa⟩ ↦ hx (Subtype.ext hxa)

/-- The fiber of `edgeShrinkMap a b hab` over `⟨a, hab⟩` is `{a, b}`. -/
theorem eq_or_eq_of_edgeShrinkMap_eq_left {a b u : ι} {hab : a ≠ b}
    (h : edgeShrinkMap a b hab u = ⟨a, hab⟩) : u = a ∨ u = b :=
  ((edgeShrinkMap_eq_iff hab ⟨a, hab⟩).mp h).imp id And.left

/-- Two vertices have the same image under `edgeShrinkMap a b hab` iff they are equal or form
the contracted pair `{a, b}`. -/
theorem edgeShrinkMap_eq_edgeShrinkMap_iff {a b u v : ι} (hab : a ≠ b) :
    edgeShrinkMap a b hab u = edgeShrinkMap a b hab v ↔
      u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  by_cases hub : u = b <;> by_cases hvb : v = b
  · subst hub hvb; simp
  · subst hub
    rw [edgeShrinkMap_right, edgeShrinkMap_of_ne hab hvb, Subtype.ext_iff]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
    · rintro (rfl | ⟨h1, _⟩ | ⟨_, rfl⟩)
      · exact (hvb rfl).elim
      · exact (hab h1.symm).elim
      · rfl
  · subst hvb
    rw [edgeShrinkMap_of_ne hab hub, edgeShrinkMap_right, Subtype.ext_iff]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
    · rintro (rfl | ⟨rfl, _⟩ | ⟨h1, _⟩)
      · exact (hub rfl).elim
      · rfl
      · exact (hub h1).elim
  · simp [hub, hvb, Subtype.ext_iff]

/-- The simplicial complex obtained from `K` by contracting `{a, b}` (identifying `b` with `a`).
Its faces are the nonempty images of faces of `K` under `edgeShrinkMap a b hab`. -/
def edgeShrink (K : AbstractSimplicialComplex ι) (a b : ι) (hab : a ≠ b) :
    AbstractSimplicialComplex {y : ι // y ≠ b} where
  faces := {σ : Finset {y : ι // y ≠ b} | σ.Nonempty ∧
    ∃ τ ∈ K.faces, (σ : Set {y : ι // y ≠ b}) = edgeShrinkMap a b hab '' (τ : Set ι)}
  isRelLowerSet_faces := by
    classical
    rintro σ ⟨hσ, τ, hτ, hset⟩
    refine ⟨hσ, fun {ρ} hρσ hρ ↦ ⟨hρ, τ.filter (fun x ↦ edgeShrinkMap a b hab x ∈ ρ), ?_, ?_⟩⟩
    · obtain ⟨y, hy⟩ := hρ
      obtain ⟨x, hxτ, hxy⟩ := hset ▸ Finset.mem_coe.mpr (hρσ hy)
      exact (K.isRelLowerSet_faces hτ).2 (Finset.filter_subset _ τ)
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxτ, hxy.symm ▸ hy⟩⟩
    · ext y; simp only [Finset.mem_coe, Set.mem_image, Finset.mem_filter]
      exact ⟨fun hy ↦ let ⟨x, hxτ, hxy⟩ := hset ▸ Finset.mem_coe.mpr (hρσ hy)
          ⟨x, ⟨Finset.mem_coe.mp hxτ, hxy.symm ▸ hy⟩, hxy⟩,
        fun ⟨_, ⟨_, h⟩, hxy⟩ ↦ hxy ▸ h⟩
  singleton_mem x :=
      ⟨Finset.singleton_nonempty x, {x.val}, K.singleton_mem x.val, by simp [x.property]⟩

theorem edgeShrink_def (K : AbstractSimplicialComplex ι) (a b : ι) (hab : a ≠ b) :
    (K.edgeShrink a b hab).faces = {σ : Finset {y : ι // y ≠ b} | σ.Nonempty ∧
      ∃ τ ∈ K.faces, (σ : Set {y : ι // y ≠ b}) = edgeShrinkMap a b hab '' (τ : Set ι)} := by rfl

@[simp, grind =]
theorem mem_edgeShrink_iff_exists {a b : ι} {hab : a ≠ b} {σ : Finset {y : ι // y ≠ b}} :
    σ ∈ K.edgeShrink a b hab ↔ σ.Nonempty ∧
      ∃ τ ∈ K, (σ : Set {y : ι // y ≠ b}) = edgeShrinkMap a b hab '' (τ : Set ι) := by rfl

/-- Over `[DecidableEq ι]`, membership in `K.edgeShrink a b hab` expressed via `Finset.image`. -/
theorem mem_edgeShrink_iff [DecidableEq ι] {a b : ι} {hab : a ≠ b}
    {σ : Finset {y : ι // y ≠ b}} :
    σ ∈ K.edgeShrink a b hab ↔ σ.Nonempty ∧ ∃ τ ∈ K, τ.image (edgeShrinkMap a b hab) = σ := by
  rw [mem_edgeShrink_iff_exists]
  exact and_congr_right fun _ ↦ exists_congr fun τ ↦ and_congr_right fun _ ↦ by
    rw [← Finset.coe_inj, Finset.coe_image, eq_comm]

/-- Adjacency in the `1`-skeleton of `K.edgeShrink a b hab`. -/
theorem edgeShrink_oneSkeleton_adj_iff {a b : ι} {hab : a ≠ b} {x y : {z : ι // z ≠ b}} :
    (K.edgeShrink a b hab).oneSkeleton.Adj x y ↔
      x ≠ y ∧ ∃ u v : ι, edgeShrinkMap a b hab u = x ∧ edgeShrinkMap a b hab v = y ∧
        K.oneSkeleton.Adj u v := by
  classical
  rw [oneSkeleton_adj, mem_edgeShrink_iff]
  refine and_congr_right fun hxy ↦ ⟨fun ⟨_, τ, hτ, himg⟩ ↦ ?_, ?_⟩
  · obtain ⟨u, huτ, hux⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_insert_self x {y})
    obtain ⟨v, hvτ, hvy⟩ :=
      Finset.mem_image.mp (himg ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    exact ⟨u, v, hux, hvy, oneSkeleton_adj.mpr ⟨fun h ↦ hxy (hux.symm.trans (h ▸ hvy)),
      (K.isRelLowerSet_faces hτ).2 (by simp [Finset.insert_subset_iff, huτ, hvτ])
        (Finset.insert_nonempty u {v})⟩⟩
  · rintro ⟨u, v, hux, hvy, huv⟩
    exact ⟨Finset.insert_nonempty x {y}, {u, v}, (oneSkeleton_adj.mp huv).2, by simp [hux, hvy]⟩

/-- Membership of a triple `{x, y, z}` in `K.edgeShrink a b hab`. -/
theorem edgeShrink_triple_mem_iff [DecidableEq ι] {a b : ι} {hab : a ≠ b}
    {x y z : {w : ι // w ≠ b}} :
    ({x, y, z} : Finset {w : ι // w ≠ b}) ∈ K.edgeShrink a b hab ↔
      ∃ u v w : ι, edgeShrinkMap a b hab u = x ∧ edgeShrinkMap a b hab v = y ∧
        edgeShrinkMap a b hab w = z ∧ ({u, v, w} : Finset ι) ∈ K := by
  rw [mem_edgeShrink_iff]; constructor
  · rintro ⟨_, τ, hτ, himg⟩
    obtain ⟨u, huτ, hux⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_insert_self x {y, z})
    obtain ⟨v, hvτ, hvy⟩ :=
      Finset.mem_image.mp (himg ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y {z}))
    obtain ⟨w, hwτ, hwz⟩ :=
      Finset.mem_image.mp (himg ▸ show z ∈ ({x, y, z} : Finset _) by simp)
    exact ⟨u, v, w, hux, hvy, hwz, (K.isRelLowerSet_faces hτ).2
      (by simp [Finset.insert_subset_iff, huτ, hvτ, hwτ]) (Finset.insert_nonempty u {v, w})⟩
  · rintro ⟨u, v, w, hux, hvy, hwz, hmem⟩
    exact ⟨Finset.insert_nonempty x {y, z}, {u, v, w}, hmem, by simp [hux, hvy, hwz]⟩

/-- Adjacency in `K.edgeShrink a b hab` between two vertices distinct from `⟨a, hab⟩`. -/
theorem edgeShrink_adj_ne_iff {a b : ι} {hab : a ≠ b} {x y : {z : ι // z ≠ b}}
    (hx : x ≠ ⟨a, hab⟩) (hy : y ≠ ⟨a, hab⟩) :
    (K.edgeShrink a b hab).oneSkeleton.Adj x y ↔ K.oneSkeleton.Adj x.val y.val := by
  rw [edgeShrink_oneSkeleton_adj_iff]
  exact ⟨fun ⟨_, u, v, hu, hv, h⟩ ↦
      eq_of_edgeShrinkMap_eq_ne hx hu ▸ eq_of_edgeShrinkMap_eq_ne hy hv ▸ h,
    fun h ↦ ⟨fun heq ↦ h.ne (congrArg Subtype.val heq), x.val, y.val,
      edgeShrinkMap_of_ne hab x.property, edgeShrinkMap_of_ne hab y.property, h⟩⟩

/-- Adjacency in `K.edgeShrink a b hab` between `⟨a, hab⟩` and a vertex `y ≠ ⟨a, hab⟩`. -/
theorem edgeShrink_adj_left_iff {a b : ι} {hab : a ≠ b} {y : {z : ι // z ≠ b}}
    (hy : y ≠ ⟨a, hab⟩) :
    (K.edgeShrink a b hab).oneSkeleton.Adj ⟨a, hab⟩ y ↔
      K.oneSkeleton.Adj a y.val ∨ K.oneSkeleton.Adj b y.val := by
  rw [edgeShrink_oneSkeleton_adj_iff]; constructor
  · rintro ⟨_, u, v, hu, hv, huv⟩
    rw [eq_of_edgeShrinkMap_eq_ne hy hv] at huv
    rcases eq_or_eq_of_edgeShrinkMap_eq_left hu with rfl | rfl
    · exact Or.inl huv
    · exact Or.inr huv
  · rintro (ha | hb)
    · exact ⟨hy.symm, a, y.val, edgeShrinkMap_left a b hab, edgeShrinkMap_of_ne hab y.property, ha⟩
    · exact ⟨hy.symm, b, y.val, edgeShrinkMap_right a b hab, edgeShrinkMap_of_ne hab y.property, hb⟩

/-- Membership of a triple `{x, y, z}` avoiding `⟨a, hab⟩` in `K.edgeShrink a b hab`. -/
theorem edgeShrink_triple_ne_iff [DecidableEq ι] {a b : ι} {hab : a ≠ b}
    {x y z : {w : ι // w ≠ b}} (hx : x ≠ ⟨a, hab⟩) (hy : y ≠ ⟨a, hab⟩) (hz : z ≠ ⟨a, hab⟩) :
    ({x, y, z} : Finset {w : ι // w ≠ b}) ∈ K.edgeShrink a b hab ↔
      ({x.val, y.val, z.val} : Finset ι) ∈ K := by
  rw [edgeShrink_triple_mem_iff]
  exact ⟨fun ⟨u, v, w, hu, hv, hw, h⟩ ↦
      eq_of_edgeShrinkMap_eq_ne hx hu ▸ eq_of_edgeShrinkMap_eq_ne hy hv ▸
        eq_of_edgeShrinkMap_eq_ne hz hw ▸ h,
    fun h ↦ ⟨x.val, y.val, z.val, edgeShrinkMap_of_ne hab x.property, edgeShrinkMap_of_ne hab
        y.property,
      edgeShrinkMap_of_ne hab z.property, h⟩⟩

/-- Membership of a triple `{⟨a, hab⟩, y, z}` with `y, z ≠ ⟨a, hab⟩` in `K.edgeShrink a b hab`. -/
theorem edgeShrink_triple_left_iff [DecidableEq ι] {a b : ι} {hab : a ≠ b}
    {y z : {w : ι // w ≠ b}} (hy : y ≠ ⟨a, hab⟩) (hz : z ≠ ⟨a, hab⟩) :
    ({⟨a, hab⟩, y, z} : Finset {w : ι // w ≠ b}) ∈ K.edgeShrink a b hab ↔
      ({a, y.val, z.val} : Finset ι) ∈ K ∨ ({b, y.val, z.val} : Finset ι) ∈ K := by
  rw [edgeShrink_triple_mem_iff]; constructor
  · rintro ⟨u, v, w, hu, hv, hw, h⟩
    rw [eq_of_edgeShrinkMap_eq_ne hy hv, eq_of_edgeShrinkMap_eq_ne hz hw] at h
    rcases eq_or_eq_of_edgeShrinkMap_eq_left hu with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (ha | hb)
    · exact ⟨a, y.val, z.val, edgeShrinkMap_left a b hab, edgeShrinkMap_of_ne hab y.property,
        edgeShrinkMap_of_ne hab z.property, ha⟩
    · exact ⟨b, y.val, z.val, edgeShrinkMap_right a b hab, edgeShrinkMap_of_ne hab y.property,
        edgeShrinkMap_of_ne hab z.property, hb⟩

/-- Pushing an edge incident to `v ≠ ⟨a, hab⟩` forward along `edgeShrinkMap`. -/
theorem edgeShrink_adj_ne_image {a b : ι} {hab : a ≠ b} {v : {y : ι // y ≠ b}}
    (hv : v ≠ ⟨a, hab⟩) {w : ι} (hvw : K.oneSkeleton.Adj v.val w) :
    (K.edgeShrink a b hab).oneSkeleton.Adj v (edgeShrinkMap a b hab w) :=
  edgeShrink_oneSkeleton_adj_iff.mpr ⟨fun h ↦ ((edgeShrinkMap_eq_iff hab v).mp h.symm).elim
    (fun h1 ↦ hvw.ne h1.symm) (fun h2 ↦ hv (Subtype.ext h2.2)),
    v.val, w, edgeShrinkMap_of_ne hab v.property, rfl, hvw⟩

/-- Shrinking `{a, b}` is non-colliding on $2$-simplices when no pair of distinct vertices
`c, d ∉ {a, b}` forms both a face `{a, c, d}` and a face `{b, c, d}` in `K`. -/
def IsNonCollidingShrink (K : AbstractSimplicialComplex ι) (a b : ι) : Prop :=
  ∀ c d : ι, c ≠ d → c ≠ a → d ≠ a → c ≠ b → d ≠ b →
    (∃ σ ∈ K, (σ : Set ι) = {a, c, d}) → ¬ ∃ τ ∈ K, (τ : Set ι) = {b, c, d}

theorem isNonCollidingShrink_def (K : AbstractSimplicialComplex ι) (a b : ι) :
    K.IsNonCollidingShrink a b ↔ ∀ c d : ι, c ≠ d → c ≠ a → d ≠ a → c ≠ b → d ≠ b →
      (∃ σ ∈ K, (σ : Set ι) = {a, c, d}) → ¬ ∃ τ ∈ K, (τ : Set ι) = {b, c, d} := by rfl

@[simp, grind =]
theorem isNonCollidingShrink_iff {a b : ι} :
    K.IsNonCollidingShrink a b ↔ ∀ c d : ι, c ≠ d → c ≠ a → d ≠ a → c ≠ b → d ≠ b →
      (∃ σ ∈ K, (σ : Set ι) = {a, c, d}) → ¬ ∃ τ ∈ K, (τ : Set ι) = {b, c, d} := by rfl

/-- Over `[DecidableEq ι]`, `IsNonCollidingShrink` expressed via `Finset` membership. -/
theorem isNonCollidingShrink_iff_finset [DecidableEq ι] {a b : ι} :
    K.IsNonCollidingShrink a b ↔ ∀ c d : ι, c ≠ d → c ≠ a → d ≠ a → c ≠ b → d ≠ b →
      ({a, c, d} : Finset ι) ∈ K → ({b, c, d} : Finset ι) ∉ K := by
  rw [isNonCollidingShrink_iff]
  have h1 : ∀ p c d : ι,
      (∃ σ ∈ K, (σ : Set ι) = {p, c, d}) ↔ ({p, c, d} : Finset ι) ∈ K := fun p c d ↦
    ⟨fun ⟨σ, hσ, h⟩ ↦ by
      rwa [← Finset.coe_inj.mp (h.trans (by simp : ({p, c, d} : Set ι) = ↑({p, c, d} : Finset ι)))],
     fun h ↦ ⟨{p, c, d}, h, by simp⟩⟩
  simp_rw [h1]

/-- An edge `{a, b}` of a closed surface triangulation `K` is shrinkable when contracting it yields
a closed surface triangulation with the same Euler characteristic and orientability. -/
def IsShrinkableClosed (K : AbstractSimplicialComplex ι) (a b : ι) : Prop :=
  ∃ hab : a ≠ b, K.oneSkeleton.Adj a b ∧ (K.edgeShrink a b hab).IsClosedSurfaceTriangulation ∧
    (K.edgeShrink a b hab).eulerChar = K.eulerChar ∧
    ((K.edgeShrink a b hab).IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable)

theorem isShrinkableClosed_def (K : AbstractSimplicialComplex ι) (a b : ι) :
    K.IsShrinkableClosed a b ↔ ∃ hab : a ≠ b, K.oneSkeleton.Adj a b ∧
      (K.edgeShrink a b hab).IsClosedSurfaceTriangulation ∧
      (K.edgeShrink a b hab).eulerChar = K.eulerChar ∧
      ((K.edgeShrink a b hab).IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable) := by
  rfl

@[simp, grind =]
theorem isShrinkableClosed_iff {a b : ι} :
    K.IsShrinkableClosed a b ↔ ∃ hab : a ≠ b, K.oneSkeleton.Adj a b ∧
      (K.edgeShrink a b hab).IsClosedSurfaceTriangulation ∧
      (K.edgeShrink a b hab).eulerChar = K.eulerChar ∧
      ((K.edgeShrink a b hab).IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable) := by
  rfl

/-- An edge `{a, b}` of a once-punctured surface triangulation `K` is shrinkable when contracting it
is non-colliding on $2$-simplices and yields a once-punctured surface triangulation with the same
Euler characteristic and orientability. -/
def IsShrinkableOncePunctured (K : AbstractSimplicialComplex ι) (a b : ι) : Prop :=
  ∃ hab : a ≠ b, K.oneSkeleton.Adj a b ∧ K.IsNonCollidingShrink a b ∧
    (K.edgeShrink a b hab).IsOncePuncturedSurfaceTriangulation ∧
    (K.edgeShrink a b hab).eulerChar = K.eulerChar ∧
    ((K.edgeShrink a b hab).IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable)

theorem isShrinkableOncePunctured_def (K : AbstractSimplicialComplex ι) (a b : ι) :
    K.IsShrinkableOncePunctured a b ↔ ∃ hab : a ≠ b, K.oneSkeleton.Adj a b ∧
      K.IsNonCollidingShrink a b ∧ (K.edgeShrink a b hab).IsOncePuncturedSurfaceTriangulation ∧
      (K.edgeShrink a b hab).eulerChar = K.eulerChar ∧
      ((K.edgeShrink a b hab).IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable) := by
  rfl

@[simp, grind =]
theorem isShrinkableOncePunctured_iff {a b : ι} :
    K.IsShrinkableOncePunctured a b ↔ ∃ hab : a ≠ b, K.oneSkeleton.Adj a b ∧
      K.IsNonCollidingShrink a b ∧ (K.edgeShrink a b hab).IsOncePuncturedSurfaceTriangulation ∧
      (K.edgeShrink a b hab).eulerChar = K.eulerChar ∧
      ((K.edgeShrink a b hab).IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable) := by
  rfl

end EdgeShrinkDefs

/-! ### 3. Face counts, Euler characteristic, and vertex-link preservation -/

section FaceCountsAndLinks

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- Edge-count formula under `edgeShrink`: shrinking an edge `{a, b}` removes `{a, b}` and merges
each common-neighbor pair `{a, z}`, `{b, z}` into one edge. -/
theorem edgeShrink_faceCount_one [Finite ι] {a b : ι} (hab : a ≠ b)
    (hadj : K.oneSkeleton.Adj a b) :
    (K.edgeShrink a b hab).faceCount 1 + 1 +
      ({z : ι | K.oneSkeleton.Adj a z ∧ K.oneSkeleton.Adj b z}).ncard = K.faceCount 1 := by
  classical
  let _ := Fintype.ofFinite ι
  let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
  let K' := K.edgeShrink a b hab
  let C : Set ι := {z : ι | K.oneSkeleton.Adj a z ∧ K.oneSkeleton.Adj b z}
  have hsumK := sum_ncard_oneSkeleton_neighbors_eq_two_mul_faceCount_one K
  have hsumK' := sum_ncard_oneSkeleton_neighbors_eq_two_mul_faceCount_one K'
  have hq0_deg : ({w | K'.oneSkeleton.Adj q₀ w}).ncard + C.ncard + 2 =
      ({w | K.oneSkeleton.Adj a w}).ncard + ({w | K.oneSkeleton.Adj b w}).ncard := by
    let Na := {z : ι | K.oneSkeleton.Adj a z} \ {b}
    let Nb := {z : ι | K.oneSkeleton.Adj b z} \ {a}
    have himg : Subtype.val '' {w | K'.oneSkeleton.Adj q₀ w} = Na ∪ Nb := by
      ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff,
        Set.mem_singleton_iff, Na, Nb]; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ((edgeShrink_adj_left_iff hw.ne.symm).mp hw).imp (fun h ↦ ⟨h, w.property⟩)
          (fun h ↦ ⟨h, fun h' ↦ hw.ne (Subtype.ext h'.symm)⟩)
      · rintro (⟨hz, hzb⟩ | ⟨hz, hza⟩)
        · exact ⟨⟨z, hzb⟩, (edgeShrink_adj_left_iff
            (fun h ↦ hz.ne (congrArg Subtype.val h).symm)).mpr (Or.inl hz), rfl⟩
        · exact ⟨⟨z, hz.ne.symm⟩, (edgeShrink_adj_left_iff
            (fun h ↦ hza (congrArg Subtype.val h))).mpr (Or.inr hz), rfl⟩
    have hinter : Na ∩ Nb = C := Set.ext fun z ↦ by
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Na, Nb, C]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.ne.symm⟩, ⟨h2, h1.ne.symm⟩⟩⟩
    have ha1 : Na.ncard + 1 = ({w | K.oneSkeleton.Adj a w}).ncard := by
      rw [← Set.ncard_insert_of_notMem (a := b) (by simp [Na]) (Set.toFinite _),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hadj]
    have hb1 : Nb.ncard + 1 = ({w | K.oneSkeleton.Adj b w}).ncard := by
      rw [← Set.ncard_insert_of_notMem (a := a) (by simp [Nb]) (Set.toFinite _),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hadj.symm]
    have hie := Set.ncard_union_add_ncard_inter Na Nb (Set.toFinite _) (Set.toFinite _)
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, hinter] at hie; omega
  have hne_deg : ∀ v : {y : ι // y ≠ b}, v ≠ q₀ →
      ({w | K'.oneSkeleton.Adj v w}).ncard + (if v.val ∈ C then 1 else 0) =
        ({w | K.oneSkeleton.Adj v.val w}).ncard := fun v hv ↦ by
    have hv_img : {w | K'.oneSkeleton.Adj v w} =
        edgeShrinkMap a b hab '' {w | K.oneSkeleton.Adj v.val w} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
      · intro hvz; by_cases hz : z = q₀
        · subst hz; exact ((edgeShrink_adj_left_iff hv).mp hvz.symm).elim
            (fun ha ↦ ⟨a, ha.symm, edgeShrinkMap_left a b hab⟩)
            (fun hb ↦ ⟨b, hb.symm, edgeShrinkMap_right a b hab⟩)
        · exact ⟨z.val, (edgeShrink_adj_ne_iff hv hz).mp hvz, edgeShrinkMap_of_ne hab z.property⟩
      · rintro ⟨w, hvw, rfl⟩; exact edgeShrink_adj_ne_image hv hvw
    rw [hv_img]; by_cases hC : v.val ∈ C
    · simp only [hC, ↓reduceIte]
      have hsub : edgeShrinkMap a b hab '' {w | K.oneSkeleton.Adj v.val w} =
          edgeShrinkMap a b hab '' ({w | K.oneSkeleton.Adj v.val w} \ {b}) :=
        Set.Subset.antisymm (fun z ⟨w, hw, hzw⟩ ↦ by
          by_cases hwb : w = b
          · subst hwb; exact ⟨a, ⟨hC.1.symm, hab⟩,
              by rw [← hzw, edgeShrinkMap_left, edgeShrinkMap_right]⟩
          · exact ⟨w, ⟨hw, hwb⟩, hzw⟩) (Set.image_mono Set.sdiff_subset)
      have hinj : Set.InjOn (edgeShrinkMap a b hab) ({w | K.oneSkeleton.Adj v.val w} \ {b}) :=
        fun x hx y hy hxy ↦ by
          rcases (edgeShrinkMap_eq_edgeShrinkMap_iff hab).mp hxy with rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
          · rfl
          · exact (hy.2 rfl).elim
          · exact (hx.2 rfl).elim
      rw [hsub, hinj.ncard_image, ← Set.ncard_insert_of_notMem (a := b) (by simp) (Set.toFinite _),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hC.2.symm]
    · simp only [hC, ↓reduceIte, add_zero]
      exact Set.InjOn.ncard_image fun x hx y hy hxy ↦ by
        rcases (edgeShrinkMap_eq_edgeShrinkMap_iff hab).mp hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hC ⟨hx.symm, hy.symm⟩).elim
        · exact (hC ⟨hy.symm, hx.symm⟩).elim
  have hsum_er : ∑ v ∈ (Finset.univ : Finset {y : ι // y ≠ b}).erase q₀,
        ({w | K'.oneSkeleton.Adj v w}).ncard + C.ncard =
      ∑ v ∈ (Finset.univ : Finset {y : ι // y ≠ b}).erase q₀,
        ({w | K.oneSkeleton.Adj v.val w}).ncard := by
    have h1 := Finset.sum_congr (s₁ := (Finset.univ : Finset {y : ι // y ≠ b}).erase q₀) rfl
      fun v hv ↦ hne_deg v (Finset.ne_of_mem_erase hv)
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at h1
    have hCcard : ((Finset.univ : Finset {y : ι // y ≠ b}).erase q₀ |>.filter
        fun v ↦ v.val ∈ C).card = C.ncard := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext z; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_erase, Finset.mem_univ, and_true, C, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨_, hv⟩, hvz⟩ ↦ hvz ▸ hv, fun ⟨ha, hb⟩ ↦
        ⟨⟨z, hb.ne.symm⟩, ⟨fun h ↦ ha.ne (congrArg Subtype.val h).symm, ha, hb⟩, rfl⟩⟩
    rw [hCcard] at h1; exact h1
  have hsplitK' := Finset.add_sum_erase (Finset.univ : Finset {y : ι // y ≠ b})
    (fun v ↦ ({w | K'.oneSkeleton.Adj v w}).ncard) (Finset.mem_univ q₀)
  have hsplitK : ∑ v ∈ (Finset.univ : Finset {y : ι // y ≠ b}).erase q₀,
        ({w | K.oneSkeleton.Adj v.val w}).ncard +
      ({w | K.oneSkeleton.Adj a w}).ncard + ({w | K.oneSkeleton.Adj b w}).ncard =
      ∑ v : ι, ({w | K.oneSkeleton.Adj v w}).ncard := by
    have hbij : ∑ v ∈ (Finset.univ : Finset {y : ι // y ≠ b}).erase q₀,
          ({w | K.oneSkeleton.Adj v.val w}).ncard =
        ∑ v ∈ ((Finset.univ : Finset ι).erase b).erase a,
          ({w | K.oneSkeleton.Adj v w}).ncard :=
      Finset.sum_bij (fun v _ ↦ v.val) (fun v hv ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.ne_of_mem_erase hv) (Subtype.ext h),
          Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦
          ⟨⟨x, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1⟩,
            Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
            rfl⟩)
        (fun _ _ ↦ rfl)
    have ha_er := Finset.add_sum_erase ((Finset.univ : Finset ι).erase b)
      (fun v ↦ ({w | K.oneSkeleton.Adj v w}).ncard)
      (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)
    have hb_er := Finset.add_sum_erase (Finset.univ : Finset ι)
      (fun v ↦ ({w | K.oneSkeleton.Adj v w}).ncard) (Finset.mem_univ b)
    omega
  change K'.faceCount 1 + 1 + C.ncard = K.faceCount 1; omega

/-- Triangle-count formula under a non-colliding `edgeShrink` on a surface triangulation:
shrinking `{a, b}` collapses precisely the triangles incident to `{a, b}`. -/
theorem edgeShrink_faceCount_two (hK : K.IsSurfaceTriangulation)
    {a b : ι} (hab : a ≠ b) (hnc : K.IsNonCollidingShrink a b) :
    (K.edgeShrink a b hab).faceCount 2 +
      ({z : ι | (K.vertexLink a).oneSkeleton.Adj b z}).ncard = K.faceCount 2 := by
  classical
  have _ : Finite ι := hK.finite
  rw [ncard_neighbors_vertexLink_eq_incidentFacets hab]
  let q := edgeShrinkMap a b hab
  let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
  let K' := K.edgeShrink a b hab
  let KF : Set (Finset ι) := {σ | σ ∈ K ∧ σ.card = 3}
  let KFab : Set (Finset ι) := K.toPreAbstractSimplicialComplex.incidentFacets 2 {a, b}
  let K'F : Set (Finset {y : ι // y ≠ b}) := {σ | σ ∈ K' ∧ σ.card = 3}
  have hsub : KFab ⊆ KF := fun σ hσ ↦
    let ⟨h1, _, h3⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ; ⟨h1, h3⟩
  have himg : (fun σ : Finset ι ↦ σ.image q) '' (KF \ KFab) = K'F := by
    ext σ'; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_ofPred_eq, KF, KFab, K'F,
      PreAbstractSimplicialComplex.mem_incidentFacets_iff]; constructor
    · rintro ⟨σ, ⟨⟨hσK, hσc⟩, hnab⟩, rfl⟩
      have hinj : Set.InjOn q (σ : Set ι) := fun u hu v hv hq ↦ by
        rcases (edgeShrinkMap_eq_edgeShrinkMap_iff hab).mp hq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hnab ⟨hσK,
            Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩, hσc⟩).elim
        · exact (hnab ⟨hσK,
            Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hu⟩, hσc⟩).elim
      exact ⟨mem_edgeShrink_iff.mpr
        ⟨(Finset.card_pos.mp (by omega : 0 < σ.card)).image q, σ, hσK, rfl⟩,
        by rw [Finset.card_image_of_injOn hinj, hσc]⟩
    · rintro ⟨hσ'K, hσ'c⟩
      obtain ⟨_, τ, hτK, himg⟩ := mem_edgeShrink_iff.mp hσ'K
      have hτc : τ.card = 3 := le_antisymm (hK.isPure_two.card_le hτK)
        (by rw [← hσ'c, ← himg]; exact Finset.card_image_le)
      refine ⟨τ, ⟨⟨hτK, hτc⟩, fun h ↦ ?_⟩, himg⟩
      obtain ⟨c, _, _, hτeq⟩ := exists_third_of_card_three hab h.2.1 hτc
      have hle : (τ.image q).card ≤ 2 := by
        rw [← hτeq, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
        change ({edgeShrinkMap a b hab a, edgeShrinkMap a b hab b, q c} : Finset _).card ≤ 2
        rw [edgeShrinkMap_left, edgeShrinkMap_right, Finset.insert_idem]
        exact Finset.card_le_two
      rw [show τ.image q = σ' from himg] at hle; omega
  have hinj : Set.InjOn (fun σ : Finset ι ↦ σ.image q) (KF \ KFab) := fun σ₁ h₁ σ₂ h₂ heq ↦ by
    change σ₁.image q = σ₂.image q at heq
    have hnot : ∀ σ ∈ KF \ KFab, ¬ (a ∈ σ ∧ b ∈ σ) := fun σ ⟨⟨hK', hc⟩, hn⟩ ⟨ha, hb⟩ ↦
      hn (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
        ⟨hK', Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩, hc⟩)
    have hdiff : σ₁ \ {a, b} = σ₂ \ {a, b} := Finset.ext fun x ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]; constructor
      · rintro ⟨hx1, hxa, hxb⟩
        obtain ⟨y, hy2, hyq⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem q hx1)
        rcases (edgeShrinkMap_eq_edgeShrinkMap_iff hab).mp hyq with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨hy2, hxa, hxb⟩
        · exact (hxb rfl).elim
        · exact (hxa rfl).elim
      · rintro ⟨hx2, hxa, hxb⟩
        obtain ⟨y, hy1, hyq⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem q hx2)
        rcases (edgeShrinkMap_eq_edgeShrinkMap_iff hab).mp hyq with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨hy1, hxa, hxb⟩
        · exact (hxb rfl).elim
        · exact (hxa rfl).elim
    by_cases hq0 : q₀ ∈ σ₁.image q
    · obtain ⟨p₁, hp1, hp1q⟩ := Finset.mem_image.mp hq0
      obtain ⟨p₂, hp2, hp2q⟩ := Finset.mem_image.mp (heq ▸ hq0)
      have heq_er : ∀ σ ∈ KF \ KFab, ∀ p ∈ σ, q p = q₀ → σ.erase p = σ \ {a, b} :=
        fun σ hσ p hp hpq ↦ Finset.ext fun x ↦ by
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          rcases eq_or_eq_of_edgeShrinkMap_eq_left hpq with rfl | rfl
          · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, fun h ↦ hnot σ hσ ⟨hp, h ▸ h2⟩⟩,
              fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩⟩
          · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun h ↦ hnot σ hσ ⟨h ▸ h2, hp⟩, h1⟩,
              fun ⟨h1, _, h2⟩ ↦ ⟨h2, h1⟩⟩
      obtain ⟨c, d, hcd, hcd_eq⟩ := Finset.card_eq_two.mp
        (by rw [← heq_er σ₁ h₁ p₁ hp1 hp1q, Finset.card_erase_of_mem hp1, h₁.1.2] :
          (σ₁ \ {a, b}).card = 2)
      have hc : c ≠ a ∧ c ≠ b := by
        simpa [Finset.mem_sdiff] using
          (Finset.mem_sdiff.mp (hcd_eq.symm ▸ by simp : c ∈ σ₁ \ {a, b})).2
      have hd : d ≠ a ∧ d ≠ b := by
        simpa [Finset.mem_sdiff] using
          (Finset.mem_sdiff.mp (hcd_eq.symm ▸ by simp : d ∈ σ₁ \ {a, b})).2
      have hσ1 : σ₁ = {p₁, c, d} := by
        rw [← Finset.insert_erase hp1, heq_er σ₁ h₁ p₁ hp1 hp1q, hcd_eq]
      have hσ2 : σ₂ = {p₂, c, d} := by
        rw [← Finset.insert_erase hp2, heq_er σ₂ h₂ p₂ hp2 hp2q, ← hdiff, hcd_eq]
      rcases eq_or_eq_of_edgeShrinkMap_eq_left hp1q with rfl | rfl <;>
        rcases eq_or_eq_of_edgeShrinkMap_eq_left hp2q with rfl | rfl
      · rw [hσ1, hσ2]
      · exact ((isNonCollidingShrink_iff_finset.mp hnc) c d hcd hc.1 hd.1 hc.2 hd.2
          (hσ1 ▸ h₁.1.1) (hσ2 ▸ h₂.1.1)).elim
      · exact ((isNonCollidingShrink_iff_finset.mp hnc) c d hcd hc.1 hd.1 hc.2 hd.2
          (hσ2 ▸ h₂.1.1) (hσ1 ▸ h₁.1.1)).elim
      · rw [hσ1, hσ2]
    · have hno : ∀ σ : Finset ι, q₀ ∉ σ.image q → σ \ {a, b} = σ := fun σ h ↦
        Finset.sdiff_eq_self_iff_disjoint.mpr
          (Finset.disjoint_right.mpr fun x hx hσ ↦ by
            rcases Finset.mem_insert.mp hx with hxa | hx'
            · exact h (Finset.mem_image.mpr ⟨a, hxa ▸ hσ, edgeShrinkMap_left a b hab⟩)
            · exact h (Finset.mem_image.mpr
                ⟨b, Finset.mem_singleton.mp hx' ▸ hσ, edgeShrinkMap_right a b hab⟩))
      rw [← hno σ₁ hq0, ← hno σ₂ (heq ▸ hq0), hdiff]
  have hcard_eq : K'F.ncard = (KF \ KFab).ncard := by rw [← himg, hinj.ncard_image]
  have hsplit : (KF \ KFab).ncard + KFab.ncard = KF.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_of_subset hsub]
  rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
    faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  change K'F.ncard + KFab.ncard = KF.ncard; omega

/-- A non-colliding edge shrink between surface triangulations preserves the Euler characteristic
iff the contracted edge lies in no nonfacial triangle. -/
theorem edgeShrink_eulerChar_eq_iff (hK : K.IsSurfaceTriangulation) {a b : ι}
    (hab : a ≠ b) (hadj : K.oneSkeleton.Adj a b) (hnc : K.IsNonCollidingShrink a b)
    (hK' : (K.edgeShrink a b hab).IsSurfaceTriangulation) :
    (K.edgeShrink a b hab).eulerChar = K.eulerChar ↔ ¬ K.InNonfacialTriangle a b := by
  classical
  have _ : Finite ι := hK.finite
  have hf0 := natCard_ne_add_one b
  have hf1 := edgeShrink_faceCount_one (K := K) hab hadj
  have hf2 := edgeShrink_faceCount_two hK hab hnc
  have hχ := hK.eulerChar_eq; have hχ' := hK'.eulerChar_eq
  rw [faceCount_zero_eq_natCard] at hχ hχ'
  have hsub : {z : ι | (K.vertexLink a).oneSkeleton.Adj b z} ⊆
      {z : ι | K.oneSkeleton.Adj a z ∧ K.oneSkeleton.Adj b z} := fun z hz ↦ by
    obtain ⟨hbz, _, haz, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hz
    exact ⟨adj_of_triple haz (triple_swap23 a b z ▸ hmem),
      adj_of_triple hbz (triple_rot a b z ▸ hmem)⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have heq_iff : ({z : ι | K.oneSkeleton.Adj a z ∧ K.oneSkeleton.Adj b z}).ncard =
      ({z : ι | (K.vertexLink a).oneSkeleton.Adj b z}).ncard ↔ ¬ K.InNonfacialTriangle a b := by
    rw [inNonfacialTriangle_iff]
    refine ⟨fun hcard ⟨c, hc⟩ ↦ ?_,
      fun hnnf ↦ congrArg Set.ncard (Set.Subset.antisymm (fun z ⟨haz, hbz⟩ ↦ by
        by_contra hnot
        exact hnnf ⟨z, isNonfacialTriangle_iff_not_mem.mpr
          ⟨hab, hbz.ne, haz.ne, hadj, hbz, haz, fun hmem ↦
            hnot (oneSkeleton_vertexLink_adj_iff.mpr ⟨hbz.ne, hab, haz.ne, hmem⟩)⟩⟩) hsub)⟩
    obtain ⟨_, hbc, hac, _, hbcA, hacA, hnm⟩ := isNonfacialTriangle_iff_not_mem.mp hc
    exact hnm (oneSkeleton_vertexLink_adj_iff.mp
      ((Set.eq_of_subset_of_ncard_le hsub hcard.le (Set.toFinite _)).symm ▸ ⟨hacA, hbcA⟩ :
        c ∈ {z : ι | (K.vertexLink a).oneSkeleton.Adj b z})).2.2.2
  rw [← heq_iff]; omega

/-- Neighbors of `y ≠ ⟨a, hab⟩` inside the link of the contracted vertex `⟨a, hab⟩`. -/
theorem edgeShrink_q0_link_neighbors {a b : ι} (hab : a ≠ b)
    {y : {z : ι // z ≠ b}} (hyq : y ≠ ⟨a, hab⟩) :
    Subtype.val '' {z | ((K.edgeShrink a b hab).vertexLink ⟨a, hab⟩).oneSkeleton.Adj y z} =
      ({z : ι | (K.vertexLink a).oneSkeleton.Adj y.val z} \ {b}) ∪
      ({z : ι | (K.vertexLink b).oneSkeleton.Adj y.val z} \ {a}) := by
  classical
  have hya : y.val ≠ a := fun h ↦ hyq (Subtype.ext h)
  ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff,
    Set.mem_singleton_iff, oneSkeleton_vertexLink_adj_iff]; constructor
  · rintro ⟨z', ⟨hyz', _, hq0z', hmem⟩, rfl⟩
    exact ((edgeShrink_triple_left_iff hyq hq0z'.symm).mp hmem).imp
      (fun ha ↦ ⟨⟨fun h ↦ hyz' (Subtype.ext h), hya.symm, fun h ↦ hq0z'
          (Subtype.ext h), ha⟩, z'.property⟩)
      (fun hb ↦ ⟨⟨fun h ↦ hyz' (Subtype.ext h), y.property.symm, z'.property.symm, hb⟩,
        fun h ↦ hq0z' (Subtype.ext h.symm)⟩)
  · rintro (⟨⟨hyz, _, haz, hKm⟩, hzb⟩ | ⟨⟨hyz, _, hbz, hKm⟩, hza⟩)
    · have hz'q : (⟨z, hzb⟩ : {w : ι // w ≠ b}) ≠ ⟨a, hab⟩ :=
        fun h ↦ haz (congrArg Subtype.val h).symm
      exact ⟨⟨z, hzb⟩, ⟨fun h ↦ hyz (congrArg Subtype.val h), hyq.symm, hz'q.symm,
        (edgeShrink_triple_left_iff hyq hz'q).mpr (Or.inl hKm)⟩, rfl⟩
    · have hz'q : (⟨z, hbz.symm⟩ : {w : ι // w ≠ b}) ≠ ⟨a, hab⟩ :=
        fun h ↦ hza (congrArg Subtype.val h)
      exact ⟨⟨z, hbz.symm⟩, ⟨fun h ↦ hyz (congrArg Subtype.val h), hyq.symm, hz'q.symm,
        (edgeShrink_triple_left_iff hyq hz'q).mpr (Or.inr hKm)⟩, rfl⟩

/-- Degree characterization of vertices inside vertex links of `K.edgeShrink a b hab` when
`{a, b}` is non-colliding, lies in no nonfacial triangle, and shares no common boundary-edge
neighbor. -/
theorem edgeShrink_deg_val (hK : K.IsSurfaceTriangulation)
    {a b : ι} (hab : a ≠ b) (hadj : K.oneSkeleton.Adj a b) (hnc : K.IsNonCollidingShrink a b)
    (hnnf : ¬ K.InNonfacialTriangle a b)
    (hno_both : ∀ z : ι, ¬ (K.IsBoundaryEdge a z ∧ K.IsBoundaryEdge b z))
    {x y : {z : ι // z ≠ b}} (hxy : (K.edgeShrink a b hab).oneSkeleton.Adj x y) :
    (({z | ((K.edgeShrink a b hab).vertexLink x).oneSkeleton.Adj y z}).ncard = 1 ∨
      ({z | ((K.edgeShrink a b hab).vertexLink x).oneSkeleton.Adj y z}).ncard = 2) ∧
    (({z | ((K.edgeShrink a b hab).vertexLink x).oneSkeleton.Adj y z}).ncard = 1 ↔
      (x ≠ ⟨a, hab⟩ ∧ y ≠ ⟨a, hab⟩ ∧ K.IsBoundaryEdge x.val y.val) ∨
      (x = ⟨a, hab⟩ ∧ (K.IsBoundaryEdge a y.val ∨ K.IsBoundaryEdge b y.val)) ∨
      (y = ⟨a, hab⟩ ∧ (K.IsBoundaryEdge a x.val ∨ K.IsBoundaryEdge b x.val))) := by
  classical
  have _ : Finite ι := hK.finite
  have hfac : ∀ z : ι, K.oneSkeleton.Adj a z → K.oneSkeleton.Adj b z →
      ({a, b, z} : Finset ι) ∈ K := fun z haz hbz ↦ by
    by_contra hnm
    exact hnnf (inNonfacialTriangle_iff.mpr
      ⟨z, isNonfacialTriangle_iff_not_mem.mpr ⟨hab, hbz.ne, haz.ne, hadj, hbz, haz, hnm⟩⟩)
  let q := edgeShrinkMap a b hab
  let q₀ : {z : ι // z ≠ b} := ⟨a, hab⟩
  let K' := K.edgeShrink a b hab
  have hq0_case : ∀ {v : {z : ι // z ≠ b}}, K'.oneSkeleton.Adj q₀ v →
      (({z | (K'.vertexLink q₀).oneSkeleton.Adj v z}).ncard = 1 ∨
        ({z | (K'.vertexLink q₀).oneSkeleton.Adj v z}).ncard = 2) ∧
      (({z | (K'.vertexLink q₀).oneSkeleton.Adj v z}).ncard = 1 ↔
        K.IsBoundaryEdge a v.val ∨ K.IsBoundaryEdge b v.val) := fun {v} hq0v ↦ by
    have hvq : v ≠ q₀ := hq0v.ne.symm
    have hva : v.val ≠ a := fun h ↦ hvq (Subtype.ext h)
    let Sa := {z : ι | (K.vertexLink a).oneSkeleton.Adj v.val z} \ {b}
    let Sb := {z : ι | (K.vertexLink b).oneSkeleton.Adj v.val z} \ {a}
    have hdisj : Disjoint Sa Sb := Set.disjoint_left.mpr fun z hza hzb ↦
      (isNonCollidingShrink_iff_finset.mp hnc) v.val z (oneSkeleton_vertexLink_adj_iff.mp hza.1).1
        hva hzb.2 v.property hza.2
        (oneSkeleton_vertexLink_adj_iff.mp hza.1).2.2.2
        (oneSkeleton_vertexLink_adj_iff.mp hzb.1).2.2.2
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
      edgeShrink_q0_link_neighbors hab hvq,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    by_cases hav : K.oneSkeleton.Adj a v.val <;> by_cases hbv : K.oneSkeleton.Adj b v.val
    · have hmem := hfac v.val hav hbv
      have hba : b ∈ {z | (K.vertexLink a).oneSkeleton.Adj v.val z} :=
        oneSkeleton_vertexLink_adj_iff.mpr ⟨v.property, hva.symm, hab, triple_swap23 a b v.val ▸
            hmem⟩
      have hab' : a ∈ {z | (K.vertexLink b).oneSkeleton.Adj v.val z} :=
        oneSkeleton_vertexLink_adj_iff.mpr ⟨hva, v.property.symm, hab.symm, triple_rot a b v.val ▸
            hmem⟩
      have ha1 : Sa.ncard + 1 = ({z | (K.vertexLink a).oneSkeleton.Adj v.val z}).ncard := by
        rw [← Set.ncard_insert_of_notMem (a := b) (by simp [Sa]) (Set.toFinite _),
          Set.insert_sdiff_singleton, Set.insert_eq_of_mem hba]
      have hb1 : Sb.ncard + 1 = ({z | (K.vertexLink b).oneSkeleton.Adj v.val z}).ncard := by
        rw [← Set.ncard_insert_of_notMem (a := a) (by simp [Sb]) (Set.toFinite _),
          Set.insert_sdiff_singleton, Set.insert_eq_of_mem hab']
      have hba_iff := hK.isBoundaryEdge_iff_link_deg_one hav
      have hbb_iff := hK.isBoundaryEdge_iff_link_deg_one hbv
      rcases hK.link_deg_one_or_two hav with ha' | ha' <;>
        rcases hK.link_deg_one_or_two hbv with hb' | hb'
      · exact (hno_both v.val ⟨hba_iff.mpr ha', hbb_iff.mpr hb'⟩).elim
      · exact ⟨Or.inl (by omega), ⟨fun _ ↦ Or.inl (hba_iff.mpr ha'), fun _ ↦ by omega⟩⟩
      · exact ⟨Or.inl (by omega), ⟨fun _ ↦ Or.inr (hbb_iff.mpr hb'), fun _ ↦ by omega⟩⟩
      · exact ⟨Or.inr (by omega), ⟨fun _ ↦ by omega, fun h ↦
          h.elim (fun h1 ↦ by have := hba_iff.mp h1; omega)
            (fun h2 ↦ by have := hbb_iff.mp h2; omega)⟩⟩
    · have hemp : Sb = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
        hbv (mem_vertices_vertexLink_iff.mp
          (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hz.1.symm))
      have hnb : b ∉ {z | (K.vertexLink a).oneSkeleton.Adj v.val z} := fun hb' ↦
        hbv (adj_of_triple (oneSkeleton_vertexLink_adj_iff.mp hb').1.symm
          (triple_swap13 a v.val b ▸ (oneSkeleton_vertexLink_adj_iff.mp hb').2.2.2))
      rw [hemp, Set.ncard_empty, add_zero,
        show Sa = {z | (K.vertexLink a).oneSkeleton.Adj v.val z} from Set.sdiff_singleton_eq_self
            hnb]
      exact ⟨hK.link_deg_one_or_two hav, (hK.isBoundaryEdge_iff_link_deg_one hav).symm.trans
        ⟨Or.inl, fun h ↦ h.resolve_right fun h2 ↦ hbv (isBoundaryEdge_iff.mp h2).1⟩⟩
    · have hemp : Sa = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
        hav (mem_vertices_vertexLink_iff.mp
          (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hz.1.symm))
      have hna : a ∉ {z | (K.vertexLink b).oneSkeleton.Adj v.val z} := fun ha' ↦
        hav (adj_of_triple (oneSkeleton_vertexLink_adj_iff.mp ha').1.symm
          (triple_swap13 b v.val a ▸ (oneSkeleton_vertexLink_adj_iff.mp ha').2.2.2))
      rw [hemp, Set.ncard_empty, zero_add,
        show Sb = {z | (K.vertexLink b).oneSkeleton.Adj v.val z} from Set.sdiff_singleton_eq_self
            hna]
      exact ⟨hK.link_deg_one_or_two hbv, (hK.isBoundaryEdge_iff_link_deg_one hbv).symm.trans
        ⟨Or.inr, fun h ↦ h.resolve_left fun h1 ↦ hav (isBoundaryEdge_iff.mp h1).1⟩⟩
    · exact (((edgeShrink_adj_left_iff hvq).mp hq0v).elim hav hbv).elim
  by_cases hx : x = q₀
  · subst hx; obtain ⟨h12, hiff⟩ := hq0_case hxy
    exact ⟨h12, hiff.trans ⟨fun h ↦ Or.inr (Or.inl ⟨rfl, h⟩), fun h ↦ by
      rcases h with ⟨h0, _⟩ | ⟨_, h⟩ | ⟨hy0, _⟩
      · exact (h0 rfl).elim
      · exact h
      · exact (hxy.ne hy0.symm).elim⟩⟩
  · by_cases hy : y = q₀
    · subst hy; rw [ncard_neighbors_vertexLink_eq_incidentFacets hxy.ne, Finset.pair_comm,
        ← ncard_neighbors_vertexLink_eq_incidentFacets hxy.ne.symm]
      obtain ⟨h12, hiff⟩ := hq0_case hxy.symm
      exact ⟨h12, hiff.trans ⟨fun h ↦ Or.inr (Or.inr ⟨rfl, h⟩), fun h ↦ by
        rcases h with ⟨_, h0, _⟩ | ⟨hx0, _⟩ | ⟨_, h⟩
        · exact (h0 rfl).elim
        · exact (hx hx0).elim
        · exact h⟩⟩
    · have hxy1 := (edgeShrink_adj_ne_iff hx hy).mp hxy
      have himg : {z | (K'.vertexLink x).oneSkeleton.Adj y z} =
          q '' {z : ι | (K.vertexLink x.val).oneSkeleton.Adj y.val z} := by
        ext z'; simp only [Set.mem_ofPred_eq, Set.mem_image, oneSkeleton_vertexLink_adj_iff]
        constructor
        · rintro ⟨hyz', _, hxz', hmem⟩; by_cases hz0 : z' = q₀
          · subst hz0
            rcases (edgeShrink_triple_left_iff hx hy).mp (triple_rot2 x y q₀ ▸ hmem) with ha | hb
            · exact ⟨a, ⟨fun h ↦ hy (Subtype.ext h), hxy1.ne, fun h ↦ hx (Subtype.ext h),
                triple_rot a x.val y.val ▸ ha⟩, edgeShrinkMap_left a b hab⟩
            · exact ⟨b, ⟨y.property, hxy1.ne, x.property, triple_rot b x.val y.val ▸ hb⟩,
                edgeShrinkMap_right a b hab⟩
          · exact ⟨z'.val, ⟨fun h ↦ hyz' (Subtype.ext h), hxy1.ne, fun h ↦ hxz' (Subtype.ext h),
              (edgeShrink_triple_ne_iff hx hy hz0).mp hmem⟩, edgeShrinkMap_of_ne hab z'.property⟩
        · rintro ⟨w, ⟨hyw, _, hxw, hKm⟩, rfl⟩
          exact ⟨fun h ↦ ((edgeShrinkMap_eq_iff hab y).mp h.symm).elim
              (fun h1 ↦ hyw h1.symm) (fun h2 ↦ hy (Subtype.ext h2.2)),
            hxy.ne,
            fun h ↦ ((edgeShrinkMap_eq_iff hab x).mp h.symm).elim
              (fun h1 ↦ hxw h1.symm) (fun h2 ↦ hx (Subtype.ext h2.2)),
            edgeShrink_triple_mem_iff.mpr
              ⟨x.val, y.val, w, edgeShrinkMap_of_ne hab x.property, edgeShrinkMap_of_ne hab
                  y.property, rfl, hKm⟩⟩
      have hinj : Set.InjOn q {z : ι | (K.vertexLink x.val).oneSkeleton.Adj y.val z} :=
        fun z₁ h₁ z₂ h₂ hq ↦ by
          rcases (edgeShrinkMap_eq_edgeShrinkMap_iff hab).mp hq with rfl | ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
          · rfl
          · subst hz1 hz2
            exact ((isNonCollidingShrink_iff_finset.mp hnc) x.val y.val hxy1.ne
              (fun h ↦ hx (Subtype.ext h)) (fun h ↦ hy (Subtype.ext h)) x.property y.property
              (triple_rot2 x.val y.val z₁ ▸ (oneSkeleton_vertexLink_adj_iff.mp h₁).2.2.2)
              (triple_rot2 x.val y.val z₂ ▸ (oneSkeleton_vertexLink_adj_iff.mp h₂).2.2.2)).elim
          · subst hz1 hz2
            exact ((isNonCollidingShrink_iff_finset.mp hnc) x.val y.val hxy1.ne
              (fun h ↦ hx (Subtype.ext h)) (fun h ↦ hy (Subtype.ext h)) x.property y.property
              (triple_rot2 x.val y.val z₂ ▸ (oneSkeleton_vertexLink_adj_iff.mp h₂).2.2.2)
              (triple_rot2 x.val y.val z₁ ▸ (oneSkeleton_vertexLink_adj_iff.mp h₁).2.2.2)).elim
      rw [himg, hinj.ncard_image]
      exact ⟨hK.link_deg_one_or_two hxy1, (hK.isBoundaryEdge_iff_link_deg_one hxy1).symm.trans
        ⟨fun h ↦ Or.inl ⟨hx, hy, h⟩, fun h ↦ by
          rcases h with ⟨_, _, h⟩ | ⟨hx0, _⟩ | ⟨hy0, _⟩
          · exact h
          · exact (hx hx0).elim
          · exact (hy hy0).elim⟩⟩

/-- Every vertex link in `K.edgeShrink a b hab` is pure of dimension `1` under non-colliding,
nonfacial-triangle-free, boundary-separated contraction. -/
theorem edgeShrink_vertexLink_isPure_one (hK : K.IsSurfaceTriangulation)
    {a b : ι} (hab : a ≠ b) (hadj : K.oneSkeleton.Adj a b) (hnc : K.IsNonCollidingShrink a b)
    (hnnf : ¬ K.InNonfacialTriangle a b)
    (hno_both : ∀ z : ι, ¬ (K.IsBoundaryEdge a z ∧ K.IsBoundaryEdge b z))
    (v : {y : ι // y ≠ b}) : ((K.edgeShrink a b hab).vertexLink v).IsPure 1 := by
  classical
  refine isPure_one_of_card_le_two (fun ρ hρ ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨_, hvρ, hins⟩ := mem_vertexLink_iff.mp hρ
    obtain ⟨_, τ, hτ, himg⟩ := mem_edgeShrink_iff.mp hins
    have h3 := le_trans (himg ▸ Finset.card_image_le) (hK.isPure_two.card_le hτ)
    rw [Finset.card_insert_of_notMem hvρ] at h3; omega
  · obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero
      (s := {z | ((K.edgeShrink a b hab).vertexLink v).oneSkeleton.Adj x z})
      (by rcases (edgeShrink_deg_val hK hab hadj hnc hnnf hno_both
        (mem_vertices_vertexLink_iff.mp hx)).1 with h | h <;> omega)
    exact ⟨w, hw⟩

/-- Away from the contracted vertex `⟨a, hab⟩`, interior and boundary vertices are preserved by
`edgeShrink`. -/
theorem edgeShrink_link_ne (hK : K.IsSurfaceTriangulation)
    {a b : ι} (hab : a ≠ b) (hadj : K.oneSkeleton.Adj a b) (hnc : K.IsNonCollidingShrink a b)
    (hnnf : ¬ K.InNonfacialTriangle a b)
    (hno_both : ∀ z : ι, ¬ (K.IsBoundaryEdge a z ∧ K.IsBoundaryEdge b z))
    {v : {y : ι // y ≠ b}} (hv : v ≠ ⟨a, hab⟩) :
    (K.IsInteriorVertex v.val → (K.edgeShrink a b hab).IsInteriorVertex v) ∧
      (K.IsBoundaryVertex v.val → (K.edgeShrink a b hab).IsBoundaryVertex v) := by
  classical
  have _ : Finite ι := hK.finite
  let q := edgeShrinkMap a b hab
  let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
  let K' := K.edgeShrink a b hab
  have hdeg_val := @edgeShrink_deg_val ι K hK a b hab hadj hnc hnnf hno_both
  have hlink_pure := edgeShrink_vertexLink_isPure_one hK hab hadj hnc hnnf hno_both v
  have hverts : (K'.vertexLink v).vertices = q '' (K.vertexLink v.val).vertices := by
    ext x; simp only [Set.mem_image, mem_vertices_vertexLink_iff]; constructor
    · intro hvx; by_cases hx0 : x = q₀
      · subst hx0; exact ((edgeShrink_adj_left_iff hv).mp hvx.symm).elim
          (fun ha ↦ ⟨a, ha.symm, edgeShrinkMap_left a b hab⟩)
          (fun hb ↦ ⟨b, hb.symm, edgeShrinkMap_right a b hab⟩)
      · exact ⟨x.val, (edgeShrink_adj_ne_iff hv hx0).mp hvx, edgeShrinkMap_of_ne hab x.property⟩
    · rintro ⟨w, hvw, rfl⟩; exact edgeShrink_adj_ne_image hv hvw
  have hne_bot : K'.vertexLink v ≠ ⊥ := by
    rw [← PreAbstractSimplicialComplex.vertices_nonempty_iff, hverts]
    exact (PreAbstractSimplicialComplex.vertices_nonempty_iff.mpr
      ((hK.vertexLink_isLinkCycle_or_isLinkPath v.val).elim
        (fun h ↦ (PreAbstractSimplicialComplex.isLinkCycle_iff.mp h).2.2.1)
        (fun h ↦ (PreAbstractSimplicialComplex.isLinkPath_iff.mp h).2.2.1))).image q
  have hconn_v : ∀ x ∈ (K'.vertexLink v).vertices, ∀ y ∈ (K'.vertexLink v).vertices,
      (K'.vertexLink v).oneSkeleton.Reachable x y := fun x hx y hy ↦ by
    obtain ⟨x₁, hx₁, rfl⟩ := hverts ▸ hx; obtain ⟨y₁, hy₁, rfl⟩ := hverts ▸ hy
    have hrt := (SimpleGraph.reachable_iff_reflTransGen x₁ y₁).mp
      ((hK.vertexLink_isLinkCycle_or_isLinkPath v.val).elim
        (fun h ↦ (PreAbstractSimplicialComplex.isLinkCycle_iff.mp h).2.2.2.1 x₁ hx₁ y₁ hy₁)
        (fun h ↦ (PreAbstractSimplicialComplex.isLinkPath_iff.mp h).2.2.2.1 x₁ hx₁ y₁ hy₁))
    clear hx hy hx₁ hy₁; induction hrt with
    | refl => exact SimpleGraph.Reachable.refl (q x₁)
    | @tail c d _ hcd ih =>
      by_cases hqcd : q c = q d
      · exact hqcd ▸ ih
      · obtain ⟨_, hvc, hvd, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hcd
        have hne_v : ∀ r, v.val ≠ r → v ≠ q r := fun r hvr h ↦
          ((edgeShrinkMap_eq_iff hab v).mp h.symm).elim
            (fun h1 ↦ hvr h1.symm) (fun h2 ↦ hv (Subtype.ext h2.2))
        exact ih.trans (SimpleGraph.Adj.reachable (oneSkeleton_vertexLink_adj_iff.mpr
          ⟨hqcd, hne_v c hvc, hne_v d hvd, edgeShrink_triple_mem_iff.mpr
            ⟨v.val, c, d, edgeShrinkMap_of_ne hab v.property, rfl, rfl, hmem⟩⟩))
  refine ⟨fun hint ↦ isInteriorVertex_iff.mpr (PreAbstractSimplicialComplex.isLinkCycle_iff.mpr
    ⟨Set.toFinite _, hlink_pure, hne_bot, hconn_v, fun x hx ↦
      (hdeg_val (mem_vertices_vertexLink_iff.mp hx)).1.resolve_left fun h1 ↦ by
        rcases (hdeg_val (mem_vertices_vertexLink_iff.mp hx)).2.mp h1 with
          ⟨_, _, h⟩ | ⟨hv0, _⟩ | ⟨_, h⟩
        · exact hK.not_isBoundaryEdge_of_isInteriorVertex hint h
        · exact hv hv0
        · exact h.elim
            (fun h' ↦ hK.not_isBoundaryEdge_of_isInteriorVertex hint (isBoundaryEdge_comm.mp h'))
            (fun h' ↦ hK.not_isBoundaryEdge_of_isInteriorVertex hint
              (isBoundaryEdge_comm.mp h'))⟩),
    fun hbdry ↦ isBoundaryVertex_iff.mpr (PreAbstractSimplicialComplex.isLinkPath_iff.mpr
      ⟨Set.toFinite _, hlink_pure, hne_bot, hconn_v,
        fun x hx ↦ (hdeg_val (mem_vertices_vertexLink_iff.mp hx)).1, ?_⟩)⟩
  have himg1 : {x ∈ (K'.vertexLink v).vertices |
        ({w | (K'.vertexLink v).oneSkeleton.Adj x w}).ncard = 1} =
      q '' {x ∈ (K.vertexLink v.val).vertices |
        ({w | (K.vertexLink v.val).oneSkeleton.Adj x w}).ncard = 1} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, mem_vertices_vertexLink_iff]; constructor
    · rintro ⟨hvx, h1⟩
      have hmk : ∀ w, K.IsBoundaryEdge v.val w → K.oneSkeleton.Adj v.val w ∧
          ({z | (K.vertexLink v.val).oneSkeleton.Adj w z}).ncard = 1 :=
        fun w hw ↦ ⟨(isBoundaryEdge_iff.mp hw).1,
          (hK.isBoundaryEdge_iff_link_deg_one (isBoundaryEdge_iff.mp hw).1).mp hw⟩
      rcases (hdeg_val hvx).2.mp h1 with ⟨_, _, h⟩ | ⟨hv0, _⟩ | ⟨rfl, h⟩
      · exact ⟨x.val, hmk x.val h, edgeShrinkMap_of_ne hab x.property⟩
      · exact (hv hv0).elim
      · exact h.elim (fun h' ↦ ⟨a, hmk a (isBoundaryEdge_comm.mp h'), edgeShrinkMap_left a b hab⟩)
          (fun h' ↦ ⟨b, hmk b (isBoundaryEdge_comm.mp h'), edgeShrinkMap_right a b hab⟩)
    · rintro ⟨w, ⟨hvw, h1⟩, rfl⟩
      have hbe := (hK.isBoundaryEdge_iff_link_deg_one hvw).mpr h1
      have hvqw := edgeShrink_adj_ne_image hv hvw
      refine ⟨hvqw, (hdeg_val hvqw).2.mpr ?_⟩
      by_cases hwb : w = b
      · rw [hwb]
        exact Or.inr (Or.inr ⟨edgeShrinkMap_right a b hab,
          Or.inr (isBoundaryEdge_comm.mp (hwb ▸ hbe))⟩)
      · by_cases hwa : w = a
        · rw [hwa]
          exact Or.inr (Or.inr ⟨edgeShrinkMap_left a b hab,
            Or.inl (isBoundaryEdge_comm.mp (hwa ▸ hbe))⟩)
        · exact Or.inl ⟨hv, fun h ↦ hwa (by simpa [q, q₀, hwb, Subtype.ext_iff] using h),
            by simpa [q, hwb] using hbe⟩
  have hinj1 : Set.InjOn q {x ∈ (K.vertexLink v.val).vertices |
      ({w | (K.vertexLink v.val).oneSkeleton.Adj x w}).ncard = 1} :=
    fun x₁ h₁ x₂ h₂ hq ↦ by
      rcases (edgeShrinkMap_eq_edgeShrinkMap_iff hab).mp hq with rfl | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · rfl
      · subst hx1 hx2
        exact (hno_both v.val
          ⟨isBoundaryEdge_comm.mp
            ((hK.isBoundaryEdge_iff_link_deg_one (mem_vertices_vertexLink_iff.mp h₁.1)).mpr h₁.2),
           isBoundaryEdge_comm.mp
            ((hK.isBoundaryEdge_iff_link_deg_one (mem_vertices_vertexLink_iff.mp h₂.1)).mpr h₂.2)⟩
          ).elim
      · subst hx1 hx2
        exact (hno_both v.val
          ⟨isBoundaryEdge_comm.mp
            ((hK.isBoundaryEdge_iff_link_deg_one (mem_vertices_vertexLink_iff.mp h₂.1)).mpr h₂.2),
           isBoundaryEdge_comm.mp
            ((hK.isBoundaryEdge_iff_link_deg_one (mem_vertices_vertexLink_iff.mp h₁.1)).mpr h₁.2)⟩
          ).elim
  rw [himg1, hinj1.ncard_image,
    (PreAbstractSimplicialComplex.isLinkPath_iff.mp (isBoundaryVertex_iff.mp hbdry)).2.2.2.2.2]

end FaceCountsAndLinks

/-! ### 4. Nontrivial positive and negative separation witnesses -/

section Witnesses

private def squareDisk : AbstractSimplicialComplex (Fin 4) :=
  ofTriangles {{0, 1, 2}, {0, 2, 3}} (fun v ↦ by fin_cases v <;> simp)

private def bipyramidFive : AbstractSimplicialComplex (Fin 5) :=
  ofTriangles {{0, 1, 3}, {1, 2, 3}, {2, 0, 3}, {0, 1, 4}, {1, 2, 4}, {2, 0, 4}}
    (fun v ↦ by fin_cases v <;> simp)

private def invParityFin {n : ℕ} (a b c : Fin n) : Bool :=
  xor (xor (decide (b < a)) (decide (c < a))) (decide (c < b))

private lemma invParityFin_swap12 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) :
    invParityFin b a c = !invParityFin a b c := by
  have hlt : decide (a < b) = !decide (b < a) := by
    rcases lt_or_gt_of_ne hab with h | h <;> simp [h, not_lt_of_gt h]
  simp only [invParityFin, hlt]
  cases decide (b < a) <;> cases decide (c < a) <;> cases decide (c < b) <;> decide

private lemma invParityFin_swap23 {n : ℕ} {a b c : Fin n} (hbc : b ≠ c) :
    invParityFin a c b = !invParityFin a b c := by
  have hlt : decide (b < c) = !decide (c < b) := by
    rcases lt_or_gt_of_ne hbc with h | h <;> simp [h, not_lt_of_gt h]
  simp only [invParityFin, hlt]
  cases decide (b < a) <;> cases decide (c < a) <;> cases decide (c < b) <;> decide

private lemma faceCount_ofTriangles_eq {n : ℕ} {F : Finset (Finset (Fin n))}
    {hc : ∀ v : Fin n, ∃ t ∈ F, v ∈ t} (k : ℕ) :
    (ofTriangles F hc).faceCount k =
      ((Finset.univ : Finset (Finset (Fin n))).filter fun σ ↦
        σ.Nonempty ∧ (∃ t ∈ F, σ ⊆ t) ∧ σ.card = k + 1).card := by
  rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
  congr 1; ext σ; simp [mem_ofTriangles_iff, and_assoc]

private lemma eulerChar_ofTriangles_eq {n : ℕ} {F : Finset (Finset (Fin n))}
    {hc : ∀ v : Fin n, ∃ t ∈ F, v ∈ t} (h3 : ∀ t ∈ F, t.card ≤ 3) :
    (ofTriangles F hc).eulerChar =
      ((ofTriangles F hc).faceCount 0 : ℤ) - (ofTriangles F hc).faceCount 1 +
        (ofTriangles F hc).faceCount 2 := by
  rw [eulerChar_eq_sum_faceCount (Set.toFinite _) (fun σ hσ ↦ by
    obtain ⟨_, t, ht, hsub⟩ := mem_ofTriangles_iff.mp hσ
    exact (Finset.card_le_card hsub).trans (h3 t ht))]
  simp [Finset.sum_range_succ]; omega

private lemma isNonCollidingShrink_squareDisk : squareDisk.IsNonCollidingShrink 2 3 := by
  rw [isNonCollidingShrink_iff_finset]
  intro c d hcd hc2 hd2 hc3 hd3 h2 h3
  clear h2; rw [squareDisk, mem_ofTriangles_iff] at h3
  revert c d hcd hc2 hd2 hc3 hd3 h3; decide

/-- Positive and negative witnesses for `IsNonCollidingShrink` on `Fin 4`. -/
theorem exists_isNonCollidingShrink_and_not_fin_four :
    (∃ K : AbstractSimplicialComplex (Fin 4), K.IsNonCollidingShrink 2 3) ∧
      (∃ K : AbstractSimplicialComplex (Fin 4), ¬ K.IsNonCollidingShrink 0 1) := by
  refine ⟨⟨squareDisk, isNonCollidingShrink_squareDisk⟩, ⟨sphereTetrahedron, ?_⟩⟩
  rw [isNonCollidingShrink_iff_finset]; push Not
  refine ⟨2, 3, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩ <;>
    (rw [sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff]; decide)

private def bipyramidShrinkEquiv :
    (bipyramidFive.edgeShrink 0 3 (by decide)).toPreAbstractSimplicialComplex.SimplicialEquiv
      sphereTetrahedron.toPreAbstractSimplicialComplex :=
  let eqv : {y : Fin 5 // y ≠ 3} ≃ Fin 4 :=
    { toFun := fun y ↦ if h : y.val.val < 3 then ⟨y.val.val, by omega⟩ else 3
      invFun := fun x ↦
        if h : x.val < 3 then
          ⟨⟨x.val, by omega⟩, fun he ↦ by have := congrArg Fin.val he; simp at this; omega⟩
        else ⟨4, by decide⟩
      left_inv := fun ⟨y, hy⟩ ↦ by fin_cases y <;> first | exact (hy rfl).elim | rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  ⟨eqv, fun σ ↦ by
    rw [mem_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex,
      sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff, mem_edgeShrink_iff,
      Finset.map_nonempty, Finset.ssubset_univ_iff]
    constructor
    · rintro ⟨hne, hne_m⟩
      have hne_u : σ ≠ Finset.univ := fun hu ↦ hne_m (Finset.eq_univ_iff_forall.mpr fun x ↦
        Finset.mem_map.mpr ⟨eqv.symm x, hu ▸ Finset.mem_univ _, eqv.apply_symm_apply x⟩)
      obtain ⟨z, hz⟩ : ∃ z : {y : Fin 5 // y ≠ 3}, z ∉ σ := by
        by_contra hall; push Not at hall; exact hne_u (Finset.eq_univ_iff_forall.mpr hall)
      let t : Finset (Fin 5) :=
        match z.val with | 0 => {1, 2, 4} | 1 => {2, 0, 4} | 2 => {0, 1, 4} | _ => {1, 2, 3}
      have hsub : σ ⊆ t.image (edgeShrinkMap 0 3 (by decide)) := fun x hx ↦ by
        have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
        rcases z with ⟨z, hzb⟩; rcases x with ⟨x, hxb⟩
        fin_cases z <;> fin_cases x <;>
          first
          | exact (hzb rfl).elim
          | exact (hxb rfl).elim
          | simp_all [t, edgeShrinkMap_of_ne, edgeShrinkMap_right]
      refine ⟨hne, t.filter fun u ↦ edgeShrinkMap 0 3 (by decide) u ∈ σ, ?_, ?_⟩
      · rw [bipyramidFive, mem_ofTriangles_iff]
        obtain ⟨y, hy⟩ := hne; obtain ⟨u, hut, huy⟩ := Finset.mem_image.mp (hsub hy)
        refine ⟨⟨u, Finset.mem_filter.mpr ⟨hut, huy.symm ▸ hy⟩⟩, t, ?_, Finset.filter_subset _ _⟩
        rcases z with ⟨z, hzb⟩; fin_cases z <;> first | exact (hzb rfl).elim | simp [t]
      · ext y; simp only [Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, ⟨_, h⟩, hq⟩ ↦ hq ▸ h, fun hy ↦
          let ⟨u, hut, huy⟩ := Finset.mem_image.mp (hsub hy); ⟨u, ⟨hut, huy.symm ▸ hy⟩, huy⟩⟩
    · rintro ⟨hσne, τ, hτ, himg⟩
      refine ⟨hσne, fun hu ↦ ?_⟩
      rw [bipyramidFive, mem_ofTriangles_iff] at hτ
      obtain ⟨_, t, ht, hsub⟩ := hτ
      have ht3 : t.card ≤ 3 :=
        (by decide : ∀ s ∈ ({{0, 1, 3}, {1, 2, 3}, {2, 0, 3}, {0, 1, 4},
          {1, 2, 4}, {2, 0, 4}} : Finset (Finset (Fin 5))), s.card ≤ 3) t ht
      have hle3 : σ.card ≤ 3 :=
        (himg ▸ Finset.card_image_le).trans ((Finset.card_le_card hsub).trans ht3)
      have hc : (σ.map eqv.toEmbedding).card = 4 := by rw [hu, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_map] at hc; omega⟩

/-- Positive (`Fin 5` bipyramid) and negative (`Fin 4` tetrahedron) witnesses for
`IsShrinkableClosed`. -/
theorem exists_isShrinkableClosed_and_not :
    (∃ K : AbstractSimplicialComplex (Fin 5), K.IsShrinkableClosed 0 3) ∧
      (∃ K : AbstractSimplicialComplex (Fin 4),
        K.IsClosedSurfaceTriangulation ∧ ¬ K.IsShrinkableClosed 0 1) := by
  have hs := isSphereTriangulation_iff.mp isSphereTriangulation_sphereTetrahedron
  constructor
  · refine ⟨bipyramidFive, isShrinkableClosed_iff.mpr ⟨by decide, ?_, ?_, ?_, ?_⟩⟩
    · exact oneSkeleton_adj.mpr ⟨by decide, by rw [bipyramidFive, mem_ofTriangles_iff]; decide⟩
    · exact (isClosedSurfaceTriangulation_iff_of_simplicialEquiv bipyramidShrinkEquiv).mp hs.1
    · rw [← eulerChar_eq_of_simplicialEquiv bipyramidShrinkEquiv, hs.2.2,
        bipyramidFive, eulerChar_ofTriangles_eq (by decide), faceCount_ofTriangles_eq,
        faceCount_ofTriangles_eq, faceCount_ofTriangles_eq]; decide
    · have hor' : (bipyramidFive.edgeShrink 0 3 (by decide)).IsCombinatoriallyOrientable :=
        (isCombinatoriallyOrientable_iff_of_simplicialEquiv bipyramidShrinkEquiv).mp hs.2.1
      have hor : bipyramidFive.IsCombinatoriallyOrientable := by
        let flip (x y z : Fin 5) : Bool :=
          (({x, y, z} : Finset (Fin 5)) == {0, 2, 3}) ||
          (({x, y, z} : Finset (Fin 5)) == {0, 1, 4}) ||
          (({x, y, z} : Finset (Fin 5)) == {1, 2, 4})
        refine isCombinatoriallyOrientable_iff_finset.mpr
          ⟨fun x y z ↦ xor (flip x y z) (invParityFin x y z), fun a b c hab' hbc _ _ ↦ ?_,
            fun a b c d hab' hac hbc had hbd hcd h1 h2 ↦ ?_⟩
        · have hf12 : flip b a c = flip a b c := by simp only [flip, triple_swap12 a b c]
          have hf23 : flip a c b = flip a b c := by simp only [flip, triple_swap23 a b c]
          simp only [hf12, hf23, invParityFin_swap12 hab', invParityFin_swap23 hbc]
          cases flip a b c <;> cases invParityFin a b c <;> decide
        · rw [bipyramidFive, mem_ofTriangles_iff] at h1 h2
          fin_cases c <;> (revert a b d hab' hac hbc had hbd hcd h1 h2; decide)
      exact iff_of_true hor' hor
  · refine ⟨sphereTetrahedron, hs.1, fun h ↦ ?_⟩
    obtain ⟨hab, -, hK', -, -⟩ := isShrinkableClosed_iff.mp h
    have h4 := hK'.four_le_natCard
    have h3 := natCard_ne_add_one (1 : Fin 4)
    rw [Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin] at h3; omega

private def squareDiskShrinkEquiv :
    (squareDisk.edgeShrink 2 3 (by decide)).toPreAbstractSimplicialComplex.SimplicialEquiv
      diskSingleTriangle.toPreAbstractSimplicialComplex :=
  let eqv : {y : Fin 4 // y ≠ 3} ≃ Fin 3 :=
    { toFun := fun y ↦ ⟨y.val.val, by
        have := y.val.isLt; have h3 : y.val.val ≠ 3 := fun h ↦ y.property (Fin.ext h); omega⟩
      invFun := fun x ↦ ⟨⟨x.val, by omega⟩, by fin_cases x <;> decide⟩
      left_inv := fun ⟨y, hy⟩ ↦ by fin_cases y <;> first | exact (hy rfl).elim | rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  ⟨eqv, fun σ ↦ by
    have hd : ∀ τ : Finset (Fin 3), τ ∈ diskSingleTriangle ↔ τ.Nonempty := fun τ ↦ by
      change τ ∈ diskSingleTriangle.faces ↔ _
      rw [diskSingleTriangle_def, Set.mem_ofPred_eq]
      exact ⟨And.left, fun h ↦ ⟨h, fun x _ ↦ by fin_cases x <;> simp⟩⟩
    rw [mem_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex,
      hd, Finset.map_nonempty, mem_edgeShrink_iff]
    refine ⟨fun hσne ↦ ⟨hσne, σ.image Subtype.val, ?_, ?_⟩, And.left⟩
    · rw [squareDisk, mem_ofTriangles_iff]
      refine ⟨hσne.image _, {0, 1, 2}, by simp, fun x hx ↦ ?_⟩
      obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_image.mp hx
      fin_cases y <;> first | exact (hy rfl).elim | simp
    · ext ⟨y, hy⟩; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨⟨z, hz⟩, hzσ, rfl⟩, hq⟩ ↦ by
          rw [edgeShrinkMap_of_ne (by decide) hz] at hq; exact hq ▸ hzσ,
        fun hyσ ↦ ⟨y, ⟨⟨y, hy⟩, hyσ, rfl⟩, edgeShrinkMap_of_ne (by decide) hy⟩⟩⟩

/-- Positive (`Fin 4` square disk) and negative (`Fin 3` single triangle) witnesses for
`IsShrinkableOncePunctured`. -/
theorem exists_isShrinkableOncePunctured_and_not :
    (∃ K : AbstractSimplicialComplex (Fin 4), K.IsShrinkableOncePunctured 2 3) ∧
      (∃ K : AbstractSimplicialComplex (Fin 3),
        K.IsOncePuncturedSurfaceTriangulation ∧ ¬ K.IsShrinkableOncePunctured 0 1) := by
  have hd := isDiskTriangulation_iff.mp isDiskTriangulation_diskSingleTriangle
  constructor
  · refine ⟨squareDisk, isShrinkableOncePunctured_iff.mpr
      ⟨by decide, ?_, isNonCollidingShrink_squareDisk, ?_, ?_, ?_⟩⟩
    · exact oneSkeleton_adj.mpr ⟨by decide, by rw [squareDisk, mem_ofTriangles_iff]; decide⟩
    · exact (isOncePuncturedSurfaceTriangulation_iff_of_simplicialEquiv
        squareDiskShrinkEquiv).mp hd.1
    · rw [← eulerChar_eq_of_simplicialEquiv squareDiskShrinkEquiv, hd.2.2,
        squareDisk, eulerChar_ofTriangles_eq (by decide), faceCount_ofTriangles_eq,
        faceCount_ofTriangles_eq, faceCount_ofTriangles_eq]; decide
    · have hor' : (squareDisk.edgeShrink 2 3 (by decide)).IsCombinatoriallyOrientable :=
        (isCombinatoriallyOrientable_iff_of_simplicialEquiv squareDiskShrinkEquiv).mp hd.2.1
      have hor : squareDisk.IsCombinatoriallyOrientable := by
        refine isCombinatoriallyOrientable_iff_finset.mpr ⟨invParityFin,
          fun _ _ _ hab' hbc _ _ ↦ ⟨invParityFin_swap12 hab', invParityFin_swap23 hbc⟩,
          fun a b c d hab' hac hbc had hbd hcd h1 h2 ↦ ?_⟩
        rw [squareDisk, mem_ofTriangles_iff] at h1 h2
        fin_cases c <;> (revert a b d hab' hac hbc had hbd hcd h1 h2; decide)
      exact iff_of_true hor' hor
  · refine ⟨diskSingleTriangle, hd.1, fun h ↦ ?_⟩
    obtain ⟨hab, -, -, hK', -, -⟩ := isShrinkableOncePunctured_iff.mp h
    obtain ⟨σ, -, -, hσ3⟩ :=
      hK'.isSurfaceTriangulation.isPure_two.exists_coface
        ((diskSingleTriangle.edgeShrink 0 1 hab).singleton_mem ⟨0, hab⟩)
    have hle : σ.card ≤ Fintype.card {y : Fin 3 // y ≠ 1} := Finset.card_le_univ σ
    have h2 : Fintype.card {y : Fin 3 // y ≠ 1} = 2 := by decide
    omega

end Witnesses

end AbstractSimplicialComplex
