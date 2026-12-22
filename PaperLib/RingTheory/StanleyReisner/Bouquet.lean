module

public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDepth
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.RingTheory.GradedResolution.PowersOfVars
import Mathlib.Algebra.Field.ULift
import TauCeti.Algebra.Homology.Ext.Equivalence
public import PaperLib.Combinatorics.SimpleGraph.ChordalMetric

/-! # Bouquets, Kimura's Projective Dimension Theorem, and Chordal Graph Edge Rings

Over a field `k` and finite vertex type `V`, this module develops Kimura's bouquet theory for
projective dimension of graph edge rings `G.EdgeRing k = MvPolynomial V k ⧸ G.edgeIdeal k`,
establishes Kimura's and Morelli's exact combinatorial formulas for projective dimension and depth
of chordal graph edge rings, and proves the `P_4` sharpness witness (`SimpleGraph.pathGraph 4`) for
simplicial-vertex deletion.

## Main declarations

- `SimpleGraph.isInducedMatching_iff_disjoint`, `SimpleGraph.Bouquet`, `SimpleGraph.Bouquet.verts`,
  `SimpleGraph.Bouquet.stems`, `SimpleGraph.Bouquet.map`, `SimpleGraph.bouquetFlowers`,
  `SimpleGraph.bouquetRoots`, `SimpleGraph.bouquetStems`, `SimpleGraph.AreVertexDisjointBouquets`,
  `SimpleGraph.IsStronglyDisjointBouquets`, `SimpleGraph.IsSemiStronglyDisjointBouquets`.
- `SimpleGraph.IsStronglyDisjointBouquets.isSemiStronglyDisjointBouquets`,
  `SimpleGraph.ncard_bouquetFlowers_le_edgeRingProjDim_of_isSemiStronglyDisjointBouquets`,
  `SimpleGraph.ncard_bouquetFlowers_le_edgeRingProjDim_of_isStronglyDisjointBouquets`.
- `SimpleGraph.edgeIdeal_sup_span_X`, `SimpleGraph.edgeIdeal_colon_singleton_X`,
  `SimpleGraph.edgeRingProjDim_le_max_deleteClosedNbr_deleteVert`,
  `SimpleGraph.IsChordal.exists_isSemiStronglyDisjointBouquets_ncard_eq_edgeRingProjDim`,
  `SimpleGraph.IsChordal.exists_isMinimalVertexCover_ncard_eq_edgeRingProjDim`,
  `SimpleGraph.IsChordal.isGreatest_ncard_bouquetFlowers`,
  `SimpleGraph.IsChordal.isGreatest_ncard_isMinimalVertexCover`,
  `SimpleGraph.IsChordal.edgeRingProjDim_eq_sSup_ncard_bouquetFlowers`,
  `SimpleGraph.IsChordal.edgeRingProjDim_eq_sSup_ncard_isMinimalVertexCover`.
- `SimpleGraph.indepNum_eq_max_deleteClosedNbr_deleteVert`,
  `SimpleGraph.IsSimplicial.indepNum_eq_deleteClosedNbr_add_one`,
  `SimpleGraph.IsMinimalVertexCover.neighborSet_union`,
  `SimpleGraph.min_deleteClosedNbr_deleteVert_le_edgeRingDepth`,
  `SimpleGraph.IsChordal.edgeRingDepth_le_deleteClosedNbr_add_one`,
  `SimpleGraph.IsChordal.min_le_edgeRingDepth_and_le_deleteClosedNbr_add_one`,
  `SimpleGraph.IsChordal.edgeRingProjDim_eq_max_of_adj_isSimplicial`,
  `SimpleGraph.IsChordal.edgeRingDepth_eq_min_of_adj_isSimplicial`,
  `SimpleGraph.IsPerfectElimination.isSimplicial_zero`.
- `SimpleGraph.isPerfectElimination_pathGraph_four`, 
  `SimpleGraph.isSimplicial_pathGraph_four_zero`, `SimpleGraph.edgeRingProjDim_pathGraph_four`,
  `SimpleGraph.edgeRingDepth_pathGraph_four`,
  `SimpleGraph.edgeRingProjDim_pathGraph_four_deleteZero`,
  `SimpleGraph.edgeRingDepth_pathGraph_four_deleteZero`,
  `SimpleGraph.edgeRingDepth_pathGraph_four_deleteClosedNbrZero`,
  `SimpleGraph.min_lt_edgeRingDepth_pathGraph_four`,
  `SimpleGraph.pathGraph_four_simplicial_deletion_witness_rat`.

## References

* Akihiro Higashitani, Akane Kanno, Ryota Ueji, *Behaviors of pairs of dimensions and depths of
  edge ideals*, arXiv:2301.04763 (2023) (CC BY 4.0). -/

public section

namespace SimpleGraph

open CategoryTheory CategoryTheory.Abelian

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-! ### 1. Induced Matchings, Bouquets, and Disjoint Bouquet Families -/

section BouquetsAndDisjointness
universe u w
variable {V : Type u} {W : Type w}

/-- Disjoint-endpoint characterization of `SimpleGraph.IsInducedMatching`: `M ⊆ G.edgeSet` is an
induced matching of `G` if and only if distinct edges `e, e' ∈ M` have disjoint vertex sets and no
edge `e'' ∈ G.edgeSet` meets both `e` and `e'`. -/
theorem isInducedMatching_iff_disjoint {G : SimpleGraph V} {M : Set (Sym2 V)} :
    G.IsInducedMatching M ↔
      M ⊆ G.edgeSet ∧
        ∀ ⦃e e' : Sym2 V⦄, e ∈ M → e' ∈ M → e ≠ e' →
          Disjoint {v : V | v ∈ e} {v : V | v ∈ e'} ∧
            ¬ ∃ e'' ∈ G.edgeSet,
              ¬ Disjoint {v : V | v ∈ e} {v : V | v ∈ e''} ∧
                ¬ Disjoint {v : V | v ∈ e'} {v : V | v ∈ e''} := by
  rw [isInducedMatching_iff]
  refine ⟨fun ⟨hsub, hpair⟩ ↦ ⟨hsub, fun e e' he he' hne ↦ ⟨?_, ?_⟩⟩,
    fun ⟨hsub, hpair⟩ ↦ ⟨hsub, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩⟩
  · exact Set.disjoint_left.mpr fun v hve hve' ↦ (hpair he he' hne hve hve').1 rfl
  · rintro ⟨e'', he'', h1, h2⟩
    obtain ⟨u, hue, hue''⟩ := Set.not_disjoint_iff.mp h1
    obtain ⟨z, hze', hze''⟩ := Set.not_disjoint_iff.mp h2
    induction e'' using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he''
      obtain ⟨huz_ne, hnadj⟩ := hpair he he' hne hue hze'
      rcases Sym2.mem_iff.mp hue'' with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hze'' with rfl | rfl
      · exact huz_ne rfl
      · exact hnadj hab
      · exact hnadj hab.symm
      · exact huz_ne rfl
  · obtain ⟨hdisj, hno⟩ := hpair he₁ he₂ hne
    refine ⟨fun huv ↦ Set.disjoint_left.mp hdisj hu (huv ▸ hv), fun hadj ↦ hno ?_⟩
    exact ⟨s(u, v), hadj,
      Set.not_disjoint_iff.mpr ⟨u, hu, Sym2.mem_mk_left u v⟩,
      Set.not_disjoint_iff.mpr ⟨v, hv, Sym2.mem_mk_right u v⟩⟩

/-- A **bouquet** `B = (w; F)` of a simple graph `G : SimpleGraph V` consists of a root vertex
`root : V` and a nonempty finite set `flowers : Finset V` of neighbors of `root` in `G`. -/
@[ext]
structure Bouquet (G : SimpleGraph V) where
  /-- The root vertex `w` of the bouquet. -/
  root : V
  /-- The nonempty finite set `F` of flower vertices of the bouquet. -/
  flowers : Finset V
  /-- Nonemptiness of the flower set `F`. -/
  flowers_nonempty : flowers.Nonempty
  /-- Every flower vertex is adjacent to the root in `G` (`F ⊆ N_G(w)`). -/
  adj_of_mem_flowers : ∀ ⦃z : V⦄, z ∈ flowers → G.Adj root z

namespace Bouquet
section Basic
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- On a finite vertex type `V`, the type `G.Bouquet` of bouquets of `G` is finite. -/
instance instFinite [Finite V] (G : SimpleGraph V) : Finite G.Bouquet :=
  Finite.of_injective (fun B : G.Bouquet ↦ (B.root, B.flowers)) fun _ _ h ↦
    Bouquet.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- The root of a bouquet never belongs to its flower set (`G` is loopless). -/
@[simp] theorem root_notMem_flowers (B : G.Bouquet) : B.root ∉ B.flowers :=
  fun h ↦ (G.ne_of_adj (B.adj_of_mem_flowers h) rfl).elim

/-- Every flower of `B` lies in `G.neighborSet B.root`. -/
theorem flowers_subset_neighborSet (B : G.Bouquet) :
    (B.flowers : Set V) ⊆ G.neighborSet B.root := fun _ hz ↦ B.adj_of_mem_flowers hz

/-- The vertex set `V(B) = insert B.root B.flowers = {B.root} ∪ B.flowers` of a bouquet `B`. -/
def verts (B : G.Bouquet) : Set V := insert B.root (B.flowers : Set V)

lemma verts_def (B : G.Bouquet) : B.verts = insert B.root (B.flowers : Set V) := (rfl)

lemma verts_eq_singleton_union (B : G.Bouquet) : B.verts = {B.root} ∪ (B.flowers : Set V) := by
  rw [verts_def, Set.singleton_union]

@[simp, grind =] lemma mem_verts {B : G.Bouquet} {v : V} :
    v ∈ B.verts ↔ v = B.root ∨ v ∈ B.flowers := Set.mem_insert_iff

/-- The root of `B` belongs to `B.verts`. -/
theorem root_mem_verts (B : G.Bouquet) : B.root ∈ B.verts := Set.mem_insert B.root _

/-- Every flower of `B` belongs to `B.verts`. -/
theorem flowers_subset_verts (B : G.Bouquet) : (B.flowers : Set V) ⊆ B.verts :=
  Set.subset_insert B.root _

/-- The vertex set `B.verts` of any bouquet `B` is finite. -/
theorem finite_verts (B : G.Bouquet) : B.verts.Finite := B.flowers.finite_toSet.insert B.root

/-- `B.verts.ncard` equals `B.flowers.card + 1`. -/
@[simp] theorem ncard_verts (B : G.Bouquet) : B.verts.ncard = B.flowers.card + 1 := by
  rw [verts_def, Set.ncard_insert_of_notMem (by simp) B.flowers.finite_toSet, Set.ncard_coe_finset]

/-- The set of stem edges `E(B) = {s(B.root, z) | z ∈ B.flowers}` of a bouquet `B`. -/
def stems (B : G.Bouquet) : Set (Sym2 V) := {e : Sym2 V | ∃ z ∈ B.flowers, e = s(B.root, z)}

lemma stems_def (B : G.Bouquet) :
    B.stems = {e : Sym2 V | ∃ z ∈ B.flowers, e = s(B.root, z)} := (rfl)

@[simp, grind =] lemma mem_stems {B : G.Bouquet} {e : Sym2 V} :
    e ∈ B.stems ↔ ∃ z ∈ B.flowers, e = s(B.root, z) := Iff.rfl

/-- `s(B.root, z)` is a stem of `B` if and only if `z ∈ B.flowers`. -/
@[grind =] theorem mk_mem_stems_iff {B : G.Bouquet} {z : V} :
    s(B.root, z) ∈ B.stems ↔ z ∈ B.flowers := by
  rw [mem_stems]
  refine ⟨fun ⟨z', hz', heq⟩ ↦ ?_, fun hz ↦ ⟨z, hz, rfl⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨hrz', rfl⟩
  · exact hz'
  · exact (B.root_notMem_flowers (hrz' ▸ hz')).elim

/-- Every bouquet possesses at least one stem edge. -/
theorem stems_nonempty (B : G.Bouquet) : B.stems.Nonempty := by
  obtain ⟨z, hz⟩ := B.flowers_nonempty; exact ⟨s(B.root, z), z, hz, rfl⟩

/-- Every stem of `B` is an edge of `G`. -/
theorem stems_subset_edgeSet (B : G.Bouquet) : B.stems ⊆ G.edgeSet := by
  rintro _ ⟨z, hz, rfl⟩; exact B.adj_of_mem_flowers hz

/-- The root of `B` is an endpoint of every stem `e ∈ B.stems`. -/
theorem root_mem_of_mem_stems {B : G.Bouquet} {e : Sym2 V} (he : e ∈ B.stems) : B.root ∈ e := by
  obtain ⟨z, -, rfl⟩ := he; exact Sym2.mem_mk_left B.root z

/-- Every endpoint of a stem `e ∈ B.stems` belongs to `B.verts`. -/
theorem mem_verts_of_mem_stems {B : G.Bouquet} {e : Sym2 V} (he : e ∈ B.stems) {u : V}
    (hu : u ∈ e) : u ∈ B.verts := by
  obtain ⟨z, hz, rfl⟩ := he
  exact (Sym2.mem_iff.mp hu).elim (· ▸ B.root_mem_verts) fun h ↦ h ▸ B.flowers_subset_verts hz

/-- Pushforward of a bouquet along an induced-subgraph embedding `f : G ↪g H`. -/
def map (f : G ↪g H) (B : G.Bouquet) : H.Bouquet where
  root := f B.root
  flowers := B.flowers.map f.toEmbedding
  flowers_nonempty := B.flowers_nonempty.map
  adj_of_mem_flowers := by
    intro z hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
    exact f.map_adj_iff.mpr (B.adj_of_mem_flowers hu)

lemma map_def (f : G ↪g H) (B : G.Bouquet) :
    B.map f =
      { root := f B.root, flowers := B.flowers.map f.toEmbedding,
        flowers_nonempty := B.flowers_nonempty.map,
        adj_of_mem_flowers := fun {_} hz ↦
          let ⟨_, hu, hfu⟩ := Finset.mem_map.mp hz
          hfu ▸ f.map_adj_iff.mpr (B.adj_of_mem_flowers hu) } := (rfl)

@[simp, grind =] lemma map_root (f : G ↪g H) (B : G.Bouquet) : (B.map f).root = f B.root := (rfl)

@[simp, grind =] lemma map_flowers (f : G ↪g H) (B : G.Bouquet) :
    (B.map f).flowers = B.flowers.map f.toEmbedding := (rfl)

/-- `Bouquet.map f` is injective for every `f : G ↪g H`. -/
theorem map_injective (f : G ↪g H) : Function.Injective (Bouquet.map f) := fun _ _ h ↦
  Bouquet.ext (f.injective (congrArg Bouquet.root h))
    (Finset.map_injective f.toEmbedding (congrArg Bouquet.flowers h))

/-- Vertex set of `B.map f`. -/
@[simp] theorem verts_map (f : G ↪g H) (B : G.Bouquet) : (B.map f).verts = f '' B.verts := by
  rw [verts_def, verts_def, map_root, map_flowers, Finset.coe_map, Set.image_insert_eq]; rfl

/-- Stem set of `B.map f`. -/
@[simp] theorem stems_map (f : G ↪g H) (B : G.Bouquet) :
    (B.map f).stems = Sym2.map f '' B.stems := by
  ext e; simp only [mem_stems, map_root, map_flowers, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Set.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨s(B.root, z), ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨f z, ⟨z, hz, rfl⟩, rfl⟩

end Basic
end Bouquet

/-- The union `F(ℬ) = ⋃ B ∈ ℬ, B.flowers` of flower sets of a family `ℬ : Set G.Bouquet`. -/
def bouquetFlowers (G : SimpleGraph V) (ℬ : Set G.Bouquet) : Set V := ⋃ B ∈ ℬ, (B.flowers : Set V)

lemma bouquetFlowers_def (G : SimpleGraph V) (ℬ : Set G.Bouquet) :
    G.bouquetFlowers ℬ = ⋃ B ∈ ℬ, (B.flowers : Set V) := (rfl)

@[simp, grind =] lemma mem_bouquetFlowers_iff {G : SimpleGraph V} {ℬ : Set G.Bouquet} {v : V} :
    v ∈ G.bouquetFlowers ℬ ↔ ∃ B ∈ ℬ, v ∈ B.flowers := by simp [bouquetFlowers_def]

@[simp] lemma bouquetFlowers_empty (G : SimpleGraph V) : G.bouquetFlowers ∅ = ∅ := by
  simp [bouquetFlowers_def]

@[simp] lemma bouquetFlowers_singleton (G : SimpleGraph V) (B : G.Bouquet) :
    G.bouquetFlowers {B} = (B.flowers : Set V) := by simp [bouquetFlowers_def]

/-- `bouquetFlowers` on `insert B ℬ`. -/
theorem bouquetFlowers_insert (G : SimpleGraph V) (B : G.Bouquet) (ℬ : Set G.Bouquet) :
    G.bouquetFlowers (insert B ℬ) = (B.flowers : Set V) ∪ G.bouquetFlowers ℬ := by
  simp [bouquetFlowers_def]

/-- The set `R(ℬ) = {B.root | B ∈ ℬ}` of root vertices of a family `ℬ : Set G.Bouquet`. -/
def bouquetRoots (G : SimpleGraph V) (ℬ : Set G.Bouquet) : Set V := Bouquet.root '' ℬ

lemma bouquetRoots_def (G : SimpleGraph V) (ℬ : Set G.Bouquet) :
    G.bouquetRoots ℬ = Bouquet.root '' ℬ := (rfl)

@[simp, grind =] lemma mem_bouquetRoots_iff {G : SimpleGraph V} {ℬ : Set G.Bouquet} {v : V} :
    v ∈ G.bouquetRoots ℬ ↔ ∃ B ∈ ℬ, B.root = v := Set.mem_image _ _ _

@[simp] lemma bouquetRoots_empty (G : SimpleGraph V) : G.bouquetRoots ∅ = ∅ := Set.image_empty _

@[simp] lemma bouquetRoots_singleton (G : SimpleGraph V) (B : G.Bouquet) :
    G.bouquetRoots {B} = {B.root} := Set.image_singleton

/-- `bouquetRoots` on `insert B ℬ`. -/
theorem bouquetRoots_insert (G : SimpleGraph V) (B : G.Bouquet) (ℬ : Set G.Bouquet) :
    G.bouquetRoots (insert B ℬ) = insert B.root (G.bouquetRoots ℬ) := Set.image_insert_eq

/-- The union `S(ℬ) = ⋃ B ∈ ℬ, B.stems` of stem sets of a family `ℬ : Set G.Bouquet`. -/
def bouquetStems (G : SimpleGraph V) (ℬ : Set G.Bouquet) : Set (Sym2 V) := ⋃ B ∈ ℬ, B.stems

lemma bouquetStems_def (G : SimpleGraph V) (ℬ : Set G.Bouquet) :
    G.bouquetStems ℬ = ⋃ B ∈ ℬ, B.stems := (rfl)

@[simp, grind =] lemma mem_bouquetStems_iff {G : SimpleGraph V} {ℬ : Set G.Bouquet} {e : Sym2 V} :
    e ∈ G.bouquetStems ℬ ↔ ∃ B ∈ ℬ, e ∈ B.stems := by simp [bouquetStems_def]

@[simp] lemma bouquetStems_empty (G : SimpleGraph V) : G.bouquetStems ∅ = ∅ := by
  simp [bouquetStems_def]

@[simp] lemma bouquetStems_singleton (G : SimpleGraph V) (B : G.Bouquet) :
    G.bouquetStems {B} = B.stems := by simp [bouquetStems_def]

/-- Every stem in `G.bouquetStems ℬ` is an edge of `G`. -/
theorem bouquetStems_subset_edgeSet (G : SimpleGraph V) (ℬ : Set G.Bouquet) :
    G.bouquetStems ℬ ⊆ G.edgeSet := Set.iUnion₂_subset fun B _ ↦ B.stems_subset_edgeSet

/-- A family `ℬ : Set G.Bouquet` is **pairwise vertex-disjoint** if `Disjoint B₁.verts B₂.verts`
holds for all distinct `B₁, B₂ ∈ ℬ`. -/
def AreVertexDisjointBouquets (G : SimpleGraph V) (ℬ : Set G.Bouquet) : Prop :=
  ℬ.Pairwise fun B₁ B₂ ↦ Disjoint B₁.verts B₂.verts

lemma areVertexDisjointBouquets_def (G : SimpleGraph V) (ℬ : Set G.Bouquet) :
    G.AreVertexDisjointBouquets ℬ = ℬ.Pairwise fun B₁ B₂ ↦ Disjoint B₁.verts B₂.verts := (rfl)

@[grind =] lemma areVertexDisjointBouquets_iff {G : SimpleGraph V} {ℬ : Set G.Bouquet} :
    G.AreVertexDisjointBouquets ℬ ↔
      ∀ ⦃B₁ : G.Bouquet⦄, B₁ ∈ ℬ → ∀ ⦃B₂ : G.Bouquet⦄, B₂ ∈ ℬ → B₁ ≠ B₂ →
        Disjoint B₁.verts B₂.verts := Iff.rfl

@[simp] lemma areVertexDisjointBouquets_empty (G : SimpleGraph V) :
    G.AreVertexDisjointBouquets ∅ := Set.pairwise_empty _

@[simp] lemma areVertexDisjointBouquets_singleton (G : SimpleGraph V) (B : G.Bouquet) :
    G.AreVertexDisjointBouquets {B} := Set.pairwise_singleton B _

/-- A family `ℬ : Set G.Bouquet` is **strongly disjoint** in `G` if its bouquets are pairwise
vertex-disjoint and there is a stem choice `s B ∈ B.stems` (`B ∈ ℬ`) whose image `s '' ℬ` is an
induced matching of `G`. -/
def IsStronglyDisjointBouquets (G : SimpleGraph V) (ℬ : Set G.Bouquet) : Prop :=
  G.AreVertexDisjointBouquets ℬ ∧
    ∃ s : G.Bouquet → Sym2 V, (∀ B ∈ ℬ, s B ∈ B.stems) ∧ G.IsInducedMatching (s '' ℬ)

lemma isStronglyDisjointBouquets_def (G : SimpleGraph V) (ℬ : Set G.Bouquet) :
    G.IsStronglyDisjointBouquets ℬ =
      (G.AreVertexDisjointBouquets ℬ ∧
        ∃ s : G.Bouquet → Sym2 V, (∀ B ∈ ℬ, s B ∈ B.stems) ∧ G.IsInducedMatching (s '' ℬ)) :=
  (rfl)

@[grind =] lemma isStronglyDisjointBouquets_iff {G : SimpleGraph V} {ℬ : Set G.Bouquet} :
    G.IsStronglyDisjointBouquets ℬ ↔
      G.AreVertexDisjointBouquets ℬ ∧
        ∃ s : G.Bouquet → Sym2 V, (∀ B ∈ ℬ, s B ∈ B.stems) ∧ G.IsInducedMatching (s '' ℬ) :=
  Iff.rfl

@[simp] lemma isStronglyDisjointBouquets_empty (G : SimpleGraph V) :
    G.IsStronglyDisjointBouquets ∅ :=
  ⟨G.areVertexDisjointBouquets_empty, fun B ↦ s(B.root, B.root), fun _ h ↦ h.elim, by simp⟩

@[simp] lemma isStronglyDisjointBouquets_singleton (G : SimpleGraph V) (B : G.Bouquet) :
    G.IsStronglyDisjointBouquets {B} := by
  obtain ⟨e, he⟩ := B.stems_nonempty
  refine ⟨G.areVertexDisjointBouquets_singleton B, fun _ ↦ e,
    fun _ hB ↦ (Set.mem_singleton_iff.mp hB) ▸ he, ?_⟩
  rw [Set.image_singleton, isInducedMatching_singleton_iff]; exact B.stems_subset_edgeSet he

/-- A family `ℬ : Set G.Bouquet` is **semi-strongly disjoint** in `G` if its bouquets are pairwise
vertex-disjoint and the root set `G.bouquetRoots ℬ` is an independent set of `G`. -/
def IsSemiStronglyDisjointBouquets (G : SimpleGraph V) (ℬ : Set G.Bouquet) : Prop :=
  G.AreVertexDisjointBouquets ℬ ∧ G.IsIndepSet (G.bouquetRoots ℬ)

lemma isSemiStronglyDisjointBouquets_def (G : SimpleGraph V) (ℬ : Set G.Bouquet) :
    G.IsSemiStronglyDisjointBouquets ℬ =
      (G.AreVertexDisjointBouquets ℬ ∧ G.IsIndepSet (G.bouquetRoots ℬ)) := (rfl)

@[grind =] lemma isSemiStronglyDisjointBouquets_iff {G : SimpleGraph V} {ℬ : Set G.Bouquet} :
    G.IsSemiStronglyDisjointBouquets ℬ ↔
      G.AreVertexDisjointBouquets ℬ ∧ G.IsIndepSet (G.bouquetRoots ℬ) := Iff.rfl

@[simp] lemma isSemiStronglyDisjointBouquets_empty (G : SimpleGraph V) :
    G.IsSemiStronglyDisjointBouquets ∅ := ⟨G.areVertexDisjointBouquets_empty, by simp⟩

@[simp] lemma isSemiStronglyDisjointBouquets_singleton (G : SimpleGraph V) (B : G.Bouquet) :
    G.IsSemiStronglyDisjointBouquets {B} := ⟨G.areVertexDisjointBouquets_singleton B, by simp⟩

end BouquetsAndDisjointness

/-! ### 2. Kimura's General Bouquet Bounds on Projective Dimension -/

section GeneralBouquetBounds
universe u v
variable {V : Type u}

/-- **Kimura's bouquet implication**: every strongly disjoint family of bouquets of `G` is
semi-strongly disjoint (holds on arbitrary, possibly infinite, vertex types `V`). -/
theorem IsStronglyDisjointBouquets.isSemiStronglyDisjointBouquets {G : SimpleGraph V}
    {ℬ : Set G.Bouquet} (hℬ : G.IsStronglyDisjointBouquets ℬ) :
    G.IsSemiStronglyDisjointBouquets ℬ := by
  obtain ⟨hdisj, s, hs, hM⟩ := hℬ
  refine ⟨hdisj, ?_⟩
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne hadj
  have hs₁ : s B₁ ∈ B₁.stems := hs B₁ hB₁
  have hs₂ : s B₂ ∈ B₂.stems := hs B₂ hB₂
  have hs_ne : s B₁ ≠ s B₂ := fun heq ↦
    Set.disjoint_left.mp (hdisj hB₁ hB₂ fun h ↦ hne (congrArg Bouquet.root h)) B₁.root_mem_verts
      (B₂.mem_verts_of_mem_stems hs₂ (heq ▸ B₁.root_mem_of_mem_stems hs₁))
  exact hM.not_adj ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩ hs_ne
    (B₁.root_mem_of_mem_stems hs₁) (B₂.root_mem_of_mem_stems hs₂) hadj

/-- Every semi-strongly disjoint bouquet family `ℬ` of a finite graph `G` is dominated by a minimal
vertex cover `C` of `G` containing `G.bouquetFlowers ℬ`. -/
theorem IsSemiStronglyDisjointBouquets.exists_isMinimalVertexCover_bouquetFlowers_subset [Finite V]
    {G : SimpleGraph V} {ℬ : Set G.Bouquet} (hℬ : G.IsSemiStronglyDisjointBouquets ℬ) :
    ∃ C : Set V, G.IsMinimalVertexCover C ∧ G.bouquetFlowers ℬ ⊆ C := by
  obtain ⟨I, hRI, hIf⟩ := LowerSet.exists_subset_isFacet (mem_indepLowerSet_iff.mpr hℬ.2)
  obtain ⟨h1, h2⟩ := LowerSet.isFacet_iff.mp hIf
  have hmax : Maximal G.IsIndepSet I :=
    ⟨mem_indepLowerSet_iff.mp h1, fun T hT ↦ h2 (mem_indepLowerSet_iff.mpr hT)⟩
  refine ⟨Iᶜ, isMinimalVertexCover_compl_iff.mpr hmax, fun z hz ↦ ?_⟩
  obtain ⟨B, hB, hzB⟩ := mem_bouquetFlowers_iff.mp hz
  have hadj : G.Adj B.root z := B.adj_of_mem_flowers hzB
  exact fun hzI ↦ hmax.1 (hRI ⟨B, hB, rfl⟩) hzI hadj.ne hadj

/-- **Kimura's semi-strongly disjoint bouquet lower bound**: for any field `k`, finite vertex type
`V`, and semi-strongly disjoint family `ℬ` of bouquets of `G`,
`(G.bouquetFlowers ℬ).ncard ≤ G.edgeRingProjDim k`. -/
theorem ncard_bouquetFlowers_le_edgeRingProjDim_of_isSemiStronglyDisjointBouquets (k : Type v)
    [Field k] [Finite V] {G : SimpleGraph V} {ℬ : Set G.Bouquet}
    (hℬ : G.IsSemiStronglyDisjointBouquets ℬ) :
    (G.bouquetFlowers ℬ).ncard ≤ G.edgeRingProjDim k := by
  obtain ⟨C, hC, hsub⟩ := hℬ.exists_isMinimalVertexCover_bouquetFlowers_subset
  exact (Set.ncard_le_ncard hsub (Set.toFinite C)).trans
    (ncard_le_edgeRingProjDim_of_isMinimalVertexCover k hC)

/-- **Kimura's strongly disjoint bouquet lower bound**: for any field `k`, finite vertex type `V`,
and strongly disjoint family `ℬ` of bouquets of `G`,
`(G.bouquetFlowers ℬ).ncard ≤ G.edgeRingProjDim k`. -/
theorem ncard_bouquetFlowers_le_edgeRingProjDim_of_isStronglyDisjointBouquets (k : Type v)
    [Field k] [Finite V] {G : SimpleGraph V} {ℬ : Set G.Bouquet}
    (hℬ : G.IsStronglyDisjointBouquets ℬ) :
    (G.bouquetFlowers ℬ).ncard ≤ G.edgeRingProjDim k :=
  ncard_bouquetFlowers_le_edgeRingProjDim_of_isSemiStronglyDisjointBouquets k
    hℬ.isSemiStronglyDisjointBouquets

end GeneralBouquetBounds

/-! ### 3. Colon/Deletion Bound and Kimura's Chordal Projective Dimension Theorem -/

section ColonBoundAndChordalProjDim
universe u v
variable {V : Type u}

/-- Adding a single coordinate variable `X w` to `G.edgeIdeal R` yields the extended edge ideal of
`G.induce {u | u ≠ w}` plus `(X w)`. -/
theorem edgeIdeal_sup_span_X (R : Type*) [CommSemiring R] (G : SimpleGraph V) (w : V) :
    G.edgeIdeal R ⊔ Ideal.span {MvPolynomial.X w} =
      Ideal.map (MvPolynomial.rename (Subtype.val : {u : V // u ≠ w} → V)).toRingHom
          ((G.induce {u : V | u ≠ w}).edgeIdeal R) ⊔
        Ideal.span {MvPolynomial.X w} := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le
    ((map_rename_edgeIdeal_le R (Embedding.induce {u : V | u ≠ w}).toHom).trans le_sup_left)
    le_sup_right)
  rw [edgeIdeal_def, Ideal.span_le]
  rintro _ ⟨a, b, hadj, rfl⟩
  by_cases haw : a = w
  · subst haw; exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  · by_cases hbw : b = w
    · subst hbw
      exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    · refine Ideal.mem_sup_left ?_
      have hmem : MvPolynomial.X (⟨a, haw⟩ : {u : V // u ≠ w}) * MvPolynomial.X ⟨b, hbw⟩ ∈
          (G.induce {u : V | u ≠ w}).edgeIdeal R :=
        (G.induce {u : V | u ≠ w}).mul_X_mem_edgeIdeal_of_adj R hadj
      simpa using Ideal.mem_map_of_mem
        (MvPolynomial.rename (Subtype.val : {u : V // u ≠ w} → V)).toRingHom hmem

/-- Colon ideal identity at a coordinate variable `X w`: `(G.edgeIdeal R).colon {X w}` splits into
the linear neighbor ideal `(X u : u ∈ G.neighborSet w)` plus the extended edge ideal of
`G.induce {u | u ≠ w ∧ ¬ G.Adj w u}`. -/
theorem edgeIdeal_colon_singleton_X (R : Type*) [CommRing R] (G : SimpleGraph V) (w : V) :
    (G.edgeIdeal R).colon {MvPolynomial.X w} =
      Ideal.span (MvPolynomial.X '' G.neighborSet w) ⊔
        Ideal.map
          (MvPolynomial.rename (Subtype.val : {u : V // u ≠ w ∧ ¬ G.Adj w u} → V)).toRingHom
          ((G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).edgeIdeal R) := by
  let U : Set V := {u : V | u ≠ w ∧ ¬ G.Adj w u}
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · classical
    intro f hf
    have hwf : MvPolynomial.X w * f ∈ G.edgeIdeal R :=
      mul_comm f (MvPolynomial.X w) ▸ Submodule.mem_colon_singleton.mp hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hm_supp : Finsupp.single w 1 + m ∈ (MvPolynomial.X w * f).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul]
      exact MvPolynomial.mem_support_iff.mp hm
    have hnot_ind := (mem_edgeIdeal_iff.mp hwf) (Finsupp.single w 1 + m) hm_supp
    by_cases hnbr : ∃ z ∈ m.support, G.Adj w z
    · obtain ⟨z, hz, hadj⟩ := hnbr
      have hle : Finsupp.single z 1 ≤ m := fun x ↦ by
        by_cases hxz : x = z
        · subst hxz; rw [Finsupp.single_eq_same]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz)
        · rw [Finsupp.single_eq_of_ne hxz]; exact Nat.zero_le _
      rw [show MvPolynomial.monomial m (f.coeff m) =
          MvPolynomial.X z * MvPolynomial.monomial (m - Finsupp.single z 1) (f.coeff m) by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]]
      exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨z, hadj, rfl⟩))
    · push Not at hnbr
      rw [isIndepSet_iff, Set.Pairwise] at hnot_ind; push Not at hnot_ind
      obtain ⟨a, ha, b, hb, hab_ne, hadj⟩ := hnot_ind
      have hsub : ∀ {x : V}, x ∈ (Finsupp.single w 1 + m).support → x = w ∨ x ∈ m.support := by
        intro x hx; rw [Finsupp.mem_support_iff, add_apply] at hx
        by_cases hxw : x = w
        · exact Or.inl hxw
        · rw [Finsupp.single_eq_of_ne hxw, zero_add] at hx
          exact Or.inr (Finsupp.mem_support_iff.mpr hx)
      have ha_m : a ∈ m.support :=
        (hsub ha).resolve_left fun haw ↦ (hsub hb).elim
          (fun hbw ↦ hab_ne (haw.trans hbw.symm)) (fun hbm ↦ hnbr b hbm (haw ▸ hadj))
      have hb_m : b ∈ m.support :=
        (hsub hb).resolve_left fun hbw ↦ hnbr a ha_m (hbw ▸ hadj.symm)
      have haU : a ∈ U := ⟨fun haw ↦ hnbr b hb_m (haw ▸ hadj), hnbr a ha_m⟩
      have hbU : b ∈ U := ⟨fun hbw ↦ hnbr a ha_m (hbw ▸ hadj.symm), hnbr b hb_m⟩
      have hle : Finsupp.single a 1 + Finsupp.single b 1 ≤ m := fun x ↦ by
        rw [add_apply]
        by_cases hxa : x = a
        · subst hxa
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab_ne, add_zero]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha_m)
        · by_cases hxb : x = b
          · subst hxb
            rw [Finsupp.single_eq_of_ne hxa, Finsupp.single_eq_same, zero_add]
            exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb_m)
          · rw [Finsupp.single_eq_of_ne hxa, Finsupp.single_eq_of_ne hxb]; exact Nat.zero_le _
      rw [show MvPolynomial.monomial m (f.coeff m) =
          MvPolynomial.monomial (m - (Finsupp.single a 1 + Finsupp.single b 1)) (f.coeff m) *
            (MvPolynomial.X a * MvPolynomial.X b) by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul, mul_one, tsub_add_cancel_of_le hle]]
      refine Ideal.mem_sup_right (Ideal.mul_mem_left _ _ ?_)
      have hmem : MvPolynomial.X (⟨a, haU⟩ : ↥U) * MvPolynomial.X ⟨b, hbU⟩ ∈
          (G.induce U).edgeIdeal R := (G.induce U).mul_X_mem_edgeIdeal_of_adj R hadj
      change MvPolynomial.X a * MvPolynomial.X b ∈
        Ideal.map (MvPolynomial.rename (Subtype.val : ↥U → V)).toRingHom ((G.induce U).edgeIdeal R)
      simpa using Ideal.mem_map_of_mem (MvPolynomial.rename (Subtype.val : ↥U → V)).toRingHom hmem
  · rw [Ideal.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton]
    exact G.mul_X_mem_edgeIdeal_of_adj R hu.symm
  · intro f hf
    rw [Submodule.mem_colon_singleton]
    exact Ideal.mul_mem_right _ _ (map_rename_edgeIdeal_le R (Embedding.induce U).toHom hf)

section SameUniverseColon
variable {U : Type u} {k : Type u} [Field k]

private lemma polyPd_quotientIdealObj_idealOfVars [Fintype U] :
    TauCeti.polyPd (TauCeti.quotientIdealObj U k (TauCeti.idealOfVars U k)
      (TauCeti.isHomogeneous_idealOfVars U k)) = (Fintype.card U : WithBot ℕ) := by
  have hpow := TauCeti.polyPd_quotientIdealObj_idealOfVars_pow (V := U) (k := k) (d := 1) le_rfl
  have hiso := TauCeti.polyPd_of_iso
    (eqToIso (by congr 1; exact (pow_one (TauCeti.idealOfVars U k)).symm))
    (M := TauCeti.quotientIdealObj U k (TauCeti.idealOfVars U k)
      (TauCeti.isHomogeneous_idealOfVars U k))
    (N := TauCeti.quotientIdealObj U k (TauCeti.idealOfVars U k ^ 1)
      (TauCeti.isHomogeneous_idealOfVars_pow U k 1))
  exact hiso.trans hpow

private noncomputable def closedNbrPartitionEquiv (G : SimpleGraph U) (w : U) :
    (↥(G.neighborSet w) ⊕ ↥{u : U | u ≠ w ∧ ¬ G.Adj w u}) ⊕ PUnit.{u + 1} ≃ U := by
  classical
  exact
    { toFun := fun
        | .inl (.inl a) => a.val
        | .inl (.inr b) => b.val
        | .inr _ => w
      invFun := fun u ↦
        if hw : u = w then .inr PUnit.unit
        else if hadj : G.Adj w u then .inl (.inl ⟨u, hadj⟩)
        else .inl (.inr ⟨u, hw, hadj⟩)
      left_inv := fun
        | .inl (.inl ⟨a, ha⟩) => by
          have hne : a ≠ w := ha.ne'; have hadj : G.Adj w a := ha; simp [hne, hadj]
        | .inl (.inr ⟨b, hb₁, hb₂⟩) => by simp [hb₁, hb₂]
        | .inr PUnit.unit => by simp
      right_inv := fun u ↦ by
        by_cases hw : u = w
        · simp [hw]
        · by_cases hadj : G.Adj w u <;> simp [hw, hadj] }

private lemma edgeRingProjDim_le_max_same_univ [Finite U] (G : SimpleGraph U) (w : U) :
    G.edgeRingProjDim k ≤
      max ((G.neighborSet w).ncard +
          (G.induce {u : U | u ≠ w ∧ ¬ G.Adj w u}).edgeRingProjDim k)
        (1 + (G.induce {u : U | u ≠ w}).edgeRingProjDim k) := by
  have : Fintype U := Fintype.ofFinite U
  let N : Set U := G.neighborSet w
  let W₁ : Set U := {u : U | u ≠ w ∧ ¬ G.Adj w u}
  let W₂ : Set U := {u : U | u ≠ w}
  have : Fintype ↥N := Fintype.ofFinite ↥N
  have : Fintype ↥W₁ := Fintype.ofFinite ↥W₁
  have : Fintype ↥W₂ := Fintype.ofFinite ↥W₂
  have hXw : (MvPolynomial.X w : MvPolynomial U k) ∈ TauCeti.mvPolynomialGrade U k 1 :=
    TauCeti.X_mem_mvPolynomialGrade_one U k w
  have hcol := TauCeti.polyPd_quotientIdealObj_le_colon_sup hXw (G.isHomogeneous_edgeIdeal k)
  have hsup_pd : TauCeti.polyPd (TauCeti.quotientIdealObj U k
      (G.edgeIdeal k ⊔ Ideal.span {MvPolynomial.X w})
      ((G.isHomogeneous_edgeIdeal k).sup
        (Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, hXw⟩)))) =
      (((1 + (G.induce W₂).edgeRingProjDim k : ℕ) : WithBot ℕ)) := by
    have hstep := TauCeti.polyPd_quotientIdealObj_rename_subtype_val_sup_X w
      ((G.induce W₂).edgeIdeal k) ((G.induce W₂).isHomogeneous_edgeIdeal k)
    rw [← coe_edgeRingProjDim_eq_polyPd] at hstep
    have heq_obj : TauCeti.quotientIdealObj U k (G.edgeIdeal k ⊔ Ideal.span {MvPolynomial.X w})
        ((G.isHomogeneous_edgeIdeal k).sup
          (Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, hXw⟩))) =
        TauCeti.quotientIdealObj U k
          (Ideal.map (MvPolynomial.rename (Subtype.val : ↥W₂ → U)).toRingHom
              ((G.induce W₂).edgeIdeal k) ⊔
            Ideal.span {(MvPolynomial.X w : MvPolynomial U k)})
          ((TauCeti.isHomogeneous_map_rename Subtype.val
            ((G.induce W₂).isHomogeneous_edgeIdeal k)).sup (TauCeti.isHomogeneous_span_X w)) := by
      congr 1; exact G.edgeIdeal_sup_span_X k w
    rw [(TauCeti.polyPd_of_iso (eqToIso heq_obj)).trans hstep, add_comm]; rfl
  let e := closedNbrPartitionEquiv G w
  let I₁ := TauCeti.idealOfVars ↥N k; let hI₁ := TauCeti.isHomogeneous_idealOfVars ↥N k
  let I₂ := (G.induce W₁).edgeIdeal k; let hI₂ := (G.induce W₁).isHomogeneous_edgeIdeal k
  let J₀ := Ideal.map (MvPolynomial.rename (Sum.inl : ↥N → ↥N ⊕ ↥W₁)).toRingHom I₁ ⊔
    Ideal.map (MvPolynomial.rename (Sum.inr : ↥W₁ → ↥N ⊕ ↥W₁)).toRingHom I₂
  let hJ₀ := (TauCeti.isHomogeneous_map_rename Sum.inl hI₁).sup
    (TauCeti.isHomogeneous_map_rename Sum.inr hI₂)
  let J₁ := Ideal.map (MvPolynomial.rename
    (Sum.inl : ↥N ⊕ ↥W₁ → (↥N ⊕ ↥W₁) ⊕ PUnit.{u + 1})).toRingHom J₀
  let hJ₁ := TauCeti.isHomogeneous_map_rename
    (Sum.inl : ↥N ⊕ ↥W₁ → (↥N ⊕ ↥W₁) ⊕ PUnit.{u + 1}) hJ₀
  have hmap_eq : Ideal.map (MvPolynomial.rename e).toRingHom J₁ =
      (G.edgeIdeal k).colon {MvPolynomial.X w} := by
    rw [G.edgeIdeal_colon_singleton_X k w]; dsimp only [J₁, J₀, I₁, I₂]
    rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_map, Ideal.map_map, Ideal.map_map, Ideal.map_map]
    congr 1
    · dsimp only [TauCeti.idealOfVars, MvPolynomial.idealOfVars]
      rw [Ideal.map_span]
      congr 1; ext p
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.val, a.property, ha⟩, fun ⟨u, hu, hp⟩ ↦ ⟨⟨u, hu⟩, hp⟩⟩
    · congr 1; exact MvPolynomial.ringHom_ext (fun _ ↦ by simp)
        (fun b ↦ by simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X]; rfl)
  have hcol_pd : TauCeti.polyPd (TauCeti.quotientIdealObj U k
      ((G.edgeIdeal k).colon {MvPolynomial.X w})
      ((G.isHomogeneous_edgeIdeal k).colon_singleton ⟨1, hXw⟩)) =
      (((N.ncard + (G.induce W₁).edgeRingProjDim k : ℕ) : WithBot ℕ)) := by
    have heq_col : TauCeti.quotientIdealObj U k ((G.edgeIdeal k).colon {MvPolynomial.X w})
        ((G.isHomogeneous_edgeIdeal k).colon_singleton ⟨1, hXw⟩) =
        TauCeti.quotientIdealObj U k (Ideal.map (MvPolynomial.rename e).toRingHom J₁)
          (TauCeti.isHomogeneous_map_rename e hJ₁) := by
      congr 1; exact hmap_eq.symm
    have hpd_chain := ((TauCeti.polyPd_of_iso (eqToIso heq_col)).trans
      (TauCeti.polyPd_quotientIdealObj_renameEquiv e J₁ hJ₁)).trans
      ((TauCeti.polyPd_quotientIdealObj_rename_inl J₀ hJ₀).trans
        (TauCeti.polyPd_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂))
    rw [polyPd_quotientIdealObj_idealOfVars, ← coe_edgeRingProjDim_eq_polyPd] at hpd_chain
    have hNcard : Fintype.card ↥N = N.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [hpd_chain, hNcard]; rfl
  rw [← coe_edgeRingProjDim_eq_polyPd, hcol_pd, hsup_pd, le_max_iff] at hcol
  exact le_max_iff.mpr (hcol.imp WithBot.coe_le_coe.mp WithBot.coe_le_coe.mp)

end SameUniverseColon

private lemma edgeRingProjDim_ulift_field {U : Type (max u v)} [Finite U] (k : Type v) [Field k]
    (G : SimpleGraph U) : G.edgeRingProjDim k = G.edgeRingProjDim (ULift.{u} k) := by
  let k' := ULift.{u} k
  let eR : MvPolynomial U k ≃+* MvPolynomial U k' :=
    MvPolynomial.mapEquiv U (ULift.ringEquiv : k' ≃+* k).symm
  have hmap : Ideal.map eR.toRingHom (G.edgeIdeal k) = G.edgeIdeal k' := by
    rw [edgeIdeal_def, edgeIdeal_def, Ideal.map_span]; congr 1; ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · rintro ⟨_, ⟨a, b, hadj, rfl⟩, rfl⟩; exact ⟨a, b, hadj, by simp [eR]⟩
    · rintro ⟨a, b, hadj, rfl⟩
      exact ⟨MvPolynomial.X a * MvPolynomial.X b, ⟨a, b, hadj, rfl⟩, by simp [eR]⟩
  let qEquiv : (MvPolynomial U k ⧸ G.edgeIdeal k) ≃+* (MvPolynomial U k' ⧸ G.edgeIdeal k') :=
    Ideal.quotientEquiv (G.edgeIdeal k) (G.edgeIdeal k') eR hmap.symm
  let M' : ModuleCat.{max u v} (MvPolynomial U k') :=
    ModuleCat.of (MvPolynomial U k') (G.EdgeRing k')
  let _ : Module (MvPolynomial U k) M' := Module.compHom M' eR.toRingHom
  let isoMod : (ModuleCat.restrictScalars eR.toRingHom).obj M' ≅
      ModuleCat.of (MvPolynomial U k) (G.EdgeRing k) :=
    LinearEquiv.toModuleIso
      { toFun := fun (x : M') ↦ qEquiv.symm x, invFun := fun (y : G.EdgeRing k) ↦ qEquiv y,
        left_inv := qEquiv.apply_symm_apply, right_inv := qEquiv.symm_apply_apply,
        map_add' := qEquiv.symm.map_add,
        map_smul' := fun r (x : M') ↦ by
          change qEquiv.symm (Ideal.Quotient.mk _ (eR r) * x) =
            Ideal.Quotient.mk (G.edgeIdeal k) r * qEquiv.symm x
          have hr : qEquiv (Ideal.Quotient.mk (G.edgeIdeal k) r) =
              Ideal.Quotient.mk (G.edgeIdeal k') (eR r) := rfl
          rw [← hr, map_mul, qEquiv.symm_apply_apply] }
  let E : ModuleCat.{max u v} (MvPolynomial U k') ≌ ModuleCat.{max u v} (MvPolynomial U k) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv eR
  have hpd : (G.edgeRingProjDim k : WithBot ℕ∞) = (G.edgeRingProjDim k' : WithBot ℕ∞) := by
    rw [G.coe_edgeRingProjDim k, G.coe_edgeRingProjDim k', ← projectiveDimension_eq_of_iso isoMod]
    exact E.projectiveDimension_functor_obj M'
  exact_mod_cast hpd

/-- **Colon/deletion recursive upper bound on projective dimension**: for every finite simple graph
`G`, vertex `w : V`, and field `k`, `G.edgeRingProjDim k` is at most
`max ((G.neighborSet w).ncard + (G.induce {u | u ≠ w ∧ ¬ G.Adj w u}).edgeRingProjDim k)`
`(1 + (G.induce {u | u ≠ w}).edgeRingProjDim k)`. -/
theorem edgeRingProjDim_le_max_deleteClosedNbr_deleteVert (k : Type v) [Field k] [Finite V]
    (G : SimpleGraph V) (w : V) :
    G.edgeRingProjDim k ≤
      max ((G.neighborSet w).ncard +
          (G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).edgeRingProjDim k)
        (1 + (G.induce {u : V | u ≠ w}).edgeRingProjDim k) := by
  let V' := ULift.{v} V
  let k' := ULift.{u} k
  let G' : SimpleGraph V' := G.comap ULift.down
  let w' : V' := ULift.up w
  let eG : G ≃g G' := { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
  let e₁ : G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u} ≃g
      G'.induce {u : V' | u ≠ w' ∧ ¬ G'.Adj w' u} :=
    { toFun := fun x ↦ ⟨ULift.up x.val, fun h ↦ x.property.1 (congrArg ULift.down h), x.property.2⟩,
      invFun := fun y ↦ ⟨y.val.down, fun h ↦ y.property.1 (ULift.ext h), y.property.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  let e₂ : G.induce {u : V | u ≠ w} ≃g G'.induce {u : V' | u ≠ w'} :=
    { toFun := fun x ↦ ⟨ULift.up x.val, fun h ↦ x.property (congrArg ULift.down h)⟩,
      invFun := fun y ↦ ⟨y.val.down, fun h ↦ y.property (ULift.ext h)⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hnbr : (G.neighborSet w).ncard = (G'.neighborSet w').ncard := by
    have himg : ULift.up '' G.neighborSet w = G'.neighborSet w' := by
      ext ⟨u⟩
      exact ⟨fun ⟨a, ha, hau⟩ ↦ (by cases hau; exact ha : G'.Adj w' ⟨u⟩), fun h ↦ ⟨u, h, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ ULift.up_injective]
  rw [eG.edgeRingProjDim_eq k, e₁.edgeRingProjDim_eq k, e₂.edgeRingProjDim_eq k, hnbr,
    edgeRingProjDim_ulift_field k G',
    edgeRingProjDim_ulift_field k (G'.induce {u : V' | u ≠ w' ∧ ¬ G'.Adj w' u}),
    edgeRingProjDim_ulift_field k (G'.induce {u : V' | u ≠ w'})]
  exact edgeRingProjDim_le_max_same_univ (k := k') G' w'

private lemma map_isSemiStronglyDisjointBouquets {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H ↪g G) {ℬ : Set H.Bouquet}
    (hℬ : H.IsSemiStronglyDisjointBouquets ℬ) :
    G.IsSemiStronglyDisjointBouquets (Bouquet.map f '' ℬ) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
    rw [Bouquet.verts_map, Bouquet.verts_map]
    exact Set.disjoint_image_of_injective f.injective
      (hℬ.1 hB₁ hB₂ fun h ↦ hne (congrArg (Bouquet.map f) h))
  · rintro _ ⟨_, ⟨B₁, hB₁, rfl⟩, rfl⟩ _ ⟨_, ⟨B₂, hB₂, rfl⟩, rfl⟩ hne hadj
    exact hℬ.2 ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩ (fun h ↦ hne (congrArg f h))
      (f.map_adj_iff.mp hadj)

private lemma bouquetFlowers_image_map {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (ℬ : Set H.Bouquet) :
    G.bouquetFlowers (Bouquet.map f '' ℬ) = f '' H.bouquetFlowers ℬ := by
  ext v; simp only [mem_bouquetFlowers_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hv⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Bouquet.map_flowers f B ▸ hv)
    exact ⟨u, ⟨B, hB, hu⟩, rfl⟩
  · rintro ⟨u, ⟨B, hB, hu⟩, rfl⟩
    exact ⟨B.map f, ⟨B, hB, rfl⟩, Bouquet.map_flowers f B ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩

private lemma adjoin_flower_isSemiStronglyDisjoint [Finite V] {G : SimpleGraph V}
    {ℬ : Set G.Bouquet} (hℬ : G.IsSemiStronglyDisjointBouquets ℬ) {w : V}
    (hw : ∀ B ∈ ℬ, w ∉ B.verts) {B₀ : G.Bouquet} (hB₀ : B₀ ∈ ℬ) (hadj : G.Adj B₀.root w) :
    ∃ ℬ' : Set G.Bouquet,
      G.IsSemiStronglyDisjointBouquets ℬ' ∧
        (G.bouquetFlowers ℬ').ncard = (G.bouquetFlowers ℬ).ncard + 1 := by
  classical
  let Bnew : G.Bouquet :=
    { root := B₀.root, flowers := insert w B₀.flowers,
      flowers_nonempty := Finset.insert_nonempty w B₀.flowers,
      adj_of_mem_flowers := fun z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ hadj)
        fun hz' ↦ B₀.adj_of_mem_flowers hz' }
  have hBnew_verts : Bnew.verts = insert w B₀.verts := by
    ext x; simp only [Bouquet.mem_verts, Bnew, Finset.mem_insert, Set.mem_insert_iff]; tauto
  let ℬ' : Set G.Bouquet := insert Bnew (ℬ \ {B₀})
  have hdisj' : G.AreVertexDisjointBouquets ℬ' := by
    intro B₁ h₁ B₂ h₂ hne
    rcases Set.mem_insert_iff.mp h₁ with rfl | ⟨h₁ℬ, h₁ne⟩ <;>
      rcases Set.mem_insert_iff.mp h₂ with rfl | ⟨h₂ℬ, h₂ne⟩
    · exact (hne rfl).elim
    · rw [hBnew_verts]; exact Set.disjoint_insert_left.mpr ⟨hw B₂ h₂ℬ, hℬ.1 hB₀ h₂ℬ (Ne.symm h₂ne)⟩
    · rw [hBnew_verts]; exact Set.disjoint_insert_right.mpr ⟨hw B₁ h₁ℬ, hℬ.1 h₁ℬ hB₀ h₁ne⟩
    · exact hℬ.1 h₁ℬ h₂ℬ hne
  have hroots_eq : G.bouquetRoots ℬ' = G.bouquetRoots ℬ := by
    ext x
    simp only [mem_bouquetRoots_iff, ℬ', Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨B, rfl | ⟨hB, -⟩, rfl⟩
      · exact ⟨B₀, hB₀, rfl⟩
      · exact ⟨B, hB, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      by_cases hBB₀ : B = B₀
      · subst hBB₀; exact ⟨Bnew, Or.inl rfl, rfl⟩
      · exact ⟨B, Or.inr ⟨hB, hBB₀⟩, rfl⟩
  have hflowers_eq : G.bouquetFlowers ℬ' = insert w (G.bouquetFlowers ℬ) := by
    ext x
    simp only [mem_bouquetFlowers_iff, ℬ', Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨B, rfl | ⟨hB, -⟩, hx⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx₀
        · exact Or.inl rfl
        · exact Or.inr ⟨B₀, hB₀, hx₀⟩
      · exact Or.inr ⟨B, hB, hx⟩
    · rintro (hxeq | ⟨B, hB, hx⟩)
      · subst hxeq; exact ⟨Bnew, Or.inl rfl, Finset.mem_insert_self _ _⟩
      · by_cases hBB₀ : B = B₀
        · subst hBB₀; exact ⟨Bnew, Or.inl rfl, Finset.mem_insert_of_mem hx⟩
        · exact ⟨B, Or.inr ⟨hB, hBB₀⟩, hx⟩
  have hw_not_flowers : w ∉ G.bouquetFlowers ℬ := by
    intro hmem; obtain ⟨B, hB, hwB⟩ := mem_bouquetFlowers_iff.mp hmem
    exact hw B hB (B.flowers_subset_verts hwB)
  refine ⟨ℬ', ⟨hdisj', hroots_eq ▸ hℬ.2⟩, ?_⟩
  rw [hflowers_eq, Set.ncard_insert_of_notMem hw_not_flowers (Set.toFinite _)]

private lemma kimura_chordal_strong_ind (k : Type v) [Field k] :
    ∀ (n : ℕ) {W : Type u} [Finite W] (G : SimpleGraph W),
      Nat.card W = n → G.IsChordal →
      ∃ ℬ : Set G.Bouquet,
        G.IsSemiStronglyDisjointBouquets ℬ ∧ G.edgeRingProjDim k ≤ (G.bouquetFlowers ℬ).ncard := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ G hn hG
    by_cases hbot : G = ⊥
    · subst hbot; exact ⟨∅, isSemiStronglyDisjointBouquets_empty ⊥, by simp⟩
    · let S : Set W := {u : W | ∃ z : W, G.Adj u z}
      have hSne : Nonempty ↥S := by
        by_contra hemp; apply hbot; ext a b; simp only [bot_adj, iff_false]
        exact fun hadj ↦ hemp ⟨⟨a, b, hadj⟩⟩
      obtain ⟨v₀, hv₀_simp⟩ := (hG.induce S).exists_isSimplicial
      let v : W := v₀.val; obtain ⟨w, hvw⟩ := v₀.property
      have hv_simp : G.IsSimplicial v := isSimplicial_iff.mpr fun x hx y hy hne ↦
        isSimplicial_iff.mp hv₀_simp (x := ⟨x, v, hx.symm⟩) hx (y := ⟨y, v, hy.symm⟩) hy
          (Subtype.coe_ne_coe.mp hne)
      let U₁ : Set W := {u : W | u ≠ w ∧ ¬ G.Adj w u}
      let U₂ : Set W := {u : W | u ≠ w}
      have hlt_of_notMem : ∀ {T : Set W}, w ∉ T → Nat.card ↥T < n := fun {T} hwT ↦ by
        have hsub : T ⊂ Set.univ :=
          ssubset_iff_subset_not_subset.mpr ⟨Set.subset_univ T, fun h ↦ hwT (h (Set.mem_univ w))⟩
        have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_univ, ← Nat.card_coe_set_eq T, hn] at hlt
      have hcard₁ : Nat.card ↥U₁ < n := hlt_of_notMem fun h ↦ h.1 rfl
      have hcard₂ : Nat.card ↥U₂ < n := hlt_of_notMem fun h ↦ h rfl
      rcases le_max_iff.mp (G.edgeRingProjDim_le_max_deleteClosedNbr_deleteVert k w) with
        hleft | hright
      · obtain ⟨ℬ₁, hℬ₁, hle₁⟩ := ih (Nat.card ↥U₁) hcard₁ (G.induce U₁) rfl (hG.induce U₁)
        let f₁ : G.induce U₁ ↪g G := Embedding.induce U₁
        let ℬ₁' : Set G.Bouquet := Bouquet.map f₁ '' ℬ₁
        have hℬ₁' : G.IsSemiStronglyDisjointBouquets ℬ₁' :=
          map_isSemiStronglyDisjointBouquets f₁ hℬ₁
        let Fw : Finset W := (G.neighborSet w).toFinite.toFinset
        have hFw_coe : (Fw : Set W) = G.neighborSet w := Set.Finite.coe_toFinset _
        let Bw : G.Bouquet :=
          { root := w, flowers := Fw,
            flowers_nonempty := ⟨v, (Set.Finite.mem_toFinset _).mpr hvw.symm⟩,
            adj_of_mem_flowers := fun z hz ↦ (Set.Finite.mem_toFinset _).mp hz }
        have hBw_verts : Bw.verts = insert w (G.neighborSet w) := by rw [Bouquet.verts_def, hFw_coe]
        have hdisj_Bw : ∀ B ∈ ℬ₁', Disjoint Bw.verts B.verts := by
          rintro _ ⟨B, -, rfl⟩; rw [hBw_verts, Bouquet.verts_map]
          refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
          rcases hy with ⟨u, -, rfl⟩
          rcases Set.mem_insert_iff.mp hx with hxw | hxw
          · exact u.property.1 hxw
          · exact u.property.2 hxw
        have hdisj_all : G.AreVertexDisjointBouquets (insert Bw ℬ₁') :=
          Set.pairwise_insert_of_symm.mpr ⟨hℬ₁'.1, fun B hB _ ↦ hdisj_Bw B hB⟩
        have hind_all : G.IsIndepSet (G.bouquetRoots (insert Bw ℬ₁')) := by
          rw [bouquetRoots_insert]; intro a ha b hb hne hadj
          rcases Set.mem_insert_iff.mp ha with rfl | ⟨_, ⟨B, hB, rfl⟩, rfl⟩ <;>
            rcases Set.mem_insert_iff.mp hb with rfl | ⟨_, ⟨B', hB', rfl⟩, rfl⟩
          · exact hne rfl
          · exact B'.root.property.2 hadj
          · exact B.root.property.2 hadj.symm
          · exact hℬ₁'.2 ⟨B.map f₁, ⟨B, hB, rfl⟩, rfl⟩
              ⟨B'.map f₁, ⟨B', hB', rfl⟩, rfl⟩ hne hadj
        have hfl_disj : Disjoint (Bw.flowers : Set W) (G.bouquetFlowers ℬ₁') := by
          rw [hFw_coe, bouquetFlowers_image_map]
          refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
          rcases hy with ⟨u, -, rfl⟩; exact u.property.2 hx
        have hncard_eq : (G.bouquetFlowers (insert Bw ℬ₁')).ncard =
            (G.neighborSet w).ncard + ((G.induce U₁).bouquetFlowers ℬ₁).ncard := by
          rw [bouquetFlowers_insert, Set.ncard_union_eq hfl_disj (Set.toFinite _) (Set.toFinite _),
            hFw_coe, bouquetFlowers_image_map, Set.ncard_image_of_injective _ f₁.injective]
        have hleft' : G.edgeRingProjDim k ≤
            (G.neighborSet w).ncard + (G.induce U₁).edgeRingProjDim k := hleft
        exact ⟨insert Bw ℬ₁', ⟨hdisj_all, hind_all⟩, by omega⟩
      · obtain ⟨ℬ₂, hℬ₂, hle₂⟩ := ih (Nat.card ↥U₂) hcard₂ (G.induce U₂) rfl (hG.induce U₂)
        have hright' : G.edgeRingProjDim k ≤ 1 + (G.induce U₂).edgeRingProjDim k := hright
        let f₂ : G.induce U₂ ↪g G := Embedding.induce U₂
        let ℬ₂' : Set G.Bouquet := Bouquet.map f₂ '' ℬ₂
        have hℬ₂' : G.IsSemiStronglyDisjointBouquets ℬ₂' :=
          map_isSemiStronglyDisjointBouquets f₂ hℬ₂
        have hw_not_verts : ∀ B ∈ ℬ₂', w ∉ B.verts := by
          rintro _ ⟨B, -, rfl⟩; rw [Bouquet.verts_map]; rintro ⟨u, -, huw⟩; exact u.property huw
        have hncard₂ : (G.bouquetFlowers ℬ₂').ncard =
            ((G.induce U₂).bouquetFlowers ℬ₂).ncard := by
          rw [bouquetFlowers_image_map, Set.ncard_image_of_injective _ f₂.injective]
        by_cases hcase12 : ∃ B₀ ∈ ℬ₂', B₀.root = v ∨ G.Adj v B₀.root
        · obtain ⟨B₀, hB₀, hrv⟩ := hcase12
          have hadj_rw : G.Adj B₀.root w :=
            hrv.elim (· ▸ hvw) fun hv_adj ↦
              SimpleGraph.isSimplicial_iff.mp hv_simp hv_adj hvw fun hrw ↦
                hw_not_verts B₀ hB₀ (hrw ▸ B₀.root_mem_verts)
          obtain ⟨ℬ', hℬ', hcard'⟩ :=
            adjoin_flower_isSemiStronglyDisjoint hℬ₂' hw_not_verts hB₀ hadj_rw
          exact ⟨ℬ', hℬ', by omega⟩
        · push Not at hcase12
          have hv_not_verts : ∀ B ∈ ℬ₂', v ∉ B.verts := fun B hB hvB ↦
            (Bouquet.mem_verts.mp hvB).elim (fun h ↦ (hcase12 B hB).1 h.symm)
              fun hvfl ↦ (hcase12 B hB).2 (B.adj_of_mem_flowers hvfl).symm
          let Bvw : G.Bouquet :=
            { root := v, flowers := {w}, flowers_nonempty := Finset.singleton_nonempty w,
              adj_of_mem_flowers := fun z hz ↦ (Finset.mem_singleton.mp hz) ▸ hvw }
          have hdisj_vw : ∀ B ∈ ℬ₂', Disjoint Bvw.verts B.verts := fun B hB ↦
            Set.disjoint_left.mpr fun x hx hxB ↦
              (Bouquet.mem_verts.mp hx).elim (fun hxv : x = v ↦ hv_not_verts B hB (hxv ▸ hxB))
                fun hxw ↦ hw_not_verts B hB ((Finset.mem_singleton.mp hxw) ▸ hxB)
          have hdisj_all : G.AreVertexDisjointBouquets (insert Bvw ℬ₂') :=
            Set.pairwise_insert_of_symm.mpr ⟨hℬ₂'.1, fun B hB _ ↦ hdisj_vw B hB⟩
          have hind_all : G.IsIndepSet (G.bouquetRoots (insert Bvw ℬ₂')) := by
            rw [bouquetRoots_insert]; intro a ha b hb hne hadj
            rcases Set.mem_insert_iff.mp ha with rfl | ⟨B, hB, rfl⟩ <;>
              rcases Set.mem_insert_iff.mp hb with rfl | ⟨B', hB', rfl⟩
            · exact hne rfl
            · exact (hcase12 B' hB').2 hadj
            · exact (hcase12 B hB).2 hadj.symm
            · exact hℬ₂'.2 ⟨B, hB, rfl⟩ ⟨B', hB', rfl⟩ hne hadj
          have hw_not_fl : w ∉ G.bouquetFlowers ℬ₂' := fun hmem ↦ by
            obtain ⟨B, hB, hwB⟩ := mem_bouquetFlowers_iff.mp hmem
            exact hw_not_verts B hB (B.flowers_subset_verts hwB)
          have hncard_eq : (G.bouquetFlowers (insert Bvw ℬ₂')).ncard =
              1 + (G.bouquetFlowers ℬ₂').ncard := by
            rw [bouquetFlowers_insert,
              show (Bvw.flowers : Set W) = {w} from Finset.coe_singleton w,
              Set.singleton_union, Set.ncard_insert_of_notMem hw_not_fl (Set.toFinite _), add_comm]
          exact ⟨insert Bvw ℬ₂', ⟨hdisj_all, hind_all⟩, by omega⟩

/-- **Kimura's chordal projective dimension theorem (optimal bouquet family)**: for every finite
chordal graph `G` and field `k`, there exists a semi-strongly disjoint family `ℬ` of bouquets of
`G` with `(G.bouquetFlowers ℬ).ncard = G.edgeRingProjDim k`. -/
theorem IsChordal.exists_isSemiStronglyDisjointBouquets_ncard_eq_edgeRingProjDim (k : Type v)
    [Field k] [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    ∃ ℬ : Set G.Bouquet,
      G.IsSemiStronglyDisjointBouquets ℬ ∧ (G.bouquetFlowers ℬ).ncard = G.edgeRingProjDim k := by
  obtain ⟨ℬ, hℬ, hge⟩ := kimura_chordal_strong_ind k (Nat.card V) G rfl hG
  exact ⟨ℬ, hℬ, le_antisymm
    (ncard_bouquetFlowers_le_edgeRingProjDim_of_isSemiStronglyDisjointBouquets k hℬ) hge⟩

/-- **Chordal projective dimension theorem (optimal minimal vertex cover)**: for every finite
chordal graph `G` and field `k`, there exists a minimal vertex cover `C` of `G` with
`C.ncard = G.edgeRingProjDim k`. -/
theorem IsChordal.exists_isMinimalVertexCover_ncard_eq_edgeRingProjDim (k : Type v) [Field k]
    [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    ∃ C : Set V, G.IsMinimalVertexCover C ∧ C.ncard = G.edgeRingProjDim k := by
  obtain ⟨ℬ, hℬ, hcard⟩ := hG.exists_isSemiStronglyDisjointBouquets_ncard_eq_edgeRingProjDim k
  obtain ⟨C, hC, hsub⟩ := hℬ.exists_isMinimalVertexCover_bouquetFlowers_subset
  exact ⟨C, hC, le_antisymm (ncard_le_edgeRingProjDim_of_isMinimalVertexCover k hC)
    (hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite C))⟩

/-- For a finite chordal graph `G`, `G.edgeRingProjDim k` is the greatest element (`IsGreatest`) of
the set of flower counts of semi-strongly disjoint bouquet families of `G`. -/
theorem IsChordal.isGreatest_ncard_bouquetFlowers (k : Type v) [Field k] [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) :
    IsGreatest
      {m : ℕ | ∃ ℬ : Set G.Bouquet,
        G.IsSemiStronglyDisjointBouquets ℬ ∧ (G.bouquetFlowers ℬ).ncard = m}
      (G.edgeRingProjDim k) :=
  ⟨hG.exists_isSemiStronglyDisjointBouquets_ncard_eq_edgeRingProjDim k,
    fun _ ⟨_, hℬ, hm⟩ ↦ hm ▸
      ncard_bouquetFlowers_le_edgeRingProjDim_of_isSemiStronglyDisjointBouquets k hℬ⟩

/-- For a finite chordal graph `G`, `G.edgeRingProjDim k` is the greatest element (`IsGreatest`) of
the set of cardinalities of minimal vertex covers of `G`. -/
theorem IsChordal.isGreatest_ncard_isMinimalVertexCover (k : Type v) [Field k] [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) :
    IsGreatest {m : ℕ | ∃ C : Set V, G.IsMinimalVertexCover C ∧ C.ncard = m}
      (G.edgeRingProjDim k) :=
  ⟨hG.exists_isMinimalVertexCover_ncard_eq_edgeRingProjDim k,
    fun _ ⟨_, hC, hm⟩ ↦ hm ▸ ncard_le_edgeRingProjDim_of_isMinimalVertexCover k hC⟩

/-- Supremum form of Kimura's chordal projective dimension theorem via semi-strongly disjoint
bouquets. -/
theorem IsChordal.edgeRingProjDim_eq_sSup_ncard_bouquetFlowers (k : Type v) [Field k] [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) :
    G.edgeRingProjDim k =
      sSup {m : ℕ | ∃ ℬ : Set G.Bouquet,
        G.IsSemiStronglyDisjointBouquets ℬ ∧ (G.bouquetFlowers ℬ).ncard = m} :=
  (hG.isGreatest_ncard_bouquetFlowers k).csSup_eq.symm

/-- Supremum form of the chordal projective dimension theorem via minimal vertex covers. -/
theorem IsChordal.edgeRingProjDim_eq_sSup_ncard_isMinimalVertexCover (k : Type v) [Field k]
    [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    G.edgeRingProjDim k =
      sSup {m : ℕ | ∃ C : Set V, G.IsMinimalVertexCover C ∧ C.ncard = m} :=
  (hG.isGreatest_ncard_isMinimalVertexCover k).csSup_eq.symm

end ColonBoundAndChordalProjDim

/-! ### 4. Vertex and Simplicial Elimination Formulas (`indepNum` and Morelli Depth) -/

section EliminationFormulas
universe u v
variable {V : Type u}

/-- **Vertex elimination formula for `indepNum`**: for every finite simple graph `G` and vertex
`v : V`, `G.indepNum = max ((G.induce {u | u ≠ v ∧ ¬ G.Adj v u}).indepNum + 1)`
`(G.induce {u | u ≠ v}).indepNum`. -/
theorem indepNum_eq_max_deleteClosedNbr_deleteVert [Finite V] (G : SimpleGraph V) (v : V) :
    G.indepNum =
      max ((G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}).indepNum + 1)
        (G.induce {u : V | u ≠ v}).indepNum := by
  let U₁ : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
  let U₂ : Set V := {u : V | u ≠ v}
  refine le_antisymm ?_ (max_le ?_ (indepNum_mono_embedding (Embedding.induce U₂)))
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    rw [← hs.card_eq, ← Set.ncard_coe_finset]
    by_cases hvs : v ∈ s
    · let T : Set ↥U₁ := {u : ↥U₁ | u.val ∈ (s : Set V)}
      have hT_ind : (G.induce U₁).IsIndepSet T := fun a ha b hb hne hadj ↦
        hs.isIndepSet ha hb (fun h ↦ hne (Subtype.ext h)) hadj
      let t : Finset ↥U₁ := T.toFinite.toFinset
      have ht_coe : (t : Set ↥U₁) = T := Set.Finite.coe_toFinset _
      have hT_le : T.ncard ≤ (G.induce U₁).indepNum := by
        rw [← ht_coe, Set.ncard_coe_finset]; exact (ht_coe.symm ▸ hT_ind).card_le_indepNum
      have himg : insert v (Subtype.val '' T) = (s : Set V) := by
        ext x; simp only [T, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
        refine ⟨fun h ↦ h.elim (· ▸ hvs) fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hxs ↦ ?_⟩
        exact (em (x = v)).imp id fun hxv ↦
          ⟨⟨x, hxv, hs.isIndepSet hvs hxs (Ne.symm hxv)⟩, hxs, rfl⟩
      have hv_not : v ∉ Subtype.val '' T := by rintro ⟨u, -, huv⟩; exact u.property.1 huv
      have hcard : (s : Set V).ncard = T.ncard + 1 := by
        rw [← himg, Set.ncard_insert_of_notMem hv_not (Set.toFinite _),
          Set.ncard_image_of_injective T Subtype.val_injective]
      exact le_max_of_le_left (hcard ▸ Nat.add_le_add_right hT_le 1)
    · let T : Set ↥U₂ := {u : ↥U₂ | u.val ∈ (s : Set V)}
      have hT_ind : (G.induce U₂).IsIndepSet T := fun a ha b hb hne hadj ↦
        hs.isIndepSet ha hb (fun h ↦ hne (Subtype.ext h)) hadj
      let t : Finset ↥U₂ := T.toFinite.toFinset
      have ht_coe : (t : Set ↥U₂) = T := Set.Finite.coe_toFinset _
      have hT_le : T.ncard ≤ (G.induce U₂).indepNum := by
        rw [← ht_coe, Set.ncard_coe_finset]; exact (ht_coe.symm ▸ hT_ind).card_le_indepNum
      have himg : Subtype.val '' T = (s : Set V) := by
        ext x; simp only [T, Set.mem_image, Finset.mem_coe]
        exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hxs ↦ ⟨⟨x, fun hxv ↦ hvs (hxv ▸ hxs)⟩, hxs, rfl⟩⟩
      have hcard : (s : Set V).ncard = T.ncard := by
        rw [← himg, Set.ncard_image_of_injective T Subtype.val_injective]
      exact le_max_of_le_right (hcard ▸ hT_le)
  · classical
    obtain ⟨s₁, hs₁⟩ := (G.induce U₁).exists_isNIndepSet_indepNum
    let emb : ↥U₁ ↪ V := Function.Embedding.subtype _
    let s : Finset V := insert v (s₁.map emb)
    have hv_notMem : v ∉ s₁.map emb := by
      simp only [Finset.mem_map, emb, Function.Embedding.coe_subtype]
      rintro ⟨u, -, huv⟩; exact u.property.1 huv
    have hs_ind : G.IsIndepSet (s : Set V) := by
      intro a ha b hb hne hadj
      simp only [s, emb, Finset.coe_insert, Finset.coe_map, Function.Embedding.coe_subtype,
        Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at ha hb
      rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
      · exact hne rfl
      · exact y.property.2 hadj
      · exact x.property.2 hadj.symm
      · exact hs₁.isIndepSet hx hy (fun h ↦ hne (congrArg Subtype.val h)) hadj
    have hs_card : s.card = (G.induce U₁).indepNum + 1 := by
      rw [Finset.card_insert_of_notMem hv_notMem, Finset.card_map, hs₁.card_eq, add_comm]
    exact hs_card ▸ hs_ind.card_le_indepNum

/-- **Simplicial elimination formula for `indepNum`**: if `v` is simplicial in a finite graph `G`,
then `G.indepNum = (G.induce {u | u ≠ v ∧ ¬ G.Adj v u}).indepNum + 1`. -/
theorem IsSimplicial.indepNum_eq_deleteClosedNbr_add_one [Finite V] {G : SimpleGraph V} {v : V}
    (hv : G.IsSimplicial v) :
    G.indepNum = (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}).indepNum + 1 := by
  let U₁ : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
  let U₂ : Set V := {u : V | u ≠ v}
  rw [G.indepNum_eq_max_deleteClosedNbr_deleteVert v, max_eq_left_iff]
  obtain ⟨s, hs⟩ := (G.induce U₂).exists_isNIndepSet_indepNum
  rw [← hs.card_eq, ← Set.ncard_coe_finset]
  let f : ↥U₁ → ↥U₂ := fun u ↦ ⟨u.val, u.property.1⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥U₂ → V) h)
  let T : Set ↥U₁ := {u : ↥U₁ | f u ∈ (s : Set ↥U₂)}
  have hT_ind : (G.induce U₁).IsIndepSet T := fun a ha b hb hne hadj ↦
    hs.isIndepSet ha hb (hf_inj.ne hne) hadj
  let t : Finset ↥U₁ := T.toFinite.toFinset
  have ht_coe : (t : Set ↥U₁) = T := Set.Finite.coe_toFinset _
  have hT_le : T.ncard ≤ (G.induce U₁).indepNum := by
    rw [← ht_coe, Set.ncard_coe_finset]; exact (ht_coe.symm ▸ hT_ind).card_le_indepNum
  by_cases hnbr : ∃ x ∈ s, G.Adj v x.val
  · obtain ⟨x₀, hx₀, hvx₀⟩ := hnbr
    have himg : insert x₀ (f '' T) = (s : Set ↥U₂) := by
      ext y; simp only [T, f, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
      refine ⟨fun h ↦ h.elim (· ▸ hx₀) fun ⟨u, hu, huy⟩ ↦ huy ▸ hu, fun hys ↦ ?_⟩
      exact (em (y = x₀)).imp id fun hyx₀ ↦ ⟨⟨y.val, y.property, fun hvy ↦ hs.isIndepSet hx₀ hys
        (Ne.symm hyx₀) (SimpleGraph.isSimplicial_iff.mp hv hvx₀ hvy (Subtype.coe_ne_coe.mpr
          (Ne.symm hyx₀)))⟩, hys, rfl⟩
    have hx₀_not : x₀ ∉ f '' T := by
      rintro ⟨u, -, hux₀⟩; exact u.property.2 ((congrArg (Subtype.val : ↥U₂ → V) hux₀) ▸ hvx₀)
    have hcard : (s : Set ↥U₂).ncard = T.ncard + 1 := by
      rw [← himg, Set.ncard_insert_of_notMem hx₀_not (Set.toFinite _),
        Set.ncard_image_of_injective T hf_inj]
    exact hcard ▸ Nat.add_le_add_right hT_le 1
  · push Not at hnbr
    have himg : f '' T = (s : Set ↥U₂) := by
      ext y; simp only [T, f, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨u, hu, huy⟩ ↦ huy ▸ hu, fun hys ↦ ⟨⟨y.val, y.property, hnbr y hys⟩, hys, rfl⟩⟩
    have hcard : (s : Set ↥U₂).ncard = T.ncard := by
      rw [← himg, Set.ncard_image_of_injective T hf_inj]
    exact (hcard ▸ hT_le).trans (Nat.le_succ _)

/-- Extending any minimal vertex cover `C` of `G.induce {u | u ≠ w ∧ ¬ G.Adj w u}` by
`G.neighborSet w` produces a minimal vertex cover of `G` (holds on arbitrary vertex types `V`). -/
theorem IsMinimalVertexCover.neighborSet_union {G : SimpleGraph V} {w : V}
    {C : Set ↥{u : V | u ≠ w ∧ ¬ G.Adj w u}}
    (hC : (G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).IsMinimalVertexCover C) :
    G.IsMinimalVertexCover (G.neighborSet w ∪ Subtype.val '' C) := by
  classical
  let U : Set V := {u : V | u ≠ w ∧ ¬ G.Adj w u}
  have hmaxU : Maximal (G.induce U).IsIndepSet Cᶜ :=
    isMinimalVertexCover_compl_iff.mp (by simpa only [compl_compl] using hC)
  let I : Set V := insert w (Subtype.val '' Cᶜ)
  have hI_ind : G.IsIndepSet I := by
    intro a ha b hb hne hadj
    rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
    · exact hne rfl
    · exact y.property.2 hadj
    · exact x.property.2 hadj.symm
    · exact hmaxU.1 hx hy (fun h ↦ hne (congrArg Subtype.val h)) hadj
  have hI_max : Maximal G.IsIndepSet I := by
    refine ⟨hI_ind, fun K hK hIK z hzK ↦ ?_⟩
    by_cases hzw : z = w
    · exact Or.inl hzw
    · have hzU : z ∈ U := ⟨hzw, fun hadj ↦ hK (hIK (Set.mem_insert w _)) hzK (Ne.symm hzw) hadj⟩
      let KU : Set ↥U := {x : ↥U | x.val ∈ K}
      have hKU_ind : (G.induce U).IsIndepSet KU := fun a ha b hb hab hadj ↦
        hK ha hb (fun h ↦ hab (Subtype.ext h)) hadj
      exact Or.inr ⟨⟨z, hzU⟩, hmaxU.2 hKU_ind (fun a ha ↦ hIK (Or.inr ⟨a, ha, rfl⟩)) hzK, rfl⟩
  have hcompl_eq : Iᶜ = G.neighborSet w ∪ Subtype.val '' C := by
    ext x
    simp only [I, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_union,
      mem_neighborSet, not_or]
    constructor
    · rintro ⟨hxw, hnot⟩
      by_cases hadj : G.Adj w x
      · exact Or.inl hadj
      · refine Or.inr ⟨⟨x, hxw, hadj⟩, ?_, rfl⟩
        by_contra hxC; exact hnot ⟨⟨x, hxw, hadj⟩, hxC, rfl⟩
    · rintro (hadj | ⟨u, huC, rfl⟩)
      · refine ⟨hadj.ne', fun hex ↦ ?_⟩
        rcases hex with ⟨u, -, hux⟩; exact u.property.2 (hux ▸ hadj)
      · refine ⟨u.property.1, fun hex ↦ ?_⟩
        rcases hex with ⟨u', hu'c, hu'⟩; exact hu'c ((Subtype.val_injective hu') ▸ huC)
  exact hcompl_eq ▸ isMinimalVertexCover_compl_iff.mpr hI_max

private lemma natCard_deleteVert [Finite V] (w : V) :
    1 + Nat.card ↥{u : V | u ≠ w} = Nat.card V := by
  have hdisj : Disjoint ({w} : Set V) {u : V | u ≠ w} :=
    Set.disjoint_singleton_left.mpr fun h ↦ h rfl
  have hunion : ({w} : Set V) ∪ {u : V | u ≠ w} = Set.univ := by ext x; simp [em (x = w)]
  have htot : (({w} : Set V) ∪ {u : V | u ≠ w}).ncard = Nat.card V := by
    rw [hunion, Set.ncard_univ]
  rwa [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton,
    ← Nat.card_coe_set_eq] at htot

private lemma natCard_deleteClosedNbr [Finite V] (G : SimpleGraph V) (w : V) :
    1 + (G.neighborSet w).ncard + Nat.card ↥{u : V | u ≠ w ∧ ¬ G.Adj w u} = Nat.card V := by
  let A : Set V := insert w (G.neighborSet w)
  let U : Set V := {u : V | u ≠ w ∧ ¬ G.Adj w u}
  have hA : A.ncard = 1 + (G.neighborSet w).ncard := by
    rw [Set.ncard_insert_of_notMem (G.loopless.irrefl w) (Set.toFinite _), add_comm]
  have hdisj : Disjoint A U := Set.disjoint_left.mpr fun x hx hxU ↦
    (Set.mem_insert_iff.mp hx).elim hxU.1 hxU.2
  have hunion : A ∪ U = Set.univ := by
    ext x; simp only [A, U, Set.mem_union, Set.mem_insert_iff, mem_neighborSet, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]
    exact (em (x = w)).elim (Or.inl ∘ Or.inl) fun hxw ↦
      (em (G.Adj w x)).elim (Or.inl ∘ Or.inr) fun hadj ↦ Or.inr ⟨hxw, hadj⟩
  have htot : (A ∪ U).ncard = Nat.card V := by rw [hunion, Set.ncard_univ]
  rwa [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hA,
    ← Nat.card_coe_set_eq U] at htot

/-- **General vertex-deletion lower bound on edge-ring depth**: for every finite simple graph `G`,
vertex `w : V`, and field `k`, `min ((G.induce {u | u ≠ w ∧ ¬ G.Adj w u}).edgeRingDepth k + 1)`
`((G.induce {u | u ≠ w}).edgeRingDepth k) ≤ G.edgeRingDepth k`. -/
theorem min_deleteClosedNbr_deleteVert_le_edgeRingDepth (k : Type v) [Field k] [Finite V]
    (G : SimpleGraph V) (w : V) :
    min ((G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).edgeRingDepth k + 1)
        ((G.induce {u : V | u ≠ w}).edgeRingDepth k) ≤ G.edgeRingDepth k := by
  have hab := G.edgeRingProjDim_add_edgeRingDepth k
  have hab₁ := (G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).edgeRingProjDim_add_edgeRingDepth k
  have hab₂ := (G.induce {u : V | u ≠ w}).edgeRingProjDim_add_edgeRingDepth k
  have hc₁ := G.natCard_deleteClosedNbr w
  have hc₂ := natCard_deleteVert w
  have hpd := G.edgeRingProjDim_le_max_deleteClosedNbr_deleteVert k w
  omega

/-- **Chordal closed-neighborhood upper bound on edge-ring depth**: for every finite chordal graph
`G`, vertex `w : V`, and field `k`,
`G.edgeRingDepth k ≤ (G.induce {u | u ≠ w ∧ ¬ G.Adj w u}).edgeRingDepth k + 1`. -/
theorem IsChordal.edgeRingDepth_le_deleteClosedNbr_add_one (k : Type v) [Field k] [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) (w : V) :
    G.edgeRingDepth k ≤ (G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).edgeRingDepth k + 1 := by
  let U₁ : Set V := {u : V | u ≠ w ∧ ¬ G.Adj w u}
  obtain ⟨C, hC, hCcard⟩ := (hG.induce U₁).exists_isMinimalVertexCover_ncard_eq_edgeRingProjDim k
  have hcov : G.IsMinimalVertexCover (G.neighborSet w ∪ Subtype.val '' C) := hC.neighborSet_union
  have hdisj : Disjoint (G.neighborSet w) (Subtype.val '' C) := by
    refine Set.disjoint_left.mpr fun _ hx hy ↦ ?_
    rcases hy with ⟨u, -, hux⟩; exact u.property.2 (hux ▸ hx)
  have hle := ncard_le_edgeRingProjDim_of_isMinimalVertexCover k hcov
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective C Subtype.val_injective, hCcard] at hle
  have hab := G.edgeRingProjDim_add_edgeRingDepth k
  have hab₁ := (G.induce U₁).edgeRingProjDim_add_edgeRingDepth k
  have hc₁ : 1 + (G.neighborSet w).ncard + Nat.card ↥U₁ = Nat.card V := G.natCard_deleteClosedNbr w
  change G.edgeRingDepth k ≤ (G.induce U₁).edgeRingDepth k + 1
  omega

/-- Two-sided depth sandwich for any vertex `w` of a finite chordal graph `G`. -/
theorem IsChordal.min_le_edgeRingDepth_and_le_deleteClosedNbr_add_one (k : Type v) [Field k]
    [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) (w : V) :
    min ((G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).edgeRingDepth k + 1)
        ((G.induce {u : V | u ≠ w}).edgeRingDepth k) ≤ G.edgeRingDepth k ∧
      G.edgeRingDepth k ≤ (G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).edgeRingDepth k + 1 :=
  ⟨G.min_deleteClosedNbr_deleteVert_le_edgeRingDepth k w,
    hG.edgeRingDepth_le_deleteClosedNbr_add_one k w⟩

/-- **Chordal projective dimension recursion at a neighbor of a simplicial vertex**: if `G` is
chordal, `v` is simplicial in `G`, and `G.Adj v w`, then `G.edgeRingProjDim k` equals
`max ((G.neighborSet w).ncard + (G.induce {u | u ≠ w ∧ ¬ G.Adj w u}).edgeRingProjDim k)`
`(1 + (G.induce {u | u ≠ w}).edgeRingProjDim k)`. -/
theorem IsChordal.edgeRingProjDim_eq_max_of_adj_isSimplicial (k : Type v) [Field k] [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) {v w : V} (hv : G.IsSimplicial v) (hadj : G.Adj v w) :
    G.edgeRingProjDim k =
      max ((G.neighborSet w).ncard +
          (G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).edgeRingProjDim k)
        (1 + (G.induce {u : V | u ≠ w}).edgeRingProjDim k) := by
  let U₁ : Set V := {u : V | u ≠ w ∧ ¬ G.Adj w u}
  let U₂ : Set V := {u : V | u ≠ w}
  refine le_antisymm (G.edgeRingProjDim_le_max_deleteClosedNbr_deleteVert k w) (max_le ?_ ?_)
  · have hdep : G.edgeRingDepth k ≤ (G.induce U₁).edgeRingDepth k + 1 :=
      hG.edgeRingDepth_le_deleteClosedNbr_add_one k w
    have hab := G.edgeRingProjDim_add_edgeRingDepth k
    have hab₁ := (G.induce U₁).edgeRingProjDim_add_edgeRingDepth k
    have hc₁ : 1 + (G.neighborSet w).ncard + Nat.card ↥U₁ = Nat.card V :=
      G.natCard_deleteClosedNbr w
    change (G.neighborSet w).ncard + (G.induce U₁).edgeRingProjDim k ≤ G.edgeRingProjDim k
    omega
  · obtain ⟨C₂, hC₂, hC₂card⟩ :=
      (hG.induce U₂).exists_isMinimalVertexCover_ncard_eq_edgeRingProjDim k
    have hnot_sub : ¬ G.neighborSet w ⊆ Subtype.val '' C₂ := by
      intro hsub
      let v₂ : ↥U₂ := ⟨v, hadj.ne⟩
      obtain ⟨v₂', hv₂'C, hv₂'_eq⟩ := hsub hadj.symm
      have hv₂C : v₂ ∈ C₂ := (Subtype.val_injective (by exact hv₂'_eq : v₂'.val = v₂.val)) ▸ hv₂'C
      have hex_u : ∃ u₂ : ↥U₂, u₂ ∉ C₂ ∧ (G.induce U₂).Adj v₂ u₂ := by
        by_contra hall; push Not at hall
        have hcov' : (G.induce U₂).IsVertexCover (C₂ \ {v₂}) := fun a b hab ↦ by
          by_cases hav : a = v₂
          · subst hav; exact Or.inr ⟨by_contra fun hbC ↦ hall b hbC hab, hab.ne.symm⟩
          · by_cases hbv : b = v₂
            · subst hbv; exact Or.inl ⟨by_contra fun haC ↦ hall a haC hab.symm, hab.ne⟩
            · exact (hC₂.isVertexCover hab).imp (fun h ↦ ⟨h, hav⟩) (fun h ↦ ⟨h, hbv⟩)
        exact ((isMinimalVertexCover_iff.mp hC₂).2 hcov' Set.sdiff_subset hv₂C).2 rfl
      obtain ⟨u₂, hu₂_notC, hvu₂⟩ := hex_u
      obtain ⟨u₂', hu₂'C, hu₂'_eq⟩ := hsub (SimpleGraph.isSimplicial_iff.mp hv hadj hvu₂
        u₂.property.symm)
      exact hu₂_notC ((Subtype.val_injective hu₂'_eq) ▸ hu₂'C)
    obtain ⟨z₀, hz₀_nbr, hz₀_notMem⟩ := Set.not_subset.mp hnot_sub
    let C : Set V := insert w (Subtype.val '' C₂)
    have hC_cov : G.IsVertexCover C := fun a b hab ↦ by
      by_cases haw : a = w
      · exact Or.inl (haw ▸ Set.mem_insert w _)
      · by_cases hbw : b = w
        · exact Or.inr (hbw ▸ Set.mem_insert w _)
        · rcases hC₂.isVertexCover (by exact hab : (G.induce U₂).Adj ⟨a, haw⟩ ⟨b, hbw⟩) with
            haC | hbC
          · exact Or.inl (Or.inr ⟨⟨a, haw⟩, haC, rfl⟩)
          · exact Or.inr (Or.inr ⟨⟨b, hbw⟩, hbC, rfl⟩)
    have hC_min : G.IsMinimalVertexCover C := isMinimalVertexCover_iff.mpr
      ⟨hC_cov, fun D hD hDC x hxC ↦ by
        rcases Set.mem_insert_iff.mp hxC with rfl | ⟨u, huC, rfl⟩
        · rcases hD hz₀_nbr with hwD | hz₀D
          · exact hwD
          · rcases hDC hz₀D with hz₀w | hz₀_img
            · exact (hz₀_nbr.ne' hz₀w).elim
            · exact (hz₀_notMem hz₀_img).elim
        · let D₂ : Set ↥U₂ := {y : ↥U₂ | y.val ∈ D}
          have hD₂_sub : D₂ ⊆ C₂ := fun y hyD ↦ by
            rcases hDC hyD with hyw | ⟨y', hy'C, hy'_eq⟩
            · exact (y.property hyw).elim
            · exact (Subtype.val_injective hy'_eq) ▸ hy'C
          exact (isMinimalVertexCover_iff.mp hC₂).2 (fun a b hab ↦ hD hab) hD₂_sub huC⟩
    have hw_not_img : w ∉ Subtype.val '' C₂ := by rintro ⟨u, -, huw⟩; exact u.property huw
    have hle := ncard_le_edgeRingProjDim_of_isMinimalVertexCover k hC_min
    rwa [Set.ncard_insert_of_notMem hw_not_img (Set.toFinite _),
      Set.ncard_image_of_injective C₂ Subtype.val_injective, hC₂card, add_comm] at hle

/-- **Morelli's exact depth formula for chordal edge rings**: if `G` is chordal, `v` is simplicial
in `G`, and `G.Adj v w`, then `G.edgeRingDepth k` equals
`min ((G.induce {u | u ≠ w ∧ ¬ G.Adj w u}).edgeRingDepth k + 1)`
`((G.induce {u | u ≠ w}).edgeRingDepth k)`. -/
theorem IsChordal.edgeRingDepth_eq_min_of_adj_isSimplicial (k : Type v) [Field k] [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) {v w : V} (hv : G.IsSimplicial v) (hadj : G.Adj v w) :
    G.edgeRingDepth k =
      min ((G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).edgeRingDepth k + 1)
        ((G.induce {u : V | u ≠ w}).edgeRingDepth k) := by
  have hpd := hG.edgeRingProjDim_eq_max_of_adj_isSimplicial k hv hadj
  have hab := G.edgeRingProjDim_add_edgeRingDepth k
  have hab₁ := (G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).edgeRingProjDim_add_edgeRingDepth k
  have hab₂ := (G.induce {u : V | u ≠ w}).edgeRingProjDim_add_edgeRingDepth k
  have hc₁ := G.natCard_deleteClosedNbr w
  have hc₂ := natCard_deleteVert w
  omega

/-- The initial vertex `σ 0` of any perfect elimination ordering `σ : Fin (n + 1) ≃ V` of `G` is
simplicial in `G`. -/
theorem IsPerfectElimination.isSimplicial_zero {G : SimpleGraph V} {n : ℕ} {σ : Fin (n + 1) ≃ V}
    (hσ : G.IsPerfectElimination σ) : G.IsSimplicial (σ 0) := by
  rw [isSimplicial_def]
  intro x hx y hy hne
  let j : Fin (n + 1) := σ.symm x
  let k : Fin (n + 1) := σ.symm y
  have hj0 : 0 < j := Fin.pos_iff_ne_zero.mpr fun hj ↦
    hx.ne' (by simpa [j, hj] using (σ.apply_symm_apply x).symm)
  have hk0 : 0 < k := Fin.pos_iff_ne_zero.mpr fun hk ↦
    hy.ne' (by simpa [k, hk] using (σ.apply_symm_apply y).symm)
  have hadj := isPerfectElimination_iff.mp hσ hj0 hk0 (σ.symm.injective.ne hne)
    (by simpa [j] using hx) (by simpa [k] using hy)
  simpa [j, k] using hadj

end EliminationFormulas

/-! ### 5. Concrete `P_4` Witness for Simplicial Deletion -/

section PathGraphFourWitness
universe v

/-- The identity bijection `Equiv.refl (Fin 4)` is a perfect elimination ordering of
`pathGraph 4`. -/
theorem isPerfectElimination_pathGraph_four :
    (pathGraph 4).IsPerfectElimination (Equiv.refl (Fin 4)) := by
  rw [isPerfectElimination_iff]
  intro i j k hij hik hjk hadj_j hadj_k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [pathGraph_adj]

/-- Endpoint `0 : Fin 4` is simplicial in `pathGraph 4`. -/
theorem isSimplicial_pathGraph_four_zero : (pathGraph 4).IsSimplicial 0 :=
  isPerfectElimination_pathGraph_four.isSimplicial_zero

/-- Over every field `k`, `pathGraph 4` has projective dimension `2`. -/
theorem edgeRingProjDim_pathGraph_four (k : Type v) [Field k] :
    (pathGraph 4).edgeRingProjDim k = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hCcard⟩ :=
      isChordal_pathGraph_four.exists_isMinimalVertexCover_ncard_eq_edgeRingProjDim k
    rw [← hCcard]
    have hmax : Maximal (pathGraph 4).IsIndepSet Cᶜ :=
      isMinimalVertexCover_compl_iff.mp (by simpa only [compl_compl] using hC)
    have h2 : 2 ≤ Cᶜ.ncard := by
      by_contra hlt
      rcases Nat.eq_zero_or_pos Cᶜ.ncard with h0 | hpos
      · have hemp : Cᶜ = ∅ := (Set.ncard_eq_zero (s := Cᶜ)).mp h0
        have hsub := hmax.2 (by simp : (pathGraph 4).IsIndepSet ({0} : Set (Fin 4)))
          (hemp ▸ Set.empty_subset _) (Set.mem_singleton 0)
        exact Set.notMem_empty 0 (hemp ▸ hsub)
      · obtain ⟨x, hxeq⟩ := Set.ncard_eq_one.mp (by omega : Cᶜ.ncard = 1)
        let y : Fin 4 := if x = 0 ∨ x = 1 then 3 else 0
        have hxy_ne : x ≠ y := by fin_cases x <;> decide
        have hxy_nadj : ¬ (pathGraph 4).Adj x y := by fin_cases x <;> decide
        have hind2 : (pathGraph 4).IsIndepSet ({x, y} : Set (Fin 4)) := fun a ha b hb hne ↦ by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hne rfl).elim
          · exact hxy_nadj
          · exact fun h ↦ hxy_nadj h.symm
          · exact (hne rfl).elim
        have hy_mem := hmax.2 hind2 (hxeq ▸ Set.singleton_subset_iff.mpr (Or.inl rfl)) (Or.inr rfl)
        exact hxy_ne ((Set.mem_singleton_iff.mp (hxeq ▸ hy_mem)).symm)
    have htot : C.ncard + Cᶜ.ncard = 4 := by
      rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
        Set.union_compl_self, Set.ncard_univ, Nat.card_fin]
    omega
  · let C₀ : Set (Fin 4) := ({(0 : Fin 4), (2 : Fin 4)} : Set (Fin 4))
    have hcov : (pathGraph 4).IsVertexCover C₀ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [C₀, pathGraph_adj]
    have hmin : (pathGraph 4).IsMinimalVertexCover C₀ := isMinimalVertexCover_iff.mpr
      ⟨hcov, fun D hD hDC x hx ↦ by
        have h0 : (0 : Fin 4) ∈ D := (hD (by decide : (pathGraph 4).Adj 0 1)).resolve_right
          fun h ↦ absurd (hDC h) (by decide)
        have h2 : (2 : Fin 4) ∈ D := (hD (by decide : (pathGraph 4).Adj 2 3)).resolve_right
          fun h ↦ absurd (hDC h) (by decide)
        exact (Set.mem_insert_iff.mp hx).elim (· ▸ h0) fun hx2 ↦
          (Set.mem_singleton_iff.mp hx2) ▸ h2⟩
    have hcard : C₀.ncard = 2 := Set.ncard_pair (by decide)
    exact hcard ▸ ncard_le_edgeRingProjDim_of_isMinimalVertexCover k hmin

/-- Over every field `k`, `pathGraph 4` has edge-ring depth `2`. -/
theorem edgeRingDepth_pathGraph_four (k : Type v) [Field k] :
    (pathGraph 4).edgeRingDepth k = 2 := by
  have hab := (pathGraph 4).edgeRingProjDim_add_edgeRingDepth k
  rw [edgeRingProjDim_pathGraph_four, Nat.card_fin] at hab; omega

/-- Deleting simplicial vertex `0` from `pathGraph 4` leaves `P_3` with projective dimension `2`
over every field `k`. -/
theorem edgeRingProjDim_pathGraph_four_deleteZero (k : Type v) [Field k] :
    ((pathGraph 4).induce {u : Fin 4 | u ≠ 0}).edgeRingProjDim k = 2 := by
  let U : Set (Fin 4) := {u : Fin 4 | u ≠ 0}
  have : Nonempty ↥U := ⟨⟨1, by decide⟩⟩
  have hcardU : Nat.card ↥U = 3 := by
    have h := natCard_deleteVert (0 : Fin 4); rw [Nat.card_fin] at h; exact Nat.add_left_cancel h
  have hlt : ((pathGraph 4).induce U).edgeRingProjDim k < 3 :=
    hcardU ▸ ((pathGraph 4).induce U).edgeRingProjDim_lt_natCard k
  let u₁ : ↥U := ⟨1, by decide⟩; let u₂ : ↥U := ⟨2, by decide⟩; let u₃ : ↥U := ⟨3, by decide⟩
  let C : Set ↥U := ({u₁, u₃} : Set ↥U)
  have hcov : ((pathGraph 4).induce U).IsVertexCover C := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; fin_cases a <;> fin_cases b <;> simp_all [C, u₁, u₃, pathGraph_adj]
  have hmin : ((pathGraph 4).induce U).IsMinimalVertexCover C := isMinimalVertexCover_iff.mpr
    ⟨hcov, fun D hD hDC x hx ↦ by
      have hu₁ : u₁ ∈ D :=
        (hD (by decide : ((pathGraph 4).induce U).Adj u₁ u₂)).resolve_right fun h2 ↦
          (hDC h2).elim (fun h ↦ absurd (congrArg Subtype.val h) (by decide))
            (fun h ↦ absurd (congrArg Subtype.val (Set.mem_singleton_iff.mp h)) (by decide))
      have hu₃ : u₃ ∈ D :=
        (hD (by decide : ((pathGraph 4).induce U).Adj u₂ u₃)).resolve_left fun h2 ↦
          (hDC h2).elim (fun h ↦ absurd (congrArg Subtype.val h) (by decide))
            (fun h ↦ absurd (congrArg Subtype.val (Set.mem_singleton_iff.mp h)) (by decide))
      exact (Set.mem_insert_iff.mp hx).elim (· ▸ hu₁) fun hx3 ↦
        (Set.mem_singleton_iff.mp hx3) ▸ hu₃⟩
  have hge : 2 ≤ ((pathGraph 4).induce U).edgeRingProjDim k :=
    (Set.ncard_pair (by decide : u₁ ≠ u₃)) ▸ ncard_le_edgeRingProjDim_of_isMinimalVertexCover k hmin
  change ((pathGraph 4).induce U).edgeRingProjDim k = 2
  omega

/-- Deleting simplicial vertex `0` from `pathGraph 4` drops edge-ring depth from `2` to `1` over
every field `k`. -/
theorem edgeRingDepth_pathGraph_four_deleteZero (k : Type v) [Field k] :
    ((pathGraph 4).induce {u : Fin 4 | u ≠ 0}).edgeRingDepth k = 1 := by
  have hab := ((pathGraph 4).induce {u : Fin 4 | u ≠ 0}).edgeRingProjDim_add_edgeRingDepth k
  have hcard : Nat.card ↥{u : Fin 4 | u ≠ 0} = 3 := by
    have h := natCard_deleteVert (0 : Fin 4); rw [Nat.card_fin] at h; exact Nat.add_left_cancel h
  rw [edgeRingProjDim_pathGraph_four_deleteZero, hcard] at hab; omega

/-- Deleting the closed neighborhood `N[0] = {0, 1}` of `0` in `pathGraph 4` leaves `K_2` on
`{2, 3}`, which has edge-ring depth `1` over every field `k`. -/
theorem edgeRingDepth_pathGraph_four_deleteClosedNbrZero (k : Type v) [Field k] :
    ((pathGraph 4).induce {u : Fin 4 | u ≠ 0 ∧ ¬ (pathGraph 4).Adj 0 u}).edgeRingDepth k = 1 := by
  let U₁ : Set (Fin 4) := {u : Fin 4 | u ≠ 0 ∧ ¬ (pathGraph 4).Adj 0 u}
  have : Nonempty ↥U₁ := ⟨⟨2, by decide⟩⟩
  have htop : (pathGraph 4).induce U₁ = ⊤ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha23 : a = 2 ∨ a = 3 := by fin_cases a <;> simp_all [U₁, pathGraph_adj]
    have hb23 : b = 2 ∨ b = 3 := by fin_cases b <;> simp_all [U₁, pathGraph_adj]
    simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
    rcases ha23 with rfl | rfl <;> rcases hb23 with rfl | rfl <;> decide
  rw [htop, edgeRingDepth_top]

/-- Strict inequality in the general simplicial-deletion depth lower bound on `pathGraph 4` at the
simplicial vertex `0`: `min (depth(P_4 \ N[0]) + 1) (depth(P_4 \ 0)) = 1 < 2 = depth(P_4)` over
every field `k`. -/
theorem min_lt_edgeRingDepth_pathGraph_four (k : Type v) [Field k] :
    min (((pathGraph 4).induce {u : Fin 4 | u ≠ 0 ∧ ¬ (pathGraph 4).Adj 0 u}).edgeRingDepth k + 1)
        (((pathGraph 4).induce {u : Fin 4 | u ≠ 0}).edgeRingDepth k) <
      (pathGraph 4).edgeRingDepth k := by
  rw [edgeRingDepth_pathGraph_four_deleteClosedNbrZero, edgeRingDepth_pathGraph_four_deleteZero,
    edgeRingDepth_pathGraph_four]; decide

/-- Bundled witness over `ℚ` on the 4-path `pathGraph 4` showing that `pathGraph 4` is chordal
with simplicial vertex `0`, `edgeRingProjDim = edgeRingDepth = 2`, while deleting `0` yields
`edgeRingProjDim = 2` and `edgeRingDepth = 1 < 2`. -/
theorem pathGraph_four_simplicial_deletion_witness_rat :
    (pathGraph 4).IsChordal ∧ (pathGraph 4).IsSimplicial 0 ∧
      (pathGraph 4).edgeRingProjDim ℚ = 2 ∧ (pathGraph 4).edgeRingDepth ℚ = 2 ∧
      ((pathGraph 4).induce {u : Fin 4 | u ≠ 0}).edgeRingProjDim ℚ = 2 ∧
      ((pathGraph 4).induce {u : Fin 4 | u ≠ 0}).edgeRingDepth ℚ = 1 ∧
      ((pathGraph 4).induce {u : Fin 4 | u ≠ 0}).edgeRingDepth ℚ <
        (pathGraph 4).edgeRingDepth ℚ :=
  ⟨isChordal_pathGraph_four, isSimplicial_pathGraph_four_zero, edgeRingProjDim_pathGraph_four ℚ,
    edgeRingDepth_pathGraph_four ℚ, edgeRingProjDim_pathGraph_four_deleteZero ℚ,
    edgeRingDepth_pathGraph_four_deleteZero ℚ,
    by rw [edgeRingDepth_pathGraph_four_deleteZero, edgeRingDepth_pathGraph_four]; decide⟩

end PathGraphFourWitness

end SimpleGraph

end
