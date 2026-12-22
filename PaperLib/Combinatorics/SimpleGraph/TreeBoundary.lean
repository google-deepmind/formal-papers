module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Basic

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure

/-!
# Visual Boundary of Rooted Trees, Horospherical Index, and Uniform Boundary Measure

This module develops the topological, geometric, and measure-theoretic theory of the visual
boundary of a rooted tree `(G, o)` on an arbitrary vertex set `V`:

1. **Geodesic rays (`SimpleGraph.IsTree.GeodesicRay`)**: infinite simple paths starting at `o`,
   with constructor `ofIsChild` from rooted child chains, exact vertex-length and parent-step
   identities, and ancestor characterization along a ray.
2. **Profinite boundary topology, compactness, Borel structure, and cylinder sectors
   (`SimpleGraph.IsTree.boundarySector`, `MeasureTheory.Measure.ext_of_boundarySector`,
   `MeasureTheory.VectorMeasure.ext_of_boundarySector`)**: the subspace topology induced from
   `ℕ → V` with discrete `V`, Hausdorffness, total disconnectedness, first countability,
   Tychonoff compactness and second countability when `G` is locally finite, clopen cylinder
   sectors, topological basis and `π`-system generation of the Borel `σ`-algebra, and
   extensionality of finite Borel measures and vector measures on boundary sectors.
3. **Confluent vertex and horospherical index (`SimpleGraph.IsTree.confluenceDepth`,
   `SimpleGraph.IsTree.confluenceVertex`, `SimpleGraph.IsTree.horIndex`)**: the deepest vertex
   common to the root geodesic of `x` and a ray `ξ`, the horospherical index
   `2 * confluenceDepth - vertexLength`, parent-jump identities, the unique increasing neighbor
   property, and local constancy, continuity, and measurability on the boundary.
4. **Homogeneous trees of degree `q + 1` (`SimpleGraph.IsTree.sphereFinset`,
   `SimpleGraph.IsTree.cantorHomeomorph`, `SimpleGraph.IsTree.not_countable_geodesicRay`,
   `SimpleGraph.IsTree.boundaryUniformMeasure`)**: exact child and sphere cardinalities,
   Cantor-product homeomorphism `GeodesicRay hG o ≃ₜ Fin (q + 1) × (ℕ → Fin q)`, uncountability
   for `2 ≤ q`, construction and uniqueness of the uniform boundary probability measure via
   `Measure.infinitePi`, and separability of complex `L^p` spaces for `1 ≤ p < ∞`.
5. **Concrete witnesses on `SimpleGraph.hasse ℤ`**: `2`-regularity, explicit bijection
   `GeodesicRay ≃ Bool` and cardinality `2`, exact horospherical indices `x` and `-x`, and sector
   mass `2⁻¹`.

## Main declarations

- `SimpleGraph.IsTree.GeodesicRay`, `SimpleGraph.IsTree.GeodesicRay.ofIsChild`,
  `SimpleGraph.IsTree.GeodesicRay.isChild_succ`,
  `SimpleGraph.IsTree.GeodesicRay.vertexLength_apply`,
  `SimpleGraph.IsTree.GeodesicRay.treeParent_succ`,
  `SimpleGraph.IsTree.GeodesicRay.isAncestor_apply_iff`
- `SimpleGraph.IsTree.GeodesicRay.instTopologicalSpace`,
  `SimpleGraph.IsTree.GeodesicRay.instCompactSpace`,
  `SimpleGraph.IsTree.GeodesicRay.instSecondCountableTopology`,
  `SimpleGraph.IsTree.GeodesicRay.instMeasurableSpace`,
  `SimpleGraph.IsTree.GeodesicRay.instBorelSpace`,
  `SimpleGraph.IsTree.boundarySector`, `SimpleGraph.IsTree.isClopen_boundarySector`,
  `SimpleGraph.IsTree.boundarySector_eq_biUnion_children`,
  `SimpleGraph.IsTree.pairwiseDisjoint_boundarySector_children`,
  `SimpleGraph.IsTree.boundarySector_nonempty_of_hasNoTerminalVertices`,
  `SimpleGraph.IsTree.borel_eq_generateFrom_boundarySector`,
  `MeasureTheory.Measure.ext_of_boundarySector`,
  `MeasureTheory.VectorMeasure.ext_of_boundarySector`
- `SimpleGraph.IsTree.confluenceDepth`, `SimpleGraph.IsTree.confluenceVertex`,
  `SimpleGraph.IsTree.horIndex`, `SimpleGraph.IsTree.horIndex_eq_sub_dist`,
  `SimpleGraph.IsTree.horIndex_eq_vertexLength_iff`,
  `SimpleGraph.IsTree.horIndex_of_mem_boundarySector`,
  `SimpleGraph.IsTree.horIndex_treeParent_of_mem_boundarySector`,
  `SimpleGraph.IsTree.horIndex_eq_treeParent_sub_one_of_notMem_boundarySector`,
  `SimpleGraph.IsTree.existsUnique_adj_horIndex_add_one`,
  `SimpleGraph.IsTree.horIndex_adj_eq_sub_one_of_ne`,
  `SimpleGraph.IsTree.horIndex_eq_of_eq_on_le`, `SimpleGraph.IsTree.continuous_horIndex`,
  `SimpleGraph.IsTree.measurable_horIndex`
- `SimpleGraph.IsTree.sphereFinset`, `SimpleGraph.IsTree.card_childrenFinset_root`,
  `SimpleGraph.IsTree.card_childrenFinset_ne_root`, `SimpleGraph.IsTree.card_sphereFinset`,
  `SimpleGraph.IsTree.cantorHomeomorph`, `SimpleGraph.IsTree.nonempty_homeomorph_cantor`,
  `SimpleGraph.IsTree.not_countable_geodesicRay`,
  `SimpleGraph.IsTree.boundaryUniformMeasure`,
  `SimpleGraph.IsTree.instIsProbabilityMeasureBoundaryUniformMeasure`,
  `SimpleGraph.IsTree.boundaryUniformMeasure_boundarySector`,
  `SimpleGraph.IsTree.boundaryUniformMeasure_unique`,
  `SimpleGraph.IsTree.separableSpace_Lp_boundaryUniformMeasure`
- `SimpleGraph.isRegularOfDegree_hasse_int`, `SimpleGraph.hasseIntPosGeodesicRay`,
  `SimpleGraph.hasseIntNegGeodesicRay`, `SimpleGraph.hasseIntGeodesicRayEquivBool`,
  `SimpleGraph.natCard_geodesicRay_hasse_int`, `SimpleGraph.horIndex_hasseIntPosGeodesicRay`,
  `SimpleGraph.horIndex_hasseIntNegGeodesicRay`,
  `SimpleGraph.boundaryUniformMeasure_hasse_int_sector`

## References

* Joel M. Cohen, Mauro Pagliacci, Massimo A Picardello, *Universal properties of the isotropic
  Laplace operator on homogeneous trees*, arXiv:2202.07772 (2022) (source licensed under CC BY
  4.0).
-/

open MeasureTheory

public section

namespace SimpleGraph.IsTree

/-! ### Geodesic Rays in a Rooted Tree -/

section GeodesicRays

variable {V : Type*} {G : SimpleGraph V}

/-- A geodesic ray starting at root `o` in a tree `G`: an injective infinite sequence of adjacent
vertices beginning at `o`. -/
@[ext]
structure GeodesicRay (hG : G.IsTree) (o : V) where
  /-- The sequence of vertices visited by the geodesic ray. -/
  toFun : ℕ → V
  /-- The ray starts at the root `o`. -/
  zero_eq : toFun 0 = o
  /-- Consecutive vertices along the ray are adjacent in `G`. -/
  adj : ∀ n : ℕ, G.Adj (toFun n) (toFun (n + 1))
  /-- The ray visits no vertex more than once. -/
  injective : Function.Injective toFun

instance GeodesicRay.instCoeFun {hG : G.IsTree} {o : V} :
    CoeFun (hG.GeodesicRay o) (fun _ ↦ ℕ → V) :=
  ⟨GeodesicRay.toFun⟩

@[simp]
theorem GeodesicRay.coe_mk {hG : G.IsTree} {o : V} (f : ℕ → V) (h0 : f 0 = o)
    (hadj : ∀ n, G.Adj (f n) (f (n + 1))) (hinj : Function.Injective f) (n : ℕ) :
    (GeodesicRay.mk (hG := hG) (o := o) f h0 hadj hinj) n = f n :=
  rfl

@[simp]
theorem GeodesicRay.apply_zero {hG : G.IsTree} {o : V} (ξ : hG.GeodesicRay o) : ξ 0 = o :=
  ξ.zero_eq

@[simp]
theorem GeodesicRay.adj_succ {hG : G.IsTree} {o : V} (ξ : hG.GeodesicRay o) (n : ℕ) :
    G.Adj (ξ n) (ξ (n + 1)) :=
  ξ.adj n

@[simp]
theorem GeodesicRay.isChild_succ {hG : G.IsTree} {o : V} (ξ : hG.GeodesicRay o) (n : ℕ) :
    hG.IsChild o (ξ n) (ξ (n + 1)) := by
  induction n with
  | zero =>
    rw [ξ.apply_zero]
    exact ⟨by simpa using ξ.adj_succ 0, hG.isAncestor_root o (ξ 1)⟩
  | succ n ih =>
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp (ξ.adj_succ (n + 1)) with hc | hup
    · exact hc
    · exfalso
      exact (by omega : n + 2 ≠ n) (ξ.injective (hup.unique_parent ih))

@[simp]
theorem GeodesicRay.vertexLength_apply {hG : G.IsTree} {o : V} (ξ : hG.GeodesicRay o) (n : ℕ) :
    G.vertexLength o (ξ n) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [(ξ.isChild_succ n).vertexLength_eq, ih]

@[simp]
theorem GeodesicRay.treeParent_succ {hG : G.IsTree} {o : V} (ξ : hG.GeodesicRay o) (n : ℕ) :
    hG.treeParent o (ξ (n + 1)) = ξ n :=
  hG.isAncestor_treeParent_of_isChild (ξ.isChild_succ n)

theorem GeodesicRay.isAncestor_apply_of_le {hG : G.IsTree} {o : V} (ξ : hG.GeodesicRay o)
    {m n : ℕ} (hmn : m ≤ n) : hG.IsAncestor o (ξ m) (ξ n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact hG.isAncestor_refl o (ξ m)
  | succ k _ ih => exact hG.isAncestor_trans ih (ξ.isChild_succ k).isAncestor

@[simp]
theorem GeodesicRay.isAncestor_apply_iff {hG : G.IsTree} {o : V} (ξ : hG.GeodesicRay o)
    {m n : ℕ} : hG.IsAncestor o (ξ m) (ξ n) ↔ m ≤ n :=
  ⟨fun h ↦ by simpa only [ξ.vertexLength_apply] using hG.vertexLength_le_of_isAncestor h,
    ξ.isAncestor_apply_of_le⟩

/-- Every ancestor of `ξ n` coincides with `ξ` evaluated at its depth. -/
theorem GeodesicRay.eq_of_isAncestor_apply {hG : G.IsTree} {o : V} (ξ : hG.GeodesicRay o)
    {u : V} {n : ℕ} (hu : hG.IsAncestor o u (ξ n)) : u = ξ (G.vertexLength o u) := by
  induction n with
  | zero =>
    rw [ξ.apply_zero, hG.isAncestor_root_iff] at hu
    simp [hu]
  | succ n ih =>
    rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent (ξ.isChild_succ n).ne_root).mp hu with
      rfl | hpar
    · simp
    · rw [ξ.treeParent_succ] at hpar
      exact ih hpar

/-- If two geodesic rays agree at step `n`, then they agree at all steps `m ≤ n`. -/
theorem GeodesicRay.eq_of_apply_eq {hG : G.IsTree} {o : V} (ξ₁ ξ₂ : hG.GeodesicRay o)
    {m n : ℕ} (hmn : m ≤ n) (heq : ξ₁ n = ξ₂ n) : ξ₁ m = ξ₂ m := by
  have hanc : hG.IsAncestor o (ξ₁ m) (ξ₂ n) := heq ▸ ξ₁.isAncestor_apply_of_le hmn
  simpa only [ξ₁.vertexLength_apply] using ξ₂.eq_of_isAncestor_apply hanc

/-- Construct a geodesic ray from a sequence starting at `o` in which each term is a child of the
preceding term. -/
@[expose]
def GeodesicRay.ofIsChild (hG : G.IsTree) (o : V) (f : ℕ → V) (h0 : f 0 = o)
    (hc : ∀ n, hG.IsChild o (f n) (f (n + 1))) : hG.GeodesicRay o where
  toFun := f
  zero_eq := h0
  adj n := (hc n).adj
  injective := by
    have hlen : ∀ n, G.vertexLength o (f n) = n := fun n ↦ by
      induction n with
      | zero => simp [h0]
      | succ n ih => rw [(hc n).vertexLength_eq, ih]
    intro m n hmn
    have := congrArg (G.vertexLength o) hmn
    rwa [hlen m, hlen n] at this

@[simp]
theorem GeodesicRay.ofIsChild_apply (hG : G.IsTree) (o : V) (f : ℕ → V) (h0 : f 0 = o)
    (hc : ∀ n, hG.IsChild o (f n) (f (n + 1))) (n : ℕ) :
    GeodesicRay.ofIsChild hG o f h0 hc n = f n :=
  rfl

end GeodesicRays

/-! ### Visual Topology, Compactness, Borel Structure, and Boundary Sectors -/

section BoundaryTopology

variable {V : Type*} {G : SimpleGraph V}

/-- The visual topology on `hG.GeodesicRay o`, induced by the coordinate embedding into `ℕ → V`
where `V` carries the discrete topology. -/
instance GeodesicRay.instTopologicalSpace (hG : G.IsTree) (o : V) :
    TopologicalSpace (hG.GeodesicRay o) :=
  TopologicalSpace.induced (fun (ξ : hG.GeodesicRay o) (n : ℕ) ↦ ξ n)
    (@Pi.topologicalSpace ℕ (fun _ ↦ V) (fun _ ↦ ⊥))

private theorem GeodesicRay.isEmbedding_coe (hG : G.IsTree) (o : V) :
    let _ : TopologicalSpace V := ⊥
    Topology.IsEmbedding (fun (ξ : hG.GeodesicRay o) (n : ℕ) ↦ ξ n) := by
  let _ : TopologicalSpace V := ⊥
  exact ⟨⟨rfl⟩, fun _ _ h ↦ GeodesicRay.ext h⟩

/-- The visual topology on `hG.GeodesicRay o` is Hausdorff. -/
instance GeodesicRay.instT2Space (hG : G.IsTree) (o : V) : T2Space (hG.GeodesicRay o) := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  exact (GeodesicRay.isEmbedding_coe hG o).t2Space

/-- The visual topology on `hG.GeodesicRay o` is totally disconnected. -/
instance GeodesicRay.instTotallyDisconnectedSpace (hG : G.IsTree) (o : V) :
    TotallyDisconnectedSpace (hG.GeodesicRay o) := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  have hemb := GeodesicRay.isEmbedding_coe hG o
  rw [totallyDisconnectedSpace_iff]
  have himg : IsTotallyDisconnected (Set.range (fun (ξ : hG.GeodesicRay o) (n : ℕ) ↦ ξ n)) :=
    isTotallyDisconnected_of_totallyDisconnectedSpace _
  rw [← Set.image_univ] at himg
  exact (hemb.isTotallyDisconnected_image).mp himg

/-- The visual topology on `hG.GeodesicRay o` is first countable. -/
instance GeodesicRay.instFirstCountableTopology (hG : G.IsTree) (o : V) :
    FirstCountableTopology (hG.GeodesicRay o) := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  exact (GeodesicRay.isEmbedding_coe hG o).firstCountableTopology

/-- In a locally finite tree, the visual boundary `hG.GeodesicRay o` is compact. -/
instance GeodesicRay.instCompactSpace [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    CompactSpace (hG.GeodesicRay o) := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  have hemb := GeodesicRay.isEmbedding_coe hG o
  let K : Set (ℕ → V) := Set.univ.pi (fun n ↦ (hG.ballFinset o n : Set V))
  have hK : IsCompact K := isCompact_univ_pi fun n ↦ (hG.ballFinset o n).finite_toSet.isCompact
  have hrange : Set.range (fun (ξ : hG.GeodesicRay o) (n : ℕ) ↦ ξ n) =
      {f : ℕ → V | f 0 = o} ∩ ⋂ n : ℕ, {f : ℕ → V | hG.IsChild o (f n) (f (n + 1))} := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun ⟨ξ, hξ⟩ ↦ hξ ▸ ⟨ξ.apply_zero, fun n ↦ ξ.isChild_succ n⟩,
      fun ⟨h0, hc⟩ ↦ ⟨GeodesicRay.ofIsChild hG o f h0 hc, rfl⟩⟩
  have hclosed : IsClosed (Set.range (fun (ξ : hG.GeodesicRay o) (n : ℕ) ↦ ξ n)) := by
    rw [hrange]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter (isClosed_iInter fun n ↦ ?_)
    have hcont : Continuous (fun f : ℕ → V ↦ (f n, f (n + 1))) :=
      (continuous_apply n).prodMk (continuous_apply (n + 1))
    exact (isClosed_discrete {p : V × V | hG.IsChild o p.1 p.2}).preimage hcont
  have hsub : Set.range (fun (ξ : hG.GeodesicRay o) (n : ℕ) ↦ ξ n) ⊆ K := by
    rintro _ ⟨ξ, rfl⟩ n _
    simp
  rw [← isCompact_univ_iff, hemb.isCompact_iff, Set.image_univ]
  exact hK.of_isClosed_subset hclosed hsub

/-- In a locally finite tree, the visual boundary `hG.GeodesicRay o` is second countable. -/
instance GeodesicRay.instSecondCountableTopology [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    SecondCountableTopology (hG.GeodesicRay o) := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  have _ : Countable V := hG.countable_of_locallyFinite
  exact (GeodesicRay.isEmbedding_coe hG o).secondCountableTopology

/-- The Borel measurable structure on `hG.GeodesicRay o`. -/
instance GeodesicRay.instMeasurableSpace (hG : G.IsTree) (o : V) :
    MeasurableSpace (hG.GeodesicRay o) :=
  borel (hG.GeodesicRay o)

/-- The measurable structure on `hG.GeodesicRay o` is the Borel `σ`-algebra. -/
instance GeodesicRay.instBorelSpace (hG : G.IsTree) (o : V) :
    BorelSpace (hG.GeodesicRay o) :=
  ⟨rfl⟩

/-- The boundary sector (cylinder set) associated to a vertex `u`: the set of all geodesic rays
from `o` passing through `u`. -/
@[expose]
def boundarySector (hG : G.IsTree) (o u : V) : Set (hG.GeodesicRay o) :=
  {ξ | ξ (G.vertexLength o u) = u}

theorem boundarySector_def (hG : G.IsTree) (o u : V) :
    hG.boundarySector o u = {ξ | ξ (G.vertexLength o u) = u} :=
  rfl

@[simp, grind =]
theorem mem_boundarySector_iff (hG : G.IsTree) {o u : V} {ξ : hG.GeodesicRay o} :
    ξ ∈ hG.boundarySector o u ↔ ξ (G.vertexLength o u) = u :=
  Iff.rfl

@[simp]
theorem boundarySector_root (hG : G.IsTree) (o : V) : hG.boundarySector o o = Set.univ := by
  ext ξ
  simp

/-- Every boundary sector `hG.boundarySector o u` is clopen in the visual topology. -/
theorem isClopen_boundarySector (hG : G.IsTree) (o u : V) :
    IsClopen (hG.boundarySector o u) := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  have hcont : Continuous (fun ξ : hG.GeodesicRay o ↦ ξ (G.vertexLength o u)) :=
    (continuous_apply (G.vertexLength o u)).comp
      (GeodesicRay.isEmbedding_coe hG o).continuous
  exact (isClopen_discrete ({u} : Set V)).preimage hcont

theorem isOpen_boundarySector (hG : G.IsTree) (o u : V) : IsOpen (hG.boundarySector o u) :=
  (hG.isClopen_boundarySector o u).isOpen

theorem isClosed_boundarySector (hG : G.IsTree) (o u : V) : IsClosed (hG.boundarySector o u) :=
  (hG.isClopen_boundarySector o u).isClosed

theorem measurableSet_boundarySector (hG : G.IsTree) (o u : V) :
    MeasurableSet (hG.boundarySector o u) :=
  (hG.isOpen_boundarySector o u).measurableSet

/-- Boundary sectors are antitonic with respect to the ancestor partial order. -/
theorem boundarySector_subset_of_isAncestor (hG : G.IsTree) {o u v : V}
    (huv : hG.IsAncestor o u v) : hG.boundarySector o v ⊆ hG.boundarySector o u := fun ξ hξ ↦
  (ξ.eq_of_isAncestor_apply ((hG.mem_boundarySector_iff.mp hξ).symm ▸ huv)).symm

/-- Boundary sectors of incomparable vertices are disjoint. -/
theorem disjoint_boundarySector_of_not_isAncestor (hG : G.IsTree) {o u v : V}
    (huv : ¬hG.IsAncestor o u v) (hvu : ¬hG.IsAncestor o v u) :
    Disjoint (hG.boundarySector o u) (hG.boundarySector o v) := by
  rw [Set.disjoint_left]
  intro ξ hu hv
  rw [mem_boundarySector_iff] at hu hv
  rcases le_total (G.vertexLength o u) (G.vertexLength o v) with hle | hle
  · exact huv (hu ▸ hv ▸ ξ.isAncestor_apply_of_le hle)
  · exact hvu (hu ▸ hv ▸ ξ.isAncestor_apply_of_le hle)

/-- A boundary sector splits as the union of the boundary sectors of its children. -/
theorem boundarySector_eq_biUnion_children (hG : G.IsTree) (o u : V) :
    hG.boundarySector o u = ⋃ c ∈ hG.children o u, hG.boundarySector o c := by
  ext ξ
  simp only [mem_boundarySector_iff, Set.mem_iUnion, mem_children_iff]
  constructor
  · intro hξ
    refine ⟨ξ (G.vertexLength o u + 1), ?_, by simp⟩
    have hc := ξ.isChild_succ (G.vertexLength o u)
    rwa [hξ] at hc
  · rintro ⟨c, hc, hξc⟩
    exact hG.boundarySector_subset_of_isAncestor hc.isAncestor hξc

/-- Distinct children of `u` have pairwise disjoint boundary sectors. -/
theorem pairwiseDisjoint_boundarySector_children (hG : G.IsTree) (o u : V) :
    (hG.children o u).PairwiseDisjoint (hG.boundarySector o) := by
  intro c₁ hc₁ c₂ hc₂ hne
  refine hG.disjoint_boundarySector_of_not_isAncestor ?_ ?_ <;> intro hanc
  · have hlt := hG.vertexLength_lt_of_isAncestor_ne hanc hne
    rw [hc₁.vertexLength_eq, hc₂.vertexLength_eq] at hlt
    omega
  · have hlt := hG.vertexLength_lt_of_isAncestor_ne hanc hne.symm
    rw [hc₁.vertexLength_eq, hc₂.vertexLength_eq] at hlt
    omega

private theorem uniquePath_isChild_getVert (hG : G.IsTree) (o u : V) :
    ∀ k < (hG.uniquePath o u).length,
      hG.IsChild o ((hG.uniquePath o u).getVert k) ((hG.uniquePath o u).getVert (k + 1)) := by
  intro k hk
  induction k with
  | zero =>
    rw [Walk.getVert_zero]
    exact ⟨by simpa using (hG.uniquePath o u).adj_getVert_succ hk, hG.isAncestor_root o _⟩
  | succ k ih =>
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp
        ((hG.uniquePath o u).adj_getVert_succ hk) with hc | hup
    · exact hc
    · exfalso
      have heq := hup.unique_parent (ih (by omega))
      have hinj := (hG.uniquePath_isPath o u).getVert_injOn
        (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) heq
      omega

/-- In a nontrivial tree without terminal vertices, every boundary sector is nonempty. -/
theorem boundarySector_nonempty_of_hasNoTerminalVertices [Nontrivial V] (hG : G.IsTree)
    (o : V) (hnt : G.HasNoTerminalVertices) (u : V) : (hG.boundarySector o u).Nonempty := by
  have hchild := hG.children_nonempty_of_hasNoTerminalVertices o hnt
  let step : V → V := fun w ↦ Classical.choose (hchild w)
  have hstep : ∀ w, hG.IsChild o w (step w) := fun w ↦ Classical.choose_spec (hchild w)
  let p := hG.uniquePath o u
  let f : ℕ → V := fun k ↦ if k ≤ p.length then p.getVert k else step^[k - p.length] u
  have hfc : ∀ n, hG.IsChild o (f n) (f (n + 1)) := fun n ↦ by
    by_cases hlt : n < p.length
    · have h1 : n ≤ p.length := le_of_lt hlt
      have h2 : n + 1 ≤ p.length := hlt
      simp only [f, h1, h2, ↓reduceIte]
      exact hG.uniquePath_isChild_getVert o u n hlt
    · by_cases heq : n = p.length
      · subst heq
        have h2 : ¬(p.length + 1 ≤ p.length) := by omega
        simp only [f, le_rfl, ↓reduceIte, h2, Nat.add_sub_cancel_left]
        simpa [p] using hstep u
      · have h1 : ¬(n ≤ p.length) := by omega
        have h2 : ¬(n + 1 ≤ p.length) := by omega
        simp only [f, h1, h2, ↓reduceIte]
        have hsub : n + 1 - p.length = (n - p.length) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply']
        exact hstep _
  refine ⟨GeodesicRay.ofIsChild hG o f (by simp [f, p]) hfc, ?_⟩
  rw [mem_boundarySector_iff, GeodesicRay.ofIsChild_apply, vertexLength_def,
    ← hG.uniquePath_length_eq_dist o u]
  simp [f, p]

/-- The boundary sectors form a `π`-system on `hG.GeodesicRay o`. -/
theorem isPiSystem_boundarySector (hG : G.IsTree) (o : V) :
    IsPiSystem (Set.range (hG.boundarySector o)) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ ⟨ξ, hξu, hξv⟩
  rw [mem_boundarySector_iff] at hξu hξv
  rcases le_total (G.vertexLength o u) (G.vertexLength o v) with hle | hle
  · have huv : hG.IsAncestor o u v := hξu ▸ hξv ▸ ξ.isAncestor_apply_of_le hle
    exact ⟨v, (Set.inter_eq_right.mpr (hG.boundarySector_subset_of_isAncestor huv)).symm⟩
  · have hvu : hG.IsAncestor o v u := hξu ▸ hξv ▸ ξ.isAncestor_apply_of_le hle
    exact ⟨u, (Set.inter_eq_left.mpr (hG.boundarySector_subset_of_isAncestor hvu)).symm⟩

/-- Every open neighborhood of `ξ` in `hG.GeodesicRay o` contains a boundary sector around `ξ`. -/
theorem exists_boundarySector_subset_of_isOpen (hG : G.IsTree) (o : V)
    {U : Set (hG.GeodesicRay o)} (hU : IsOpen U) {ξ : hG.GeodesicRay o} (hξ : ξ ∈ U) :
    ∃ n : ℕ, hG.boundarySector o (ξ n) ⊆ U := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  obtain ⟨W, hW_open, rfl⟩ := (GeodesicRay.isEmbedding_coe hG o).isInducing.isOpen_iff.mp hU
  rw [isOpen_pi_iff] at hW_open
  obtain ⟨I, u, hu_open, hI⟩ := hW_open (fun n ↦ ξ n) hξ
  refine ⟨I.sup id, fun η hη ↦ hI fun i hi ↦ ?_⟩
  rw [mem_boundarySector_iff, ξ.vertexLength_apply] at hη
  have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
  change η i ∈ u i
  rw [η.eq_of_apply_eq ξ hle hη]
  exact (hu_open i hi).2

/-- The boundary sectors form a topological basis for `hG.GeodesicRay o`. -/
theorem isTopologicalBasis_boundarySector (hG : G.IsTree) (o : V) :
    TopologicalSpace.IsTopologicalBasis (Set.range (hG.boundarySector o)) :=
  TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨u, rfl⟩; exact hG.isOpen_boundarySector o u)
    fun ξ _ hξ hU ↦ by
      obtain ⟨n, hn⟩ := hG.exists_boundarySector_subset_of_isOpen o hU hξ
      exact ⟨hG.boundarySector o (ξ n), ⟨ξ n, rfl⟩, by simp, hn⟩

/-- In a locally finite tree, the Borel `σ`-algebra on `hG.GeodesicRay o` is generated by the
boundary sectors. -/
theorem borel_eq_generateFrom_boundarySector [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    (inferInstance : MeasurableSpace (hG.GeodesicRay o)) =
      MeasurableSpace.generateFrom (Set.range (hG.boundarySector o)) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    have _ : Countable V := hG.countable_of_locallyFinite
    have hU_eq : U = ⋃ u ∈ {u : V | hG.boundarySector o u ⊆ U}, hG.boundarySector o u := by
      ext ξ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun hξ ↦ let ⟨n, hn⟩ := hG.exists_boundarySector_subset_of_isOpen o hU hξ
        ⟨ξ n, hn, by simp⟩, fun ⟨_, hu, hξ⟩ ↦ hu hξ⟩
    rw [hU_eq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun u _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨u, rfl⟩
  · rintro _ ⟨u, rfl⟩
    exact hG.measurableSet_boundarySector o u

end BoundaryTopology

end SimpleGraph.IsTree

namespace MeasureTheory

section BoundaryMeasureExt

variable {V : Type*} {G : SimpleGraph V}

/-- Two finite Borel measures on the visual boundary of a locally finite tree that agree on all
boundary sectors are equal. -/
theorem Measure.ext_of_boundarySector [G.LocallyFinite] {hG : G.IsTree} {o : V}
    {μ ν : Measure (hG.GeodesicRay o)} [IsFiniteMeasure μ]
    (h : ∀ u : V, μ (hG.boundarySector o u) = ν (hG.boundarySector o u)) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range (hG.boundarySector o))
    (fun _ : ℕ ↦ Set.univ) (hG.borel_eq_generateFrom_boundarySector o)
    (hG.isPiSystem_boundarySector o) (Set.iUnion_const _) (fun _ ↦ ⟨o, hG.boundarySector_root o⟩)
    (fun _ ↦ measure_ne_top μ Set.univ) ?_
  rintro _ ⟨u, rfl⟩
  exact h u

/-- Two vector measures on the visual boundary of a locally finite tree (into a Hausdorff
topological abelian group) that agree on all boundary sectors are equal. -/
theorem VectorMeasure.ext_of_boundarySector [G.LocallyFinite] {hG : G.IsTree} {o : V}
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    {μ ν : VectorMeasure (hG.GeodesicRay o) M}
    (h : ∀ u : V, μ (hG.boundarySector o u) = ν (hG.boundarySector o u)) : μ = ν := by
  refine VectorMeasure.ext_of_generateFrom (Set.range (hG.boundarySector o)) ?_
    (hG.borel_eq_generateFrom_boundarySector o) (hG.isPiSystem_boundarySector o) ?_
  · rintro _ ⟨u, rfl⟩
    exact h u
  · simpa only [hG.boundarySector_root o] using h o

end BoundaryMeasureExt

end MeasureTheory

namespace SimpleGraph.IsTree

/-! ### Confluent Vertex and Horospherical Index -/

section HorosphericalIndex

variable {V : Type*} {G : SimpleGraph V}

/-- The confluence depth of `x` and `ξ` relative to root `o`: the largest `k ≤ G.vertexLength o x`
such that `ξ k` is an ancestor of `x`. -/
@[expose]
noncomputable def confluenceDepth (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) : ℕ := by
  classical
  exact Nat.findGreatest (fun k ↦ hG.IsAncestor o (ξ k) x) (G.vertexLength o x)

/-- The confluent vertex `x ∧ ξ` where the geodesic from `o` to `x` diverges from the ray `ξ`. -/
@[expose]
noncomputable def confluenceVertex (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) : V :=
  ξ (hG.confluenceDepth o x ξ)

/-- The horospherical (Busemann) index of `x` relative to root `o` and boundary point `ξ`:
`2 * confluenceDepth hG o x ξ - G.vertexLength o x`. -/
@[expose]
noncomputable def horIndex (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) : ℤ :=
  2 * (hG.confluenceDepth o x ξ : ℤ) - (G.vertexLength o x : ℤ)

theorem confluenceDepth_le_vertexLength (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) :
    hG.confluenceDepth o x ξ ≤ G.vertexLength o x := by
  classical
  exact Nat.findGreatest_le (G.vertexLength o x)

theorem isAncestor_confluenceDepth (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) :
    hG.IsAncestor o (ξ (hG.confluenceDepth o x ξ)) x := by
  classical
  have h0 : hG.IsAncestor o (ξ 0) x := by
    rw [ξ.apply_zero]
    exact hG.isAncestor_root o x
  exact Nat.findGreatest_spec (P := fun k ↦ hG.IsAncestor o (ξ k) x) (Nat.zero_le _) h0

theorem le_confluenceDepth_iff (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) (k : ℕ) :
    k ≤ hG.confluenceDepth o x ξ ↔ hG.IsAncestor o (ξ k) x := by
  classical
  refine ⟨fun hk ↦ hG.isAncestor_trans (ξ.isAncestor_apply_of_le hk)
      (hG.isAncestor_confluenceDepth o x ξ), fun hanc ↦ ?_⟩
  have hle : k ≤ G.vertexLength o x := by
    simpa only [ξ.vertexLength_apply] using hG.vertexLength_le_of_isAncestor hanc
  exact Nat.le_findGreatest hle hanc

theorem confluenceVertex_def (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) :
    hG.confluenceVertex o x ξ = ξ (hG.confluenceDepth o x ξ) :=
  rfl

theorem horIndex_def (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) :
    hG.horIndex o x ξ = 2 * (hG.confluenceDepth o x ξ : ℤ) - (G.vertexLength o x : ℤ) :=
  rfl

/-- Distance formula for the horospherical index via the confluent vertex `x ∧ ξ`:
`horIndex hG o x ξ = vertexLength o (x ∧ ξ) - dist x (x ∧ ξ)`. -/
theorem horIndex_eq_sub_dist (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) :
    hG.horIndex o x ξ =
      (G.vertexLength o (hG.confluenceVertex o x ξ) : ℤ) -
        (G.dist x (hG.confluenceVertex o x ξ) : ℤ) := by
  have hadd := hG.isAncestor_iff_dist_add_dist_eq.mp (hG.isAncestor_confluenceDepth o x ξ)
  have hlen : G.dist o (hG.confluenceVertex o x ξ) = hG.confluenceDepth o x ξ := by
    rw [← vertexLength_def]
    exact ξ.vertexLength_apply _
  rw [← confluenceVertex_def] at hadd
  rw [G.dist_comm (u := hG.confluenceVertex o x ξ) (v := x)] at hadd
  rw [horIndex_def, vertexLength_def, vertexLength_def, hlen]
  omega

@[simp]
theorem horIndex_root (hG : G.IsTree) (o : V) (ξ : hG.GeodesicRay o) :
    hG.horIndex o o ξ = 0 := by
  have hd : hG.confluenceDepth o o ξ = 0 := Nat.eq_zero_of_le_zero <| by
    simpa only [vertexLength_self] using hG.confluenceDepth_le_vertexLength o o ξ
  simp [horIndex_def, hd]

theorem neg_vertexLength_le_horIndex (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) :
    -(G.vertexLength o x : ℤ) ≤ hG.horIndex o x ξ := by
  rw [horIndex_def]
  omega

theorem horIndex_le_vertexLength (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) :
    hG.horIndex o x ξ ≤ G.vertexLength o x := by
  have hle := hG.confluenceDepth_le_vertexLength o x ξ
  rw [horIndex_def]
  omega

theorem abs_horIndex_le (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) :
    |hG.horIndex o x ξ| ≤ G.vertexLength o x :=
  abs_le.mpr ⟨hG.neg_vertexLength_le_horIndex o x ξ, hG.horIndex_le_vertexLength o x ξ⟩

/-- The horospherical index attains its maximum `G.vertexLength o x` if and only if `ξ` passes
through `x`. -/
theorem horIndex_eq_vertexLength_iff (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) :
    hG.horIndex o x ξ = G.vertexLength o x ↔ ξ ∈ hG.boundarySector o x := by
  have hle := hG.confluenceDepth_le_vertexLength o x ξ
  constructor
  · intro heq
    rw [horIndex_def] at heq
    have hanc := (hG.le_confluenceDepth_iff o x ξ _).mp (by omega : G.vertexLength o x ≤ _)
    by_contra hne
    have hlt := hG.vertexLength_lt_of_isAncestor_ne hanc hne
    rw [ξ.vertexLength_apply] at hlt
    omega
  · intro hmem
    have hanc : hG.IsAncestor o (ξ (G.vertexLength o x)) x := by
      rw [hG.mem_boundarySector_iff.mp hmem]
      exact hG.isAncestor_refl o x
    have hge := (hG.le_confluenceDepth_iff o x ξ _).mpr hanc
    rw [horIndex_def]
    omega

/-- If `ξ` passes through `x`, then `horIndex hG o x ξ = G.vertexLength o x`. -/
theorem horIndex_of_mem_boundarySector (hG : G.IsTree) {o x : V} {ξ : hG.GeodesicRay o}
    (hξ : ξ ∈ hG.boundarySector o x) : hG.horIndex o x ξ = G.vertexLength o x :=
  (hG.horIndex_eq_vertexLength_iff o x ξ).mpr hξ

/-- If `x ≠ o` and `ξ` passes through `x`, then the horospherical index at the parent of `x` is
`G.vertexLength o x - 1`. -/
theorem horIndex_treeParent_of_mem_boundarySector (hG : G.IsTree) {o x : V} (hx : x ≠ o)
    {ξ : hG.GeodesicRay o} (hξ : ξ ∈ hG.boundarySector o x) :
    hG.horIndex o (hG.treeParent o x) ξ = (G.vertexLength o x : ℤ) - 1 := by
  have hpar := hG.boundarySector_subset_of_isAncestor (hG.treeParent_isAncestor hx) hξ
  rw [hG.horIndex_of_mem_boundarySector hpar]
  have hlen := hG.vertexLength_treeParent_add_one hx
  omega

/-- If `x ≠ o` and `ξ` does not pass through `x`, then the horospherical index drops by `1` from
`hG.treeParent o x` to `x`. -/
theorem horIndex_eq_treeParent_sub_one_of_notMem_boundarySector (hG : G.IsTree) {o x : V}
    (hx : x ≠ o) {ξ : hG.GeodesicRay o} (hξ : ξ ∉ hG.boundarySector o x) :
    hG.horIndex o x ξ = hG.horIndex o (hG.treeParent o x) ξ - 1 := by
  have hne_all : ∀ k : ℕ, ξ k ≠ x := fun k hk ↦ hξ <| by
    have hlen : G.vertexLength o x = k := by rw [← hk, ξ.vertexLength_apply]
    rwa [mem_boundarySector_iff, hlen]
  have hd_eq : hG.confluenceDepth o x ξ = hG.confluenceDepth o (hG.treeParent o x) ξ := by
    refine le_antisymm ?_ ?_
    · rw [hG.le_confluenceDepth_iff]
      rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hx).mp
          (hG.isAncestor_confluenceDepth o x ξ) with heq | hanc
      · exact (hne_all _ heq).elim
      · exact hanc
    · rw [hG.le_confluenceDepth_iff]
      exact (hG.isAncestor_iff_eq_or_isAncestor_treeParent hx).mpr
        (Or.inr (hG.isAncestor_confluenceDepth o (hG.treeParent o x) ξ))
  have hlen := hG.vertexLength_treeParent_add_one hx
  rw [horIndex_def, horIndex_def, hd_eq]
  omega

private theorem horIndex_child_step (hG : G.IsTree) {o x c : V} (hc : hG.IsChild o x c)
    (ξ : hG.GeodesicRay o) :
    (ξ ∈ hG.boundarySector o c → hG.horIndex o c ξ = hG.horIndex o x ξ + 1) ∧
    (ξ ∉ hG.boundarySector o c → hG.horIndex o c ξ = hG.horIndex o x ξ - 1) := by
  have hpar := hG.isAncestor_treeParent_of_isChild hc
  refine ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩
  · have h1 := hG.horIndex_of_mem_boundarySector hmem
    have h2 := hG.horIndex_treeParent_of_mem_boundarySector hc.ne_root hmem
    rw [hpar] at h2
    omega
  · have h := hG.horIndex_eq_treeParent_sub_one_of_notMem_boundarySector hc.ne_root hnot
    rwa [hpar] at h

/-- Every vertex `x` has a unique neighbor `y₀` at which the horospherical index toward `ξ`
increases by `1`. -/
theorem existsUnique_adj_horIndex_add_one (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o) :
    ∃! y₀ : V, G.Adj x y₀ ∧ hG.horIndex o y₀ ξ = hG.horIndex o x ξ + 1 := by
  by_cases hmem : ξ ∈ hG.boundarySector o x
  · let y₀ : V := ξ (G.vertexLength o x + 1)
    have hcy₀ : hG.IsChild o x y₀ := by
      have hc := ξ.isChild_succ (G.vertexLength o x)
      rwa [hG.mem_boundarySector_iff.mp hmem] at hc
    have hmem_y₀ : ξ ∈ hG.boundarySector o y₀ := by simp [y₀]
    refine ⟨y₀, ⟨hcy₀.adj, (hG.horIndex_child_step hcy₀ ξ).1 hmem_y₀⟩, fun y ⟨hadj, hinc⟩ ↦ ?_⟩
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hcy | hup
    · by_contra hne
      have hnot := Set.disjoint_right.mp
        (hG.pairwiseDisjoint_boundarySector_children o x hcy hcy₀ hne) hmem_y₀
      have hdec := (hG.horIndex_child_step hcy ξ).2 hnot
      omega
    · have hdec := hG.horIndex_treeParent_of_mem_boundarySector hup.ne_root hmem
      have hx_val := hG.horIndex_of_mem_boundarySector hmem
      rw [hG.isAncestor_treeParent_of_isChild hup] at hdec
      omega
  · have hxne : x ≠ o := by rintro rfl; exact hmem (by simp)
    let y₀ : V := hG.treeParent o x
    have hinc₀ : hG.horIndex o y₀ ξ = hG.horIndex o x ξ + 1 := by
      have hdec := hG.horIndex_eq_treeParent_sub_one_of_notMem_boundarySector hxne hmem
      change hG.horIndex o x ξ = hG.horIndex o y₀ ξ - 1 at hdec
      omega
    refine ⟨y₀, ⟨(hG.adj_treeParent hxne).symm, hinc₀⟩, fun y ⟨hadj, hinc⟩ ↦ ?_⟩
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hcy | hup
    · have hnot : ξ ∉ hG.boundarySector o y := fun hy ↦
        hmem (hG.boundarySector_subset_of_isAncestor hcy.isAncestor hy)
      have hdec := (hG.horIndex_child_step hcy ξ).2 hnot
      omega
    · exact (hG.isAncestor_treeParent_of_isChild hup).symm

/-- Every neighbor `y` of `x` distinct from the unique increasing neighbor `y₀` decreases the
horospherical index toward `ξ` by `1`. -/
theorem horIndex_adj_eq_sub_one_of_ne (hG : G.IsTree) (o x : V) (ξ : hG.GeodesicRay o)
    {y₀ y : V} (hy₀ : G.Adj x y₀) (hinc : hG.horIndex o y₀ ξ = hG.horIndex o x ξ + 1)
    (hy : G.Adj x y) (hne : y ≠ y₀) : hG.horIndex o y ξ = hG.horIndex o x ξ - 1 := by
  obtain ⟨z, _, huniq⟩ := hG.existsUnique_adj_horIndex_add_one o x ξ
  have hy₀_eq : y₀ = z := huniq y₀ ⟨hy₀, hinc⟩
  rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hy with hcy | hup
  · refine (hG.horIndex_child_step hcy ξ).2 fun hmem ↦ hne ?_
    exact (huniq y ⟨hy, (hG.horIndex_child_step hcy ξ).1 hmem⟩).trans hy₀_eq.symm
  · have hy_par : hG.treeParent o x = y := hG.isAncestor_treeParent_of_isChild hup
    by_cases hmem : ξ ∈ hG.boundarySector o x
    · have h1 := hG.horIndex_of_mem_boundarySector hmem
      have h2 := hG.horIndex_treeParent_of_mem_boundarySector hup.ne_root hmem
      rw [hy_par] at h2
      omega
    · have hdec := hG.horIndex_eq_treeParent_sub_one_of_notMem_boundarySector hup.ne_root hmem
      rw [hy_par] at hdec
      exact (hne ((huniq y ⟨hy, by omega⟩).trans hy₀_eq.symm)).elim

/-- The horospherical index `horIndex hG o x ξ` depends only on the initial segment of `ξ` up to
depth `G.vertexLength o x`. -/
theorem horIndex_eq_of_eq_on_le (hG : G.IsTree) (o x : V) {ξ₁ ξ₂ : hG.GeodesicRay o}
    (h : ∀ k ≤ G.vertexLength o x, ξ₁ k = ξ₂ k) :
    hG.horIndex o x ξ₁ = hG.horIndex o x ξ₂ := by
  have hd : hG.confluenceDepth o x ξ₁ = hG.confluenceDepth o x ξ₂ := by
    refine le_antisymm ?_ ?_
    · rw [hG.le_confluenceDepth_iff, ← h _ (hG.confluenceDepth_le_vertexLength o x ξ₁)]
      exact hG.isAncestor_confluenceDepth o x ξ₁
    · rw [hG.le_confluenceDepth_iff, h _ (hG.confluenceDepth_le_vertexLength o x ξ₂)]
      exact hG.isAncestor_confluenceDepth o x ξ₂
  rw [horIndex_def, horIndex_def, hd]

/-- The horospherical index `ξ ↦ horIndex hG o x ξ` is locally constant and hence continuous
into `ℤ` (with its standard discrete topology). -/
theorem continuous_horIndex (hG : G.IsTree) (o x : V) :
    Continuous (fun ξ : hG.GeodesicRay o ↦ hG.horIndex o x ξ) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  have hev : (fun η : hG.GeodesicRay o ↦ hG.horIndex o x η) =ᶠ[nhds ξ]
      fun _ ↦ hG.horIndex o x ξ := by
    refine Filter.mem_of_superset
      ((hG.isOpen_boundarySector o (ξ (G.vertexLength o x))).mem_nhds (by simp)) fun η hη ↦ ?_
    rw [mem_boundarySector_iff, ξ.vertexLength_apply] at hη
    exact hG.horIndex_eq_of_eq_on_le o x fun k hk ↦ η.eq_of_apply_eq ξ hk hη
  exact continuousAt_const.congr hev.symm

/-- The horospherical index `ξ ↦ horIndex hG o x ξ` is Borel measurable. -/
theorem measurable_horIndex (hG : G.IsTree) (o x : V) :
    Measurable (fun ξ : hG.GeodesicRay o ↦ hG.horIndex o x ξ) :=
  (hG.continuous_horIndex o x).measurable

end HorosphericalIndex

/-! ### Homogeneous Trees, Cantor Homeomorphism, and Uniform Boundary Measure -/

section HomogeneousTrees

variable {V : Type*} {G : SimpleGraph V}

/-- The sphere of radius `n` around root `o` in a locally finite tree. -/
noncomputable def sphereFinset [G.LocallyFinite] (hG : G.IsTree) (o : V) (n : ℕ) : Finset V := by
  classical
  exact (hG.ballFinset o n).filter (fun x ↦ G.vertexLength o x = n)

theorem sphereFinset_def [G.LocallyFinite] (hG : G.IsTree) (o : V) (n : ℕ)
    [DecidablePred (fun x ↦ G.vertexLength o x = n)] :
    hG.sphereFinset o n = (hG.ballFinset o n).filter (fun x ↦ G.vertexLength o x = n) := by
  ext x
  classical
  simp [sphereFinset]

@[simp, grind =]
theorem mem_sphereFinset_iff [G.LocallyFinite] (hG : G.IsTree) {o x : V} {n : ℕ} :
    x ∈ hG.sphereFinset o n ↔ G.vertexLength o x = n := by
  classical
  simp only [sphereFinset, Finset.mem_filter, mem_ballFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h, h⟩⟩

@[simp]
theorem sphereFinset_zero [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    hG.sphereFinset o 0 = {o} := by
  ext x
  simp [hG.vertexLength_eq_zero_iff]

/-- In a `(q + 1)`-regular tree, the root has exactly `q + 1` children. -/
theorem card_childrenFinset_root [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) :
    (hG.childrenFinset o o).card = q + 1 := by
  have heq : hG.childrenFinset o o = G.neighborFinset o := by
    ext v
    simp only [mem_childrenFinset_iff, mem_neighborFinset, isChild_def]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hG.isAncestor_root o v⟩⟩
  rw [heq, card_neighborFinset_eq_degree, hreg o]

/-- In a `(q + 1)`-regular tree, every non-root vertex has exactly `q` children. -/
theorem card_childrenFinset_ne_root [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {u : V} (hu : u ≠ o) :
    (hG.childrenFinset o u).card = q := by
  classical
  have hp_not_mem : hG.treeParent o u ∉ hG.childrenFinset o u := by
    rw [mem_childrenFinset_iff]
    intro hc
    have h1 := hc.vertexLength_eq
    have h2 := hG.vertexLength_treeParent_add_one hu
    omega
  have heq : insert (hG.treeParent o u) (hG.childrenFinset o u) = G.neighborFinset u := by
    ext v
    simp only [Finset.mem_insert, mem_childrenFinset_iff, mem_neighborFinset,
      hG.adj_iff_isChild_or_isChild (o := o), ← hG.treeParent_eq_iff hu]
    tauto
  have hcard : (insert (hG.treeParent o u) (hG.childrenFinset o u)).card = q + 1 := by
    rw [heq, card_neighborFinset_eq_degree, hreg u]
  rw [Finset.card_insert_of_notMem hp_not_mem] at hcard
  omega

/-- Exact sphere cardinality in a `(q + 1)`-regular tree: `1` at radius `0`, and
`(q + 1) * q ^ (n - 1)` for `n ≥ 1`. -/
theorem card_sphereFinset [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (n : ℕ) :
    (hG.sphereFinset o n).card = if n = 0 then 1 else (q + 1) * q ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdisj : Set.PairwiseDisjoint (hG.sphereFinset o n : Set V) (hG.childrenFinset o) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
        hne <| ((mem_childrenFinset_iff hG).mp hv₁).unique_parent
          ((mem_childrenFinset_iff hG).mp hv₂)
    have hsphere : hG.sphereFinset o (n + 1) =
        (hG.sphereFinset o n).disjiUnion (hG.childrenFinset o) hdisj := by
      ext v
      simp only [mem_sphereFinset_iff, Finset.mem_disjiUnion, mem_childrenFinset_iff]
      constructor
      · intro hv
        have hvne : v ≠ o := by rintro rfl; rw [vertexLength_self] at hv; omega
        refine ⟨hG.treeParent o v, ?_, hG.isChild_treeParent hvne⟩
        have hlen := hG.vertexLength_treeParent_add_one hvne
        omega
      · rintro ⟨_, hu, hcu⟩
        rw [hcu.vertexLength_eq, hu]
    rw [hsphere, Finset.card_disjiUnion]
    cases n with
    | zero => simp [hG.card_childrenFinset_root hreg o]
    | succ m =>
      have hsum : ∑ u ∈ hG.sphereFinset o (m + 1), (hG.childrenFinset o u).card =
          ∑ _ ∈ hG.sphereFinset o (m + 1), q :=
        Finset.sum_congr rfl fun u hu ↦
          hG.card_childrenFinset_ne_root hreg o <| by
            rintro rfl
            have h0 := (hG.mem_sphereFinset_iff).mp hu
            rw [vertexLength_self] at h0
            omega
      rw [hsum, Finset.sum_const, smul_eq_mul, ih]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring

private noncomputable def rootChildEquiv [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) : Fin (q + 1) ≃ hG.childrenFinset o o :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hG.card_childrenFinset_root hreg o])).symm

private noncomputable def nonrootChildEquiv [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (u : {v : V // v ≠ o}) :
    Fin q ≃ hG.childrenFinset o u.val :=
  (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe, hG.card_childrenFinset_ne_root hreg o u.property])).symm

private noncomputable def stepNonroot [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (u : {v : V // v ≠ o}) (i : Fin q) :
    {v : V // v ≠ o} :=
  ⟨(hG.nonrootChildEquiv hreg o u i).val,
    ((hG.mem_childrenFinset_iff).mp (hG.nonrootChildEquiv hreg o u i).property).ne_root⟩

private noncomputable def rootNonroot [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (a : Fin (q + 1)) : {v : V // v ≠ o} :=
  ⟨(hG.rootChildEquiv hreg o a).val,
    ((hG.mem_childrenFinset_iff).mp (hG.rootChildEquiv hreg o a).property).ne_root⟩

private noncomputable def decodeNonroot [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (a : Fin (q + 1)) (f : ℕ → Fin q) :
    ℕ → {v : V // v ≠ o}
  | 0 => hG.rootNonroot hreg o a
  | k + 1 => hG.stepNonroot hreg o (hG.decodeNonroot hreg o a f k) (f k)

private noncomputable def decodeSeq [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (a : Fin (q + 1)) (f : ℕ → Fin q) : ℕ → V
  | 0 => o
  | k + 1 => (hG.decodeNonroot hreg o a f k).val

private noncomputable def decodeRay [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (p : Fin (q + 1) × (ℕ → Fin q)) :
    hG.GeodesicRay o :=
  GeodesicRay.ofIsChild hG o (hG.decodeSeq hreg o p.1 p.2) rfl fun n ↦ by
    cases n with
    | zero => exact (hG.mem_childrenFinset_iff).mp (hG.rootChildEquiv hreg o p.1).property
    | succ k =>
      exact (hG.mem_childrenFinset_iff).mp
        (hG.nonrootChildEquiv hreg o (hG.decodeNonroot hreg o p.1 p.2 k) (p.2 k)).property

private noncomputable def encodeRay [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (ξ : hG.GeodesicRay o) :
    Fin (q + 1) × (ℕ → Fin q) :=
  ((hG.rootChildEquiv hreg o).symm
      ⟨ξ 1, (hG.mem_childrenFinset_iff).mpr (by simpa using ξ.isChild_succ 0)⟩,
    fun k ↦
      (hG.nonrootChildEquiv hreg o ⟨ξ (k + 1), (ξ.isChild_succ k).ne_root⟩).symm
        ⟨ξ (k + 2), (hG.mem_childrenFinset_iff).mpr (ξ.isChild_succ (k + 1))⟩)

private theorem decodeRay_encodeRay [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (ξ : hG.GeodesicRay o) :
    hG.decodeRay hreg o (hG.encodeRay hreg o ξ) = ξ := by
  have hnr : ∀ k : ℕ,
      hG.decodeNonroot hreg o (hG.encodeRay hreg o ξ).1 (hG.encodeRay hreg o ξ).2 k =
        ⟨ξ (k + 1), (ξ.isChild_succ k).ne_root⟩ := fun k ↦ by
    induction k with
    | zero =>
      apply Subtype.ext
      dsimp only [decodeNonroot, rootNonroot, encodeRay]
      exact congrArg Subtype.val ((hG.rootChildEquiv hreg o).apply_symm_apply _)
    | succ k ih =>
      apply Subtype.ext
      dsimp only [decodeNonroot, stepNonroot]
      rw [ih]
      exact congrArg Subtype.val
        ((hG.nonrootChildEquiv hreg o ⟨ξ (k + 1), (ξ.isChild_succ k).ne_root⟩).apply_symm_apply _)
  ext n
  cases n with
  | zero => exact ξ.apply_zero.symm
  | succ k => exact congrArg Subtype.val (hnr k)

private theorem encodeRay_decodeRay [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (p : Fin (q + 1) × (ℕ → Fin q)) :
    hG.encodeRay hreg o (hG.decodeRay hreg o p) = p := by
  rcases p with ⟨a, f⟩
  refine Prod.ext ?_ (funext fun k ↦ ?_)
  · exact (hG.rootChildEquiv hreg o).symm_apply_apply a
  · exact (hG.nonrootChildEquiv hreg o (hG.decodeNonroot hreg o a f k)).symm_apply_apply (f k)

private theorem decodeNonroot_eq_of_eq_lt [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {a : Fin (q + 1)} {f₁ f₂ : ℕ → Fin q} {m : ℕ}
    (hf : ∀ i < m, f₁ i = f₂ i) :
    ∀ k ≤ m, hG.decodeNonroot hreg o a f₁ k = hG.decodeNonroot hreg o a f₂ k := fun k hk ↦ by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [decodeNonroot]
    rw [ih (by omega), hf k (by omega)]

private theorem continuous_decodeRay [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) :
    Continuous (hG.decodeRay hreg o) := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  rw [(GeodesicRay.isEmbedding_coe hG o).continuous_iff]
  refine continuous_pi fun n ↦ ?_
  cases n with
  | zero => exact continuous_const
  | succ k =>
    rw [continuous_iff_continuousAt]
    rintro ⟨a₀, f₀⟩
    let U : Set (Fin (q + 1) × (ℕ → Fin q)) :=
      ({a₀} : Set (Fin (q + 1))) ×ˢ Set.pi (Finset.range k : Set ℕ) (fun i ↦ {f₀ i})
    have hU_open : IsOpen U :=
      (isOpen_discrete _).prod
        (isOpen_set_pi (Finset.range k).finite_toSet fun _ _ ↦ isOpen_discrete _)
    have hU_mem : (a₀, f₀) ∈ U := ⟨rfl, fun _ _ ↦ rfl⟩
    have hev : (fun p : Fin (q + 1) × (ℕ → Fin q) ↦ (hG.decodeRay hreg o p) (k + 1))
        =ᶠ[nhds (a₀, f₀)] fun _ ↦ (hG.decodeRay hreg o (a₀, f₀)) (k + 1) := by
      refine Filter.mem_of_superset (hU_open.mem_nhds hU_mem) ?_
      rintro ⟨a, f⟩ ⟨rfl, hf⟩
      have hf' : ∀ i < k, f i = f₀ i :=
        fun i hi ↦ hf i (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
      exact congrArg Subtype.val (hG.decodeNonroot_eq_of_eq_lt hreg o hf' k le_rfl)
    exact continuousAt_const.congr hev.symm

/-- Explicit Cantor-product homeomorphism `Fin (q + 1) × (ℕ → Fin q) ≃ₜ hG.GeodesicRay o` for a
`(q + 1)`-regular tree. -/
noncomputable def cantorHomeomorph [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) :
    (Fin (q + 1) × (ℕ → Fin q)) ≃ₜ hG.GeodesicRay o :=
  (hG.continuous_decodeRay hreg o).homeoOfEquivCompactToT2
    (f :=
      { toFun := hG.decodeRay hreg o
        invFun := hG.encodeRay hreg o
        left_inv := hG.encodeRay_decodeRay hreg o
        right_inv := hG.decodeRay_encodeRay hreg o })

/-- The visual boundary of a `(q + 1)`-regular tree is homeomorphic to the Cantor product
`Fin (q + 1) × (ℕ → Fin q)`. -/
theorem nonempty_homeomorph_cantor [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) :
    Nonempty (hG.GeodesicRay o ≃ₜ Fin (q + 1) × (ℕ → Fin q)) :=
  ⟨(hG.cantorHomeomorph hreg o).symm⟩

/-- For `2 ≤ q`, the visual boundary of a `(q + 1)`-regular tree is uncountable, witnessed by an
explicit injection `(ℕ → Bool) ↪ hG.GeodesicRay o`. -/
theorem not_countable_geodesicRay [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 2 ≤ q) (o : V) :
    ¬Countable (hG.GeodesicRay o) := by
  let embBool : (ℕ → Bool) ↪ hG.GeodesicRay o :=
    ⟨fun b ↦ hG.cantorHomeomorph hreg o
        (⟨0, by omega⟩, fun n ↦ if b n then ⟨1, by omega⟩ else ⟨0, by omega⟩), by
      intro b₁ b₂ h
      have hf := congrArg Prod.snd ((hG.cantorHomeomorph hreg o).injective h)
      funext n
      have hfn := congrFun hf n
      cases hb₁ : b₁ n <;> cases hb₂ : b₂ n <;> simp_all⟩
  intro hcount
  have _ : Countable (ℕ → Bool) := Function.Injective.countable embBool.injective
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hg (fun n ↦ !(g n n))
  have hkk := congrFun hk k
  cases hval : g k k <;> simp_all

private noncomputable def uniformFinPMF (n : ℕ) (hn : 1 ≤ n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ : Fin n ↦ (n : ENNReal)⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n)]

private theorem uniformFinPMF_toMeasure_singleton (n : ℕ) (hn : 1 ≤ n) (a : Fin n) :
    (uniformFinPMF n hn).toMeasure {a} = (n : ENNReal)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), uniformFinPMF,
    PMF.ofFintype_apply]

/-- The uniform probability measure on the visual boundary `hG.GeodesicRay o` of a `(q + 1)`-regular
tree (`1 ≤ q`), constructed as the pushforward of the uniform product measure on
`Fin (q + 1) × (ℕ → Fin q)` along `cantorHomeomorph`. -/
noncomputable def boundaryUniformMeasure [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 1 ≤ q) (o : V) :
    Measure (hG.GeodesicRay o) :=
  ((uniformFinPMF (q + 1) (by omega)).toMeasure.prod
      (Measure.infinitePi (fun _ : ℕ ↦ (uniformFinPMF q hq).toMeasure))).map
    (hG.cantorHomeomorph hreg o)

/-- The uniform boundary measure `boundaryUniformMeasure` is a probability measure. -/
instance instIsProbabilityMeasureBoundaryUniformMeasure [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (hq : 1 ≤ q) (o : V) :
    IsProbabilityMeasure (hG.boundaryUniformMeasure hreg hq o) := by
  refine ⟨?_⟩
  rw [boundaryUniformMeasure,
    Measure.map_apply (hG.cantorHomeomorph hreg o).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private theorem hasNoTerminalVertices_of_regular [G.LocallyFinite] {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 1 ≤ q) : G.HasNoTerminalVertices := by
  intro v ⟨u, _, huniq⟩
  have hsub : G.neighborFinset v ⊆ {u} := fun w hw ↦
    Finset.mem_singleton.mpr (huniq w ((mem_neighborFinset G v w).mp hw))
  have hcard : G.degree v ≤ 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (by simp)
  rw [hreg v] at hcard
  omega

private theorem nontrivial_of_regular [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) : Nontrivial V := by
  obtain ⟨o⟩ := hG.connected.nonempty
  have hpos : 0 < (G.neighborFinset o).card := by
    rw [G.card_neighborFinset_eq_degree, hreg o]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨o, u, ((mem_neighborFinset G o u).mp hu).ne⟩⟩

/-- The uniform boundary measure assigns mass `(sphereFinset o (vertexLength o u)).card⁻¹` to
every boundary sector `hG.boundarySector o u`. -/
theorem boundaryUniformMeasure_boundarySector [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 1 ≤ q) (o u : V) :
    hG.boundaryUniformMeasure hreg hq o (hG.boundarySector o u) =
      ((hG.sphereFinset o (G.vertexLength o u)).card : ENNReal)⁻¹ := by
  cases hlen : G.vertexLength o u with
  | zero =>
    have hu : u = o := (hG.vertexLength_eq_zero_iff).mp hlen
    subst hu
    simp [measure_univ]
  | succ m =>
    have _ : Nontrivial V := hG.nontrivial_of_regular hreg
    obtain ⟨ξ₀, hξ₀⟩ := hG.boundarySector_nonempty_of_hasNoTerminalVertices o
      (hasNoTerminalVertices_of_regular hreg hq) u
    let p₀ := (hG.cantorHomeomorph hreg o).symm ξ₀
    have hp₀ : hG.cantorHomeomorph hreg o p₀ = ξ₀ :=
      (hG.cantorHomeomorph hreg o).apply_symm_apply ξ₀
    have hpre : (hG.cantorHomeomorph hreg o) ⁻¹' (hG.boundarySector o u) =
        ({p₀.1} : Set (Fin (q + 1))) ×ˢ Set.pi (Finset.range m : Set ℕ) (fun i ↦ {p₀.2 i}) := by
      ext ⟨a, f⟩
      simp only [Set.mem_preimage, mem_boundarySector_iff, hlen, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro hstep
        have heq_m1 : (hG.cantorHomeomorph hreg o (a, f)) (m + 1) = ξ₀ (m + 1) := by
          rw [hstep, ← hlen]
          exact (hG.mem_boundarySector_iff.mp hξ₀).symm
        have hseg : ∀ k ≤ m + 1,
            (hG.decodeRay hreg o (a, f)) k = (hG.decodeRay hreg o p₀) k := fun k hk ↦ by
          change (hG.cantorHomeomorph hreg o (a, f)) k = (hG.cantorHomeomorph hreg o p₀) k
          rw [hp₀]
          exact (hG.cantorHomeomorph hreg o (a, f)).eq_of_apply_eq ξ₀ hk heq_m1
        have ha : a = p₀.1 :=
          (hG.rootChildEquiv hreg o).injective (Subtype.ext (hseg 1 (by omega)))
        refine ⟨ha, fun i hi ↦ ?_⟩
        have hnr_eq : hG.decodeNonroot hreg o a f i = hG.decodeNonroot hreg o p₀.1 p₀.2 i :=
          Subtype.ext (hseg (i + 1) (by omega))
        have hstep2 : (hG.stepNonroot hreg o (hG.decodeNonroot hreg o a f i) (f i)).val =
            (hG.stepNonroot hreg o (hG.decodeNonroot hreg o p₀.1 p₀.2 i) (p₀.2 i)).val :=
          hseg (i + 2) (by omega)
        rw [hnr_eq] at hstep2
        exact (hG.nonrootChildEquiv hreg o _).injective (Subtype.ext hstep2)
      · rintro ⟨rfl, hf⟩
        have hstep : (hG.cantorHomeomorph hreg o (p₀.1, f)) (m + 1) =
            (hG.cantorHomeomorph hreg o p₀) (m + 1) :=
          congrArg Subtype.val (hG.decodeNonroot_eq_of_eq_lt hreg o hf m le_rfl)
        rw [hstep, hp₀, ← hlen]
        exact hG.mem_boundarySector_iff.mp hξ₀
    rw [boundaryUniformMeasure,
      Measure.map_apply (hG.cantorHomeomorph hreg o).continuous.measurable
        (hG.measurableSet_boundarySector o u),
      hpre, Measure.prod_prod, uniformFinPMF_toMeasure_singleton,
      Measure.infinitePi_pi _ (fun i _ ↦ measurableSet_singleton (p₀.2 i))]
    simp only [uniformFinPMF_toMeasure_singleton, Finset.prod_const, Finset.card_range]
    rw [hG.card_sphereFinset hreg o (m + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    have hq1_ne0 : ((q : ENNReal) + 1) ≠ 0 := by simp
    have hq1_ne_top : ((q : ENNReal) + 1) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top q, ENNReal.one_ne_top⟩
    rw [ENNReal.mul_inv (Or.inl hq1_ne0) (Or.inl hq1_ne_top), ENNReal.inv_pow]

/-- Uniqueness of the uniform boundary measure: any Borel measure on `hG.GeodesicRay o` assigning
mass `(sphereFinset o (vertexLength o u)).card⁻¹` to every boundary sector equals
`boundaryUniformMeasure`. -/
theorem boundaryUniformMeasure_unique [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 1 ≤ q) (o : V) {μ : Measure (hG.GeodesicRay o)}
    (hμ : ∀ u : V, μ (hG.boundarySector o u) =
      ((hG.sphereFinset o (G.vertexLength o u)).card : ENNReal)⁻¹) :
    μ = hG.boundaryUniformMeasure hreg hq o := by
  have _ : IsFiniteMeasure μ := ⟨by rw [← hG.boundarySector_root o, hμ o]; simp⟩
  exact Measure.ext_of_boundarySector fun u ↦ by
    rw [hμ u, hG.boundaryUniformMeasure_boundarySector hreg hq o u]

/-- For `1 ≤ p < ∞`, the complex `L^p` space of the uniform boundary probability measure on a
`(q + 1)`-regular tree (`1 ≤ q`) is separable. -/
theorem separableSpace_Lp_boundaryUniformMeasure [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 1 ≤ q) (o : V) (p : ENNReal) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace
      (MeasureTheory.Lp ℂ p (hG.boundaryUniformMeasure hreg hq o)) := by
  have _ : Fact (p ≠ ⊤) := ⟨hp⟩
  infer_instance

end HomogeneousTrees

end SimpleGraph.IsTree

end

@[expose] public section

namespace SimpleGraph

/-! ### Concrete Witnesses on `SimpleGraph.hasse ℤ` -/

section ConcreteWitnesses

/-- The bi-infinite integer line `SimpleGraph.hasse ℤ` is `2`-regular. -/
theorem isRegularOfDegree_hasse_int : (hasse ℤ).IsRegularOfDegree 2 := by
  intro a
  rw [← card_neighborFinset_eq_degree]
  have hfin : (hasse ℤ).neighborFinset a = {a + 1, a - 1} := by
    ext b
    simp only [mem_neighborFinset, hasse_int_adj_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hfin, Finset.card_pair (by omega)]

/-- The positive geodesic ray `0, 1, 2, ...` from `0` in `SimpleGraph.hasse ℤ`. -/
def hasseIntPosGeodesicRay : isTree_hasse_int.GeodesicRay (0 : ℤ) where
  toFun n := (n : ℤ)
  zero_eq := rfl
  adj n := hasse_int_adj_iff.mpr (Or.inl (by omega))
  injective := Nat.cast_injective

/-- The negative geodesic ray `0, -1, -2, ...` from `0` in `SimpleGraph.hasse ℤ`. -/
def hasseIntNegGeodesicRay : isTree_hasse_int.GeodesicRay (0 : ℤ) where
  toFun n := -(n : ℤ)
  zero_eq := by simp
  adj n := hasse_int_adj_iff.mpr (Or.inr (by omega))
  injective _ _ h := Nat.cast_injective (neg_inj.mp h)

@[simp]
theorem hasseIntPosGeodesicRay_apply (n : ℕ) : hasseIntPosGeodesicRay n = (n : ℤ) := rfl

@[simp]
theorem hasseIntNegGeodesicRay_apply (n : ℕ) : hasseIntNegGeodesicRay n = -(n : ℤ) := rfl

/-- The positive and negative rays on `SimpleGraph.hasse ℤ` are distinct, witnessing
`Nontrivial (isTree_hasse_int.GeodesicRay 0)`. -/
theorem hasseIntPosGeodesicRay_ne_hasseIntNegGeodesicRay :
    hasseIntPosGeodesicRay ≠ hasseIntNegGeodesicRay := by
  intro h
  have h1 := congrArg (fun ξ : isTree_hasse_int.GeodesicRay 0 ↦ ξ 1) h
  norm_num at h1

/-- Every geodesic ray from `0` in `SimpleGraph.hasse ℤ` is either `hasseIntPosGeodesicRay` or
`hasseIntNegGeodesicRay`. -/
theorem eq_hasseIntPosGeodesicRay_or_eq_hasseIntNegGeodesicRay
    (ξ : isTree_hasse_int.GeodesicRay (0 : ℤ)) :
    ξ = hasseIntPosGeodesicRay ∨ ξ = hasseIntNegGeodesicRay := by
  have hstep : ∀ n, ξ (n + 1) = ξ n + 1 ∨ ξ (n + 1) = ξ n - 1 := fun n ↦ by
    have := hasse_int_adj_iff.mp (ξ.adj_succ n)
    omega
  have hlin : ∀ s : ℤ, (s = 1 ∨ s = -1) → ξ 1 = s → ∀ n : ℕ, ξ n = s * (n : ℤ) := by
    intro s hs h1 n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp
      | 1 => simpa using h1
      | k + 2 =>
        have hk := ih k (by omega)
        have hk1 := ih (k + 1) (by omega)
        have hst : ξ (k + 2) = ξ (k + 1) + 1 ∨ ξ (k + 2) = ξ (k + 1) - 1 := hstep (k + 1)
        have hne : ξ (k + 2) ≠ ξ k := fun h ↦ by have := ξ.injective h; omega
        rcases hs with rfl | rfl <;> push_cast at hk1 ⊢ <;> omega
  have h01 : ξ 1 = 1 ∨ ξ 1 = -1 := by
    have h0 := hstep 0
    simp only [zero_add, ξ.apply_zero] at h0
    omega
  rcases h01 with h1 | h1
  · exact Or.inl <| IsTree.GeodesicRay.ext (funext fun n ↦ by simpa using hlin 1 (Or.inl rfl) h1 n)
  · exact Or.inr <| IsTree.GeodesicRay.ext
      (funext fun n ↦ by simpa using hlin (-1) (Or.inr rfl) h1 n)

/-- Explicit bijection between the visual boundary of `SimpleGraph.hasse ℤ` at `0` and `Bool`. -/
def hasseIntGeodesicRayEquivBool : isTree_hasse_int.GeodesicRay (0 : ℤ) ≃ Bool where
  toFun ξ := decide (ξ 1 = 1)
  invFun b := if b then hasseIntPosGeodesicRay else hasseIntNegGeodesicRay
  left_inv ξ := by
    rcases eq_hasseIntPosGeodesicRay_or_eq_hasseIntNegGeodesicRay ξ with rfl | rfl <;> simp
  right_inv b := by cases b <;> simp

/-- Exact horospherical index along the positive ray on `SimpleGraph.hasse ℤ`:
`horIndex 0 x = x`. -/
theorem horIndex_hasseIntPosGeodesicRay (x : ℤ) :
    isTree_hasse_int.horIndex 0 x hasseIntPosGeodesicRay = x := by
  have hlen : (hasse ℤ).vertexLength 0 x = x.natAbs := by
    rw [vertexLength_def, dist_hasse_int]; simp
  by_cases hx : 0 ≤ x
  · have hmem : hasseIntPosGeodesicRay ∈ isTree_hasse_int.boundarySector 0 x := by
      rw [IsTree.mem_boundarySector_iff, hlen, hasseIntPosGeodesicRay_apply]; omega
    rw [isTree_hasse_int.horIndex_of_mem_boundarySector hmem, hlen]; omega
  · have hd : isTree_hasse_int.confluenceDepth 0 x hasseIntPosGeodesicRay = 0 := by
      by_contra hne
      have hanc :=
        (isTree_hasse_int.le_confluenceDepth_iff 0 x hasseIntPosGeodesicRay 1).mp (by omega)
      have hadd := isTree_hasse_int.isAncestor_iff_dist_add_dist_eq.mp hanc
      rw [hasseIntPosGeodesicRay_apply, dist_hasse_int, dist_hasse_int, dist_hasse_int] at hadd
      omega
    rw [IsTree.horIndex_def, hd, hlen]; omega

/-- Exact horospherical index along the negative ray on `SimpleGraph.hasse ℤ`:
`horIndex 0 x = -x`. -/
theorem horIndex_hasseIntNegGeodesicRay (x : ℤ) :
    isTree_hasse_int.horIndex 0 x hasseIntNegGeodesicRay = -x := by
  have hlen : (hasse ℤ).vertexLength 0 x = x.natAbs := by
    rw [vertexLength_def, dist_hasse_int]; simp
  by_cases hx : x ≤ 0
  · have hmem : hasseIntNegGeodesicRay ∈ isTree_hasse_int.boundarySector 0 x := by
      rw [IsTree.mem_boundarySector_iff, hlen, hasseIntNegGeodesicRay_apply]; omega
    rw [isTree_hasse_int.horIndex_of_mem_boundarySector hmem, hlen]; omega
  · have hd : isTree_hasse_int.confluenceDepth 0 x hasseIntNegGeodesicRay = 0 := by
      by_contra hne
      have hanc :=
        (isTree_hasse_int.le_confluenceDepth_iff 0 x hasseIntNegGeodesicRay 1).mp (by omega)
      have hadd := isTree_hasse_int.isAncestor_iff_dist_add_dist_eq.mp hanc
      rw [hasseIntNegGeodesicRay_apply, dist_hasse_int, dist_hasse_int, dist_hasse_int] at hadd
      omega
    rw [IsTree.horIndex_def, hd, hlen]; omega

/-- The visual boundary of `SimpleGraph.hasse ℤ` at `0` has cardinality `2`. -/
theorem natCard_geodesicRay_hasse_int :
    Nat.card (isTree_hasse_int.GeodesicRay (0 : ℤ)) = 2 := by
  rw [Nat.card_congr hasseIntGeodesicRayEquivBool, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Concrete uniform measure evaluation on `SimpleGraph.hasse ℤ`: the sector of any nonzero integer
has uniform boundary mass `2⁻¹`. -/
theorem boundaryUniformMeasure_hasse_int_sector {x : ℤ} (hx : x ≠ 0) :
    isTree_hasse_int.boundaryUniformMeasure isRegularOfDegree_hasse_int (le_refl 1) 0
        (isTree_hasse_int.boundarySector 0 x) = 2⁻¹ := by
  rw [isTree_hasse_int.boundaryUniformMeasure_boundarySector,
    isTree_hasse_int.card_sphereFinset isRegularOfDegree_hasse_int 0]
  have hne : (hasse ℤ).vertexLength 0 x ≠ 0 :=
    mt (isTree_hasse_int.vertexLength_eq_zero_iff).mp hx
  simp [hne]

end ConcreteWitnesses

end SimpleGraph
