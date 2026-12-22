module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Covering.Basic
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.On

import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.Geometry.Manifold.LocallyContractible
import TauCeti.Topology.Algebra.Module.LocallyContractible
import TauCeti.Topology.Homeomorph.Pi

/-!
# Locally Simply Connected Spaces and the Local Connectivity Hierarchy

This file develops the theory of locally simply connected topological spaces and their position in
the local connectivity hierarchy between strongly locally contractible spaces and semilocally
simply connected / locally path-connected spaces.

A topological space $X$ is *locally simply connected at $x \in X$* (`LocallySimplyConnectedAt x`) if
the neighbourhood filter $\mathcal{N}_X(x)$ admits a basis consisting of simply connected subsets of
$X$. It is *locally simply connected on $s \subseteq X$* (`LocallySimplyConnectedOn s`) if it is
locally simply connected at every point of $s$, and a *locally simply connected space*
(`TauCeti.LocallySimplyConnectedSpace X`) if it is locally simply connected at every point of $X$.

## Main declarations

* `LocallySimplyConnectedAt`: pointwise local simple connectivity at $x \in X$, defined as a
  filter basis of simply connected neighbourhoods of $x$.
* `locallySimplyConnectedAt_def`, `locallySimplyConnectedAt_iff`,
  `locallySimplyConnectedAt_iff_simplyConnectedSpace`,
  `LocallySimplyConnectedAt.simplyConnected_subset_basis`: characterizations and restricted basis
  API for `LocallySimplyConnectedAt`.
* `LocallySimplyConnectedOn`: subset-restricted local simple connectivity on $s \subseteq X$,
  together with `locallySimplyConnectedOn_def`, `LocallySimplyConnectedOn.at`,
  `LocallySimplyConnectedOn.mono`, `locallySimplyConnectedOn_iff`, `locallySimplyConnectedOn_empty`,
  `locallySimplyConnectedOn_singleton`, `locallySimplyConnectedOn_union`,
  `locallySimplyConnectedOn_iUnion`, `locallySimplyConnectedOn_univ_iff`, and
  `LocallySimplyConnectedOn.of_locallySimplyConnectedSpace`.
* `TauCeti.LocallySimplyConnectedSpace`: global typeclass for locally simply connected spaces, with
  `TauCeti.locallySimplyConnectedSpace_iff`.
* `LocallySimplyConnectedAt.of_hasBasis`, `TauCeti.LocallySimplyConnectedSpace.of_bases`,
  `TopologicalSpace.IsTopologicalBasis.locallySimplyConnectedSpace`: basis criteria for local simple
  connectivity.
* `StronglyLocallyContractibleSpace.locallySimplyConnectedAt` and the global instance
  `StronglyLocallyContractibleSpace X → TauCeti.LocallySimplyConnectedSpace X`, plus concrete
  results for discrete spaces, real topological vector spaces, topological manifolds with boundary
  or corners modeled on real normed spaces, and `Circle`.
* `LocallySimplyConnectedAt.semilocallySimplyConnectedAt`,
  `LocallySimplyConnectedOn.semilocallySimplyConnectedOn`,
  `LocallySimplyConnectedAt.hasBasis_isPathConnected`, and the global hierarchy instances
  `TauCeti.LocallySimplyConnectedSpace X → LocallyPathConnectedSpace X` and
  `TauCeti.LocallySimplyConnectedSpace X → TauCeti.SemilocallySimplyConnectedSpace X`.
* `Topology.IsOpenEmbedding.locallySimplyConnectedAt_iff`,
  `IsOpen.locallySimplyConnectedAt_subtype_iff`,
  `Topology.IsOpenEmbedding.locallySimplyConnectedSpace`, `IsOpen.locallySimplyConnectedSpace`,
  `IsOpen.locallySimplyConnectedOn`, and `TauCeti.LocallySimplyConnectedSpace.of_iUnion_isOpen`:
  permanence under open embeddings, open subsets, and open covers.
* `IsLocalHomeomorph.locallySimplyConnectedAt_iff`, `IsCoveringMap.locallySimplyConnectedAt_iff`,
  `IsLocalHomeomorph.locallySimplyConnectedSpace`,
  `IsLocalHomeomorph.locallySimplyConnectedSpace_of_surjective`,
  `IsLocalHomeomorph.locallySimplyConnectedSpace_iff_of_surjective`, and their `IsCoveringMap`
  counterparts.
* `LocallySimplyConnectedAt.prod`, `LocallySimplyConnectedAt.pi`,
  `locallySimplyConnectedAt_inl_iff`, `locallySimplyConnectedAt_inr_iff`,
  `locallySimplyConnectedAt_sigmaMk_iff`, `TauCeti.locallySimplyConnectedSpace_sum_iff`,
  `TauCeti.locallySimplyConnectedSpace_sigma_iff`, and product/coproduct instances.
* `TauCeti.semilocallySimplyConnectedSpace_and_not_locallySimplyConnectedSpace`,
  `TauCeti.planarCombSet`, `TauCeti.PlanarCombSpace`: the planar comb space $\mathcal{C} \subseteq
  \mathbb{R}^2$ as a compact, nonempty, nontrivial, Hausdorff, contractible (hence simply connected
  and semilocally simply connected) space that has no path-connected neighbourhood of $(0, 1)$
  inside $\{(x, y) \in \mathcal{C} \mid y > 1/2\}$ and is therefore neither locally path-connected
  nor locally simply connected.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology Path.Homotopic

/-! ### Pointwise, Subset, and Global Local Simple Connectivity -/

section Defs

variable {X : Type*} [TopologicalSpace X] {x : X} {s t : Set X} {ι : Type*}

/-- A topological space $X$ is **locally simply connected at $x$** if the neighbourhood filter
$\mathcal{N}_X(x)$ has a basis consisting of simply connected subsets of $X$. -/
def _root_.LocallySimplyConnectedAt (x : X) : Prop :=
  (𝓝 x).HasBasis (fun U : Set X ↦ U ∈ 𝓝 x ∧ IsSimplyConnected U) id

/-- The defining characterization of `LocallySimplyConnectedAt`. -/
theorem _root_.locallySimplyConnectedAt_def {x : X} :
    LocallySimplyConnectedAt x ↔
      (𝓝 x).HasBasis (fun U : Set X ↦ U ∈ 𝓝 x ∧ IsSimplyConnected U) id :=
  Iff.rfl

/-- Characterization of `LocallySimplyConnectedAt x`: every neighbourhood $V \in \mathcal{N}_X(x)$
contains a simply connected neighbourhood $U \in \mathcal{N}_X(x)$ with $U \subseteq V$. -/
theorem _root_.locallySimplyConnectedAt_iff {x : X} :
    LocallySimplyConnectedAt x ↔ ∀ V ∈ 𝓝 x, ∃ U ∈ 𝓝 x, U ⊆ V ∧ IsSimplyConnected U := by
  rw [locallySimplyConnectedAt_def, hasBasis_self]
  exact forall₂_congr fun V _ ↦ exists_congr fun U ↦ and_congr_right fun _ ↦ and_comm

/-- Characterization of `LocallySimplyConnectedAt x` in terms of the subspace typeclass
`SimplyConnectedSpace U`. -/
theorem _root_.locallySimplyConnectedAt_iff_simplyConnectedSpace {x : X} :
    LocallySimplyConnectedAt x ↔ ∀ V ∈ 𝓝 x, ∃ U ∈ 𝓝 x, U ⊆ V ∧ SimplyConnectedSpace U :=
  locallySimplyConnectedAt_iff

/-- If $X$ is locally simply connected at $x$ and $U \in \mathcal{N}_X(x)$, then the simply
connected neighbourhoods of $x$ contained in $U$ form a basis of $\mathcal{N}_X(x)$. -/
theorem _root_.LocallySimplyConnectedAt.simplyConnected_subset_basis
    (h : LocallySimplyConnectedAt x) {U : Set X} (hU : U ∈ 𝓝 x) :
    (𝓝 x).HasBasis (fun s : Set X ↦ s ∈ 𝓝 x ∧ IsSimplyConnected s ∧ s ⊆ U) id :=
  h.hasBasis_self_subset hU

/-- A topological space $X$ is **locally simply connected on a subset $s \subseteq X$** if it is
locally simply connected at every point $x \in s$. -/
def _root_.LocallySimplyConnectedOn (s : Set X) : Prop :=
  ∀ x ∈ s, LocallySimplyConnectedAt x

/-- The defining characterization of `LocallySimplyConnectedOn`. -/
theorem _root_.locallySimplyConnectedOn_def {s : Set X} :
    LocallySimplyConnectedOn s ↔ ∀ x ∈ s, LocallySimplyConnectedAt x :=
  Iff.rfl

/-- Extract the pointwise property `LocallySimplyConnectedAt x` from `LocallySimplyConnectedOn s`
and $x \in s$. -/
theorem _root_.LocallySimplyConnectedOn.at (h : LocallySimplyConnectedOn s) (hx : x ∈ s) :
    LocallySimplyConnectedAt x :=
  h x hx

/-- Local simple connectivity on a set restricts to any subset. -/
theorem _root_.LocallySimplyConnectedOn.mono (h : LocallySimplyConnectedOn t) (hst : s ⊆ t) :
    LocallySimplyConnectedOn s :=
  fun x hx ↦ h x (hst hx)

/-- Set-level neighbourhood characterization of `LocallySimplyConnectedOn`. -/
theorem _root_.locallySimplyConnectedOn_iff {s : Set X} :
    LocallySimplyConnectedOn s ↔
      ∀ x ∈ s, ∀ V ∈ 𝓝 x, ∃ U ∈ 𝓝 x, U ⊆ V ∧ IsSimplyConnected U :=
  forall₂_congr fun _ _ ↦ locallySimplyConnectedAt_iff

/-- Every topological space is vacuously locally simply connected on the empty set. -/
@[simp, grind .]
theorem _root_.locallySimplyConnectedOn_empty : LocallySimplyConnectedOn (∅ : Set X) :=
  fun _ hx ↦ False.elim hx

/-- Local simple connectivity on a singleton `{x}` is equivalent to pointwise local simple
connectivity at `x`. -/
@[simp, grind =]
theorem _root_.locallySimplyConnectedOn_singleton {x : X} :
    LocallySimplyConnectedOn ({x} : Set X) ↔ LocallySimplyConnectedAt x :=
  forall_eq

/-- Local simple connectivity on a binary union `s ∪ t` is equivalent to local simple connectivity
on both `s` and `t`. -/
@[simp, grind =]
theorem _root_.locallySimplyConnectedOn_union {s t : Set X} :
    LocallySimplyConnectedOn (s ∪ t) ↔
      LocallySimplyConnectedOn s ∧ LocallySimplyConnectedOn t :=
  forall_mem_union

/-- Local simple connectivity on an indexed union `⋃ i, f i` is equivalent to local simple
connectivity on each `f i`. -/
theorem _root_.locallySimplyConnectedOn_iUnion {f : ι → Set X} :
    LocallySimplyConnectedOn (⋃ i, f i) ↔ ∀ i, LocallySimplyConnectedOn (f i) := by
  simp only [LocallySimplyConnectedOn, mem_iUnion, forall_exists_index]
  exact forall_comm

end Defs

namespace TauCeti

/-- A topological space $X$ is a **locally simply connected space** if it is locally simply
connected at every point $x \in X$. -/
class LocallySimplyConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point of $X$ has a neighbourhood basis of simply connected subsets. -/
  locallySimplyConnectedAt (x : X) : LocallySimplyConnectedAt x

export LocallySimplyConnectedSpace (locallySimplyConnectedAt)

/-- Characterization of `TauCeti.LocallySimplyConnectedSpace X` as pointwise local simple
connectivity at every point of $X$. -/
theorem locallySimplyConnectedSpace_iff {X : Type*} [TopologicalSpace X] :
    LocallySimplyConnectedSpace X ↔ ∀ x : X, LocallySimplyConnectedAt x :=
  ⟨fun h ↦ h.locallySimplyConnectedAt, fun h ↦ ⟨h⟩⟩

end TauCeti

section Permanence

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
variable {x : X} {y : Y} {s : Set X} {ι : Type*}

/-- Local simple connectivity on `Set.univ` is equivalent to
`TauCeti.LocallySimplyConnectedSpace X`. -/
@[simp, grind =]
theorem _root_.locallySimplyConnectedOn_univ_iff :
    LocallySimplyConnectedOn (Set.univ : Set X) ↔ TauCeti.LocallySimplyConnectedSpace X := by
  rw [LocallySimplyConnectedOn, TauCeti.locallySimplyConnectedSpace_iff]
  simp

/-- A locally simply connected space is locally simply connected on every subset. -/
theorem _root_.LocallySimplyConnectedOn.of_locallySimplyConnectedSpace
    [TauCeti.LocallySimplyConnectedSpace X] (s : Set X) :
    LocallySimplyConnectedOn s :=
  fun x _ ↦ TauCeti.locallySimplyConnectedAt x

/-! ### Basis Criterion and the Local Connectivity Hierarchy -/

/-- If the neighbourhood filter $\mathcal{N}_X(x)$ admits a filter basis whose members are simply
connected subsets of $X$, then $X$ is locally simply connected at $x$. -/
theorem _root_.LocallySimplyConnectedAt.of_hasBasis {p : ι → Prop} {s : ι → Set X}
    (h : (𝓝 x).HasBasis p s) (hsc : ∀ i, p i → IsSimplyConnected (s i)) :
    LocallySimplyConnectedAt x := by
  rw [locallySimplyConnectedAt_iff]
  intro V hV
  obtain ⟨i, hpi, hi⟩ := h.mem_iff.mp hV
  exact ⟨s i, h.mem_of_mem hpi, hi, hsc i hpi⟩

/-- Construct `TauCeti.LocallySimplyConnectedSpace X` from a family of neighbourhood bases at each
point consisting of simply connected subsets. -/
theorem TauCeti.LocallySimplyConnectedSpace.of_bases {p : X → ι → Prop} {s : X → ι → Set X}
    (h : ∀ x, (𝓝 x).HasBasis (p x) (s x)) (hsc : ∀ x i, p x i → IsSimplyConnected (s x i)) :
    TauCeti.LocallySimplyConnectedSpace X where
  locallySimplyConnectedAt x := .of_hasBasis (h x) (hsc x)

/-- If $X$ has a topological basis consisting of simply connected open sets, then $X$ is locally
simply connected. -/
theorem _root_.TopologicalSpace.IsTopologicalBasis.locallySimplyConnectedSpace {B : Set (Set X)}
    (hB : TopologicalSpace.IsTopologicalBasis B) (hsc : ∀ u ∈ B, IsSimplyConnected u) :
    TauCeti.LocallySimplyConnectedSpace X :=
  .of_bases (fun _ ↦ hB.nhds_hasBasis) (fun _ _ hu ↦ hsc _ hu.1)

/-- In a strongly locally contractible space, every point is a point of local simple connectivity,
since every contractible subspace is simply connected. -/
theorem _root_.StronglyLocallyContractibleSpace.locallySimplyConnectedAt
    [StronglyLocallyContractibleSpace X] (x : X) :
    LocallySimplyConnectedAt x :=
  .of_hasBasis (contractible_basis x) fun s hs ↦ by
    have : ContractibleSpace s := hs.2
    exact SimplyConnectedSpace.ofContractible s

namespace TauCeti

namespace LocallySimplyConnectedSpace

/-- Every strongly locally contractible space is locally simply connected. -/
instance (priority := 100) of_stronglyLocallyContractibleSpace
    [StronglyLocallyContractibleSpace X] :
    LocallySimplyConnectedSpace X where
  locallySimplyConnectedAt := StronglyLocallyContractibleSpace.locallySimplyConnectedAt

end LocallySimplyConnectedSpace

/-- Every discrete topological space is strongly locally contractible, witnessed by singleton
neighbourhoods. -/
instance (priority := 100) instStronglyLocallyContractibleSpaceOfDiscreteTopology
    [DiscreteTopology X] : StronglyLocallyContractibleSpace X :=
  .of_bases (p := fun _ (_ : Unit) ↦ True) (s := fun x _ ↦ {x})
    (fun x ↦ by
      rw [nhds_discrete]
      exact hasBasis_pure x)
    (fun x _ _ ↦ by
      have : Nonempty ({x} : Set X) := ⟨⟨x, rfl⟩⟩
      infer_instance)

/-- Every discrete topological space is locally simply connected. -/
instance (priority := 100) instLocallySimplyConnectedSpaceOfDiscreteTopology
    [DiscreteTopology X] : LocallySimplyConnectedSpace X :=
  inferInstance

namespace RealTopologicalVectorSpace

/-- Every real topological vector space is locally simply connected. -/
instance (priority := 100) locallySimplyConnectedSpace
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
    [ContinuousSMul ℝ F] : LocallySimplyConnectedSpace F :=
  inferInstance

end RealTopologicalVectorSpace

end TauCeti

/-- The model space of any real model with corners is locally simply connected. -/
theorem _root_.ModelWithCorners.locallySimplyConnectedSpace {F H : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] (I : ModelWithCorners ℝ F H) :
    TauCeti.LocallySimplyConnectedSpace H :=
  have := I.stronglyLocallyContractibleSpace
  inferInstance

/-- A charted space modeled on a strongly locally contractible space (in particular, any topological
manifold with boundary or corners modeled on a real normed space) is locally simply connected. -/
theorem _root_.ChartedSpace.locallySimplyConnectedSpace (H : Type*) [TopologicalSpace H]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [StronglyLocallyContractibleSpace H] :
    TauCeti.LocallySimplyConnectedSpace M :=
  have := ChartedSpace.stronglyLocallyContractibleSpace H M
  inferInstance

/-- A topological manifold with boundary or corners modeled on a real normed space is locally simply
connected. -/
theorem _root_.ModelWithCorners.locallySimplyConnectedSpace_chartedSpace {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
    [TopologicalSpace M] [ChartedSpace H M] :
    TauCeti.LocallySimplyConnectedSpace M :=
  have := I.stronglyLocallyContractibleSpace
  ChartedSpace.locallySimplyConnectedSpace H M

namespace TauCeti

/-- The circle $S^1$ is locally simply connected. -/
instance instLocallySimplyConnectedSpaceCircle :
    LocallySimplyConnectedSpace Circle :=
  inferInstance

end TauCeti

/-- If $X$ is locally simply connected at $x$, then the neighbourhood filter $\mathcal{N}_X(x)$ has
a basis of path-connected subsets. -/
theorem _root_.LocallySimplyConnectedAt.hasBasis_isPathConnected
    (h : LocallySimplyConnectedAt x) :
    (𝓝 x).HasBasis (fun U : Set X ↦ U ∈ 𝓝 x ∧ IsPathConnected U) id :=
  h.to_hasBasis' (fun U ⟨hU, hsc⟩ ↦ ⟨U, ⟨hU, hsc.isPathConnected⟩, Subset.rfl⟩) (fun _ hU ↦ hU.1)

/-- If $X$ is locally simply connected at $x$, then $X$ is semilocally simply connected at $x$: a
simply connected neighbourhood of $x$ contracts every loop at $x$ within the neighbourhood and
hence in $X$. -/
theorem _root_.LocallySimplyConnectedAt.semilocallySimplyConnectedAt
    (h : LocallySimplyConnectedAt x) :
    SemilocallySimplyConnectedAt x := by
  obtain ⟨U, hU, -, hsc⟩ := locallySimplyConnectedAt_iff.mp h Set.univ univ_mem
  refine semilocallySimplyConnectedAt_def.mpr ⟨U, hU, fun γ hγ ↦ ?_⟩
  obtain ⟨F, -⟩ :=
    (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hsc).2 x γ
      (Set.range_subset_iff.mp hγ)
  exact ⟨F⟩

/-- If $X$ is locally simply connected on $s$, then $X$ is semilocally simply connected on $s$. -/
theorem _root_.LocallySimplyConnectedOn.semilocallySimplyConnectedOn
    (h : LocallySimplyConnectedOn s) :
    SemilocallySimplyConnectedOn s :=
  semilocallySimplyConnectedOn_iff.mpr fun x hx ↦
    semilocallySimplyConnectedAt_iff.mp (h x hx).semilocallySimplyConnectedAt

namespace TauCeti.LocallySimplyConnectedSpace

/-- Every locally simply connected space is locally path-connected. -/
instance (priority := 100) instLocallyPathConnectedSpace
    [LocallySimplyConnectedSpace X] : LocallyPathConnectedSpace X where
  path_connected_basis x := (TauCeti.locallySimplyConnectedAt x).hasBasis_isPathConnected

/-- Every locally simply connected space is semilocally simply connected. -/
instance (priority := 100) instSemilocallySimplyConnectedSpace
    [LocallySimplyConnectedSpace X] : SemilocallySimplyConnectedSpace X where
  semilocallySimplyConnectedAt x :=
    (TauCeti.locallySimplyConnectedAt x).semilocallySimplyConnectedAt

end TauCeti.LocallySimplyConnectedSpace

/-! ### Open Embeddings and Open Subsets -/

/-- If $e \colon Y \to X$ is an open embedding, then $Y$ is locally simply connected at $y$ if and
only if $X$ is locally simply connected at $e(y)$. -/
theorem _root_.Topology.IsOpenEmbedding.locallySimplyConnectedAt_iff {e : Y → X}
    (he : IsOpenEmbedding e) {y : Y} :
    LocallySimplyConnectedAt y ↔ LocallySimplyConnectedAt (e y) := by
  rw [_root_.locallySimplyConnectedAt_iff (x := y), _root_.locallySimplyConnectedAt_iff (x := e y)]
  constructor
  · intro hy V hV
    obtain ⟨U, hU, hUV, hUsc⟩ := hy (e ⁻¹' V) (he.continuous.continuousAt.preimage_mem_nhds hV)
    exact ⟨e '' U, he.isOpenMap.image_mem_nhds hU, image_subset_iff.mpr hUV,
      he.toIsEmbedding.isSimplyConnected_image.mpr hUsc⟩
  · intro hex V hV
    obtain ⟨U, hU, hUV, hUsc⟩ := hex (e '' V) (he.isOpenMap.image_mem_nhds hV)
    refine ⟨e ⁻¹' U, he.continuous.continuousAt.preimage_mem_nhds hU, ?_, ?_⟩
    · rw [← preimage_image_eq V he.injective]
      exact preimage_mono hUV
    · have hUrange : U ⊆ range e := hUV.trans (image_subset_range e V)
      have : SimplyConnectedSpace U := hUsc.simplyConnectedSpace
      exact (he.toIsEmbedding.homeomorphOfSubsetRange hUrange).toHomotopyEquiv.simplyConnectedSpace

/-- A homeomorphism preserves and reflects local simple connectivity at a point. -/
@[simp, grind =]
theorem _root_.Homeomorph.locallySimplyConnectedAt_iff (h : X ≃ₜ Y) {x : X} :
    LocallySimplyConnectedAt (h x) ↔ LocallySimplyConnectedAt x :=
  h.isOpenEmbedding.locallySimplyConnectedAt_iff.symm

/-- A homeomorphism preserves and reflects global local simple connectivity. -/
theorem _root_.Homeomorph.locallySimplyConnectedSpace_iff (h : X ≃ₜ Y) :
    TauCeti.LocallySimplyConnectedSpace X ↔ TauCeti.LocallySimplyConnectedSpace Y := by
  rw [TauCeti.locallySimplyConnectedSpace_iff, TauCeti.locallySimplyConnectedSpace_iff]
  exact ⟨fun hX y ↦ by simpa using (h.locallySimplyConnectedAt_iff (x := h.symm y)).mpr (hX _),
    fun hY x ↦ (h.locallySimplyConnectedAt_iff (x := x)).mp (hY (h x))⟩

/-- For an open subset $U \subseteq X$ and $x \in U$, the subspace $U$ is locally simply connected
at $x$ if and only if $X$ is locally simply connected at $x$. -/
theorem _root_.IsOpen.locallySimplyConnectedAt_subtype_iff {U : Set X} (hU : IsOpen U) (x : U) :
    LocallySimplyConnectedAt x ↔ LocallySimplyConnectedAt (x : X) :=
  hU.isOpenEmbedding_subtypeVal.locallySimplyConnectedAt_iff

/-- Open embeddings pull back global local simple connectivity from the codomain to the domain. -/
theorem _root_.Topology.IsOpenEmbedding.locallySimplyConnectedSpace
    [TauCeti.LocallySimplyConnectedSpace X] {e : Y → X} (he : IsOpenEmbedding e) :
    TauCeti.LocallySimplyConnectedSpace Y where
  locallySimplyConnectedAt y :=
    he.locallySimplyConnectedAt_iff.mpr (TauCeti.locallySimplyConnectedAt (e y))

/-- Every open subset of a locally simply connected space is locally simply connected in the
subspace topology. -/
theorem _root_.IsOpen.locallySimplyConnectedSpace [TauCeti.LocallySimplyConnectedSpace X]
    {U : Set X} (hU : IsOpen U) :
    TauCeti.LocallySimplyConnectedSpace U :=
  hU.isOpenEmbedding_subtypeVal.locallySimplyConnectedSpace

/-- An open subset $U \subseteq X$ is locally simply connected as a subspace if and only if $X$ is
locally simply connected on $U$. -/
theorem _root_.IsOpen.locallySimplyConnectedSpace_iff_locallySimplyConnectedOn
    {U : Set X} (hU : IsOpen U) :
    TauCeti.LocallySimplyConnectedSpace U ↔ LocallySimplyConnectedOn U := by
  rw [TauCeti.locallySimplyConnectedSpace_iff, LocallySimplyConnectedOn, Subtype.forall]
  exact forall₂_congr fun x hx ↦ hU.locallySimplyConnectedAt_subtype_iff ⟨x, hx⟩

/-- If an open subset $U \subseteq X$ is locally simply connected in the subspace topology, then
$X$ is locally simply connected on $U$. -/
theorem _root_.IsOpen.locallySimplyConnectedOn {U : Set X} (hU : IsOpen U)
    [TauCeti.LocallySimplyConnectedSpace U] :
    LocallySimplyConnectedOn U :=
  (hU.locallySimplyConnectedSpace_iff_locallySimplyConnectedOn.mp ‹_›)

/-- If a topological space $X$ is covered by open subsets that are locally simply connected in the
subspace topology, then $X$ is locally simply connected. -/
theorem TauCeti.LocallySimplyConnectedSpace.of_iUnion_isOpen {U : ι → Set X}
    (hopen : ∀ i, IsOpen (U i)) (hcov : (⋃ i, U i) = Set.univ)
    (hlsc : ∀ i, TauCeti.LocallySimplyConnectedSpace (U i)) :
    TauCeti.LocallySimplyConnectedSpace X := by
  rw [← locallySimplyConnectedOn_univ_iff, ← hcov, locallySimplyConnectedOn_iUnion]
  intro i
  have := hlsc i
  exact (hopen i).locallySimplyConnectedOn

/-! ### Local Homeomorphisms and Covering Maps -/

/-- If $p \colon E \to X$ is a local homeomorphism, then for every $e \in E$, $E$ is locally simply
connected at $e$ if and only if $X$ is locally simply connected at $p(e)$. -/
theorem _root_.IsLocalHomeomorph.locallySimplyConnectedAt_iff {p : E → X}
    (hp : IsLocalHomeomorph p) {e : E} :
    LocallySimplyConnectedAt e ↔ LocallySimplyConnectedAt (p e) := by
  obtain ⟨φ, he, rfl⟩ := hp e
  have h1 := (φ.open_source.locallySimplyConnectedAt_subtype_iff ⟨e, he⟩).symm
  have h2 := φ.isOpenEmbedding_restrict.locallySimplyConnectedAt_iff (y := ⟨e, he⟩)
  exact h1.trans h2

/-- If $p \colon E \to X$ is a covering map, then for every $e \in E$, $E$ is locally simply
connected at $e$ if and only if $X$ is locally simply connected at $p(e)$. -/
theorem _root_.IsCoveringMap.locallySimplyConnectedAt_iff {p : E → X}
    (hp : IsCoveringMap p) {e : E} :
    LocallySimplyConnectedAt e ↔ LocallySimplyConnectedAt (p e) :=
  hp.isLocalHomeomorph.locallySimplyConnectedAt_iff

/-- The total space of a local homeomorphism over a locally simply connected base is locally simply
connected. -/
theorem _root_.IsLocalHomeomorph.locallySimplyConnectedSpace
    [TauCeti.LocallySimplyConnectedSpace X] {p : E → X} (hp : IsLocalHomeomorph p) :
    TauCeti.LocallySimplyConnectedSpace E where
  locallySimplyConnectedAt e :=
    hp.locallySimplyConnectedAt_iff.mpr (TauCeti.locallySimplyConnectedAt (p e))

/-- The base of a surjective local homeomorphism from a locally simply connected total space is
locally simply connected. -/
theorem _root_.IsLocalHomeomorph.locallySimplyConnectedSpace_of_surjective
    [TauCeti.LocallySimplyConnectedSpace E] {p : E → X} (hp : IsLocalHomeomorph p)
    (hsurj : Surjective p) :
    TauCeti.LocallySimplyConnectedSpace X where
  locallySimplyConnectedAt x := by
    obtain ⟨e, rfl⟩ := hsurj x
    exact hp.locallySimplyConnectedAt_iff.mp (TauCeti.locallySimplyConnectedAt e)

/-- For a surjective local homeomorphism $p \colon E \to X$, the total space $E$ is locally simply
connected if and only if the base space $X$ is locally simply connected. -/
theorem _root_.IsLocalHomeomorph.locallySimplyConnectedSpace_iff_of_surjective
    {p : E → X} (hp : IsLocalHomeomorph p) (hsurj : Surjective p) :
    TauCeti.LocallySimplyConnectedSpace E ↔ TauCeti.LocallySimplyConnectedSpace X :=
  ⟨fun _ ↦ hp.locallySimplyConnectedSpace_of_surjective hsurj,
    fun _ ↦ hp.locallySimplyConnectedSpace⟩

/-- The total space of a covering map over a locally simply connected base is locally simply
connected. -/
theorem _root_.IsCoveringMap.locallySimplyConnectedSpace
    [TauCeti.LocallySimplyConnectedSpace X] {p : E → X} (hp : IsCoveringMap p) :
    TauCeti.LocallySimplyConnectedSpace E :=
  hp.isLocalHomeomorph.locallySimplyConnectedSpace

/-- The base of a surjective covering map from a locally simply connected total space is locally
simply connected. -/
theorem _root_.IsCoveringMap.locallySimplyConnectedSpace_of_surjective
    [TauCeti.LocallySimplyConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    (hsurj : Surjective p) :
    TauCeti.LocallySimplyConnectedSpace X :=
  hp.isLocalHomeomorph.locallySimplyConnectedSpace_of_surjective hsurj

/-- For a surjective covering map $p \colon E \to X$, the total space $E$ is locally simply
connected if and only if the base space $X$ is locally simply connected. -/
theorem _root_.IsCoveringMap.locallySimplyConnectedSpace_iff_of_surjective
    {p : E → X} (hp : IsCoveringMap p) (hsurj : Surjective p) :
    TauCeti.LocallySimplyConnectedSpace E ↔ TauCeti.LocallySimplyConnectedSpace X :=
  hp.isLocalHomeomorph.locallySimplyConnectedSpace_iff_of_surjective hsurj

/-! ### Products and Coproducts -/

/-- If $X$ is locally simply connected at $x$ and $Y$ is locally simply connected at $y$, then
$X \times Y$ is locally simply connected at $(x, y)$. -/
theorem _root_.LocallySimplyConnectedAt.prod (hx : LocallySimplyConnectedAt x)
    (hy : LocallySimplyConnectedAt y) :
    LocallySimplyConnectedAt (x, y) := by
  refine .of_hasBasis (ι := Set X × Set Y)
    (p := fun U : Set X × Set Y ↦
      (U.1 ∈ 𝓝 x ∧ IsSimplyConnected U.1) ∧ (U.2 ∈ 𝓝 y ∧ IsSimplyConnected U.2))
    (s := fun U ↦ U.1 ×ˢ U.2) ?_ ?_
  · rw [nhds_prod_eq]
    exact Filter.HasBasis.prod hx hy
  · rintro ⟨U, V⟩ ⟨⟨_, hU⟩, ⟨_, hV⟩⟩
    exact hU.prod hV

namespace TauCeti

/-- The binary product of two locally simply connected spaces is locally simply connected. -/
instance instLocallySimplyConnectedSpaceProd
    [LocallySimplyConnectedSpace X] [LocallySimplyConnectedSpace Y] :
    LocallySimplyConnectedSpace (X × Y) where
  locallySimplyConnectedAt p :=
    (TauCeti.locallySimplyConnectedAt p.1).prod (TauCeti.locallySimplyConnectedAt p.2)

/-- An indexed product of simply connected spaces is simply connected: it is path-connected and
every path homotopy class decomposes into its coordinate projections via `Path.Homotopic.pi_proj`.
-/
instance instSimplyConnectedSpacePi {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [∀ i, SimplyConnectedSpace (Z i)] :
    SimplyConnectedSpace (∀ i, Z i) := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨inferInstance, fun a b ↦ ⟨fun p q ↦ ?_⟩⟩
  rw [← pi_proj p, ← pi_proj q]
  congr 1
  ext i
  exact Subsingleton.elim _ _

end TauCeti

/-- An indexed product $\prod_{i \in \iota} s_i$ of simply connected subsets is simply connected. -/
theorem _root_.IsSimplyConnected.univ_pi {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    {s : ∀ i, Set (Z i)} (h : ∀ i, IsSimplyConnected (s i)) :
    IsSimplyConnected (_root_.Set.univ.pi s) := by
  have : ∀ i, SimplyConnectedSpace (s i) := fun i ↦ (h i).simplyConnectedSpace
  exact (Homeomorph.Set.univPi s).toHomotopyEquiv.simplyConnectedSpace

/-- If $I$ is finite and each $Z_i$ is locally simply connected at $x_i$, then the finite product
$\prod_{i \in I} Z_i$ is locally simply connected at $x$. -/
theorem _root_.LocallySimplyConnectedAt.pi [Finite ι] {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    {x : ∀ i, Z i} (h : ∀ i, LocallySimplyConnectedAt (x i)) :
    LocallySimplyConnectedAt x := by
  rw [locallySimplyConnectedAt_iff]
  intro V hV
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨J, -, t, ht, htV⟩ := hV
  choose U hU hUt hUsc using fun i ↦ (locallySimplyConnectedAt_iff.mp (h i)) (t i) (ht i)
  refine ⟨_root_.Set.univ.pi U, set_pi_mem_nhds Set.finite_univ fun i _ ↦ hU i, ?_,
    IsSimplyConnected.univ_pi hUsc⟩
  exact fun y hy ↦ htV fun i _ ↦ hUt i (hy i (Set.mem_univ i))

namespace TauCeti

/-- A finite indexed product of locally simply connected spaces is locally simply connected. -/
instance instLocallySimplyConnectedSpacePi [Finite ι] {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] [∀ i, LocallySimplyConnectedSpace (Z i)] :
    LocallySimplyConnectedSpace (∀ i, Z i) where
  locallySimplyConnectedAt x :=
    LocallySimplyConnectedAt.pi fun i ↦ TauCeti.locallySimplyConnectedAt (x i)

end TauCeti

/-- The left summand inclusion into $X \oplus Y$ preserves and reflects pointwise local simple
connectivity. -/
@[simp, grind =]
theorem _root_.locallySimplyConnectedAt_inl_iff {x : X} :
    LocallySimplyConnectedAt (Sum.inl x : X ⊕ Y) ↔ LocallySimplyConnectedAt x :=
  Topology.IsOpenEmbedding.inl.locallySimplyConnectedAt_iff.symm

/-- The right summand inclusion into $X \oplus Y$ preserves and reflects pointwise local simple
connectivity. -/
@[simp, grind =]
theorem _root_.locallySimplyConnectedAt_inr_iff {y : Y} :
    LocallySimplyConnectedAt (Sum.inr y : X ⊕ Y) ↔ LocallySimplyConnectedAt y :=
  Topology.IsOpenEmbedding.inr.locallySimplyConnectedAt_iff.symm

/-- The disjoint union $X \oplus Y$ is locally simply connected if and only if both $X$ and $Y$ are
locally simply connected. -/
theorem TauCeti.locallySimplyConnectedSpace_sum_iff :
    TauCeti.LocallySimplyConnectedSpace (X ⊕ Y) ↔
      TauCeti.LocallySimplyConnectedSpace X ∧ TauCeti.LocallySimplyConnectedSpace Y := by
  simp [TauCeti.locallySimplyConnectedSpace_iff, Sum.forall]

namespace TauCeti

/-- The disjoint union of two locally simply connected spaces is locally simply connected. -/
instance instLocallySimplyConnectedSpaceSum
    [LocallySimplyConnectedSpace X] [LocallySimplyConnectedSpace Y] :
    LocallySimplyConnectedSpace (X ⊕ Y) :=
  locallySimplyConnectedSpace_sum_iff.mpr ⟨‹_›, ‹_›⟩

end TauCeti

/-- Each summand inclusion into $\coprod_{i \in I} Z_i$ preserves and reflects pointwise local
simple connectivity. -/
@[simp, grind =]
theorem _root_.locallySimplyConnectedAt_sigmaMk_iff {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    {i : ι} {x : Z i} :
    LocallySimplyConnectedAt (Sigma.mk i x : Σ j, Z j) ↔ LocallySimplyConnectedAt x :=
  Topology.IsOpenEmbedding.sigmaMk.locallySimplyConnectedAt_iff.symm

/-- The indexed coproduct $\coprod_{i \in I} Z_i$ is locally simply connected if and only if every
summand $Z_i$ is locally simply connected. -/
theorem TauCeti.locallySimplyConnectedSpace_sigma_iff {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] :
    TauCeti.LocallySimplyConnectedSpace (Σ i, Z i) ↔
      ∀ i, TauCeti.LocallySimplyConnectedSpace (Z i) := by
  simp [TauCeti.locallySimplyConnectedSpace_iff, Sigma.forall]

namespace TauCeti

/-- An indexed coproduct of locally simply connected spaces is locally simply connected. -/
instance instLocallySimplyConnectedSpaceSigma {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] [∀ i, LocallySimplyConnectedSpace (Z i)] :
    LocallySimplyConnectedSpace (Σ i, Z i) :=
  locallySimplyConnectedSpace_sigma_iff.mpr fun _ ↦ inferInstance

end TauCeti

end Permanence

/-! ### Separation Between Semilocal and Local Simple Connectivity on the Planar Comb Space -/

namespace TauCeti

/-- Any simply connected space that is not locally path-connected is semilocally simply connected
yet not locally simply connected. -/
theorem semilocallySimplyConnectedSpace_and_not_locallySimplyConnectedSpace
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hnot : ¬ LocallyPathConnectedSpace X) :
    SemilocallySimplyConnectedSpace X ∧ ¬ LocallySimplyConnectedSpace X :=
  ⟨inferInstance, fun _ ↦ hnot inferInstance⟩

/-- The underlying subset of $\mathbb{R}^2$ of the **planar comb space**:
\[
  \mathcal{C} = \bigl([0, 1] \times \{0\}\bigr) \cup \bigl(\{0\} \times [0, 1]\bigr) \cup
    \bigcup_{n = 0}^{\infty} \Bigl(\Bigl\{\frac{1}{n + 1}\Bigr\} \times [0, 1]\Bigr).
\] -/
def planarCombSet : Set (ℝ × ℝ) :=
  (Set.Icc 0 1 ×ˢ {0}) ∪ ({0} ×ˢ Set.Icc 0 1) ∪ ⋃ n : ℕ, ({1 / ((n : ℝ) + 1)} ×ˢ Set.Icc 0 1)

/-- The defining formula for `TauCeti.planarCombSet`. -/
theorem planarCombSet_def :
    planarCombSet =
      (Set.Icc 0 1 ×ˢ {0}) ∪ ({0} ×ˢ Set.Icc 0 1) ∪
        ⋃ n : ℕ, ({1 / ((n : ℝ) + 1)} ×ˢ Set.Icc 0 1) :=
  rfl

/-- Coordinate characterization of membership in `TauCeti.planarCombSet`. -/
@[simp, grind =]
theorem mem_planarCombSet_iff {p : ℝ × ℝ} :
    p ∈ planarCombSet ↔
      ((0 ≤ p.1 ∧ p.1 ≤ 1) ∧ p.2 = 0) ∨
        (p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∨
        ∃ n : ℕ, p.1 = 1 / ((n : ℝ) + 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp [planarCombSet, Set.mem_prod, Set.mem_Icc, or_assoc]

/-- The planar comb set is contained in the unit square $[0, 1] \times [0, 1]$. -/
theorem planarCombSet_subset_Icc_prod_Icc :
    planarCombSet ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rintro ⟨x, y⟩ h
  rw [mem_planarCombSet_iff] at h
  simp only [Set.mem_prod, Set.mem_Icc]
  rcases h with ⟨⟨hx0, hx1⟩, rfl⟩ | ⟨rfl, hy0, hy1⟩ | ⟨n, rfl, hy0, hy1⟩
  · exact ⟨⟨hx0, hx1⟩, le_rfl, zero_le_one⟩
  · exact ⟨⟨le_rfl, zero_le_one⟩, hy0, hy1⟩
  · refine ⟨⟨by positivity, ?_⟩, hy0, hy1⟩
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private theorem isClosed_zero_union_inv_succ :
    IsClosed (insert (0 : ℝ) (Set.range fun n : ℕ ↦ (1 / ((n : ℝ) + 1)))) := by
  have h : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact h.isCompact_insert_range.isClosed

/-- The planar comb set $\mathcal{C} \subseteq \mathbb{R}^2$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_planarCombSet : IsClosed planarCombSet := by
  have heq : planarCombSet =
      (Set.Icc 0 1 ×ˢ {0}) ∪
        (insert (0 : ℝ) (Set.range fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) ×ˢ Set.Icc 0 1) := by
    ext ⟨x, y⟩
    simp [mem_planarCombSet_iff, Set.mem_prod, Set.mem_Icc, or_and_right, exists_and_right,
      eq_comm]
  rw [heq]
  exact (isClosed_Icc.prod isClosed_singleton).union
    (isClosed_zero_union_inv_succ.prod isClosed_Icc)

/-- The planar comb set $\mathcal{C} \subseteq \mathbb{R}^2$ is compact. -/
theorem isCompact_planarCombSet : IsCompact planarCombSet :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_planarCombSet
    planarCombSet_subset_Icc_prod_Icc

/-- The **planar comb space** $\mathcal{C} \subseteq \mathbb{R}^2$, equipped with the subspace
topology. -/
abbrev PlanarCombSpace : Type := ↥planarCombSet

namespace PlanarCombSpace

/-- The origin $(0, 0) \in \mathcal{C}$ at the corner of the base of the planar comb space. -/
def zeroZero : PlanarCombSpace :=
  ⟨(0, 0), mem_planarCombSet_iff.mpr (.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩)⟩

/-- The top accumulation point $(0, 1) \in \mathcal{C}$ of the vertical teeth of the planar comb
space, at which local path-connectedness and local simple connectivity fail. -/
def zeroOne : PlanarCombSpace :=
  ⟨(0, 1), mem_planarCombSet_iff.mpr (.inr (.inl ⟨rfl, zero_le_one, le_rfl⟩))⟩

/-- The top endpoint $(\frac{1}{n+1}, 1) \in \mathcal{C}$ of the $n$-th tooth of the planar comb
space. -/
def toothTop (n : ℕ) : PlanarCombSpace :=
  ⟨(1 / ((n : ℝ) + 1), 1), mem_planarCombSet_iff.mpr (.inr (.inr ⟨n, rfl, zero_le_one, le_rfl⟩))⟩

/-- Coercion of `zeroZero` to $\mathbb{R}^2$. -/
@[simp, grind =]
theorem coe_zeroZero : (zeroZero : ℝ × ℝ) = (0, 0) :=
  rfl

/-- Coercion of `zeroOne` to $\mathbb{R}^2$. -/
@[simp, grind =]
theorem coe_zeroOne : (zeroOne : ℝ × ℝ) = (0, 1) :=
  rfl

/-- Coercion of `toothTop n` to $\mathbb{R}^2$. -/
@[simp, grind =]
theorem coe_toothTop (n : ℕ) : (toothTop n : ℝ × ℝ) = (1 / ((n : ℝ) + 1), 1) :=
  rfl

/-- The planar comb space is compact. -/
instance instCompactSpace : CompactSpace PlanarCombSpace :=
  isCompact_iff_compactSpace.mp isCompact_planarCombSet

/-- The planar comb space is nonempty. -/
instance instNonempty : Nonempty PlanarCombSpace :=
  ⟨zeroZero⟩

/-- The planar comb space is nontrivial, since $(0, 0) \ne (0, 1)$. -/
instance instNontrivial : Nontrivial PlanarCombSpace :=
  ⟨⟨zeroZero, zeroOne, fun h ↦ by
    have := congrArg (fun p : PlanarCombSpace ↦ p.val.2) h
    norm_num [zeroZero, zeroOne] at this⟩⟩

/-- The planar comb space is a Hausdorff ($T_2$) topological space. -/
instance instT2Space : T2Space PlanarCombSpace :=
  inferInstance

/-- The continuous retraction of the planar comb space onto its horizontal base
$[0, 1] \times \{0\}$, given by $(x, y) \mapsto (x, 0)$. -/
def baseProjection : C(PlanarCombSpace, PlanarCombSpace) where
  toFun p := ⟨(p.val.1, 0), by
    rcases mem_planarCombSet_iff.mp p.property with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨n, hx, _⟩
    · exact mem_planarCombSet_iff.mpr (.inl ⟨hx, rfl⟩)
    · exact mem_planarCombSet_iff.mpr (.inl ⟨⟨hx.ge, hx.trans_le zero_le_one⟩, rfl⟩)
    · refine mem_planarCombSet_iff.mpr (.inl ⟨⟨by rw [hx]; positivity, ?_⟩, rfl⟩)
      rw [hx]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  continuous_toFun := by fun_prop

/-- Coercion of `baseProjection p` to $\mathbb{R}^2$. -/
@[simp, grind =]
theorem coe_baseProjection (p : PlanarCombSpace) :
    (baseProjection p : ℝ × ℝ) = (p.val.1, 0) :=
  rfl

/-- First stage of the straight-line contraction of the planar comb space: sliding every vertical
tooth downward into the base $[0, 1] \times \{0\}$ via $(t, (x, y)) \mapsto (x, (1 - t) y)$. -/
def homotopyToBase : (ContinuousMap.id PlanarCombSpace).Homotopy baseProjection where
  toFun tp := ⟨(tp.2.val.1, (1 - (tp.1 : ℝ)) * tp.2.val.2), by
    have ht0 : 0 ≤ 1 - (tp.1 : ℝ) := unitInterval.one_sub_nonneg tp.1
    have ht1 : 1 - (tp.1 : ℝ) ≤ 1 := sub_le_self 1 tp.1.property.1
    rcases mem_planarCombSet_iff.mp tp.2.property with ⟨hx, hy⟩ | ⟨hx, hy0, hy1⟩ | ⟨n, hx, hy0, hy1⟩
    · exact mem_planarCombSet_iff.mpr (.inl ⟨hx, by simp [hy]⟩)
    · exact mem_planarCombSet_iff.mpr (.inr (.inl
        ⟨hx, mul_nonneg ht0 hy0, by nlinarith⟩))
    · exact mem_planarCombSet_iff.mpr (.inr (.inr
        ⟨n, hx, mul_nonneg ht0 hy0, by nlinarith⟩))⟩
  continuous_toFun := by fun_prop
  map_zero_left p := by ext <;> simp
  map_one_left p := by ext <;> simp

/-- Second stage of the straight-line contraction of the planar comb space: contracting the base
$[0, 1] \times \{0\}$ to $(0, 0)$ via $(t, (x, y)) \mapsto ((1 - t) x, 0)$. -/
def homotopyBaseToZeroZero :
    baseProjection.Homotopy (ContinuousMap.const PlanarCombSpace zeroZero) where
  toFun tp := ⟨((1 - (tp.1 : ℝ)) * tp.2.val.1, 0), by
    have ht0 : 0 ≤ 1 - (tp.1 : ℝ) := unitInterval.one_sub_nonneg tp.1
    have ht1 : 1 - (tp.1 : ℝ) ≤ 1 := sub_le_self 1 tp.1.property.1
    have hx : 0 ≤ tp.2.val.1 ∧ tp.2.val.1 ≤ 1 := by
      rcases mem_planarCombSet_iff.mp tp.2.property with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨n, hx, _⟩
      · exact hx
      · exact ⟨hx.ge, hx.trans_le zero_le_one⟩
      · refine ⟨by rw [hx]; positivity, ?_⟩
        rw [hx]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact mem_planarCombSet_iff.mpr (.inl
      ⟨⟨mul_nonneg ht0 hx.1, by nlinarith⟩, rfl⟩)⟩
  continuous_toFun := by fun_prop
  map_zero_left p := by ext <;> simp [baseProjection]
  map_one_left p := by ext <;> simp [zeroZero]

/-- The planar comb space is contractible. -/
instance instContractibleSpace : ContractibleSpace PlanarCombSpace :=
  (contractible_iff_id_nullhomotopic PlanarCombSpace).mpr
    ⟨zeroZero, ⟨homotopyToBase.trans homotopyBaseToZeroZero⟩⟩

/-- The planar comb space is path-connected. -/
instance instPathConnectedSpace : PathConnectedSpace PlanarCombSpace :=
  inferInstance

/-- The planar comb space is simply connected. -/
instance instSimplyConnectedSpace : SimplyConnectedSpace PlanarCombSpace :=
  inferInstance

/-- The planar comb space is semilocally simply connected. -/
instance instSemilocallySimplyConnectedSpace : SemilocallySimplyConnectedSpace PlanarCombSpace :=
  inferInstance

/-- The sequence of tooth endpoints `toothTop n` $= (\frac{1}{n + 1}, 1)$ converges to
`zeroOne` $= (0, 1)$ in the planar comb space as $n \to \infty$. -/
theorem tendsto_toothTop_zeroOne : Tendsto toothTop atTop (𝓝 zeroOne) := by
  rw [tendsto_subtype_rng, Prod.tendsto_iff]
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds⟩

/-- Any point of the planar comb space with positive second coordinate lies on the vertical axis
$x = 0$ or on one of the vertical teeth $x = \frac{1}{n + 1}$. -/
theorem fst_eq_zero_or_exists_of_snd_pos (p : PlanarCombSpace) (hp : 0 < p.val.2) :
    p.val.1 = 0 ∨ ∃ n : ℕ, p.val.1 = 1 / ((n : ℝ) + 1) := by
  rcases mem_planarCombSet_iff.mp p.property with ⟨_, hy⟩ | ⟨hx, _⟩ | ⟨n, hx, _⟩
  · linarith
  · exact .inl hx
  · exact .inr ⟨n, hx⟩

/-- The upper half $\{p \in \mathcal{C} \mid p_2 > 1/2\}$ is an open neighbourhood of $(0, 1)$ in
the planar comb space. -/
theorem upperHalf_mem_nhds_zeroOne :
    {p : PlanarCombSpace | (1 / 2 : ℝ) < p.val.2} ∈ 𝓝 zeroOne := by
  refine IsOpen.mem_nhds ?_ ?_
  · exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtypeVal)
  · simp [zeroOne]
    norm_num

/-- No path-connected neighbourhood $U \in \mathcal{N}_{\mathcal{C}}(0, 1)$ of $(0, 1)$ in the
planar comb space is contained in $\{p \in \mathcal{C} \mid p_2 > 1/2\}$. -/
theorem not_isPathConnected_subset_snd_gt_half {U : Set PlanarCombSpace}
    (hU : U ∈ 𝓝 zeroOne) (hpc : IsPathConnected U)
    (hsub : U ⊆ {p : PlanarCombSpace | (1 / 2 : ℝ) < p.val.2}) : False := by
  obtain ⟨n, hn⟩ := (tendsto_toothTop_zeroOne.eventually hU).exists
  have h01 : zeroOne ∈ U := mem_of_mem_nhds hU
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ h01 _ hn
  let f : ℝ → ℝ := fun t ↦ (γ (Set.projIcc 0 1 zero_le_one t)).val.1
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = 0 := by
    have hproj0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Set.projIcc_left zero_le_one
    dsimp [f]
    rw [hproj0, γ.source]
    rfl
  have hf1 : f 1 = 1 / ((n : ℝ) + 1) := by
    have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Set.projIcc_right zero_le_one
    dsimp [f]
    rw [hproj1, γ.target]
    rfl
  have hmid : 2 / (2 * (n : ℝ) + 3) ∈ Set.Icc (f 0) (f 1) := by
    rw [hf0, hf1, Set.mem_Icc]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hmid
  let s₀ : unitInterval := ⟨t₀, ht₀⟩
  have hs₀ : (γ s₀).val.1 = 2 / (2 * (n : ℝ) + 3) := by
    simpa [f, s₀, Set.projIcc_of_mem zero_le_one ht₀] using hft₀
  have hypos : 0 < (γ s₀).val.2 := by
    have := hsub (hγ s₀)
    rw [Set.mem_ofPred_eq] at this
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases fst_eq_zero_or_exists_of_snd_pos (γ s₀) hypos with hx0 | ⟨k, hxk⟩
  · have : (0 : ℝ) < 2 / (2 * (n : ℝ) + 3) := by positivity
    linarith
  · rw [hs₀] at hxk
    have h1 : 2 * ((k : ℝ) + 1) = 2 * (n : ℝ) + 3 := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hnpos : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
      have := (div_eq_div_iff hnpos.ne' hkpos.ne').mp hxk
      linarith
    have h2 : (2 : ℤ) * ((k : ℤ) + 1) = 2 * (n : ℤ) + 3 := by exact_mod_cast h1
    omega

/-- The planar comb space is not locally simply connected at $(0, 1)$. -/
theorem not_locallySimplyConnectedAt_zeroOne : ¬ LocallySimplyConnectedAt zeroOne := by
  intro hlsc
  obtain ⟨U, ⟨hU, hpc⟩, hsub⟩ :=
    hlsc.hasBasis_isPathConnected.mem_iff.mp upperHalf_mem_nhds_zeroOne
  exact not_isPathConnected_subset_snd_gt_half hU hpc hsub

/-- The planar comb space is not locally simply connected on `Set.univ`. -/
theorem not_locallySimplyConnectedOn_univ :
    ¬ LocallySimplyConnectedOn (Set.univ : Set PlanarCombSpace) :=
  fun h ↦ not_locallySimplyConnectedAt_zeroOne (h.at (Set.mem_univ zeroOne))

/-- The planar comb space is not locally path-connected. -/
theorem not_locallyPathConnectedSpace : ¬ LocallyPathConnectedSpace PlanarCombSpace := by
  intro hlpc
  obtain ⟨U, ⟨hU, hpc⟩, hsub⟩ :=
    (path_connected_basis zeroOne).mem_iff.mp upperHalf_mem_nhds_zeroOne
  exact not_isPathConnected_subset_snd_gt_half hU hpc hsub

/-- The planar comb space is not locally simply connected. -/
theorem not_locallySimplyConnectedSpace : ¬ LocallySimplyConnectedSpace PlanarCombSpace :=
  fun h ↦ not_locallySimplyConnectedAt_zeroOne (h.locallySimplyConnectedAt zeroOne)

/-- Witness that the planar comb space is semilocally simply connected yet not locally simply
connected. -/
theorem planarCombSpace_semilocally_and_not_locallySimplyConnected :
    SemilocallySimplyConnectedSpace PlanarCombSpace ∧
      ¬ LocallySimplyConnectedSpace PlanarCombSpace :=
  TauCeti.semilocallySimplyConnectedSpace_and_not_locallySimplyConnectedSpace
    not_locallyPathConnectedSpace

end PlanarCombSpace

end TauCeti

end
