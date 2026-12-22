module

public import PaperLib.Topology.Constructions.Quotient.GeometricQuotient
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Equivariant Kuratowski Separation, Invariant Urysohn Functions, and Maximal Orbit Types

This module develops invariant subsets and invariant maps under scalar actions, invariance of
Boolean and topological operations under group actions, the equivariant Whyburn--Kuratowski clopen
separation and compact partition theorems, open bounded $G$-invariant separating neighborhoods in
isometric pseudo-metric and metric $G$-spaces, the explicit distance-ratio invariant Urysohn cutoff
function, and orbit types under subgroup conjugation with exact isotropy preservation at maximal
orbit types in a subset.

## Main declarations

- `MulAction.IsInvariantSet.smul_set_eq`, `MulAction.isInvariantSet_iff_smul_set_eq`: pointwise
  set-translation characterization $g \cdot K = K$ of `PaperLib.MulAction.IsInvariantSet`
  (extending `PaperLib.Topology.Constructions.Quotient.GeometricQuotient`).
- `TopologicalSpace.exists_clopen_disjoint_connectedComponentIn`,
  `TopologicalSpace.exists_invariant_compact_partition_disjoint_connectedComponentIn`,
  `TopologicalSpace.exists_invariant_compact_partition_of_no_connecting_component`: Kuratowski
  clopen separation of connected components in compact Hausdorff spaces and equivariant compact
  partitions under compact topological group actions.
- `Metric.equivariant_kuratowski_separation`, `Metric.equivariant_kuratowski_lemma`,
  `Metric.exists_disjoint_invariant_open_of_isClosed`,
  `Metric.equivariant_kuratowski_two_set_lemma`: single-component and two-set equivariant
  Kuratowski neighborhood separation theorems in isometric pseudo-metric and metric $G$-spaces.
- `Metric.invariantUrysohn`, `Metric.invariantUrysohn_eq_one_of_mem`,
  `Metric.invariantUrysohn_eq_zero_of_mem`, `Metric.invariantUrysohn_mem_Icc`,
  `Metric.continuous_invariantUrysohn`, `Metric.isInvariantMap_invariantUrysohn`: piecewise
  infimal-distance-ratio Urysohn function taking values in $[0, 1]$, continuous and separating on
  disjoint closed sets, and $G$-invariant on isometric $G$-spaces, together with positive and
  negative reflection witnesses on $\mathbb{R}$ under $\mathbb{Z}^\times$.
- `MulAction.OrbitType`, `MulAction.OrbitType.mk`, `MulAction.orbitTypesInSet`,
  `MulAction.maximalOrbitTypesInSet`, `MulAction.stabilizer_eq_of_mem_maximalOrbitTypesInSet`:
  conjugacy classes of subgroups ordered by subconjugacy, maximal orbit types occurring in a
  subset, positive and negative reflection witnesses on $\mathbb{R}$ under $\mathbb{Z}^\times$, and
  exact stabilizer equality $G_x = H$ at points of $S \cap X^H$ when $(H)$ is maximal in $S$.
-/

@[expose] public section

open scoped Pointwise

namespace MulAction

section PointwiseSetInvariance

open PaperLib.MulAction (IsInvariantSet)

variable {G X : Type*} [Group G] [MulAction G X]

/-- For a $G$-invariant subset $K \subseteq X$ under a group action, left translation by any
$g \in G$ fixes $K$ setwise ($g \cdot K = K$). -/
lemma IsInvariantSet.smul_set_eq {K : Set X} (hK : IsInvariantSet G K) (g : G) : g • K = K :=
  Set.Subset.antisymm (fun _ ⟨_, hy, h⟩ ↦ h ▸ hK g hy)
    (fun x hx ↦ ⟨g⁻¹ • x, hK g⁻¹ hx, smul_inv_smul g x⟩)

/-- A subset $K \subseteq X$ is $G$-invariant under a group action if and only if $g \cdot K = K$
for every $g \in G$. -/
lemma isInvariantSet_iff_smul_set_eq {K : Set X} :
    IsInvariantSet G K ↔ ∀ g : G, g • K = K := by
  refine ⟨IsInvariantSet.smul_set_eq, fun h g _ hx ↦ ?_⟩
  rw [← h g]
  exact Set.smul_mem_smul_set hx

end PointwiseSetInvariance

end MulAction

namespace TopologicalSpace

section KuratowskiPartition

/-- Kuratowski clopen separation in a compact Hausdorff subspace: for any compact subset
$K \subseteq X$ of a Hausdorff ($T_2$) space $X$, any point $x_0 \in K$, and any closed subset
$A \subseteq X$ disjoint from the connected component $\mathscr{C}$ of $x_0$ in $K$, there exists a
clopen subset $U \subseteq K$ (in the subspace topology) whose ambient image contains $\mathscr{C}$
and is disjoint from $A$. -/
theorem exists_clopen_disjoint_connectedComponentIn {X : Type*} [TopologicalSpace X] [T2Space X]
    {K A : Set X} (hK : IsCompact K) (hA_closed : IsClosed A)
    {x₀ : X} (hx₀ : x₀ ∈ K) (hdisj : Disjoint (connectedComponentIn K x₀) A) :
    ∃ U : Set K, IsClopen U ∧
      connectedComponentIn K x₀ ⊆ Subtype.val '' U ∧ Disjoint (Subtype.val '' U) A := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let y₀ : K := ⟨x₀, hx₀⟩
  let A' : Set K := Subtype.val ⁻¹' A
  have hA'_closed : IsClosed A' := hA_closed.preimage continuous_subtypeVal
  have hdisj' : Disjoint (connectedComponent y₀) A' := by
    rw [Set.disjoint_left]
    intro z hz hzA
    exact Set.disjoint_left.mp hdisj
      ((connectedComponentIn_eq_image hx₀).symm ▸ ⟨z, hz, rfl⟩) hzA
  rw [connectedComponent_eq_iInter_isClopen y₀] at hdisj'
  let ι := {Z : Set K // IsClopen Z ∧ y₀ ∈ Z}
  rcases hA'_closed.isCompact.elim_finite_subfamily_closed
    (fun i : ι ↦ i.val) (fun i ↦ i.property.1.isClosed) hdisj'.symm with ⟨s, hs⟩
  let U : Set K := ⋂ i ∈ s, i.val
  have hU_clopen : IsClopen U := isClopen_biInter_finset fun i _ ↦ i.property.1
  have hy₀_U : y₀ ∈ U := Set.mem_iInter₂.mpr fun i _ ↦ i.property.2
  refine ⟨U, hU_clopen, ?_, ?_⟩
  · rw [connectedComponentIn_eq_image hx₀]
    exact Set.image_mono (hU_clopen.connectedComponent_subset hy₀_U)
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hzU, rfl⟩ hzA
    exact Set.disjoint_left.mp hs hzA hzU

private lemma isOpen_preimage_smul_saturation_of_isOpen {G X : Type*} [Group G]
    [TopologicalSpace X] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]
    {K : Set X} (hK_inv : PaperLib.MulAction.IsInvariantSet G K) {U : Set K}
    (hU_open : IsOpen U) :
    IsOpen (Subtype.val ⁻¹'
      ((fun p : G × X ↦ p.1 • p.2) '' (Set.univ ×ˢ (Subtype.val '' U))) : Set K) := by
  have heq : (Subtype.val ⁻¹'
      ((fun p : G × X ↦ p.1 • p.2) '' (Set.univ ×ˢ (Subtype.val '' U))) : Set K) =
      ⋃ g : G, (fun z : K ↦ (⟨g⁻¹ • z.val, hK_inv g⁻¹ z.property⟩ : K)) ⁻¹' U := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_prod,
      Set.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨g, _, ⟨w, hwU, rfl⟩, hgy⟩
      have hw : (⟨g⁻¹ • z.val, hK_inv g⁻¹ z.property⟩ : K) = w := by ext; simp [← hgy]
      exact ⟨g, hw ▸ hwU⟩
    · rintro ⟨g, hgU⟩
      exact ⟨g, g⁻¹ • z.val, ⟨⟨g⁻¹ • z.val, hK_inv g⁻¹ z.property⟩, hgU, rfl⟩,
        smul_inv_smul g z.val⟩
  rw [heq]
  exact isOpen_iUnion fun g ↦ hU_open.preimage <|
    Continuous.subtype_mk ((continuous_const_smul g⁻¹).comp continuous_subtypeVal) _

private lemma isCompact_sdiff_of_isOpen_preimage {X : Type*} [TopologicalSpace X]
    {K K₁ : Set X} (hK : IsCompact K) (hK₁_open : IsOpen (Subtype.val ⁻¹' K₁ : Set K)) :
    IsCompact (K \ K₁) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h_eq : K \ K₁ = Subtype.val '' (Subtype.val ⁻¹' K₁ : Set K)ᶜ := by ext; simp
  exact h_eq ▸ hK₁_open.isClosed_compl.isCompact.image continuous_subtypeVal

/-- Equivariant Kuratowski compact partition: if $G$ is a compact topological group acting
continuously on a Hausdorff ($T_2$) space $X$, $K \subseteq X$ is compact and $G$-invariant,
$x_0 \in K$, and $A \subseteq K$ is closed, $G$-invariant, and disjoint from the connected component
$\mathscr{C}$ of $x_0$ in $K$, then $K$ decomposes into disjoint compact $G$-invariant subsets
$K_1, K_2$ with $K_1 \cup K_2 = K$, $\mathscr{C} \subseteq K_1$, and $A \subseteq K_2$. -/
theorem exists_invariant_compact_partition_disjoint_connectedComponentIn
    {G X : Type*} [Group G] [TopologicalSpace X] [T2Space X] [TopologicalSpace G] [CompactSpace G]
    [MulAction G X] [ContinuousSMul G X]
    {K A : Set X} (hK : IsCompact K) (hK_inv : PaperLib.MulAction.IsInvariantSet G K)
    (hA_sub : A ⊆ K) (hA_closed : IsClosed A) (hA_inv : PaperLib.MulAction.IsInvariantSet G A)
    {x₀ : X} (hx₀ : x₀ ∈ K) (hdisj : Disjoint (connectedComponentIn K x₀) A) :
    ∃ K₁ K₂ : Set X,
      IsCompact K₁ ∧ IsCompact K₂ ∧
      PaperLib.MulAction.IsInvariantSet G K₁ ∧ PaperLib.MulAction.IsInvariantSet G K₂ ∧
      Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = K ∧
      connectedComponentIn K x₀ ⊆ K₁ ∧ A ⊆ K₂ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rcases exists_clopen_disjoint_connectedComponentIn hK hA_closed hx₀ hdisj with
    ⟨U, hU_clopen, hC_sub, hU_disj⟩
  let W₀ : Set X := Subtype.val '' U
  have hW₀_compact : IsCompact W₀ := hU_clopen.isClosed.isCompact.image continuous_subtypeVal
  let K₁ : Set X := (fun p : G × X ↦ p.1 • p.2) '' (Set.univ ×ˢ W₀)
  let K₂ : Set X := K \ K₁
  have hK₁_sub : K₁ ⊆ K := by
    rintro _ ⟨⟨g, _⟩, ⟨_, z, _, rfl⟩, rfl⟩
    exact hK_inv g z.property
  have hK₁_inv : PaperLib.MulAction.IsInvariantSet G K₁ := by
    rintro g _ ⟨⟨h, y⟩, ⟨_, hyW⟩, rfl⟩
    exact ⟨⟨g * h, y⟩, ⟨trivial, hyW⟩, mul_smul g h y⟩
  have hA_K₂ : A ⊆ K₂ := by
    intro a ha
    refine ⟨hA_sub ha, ?_⟩
    rintro ⟨⟨g, _⟩, ⟨_, hyW⟩, rfl⟩
    exact Set.disjoint_left.mp hU_disj hyW (by simpa using hA_inv g⁻¹ ha)
  exact ⟨K₁, K₂, (isCompact_univ.prod hW₀_compact).image continuous_smul,
    isCompact_sdiff_of_isOpen_preimage hK
      (isOpen_preimage_smul_saturation_of_isOpen hK_inv hU_clopen.isOpen),
    hK₁_inv, hK_inv.diff hK₁_inv, disjoint_sdiff_self_right, Set.union_sdiff_cancel hK₁_sub,
    fun x hx ↦ ⟨⟨1, x⟩, ⟨trivial, hC_sub hx⟩, one_smul G x⟩, hA_K₂⟩

private lemma eq_inter_compl_of_disjoint_union {X : Type*} {K K₁ K₂ : Set X}
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K) : K₁ = K ∩ K₂ᶜ := by
  ext y
  have hK_eq : K = K₁ ∪ K₂ := hunion.symm
  refine ⟨fun hy ↦ ⟨hK_eq ▸ Or.inl hy,
    fun hy2 ↦ Set.disjoint_left.mp hdisj hy hy2⟩, ?_⟩
  rintro ⟨hyK, hyU⟩
  rcases hK_eq ▸ hyK with hy1 | hy2
  · exact hy1
  · exact False.elim (hyU hy2)

private lemma isClosed_sdiff_biUnion_of_eq_inter_open {X ι : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsClosed K) {K₁f Uf : ι → Set X} (s : Finset ι)
    (hUf_open : ∀ x, IsOpen (Uf x)) (hK₁_eq : ∀ x, K₁f x = K ∩ Uf x) :
    IsClosed (K \ ⋃ x ∈ s, K₁f x) := by
  have heq : (K \ ⋃ x ∈ s, K₁f x) = K ∩ (⋃ x ∈ s, Uf x)ᶜ := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, not_exists]
    refine ⟨fun ⟨hyK, hnot⟩ ↦ ⟨hyK,
        fun x hxs hyU ↦ hnot x hxs ((hK₁_eq x).symm ▸ ⟨hyK, hyU⟩)⟩,
      fun ⟨hyK, hnot⟩ ↦ ⟨hyK, fun x hxs hy1 ↦ hnot x hxs ((hK₁_eq x ▸ hy1).2)⟩⟩
  exact heq ▸ hK.inter (isOpen_biUnion fun x _ ↦ hUf_open x).isClosed_compl

/-- Two-set equivariant compact partition: if $G$ is a compact topological group acting continuously
on a Hausdorff ($T_2$) space $X$, $K \subseteq X$ is compact and $G$-invariant, and
$A_0, A_1 \subseteq K$ are closed subsets with $A_1$ $G$-invariant such that no connected component
of $K$ intersects both $A_0$ and $A_1$, then $K$ partitions into disjoint compact $G$-invariant
subsets $K_0, K_1$ with $K_0 \cup K_1 = K$, $A_0 \subseteq K_0$, and $A_1 \subseteq K_1$. -/
theorem exists_invariant_compact_partition_of_no_connecting_component
    {G X : Type*} [Group G] [TopologicalSpace X] [T2Space X] [TopologicalSpace G] [CompactSpace G]
    [MulAction G X] [ContinuousSMul G X]
    {K A₀ A₁ : Set X} (hK : IsCompact K) (hK_inv : PaperLib.MulAction.IsInvariantSet G K)
    (hA₀_sub : A₀ ⊆ K) (hA₀_closed : IsClosed A₀) (hA₁_sub : A₁ ⊆ K)
    (hA₁_closed : IsClosed A₁) (hA₁_inv : PaperLib.MulAction.IsInvariantSet G A₁)
    (hno_conn : ∀ x ∈ A₀, Disjoint (connectedComponentIn K x) A₁) :
    ∃ K₀ K₁ : Set X,
      IsCompact K₀ ∧ IsCompact K₁ ∧
      PaperLib.MulAction.IsInvariantSet G K₀ ∧ PaperLib.MulAction.IsInvariantSet G K₁ ∧
      Disjoint K₀ K₁ ∧ K₀ ∪ K₁ = K ∧ A₀ ⊆ K₀ ∧ A₁ ⊆ K₁ := by
  classical
  have hpoint : ∀ x : A₀, ∃ K₁x K₂x : Set X,
      IsCompact K₁x ∧ IsCompact K₂x ∧
      PaperLib.MulAction.IsInvariantSet G K₁x ∧ PaperLib.MulAction.IsInvariantSet G K₂x ∧
      Disjoint K₁x K₂x ∧ K₁x ∪ K₂x = K ∧
      connectedComponentIn K x.val ⊆ K₁x ∧ A₁ ⊆ K₂x :=
    fun x ↦ exists_invariant_compact_partition_disjoint_connectedComponentIn hK hK_inv
      hA₁_sub hA₁_closed hA₁_inv (hA₀_sub x.property) (hno_conn x.val x.property)
  choose K₁f K₂f hK₁_comp hK₂_comp hK₁_inv _ hdisj hunion hC_sub hA₁_K₂ using hpoint
  let Uf : A₀ → Set X := fun x ↦ (K₂f x)ᶜ
  have hUf_open : ∀ x : A₀, IsOpen (Uf x) := fun x ↦ (hK₂_comp x).isClosed.isOpen_compl
  have hK₁_eq : ∀ x : A₀, K₁f x = K ∩ Uf x :=
    fun x ↦ eq_inter_compl_of_disjoint_union (hdisj x) (hunion x)
  have hcov : A₀ ⊆ ⋃ x : A₀, Uf x := fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩,
    ((hK₁_eq ⟨y, hy⟩).subset
      (hC_sub ⟨y, hy⟩ (mem_connectedComponentIn (hA₀_sub hy)))).2⟩
  rcases (hK.of_isClosed_subset hA₀_closed hA₀_sub).elim_finite_subcover Uf hUf_open hcov with
    ⟨s, hs⟩
  let K₀ : Set X := ⋃ x ∈ s, K₁f x
  let K₁ : Set X := K \ K₀
  have hK₀_sub : K₀ ⊆ K :=
    Set.iUnion₂_subset fun x _ ↦ (hunion x) ▸ Set.subset_union_left
  have hK₀_inv : PaperLib.MulAction.IsInvariantSet G K₀ := fun g _ hy ↦ by
    rcases Set.mem_iUnion₂.mp hy with ⟨x, hxs, hyx⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hxs, hK₁_inv x g hyx⟩
  have hK₁_comp' : IsCompact K₁ := hK.of_isClosed_subset
    (isClosed_sdiff_biUnion_of_eq_inter_open hK.isClosed s hUf_open hK₁_eq) Set.sdiff_subset
  have hA₀_K₀ : A₀ ⊆ K₀ := fun y hy ↦ by
    rcases Set.mem_iUnion₂.mp (hs hy) with ⟨x, hxs, hyUx⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hxs, (hK₁_eq x).symm ▸ ⟨hA₀_sub hy, hyUx⟩⟩
  have hA₁_K₁ : A₁ ⊆ K₁ := fun y hy ↦ ⟨hA₁_sub hy, fun hy₀ ↦ by
    rcases Set.mem_iUnion₂.mp hy₀ with ⟨x, _, hy1⟩
    exact Set.disjoint_left.mp (hdisj x) hy1 (hA₁_K₂ x hy)⟩
  exact ⟨K₀, K₁, s.isCompact_biUnion fun x _ ↦ hK₁_comp x, hK₁_comp',
    hK₀_inv, hK_inv.diff hK₀_inv, disjoint_sdiff_self_right,
    Set.union_sdiff_cancel hK₀_sub, hA₀_K₀, hA₁_K₁⟩

end KuratowskiPartition

end TopologicalSpace

namespace Metric

section EquivariantNeighborhoodSeparation

variable {G : Type*} [Group G]

private lemma mem_infEDist_lt_of_mem_of_disjoint_closed {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hB_closed : IsClosed B) (hdisj : Disjoint A B) {x : X} (hx : x ∈ A) :
    infEDist x A < infEDist x B := by
  rw [infEDist_zero_of_mem hx]
  by_contra! hle
  rw [nonpos_iff_eq_zero, ← mem_closure_iff_infEDist_zero, hB_closed.closure_eq] at hle
  exact Set.disjoint_left.mp hdisj hx hle

private lemma isInvariantSet_infEDist_lt {X : Type*} [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] {A B : Set X}
    (hA_inv : PaperLib.MulAction.IsInvariantSet G A)
    (hB_inv : PaperLib.MulAction.IsInvariantSet G B) :
    PaperLib.MulAction.IsInvariantSet G {x : X | infEDist x A < infEDist x B} := by
  intro g x hlt
  rw [Set.mem_ofPred_eq] at hlt ⊢
  rw [← MulAction.IsInvariantSet.smul_set_eq hA_inv g,
    ← MulAction.IsInvariantSet.smul_set_eq hB_inv g, infEDist_smul, infEDist_smul]
  exact hlt

/-- Metric separation of disjoint closed $G$-invariant subsets inside an open bounded $G$-invariant
domain: in a pseudo-metric space $X$ on which $G$ acts by isometries, given disjoint closed
$G$-invariant subsets $K_1, K_2 \subseteq X$ and an open bounded $G$-invariant set
$\Omega \subseteq X$ containing $K_1$, there exists an open bounded $G$-invariant subset
$V \subseteq \Omega$ such that $K_1 \subseteq V$, $\overline{V} \cap K_2 = \emptyset$, and
$\partial V \cap (K_1 \cup K_2) = \emptyset$. -/
theorem equivariant_kuratowski_separation {X : Type*} [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X]
    {K₁ K₂ Ω : Set X} (hK₁_closed : IsClosed K₁) (hK₂_closed : IsClosed K₂)
    (hK₁_inv : PaperLib.MulAction.IsInvariantSet G K₁)
    (hK₂_inv : PaperLib.MulAction.IsInvariantSet G K₂)
    (hdisj : Disjoint K₁ K₂) (hK₁_Ω : K₁ ⊆ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω) :
    ∃ V : Set X,
      V ⊆ Ω ∧ IsOpen V ∧ Bornology.IsBounded V ∧ PaperLib.MulAction.IsInvariantSet G V ∧
      K₁ ⊆ V ∧ Disjoint (closure V) K₂ ∧ Disjoint (frontier V) (K₁ ∪ K₂) := by
  let V : Set X := Ω ∩ {x : X | infEDist x K₁ < infEDist x K₂}
  have hV_open : IsOpen V :=
    hΩ_open.inter (isOpen_lt continuous_infEDist continuous_infEDist)
  have hV_inv : PaperLib.MulAction.IsInvariantSet G V :=
    hΩ_inv.inter (isInvariantSet_infEDist_lt hK₁_inv hK₂_inv)
  have hK₁_V : K₁ ⊆ V := fun x hx ↦
    ⟨hK₁_Ω hx, mem_infEDist_lt_of_mem_of_disjoint_closed hK₂_closed hdisj hx⟩
  have hcl_disj : Disjoint (closure V) K₂ := by
    rw [Set.disjoint_left]
    intro x hxcl hxK₂
    have hle : infEDist x K₁ ≤ infEDist x K₂ :=
      (isClosed_le continuous_infEDist continuous_infEDist).closure_subset_iff.mpr
        (fun y (hy : y ∈ V) ↦ le_of_lt (Set.mem_ofPred_eq ▸ hy.2)) hxcl
    rw [infEDist_zero_of_mem hxK₂, nonpos_iff_eq_zero,
      ← mem_closure_iff_infEDist_zero, hK₁_closed.closure_eq] at hle
    exact Set.disjoint_left.mp hdisj hle hxK₂
  have hfr_disj : Disjoint (frontier V) (K₁ ∪ K₂) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxcl, hxint⟩ (hxK₁ | hxK₂)
    · exact hxint (hV_open.interior_eq.symm ▸ hK₁_V hxK₁)
    · exact Set.disjoint_left.mp hcl_disj hxcl hxK₂
  exact ⟨V, Set.inter_subset_left, hV_open, hΩ_bdd.subset Set.inter_subset_left,
    hV_inv, hK₁_V, hcl_disj, hfr_disj⟩

/-- Equivariant Kuratowski neighborhood lemma: let $X$ be a metric space on which a compact
topological group $G$ acts continuously and by isometries, let $\Omega \subseteq X$ be open,
bounded, and $G$-invariant, and let $K \subseteq \Omega$ be compact and $G$-invariant. For any
$x_0 \in K$ and any closed $G$-invariant subset $A \subseteq K$ disjoint from the connected
component $\mathscr{C}$ of $x_0$ in $K$, there exists an open bounded $G$-invariant neighborhood
$V \subseteq \Omega$ of $\mathscr{C}$ such that $\overline{V} \cap A = \emptyset$ and
$\partial V \cap K = \emptyset$. -/
theorem equivariant_kuratowski_lemma {X : Type*} [MetricSpace X]
    [TopologicalSpace G] [CompactSpace G] [MulAction G X] [ContinuousSMul G X]
    [IsIsometricSMul G X]
    {K A Ω : Set X} (hK : IsCompact K) (hK_inv : PaperLib.MulAction.IsInvariantSet G K)
    (hK_Ω : K ⊆ Ω) (hA_sub : A ⊆ K) (hA_closed : IsClosed A)
    (hA_inv : PaperLib.MulAction.IsInvariantSet G A) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω)
    {x₀ : X} (hx₀ : x₀ ∈ K) (hdisj : Disjoint (connectedComponentIn K x₀) A) :
    ∃ V : Set X,
      V ⊆ Ω ∧ IsOpen V ∧ Bornology.IsBounded V ∧ PaperLib.MulAction.IsInvariantSet G V ∧
      connectedComponentIn K x₀ ⊆ V ∧ Disjoint (closure V) A ∧ Disjoint (frontier V) K := by
  rcases TopologicalSpace.exists_invariant_compact_partition_disjoint_connectedComponentIn
    hK hK_inv hA_sub hA_closed hA_inv hx₀ hdisj with
    ⟨K₁, K₂, hK₁_comp, hK₂_comp, hK₁_inv, hK₂_inv, hK_disj, hK_union, hC_K₁, hA_K₂⟩
  rcases equivariant_kuratowski_separation hK₁_comp.isClosed hK₂_comp.isClosed
    hK₁_inv hK₂_inv hK_disj
    (Set.Subset.trans (hK_union ▸ Set.subset_union_left) hK_Ω) hΩ_open hΩ_bdd hΩ_inv with
    ⟨V, hV_sub, hV_open, hV_bdd, hV_inv, hK₁_V, hcl_K₂, hfr_K⟩
  rw [hK_union] at hfr_K
  exact ⟨V, hV_sub, hV_open, hV_bdd, hV_inv, Set.Subset.trans hC_K₁ hK₁_V,
    hcl_K₂.mono_right hA_K₂, hfr_K⟩

/-- Separation of two disjoint closed $G$-invariant subsets $B_0, B_1$ in an isometric pseudo-metric
$G$-space by disjoint open $G$-invariant neighborhoods $V_0, V_1$. -/
theorem exists_disjoint_invariant_open_of_isClosed {X : Type*} [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X]
    {B₀ B₁ : Set X} (hB₀_closed : IsClosed B₀) (hB₁_closed : IsClosed B₁)
    (hB₀_inv : PaperLib.MulAction.IsInvariantSet G B₀)
    (hB₁_inv : PaperLib.MulAction.IsInvariantSet G B₁) (hdisj : Disjoint B₀ B₁) :
    ∃ V₀ V₁ : Set X,
      IsOpen V₀ ∧ IsOpen V₁ ∧
      PaperLib.MulAction.IsInvariantSet G V₀ ∧ PaperLib.MulAction.IsInvariantSet G V₁ ∧
      Disjoint V₀ V₁ ∧ B₀ ⊆ V₀ ∧ B₁ ⊆ V₁ := by
  let V₀ : Set X := {x : X | infEDist x B₀ < infEDist x B₁}
  let V₁ : Set X := {x : X | infEDist x B₁ < infEDist x B₀}
  refine ⟨V₀, V₁, isOpen_lt continuous_infEDist continuous_infEDist,
    isOpen_lt continuous_infEDist continuous_infEDist,
    isInvariantSet_infEDist_lt hB₀_inv hB₁_inv,
    isInvariantSet_infEDist_lt hB₁_inv hB₀_inv, ?_,
    fun _ hx ↦ mem_infEDist_lt_of_mem_of_disjoint_closed hB₁_closed hdisj hx,
    fun _ hx ↦ mem_infEDist_lt_of_mem_of_disjoint_closed hB₀_closed hdisj.symm hx⟩
  exact Set.disjoint_left.mpr fun _ h0 h1 ↦ lt_asymm (Set.mem_ofPred_eq ▸ h0) h1

/-- Two-set equivariant Kuratowski lemma: let $X$ be a metric space on which a compact topological
group $G$ acts continuously and by isometries, let $B_0, B_1 \subseteq X$ be disjoint closed
$G$-invariant subsets, and let $K \subseteq X$ be a compact $G$-invariant subset such that no
connected component of $K$ intersects both $K \cap B_0$ and $K \cap B_1$. Then there exist disjoint
open $G$-invariant subsets $V_0, V_1 \subseteq X$ such that $B_0 \subseteq V_0$,
$B_1 \subseteq V_1$, and $B_0 \cup B_1 \cup K \subseteq V_0 \cup V_1$. -/
theorem equivariant_kuratowski_two_set_lemma {X : Type*} [MetricSpace X]
    [TopologicalSpace G] [CompactSpace G] [MulAction G X] [ContinuousSMul G X]
    [IsIsometricSMul G X]
    {B₀ B₁ K : Set X} (hB₀_closed : IsClosed B₀) (hB₁_closed : IsClosed B₁)
    (hB₀_inv : PaperLib.MulAction.IsInvariantSet G B₀)
    (hB₁_inv : PaperLib.MulAction.IsInvariantSet G B₁)
    (hB_disj : Disjoint B₀ B₁) (hK : IsCompact K)
    (hK_inv : PaperLib.MulAction.IsInvariantSet G K)
    (hno_conn : ∀ x ∈ K ∩ B₀, Disjoint (connectedComponentIn K x) (K ∩ B₁)) :
    ∃ V₀ V₁ : Set X, IsOpen V₀ ∧ IsOpen V₁ ∧
      PaperLib.MulAction.IsInvariantSet G V₀ ∧ PaperLib.MulAction.IsInvariantSet G V₁ ∧
      Disjoint V₀ V₁ ∧ B₀ ⊆ V₀ ∧ B₁ ⊆ V₁ ∧ B₀ ∪ B₁ ∪ K ⊆ V₀ ∪ V₁ := by
  rcases TopologicalSpace.exists_invariant_compact_partition_of_no_connecting_component hK hK_inv
    Set.inter_subset_left (hK.isClosed.inter hB₀_closed)
    Set.inter_subset_left (hK.isClosed.inter hB₁_closed) (hK_inv.inter hB₁_inv) hno_conn with
    ⟨K₀, K₁, hK₀_comp, hK₁_comp, hK₀_inv, hK₁_inv, hK_disj, hK_union, hB₀_K₀, hB₁_K₁⟩
  have hdisj' : Disjoint (B₀ ∪ K₀) (B₁ ∪ K₁) := by
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨hB_disj, Set.disjoint_left.mpr fun x hxB₀ hxK₁ ↦
      Set.disjoint_left.mp hK_disj (hB₀_K₀ ⟨hK_union ▸ Or.inr hxK₁, hxB₀⟩) hxK₁⟩,
      ⟨Set.disjoint_left.mpr fun x hxK₀ hxB₁ ↦ Set.disjoint_left.mp hK_disj hxK₀
        (hB₁_K₁ ⟨hK_union ▸ Or.inl hxK₀, hxB₁⟩), hK_disj⟩⟩
  rcases exists_disjoint_invariant_open_of_isClosed
    (hB₀_closed.union hK₀_comp.isClosed) (hB₁_closed.union hK₁_comp.isClosed)
    (hB₀_inv.union hK₀_inv) (hB₁_inv.union hK₁_inv) hdisj' with
    ⟨V₀, V₁, hV₀_open, hV₁_open, hV₀_inv, hV₁_inv, hV_disj, hV₀_sub, hV₁_sub⟩
  refine ⟨V₀, V₁, hV₀_open, hV₁_open, hV₀_inv, hV₁_inv, hV_disj,
    Set.Subset.trans Set.subset_union_left hV₀_sub,
    Set.Subset.trans Set.subset_union_left hV₁_sub, ?_⟩
  rintro x ((hxB₀ | hxB₁) | hxK)
  · exact Or.inl (hV₀_sub (Or.inl hxB₀))
  · exact Or.inr (hV₁_sub (Or.inl hxB₁))
  · rcases hK_union ▸ hxK with hxK₀ | hxK₁
    · exact Or.inl (hV₀_sub (Or.inr hxK₀))
    · exact Or.inr (hV₁_sub (Or.inr hxK₁))

end EquivariantNeighborhoodSeparation

section InvariantUrysohnFunction

/-- The invariant distance-ratio Urysohn function $\varphi_{K_0, K_1} : X \to \mathbb{R}$ associated
with subsets $K_0, K_1 \subseteq X$ of a pseudo-metric space $X$, defined piecewise as $1$ when
$K_1 = \emptyset$, $0$ when $K_1 \neq \emptyset$ and $K_0 = \emptyset$, and
$\mathrm{dist}(x, K_1) / (\mathrm{dist}(x, K_0) + \mathrm{dist}(x, K_1))$ when both $K_0$ and $K_1$
are nonempty. -/
noncomputable def invariantUrysohn {X : Type*} [PseudoMetricSpace X]
    (K₀ K₁ : Set X) (x : X) : ℝ := by
  classical
  exact if K₁ = ∅ then 1 else if K₀ = ∅ then 0 else
    infDist x K₁ / (infDist x K₀ + infDist x K₁)

/-- Pointwise piecewise unfolding of `Metric.invariantUrysohn`. -/
lemma invariantUrysohn_def {X : Type*} [PseudoMetricSpace X] (K₀ K₁ : Set X) (x : X)
    [Decidable (K₁ = ∅)] [Decidable (K₀ = ∅)] :
    invariantUrysohn K₀ K₁ x =
      if K₁ = ∅ then 1 else if K₀ = ∅ then 0 else
        infDist x K₁ / (infDist x K₀ + infDist x K₁) := by
  dsimp only [invariantUrysohn]
  split_ifs <;> rfl

/-- When $K_1 = \emptyset$, `Metric.invariantUrysohn` evaluates to $1$ at every point $x \in X$. -/
@[simp, grind =]
lemma invariantUrysohn_empty_right {X : Type*} [PseudoMetricSpace X] (K₀ : Set X) (x : X) :
    invariantUrysohn K₀ ∅ x = 1 := by classical simp [invariantUrysohn_def]

/-- When $K_0 = \emptyset$ and $K_1$ is nonempty, `Metric.invariantUrysohn` evaluates to $0$ at
every point $x \in X$. -/
lemma invariantUrysohn_empty_left {X : Type*} [PseudoMetricSpace X] {K₁ : Set X}
    (hK₁ : K₁.Nonempty) (x : X) : invariantUrysohn ∅ K₁ x = 0 := by
  classical simp [invariantUrysohn_def, Set.ne_empty_iff_nonempty.mpr hK₁]

/-- For nonempty disjoint closed subsets $K_0, K_1 \subseteq X$ of a pseudo-metric space $X$, the
sum of infimal distances $\mathrm{dist}(x, K_0) + \mathrm{dist}(x, K_1)$ is strictly positive at
every point $x \in X$. -/
lemma infDist_add_infDist_pos_of_disjoint {X : Type*} [PseudoMetricSpace X]
    {K₀ K₁ : Set X} (hK₀ : IsClosed K₀) (hK₁ : IsClosed K₁)
    (hK₀_ne : K₀.Nonempty) (hK₁_ne : K₁.Nonempty) (hdisj : Disjoint K₀ K₁) (x : X) :
    0 < infDist x K₀ + infDist x K₁ := by
  have h0 : 0 ≤ infDist x K₀ := infDist_nonneg
  have h1 : 0 ≤ infDist x K₁ := infDist_nonneg
  by_cases hx₀ : x ∈ K₀
  · have hpos₁ : 0 < infDist x K₁ :=
      (hK₁.notMem_iff_infDist_pos hK₁_ne).mp (Set.disjoint_left.mp hdisj hx₀)
    linarith
  · have hpos₀ : 0 < infDist x K₀ := (hK₀.notMem_iff_infDist_pos hK₀_ne).mp hx₀
    linarith

/-- For disjoint closed subsets $K_0, K_1 \subseteq X$, `Metric.invariantUrysohn` evaluates to $1$
at every point $x \in K_0$. -/
lemma invariantUrysohn_eq_one_of_mem {X : Type*} [PseudoMetricSpace X]
    {K₀ K₁ : Set X} (hK₀ : IsClosed K₀) (hK₁ : IsClosed K₁) (hdisj : Disjoint K₀ K₁)
    {x : X} (hx : x ∈ K₀) :
    invariantUrysohn K₀ K₁ x = 1 := by
  classical
  rw [invariantUrysohn_def]
  split_ifs with h₁ h₀
  · rfl
  · exact False.elim (Set.ne_empty_iff_nonempty.mpr ⟨x, hx⟩ h₀)
  · have hd₀ : infDist x K₀ = 0 := infDist_zero_of_mem hx
    have hpos : 0 < infDist x K₀ + infDist x K₁ :=
      infDist_add_infDist_pos_of_disjoint hK₀ hK₁ ⟨x, hx⟩
        (Set.ne_empty_iff_nonempty.mp h₁) hdisj x
    rw [hd₀, zero_add] at hpos ⊢
    exact div_self (ne_of_gt hpos)

/-- At every point $x \in K_1$, `Metric.invariantUrysohn` evaluates to $0$. -/
lemma invariantUrysohn_eq_zero_of_mem {X : Type*} [PseudoMetricSpace X]
    {K₀ K₁ : Set X} {x : X} (hx : x ∈ K₁) :
    invariantUrysohn K₀ K₁ x = 0 := by
  classical
  rw [invariantUrysohn_def]
  split_ifs with h₁
  · exact False.elim (Set.ne_empty_iff_nonempty.mpr ⟨x, hx⟩ h₁)
  · rfl
  · rw [infDist_zero_of_mem hx, zero_div]

/-- For all subsets $K_0, K_1 \subseteq X$ and all $x \in X$, `Metric.invariantUrysohn` is
nonnegative. -/
lemma invariantUrysohn_nonneg {X : Type*} [PseudoMetricSpace X]
    (K₀ K₁ : Set X) (x : X) : 0 ≤ invariantUrysohn K₀ K₁ x := by
  classical
  rw [invariantUrysohn_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg infDist_nonneg (add_nonneg infDist_nonneg infDist_nonneg)

/-- For all subsets $K_0, K_1 \subseteq X$ and all $x \in X$, `Metric.invariantUrysohn` is bounded
above by $1$. -/
lemma invariantUrysohn_le_one {X : Type*} [PseudoMetricSpace X]
    (K₀ K₁ : Set X) (x : X) : invariantUrysohn K₀ K₁ x ≤ 1 := by
  classical
  rw [invariantUrysohn_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · have h0 : 0 ≤ infDist x K₀ := infDist_nonneg
    have h1 : 0 ≤ infDist x K₁ := infDist_nonneg
    exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- For all subsets $K_0, K_1 \subseteq X$ and all $x \in X$, `Metric.invariantUrysohn` takes values
in the unit interval $[0, 1]$. -/
lemma invariantUrysohn_mem_Icc {X : Type*} [PseudoMetricSpace X]
    (K₀ K₁ : Set X) (x : X) : invariantUrysohn K₀ K₁ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨invariantUrysohn_nonneg K₀ K₁ x, invariantUrysohn_le_one K₀ K₁ x⟩

/-- If $K_1$ is closed, $x \notin K_1$, and $K_1 \neq \emptyset \implies K_0 \neq \emptyset$, then
`Metric.invariantUrysohn` is strictly positive at $x$. -/
lemma invariantUrysohn_pos_of_notMem_right {X : Type*} [PseudoMetricSpace X]
    {K₀ K₁ : Set X} (hK₁ : IsClosed K₁) {x : X} (hx : x ∉ K₁)
    (hK₀_ne : K₁.Nonempty → K₀.Nonempty) :
    0 < invariantUrysohn K₀ K₁ x := by
  classical
  rw [invariantUrysohn_def]
  split_ifs with h₁ h₀
  · exact zero_lt_one
  · have hK₁_ne : K₁.Nonempty := Set.ne_empty_iff_nonempty.mp h₁
    exact False.elim (Set.ne_empty_iff_nonempty.mpr (hK₀_ne hK₁_ne) h₀)
  · have hpos₁ : 0 < infDist x K₁ :=
      (hK₁.notMem_iff_infDist_pos (Set.ne_empty_iff_nonempty.mp h₁)).mp hx
    have h0 : 0 ≤ infDist x K₀ := infDist_nonneg
    exact div_pos hpos₁ (by linarith)

/-- If $K_0, K_1 \subseteq X$ are nonempty disjoint closed subsets and $x \notin K_0$, then
`Metric.invariantUrysohn` is strictly less than $1$ at $x$. -/
lemma invariantUrysohn_lt_one_of_notMem_left {X : Type*} [PseudoMetricSpace X]
    {K₀ K₁ : Set X} (hK₀ : IsClosed K₀) (hK₁ : IsClosed K₁)
    (hK₀_ne : K₀.Nonempty) (hK₁_ne : K₁.Nonempty) (hdisj : Disjoint K₀ K₁)
    {x : X} (hx : x ∉ K₀) :
    invariantUrysohn K₀ K₁ x < 1 := by
  classical
  have h₁ : K₁ ≠ ∅ := Set.ne_empty_iff_nonempty.mpr hK₁_ne
  have h₀ : K₀ ≠ ∅ := Set.ne_empty_iff_nonempty.mpr hK₀_ne
  simp only [invariantUrysohn_def, h₁, h₀, ↓reduceIte]
  have hpos₀ : 0 < infDist x K₀ := (hK₀.notMem_iff_infDist_pos hK₀_ne).mp hx
  have hden : 0 < infDist x K₀ + infDist x K₁ :=
    infDist_add_infDist_pos_of_disjoint hK₀ hK₁ hK₀_ne hK₁_ne hdisj x
  exact (div_lt_one hden).mpr (by linarith)

/-- For disjoint closed subsets $K_0, K_1 \subseteq X$ of a pseudo-metric space $X$,
`Metric.invariantUrysohn` is continuous on $X$. -/
lemma continuous_invariantUrysohn {X : Type*} [PseudoMetricSpace X] {K₀ K₁ : Set X}
    (hK₀ : IsClosed K₀) (hK₁ : IsClosed K₁) (hdisj : Disjoint K₀ K₁) :
    Continuous (invariantUrysohn K₀ K₁) := by
  classical
  have hfn : invariantUrysohn K₀ K₁ =
      if K₁ = ∅ then fun _ ↦ 1 else if K₀ = ∅ then fun _ ↦ 0 else
        fun x ↦ infDist x K₁ / (infDist x K₀ + infDist x K₁) := by
    ext x; rw [invariantUrysohn_def]; split_ifs <;> rfl
  rw [hfn]
  split_ifs with h₁ h₀
  · exact continuous_const
  · exact continuous_const
  · refine Continuous.div (continuous_infDist_pt K₁)
      ((continuous_infDist_pt K₀).add (continuous_infDist_pt K₁)) fun x ↦
      ne_of_gt (infDist_add_infDist_pos_of_disjoint hK₀ hK₁
        (Set.ne_empty_iff_nonempty.mp h₀) (Set.ne_empty_iff_nonempty.mp h₁) hdisj x)

/-- If a group $G$ acts by isometries on a pseudo-metric space $X$ and $K_0, K_1 \subseteq X$ are
$G$-invariant subsets, then `Metric.invariantUrysohn` is $G$-invariant. -/
lemma isInvariantMap_invariantUrysohn {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X]
    {K₀ K₁ : Set X} (hK₀_inv : PaperLib.MulAction.IsInvariantSet G K₀)
    (hK₁_inv : PaperLib.MulAction.IsInvariantSet G K₁) :
    PaperLib.MulAction.IsInvariantMap G (invariantUrysohn K₀ K₁) := by
  classical
  intro g x
  have hd₀ : infDist (g • x) K₀ = infDist x K₀ := by
    simp only [infDist]
    nth_rw 1 [← MulAction.IsInvariantSet.smul_set_eq hK₀_inv g]
    rw [infEDist_smul]
  have hd₁ : infDist (g • x) K₁ = infDist x K₁ := by
    simp only [infDist]
    nth_rw 1 [← MulAction.IsInvariantSet.smul_set_eq hK₁_inv g]
    rw [infEDist_smul]
  simp only [invariantUrysohn_def, hd₀, hd₁]

private lemma isIsometricSMul_units_int_real : IsIsometricSMul ℤˣ ℝ where
  isometry_smul u := Isometry.of_dist_eq fun x y ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, Real.dist_eq]
      rw [← neg_sub, abs_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

/-- Under the reflection action of $\mathbb{Z}^\times = \{\pm 1\}$ on $\mathbb{R}$, the singleton
$\{0\}$ is $\mathbb{Z}^\times$-invariant. -/
theorem isInvariantSet_units_int_singleton_zero_real :
    PaperLib.MulAction.IsInvariantSet ℤˣ ({(0 : ℝ)} : Set ℝ) := by rintro g _ rfl; simp

/-- Under the reflection action of $\mathbb{Z}^\times = \{\pm 1\}$ on $\mathbb{R}$, the Urysohn
cutoff function $\varphi_{\{0\}, \{-1, 1\}}$ is $\mathbb{Z}^\times$-invariant. -/
theorem isInvariantMap_units_int_invariantUrysohn_zero_pm_one :
    PaperLib.MulAction.IsInvariantMap ℤˣ
      (invariantUrysohn ({(0 : ℝ)} : Set ℝ) {(-1 : ℝ), 1}) := by
  have : IsIsometricSMul ℤˣ ℝ := isIsometricSMul_units_int_real
  refine isInvariantMap_invariantUrysohn isInvariantSet_units_int_singleton_zero_real ?_
  intro g _ hx
  rcases Int.units_eq_one_or g with rfl | rfl
  · simpa using hx
  · rcases hx with rfl | rfl <;> simp [Units.smul_def]

/-- Under the reflection action of $\mathbb{Z}^\times = \{\pm 1\}$ on $\mathbb{R}$, the unit
interval $[0, 1]$ is not $\mathbb{Z}^\times$-invariant. -/
theorem not_isInvariantSet_units_int_Icc_zero_one_real :
    ¬ PaperLib.MulAction.IsInvariantSet ℤˣ (Set.Icc (0 : ℝ) 1) := by
  intro h
  have hmem : (-1 : ℤˣ) • (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    h (-1 : ℤˣ) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul,
    Set.mem_Icc] at hmem
  linarith

/-- Under the reflection action of $\mathbb{Z}^\times = \{\pm 1\}$ on $\mathbb{R}$, the Urysohn
function $\varphi_{[0, 1], \{-2\}}$ is not $\mathbb{Z}^\times$-invariant. -/
theorem not_isInvariantMap_units_int_invariantUrysohn_Icc_neg_two :
    ¬ PaperLib.MulAction.IsInvariantMap ℤˣ (invariantUrysohn (Set.Icc (0 : ℝ) 1) {(-2 : ℝ)}) := by
  intro h
  have heq : invariantUrysohn (Set.Icc (0 : ℝ) 1) {(-2 : ℝ)} ((-1 : ℤˣ) • (1 : ℝ)) =
      invariantUrysohn (Set.Icc (0 : ℝ) 1) {(-2 : ℝ)} 1 := h (-1 : ℤˣ) 1
  have hsmul : (-1 : ℤˣ) • (1 : ℝ) = -1 := by simp [Units.smul_def]
  rw [hsmul] at heq
  have hdisj : Disjoint (Set.Icc (0 : ℝ) 1) ({(-2 : ℝ)} : Set ℝ) :=
    Set.disjoint_singleton_right.mpr fun hmem ↦ by linarith [hmem.1]
  have h1 : invariantUrysohn (Set.Icc (0 : ℝ) 1) {(-2 : ℝ)} 1 = 1 :=
    invariantUrysohn_eq_one_of_mem isClosed_Icc isClosed_singleton hdisj
      (Set.right_mem_Icc.mpr zero_le_one)
  have hlt : invariantUrysohn (Set.Icc (0 : ℝ) 1) {(-2 : ℝ)} (-1) < 1 :=
    invariantUrysohn_lt_one_of_notMem_left isClosed_Icc isClosed_singleton
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (Set.singleton_nonempty (-2 : ℝ)) hdisj
      (by simp [Set.mem_Icc])
  linarith

end InvariantUrysohnFunction

end Metric

namespace MulAction

section OrbitTypes

/-- An orbit type of a group $G$ is a conjugacy class $(H)$ of subgroups $H \le G$ under the
pointwise conjugation action of `ConjAct G` on `Subgroup G`. -/
def OrbitType (G : Type*) [Group G] : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)

/-- Canonical projection sending a subgroup $H \le G$ to its conjugacy class $(H)$ in
`MulAction.OrbitType G`. -/
def OrbitType.mk {G : Type*} [Group G] (H : Subgroup G) : OrbitType G :=
  Quotient.mk'' H

/-- Explicit quotient constructor unfolding of `MulAction.OrbitType.mk`. -/
lemma OrbitType.mk_def {G : Type*} [Group G] (H : Subgroup G) :
    OrbitType.mk H = Quotient.mk'' H := rfl

/-- Two subgroups represent the same orbit type in `MulAction.OrbitType G` iff they are conjugate
in $G$. -/
@[grind =]
lemma OrbitType.mk_eq_mk_iff {G : Type*} [Group G] {H K : Subgroup G} :
    OrbitType.mk H = OrbitType.mk K ↔ ∃ g : G, ConjAct.toConjAct g • H = K := by
  change (Quotient.mk'' H : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) =
    Quotient.mk'' K ↔ _
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨(ConjAct.ofConjAct g)⁻¹, by
      rw [map_inv, ConjAct.toConjAct_ofConjAct, inv_smul_eq_iff, hg]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(ConjAct.toConjAct g)⁻¹, inv_smul_smul (ConjAct.toConjAct g) H⟩

private lemma orbitType_le_congr {G : Type*} [Group G] {H₁ K₁ H₂ K₂ : Subgroup G}
    (h₁ : MulAction.orbitRel (ConjAct G) (Subgroup G) H₁ H₂)
    (h₂ : MulAction.orbitRel (ConjAct G) (Subgroup G) K₁ K₂) :
    (∃ g : G, ConjAct.toConjAct g • H₁ ≤ K₁) =
      (∃ g : G, ConjAct.toConjAct g • H₂ ≤ K₂) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h₁ h₂
  rcases h₁ with ⟨g₁, rfl⟩
  rcases h₂ with ⟨g₂, rfl⟩
  ext
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(ConjAct.ofConjAct g₂)⁻¹ * g * ConjAct.ofConjAct g₁, ?_⟩
    rw [map_mul, map_mul, map_inv, ConjAct.toConjAct_ofConjAct, ConjAct.toConjAct_ofConjAct,
      mul_smul, mul_smul, Subgroup.pointwise_smul_subset_iff, inv_inv]
    exact hg
  · rintro ⟨g, hg⟩
    refine ⟨ConjAct.ofConjAct g₂ * g * (ConjAct.ofConjAct g₁)⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, ConjAct.toConjAct_ofConjAct, ConjAct.toConjAct_ofConjAct,
      mul_smul, mul_smul, inv_smul_smul, Subgroup.pointwise_smul_le_pointwise_smul_iff]
    exact hg

/-- The subconjugacy relation on `MulAction.OrbitType G`: $(H) \le (K)$ if and only if
$g H g^{-1} \le K$ for some $g \in G$. -/
instance instLEOrbitType (G : Type*) [Group G] : LE (OrbitType G) where
  le o₁ o₂ := Quotient.liftOn₂' o₁ o₂
    (fun H K ↦ ∃ g : G, ConjAct.toConjAct g • H ≤ K)
    (by exact fun _ _ _ _ h₁ h₂ ↦ orbitType_le_congr h₁ h₂)

/-- Subconjugacy characterization between subgroup representatives `OrbitType.mk H` and
`OrbitType.mk K`. -/
@[grind =]
lemma OrbitType.mk_le_mk_iff {G : Type*} [Group G] {H K : Subgroup G} :
    OrbitType.mk H ≤ OrbitType.mk K ↔ ∃ g : G, ConjAct.toConjAct g • H ≤ K := Iff.rfl

/-- Subconjugacy equips `MulAction.OrbitType G` with a canonical preorder structure. -/
instance instPreorderOrbitType (G : Type*) [Group G] : Preorder (OrbitType G) where
  __ := instLEOrbitType G
  le_refl o := Quotient.inductionOn o fun _ ↦ OrbitType.mk_le_mk_iff.mpr ⟨(1 : G), by simp⟩
  le_trans o₁ o₂ o₃ := Quotient.inductionOn₃ o₁ o₂ o₃ fun _ _ _ h₁ h₂ ↦ by
    rcases OrbitType.mk_le_mk_iff.mp h₁ with ⟨g₁, hg₁⟩
    rcases OrbitType.mk_le_mk_iff.mp h₂ with ⟨g₂, hg₂⟩
    refine OrbitType.mk_le_mk_iff.mpr ⟨g₂ * g₁, ?_⟩
    rw [map_mul, mul_smul]
    exact le_trans (Subgroup.map_mono hg₁) hg₂

/-- The conjugacy class $(\{1\})$ of the trivial subgroup is the bottom element of
`MulAction.OrbitType G`. -/
instance instOrderBotOrbitType (G : Type*) [Group G] : OrderBot (OrbitType G) where
  bot := OrbitType.mk ⊥
  bot_le o := Quotient.inductionOn o fun _ ↦ OrbitType.mk_le_mk_iff.mpr ⟨(1 : G), by simp⟩

/-- Definitional unfolding of the bottom element `⊥` in `MulAction.OrbitType G`. -/
lemma OrbitType.bot_def {G : Type*} [Group G] : (⊥ : OrbitType G) = OrbitType.mk ⊥ := rfl

/-- The conjugacy class $(G)$ of the whole group is the top element of `MulAction.OrbitType G`. -/
instance instOrderTopOrbitType (G : Type*) [Group G] : OrderTop (OrbitType G) where
  top := OrbitType.mk ⊤
  le_top o := Quotient.inductionOn o fun _ ↦ OrbitType.mk_le_mk_iff.mpr ⟨(1 : G), le_top⟩

/-- Definitional unfolding of the top element `⊤` in `MulAction.OrbitType G`. -/
lemma OrbitType.top_def {G : Type*} [Group G] : (⊤ : OrbitType G) = OrbitType.mk ⊤ := rfl

/-- When $G$ is a finite group, subconjugacy on `MulAction.OrbitType G` is antisymmetric and hence
defines a partial order. -/
instance instPartialOrderOrbitType (G : Type*) [Group G] [Finite G] :
    PartialOrder (OrbitType G) where
  __ := instPreorderOrbitType G
  le_antisymm o₁ o₂ := Quotient.inductionOn₂ o₁ o₂ fun H K h₁ h₂ ↦ by
    rcases OrbitType.mk_le_mk_iff.mp h₁ with ⟨g₁, hg₁⟩
    rcases OrbitType.mk_le_mk_iff.mp h₂ with ⟨g₂, hg₂⟩
    refine OrbitType.mk_eq_mk_iff.mpr ⟨g₁, ?_⟩
    have hc₁ : Nat.card H = Nat.card ↥(ConjAct.toConjAct g₁ • H) :=
      Nat.card_congr (Subgroup.equivSMul (ConjAct.toConjAct g₁) H).toEquiv
    have hc₂ : Nat.card K = Nat.card ↥(ConjAct.toConjAct g₂ • K) :=
      Nat.card_congr (Subgroup.equivSMul (ConjAct.toConjAct g₂) K).toEquiv
    have hle₂ : Nat.card ↥(ConjAct.toConjAct g₂ • K) ≤ Nat.card H :=
      Subgroup.card_le_of_le hg₂
    exact Subgroup.eq_of_le_of_card_ge hg₁ (by omega)

/-- The set $\Phi(G; S) = \{(G_x) \mid x \in S\}$ of orbit types occurring at points of a subset
$S \subseteq X$ of a $G$-set $X$. -/
def orbitTypesInSet (G : Type*) [Group G] {X : Type*} [MulAction G X]
    (S : Set X) : Set (OrbitType G) :=
  {o | ∃ x ∈ S, OrbitType.mk (stabilizer G x) = o}

/-- Explicit set-builder unfolding of `MulAction.orbitTypesInSet`. -/
lemma orbitTypesInSet_def (G : Type*) [Group G] {X : Type*} [MulAction G X] (S : Set X) :
    orbitTypesInSet G S = {o : OrbitType G | ∃ x ∈ S, OrbitType.mk (stabilizer G x) = o} := rfl

/-- Membership characterization for `MulAction.orbitTypesInSet`. -/
@[grind =]
lemma mem_orbitTypesInSet_iff {G X : Type*} [Group G] [MulAction G X]
    {S : Set X} {o : OrbitType G} :
    o ∈ orbitTypesInSet G S ↔ ∃ x ∈ S, OrbitType.mk (stabilizer G x) = o := Iff.rfl

/-- The set $\mathfrak{M}(G; S)$ of maximal orbit types in $S \subseteq X$, consisting of all
$o \in \Phi(G; S)$ such that every $o' \in \Phi(G; S)$ with $o \le o'$ satisfies $o' = o$. -/
def maximalOrbitTypesInSet (G : Type*) [Group G] {X : Type*} [MulAction G X]
    (S : Set X) : Set (OrbitType G) :=
  {o | o ∈ orbitTypesInSet G S ∧ ∀ o' ∈ orbitTypesInSet G S, o ≤ o' → o' = o}

/-- Explicit set-builder unfolding of `MulAction.maximalOrbitTypesInSet`. -/
lemma maximalOrbitTypesInSet_def (G : Type*) [Group G] {X : Type*} [MulAction G X] (S : Set X) :
    maximalOrbitTypesInSet G S =
      {o | o ∈ orbitTypesInSet G S ∧ ∀ o' ∈ orbitTypesInSet G S, o ≤ o' → o' = o} := rfl

/-- Membership characterization for `MulAction.maximalOrbitTypesInSet`. -/
@[grind =]
lemma mem_maximalOrbitTypesInSet_iff {G X : Type*} [Group G] [MulAction G X]
    {S : Set X} {o : OrbitType G} :
    o ∈ maximalOrbitTypesInSet G S ↔
      o ∈ orbitTypesInSet G S ∧ ∀ o' ∈ orbitTypesInSet G S, o ≤ o' → o' = o := Iff.rfl

/-- Every maximal orbit type in $S$ belongs to the set of orbit types occurring in $S$. -/
lemma maximalOrbitTypesInSet_subset_orbitTypesInSet {G X : Type*} [Group G] [MulAction G X]
    (S : Set X) : maximalOrbitTypesInSet G S ⊆ orbitTypesInSet G S :=
  fun _ ho ↦ ho.1

/-- The set of maximal orbit types in the empty subset $\emptyset \subseteq X$ is empty. -/
@[simp]
lemma maximalOrbitTypesInSet_empty (G : Type*) [Group G] {X : Type*} [MulAction G X] :
    maximalOrbitTypesInSet G (∅ : Set X) = ∅ := by
  ext; simp [mem_maximalOrbitTypesInSet_iff, mem_orbitTypesInSet_iff]

/-- If $G$ is finite and $S \subseteq X$ contains a $G$-fixed point $x \in S \cap X^G$, then the
top orbit type $(G) = \top$ belongs to `MulAction.maximalOrbitTypesInSet G S`. -/
theorem top_mem_maximalOrbitTypesInSet_of_mem_fixedPoints {G X : Type*} [Group G] [Finite G]
    [MulAction G X] {S : Set X} {x : X} (hx : x ∈ S ∩ fixedPoints G X) :
    (⊤ : OrbitType G) ∈ maximalOrbitTypesInSet G S := by
  refine ⟨⟨x, hx.1, ?_⟩, fun o' _ hle ↦ le_antisymm le_top hle⟩
  rw [OrbitType.top_def, OrbitType.mk_eq_mk_iff]
  have htop : stabilizer G x = ⊤ := by ext g; simpa [mem_stabilizer_iff] using hx.2 g
  exact ⟨1, by simp [htop]⟩

/-- Under the reflection action of $\mathbb{Z}^\times = \{\pm 1\}$ on $\mathbb{R}$, the bottom
orbit type $(\{1\})$ lies in $\mathfrak{M}(\mathbb{Z}^\times; \mathbb{R} \setminus \{0\})$. -/
theorem bot_mem_maximalOrbitTypesInSet_units_int_real_nonzero :
    (⊥ : OrbitType ℤˣ) ∈ maximalOrbitTypesInSet ℤˣ ({(0 : ℝ)}ᶜ : Set ℝ) := by
  have hstab : ∀ x : ℝ, x ≠ 0 → stabilizer ℤˣ x = ⊥ := by
    intro x hx
    ext g
    simp only [mem_stabilizer_iff, Subgroup.mem_bot]
    refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ one_smul ℤˣ x⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · have hneg : -x = x := by simpa [Units.smul_def] using hg
      exact False.elim (hx (by linarith))
  refine ⟨⟨1, by simp, by rw [hstab 1 one_ne_zero, OrbitType.bot_def]⟩, ?_⟩
  rintro o' ⟨x, hx, rfl⟩ _
  rw [hstab x (Set.mem_compl_singleton_iff.mp hx), OrbitType.bot_def]

/-- Under the reflection action of $\mathbb{Z}^\times = \{\pm 1\}$ on $\mathbb{R}$, the bottom
orbit type $(\{1\}) = \bot$ does not belong to $\mathfrak{M}(\mathbb{Z}^\times; \mathbb{R})$. -/
theorem bot_notMem_maximalOrbitTypesInSet_units_int_real_univ :
    (⊥ : OrbitType ℤˣ) ∉ maximalOrbitTypesInSet ℤˣ (Set.univ : Set ℝ) := by
  intro hbot
  have htop_mem : (⊤ : OrbitType ℤˣ) ∈ orbitTypesInSet ℤˣ (Set.univ : Set ℝ) :=
    (top_mem_maximalOrbitTypesInSet_of_mem_fixedPoints
      (x := (0 : ℝ)) ⟨Set.mem_univ 0, fun g ↦ smul_zero g⟩).1
  have heq : (⊤ : OrbitType ℤˣ) = ⊥ := hbot.2 ⊤ htop_mem bot_le
  rw [OrbitType.top_def, OrbitType.bot_def, OrbitType.mk_eq_mk_iff] at heq
  rcases heq with ⟨g, hg⟩
  have hmem : (-1 : ℤˣ) ∈ ConjAct.toConjAct g • (⊤ : Subgroup ℤˣ) :=
    ⟨g⁻¹ * (-1 : ℤˣ) * g, Subgroup.mem_top _, by simp [ConjAct.toConjAct_smul]⟩
  rw [hg, Subgroup.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- Exact isotropy preservation at a maximal orbit type: if $G$ is finite, $(H)$ belongs to
$\mathfrak{M}(G; S)$, and $x \in S \cap X^H$, then the isotropy subgroup of $x$ equals $H$
($G_x = H$). -/
theorem stabilizer_eq_of_mem_maximalOrbitTypesInSet {G X : Type*} [Group G] [Finite G]
    [MulAction G X] {S : Set X} {H : Subgroup G}
    (hmax : OrbitType.mk H ∈ maximalOrbitTypesInSet G S) {x : X}
    (hx : x ∈ S ∩ fixedPoints H X) :
    stabilizer G x = H := by
  have hx_mem : OrbitType.mk (stabilizer G x) ∈ orbitTypesInSet G S := ⟨x, hx.1, rfl⟩
  have hle_sub : H ≤ stabilizer G x := fun g hg ↦ hx.2 ⟨g, hg⟩
  have hle : OrbitType.mk H ≤ OrbitType.mk (stabilizer G x) :=
    OrbitType.mk_le_mk_iff.mpr ⟨1, by simpa using hle_sub⟩
  rcases OrbitType.mk_eq_mk_iff.mp (hmax.2 _ hx_mem hle) with ⟨g, hg⟩
  have hcard : Nat.card (stabilizer G x) = Nat.card H := by
    rw [← hg]
    exact Nat.card_congr (Subgroup.equivSMul (ConjAct.toConjAct g) (stabilizer G x)).toEquiv
  exact (Subgroup.eq_of_le_of_card_ge hle_sub hcard.le).symm

end OrbitTypes

end MulAction
