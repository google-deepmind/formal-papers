module

public import PaperLib.Topology.Metrizable.PiBase

import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Dense Metrizable Subspaces, $d$-Separability, and White's Theorem

This module develops dense metrizable subspaces, $\sigma$-discrete subspaces, $d$-separability,
maximal open extensions from subspaces, and White's theorem (forward direction for regular spaces),
together with homeomorphism invariance, pseudometric and metrizable existence results, positive
witnesses on $\mathbb{R}$, and non-tautology counterexamples on the uncountable cocountable space
`TopologicalSpace.CocountableSetNat`.

## Main declarations

- `TopologicalSpace.HasDenseMetrizableSubspace`, `TopologicalSpace.hasDenseMetrizableSubspace_iff`,
  `TopologicalSpace.MetrizableSpace.hasDenseMetrizableSubspace`: topological spaces admitting a
  dense metrizable subspace.
- `TopologicalSpace.IsSigmaDiscreteSubspace`, `TopologicalSpace.isSigmaDiscreteSubspace_iff`,
  `DiscreteTopology.isSigmaDiscreteSubspace`: $\sigma$-discrete subspaces of a topological space.
- `TopologicalSpace.IsDSeparable`, `TopologicalSpace.isDSeparable_iff`: $d$-separable topological
  spaces (admitting a dense $\sigma$-discrete subspace).
- `Homeomorph.discreteTopology_image_iff`, `Homeomorph.isSigmaDiscreteSubspace_image`,
  `Homeomorph.isSigmaDiscreteSubspace_image_iff`, `Homeomorph.isDSeparable_iff`,
  `Homeomorph.hasDenseMetrizableSubspace_iff`: homeomorphism transfer and invariance of discrete
  subspaces, $\sigma$-discrete subspaces, $d$-separability, and dense metrizable subspaces.
- `Metric.exists_maximal_separated_set`, `Metric.discreteTopology_of_pairwise_le_dist`,
  `Metric.isDSeparable`, `TopologicalSpace.PseudoMetrizableSpace.isDSeparable`,
  `TopologicalSpace.MetrizableSpace.isDSeparable`,
  `TopologicalSpace.HasDenseMetrizableSubspace.isDSeparable`: every pseudometric,
  pseudometrizable, or metrizable space, and every space with a dense metrizable subspace, is
  $d$-separable.
- `TopologicalSpace.maxOpenExtension`, `TopologicalSpace.mem_maxOpenExtension_iff`,
  `TopologicalSpace.preimage_subtypeVal_maxOpenExtension`,
  `TopologicalSpace.HasDenseMetrizableSubspace.hasSigmaDisjointPiBase`: maximal open extensions
  from a subspace and White's theorem (forward direction) for regular spaces.
- `TopologicalSpace.not_isSigmaDiscreteSubspace_univ_cocountableSetNat`,
  `TopologicalSpace.not_isDSeparable_cocountableSetNat`,
  `TopologicalSpace.not_hasDenseMetrizableSubspace_cocountableSetNat`: non-tautology witnesses on
  `TopologicalSpace.CocountableSetNat`.

## Source correspondence

- Definition:
  `TopologicalSpace.HasDenseMetrizableSubspace`,
  `TopologicalSpace.hasDenseMetrizableSubspace_iff`,
  `TopologicalSpace.IsSigmaDiscreteSubspace`, `TopologicalSpace.isSigmaDiscreteSubspace_iff`,
  `TopologicalSpace.IsDSeparable`, `TopologicalSpace.isDSeparable_iff`,
  `TopologicalSpace.not_isSigmaDiscreteSubspace_univ_cocountableSetNat`,
  `TopologicalSpace.not_isDSeparable_cocountableSetNat`,
  `TopologicalSpace.not_hasDenseMetrizableSubspace_cocountableSetNat`,
  `TopologicalSpace.hasDenseMetrizableSubspace_real`,
  `TopologicalSpace.discreteTopology_intRange_real`,
  `TopologicalSpace.isSigmaDiscreteSubspace_ratRange_real`,
  `TopologicalSpace.isDSeparable_real`
- Theorem:
  `DiscreteTopology.isSigmaDiscreteSubspace`,
  `Homeomorph.discreteTopology_image_iff`,
  `Homeomorph.isSigmaDiscreteSubspace_image`,
  `Homeomorph.isSigmaDiscreteSubspace_image_iff`,
  `Homeomorph.isDSeparable_iff`,
  `Homeomorph.hasDenseMetrizableSubspace_iff`,
  `Metric.exists_maximal_separated_set`,
  `Metric.discreteTopology_of_pairwise_le_dist`,
  `Metric.isDSeparable`,
  `TopologicalSpace.PseudoMetrizableSpace.isDSeparable`,
  `TopologicalSpace.MetrizableSpace.hasDenseMetrizableSubspace`,
  `TopologicalSpace.MetrizableSpace.isDSeparable`,
  `TopologicalSpace.HasDenseMetrizableSubspace.isDSeparable`
- Theorem:
  `TopologicalSpace.maxOpenExtension`, `TopologicalSpace.maxOpenExtension_def`,
  `TopologicalSpace.mem_maxOpenExtension_iff`, `TopologicalSpace.isOpen_maxOpenExtension`,
  `TopologicalSpace.preimage_subtypeVal_maxOpenExtension`,
  `TopologicalSpace.nonempty_maxOpenExtension`, `TopologicalSpace.disjoint_maxOpenExtension`,
  `TopologicalSpace.maxOpenExtension_subset_closure`,
  `TopologicalSpace.HasDenseMetrizableSubspace.hasSigmaDisjointPiBase`
- Proposition:
  `TopologicalSpace.countable_of_isSigmaDiscreteSubspace_cocountableSetNat`,
  `TopologicalSpace.not_isSigmaDiscreteSubspace_univ_cocountableSetNat`,
  `TopologicalSpace.not_isDSeparable_cocountableSetNat`,
  `TopologicalSpace.not_hasDenseMetrizableSubspace_cocountableSetNat`
-/

@[expose] public section

namespace TopologicalSpace

section Defs

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A topological space $X$ *has a dense metrizable subspace* if there exists a subset
$D \subseteq X$ that is dense in $X$ and metrizable in the subspace topology. -/
def HasDenseMetrizableSubspace : Prop :=
  ∃ D : Set X, Dense D ∧ MetrizableSpace D

/-- Unfolding characterization of `TopologicalSpace.HasDenseMetrizableSubspace`: a topological
space $X$ has a dense metrizable subspace if and only if there exists a dense subset
$D \subseteq X$ that is metrizable in the subspace topology. -/
@[simp, grind =]
lemma hasDenseMetrizableSubspace_iff :
    HasDenseMetrizableSubspace X ↔ ∃ D : Set X, Dense D ∧ MetrizableSpace D :=
  Iff.rfl

variable (X) in
/-- Every metrizable topological space has a dense metrizable subspace, namely the whole space. -/
theorem MetrizableSpace.hasDenseMetrizableSubspace [MetrizableSpace X] :
    HasDenseMetrizableSubspace X :=
  ⟨Set.univ, dense_univ, inferInstance⟩

/-- In a topological space $X$, a subset $D \subseteq X$ is a *$\sigma$-discrete subspace* if it
can be written as a countable union $D = \bigcup_{n \in \mathbb{N}} F(n)$ of discrete subspaces
$F(n) \subseteq X$. -/
def IsSigmaDiscreteSubspace (D : Set X) : Prop :=
  ∃ F : ℕ → Set X, D = (⋃ n : ℕ, F n) ∧ ∀ n : ℕ, DiscreteTopology (F n)

/-- Unfolding characterization of `TopologicalSpace.IsSigmaDiscreteSubspace`: in a topological
space $X$, a subset $D \subseteq X$ is a $\sigma$-discrete subspace if and only if
$D = \bigcup_{n \in \mathbb{N}} F(n)$ for a countable sequence of discrete subspaces
$F(n) \subseteq X$. -/
@[simp, grind =]
lemma isSigmaDiscreteSubspace_iff {D : Set X} :
    IsSigmaDiscreteSubspace D ↔
      ∃ F : ℕ → Set X, D = (⋃ n : ℕ, F n) ∧ ∀ n : ℕ, DiscreteTopology (F n) :=
  Iff.rfl

/-- In a topological space $X$, every discrete subspace $D \subseteq X$ is a $\sigma$-discrete
subspace of $X$. -/
lemma _root_.DiscreteTopology.isSigmaDiscreteSubspace {D : Set X} (hD : DiscreteTopology D) :
    IsSigmaDiscreteSubspace D :=
  ⟨fun _ ↦ D, (Set.iUnion_const D).symm, fun _ ↦ hD⟩

variable (X) in
/-- A topological space $X$ is *$d$-separable* if it has a dense $\sigma$-discrete subspace. -/
def IsDSeparable : Prop :=
  ∃ D : Set X, Dense D ∧ IsSigmaDiscreteSubspace D

/-- Unfolding characterization of `TopologicalSpace.IsDSeparable`: a topological space $X$ is
$d$-separable if and only if it has a dense $\sigma$-discrete subspace. -/
@[simp, grind =]
lemma isDSeparable_iff :
    IsDSeparable X ↔ ∃ D : Set X, Dense D ∧ IsSigmaDiscreteSubspace D :=
  Iff.rfl

end Defs

end TopologicalSpace


namespace Homeomorph

section Transfer

open _root_.Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- Under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$, the direct
image $e(D)$ of a subset $D \subseteq X$ is a discrete subspace of $Y$ if and only if $D$ is a
discrete subspace of $X$. -/
lemma discreteTopology_image_iff (e : X ≃ₜ Y) {D : Set X} :
    DiscreteTopology (e '' D) ↔ DiscreteTopology D :=
  (e.image D).symm.discreteTopology_iff

/-- Direct image under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$
maps a $\sigma$-discrete subspace $D \subseteq X$ to a $\sigma$-discrete subspace
$e(D) \subseteq Y$. -/
lemma isSigmaDiscreteSubspace_image (e : X ≃ₜ Y) {D : Set X}
    (hD : IsSigmaDiscreteSubspace D) :
    IsSigmaDiscreteSubspace (e '' D) := by
  rcases hD with ⟨F, rfl, hF⟩
  exact ⟨fun n ↦ e '' F n, image_iUnion, fun n ↦ e.discreteTopology_image_iff.mpr (hF n)⟩

/-- Under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$, the direct
image $e(D)$ of a subset $D \subseteq X$ is a $\sigma$-discrete subspace of $Y$ if and only if $D$
is a $\sigma$-discrete subspace of $X$. -/
lemma isSigmaDiscreteSubspace_image_iff (e : X ≃ₜ Y) {D : Set X} :
    IsSigmaDiscreteSubspace (e '' D) ↔ IsSigmaDiscreteSubspace D := by
  refine ⟨fun h ↦ ?_, e.isSigmaDiscreteSubspace_image⟩
  have hsymm : e.symm '' (e '' D) = D := e.toEquiv.symm_image_image D
  exact hsymm ▸ e.symm.isSigmaDiscreteSubspace_image h

/-- Homeomorphic topological spaces $X$ and $Y$ have equivalent `TopologicalSpace.IsDSeparable`
predicates. -/
theorem isDSeparable_iff (e : X ≃ₜ Y) :
    IsDSeparable X ↔ IsDSeparable Y :=
  ⟨fun ⟨D, hD, hsig⟩ ↦ ⟨e '' D, e.surjective.denseRange.dense_image e.continuous hD,
      e.isSigmaDiscreteSubspace_image hsig⟩,
    fun ⟨D, hD, hsig⟩ ↦ ⟨e.symm '' D,
      e.symm.surjective.denseRange.dense_image e.symm.continuous hD,
      e.symm.isSigmaDiscreteSubspace_image hsig⟩⟩

/-- Homeomorphic topological spaces $X$ and $Y$ have equivalent
`TopologicalSpace.HasDenseMetrizableSubspace` predicates. -/
theorem hasDenseMetrizableSubspace_iff (e : X ≃ₜ Y) :
    HasDenseMetrizableSubspace X ↔ HasDenseMetrizableSubspace Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨D, hD, hmet⟩
    exact ⟨e '' D, e.surjective.denseRange.dense_image e.continuous hD,
      (e.image D).symm.isEmbedding.metrizableSpace⟩
  · rcases h with ⟨D, hD, hmet⟩
    exact ⟨e.symm '' D, e.symm.surjective.denseRange.dense_image e.symm.continuous hD,
      (e.symm.image D).symm.isEmbedding.metrizableSpace⟩

end Transfer

end Homeomorph


namespace Metric

section SeparatedSetAndDSeparable

open Set TopologicalSpace

/-- In a pseudometric space $M$, for any separation scale $\varepsilon \in \mathbb{R}$ there exists
a maximal $\varepsilon$-separated subset $F \subseteq M$. -/
lemma exists_maximal_separated_set (M : Type*) [PseudoMetricSpace M] (ε : ℝ) :
    ∃ F : Set M, Maximal (fun S : Set M ↦ S.Pairwise (fun x y ↦ ε ≤ dist x y)) F := by
  refine zorn_subset {S : Set M | S.Pairwise (fun x y ↦ ε ≤ dist x y)} fun c hc hchain ↦
    ⟨⋃₀ c, ?_, fun G hG ↦ Set.subset_sUnion_of_mem hG⟩
  rintro x ⟨G₁, hG₁c, hxG₁⟩ y ⟨G₂, hG₂c, hyG₂⟩ hne
  rcases hchain.total hG₁c hG₂c with hle | hle
  · exact hc hG₂c (hle hxG₁) hyG₂ hne
  · exact hc hG₁c hxG₁ (hle hyG₂) hne

/-- Any $\varepsilon$-separated subset of a pseudometric space (with $\varepsilon > 0$) is a
discrete subspace. -/
lemma discreteTopology_of_pairwise_le_dist {M : Type*} [PseudoMetricSpace M] {S : Set M}
    {ε : ℝ} (hε : 0 < ε) (hS : S.Pairwise (fun x y ↦ ε ≤ dist x y)) :
    DiscreteTopology S := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨x, hxS⟩
  rw [isOpen_induced_iff]
  refine ⟨ball x ε, isOpen_ball, ?_⟩
  ext ⟨y, hyS⟩
  simp only [mem_preimage, mem_ball, mem_singleton_iff, Subtype.ext_iff]
  exact ⟨fun hlt ↦ by_contra fun hne ↦ not_lt_of_ge (hS hyS hxS hne) hlt,
    fun h ↦ h ▸ by simpa using hε⟩

/-- Every pseudometric space has a dense $\sigma$-discrete subspace, and is therefore
$d$-separable. -/
theorem isDSeparable (M : Type*) [PseudoMetricSpace M] : IsDSeparable M := by
  choose F hF using fun n : ℕ ↦ exists_maximal_separated_set M (1 / ((n : ℝ) + 1))
  refine ⟨⋃ n : ℕ, F n, ?_, ⟨F, rfl, fun n ↦
    discreteTopology_of_pairwise_le_dist (by positivity) (hF n).prop⟩⟩
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  by_cases hsep : ∀ y ∈ F n, 1 / ((n : ℝ) + 1) ≤ dist x y
  · have hins : (insert x (F n)).Pairwise (fun a b ↦ 1 / ((n : ℝ) + 1) ≤ dist a b) := by
      rw [pairwise_insert]
      refine ⟨(hF n).prop, fun y hy _ ↦ ⟨hsep y hy, ?_⟩⟩
      rw [dist_comm]
      exact hsep y hy
    have hxF : x ∈ F n :=
      (hF n).le_of_ge hins (subset_insert x (F n)) (mem_insert x (F n))
    exact ⟨x, mem_ball_self hr, mem_iUnion.mpr ⟨n, hxF⟩⟩
  · push Not at hsep
    rcases hsep with ⟨y, hyF, hdist⟩
    refine ⟨y, ?_, mem_iUnion.mpr ⟨n, hyF⟩⟩
    rw [mem_ball, dist_comm]
    exact hdist.trans hn

end SeparatedSetAndDSeparable

end Metric


namespace TopologicalSpace

section DSeparableOfDenseMetrizable

open Set

private lemma discreteTopology_image_subtypeVal {X : Type*} [TopologicalSpace X]
    {D : Set X} {S : Set D} [DiscreteTopology S] :
    DiscreteTopology (Subtype.val '' S : Set X) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨_, ⟨y, hyS, rfl⟩⟩
  obtain ⟨V, ⟨U, hUopen, rfl⟩, hVeq⟩ :=
    isOpen_induced_iff.mp (isOpen_discrete ({⟨y, hyS⟩} : Set S))
  rw [isOpen_induced_iff]
  refine ⟨U, hUopen, ?_⟩
  ext ⟨_, ⟨w, hwS, rfl⟩⟩
  simpa only [mem_preimage, mem_singleton_iff, Subtype.ext_iff] using
    Set.ext_iff.mp hVeq ⟨w, hwS⟩

/-- Every pseudometrizable topological space is $d$-separable. -/
theorem PseudoMetrizableSpace.isDSeparable
    (X : Type*) [TopologicalSpace X] [PseudoMetrizableSpace X] :
    IsDSeparable X := by
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact Metric.isDSeparable X

/-- Every metrizable topological space is $d$-separable. -/
theorem MetrizableSpace.isDSeparable
    (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    IsDSeparable X :=
  PseudoMetrizableSpace.isDSeparable X

/-- Every topological space with a dense metrizable subspace is $d$-separable. -/
theorem HasDenseMetrizableSubspace.isDSeparable {X : Type*} [TopologicalSpace X]
    (h : HasDenseMetrizableSubspace X) :
    IsDSeparable X := by
  rcases h with ⟨D, hDdense, hDmet⟩
  obtain ⟨E, hEdense, F, rfl, hFdisc⟩ := MetrizableSpace.isDSeparable D
  refine ⟨Subtype.val '' (⋃ n : ℕ, F n), ?_,
    ⟨fun n ↦ Subtype.val '' (F n), image_iUnion, fun n ↦ ?_⟩⟩
  · rw [dense_iff_inter_open]
    intro U hU hUne
    have hUD : (Subtype.val ⁻¹' U : Set D).Nonempty := by
      rcases hDdense.inter_open_nonempty _ hU hUne with ⟨x, hxU, hxD⟩
      exact ⟨⟨x, hxD⟩, hxU⟩
    have hUopen : IsOpen (Subtype.val ⁻¹' U : Set D) := hU.preimage continuous_subtypeVal
    rcases hEdense.inter_open_nonempty _ hUopen hUD with ⟨y, hyU, hyE⟩
    exact ⟨y.val, hyU, mem_image_of_mem Subtype.val hyE⟩
  · have : DiscreteTopology (F n) := hFdisc n
    exact discreteTopology_image_subtypeVal

end DSeparableOfDenseMetrizable


section WhiteTheorem

open Set

variable {X : Type*} [TopologicalSpace X]

/-- Given a topological space $X$, a subspace $D \subseteq X$ with inclusion
$\iota : D \hookrightarrow X$, and a subset $B \subseteq D$, `TopologicalSpace.maxOpenExtension` is
the largest open subset of $X$ whose preimage $\iota^{-1}(U)$ equals $B$, defined as the union of
all open subsets $U \subseteq X$ satisfying $\iota^{-1}(U) = B$. -/
def maxOpenExtension (D : Set X) (B : Set D) : Set X :=
  ⋃₀ {U : Set X | IsOpen U ∧ Subtype.val ⁻¹' U = B}

/-- Definitional unfolding of `TopologicalSpace.maxOpenExtension`. -/
lemma maxOpenExtension_def (D : Set X) (B : Set D) :
    maxOpenExtension D B = ⋃₀ {U : Set X | IsOpen U ∧ Subtype.val ⁻¹' U = B} :=
  rfl

/-- Given a topological space $X$, a subspace $D \subseteq X$ with inclusion
$\iota : D \hookrightarrow X$, a subset $B \subseteq D$, and a point $x \in X$, $x$ belongs to the
maximal open extension $\tilde{B}$ (`TopologicalSpace.maxOpenExtension`) if and only if there
exists an open subset $U \subseteq X$ with $\iota^{-1}(U) = B$ and $x \in U$. -/
@[simp, grind =]
lemma mem_maxOpenExtension_iff {D : Set X} {B : Set D} {x : X} :
    x ∈ maxOpenExtension D B ↔ ∃ U : Set X, (IsOpen U ∧ Subtype.val ⁻¹' U = B) ∧ x ∈ U := by
  simp only [maxOpenExtension_def, mem_sUnion, mem_ofPred_eq]

/-- For any topological space $X$, any subspace $D \subseteq X$, and any subset $B \subseteq D$,
the maximal open extension $\tilde{B}$ (`TopologicalSpace.maxOpenExtension`) is an open subset of
$X$. -/
lemma isOpen_maxOpenExtension (D : Set X) (B : Set D) :
    IsOpen (maxOpenExtension D B) :=
  isOpen_sUnion fun _ hU ↦ hU.1

/-- For any topological space $X$, any subspace $D \subseteq X$ with inclusion
$\iota : D \hookrightarrow X$, and any open subset $B$ of $D$, the preimage $\iota^{-1}(\tilde{B})$
of the maximal open extension $\tilde{B}$ (`TopologicalSpace.maxOpenExtension`) equals $B$. -/
theorem preimage_subtypeVal_maxOpenExtension {D : Set X} {B : Set D} (hB : IsOpen B) :
    Subtype.val ⁻¹' maxOpenExtension D B = B := by
  ext x
  simp only [maxOpenExtension_def, preimage_sUnion, mem_iUnion, mem_ofPred_eq, mem_preimage]
  refine ⟨fun ⟨U, ⟨_, hUB⟩, hxU⟩ ↦ hUB ▸ hxU, fun hxB ↦ ?_⟩
  rcases isOpen_induced_iff.mp hB with ⟨U, hUopen, hUB⟩
  refine ⟨U, ⟨hUopen, hUB⟩, ?_⟩
  rw [← mem_preimage, hUB]
  exact hxB

/-- For any topological space $X$, any subspace $D \subseteq X$, and any nonempty open subset $B$
of $D$, the maximal open extension $\tilde{B}$ (`TopologicalSpace.maxOpenExtension`) is
nonempty. -/
lemma nonempty_maxOpenExtension {D : Set X} {B : Set D} (hB : IsOpen B) (hne : B.Nonempty) :
    (maxOpenExtension D B).Nonempty := by
  rcases hne with ⟨x, hxB⟩
  rw [← preimage_subtypeVal_maxOpenExtension hB] at hxB
  exact ⟨x.val, hxB⟩

/-- In a topological space $X$, if $D \subseteq X$ is dense in $X$ and $B_1, B_2 \subseteq D$ are
disjoint open subsets of $D$, then their maximal open extensions $\tilde{B}_1$ and $\tilde{B}_2$
(`TopologicalSpace.maxOpenExtension`) are disjoint in $X$. -/
lemma disjoint_maxOpenExtension {D : Set X} (hD : Dense D) {B₁ B₂ : Set D}
    (hB₁ : IsOpen B₁) (hB₂ : IsOpen B₂) (hdisj : Disjoint B₁ B₂) :
    Disjoint (maxOpenExtension D B₁) (maxOpenExtension D B₂) := by
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro hne
  obtain ⟨y, ⟨hy₁, hy₂⟩, hyD⟩ := hD.inter_open_nonempty _
    ((isOpen_maxOpenExtension D B₁).inter (isOpen_maxOpenExtension D B₂)) hne
  have hyB₁ : (⟨y, hyD⟩ : D) ∈ B₁ := by rwa [← preimage_subtypeVal_maxOpenExtension hB₁]
  have hyB₂ : (⟨y, hyD⟩ : D) ∈ B₂ := by rwa [← preimage_subtypeVal_maxOpenExtension hB₂]
  exact disjoint_left.mp hdisj hyB₁ hyB₂

/-- In a topological space $X$, if $D \subseteq X$ is dense with inclusion
$\iota : D \hookrightarrow X$ and $B \subseteq D$ is an open subset of $D$ satisfying
$B \subseteq \iota^{-1}(W)$ for a subset $W \subseteq X$, then the maximal open extension
$\tilde{B}$ (`TopologicalSpace.maxOpenExtension`) is contained in the closure $\overline{W}$ in
$X$. -/
lemma maxOpenExtension_subset_closure {D : Set X} (hD : Dense D) {B : Set D} {W : Set X}
    (hB : IsOpen B) (hBW : B ⊆ Subtype.val ⁻¹' W) :
    maxOpenExtension D B ⊆ closure W := by
  intro y hy
  rw [mem_closure_iff]
  intro O hO hyO
  have hopen : IsOpen (O ∩ maxOpenExtension D B) := hO.inter (isOpen_maxOpenExtension D B)
  rcases hD.inter_open_nonempty _ hopen ⟨y, hyO, hy⟩ with ⟨z, ⟨hzO, hzB⟩, hzD⟩
  have hzB' : (⟨z, hzD⟩ : D) ∈ B := by
    rw [← preimage_subtypeVal_maxOpenExtension hB]
    exact hzB
  exact ⟨z, hzO, hBW hzB'⟩

/-- If $X$ is a regular topological space that has a dense metrizable subspace, then $X$ has a
$\sigma$-disjoint $\pi$-base. -/
theorem HasDenseMetrizableSubspace.hasSigmaDisjointPiBase [RegularSpace X]
    (h : HasDenseMetrizableSubspace X) : HasSigmaDisjointPiBase X := by
  rcases h with ⟨D, hDdense, hDmet⟩
  have hDpi : HasSigmaDisjointPiBase D := MetrizableSpace.hasSigmaDisjointPiBase D
  rw [hasSigmaDisjointPiBase_iff] at hDpi ⊢
  rcases hDpi with ⟨P, hP⟩
  have hPpi : IsPiBase P := hP.isPiBase
  have hPsig : P.IsSigmaDisjointFamily := hP.isSigmaDisjointFamily
  rw [Set.isSigmaDisjointFamily_iff] at hPsig
  rcases hPsig with ⟨F, rfl, hFdisj⟩
  have hFopen : ∀ n : ℕ, ∀ B ∈ F n, IsOpen B := fun n B hB ↦
    hPpi.isOpen (mem_iUnion.mpr ⟨n, hB⟩)
  have hFne : ∀ n : ℕ, ∀ B ∈ F n, B.Nonempty := fun n B hB ↦
    hPpi.nonempty (mem_iUnion.mpr ⟨n, hB⟩)
  refine ⟨⋃ n : ℕ, (maxOpenExtension D) '' (F n), ?_⟩
  rw [isSigmaDisjointPiBase_iff, isPiBase_iff, Set.isSigmaDisjointFamily_iff]
  refine ⟨⟨?_, ?_⟩, ⟨fun n ↦ (maxOpenExtension D) '' (F n), rfl, fun n ↦ ?_⟩⟩
  · rintro U hU
    rcases mem_iUnion.mp hU with ⟨n, B, hBF, rfl⟩
    exact ⟨isOpen_maxOpenExtension D B,
      nonempty_maxOpenExtension (hFopen n B hBF) (hFne n B hBF)⟩
  · rintro V hV ⟨x, hxV⟩
    obtain ⟨W, ⟨hxW, hWopen⟩, hWclos⟩ :=
      (hasBasis_opens_closure x).mem_iff.mp (hV.mem_nhds hxV)
    have hWDne : (Subtype.val ⁻¹' W : Set D).Nonempty := by
      rcases hDdense.inter_open_nonempty _ hWopen ⟨x, hxW⟩ with ⟨y, hyW, hyD⟩
      exact ⟨⟨y, hyD⟩, hyW⟩
    have hWDopen : IsOpen (Subtype.val ⁻¹' W : Set D) :=
      hWopen.preimage continuous_subtypeVal
    obtain ⟨B, hBP, hBW⟩ := hPpi.exists_subset hWDopen hWDne
    rcases mem_iUnion.mp hBP with ⟨n, hBF⟩
    refine ⟨maxOpenExtension D B, mem_iUnion.mpr ⟨n, mem_image_of_mem _ hBF⟩, ?_⟩
    exact (maxOpenExtension_subset_closure hDdense (hFopen n B hBF) hBW).trans hWclos
  · rintro U₁ ⟨B₁, hB₁F, rfl⟩ U₂ ⟨B₂, hB₂F, rfl⟩ hne
    have hBne : B₁ ≠ B₂ := fun h ↦ hne (congr_arg (maxOpenExtension D) h)
    exact disjoint_maxOpenExtension hDdense (hFopen n B₁ hB₁F) (hFopen n B₂ hB₂F)
      (hFdisj n hB₁F hB₂F hBne)

end WhiteTheorem


section CocountableAndRealWitnesses

open Set

/-- Every $\sigma$-discrete subspace $D$ of `TopologicalSpace.CocountableSetNat` is countable. -/
lemma countable_of_isSigmaDiscreteSubspace_cocountableSetNat {D : Set CocountableSetNat}
    (hD : IsSigmaDiscreteSubspace D) : D.Countable := by
  rcases hD with ⟨F, rfl, hF⟩
  refine countable_iUnion fun n ↦ ?_
  have : DiscreteTopology (F n) := hF n
  exact countable_of_discreteTopology_cocountableSetNat

/-- Non-tautology witness for `TopologicalSpace.IsSigmaDiscreteSubspace`: the full space
`TopologicalSpace.CocountableSetNat` is not a $\sigma$-discrete subspace. -/
theorem not_isSigmaDiscreteSubspace_univ_cocountableSetNat :
    ¬ IsSigmaDiscreteSubspace (Set.univ : Set CocountableSetNat) :=
  fun h ↦ not_countable_univ_cocountableSetNat
    (countable_of_isSigmaDiscreteSubspace_cocountableSetNat h)

/-- Non-tautology witness for `TopologicalSpace.IsDSeparable`:
`TopologicalSpace.CocountableSetNat` is not $d$-separable. -/
theorem not_isDSeparable_cocountableSetNat : ¬ IsDSeparable CocountableSetNat := by
  rintro ⟨D, hDdense, hDsig⟩
  exact not_dense_of_countable_cocountableSetNat
    (countable_of_isSigmaDiscreteSubspace_cocountableSetNat hDsig) hDdense

/-- Non-tautology witness for `TopologicalSpace.HasDenseMetrizableSubspace`:
`TopologicalSpace.CocountableSetNat` does not have a dense metrizable subspace. -/
theorem not_hasDenseMetrizableSubspace_cocountableSetNat :
    ¬ HasDenseMetrizableSubspace CocountableSetNat :=
  fun h ↦ not_isDSeparable_cocountableSetNat h.isDSeparable

/-- Non-vacuity witness for `TopologicalSpace.HasDenseMetrizableSubspace` on the real line
$\mathbb{R}$: the rational numbers $\mathbb{Q} \subseteq \mathbb{R}$ form a dense metrizable
subspace. -/
theorem hasDenseMetrizableSubspace_real : HasDenseMetrizableSubspace ℝ :=
  ⟨Set.range ((↑) : ℚ → ℝ), Rat.denseRange_cast, inferInstance⟩

/-- Non-vacuity witness for `DiscreteTopology` on a subspace of $\mathbb{R}$: the integer lattice
$\mathbb{Z} \subseteq \mathbb{R}$ carries the discrete subspace topology. -/
theorem discreteTopology_intRange_real : DiscreteTopology (Set.range ((↑) : ℤ → ℝ)) := by
  refine Metric.discreteTopology_of_pairwise_le_dist zero_lt_one ?_
  rintro x ⟨m, rfl⟩ y ⟨n, rfl⟩ hne
  have hmn : m ≠ n := fun h ↦ hne (congr_arg Int.cast h)
  have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmn)
  have hcast : ((1 : ℤ) : ℝ) ≤ ((|m - n| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Real.dist_eq, Int.cast_abs, Int.cast_sub] using hcast

/-- Non-vacuity witness for `TopologicalSpace.IsSigmaDiscreteSubspace` on $\mathbb{R}$: the
rational numbers $\mathbb{Q} \subseteq \mathbb{R}$ form a $\sigma$-discrete subspace. -/
theorem isSigmaDiscreteSubspace_ratRange_real :
    IsSigmaDiscreteSubspace (Set.range ((↑) : ℚ → ℝ)) := by
  have hc : (Set.range ((↑) : ℚ → ℝ)).Countable := countable_range _
  obtain ⟨f, hf⟩ := hc.exists_eq_range ⟨0, 0, Rat.cast_zero⟩
  refine ⟨fun n ↦ {f n}, hf.trans ?_, fun n ↦ inferInstance⟩
  ext x
  simp

/-- Non-vacuity witness for `TopologicalSpace.IsDSeparable`: the real line $\mathbb{R}$ is
$d$-separable. -/
theorem isDSeparable_real : IsDSeparable ℝ :=
  Metric.isDSeparable ℝ

end CocountableAndRealWitnesses

end TopologicalSpace
