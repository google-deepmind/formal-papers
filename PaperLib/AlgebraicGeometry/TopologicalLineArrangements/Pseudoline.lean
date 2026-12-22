module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization

import Mathlib.Combinatorics.Configuration
import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Circle

/-!
# Pseudolines, Topological Line Arrangements, and Projective Realizations

This module formalizes pseudolines and topological line arrangements on arbitrary topological
spaces, establishes their intrinsic compactness, connectedness, cardinality, and homeomorphism
invariance properties, constructs homeomorphisms of projectivizations induced by continuous linear
equivalences, and proves that every family of orthogonal projective lines in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ and great-circle projective lines in $\mathbb{RP}^2$ forms
a topological line arrangement.

## Main declarations

- `TopologicalSpace.IsPseudoline`: predicate characterizing a subset $L \subseteq X$ homeomorphic to
  the unit circle $S^1$ (`Circle`) whose complement $X \setminus L$ is connected.
- `TopologicalSpace.IsTopologicalLineArrangement`: predicate characterizing a family $\mathcal{A}$
  of pseudolines in $X$ any two distinct members of which intersect in a unique point.
- `Homeomorph.isPseudoline_image_iff`, `Homeomorph.isPseudoline_preimage_iff`,
  `Homeomorph.isTopologicalLineArrangement_image_iff`: invariance of pseudolines and topological
  line arrangements under ambient homeomorphisms.
- `Projectivization.mapHomeomorph`: homeomorphism $\mathbb{P}_K(V) \simeq_{\mathrm{top}}
  \mathbb{P}_K(W)$ induced by a continuous $K$-linear equivalence $V \simeq_L W$.
- `Projectivization.orthogonalLine`, `Projectivization.existsUnique_mem_orthogonalLine_inter`,
  `Projectivization.orthogonalLine_injective`: dual orthogonal projective lines in
  $\mathbb{P}_K(K^3)$, their unique pairwise intersections, and injectivity of $v \mapsto \ell(v)$.
- `Projectivization.isPseudoline_orthogonalLine`,
  `Projectivization.isTopologicalLineArrangement_image_orthogonalLine`: every orthogonal projective
  line in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ is a pseudoline, and every family of orthogonal
  projective lines is a topological line arrangement.
- `TauCeti.RealProjectiveSpace.greatCircleLine`,
  `TauCeti.RealProjectiveSpace.isPseudoline_greatCircleLine`,
  `TauCeti.RealProjectiveSpace.isTopologicalLineArrangement_image_greatCircleLine`: great-circle
  projective lines and their topological line arrangements in $\mathbb{RP}^2$.
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace TopologicalSpace

section Pseudoline

variable {X : Type*} [TopologicalSpace X]

/-- A subset $L \subseteq X$ of a topological space $X$ is a *pseudoline* if the subspace $L$ is
homeomorphic to the unit circle $S^1$ and the complement $X \setminus L$ is connected. -/
def IsPseudoline (L : Set X) : Prop :=
  Nonempty (↥L ≃ₜ Circle) ∧ IsConnected Lᶜ

/-- Definitional unfolding of `TopologicalSpace.IsPseudoline`. -/
lemma isPseudoline_def (L : Set X) :
    IsPseudoline L = (Nonempty (↥L ≃ₜ Circle) ∧ IsConnected Lᶜ) := by
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsPseudoline`. -/
@[grind =]
lemma isPseudoline_iff {L : Set X} :
    IsPseudoline L ↔ Nonempty (↥L ≃ₜ Circle) ∧ IsConnected Lᶜ :=
  Iff.rfl

/-- Every pseudoline is homeomorphic as a subspace to the unit circle `Circle`. -/
lemma IsPseudoline.nonempty_homeomorph_circle {L : Set X} (h : IsPseudoline L) :
    Nonempty (↥L ≃ₜ Circle) :=
  h.1

/-- The complement of a pseudoline is connected. -/
lemma IsPseudoline.isConnected_compl {L : Set X} (h : IsPseudoline L) :
    IsConnected Lᶜ :=
  h.2

/-- The complement of a pseudoline is nonempty. -/
lemma IsPseudoline.nonempty_compl {L : Set X} (h : IsPseudoline L) :
    Lᶜ.Nonempty :=
  h.isConnected_compl.nonempty

/-- Every pseudoline in $X$ is a proper subset of $X$ ($L \neq X$). -/
lemma IsPseudoline.ne_univ {L : Set X} (h : IsPseudoline L) :
    L ≠ univ := by
  rintro rfl
  obtain ⟨x, hx⟩ := h.nonempty_compl
  exact hx (mem_univ x)

/-- Every pseudoline is nonempty. -/
lemma IsPseudoline.nonempty {L : Set X} (h : IsPseudoline L) :
    L.Nonempty := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  exact ⟨(e.symm 1).val, (e.symm 1).property⟩

/-- Every pseudoline is infinite. -/
theorem IsPseudoline.infinite {L : Set X} (h : IsPseudoline L) :
    L.Infinite := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  have : Infinite (Ioc (-Real.pi) Real.pi) :=
    Ioc.infinite (neg_lt_self Real.pi_pos)
  have : Infinite Circle :=
    Infinite.of_injective Circle.argEquiv.symm Circle.argEquiv.symm.injective
  have hsub : Infinite ↥L :=
    Infinite.of_injective e.symm e.symm.injective
  exact infinite_coe_iff.mp hsub

/-- Every pseudoline is compact. -/
theorem IsPseudoline.isCompact {L : Set X} (h : IsPseudoline L) :
    IsCompact L := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  exact isCompact_iff_compactSpace.mpr e.symm.compactSpace

/-- In a Hausdorff topological space, every pseudoline is closed. -/
theorem IsPseudoline.isClosed [T2Space X] {L : Set X} (h : IsPseudoline L) :
    IsClosed L :=
  h.isCompact.isClosed

/-- Every pseudoline is connected. -/
theorem IsPseudoline.isConnected {L : Set X} (h : IsPseudoline L) :
    IsConnected L := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  exact isConnected_iff_connectedSpace.mpr
    (e.symm.surjective.connectedSpace e.symm.continuous)

/-- No finite subset of a topological space is a pseudoline. -/
theorem not_isPseudoline_of_finite {L : Set X} (hL : L.Finite) :
    ¬ IsPseudoline L :=
  fun h ↦ h.infinite hL

/-- The empty set is never a pseudoline. -/
@[simp]
theorem not_isPseudoline_empty :
    ¬ IsPseudoline (∅ : Set X) :=
  not_isPseudoline_of_finite finite_empty

/-- A singleton subset is never a pseudoline. -/
@[simp]
theorem not_isPseudoline_singleton (x : X) :
    ¬ IsPseudoline ({x} : Set X) :=
  not_isPseudoline_of_finite (finite_singleton x)

/-- The ambient space itself is never a pseudoline. -/
@[simp]
theorem not_isPseudoline_univ :
    ¬ IsPseudoline (univ : Set X) :=
  fun h ↦ h.ne_univ rfl

end Pseudoline

section TopologicalLineArrangement

variable {X : Type*} [TopologicalSpace X]

/-- A collection $\mathcal{A}$ of subsets of a topological space $X$ is a *topological line
arrangement* if every member of $\mathcal{A}$ is a pseudoline in $X$ and any two distinct members
$L_1, L_2 \in \mathcal{A}$ intersect in a unique point of $X$. -/
def IsTopologicalLineArrangement (𝒜 : Set (Set X)) : Prop :=
  (∀ L ∈ 𝒜, IsPseudoline L) ∧
    ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ∃! p : X, p ∈ L₁ ∧ p ∈ L₂

/-- Definitional unfolding of `TopologicalSpace.IsTopologicalLineArrangement`. -/
lemma isTopologicalLineArrangement_def (𝒜 : Set (Set X)) :
    IsTopologicalLineArrangement 𝒜 =
      ((∀ L ∈ 𝒜, IsPseudoline L) ∧
        ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ∃! p : X, p ∈ L₁ ∧ p ∈ L₂) := by
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsTopologicalLineArrangement`. -/
@[grind =]
lemma isTopologicalLineArrangement_iff {𝒜 : Set (Set X)} :
    IsTopologicalLineArrangement 𝒜 ↔
      (∀ L ∈ 𝒜, IsPseudoline L) ∧
        ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ∃! p : X, p ∈ L₁ ∧ p ∈ L₂ :=
  Iff.rfl

/-- Every member of a topological line arrangement is a pseudoline. -/
lemma IsTopologicalLineArrangement.isPseudoline {𝒜 : Set (Set X)}
    (h𝒜 : IsTopologicalLineArrangement 𝒜) {L : Set X} (hL : L ∈ 𝒜) :
    IsPseudoline L :=
  h𝒜.1 L hL

/-- Any two distinct members of a topological line arrangement meet in a unique point. -/
lemma IsTopologicalLineArrangement.existsUnique_inter {𝒜 : Set (Set X)}
    (h𝒜 : IsTopologicalLineArrangement 𝒜) {L₁ L₂ : Set X}
    (hL₁ : L₁ ∈ 𝒜) (hL₂ : L₂ ∈ 𝒜) (hne : L₁ ≠ L₂) :
    ∃! p : X, p ∈ L₁ ∧ p ∈ L₂ :=
  h𝒜.2 L₁ hL₁ L₂ hL₂ hne

/-- The empty collection of subsets is always a topological line arrangement. -/
@[simp]
theorem isTopologicalLineArrangement_empty :
    IsTopologicalLineArrangement (∅ : Set (Set X)) :=
  ⟨fun _ h ↦ False.elim (notMem_empty _ h), fun _ h ↦ False.elim (notMem_empty _ h)⟩

/-- A singleton family $\{L\}$ is a topological line arrangement if and only if $L$ is a
pseudoline. -/
@[simp]
theorem isTopologicalLineArrangement_singleton_iff {L : Set X} :
    IsTopologicalLineArrangement ({L} : Set (Set X)) ↔ IsPseudoline L := by
  refine ⟨fun h ↦ h.isPseudoline (mem_singleton L), fun hL ↦ ⟨?_, ?_⟩⟩
  · rintro M hM
    rw [mem_singleton_iff.mp hM]
    exact hL
  · rintro L₁ hL₁ L₂ hL₂ hne
    rw [mem_singleton_iff.mp hL₁, mem_singleton_iff.mp hL₂] at hne
    exact False.elim (hne rfl)

/-- Every subcollection of a topological line arrangement is a topological line arrangement. -/
theorem IsTopologicalLineArrangement.mono {𝒜 ℬ : Set (Set X)}
    (h𝒜 : IsTopologicalLineArrangement 𝒜) (hℬ : ℬ ⊆ 𝒜) :
    IsTopologicalLineArrangement ℬ :=
  ⟨fun _ hL ↦ h𝒜.isPseudoline (hℬ hL),
    fun _ hL₁ _ hL₂ hne ↦ h𝒜.existsUnique_inter (hℬ hL₁) (hℬ hL₂) hne⟩

/-- The intersection of any two distinct members of a topological line arrangement is a singleton
subset of $X$. -/
theorem IsTopologicalLineArrangement.inter_eq_singleton {𝒜 : Set (Set X)}
    (h𝒜 : IsTopologicalLineArrangement 𝒜) {L₁ L₂ : Set X}
    (hL₁ : L₁ ∈ 𝒜) (hL₂ : L₂ ∈ 𝒜) (hne : L₁ ≠ L₂) :
    ∃ p : X, L₁ ∩ L₂ = {p} := by
  obtain ⟨p, hp, huniq⟩ := h𝒜.existsUnique_inter hL₁ hL₂ hne
  exact ⟨p, eq_singleton_iff_unique_mem.mpr ⟨hp, fun x hx ↦ huniq x hx⟩⟩

/-- Any two distinct members of a topological line arrangement have intersection of cardinality
$1$. -/
theorem IsTopologicalLineArrangement.ncard_inter_eq_one {𝒜 : Set (Set X)}
    (h𝒜 : IsTopologicalLineArrangement 𝒜) {L₁ L₂ : Set X}
    (hL₁ : L₁ ∈ 𝒜) (hL₂ : L₂ ∈ 𝒜) (hne : L₁ ≠ L₂) :
    (L₁ ∩ L₂).ncard = 1 :=
  ncard_eq_one.mpr (h𝒜.inter_eq_singleton hL₁ hL₂ hne)

/-- Distinct members of a topological line arrangement are never disjoint. -/
theorem IsTopologicalLineArrangement.not_disjoint {𝒜 : Set (Set X)}
    (h𝒜 : IsTopologicalLineArrangement 𝒜) {L₁ L₂ : Set X}
    (hL₁ : L₁ ∈ 𝒜) (hL₂ : L₂ ∈ 𝒜) (hne : L₁ ≠ L₂) :
    ¬ Disjoint L₁ L₂ := by
  obtain ⟨p, hp, -⟩ := h𝒜.existsUnique_inter hL₁ hL₂ hne
  rw [disjoint_iff_inter_eq_empty]
  exact ne_empty_iff_nonempty.mpr ⟨p, hp⟩

/-- No member of a topological line arrangement is contained in a distinct member of the same
arrangement. -/
theorem IsTopologicalLineArrangement.not_subset_of_ne {𝒜 : Set (Set X)}
    (h𝒜 : IsTopologicalLineArrangement 𝒜) {L₁ L₂ : Set X}
    (hL₁ : L₁ ∈ 𝒜) (hL₂ : L₂ ∈ 𝒜) (hne : L₁ ≠ L₂) :
    ¬ L₁ ⊆ L₂ := by
  intro hsub
  obtain ⟨p, hp⟩ := h𝒜.inter_eq_singleton hL₁ hL₂ hne
  have hL₁_eq : L₁ = {p} := by rwa [inter_eq_left.mpr hsub] at hp
  exact (h𝒜.isPseudoline hL₁).infinite (hL₁_eq ▸ finite_singleton p)

end TopologicalLineArrangement

end TopologicalSpace

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a pseudoline under a homeomorphism of ambient spaces is a pseudoline. -/
theorem isPseudoline_image (h : X ≃ₜ Y) {L : Set X}
    (hL : TopologicalSpace.IsPseudoline L) :
    TopologicalSpace.IsPseudoline (h '' L) := by
  rcases hL with ⟨⟨e⟩, hcompl⟩
  refine ⟨⟨(h.image L).symm.trans e⟩, ?_⟩
  rw [← Set.image_compl_eq h.bijective]
  exact hcompl.image h h.continuous.continuousOn

/-- Being a pseudoline is invariant under taking images along an ambient homeomorphism. -/
@[simp]
theorem isPseudoline_image_iff (h : X ≃ₜ Y) {L : Set X} :
    TopologicalSpace.IsPseudoline (h '' L) ↔ TopologicalSpace.IsPseudoline L :=
  ⟨fun hL ↦ h.symm_image_image L ▸ h.symm.isPseudoline_image hL, h.isPseudoline_image⟩

/-- Being a pseudoline is invariant under taking preimages along an ambient homeomorphism. -/
@[simp]
theorem isPseudoline_preimage_iff (h : X ≃ₜ Y) {M : Set Y} :
    TopologicalSpace.IsPseudoline (h ⁻¹' M) ↔ TopologicalSpace.IsPseudoline M := by
  rw [← h.image_symm, h.symm.isPseudoline_image_iff]

/-- The image of a topological line arrangement under an ambient homeomorphism is a topological
line arrangement. -/
theorem isTopologicalLineArrangement_image (h : X ≃ₜ Y) {𝒜 : Set (Set X)}
    (h𝒜 : TopologicalSpace.IsTopologicalLineArrangement 𝒜) :
    TopologicalSpace.IsTopologicalLineArrangement ((Set.image ⇑h) '' 𝒜) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨L, hL, rfl⟩
    exact h.isPseudoline_image (h𝒜.isPseudoline hL)
  · rintro _ ⟨L₁, hL₁, rfl⟩ _ ⟨L₂, hL₂, rfl⟩ hne
    have hLne : L₁ ≠ L₂ := fun hEq ↦ hne (congrArg (Set.image ⇑h) hEq)
    obtain ⟨p, ⟨hp₁, hp₂⟩, huniq⟩ := h𝒜.existsUnique_inter hL₁ hL₂ hLne
    refine ⟨h p, ⟨mem_image_of_mem h hp₁, mem_image_of_mem h hp₂⟩, ?_⟩
    rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₂eq⟩⟩
    have hx₂₁ : x₂ = x₁ := h.injective hx₂eq
    rw [hx₂₁] at hx₂
    exact congrArg h (huniq x₁ ⟨hx₁, hx₂⟩)

/-- Being a topological line arrangement is invariant under an ambient homeomorphism. -/
@[simp]
theorem isTopologicalLineArrangement_image_iff (h : X ≃ₜ Y) {𝒜 : Set (Set X)} :
    TopologicalSpace.IsTopologicalLineArrangement ((Set.image ⇑h) '' 𝒜) ↔
      TopologicalSpace.IsTopologicalLineArrangement 𝒜 := by
  refine ⟨fun himg ↦ ?_, h.isTopologicalLineArrangement_image⟩
  have hinv : (Set.image ⇑h.symm) '' ((Set.image ⇑h) '' 𝒜) = 𝒜 := by
    have hcomp : ∀ M : Set X, ⇑h.symm '' (⇑h '' M) = M := fun M ↦ by
      ext x
      simp
    ext L
    simp only [mem_image, exists_exists_and_eq_and, hcomp, exists_eq_right]
  exact hinv ▸ h.symm.isTopologicalLineArrangement_image himg

end Homeomorph

namespace Projectivization

section MapHomeomorph

variable {K V W U : Type*} [DivisionRing K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [AddCommGroup W] [Module K W] [TopologicalSpace W]
  [AddCommGroup U] [Module K U] [TopologicalSpace U]

/-- Homeomorphism $\mathbb{P}_K(V) \simeq_{\mathrm{top}} \mathbb{P}_K(W)$ on projectivizations
induced by a continuous $K$-linear equivalence $e : V \simeq_L W$. -/
def mapHomeomorph (e : V ≃L[K] W) : ℙ K V ≃ₜ ℙ K W where
  toFun := map e.toLinearMap e.injective
  invFun := map e.symm.toLinearMap e.symm.injective
  left_inv p := by
    induction p using ind with
    | h v hv => simp [map_mk]
  right_inv p := by
    induction p using ind with
    | h v hv => simp [map_mk]
  continuous_toFun := continuous_map e.injective e.continuous
  continuous_invFun := continuous_map e.symm.injective e.symm.continuous

/-- Definitional characterization of `Projectivization.mapHomeomorph` via `Projectivization.map`. -/
lemma mapHomeomorph_def (e : V ≃L[K] W) :
    ⇑(mapHomeomorph e) = map e.toLinearMap e.injective := by
  rfl

/-- Evaluation of `Projectivization.mapHomeomorph` at a projective point. -/
@[simp, grind =]
lemma mapHomeomorph_apply (e : V ≃L[K] W) (p : ℙ K V) :
    mapHomeomorph e p = map e.toLinearMap e.injective p := by
  rfl

/-- Evaluation of `Projectivization.mapHomeomorph` on homogeneous coordinates `[v]`. -/
lemma mapHomeomorph_mk (e : V ≃L[K] W) (v : V) (hv : v ≠ 0) :
    mapHomeomorph e (mk K v hv) =
      mk K (e v) (map_zero e.toLinearMap ▸ e.injective.ne hv) := by
  rfl

/-- The inverse of `Projectivization.mapHomeomorph e` is `Projectivization.mapHomeomorph e.symm`. -/
@[simp]
lemma mapHomeomorph_symm (e : V ≃L[K] W) :
    (mapHomeomorph e).symm = mapHomeomorph e.symm := by
  rfl

/-- `Projectivization.mapHomeomorph` sends the identity continuous linear equivalence to the
identity homeomorphism. -/
@[simp]
lemma mapHomeomorph_refl :
    mapHomeomorph (ContinuousLinearEquiv.refl K V) = Homeomorph.refl (ℙ K V) := by
  ext p
  induction p using ind with
  | h v hv => rfl

/-- `Projectivization.mapHomeomorph` respects composition of continuous linear equivalences. -/
lemma mapHomeomorph_trans (e₁ : V ≃L[K] W) (e₂ : W ≃L[K] U) :
    (mapHomeomorph e₁).trans (mapHomeomorph e₂) = mapHomeomorph (e₁.trans e₂) := by
  ext p
  induction p using ind with
  | h v hv => rfl

end MapHomeomorph

section OrthogonalLineField

variable {K : Type*} [Field K]

/-- The orthogonal projective line $\ell(v) = \{p \in \mathbb{P}_K(K^3) : p \perp v\}$ in the
projective plane $\mathbb{P}_K(K^3)$ determined by a dual point $v \in \mathbb{P}_K(K^3)$. -/
def orthogonalLine (v : ℙ K (Fin 3 → K)) : Set (ℙ K (Fin 3 → K)) :=
  {p | p.orthogonal v}

/-- Definitional unfolding of `Projectivization.orthogonalLine`. -/
lemma orthogonalLine_def (v : ℙ K (Fin 3 → K)) :
    orthogonalLine v = {p | p.orthogonal v} := by
  rfl

/-- A projective point $p$ lies on `Projectivization.orthogonalLine v` if and only if $p$ is
orthogonal to $v$. -/
@[simp, grind =]
lemma mem_orthogonalLine_iff {v p : ℙ K (Fin 3 → K)} :
    p ∈ orthogonalLine v ↔ p.orthogonal v :=
  Iff.rfl

/-- Incidence symmetry for `Projectivization.orthogonalLine`: $p \in \ell(v)$ if and only if
$v \in \ell(p)$. -/
lemma mem_orthogonalLine_comm {v p : ℙ K (Fin 3 → K)} :
    p ∈ orthogonalLine v ↔ v ∈ orthogonalLine p :=
  orthogonal_comm

/-- For any two distinct dual points $v, w \in \mathbb{P}_K(K^3)$, there exists a unique point
$p \in \mathbb{P}_K(K^3)$ lying on both $\ell(v)$ and $\ell(w)$. -/
theorem existsUnique_mem_orthogonalLine_inter {v w : ℙ K (Fin 3 → K)} (hvw : v ≠ w) :
    ∃! p : ℙ K (Fin 3 → K), p ∈ orthogonalLine v ∧ p ∈ orthogonalLine w := by
  induction v using ind with | h a ha =>
  induction w using ind with | h b hb =>
  have hab : crossProduct a b ≠ 0 :=
    mt (mk_eq_mk_iff_crossProduct_eq_zero ha hb).mpr hvw
  have hca : (mk K (crossProduct a b) hab).orthogonal (mk K a ha) := by
    rw [orthogonal_mk, dotProduct_comm, dot_self_cross]
  have hcb : (mk K (crossProduct a b) hab).orthogonal (mk K b hb) := by
    rw [orthogonal_mk, dotProduct_comm, dot_cross_self]
  refine ⟨mk K (crossProduct a b) hab, ⟨hca, hcb⟩, fun p ⟨hpv, hpw⟩ ↦ ?_⟩
  exact (Configuration.ofField.eq_or_eq_of_orthogonal hpv hca hpw hcb).resolve_right hvw

/-- The dual-line map $v \mapsto \ell(v)$ on $\mathbb{P}_K(K^3)$ is injective. -/
theorem orthogonalLine_injective :
    Function.Injective (orthogonalLine (K := K)) := by
  intro v w hvw
  induction v using ind with | h a ha =>
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  let σ : Equiv.Perm (Fin 3) := Equiv.swap j 2
  have hσ2 : σ 2 = j := Equiv.swap_apply_right j 2
  let x : Fin 3 → K := ![a (σ 2), 0, -a (σ 0)] ∘ σ.symm
  let y : Fin 3 → K := ![0, a (σ 2), -a (σ 1)] ∘ σ.symm
  have hx0 : x (σ 0) = a j := by simp [x, hσ2]
  have hy0 : y (σ 0) = 0 := by simp [y]
  have hy1 : y (σ 1) = a j := by simp [y, hσ2]
  have hx : x ≠ 0 := fun h ↦ hj (by simpa [h] using hx0.symm)
  have hy : y ≠ 0 := fun h ↦ hj (by simpa [h] using hy1.symm)
  have hxa : x ⬝ᵥ a = 0 := by
    rw [dotProduct, ← Equiv.sum_comp σ]
    simp only [Fin.sum_univ_three, x, Function.comp_apply, Equiv.symm_apply_apply,
      Matrix.cons_val]
    ring
  have hya : y ⬝ᵥ a = 0 := by
    rw [dotProduct, ← Equiv.sum_comp σ]
    simp only [Fin.sum_univ_three, y, Function.comp_apply, Equiv.symm_apply_apply,
      Matrix.cons_val]
    ring
  have hxy : mk K x hx ≠ mk K y hy := by
    intro h
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K x y hx hy).mp h
    have hc0 := congrFun hc (σ 0)
    simp only [Pi.smul_apply, smul_eq_mul, hy0, mul_zero, hx0] at hc0
    exact hj hc0.symm
  have hpxv : (mk K x hx).orthogonal (mk K a ha) := (orthogonal_mk hx ha).mpr hxa
  have hpyv : (mk K y hy).orthogonal (mk K a ha) := (orthogonal_mk hy ha).mpr hya
  have hpxw : (mk K x hx).orthogonal w :=
    mem_orthogonalLine_iff.mp (hvw ▸ mem_orthogonalLine_iff.mpr hpxv)
  have hpyw : (mk K y hy).orthogonal w :=
    mem_orthogonalLine_iff.mp (hvw ▸ mem_orthogonalLine_iff.mpr hpyv)
  exact (Configuration.ofField.eq_or_eq_of_orthogonal hpxv hpyv hpxw hpyw).resolve_left hxy

/-- Two orthogonal projective lines in $\mathbb{P}_K(K^3)$ coincide if and only if their defining
dual points coincide. -/
@[simp]
lemma orthogonalLine_eq_iff {v w : ℙ K (Fin 3 → K)} :
    orthogonalLine v = orthogonalLine w ↔ v = w :=
  orthogonalLine_injective.eq_iff

end OrthogonalLineField

section OrthogonalLineReal

private lemma isPseudoline_orthogonalLine_e2 :
    TopologicalSpace.IsPseudoline
      (orthogonalLine (mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp))) := by
  let e₂ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp)
  have hcompl_eq : (orthogonalLine e₂)ᶜ = affineOpen (K := ℝ) (2 : Fin 3) := by
    ext p
    induction p using ind with | h x hx =>
    simp only [mem_compl_iff, mem_orthogonalLine_iff, e₂, orthogonal_mk, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val, mul_zero, add_zero, zero_add, mul_one,
      mk_mem_affineOpen_iff]
  have hcompl_conn : IsConnected (orthogonalLine e₂)ᶜ := by
    rw [hcompl_eq]
    have himg : (affineOpenPartialHomeomorph (K := ℝ) (2 : Fin 3)).symm ''
        (univ : Set (Fin 2 → ℝ)) = affineOpen (K := ℝ) (2 : Fin 3) := by
      simpa using (affineOpenPartialHomeomorph (K := ℝ) (2 : Fin 3)).symm_image_target_eq_source
    rw [← himg]
    exact (isConnected_univ (α := Fin 2 → ℝ)).image _
      (by simpa using (affineOpenPartialHomeomorph (K := ℝ) (2 : Fin 3)).continuousOn_invFun)
  let ι : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x ↦ ![x 0, x 1, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    ext i
    fin_cases i
    · simpa [ι] using congrFun hxy 0
    · simpa [ι] using congrFun hxy 1
  have hrange : range (map ι hι_inj) = orthogonalLine e₂ := by
    ext p
    induction p using ind with | h x hx =>
    simp only [mem_range, e₂, mem_orthogonalLine_iff, orthogonal_mk,
      dotProduct, Fin.sum_univ_three, Matrix.cons_val, mul_zero, add_zero, zero_add, mul_one]
    constructor
    · rintro ⟨q, hq⟩
      induction q using ind with | h y hy =>
      rw [map_mk] at hq
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff ℝ _ _ _ hx).mp hq
      have hc2 := congrFun hc 2
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, ι, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val] at hc2
      exact (mul_eq_zero.mp hc2).resolve_left c.ne_zero
    · intro hx2
      have hxy0 : (![x 0, x 1] : Fin 2 → ℝ) ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i
        · simpa using congrFun h0 0
        · simpa using congrFun h0 1
        · exact hx2
      refine ⟨mk ℝ ![x 0, x 1] hxy0, ?_⟩
      rw [map_mk]
      congr 1
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hx2.symm
  let g : ℙ ℝ (Fin 2 → ℝ) → ↥(orthogonalLine e₂) :=
    Set.codRestrict (map ι hι_inj) (orthogonalLine e₂) (fun q ↦ hrange ▸ mem_range_self q)
  have hg_cont : Continuous g :=
    (continuous_map hι_inj ι.continuous_of_finiteDimensional).subtype_mk _
  have hg_inj : Function.Injective g := fun _ _ hq ↦
    map_injective ι hι_inj (congrArg Subtype.val hq)
  have hg_surj : Function.Surjective g := by
    rintro ⟨p, hp⟩
    rw [← hrange] at hp
    rcases hp with ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  let homeo : ℙ ℝ (Fin 2 → ℝ) ≃ₜ ↥(orthogonalLine e₂) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩) hg_cont
  exact ⟨⟨homeo.symm.trans lineHomeomorphCircle⟩, hcompl_conn⟩

private lemma exists_continuousLinearEquiv_third_eq_dotProduct {u : Fin 3 → ℝ} (hu : u ≠ 0) :
    ∃ T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), ∀ x : Fin 3 → ℝ, T x 2 = x ⬝ᵥ u := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  let σ : Equiv.Perm (Fin 3) := Equiv.swap j 2
  have hσ2 : u (σ 2) ≠ 0 := by simpa [σ] using hj
  let T_lin : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x ↦ ![x (σ 0), x (σ 1), x ⬝ᵥ u]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_dotProduct]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [smul_dotProduct]
      invFun := fun z ↦
        ![z 0, z 1, (z 2 - z 0 * u (σ 0) - z 1 * u (σ 1)) / u (σ 2)] ∘ σ.symm
      left_inv := fun x ↦ by
        have hdot : x ⬝ᵥ u = x (σ 0) * u (σ 0) + x (σ 1) * u (σ 1) + x (σ 2) * u (σ 2) := by
          rw [dotProduct, ← Equiv.sum_comp σ]
          simp [Fin.sum_univ_three, add_assoc]
        ext i
        obtain ⟨k, rfl⟩ : ∃ k : Fin 3, σ k = i := ⟨σ.symm i, σ.apply_symm_apply i⟩
        fin_cases k
        · simp
        · simp
        · dsimp only [Function.comp_apply]
          rw [σ.symm_apply_apply]
          change (x ⬝ᵥ u - x (σ 0) * u (σ 0) - x (σ 1) * u (σ 1)) / u (σ 2) = x (σ 2)
          rw [hdot]
          field_simp [hσ2]
          ring
      right_inv := fun z ↦ by
        ext i
        fin_cases i
        · simp
        · simp
        · dsimp only
          change
            (![z 0, z 1, (z 2 - z 0 * u (σ 0) - z 1 * u (σ 1)) / u (σ 2)] ∘ σ.symm) ⬝ᵥ u = z 2
          rw [dotProduct, ← Equiv.sum_comp σ]
          simp only [Fin.sum_univ_three, Function.comp_apply, Equiv.symm_apply_apply,
            Matrix.cons_val]
          field_simp [hσ2]
          ring }
  exact ⟨T_lin.toContinuousLinearEquiv, fun _ ↦ rfl⟩

/-- Over $\mathbb{R}$, every orthogonal projective line $\ell(v)$ in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ is a pseudoline. -/
theorem isPseudoline_orthogonalLine (v : ℙ ℝ (Fin 3 → ℝ)) :
    TopologicalSpace.IsPseudoline (orthogonalLine v) := by
  induction v using ind with | h u hu =>
  obtain ⟨T, hT⟩ := exists_continuousLinearEquiv_third_eq_dotProduct hu
  let e₂ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp)
  have hpre : mapHomeomorph T ⁻¹' orthogonalLine e₂ = orthogonalLine (mk ℝ u hu) := by
    ext p
    induction p using ind with | h x hx =>
    rw [mem_preimage, mapHomeomorph_mk, mem_orthogonalLine_iff, mem_orthogonalLine_iff,
      orthogonal_mk, orthogonal_mk]
    have he₂ : T x ⬝ᵥ (![0, 0, 1] : Fin 3 → ℝ) = T x 2 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [he₂, hT x]
  rw [← hpre, (mapHomeomorph T).isPseudoline_preimage_iff]
  exact isPseudoline_orthogonalLine_e2

/-- For every subset $S \subseteq \mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$, the family
$\{\ell(v) : v \in S\}$ of orthogonal projective lines is a topological line arrangement in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$. -/
theorem isTopologicalLineArrangement_image_orthogonalLine (S : Set (ℙ ℝ (Fin 3 → ℝ))) :
    TopologicalSpace.IsTopologicalLineArrangement (orthogonalLine '' S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact isPseudoline_orthogonalLine v
  · rintro _ ⟨v, -, rfl⟩ _ ⟨w, -, rfl⟩ hne
    exact existsUnique_mem_orthogonalLine_inter (fun hvw ↦ hne (congrArg orthogonalLine hvw))

/-- Positive non-vacuity witness: the real projective plane
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ contains a pseudoline. -/
theorem exists_isPseudoline_projectivization :
    ∃ L : Set (ℙ ℝ (Fin 3 → ℝ)), TopologicalSpace.IsPseudoline L :=
  ⟨orthogonalLine (mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp)),
    isPseudoline_orthogonalLine _⟩

/-- Negative separation witness: the real projective plane
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ admits subsets that are not pseudolines. -/
theorem exists_not_isPseudoline_projectivization :
    ∃ L : Set (ℙ ℝ (Fin 3 → ℝ)), ¬ TopologicalSpace.IsPseudoline L :=
  ⟨∅, TopologicalSpace.not_isPseudoline_empty⟩

/-- Positive non-vacuity witness: the three coordinate projective lines in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ form a topological line arrangement of cardinality $3$. -/
theorem exists_isTopologicalLineArrangement_three_orthogonalLines :
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))),
      𝒜.ncard = 3 ∧ TopologicalSpace.IsTopologicalLineArrangement 𝒜 := by
  let p₀ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ (Pi.single 0 1) (by simp)
  let p₁ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ (Pi.single 1 1) (by simp)
  let p₂ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ (Pi.single 2 1) (by simp)
  have h01 : p₀ ≠ p₁ := mk_single_injective.ne (by decide)
  have h02 : p₀ ≠ p₂ := mk_single_injective.ne (by decide)
  have h12 : p₁ ≠ p₂ := mk_single_injective.ne (by decide)
  let S : Set (ℙ ℝ (Fin 3 → ℝ)) := {p₀, p₁, p₂}
  have hScard : S.ncard = 3 := by
    rw [ncard_insert_of_notMem, ncard_pair h12]
    simp [h01, h02]
  refine ⟨orthogonalLine '' S, ?_, isTopologicalLineArrangement_image_orthogonalLine S⟩
  rwa [ncard_image_of_injective S orthogonalLine_injective]

/-- Negative separation witness: the real projective plane
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ admits families of subsets that are not topological line
arrangements. -/
theorem exists_not_isTopologicalLineArrangement_projectivization :
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))),
      ¬ TopologicalSpace.IsTopologicalLineArrangement 𝒜 :=
  ⟨{∅}, by
    rw [TopologicalSpace.isTopologicalLineArrangement_singleton_iff]
    exact TopologicalSpace.not_isPseudoline_empty⟩

end OrthogonalLineReal

end Projectivization

namespace TauCeti.RealProjectiveSpace

/-- The great-circle projective line $\ell_{\mathbb{RP}^2}(v) = \Psi^{-1}(\ell(v))$ in the
antipodal sphere quotient $\mathbb{RP}^2$ corresponding to a dual projective point
$v \in \mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ under
`TauCeti.RealProjectiveSpace.homeomorphProjectivization 2`. -/
noncomputable def greatCircleLine (v : ℙ ℝ (Fin 3 → ℝ)) : Set (RealProjectiveSpace 2) :=
  (homeomorphProjectivization 2) ⁻¹' Projectivization.orthogonalLine v

/-- Definitional unfolding of `TauCeti.RealProjectiveSpace.greatCircleLine`. -/
lemma greatCircleLine_def (v : ℙ ℝ (Fin 3 → ℝ)) :
    greatCircleLine v =
      (homeomorphProjectivization 2) ⁻¹' Projectivization.orthogonalLine v := by
  rfl

/-- Membership characterization for `TauCeti.RealProjectiveSpace.greatCircleLine`: a point
$x \in \mathbb{RP}^2$ lies on $\ell_{\mathbb{RP}^2}(v)$ if and only if its projective image
$\Psi(x)$ is orthogonal to $v$. -/
@[simp, grind =]
lemma mem_greatCircleLine_iff {v : ℙ ℝ (Fin 3 → ℝ)} {x : RealProjectiveSpace 2} :
    x ∈ greatCircleLine v ↔ (homeomorphProjectivization 2 x).orthogonal v :=
  Iff.rfl

/-- The great-circle line map $v \mapsto \ell_{\mathbb{RP}^2}(v)$ is injective. -/
theorem greatCircleLine_injective :
    Function.Injective greatCircleLine := by
  intro v w hvw
  apply Projectivization.orthogonalLine_injective
  exact (homeomorphProjectivization 2).surjective.preimage_injective hvw

/-- Two great-circle lines in $\mathbb{RP}^2$ coincide if and only if their defining dual points
coincide. -/
@[simp]
lemma greatCircleLine_eq_iff {v w : ℙ ℝ (Fin 3 → ℝ)} :
    greatCircleLine v = greatCircleLine w ↔ v = w :=
  greatCircleLine_injective.eq_iff

/-- Every great-circle projective line in $\mathbb{RP}^2$ is a pseudoline. -/
theorem isPseudoline_greatCircleLine (v : ℙ ℝ (Fin 3 → ℝ)) :
    TopologicalSpace.IsPseudoline (greatCircleLine v) := by
  rw [greatCircleLine_def, (homeomorphProjectivization 2).isPseudoline_preimage_iff]
  exact Projectivization.isPseudoline_orthogonalLine v

/-- For every subset $S \subseteq \mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$, the family
$\{\ell_{\mathbb{RP}^2}(v) : v \in S\}$ of great-circle lines is a topological line arrangement in
$\mathbb{RP}^2$. -/
theorem isTopologicalLineArrangement_image_greatCircleLine (S : Set (ℙ ℝ (Fin 3 → ℝ))) :
    TopologicalSpace.IsTopologicalLineArrangement (greatCircleLine '' S) := by
  have himg : greatCircleLine '' S =
      (Set.image ⇑(homeomorphProjectivization 2).symm) ''
        (Projectivization.orthogonalLine '' S) := by
    ext L
    simp only [mem_image, exists_exists_and_eq_and, Homeomorph.image_symm, greatCircleLine_def]
  rw [himg, (homeomorphProjectivization 2).symm.isTopologicalLineArrangement_image_iff]
  exact Projectivization.isTopologicalLineArrangement_image_orthogonalLine S

/-- Positive non-vacuity witness: $\mathbb{RP}^2$ contains a pseudoline. -/
theorem exists_isPseudoline_realProjectiveSpace :
    ∃ L : Set (RealProjectiveSpace 2), TopologicalSpace.IsPseudoline L :=
  ⟨greatCircleLine (Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp)),
    isPseudoline_greatCircleLine _⟩

/-- Negative separation witness: $\mathbb{RP}^2$ admits subsets that are not pseudolines. -/
theorem exists_not_isPseudoline_realProjectiveSpace :
    ∃ L : Set (RealProjectiveSpace 2), ¬ TopologicalSpace.IsPseudoline L :=
  ⟨∅, TopologicalSpace.not_isPseudoline_empty⟩

/-- Positive non-vacuity witness: $\mathbb{RP}^2$ admits a topological line arrangement of
cardinality $3$. -/
theorem exists_isTopologicalLineArrangement_realProjectiveSpace :
    ∃ 𝒜 : Set (Set (RealProjectiveSpace 2)),
      𝒜.ncard = 3 ∧ TopologicalSpace.IsTopologicalLineArrangement 𝒜 := by
  obtain ⟨𝒜₀, hcard, h𝒜₀⟩ :=
    Projectivization.exists_isTopologicalLineArrangement_three_orthogonalLines
  refine ⟨(Set.image ⇑(homeomorphProjectivization 2).symm) '' 𝒜₀, ?_,
    (homeomorphProjectivization 2).symm.isTopologicalLineArrangement_image h𝒜₀⟩
  have hinj : Function.Injective (Set.image ⇑(homeomorphProjectivization 2).symm) :=
    (homeomorphProjectivization 2).symm.injective.image_injective
  rwa [ncard_image_of_injective 𝒜₀ hinj]

/-- Negative separation witness: $\mathbb{RP}^2$ admits families of subsets that are not
topological line arrangements. -/
theorem exists_not_isTopologicalLineArrangement_realProjectiveSpace :
    ∃ 𝒜 : Set (Set (RealProjectiveSpace 2)),
      ¬ TopologicalSpace.IsTopologicalLineArrangement 𝒜 :=
  ⟨{∅}, by
    rw [TopologicalSpace.isTopologicalLineArrangement_singleton_iff]
    exact TopologicalSpace.not_isPseudoline_empty⟩

end TauCeti.RealProjectiveSpace
