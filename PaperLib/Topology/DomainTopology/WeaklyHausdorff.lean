module

public import PaperLib.Topology.DomainTopology.CoSober
public import PaperLib.Topology.DomainTopology.UpperVietoris
import Mathlib.Topology.AlexandrovDiscrete

/-!
# Weakly Hausdorff Spaces, Coherent Spaces, and Strongly Well-Filtered Spaces

This module develops Keimel–Lawson weakly Hausdorff topological spaces
(`TopologicalSpace.WeaklyHausdorffSpace`), coherent topological spaces
(`TopologicalSpace.IsCoherentSpace`), and Xu's strongly well-filtered spaces
(`TopologicalSpace.IsStronglyWellFilteredSpace`), together with their basic permanence properties,
the preservation of well-filteredness under the Smyth powerspace functor
`UpperVietorisSpace (nonemptyCompactSaturateds X)`, and nontrivial separating witnesses.

## Main declarations

- `TopologicalSpace.IsCoherentSpace`, `TopologicalSpace.isCoherentSpace_def`,
  `TopologicalSpace.isCoherentSpace_iff`, `TopologicalSpace.IsCompactSaturated.inter`,
  `TopologicalSpace.IsCoherentSpace.of_t2Space`, `TopologicalSpace.IsCoherentSpace.homeomorph`,
  `TopologicalSpace.isCoherentSpace_congr`: coherent spaces in which binary intersections of
  compact saturated sets remain compact saturated.
- `TopologicalSpace.WeaklyHausdorffSpace`, `TopologicalSpace.weaklyHausdorffSpace_def`,
  `TopologicalSpace.weaklyHausdorffSpace_iff`, `TopologicalSpace.WeaklyHausdorffSpace.of_t2Space`,
  `TopologicalSpace.t2Space_iff_t1Space_and_weaklyHausdorffSpace`,
  `TopologicalSpace.WeaklyHausdorffSpace.of_alexandrovDiscrete`,
  `TopologicalSpace.WeaklyHausdorffSpace.sum`,
  `TopologicalSpace.WeaklyHausdorffSpace.homeomorph`,
  `TopologicalSpace.weaklyHausdorffSpace_congr`: Keimel–Lawson weakly Hausdorff spaces and their
  characterization via $T_1$ separation, Alexandrov-discrete spaces, and finite topological sums.
- `TopologicalSpace.IsStronglyWellFilteredSpace`,
  `TopologicalSpace.isStronglyWellFilteredSpace_def`,
  `TopologicalSpace.isStronglyWellFilteredSpace_iff`,
  `TopologicalSpace.IsStronglyWellFilteredSpace.isWellFilteredSpace`,
  `TopologicalSpace.IsStronglyWellFilteredSpace.of_isCoherentSpace_of_isWellFilteredSpace`,
  `TopologicalSpace.IsWellFilteredSpace.sInter_isCompactSaturated`,
  `TopologicalSpace.IsWellFilteredSpace.upperVietoris_nonemptyCompactSaturateds`: strongly
  well-filtered spaces, their equivalence with well-filteredness in the coherent case, and
  preservation of well-filteredness by the Smyth powerspace construction.
- `TopologicalSpace.weaklyHausdorffSpace_real`, `TopologicalSpace.isCoherentSpace_real`,
  `TopologicalSpace.isStronglyWellFilteredSpace_real`,
  `TopologicalSpace.not_weaklyHausdorffSpace_cofinite_nat`: nontrivial positive and negative
  separating witnesses.

## References

* Rongqi Xiao, Xiaodong Jia, *Coherence of Smyth powerspaces*, arXiv:2607.05828 (2026) (source
  licensed under CC0 1.0).
-/

public section

open Set Filter Topology

namespace TopologicalSpace

/-! ### Coherent topological spaces -/

section Coherent

/-- A topological space $X$ is *coherent* if the intersection of any two compact saturated subsets
of $X$ is again compact saturated. -/
class IsCoherentSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Binary intersections of compact saturated sets are compact saturated. -/
  isCompactSaturated_inter : ∀ ⦃Q₁ Q₂ : Set X⦄,
    IsCompactSaturated Q₁ → IsCompactSaturated Q₂ → IsCompactSaturated (Q₁ ∩ Q₂)

/-- Explicit formula for `TopologicalSpace.IsCoherentSpace`. -/
theorem isCoherentSpace_def (X : Type*) [TopologicalSpace X] :
    IsCoherentSpace X ↔ ∀ ⦃Q₁ Q₂ : Set X⦄,
      IsCompactSaturated Q₁ → IsCompactSaturated Q₂ → IsCompactSaturated (Q₁ ∩ Q₂) :=
  ⟨fun h ↦ h.isCompactSaturated_inter, fun h ↦ ⟨h⟩⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unfolding equivalence for `TopologicalSpace.IsCoherentSpace`. -/
@[simp, grind =]
theorem isCoherentSpace_iff :
    IsCoherentSpace X ↔ ∀ ⦃Q₁ Q₂ : Set X⦄,
      IsCompactSaturated Q₁ → IsCompactSaturated Q₂ → IsCompactSaturated (Q₁ ∩ Q₂) :=
  isCoherentSpace_def X

/-- In a coherent space, the intersection of two compact saturated sets is compact saturated. -/
theorem IsCompactSaturated.inter [IsCoherentSpace X] {Q₁ Q₂ : Set X}
    (h₁ : IsCompactSaturated Q₁) (h₂ : IsCompactSaturated Q₂) :
    IsCompactSaturated (Q₁ ∩ Q₂) :=
  IsCoherentSpace.isCompactSaturated_inter h₁ h₂

/-- Every Hausdorff space is coherent. -/
theorem IsCoherentSpace.of_t2Space [T2Space X] : IsCoherentSpace X := by
  refine ⟨fun Q₁ Q₂ h₁ h₂ ↦ ?_⟩
  rw [isCompactSaturated_iff_isCompact] at h₁ h₂ ⊢
  exact h₁.inter_right h₂.isClosed

/-- Coherence is preserved under homeomorphisms. -/
theorem IsCoherentSpace.homeomorph [IsCoherentSpace X] (e : X ≃ₜ Y) : IsCoherentSpace Y := by
  refine ⟨fun Q₁ Q₂ h₁ h₂ ↦ ?_⟩
  have h1' : IsCompactSaturated (e ⁻¹' Q₁) := (e.isCompactSaturated_preimage).mpr h₁
  have h2' : IsCompactSaturated (e ⁻¹' Q₂) := (e.isCompactSaturated_preimage).mpr h₂
  have h12 : IsCompactSaturated (e ⁻¹' (Q₁ ∩ Q₂)) := h1'.inter h2'
  exact (e.isCompactSaturated_preimage).mp h12

/-- Homeomorphic spaces have equivalent coherence properties. -/
theorem isCoherentSpace_congr (e : X ≃ₜ Y) : IsCoherentSpace X ↔ IsCoherentSpace Y :=
  ⟨fun h ↦ @IsCoherentSpace.homeomorph X Y _ _ h e,
    fun h ↦ @IsCoherentSpace.homeomorph Y X _ _ h e.symm⟩

end Coherent

/-! ### Weakly Hausdorff topological spaces -/

section WeaklyHausdorff

/-- A topological space $X$ is *weakly Hausdorff* (Keimel–Lawson) if for all compact saturated
subsets $Q_1, Q_2 \subseteq X$ and every open neighborhood $W$ of $Q_1 \cap Q_2$, there exist
open neighborhoods $U \supseteq Q_1$ and $V \supseteq Q_2$ with $U \cap V \subseteq W$. -/
class WeaklyHausdorffSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Open separation of compact saturated sets around their intersection. -/
  exists_open_superset_inter_subset : ∀ ⦃Q₁ Q₂ W : Set X⦄,
    IsCompactSaturated Q₁ → IsCompactSaturated Q₂ → IsOpen W → Q₁ ∩ Q₂ ⊆ W →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Q₁ ⊆ U ∧ Q₂ ⊆ V ∧ U ∩ V ⊆ W

/-- Explicit formula for `TopologicalSpace.WeaklyHausdorffSpace`. -/
theorem weaklyHausdorffSpace_def (X : Type*) [TopologicalSpace X] :
    WeaklyHausdorffSpace X ↔ ∀ ⦃Q₁ Q₂ W : Set X⦄,
      IsCompactSaturated Q₁ → IsCompactSaturated Q₂ → IsOpen W → Q₁ ∩ Q₂ ⊆ W →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Q₁ ⊆ U ∧ Q₂ ⊆ V ∧ U ∩ V ⊆ W :=
  ⟨fun h ↦ h.exists_open_superset_inter_subset, fun h ↦ ⟨h⟩⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unfolding equivalence for `TopologicalSpace.WeaklyHausdorffSpace`. -/
@[simp, grind =]
theorem weaklyHausdorffSpace_iff :
    WeaklyHausdorffSpace X ↔ ∀ ⦃Q₁ Q₂ W : Set X⦄,
      IsCompactSaturated Q₁ → IsCompactSaturated Q₂ → IsOpen W → Q₁ ∩ Q₂ ⊆ W →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Q₁ ⊆ U ∧ Q₂ ⊆ V ∧ U ∩ V ⊆ W :=
  weaklyHausdorffSpace_def X

/-- Every Hausdorff space is weakly Hausdorff. -/
theorem WeaklyHausdorffSpace.of_t2Space [T2Space X] : WeaklyHausdorffSpace X := by
  refine ⟨fun Q₁ Q₂ W h₁ h₂ hW hsub ↦ ?_⟩
  let N : Set (X × X) := (diagonal X)ᶜ ∪ Prod.fst ⁻¹' W
  have hN_open : IsOpen N := isClosed_diagonal.isOpen_compl.union (hW.preimage continuous_fst)
  have hprod : Q₁ ×ˢ Q₂ ⊆ N := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : x = y
    · subst hxy
      exact Or.inr (hsub ⟨hx, hy⟩)
    · exact Or.inl hxy
  obtain ⟨U, V, hU, hV, hQ₁U, hQ₂V, hUV⟩ :=
    generalized_tube_lemma h₁.isCompact h₂.isCompact hN_open hprod
  refine ⟨U, V, hU, hV, hQ₁U, hQ₂V, fun x ⟨hxU, hxV⟩ ↦ ?_⟩
  rcases hUV (mk_mem_prod hxU hxV) with hne | hxW
  · exact (hne rfl).elim
  · exact hxW

/-- A topological space is Hausdorff if and only if it is $T_1$ and weakly Hausdorff. -/
theorem t2Space_iff_t1Space_and_weaklyHausdorffSpace :
    T2Space X ↔ T1Space X ∧ WeaklyHausdorffSpace X := by
  refine ⟨fun h ↦ ⟨inferInstance, .of_t2Space⟩, fun ⟨hT1, hWH⟩ ↦ ⟨fun x y hxy ↦ ?_⟩⟩
  have hx : IsCompactSaturated ({x} : Set X) :=
    isCompactSaturated_iff_isCompact.mpr isCompact_singleton
  have hy : IsCompactSaturated ({y} : Set X) :=
    isCompactSaturated_iff_isCompact.mpr isCompact_singleton
  have hdisj : ({x} : Set X) ∩ {y} ⊆ ∅ := by
    intro z ⟨hzx, hzy⟩
    exact hxy (hzx.symm.trans hzy)
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
    hWH.exists_open_superset_inter_subset hx hy isOpen_empty hdisj
  exact ⟨U, V, hU, hV, hxU rfl, hyV rfl,
    Set.disjoint_iff_inter_eq_empty.mpr (subset_empty_iff.mp hUV)⟩

/-- Every Alexandrov-discrete space (in particular, every poset equipped with the Alexandroff
topology of upper sets) is weakly Hausdorff. -/
theorem WeaklyHausdorffSpace.of_alexandrovDiscrete [AlexandrovDiscrete X] :
    WeaklyHausdorffSpace X := by
  refine ⟨fun Q₁ Q₂ _ h₁ h₂ _ hsub ↦ ?_⟩
  have hQ₁_open : IsOpen Q₁ := by
    rw [← nhdsKer_eq_iff_isOpen]
    refine Subset.antisymm (fun x hx ↦ ?_) subset_nhdsKer
    obtain ⟨y, hy, hxy⟩ := mem_nhdsKer_iff_specializes.mp hx
    exact h₁.stableUnderGeneralization hxy hy
  have hQ₂_open : IsOpen Q₂ := by
    rw [← nhdsKer_eq_iff_isOpen]
    refine Subset.antisymm (fun x hx ↦ ?_) subset_nhdsKer
    obtain ⟨y, hy, hxy⟩ := mem_nhdsKer_iff_specializes.mp hx
    exact h₂.stableUnderGeneralization hxy hy
  exact ⟨Q₁, Q₂, hQ₁_open, hQ₂_open, Subset.rfl, Subset.rfl, hsub⟩

private lemma isCompactSaturated_preimage_inl {Q : Set (X ⊕ Y)} (hQ : IsCompactSaturated Q) :
    IsCompactSaturated (Sum.inl ⁻¹' Q) := by
  refine ⟨(Topology.IsClosedEmbedding.inl).isCompact_preimage hQ.isCompact, fun x₁ x₂ hsp hx₂ ↦ ?_⟩
  exact hQ.stableUnderGeneralization (hsp.map continuous_inl) hx₂

private lemma isCompactSaturated_preimage_inr {Q : Set (X ⊕ Y)} (hQ : IsCompactSaturated Q) :
    IsCompactSaturated (Sum.inr ⁻¹' Q) := by
  refine ⟨(Topology.IsClosedEmbedding.inr).isCompact_preimage hQ.isCompact, fun y₁ y₂ hsp hy₂ ↦ ?_⟩
  exact hQ.stableUnderGeneralization (hsp.map continuous_inr) hy₂

/-- Finite topological sums preserve weak Hausdorffness. -/
theorem WeaklyHausdorffSpace.sum [WeaklyHausdorffSpace X] [WeaklyHausdorffSpace Y] :
    WeaklyHausdorffSpace (X ⊕ Y) := by
  refine ⟨fun Q₁ Q₂ W h₁ h₂ hW hsub ↦ ?_⟩
  have hsubX : (Sum.inl ⁻¹' Q₁) ∩ (Sum.inl ⁻¹' Q₂) ⊆ Sum.inl ⁻¹' W :=
    fun x hx ↦ hsub ⟨hx.1, hx.2⟩
  have hsubY : (Sum.inr ⁻¹' Q₁) ∩ (Sum.inr ⁻¹' Q₂) ⊆ Sum.inr ⁻¹' W :=
    fun y hy ↦ hsub ⟨hy.1, hy.2⟩
  obtain ⟨UX, VX, hUXo, hVXo, hQ₁X, hQ₂X, hUVX⟩ :=
    WeaklyHausdorffSpace.exists_open_superset_inter_subset
      (isCompactSaturated_preimage_inl h₁) (isCompactSaturated_preimage_inl h₂)
      (hW.preimage continuous_inl) hsubX
  obtain ⟨UY, VY, hUYo, hVYo, hQ₁Y, hQ₂Y, hUVY⟩ :=
    WeaklyHausdorffSpace.exists_open_superset_inter_subset
      (isCompactSaturated_preimage_inr h₁) (isCompactSaturated_preimage_inr h₂)
      (hW.preimage continuous_inr) hsubY
  let U : Set (X ⊕ Y) := Sum.inl '' UX ∪ Sum.inr '' UY
  let V : Set (X ⊕ Y) := Sum.inl '' VX ∪ Sum.inr '' VY
  have hUo : IsOpen U := by
    rw [isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · have : Sum.inl ⁻¹' U = UX := by ext x; simp [U]
      rwa [this]
    · have : Sum.inr ⁻¹' U = UY := by ext y; simp [U]
      rwa [this]
  have hVo : IsOpen V := by
    rw [isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · have : Sum.inl ⁻¹' V = VX := by ext x; simp [V]
      rwa [this]
    · have : Sum.inr ⁻¹' V = VY := by ext y; simp [V]
      rwa [this]
  refine ⟨U, V, hUo, hVo, ?_, ?_, ?_⟩
  · rintro (x | y) hmem
    · exact Or.inl ⟨x, hQ₁X hmem, rfl⟩
    · exact Or.inr ⟨y, hQ₁Y hmem, rfl⟩
  · rintro (x | y) hmem
    · exact Or.inl ⟨x, hQ₂X hmem, rfl⟩
    · exact Or.inr ⟨y, hQ₂Y hmem, rfl⟩
  · rintro (x | y) ⟨hxU, hxV⟩
    · simp only [U, V, mem_union, mem_image, reduceCtorEq, and_false, exists_false, or_false,
        Sum.inl.injEq, exists_eq_right] at hxU hxV
      exact hUVX ⟨hxU, hxV⟩
    · simp only [U, V, mem_union, mem_image, reduceCtorEq, and_false, exists_false, false_or,
        Sum.inr.injEq, exists_eq_right] at hxU hxV
      exact hUVY ⟨hxU, hxV⟩

/-- Weak Hausdorffness is preserved under homeomorphisms. -/
theorem WeaklyHausdorffSpace.homeomorph [WeaklyHausdorffSpace X] (e : X ≃ₜ Y) :
    WeaklyHausdorffSpace Y := by
  refine ⟨fun Q₁ Q₂ W h₁ h₂ hW hsub ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hQ₁U, hQ₂V, hUV⟩ :=
    WeaklyHausdorffSpace.exists_open_superset_inter_subset
      ((e.isCompactSaturated_preimage).mpr h₁) ((e.isCompactSaturated_preimage).mpr h₂)
      (hW.preimage e.continuous) (fun x hx ↦ hsub ⟨hx.1, hx.2⟩)
  refine ⟨e.symm ⁻¹' U, e.symm ⁻¹' V, hU.preimage e.symm.continuous,
    hV.preimage e.symm.continuous, ?_, ?_, ?_⟩
  · intro y hy
    exact hQ₁U (by simpa using hy)
  · intro y hy
    exact hQ₂V (by simpa using hy)
  · intro y ⟨hyU, hyV⟩
    have hyW : e (e.symm y) ∈ W := hUV ⟨hyU, hyV⟩
    simpa using hyW

/-- Homeomorphic spaces have equivalent weak Hausdorffness properties. -/
theorem weaklyHausdorffSpace_congr (e : X ≃ₜ Y) :
    WeaklyHausdorffSpace X ↔ WeaklyHausdorffSpace Y :=
  ⟨fun h ↦ @WeaklyHausdorffSpace.homeomorph X Y _ _ h e,
    fun h ↦ @WeaklyHausdorffSpace.homeomorph Y X _ _ h e.symm⟩

end WeaklyHausdorff

/-! ### Strongly well-filtered spaces and preservation by Smyth powerspaces -/

section StronglyWellFiltered

/-- A topological space $X$ is *strongly well-filtered* (Xu) if for every filtered family
$\mathcal{F}$ of compact saturated subsets of $X$, every compact saturated subset $K \subseteq X$,
and every open subset $U \subseteq X$, whenever $\bigcap_{Q \in \mathcal{F}} (Q \cap K) \subseteq U$
there exists $Q \in \mathcal{F}$ such that $Q \cap K \subseteq U$. -/
class IsStronglyWellFilteredSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Filtered intersections intersected with a fixed compact saturated set factor through open
  supersets. -/
  exists_inter_subset : ∀ ⦃ℱ : Set (Set X)⦄,
    IsFilteredFamily ℱ → (∀ Q ∈ ℱ, IsCompactSaturated Q) →
      ∀ ⦃K U : Set X⦄, IsCompactSaturated K → IsOpen U →
        (⋂ Q ∈ ℱ, Q ∩ K) ⊆ U → ∃ Q ∈ ℱ, Q ∩ K ⊆ U

/-- Explicit formula for `TopologicalSpace.IsStronglyWellFilteredSpace`. -/
theorem isStronglyWellFilteredSpace_def (X : Type*) [TopologicalSpace X] :
    IsStronglyWellFilteredSpace X ↔ ∀ ⦃ℱ : Set (Set X)⦄,
      IsFilteredFamily ℱ → (∀ Q ∈ ℱ, IsCompactSaturated Q) →
        ∀ ⦃K U : Set X⦄, IsCompactSaturated K → IsOpen U →
          (⋂ Q ∈ ℱ, Q ∩ K) ⊆ U → ∃ Q ∈ ℱ, Q ∩ K ⊆ U :=
  ⟨fun h ↦ h.exists_inter_subset, fun h ↦ ⟨h⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- Unfolding equivalence for `TopologicalSpace.IsStronglyWellFilteredSpace`. -/
@[simp, grind =]
theorem isStronglyWellFilteredSpace_iff :
    IsStronglyWellFilteredSpace X ↔ ∀ ⦃ℱ : Set (Set X)⦄,
      IsFilteredFamily ℱ → (∀ Q ∈ ℱ, IsCompactSaturated Q) →
        ∀ ⦃K U : Set X⦄, IsCompactSaturated K → IsOpen U →
          (⋂ Q ∈ ℱ, Q ∩ K) ⊆ U → ∃ Q ∈ ℱ, Q ∩ K ⊆ U :=
  isStronglyWellFilteredSpace_def X

/-- Every strongly well-filtered space is well-filtered. -/
theorem IsStronglyWellFilteredSpace.isWellFilteredSpace [IsStronglyWellFilteredSpace X] :
    IsWellFilteredSpace X := by
  rw [isWellFilteredSpace_iff]
  intro ℱ hℱ hQ U hU hsub
  obtain ⟨Q₀, hQ₀⟩ := hℱ.nonempty
  have hinter : (⋂ Q ∈ ℱ, Q ∩ Q₀) ⊆ U := by
    intro x hx
    apply hsub
    rw [mem_sInter]
    intro Q hQF
    exact (mem_iInter₂.mp hx Q hQF).1
  obtain ⟨Q₁, hQ₁, hQ₁sub⟩ :=
    IsStronglyWellFilteredSpace.exists_inter_subset hℱ hQ (hQ Q₀ hQ₀) hU hinter
  obtain ⟨Q₂, hQ₂, hQ₂₁, hQ₂₀⟩ := hℱ.directedOn Q₁ hQ₁ Q₀ hQ₀
  exact ⟨Q₂, hQ₂, fun x hx ↦ hQ₁sub ⟨hQ₂₁ hx, hQ₂₀ hx⟩⟩

/-- Every coherent well-filtered space is strongly well-filtered. -/
theorem IsStronglyWellFilteredSpace.of_isCoherentSpace_of_isWellFilteredSpace
    [IsCoherentSpace X] [IsWellFilteredSpace X] : IsStronglyWellFilteredSpace X := by
  refine ⟨fun ℱ hℱ hQ K U hK hU hsub ↦ ?_⟩
  let ℱ' : Set (Set X) := (fun Q ↦ Q ∩ K) '' ℱ
  have hℱ' : IsFilteredFamily ℱ' := hℱ.image_of_monotone fun _ _ h ↦ inter_subset_inter_left K h
  have hQ' : ∀ M ∈ ℱ', IsCompactSaturated M := by
    rintro _ ⟨Q, hQF, rfl⟩
    exact (hQ Q hQF).inter hK
  have hsub' : ⋂₀ ℱ' ⊆ U := by
    intro x hx
    apply hsub
    rw [mem_iInter₂]
    intro Q hQF
    exact mem_sInter.mp hx (Q ∩ K) ⟨Q, hQF, rfl⟩
  obtain ⟨_, ⟨Q, hQF, rfl⟩, hQU⟩ :=
    (isWellFilteredSpace_iff X).mp inferInstance hℱ' hQ' hU hsub'
  exact ⟨Q, hQF, hQU⟩

/-- In a well-filtered space, the intersection of any filtered family of compact saturated sets is
compact saturated. -/
theorem IsWellFilteredSpace.sInter_isCompactSaturated [IsWellFilteredSpace X]
    {ℱ : Set (Set X)} (hℱ : IsFilteredFamily ℱ) (hQ : ∀ Q ∈ ℱ, IsCompactSaturated Q) :
    IsCompactSaturated (⋂₀ ℱ) := by
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_,
    stableUnderGeneralization_sInter ℱ fun Q hQF ↦ (hQ Q hQF).stableUnderGeneralization⟩
  classical
  let W : Set X := ⋃ i, U i
  have hWo : IsOpen W := isOpen_iUnion hUo
  obtain ⟨Q₀, hQ₀F, hQ₀W⟩ := (isWellFilteredSpace_iff X).mp inferInstance hℱ hQ hWo hcov
  obtain ⟨t, ht⟩ := (hQ Q₀ hQ₀F).isCompact.elim_finite_subcover U hUo hQ₀W
  exact ⟨t, (sInter_subset_of_mem hQ₀F).trans ht⟩

private lemma isCompactSaturated_sInter_biUnion_upperVietoris [IsWellFilteredSpace X]
    {𝒢 : Set (Set (UpperVietorisSpace (nonemptyCompactSaturateds X)))}
    (h𝒢 : IsFilteredFamily 𝒢)
    (h𝒢Q : ∀ 𝒦 ∈ 𝒢, IsCompact 𝒦)
    (h𝒢ne : ∀ 𝒦 ∈ 𝒢, 𝒦.Nonempty) :
    ⋂₀ ((fun 𝒦 : Set (UpperVietorisSpace (nonemptyCompactSaturateds X)) ↦
      ⋃ K ∈ 𝒦, K.carrier) '' 𝒢) ∈ nonemptyCompactSaturateds X := by
  let C : Set (UpperVietorisSpace (nonemptyCompactSaturateds X)) → Set X :=
    fun 𝒦 ↦ ⋃ K ∈ 𝒦, K.carrier
  have hC_filt : IsFilteredFamily (C '' 𝒢) :=
    h𝒢.image_of_monotone fun 𝒦₁ 𝒦₂ hsub ↦ biUnion_mono hsub fun _ _ ↦ Subset.rfl
  have hC_cs : ∀ M ∈ C '' 𝒢, IsCompactSaturated M := by
    rintro _ ⟨𝒦, h𝒦𝒢, rfl⟩
    exact ⟨UpperVietorisSpace.isCompact_biUnion_of_isCompact
      (fun K hK ↦ (mem_nonemptyCompactSaturateds_iff.mp hK).2.isCompact)
      (h𝒢Q 𝒦 h𝒦𝒢),
      UpperVietorisSpace.stableUnderGeneralization_biUnion_carrier
      (fun K hK ↦ (mem_nonemptyCompactSaturateds_iff.mp hK).2.stableUnderGeneralization) 𝒦⟩
  have h_cs : IsCompactSaturated (⋂₀ (C '' 𝒢)) :=
    IsWellFilteredSpace.sInter_isCompactSaturated hC_filt hC_cs
  refine ⟨?_, h_cs⟩
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hsub_empty : ⋂₀ (C '' 𝒢) ⊆ ∅ := hemp.subset
  obtain ⟨_, ⟨𝒦, h𝒦𝒢, rfl⟩, hC_empty⟩ :=
    (isWellFilteredSpace_iff X).mp inferInstance hC_filt hC_cs isOpen_empty hsub_empty
  obtain ⟨K, hK𝒦⟩ := h𝒢ne 𝒦 h𝒦𝒢
  obtain ⟨x, hxK⟩ := (mem_nonemptyCompactSaturateds_iff.mp K.mem_family).1
  exact hC_empty (mem_biUnion hK𝒦 hxK)

/-- If $X$ is well-filtered, then its Smyth powerspace
$\mathcal{Q}^*_v(X) = \mathrm{UpperVietorisSpace}(\mathcal{Q}^*(X))$ is also well-filtered
(Xu–Xi–Zhao). -/
theorem IsWellFilteredSpace.upperVietoris_nonemptyCompactSaturateds [IsWellFilteredSpace X] :
    IsWellFilteredSpace (UpperVietorisSpace (nonemptyCompactSaturateds X)) := by
  let Qstar := UpperVietorisSpace (nonemptyCompactSaturateds X)
  rw [isWellFilteredSpace_iff]
  intro ℱ hℱ hℱQ 𝒰 h𝒰o hsub
  by_contra! hnot
  let ℱ' : Set (Set Qstar) := (fun 𝒦 ↦ 𝒦 \ 𝒰) '' ℱ
  have hℱ'_filt : IsFilteredFamily ℱ' :=
    hℱ.image_of_monotone fun 𝒦₁ 𝒦₂ h ↦ sdiff_subset_sdiff_left h
  have hℱ'_comp : ∀ 𝒦' ∈ ℱ', IsCompact 𝒦' := by
    rintro _ ⟨𝒦, h𝒦ℱ, rfl⟩
    exact (hℱQ 𝒦 h𝒦ℱ).isCompact.diff h𝒰o
  have hℱ'_decomp : ∀ 𝒦' ∈ ℱ',
      ∃ 𝒦_sat 𝒲 : Set Qstar, IsCompactSaturated 𝒦_sat ∧ IsOpen 𝒲 ∧ 𝒦' = 𝒦_sat \ 𝒲 := by
    rintro _ ⟨𝒦, h𝒦ℱ, rfl⟩
    exact ⟨𝒦, 𝒰, hℱQ 𝒦 h𝒦ℱ, h𝒰o, rfl⟩
  have hℱ'_ne : ∀ 𝒦' ∈ ℱ', 𝒦'.Nonempty := by
    rintro _ ⟨𝒦, h𝒦ℱ, rfl⟩
    exact sdiff_nonempty.mpr (hnot 𝒦 h𝒦ℱ)
  have hℱ'_inter_empty : ⋂₀ ℱ' = ∅ := by
    ext K
    simp only [ℱ', mem_sInter, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Set.mem_sdiff, mem_empty_iff_false, iff_false]
    intro hallK
    have hK𝒰 : K ∈ 𝒰 := hsub (mem_sInter.mpr fun 𝒦 h𝒦ℱ ↦ (hallK 𝒦 h𝒦ℱ).1)
    obtain ⟨𝒦₀, h𝒦₀⟩ := hℱ.nonempty
    exact (hallK 𝒦₀ h𝒦₀).2 hK𝒰
  let Good : Set (Set Qstar) → Prop := fun 𝒢 ↦
    ℱ' ⊆ 𝒢 ∧ IsFilteredFamily 𝒢 ∧ (∀ 𝒦 ∈ 𝒢, IsCompact 𝒦) ∧
      (∀ 𝒦 ∈ 𝒢, ∃ 𝒦_sat 𝒲 : Set Qstar, IsCompactSaturated 𝒦_sat ∧ IsOpen 𝒲 ∧ 𝒦 = 𝒦_sat \ 𝒲) ∧
      (∀ 𝒦 ∈ 𝒢, 𝒦.Nonempty)
  obtain ⟨𝒢max, h𝒢max, hmax⟩ := zorn_subset {𝒢 : Set (Set Qstar) | Good 𝒢} fun c hc hchain ↦ by
    by_cases hcne : c.Nonempty
    · obtain ⟨𝒢₀, h𝒢₀c⟩ := hcne
      refine ⟨⋃₀ c, ⟨(hc h𝒢₀c).1.trans (subset_sUnion_of_mem h𝒢₀c), ?_, ?_, ?_, ?_⟩,
        fun 𝒢 h𝒢c ↦ subset_sUnion_of_mem h𝒢c⟩
      · refine ⟨⟨_, mem_sUnion.mpr ⟨𝒢₀, h𝒢₀c, (hc h𝒢₀c).2.1.nonempty.choose_spec⟩⟩, ?_⟩
        rintro 𝒦₁ ⟨𝒢₁, h𝒢₁c, h𝒦₁⟩ 𝒦₂ ⟨𝒢₂, h𝒢₂c, h𝒦₂⟩
        rcases hchain.total h𝒢₁c h𝒢₂c with h12 | h21
        · obtain ⟨𝒦₃, h𝒦₃, h31, h32⟩ := (hc h𝒢₂c).2.1.directedOn 𝒦₁ (h12 h𝒦₁) 𝒦₂ h𝒦₂
          exact ⟨𝒦₃, mem_sUnion.mpr ⟨𝒢₂, h𝒢₂c, h𝒦₃⟩, h31, h32⟩
        · obtain ⟨𝒦₃, h𝒦₃, h31, h32⟩ := (hc h𝒢₁c).2.1.directedOn 𝒦₁ h𝒦₁ 𝒦₂ (h21 h𝒦₂)
          exact ⟨𝒦₃, mem_sUnion.mpr ⟨𝒢₁, h𝒢₁c, h𝒦₃⟩, h31, h32⟩
      · rintro 𝒦 ⟨𝒢, h𝒢c, h𝒦𝒢⟩
        exact (hc h𝒢c).2.2.1 𝒦 h𝒦𝒢
      · rintro 𝒦 ⟨𝒢, h𝒢c, h𝒦𝒢⟩
        exact (hc h𝒢c).2.2.2.1 𝒦 h𝒦𝒢
      · rintro 𝒦 ⟨𝒢, h𝒢c, h𝒦𝒢⟩
        exact (hc h𝒢c).2.2.2.2 𝒦 h𝒦𝒢
    · rw [not_nonempty_iff_eq_empty] at hcne
      subst hcne
      exact ⟨ℱ', ⟨Subset.rfl, hℱ'_filt, hℱ'_comp, hℱ'_decomp, hℱ'_ne⟩, by simp⟩
  obtain ⟨hsub_max, hfilt_max, hcomp_max, hdecomp_max, hne_max⟩ := h𝒢max
  let C : Set Qstar → Set X := fun 𝒦 ↦ ⋃ K ∈ 𝒦, K.carrier
  have hC_filt : IsFilteredFamily (C '' 𝒢max) :=
    hfilt_max.image_of_monotone fun 𝒦₁ 𝒦₂ hsub ↦ biUnion_mono hsub fun _ _ ↦ Subset.rfl
  have hC_cs : ∀ M ∈ C '' 𝒢max, IsCompactSaturated M := by
    rintro _ ⟨𝒦, h𝒦𝒢, rfl⟩
    exact ⟨UpperVietorisSpace.isCompact_biUnion_of_isCompact
      (fun K hK ↦ (mem_nonemptyCompactSaturateds_iff.mp hK).2.isCompact) (hcomp_max 𝒦 h𝒦𝒢),
      UpperVietorisSpace.stableUnderGeneralization_biUnion_carrier
      (fun K hK ↦ (mem_nonemptyCompactSaturateds_iff.mp hK).2.stableUnderGeneralization) 𝒦⟩
  let K₀ : Qstar :=
    ⟨⋂₀ (C '' 𝒢max),
      isCompactSaturated_sInter_biUnion_upperVietoris hfilt_max hcomp_max hne_max⟩
  have hK₀_not_open : ∀ {𝒦₀ 𝒲 : Set Qstar}, 𝒦₀ ∈ 𝒢max → IsOpen 𝒲 → 𝒦₀ ∩ 𝒲 = ∅ → K₀ ∉ 𝒲 := by
    intro 𝒦₀ 𝒲 h𝒦₀ h𝒲o hdisj hK₀𝒲
    obtain ⟨V, hVo, hK₀V, hV𝒲⟩ :=
      UpperVietorisSpace.mem_nhds_iff_exists_upperBox.mp (h𝒲o.mem_nhds hK₀𝒲)
    obtain ⟨_, ⟨𝒦₁, h𝒦₁𝒢, rfl⟩, hC₁V⟩ :=
      (isWellFilteredSpace_iff X).mp inferInstance hC_filt hC_cs hVo hK₀V
    obtain ⟨𝒦₂, h𝒦₂𝒢, h21, h20⟩ := hfilt_max.directedOn 𝒦₁ h𝒦₁𝒢 𝒦₀ h𝒦₀
    obtain ⟨L, hL₂⟩ := hne_max 𝒦₂ h𝒦₂𝒢
    have hLV : L ∈ (UpperVietorisSpace.upperBox V : Set Qstar) :=
      fun x hxL ↦ hC₁V (mem_biUnion (h21 hL₂) hxL)
    have hL_in : L ∈ 𝒦₀ ∩ 𝒲 := ⟨h20 hL₂, hV𝒲 hLV⟩
    rw [hdisj] at hL_in
    exact hL_in
  have hK₀_mem : ∀ 𝒦 ∈ 𝒢max, K₀ ∈ 𝒦 := by
    intro 𝒦₀ h𝒦₀
    by_contra hK₀not
    obtain ⟨𝒦_sat, 𝒲, h𝒦_sat, h𝒲o, rfl⟩ := hdecomp_max 𝒦₀ h𝒦₀
    have hK₀_not_𝒲 : K₀ ∉ 𝒲 := hK₀_not_open h𝒦₀ h𝒲o sdiff_inter_self
    have hK₀_not_sat : K₀ ∉ 𝒦_sat := fun h ↦ hK₀not ⟨h, hK₀_not_𝒲⟩
    have hcov : 𝒦_sat \ 𝒲 ⊆ ⋃ U ∈ {U : Set X | IsOpen U ∧ ¬ K₀.carrier ⊆ U},
        (UpperVietorisSpace.upperBox U : Set Qstar) := by
      intro L hL
      have hnot_sub : ¬ K₀.carrier ⊆ L.carrier := by
        intro hsubKL
        have hsp : K₀ ⤳ L :=
          (UpperVietorisSpace.specializes_iff_subset
            (fun _ h ↦ (mem_nonemptyCompactSaturateds_iff.mp h).2.stableUnderGeneralization)).mpr
            hsubKL
        exact hK₀_not_sat (h𝒦_sat.stableUnderGeneralization hsp hL.1)
      obtain ⟨x, hxK₀, hxL⟩ := not_subset.mp hnot_sub
      have hL_eq : nhdsKer L.carrier = L.carrier := by
        refine Subset.antisymm (fun y hy ↦ ?_) subset_nhdsKer
        obtain ⟨z, hz, hyz⟩ := mem_nhdsKer_iff_specializes.mp hy
        exact (mem_nonemptyCompactSaturateds_iff.mp L.mem_family).2.stableUnderGeneralization hyz hz
      have hx_not_ker : x ∉ nhdsKer L.carrier := by
        rw [hL_eq]
        exact hxL
      rw [mem_nhdsKer] at hx_not_ker
      push Not at hx_not_ker
      obtain ⟨U, hUo, hLU, hxU⟩ := hx_not_ker
      exact mem_biUnion ⟨hUo, fun hK₀U ↦ hxU (hK₀U hxK₀)⟩ hLU
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (hcomp_max (𝒦_sat \ 𝒲) h𝒦₀).elim_finite_subcover_image
      (b := {U : Set X | IsOpen U ∧ ¬ K₀.carrier ⊆ U})
      (fun _ hU ↦ UpperVietorisSpace.isOpen_upperBox hU.1) hcov
    have hex_disj : ∃ U ∈ t, ∃ 𝒦₁ ∈ 𝒢max,
        𝒦₁ ⊆ (UpperVietorisSpace.upperBox U : Set Qstar) := by
      by_contra! hall
      have hdiff_in :
          ∀ U ∈ t, (𝒦_sat \ 𝒲) \ (UpperVietorisSpace.upperBox U : Set Qstar) ∈ 𝒢max := by
        intro U hUt
        have hUo : IsOpen (UpperVietorisSpace.upperBox U : Set Qstar) :=
          UpperVietorisSpace.isOpen_upperBox (ht_sub hUt).1
        let 𝒢_ext : Set (Set Qstar) :=
          𝒢max ∪ {M : Set Qstar | ∃ 𝒦 ∈ 𝒢max,
            M = 𝒦 \ (UpperVietorisSpace.upperBox U : Set Qstar)}
        have h𝒢_ext_good : Good 𝒢_ext := by
          refine ⟨hsub_max.trans subset_union_left, ⟨hfilt_max.nonempty.mono subset_union_left, ?_⟩,
            ?_, ?_, ?_⟩
          · intro M₁ hM₁ M₂ hM₂
            obtain ⟨𝒦₁, h𝒦₁, hsub₁⟩ :
                ∃ 𝒦₁ ∈ 𝒢max, 𝒦₁ \ (UpperVietorisSpace.upperBox U : Set Qstar) ⊆ M₁ := by
              rcases hM₁ with h1 | ⟨𝒦₁, h𝒦₁, rfl⟩
              · exact ⟨M₁, h1, sdiff_subset⟩
              · exact ⟨𝒦₁, h𝒦₁, Subset.rfl⟩
            obtain ⟨𝒦₂, h𝒦₂, hsub₂⟩ :
                ∃ 𝒦₂ ∈ 𝒢max, 𝒦₂ \ (UpperVietorisSpace.upperBox U : Set Qstar) ⊆ M₂ := by
              rcases hM₂ with h2 | ⟨𝒦₂, h𝒦₂, rfl⟩
              · exact ⟨M₂, h2, sdiff_subset⟩
              · exact ⟨𝒦₂, h𝒦₂, Subset.rfl⟩
            obtain ⟨𝒦₃, h𝒦₃, h31, h32⟩ := hfilt_max.directedOn 𝒦₁ h𝒦₁ 𝒦₂ h𝒦₂
            exact ⟨𝒦₃ \ (UpperVietorisSpace.upperBox U : Set Qstar),
              Or.inr ⟨𝒦₃, h𝒦₃, rfl⟩,
              (sdiff_subset_sdiff_left h31).trans hsub₁,
              (sdiff_subset_sdiff_left h32).trans hsub₂⟩
          · rintro M (hM | ⟨𝒦, h𝒦, rfl⟩)
            · exact hcomp_max M hM
            · exact (hcomp_max 𝒦 h𝒦).diff hUo
          · rintro M (hM | ⟨𝒦, h𝒦, rfl⟩)
            · exact hdecomp_max M hM
            · obtain ⟨𝒦s, 𝒲', h𝒦s, h𝒲'o, rfl⟩ := hdecomp_max 𝒦 h𝒦
              refine ⟨𝒦s, 𝒲' ∪ UpperVietorisSpace.upperBox U, h𝒦s, h𝒲'o.union hUo, ?_⟩
              rw [Set.sdiff_sdiff]
          · rintro M (hM | ⟨𝒦, h𝒦, rfl⟩)
            · exact hne_max M hM
            · exact sdiff_nonempty.mpr (hall U hUt 𝒦 h𝒦)
        exact hmax h𝒢_ext_good subset_union_left (Or.inr ⟨𝒦_sat \ 𝒲, h𝒦₀, rfl⟩)
      have hfin_lb : ∀ s : Set (Set X), s.Finite → s ⊆ t →
          ∃ 𝒦s ∈ 𝒢max,
            𝒦s ⊆ (𝒦_sat \ 𝒲) \ ⋃ U ∈ s, (UpperVietorisSpace.upperBox U : Set Qstar) := by
        intro s hs_fin
        induction s, hs_fin using Set.Finite.induction_on with
        | empty =>
          intro _
          exact ⟨𝒦_sat \ 𝒲, h𝒦₀, by simp⟩
        | @insert U s hUnot _ ih =>
          intro hs_sub
          have hUt : U ∈ t := hs_sub (mem_insert U s)
          obtain ⟨𝒦s, h𝒦s, hsub_s⟩ := ih ((subset_insert U s).trans hs_sub)
          obtain ⟨𝒦', h𝒦', h'1, h'2⟩ :=
            hfilt_max.directedOn 𝒦s h𝒦s
              ((𝒦_sat \ 𝒲) \ (UpperVietorisSpace.upperBox U : Set Qstar)) (hdiff_in U hUt)
          refine ⟨𝒦', h𝒦', fun L hL ↦ ?_⟩
          have hL1 := hsub_s (h'1 hL)
          have hL2 := h'2 hL
          simp only [mem_insert_iff, iUnion_iUnion_eq_or_left, Set.mem_sdiff, mem_union,
            not_or] at hL1 hL2 ⊢
          exact ⟨hL1.1, hL2.2, hL1.2⟩
      obtain ⟨𝒦t, h𝒦t, hsub_t⟩ := hfin_lb t ht_fin Subset.rfl
      obtain ⟨L, hL⟩ := hne_max 𝒦t h𝒦t
      have hL_diff := hsub_t hL
      exact hL_diff.2 (ht_cov hL_diff.1)
    obtain ⟨U, hUt, 𝒦₁, h𝒦₁, h𝒦₁_box⟩ := hex_disj
    apply (ht_sub hUt).2
    intro x hxK₀
    have hxC : x ∈ ⋃ K ∈ 𝒦₁, K.carrier :=
      mem_sInter.mp hxK₀ (⋃ K ∈ 𝒦₁, K.carrier) ⟨𝒦₁, h𝒦₁, rfl⟩
    obtain ⟨K, hK𝒦₁, hxK⟩ := mem_iUnion₂.mp hxC
    exact h𝒦₁_box hK𝒦₁ hxK
  have hK₀_in_ℱ' : K₀ ∈ ⋂₀ ℱ' :=
    mem_sInter.mpr fun 𝒦' h𝒦' ↦ hK₀_mem 𝒦' (hsub_max h𝒦')
  rw [hℱ'_inter_empty] at hK₀_in_ℱ'
  exact hK₀_in_ℱ'

end StronglyWellFiltered

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- The real line `ℝ` is weakly Hausdorff. -/
theorem weaklyHausdorffSpace_real : WeaklyHausdorffSpace ℝ :=
  WeaklyHausdorffSpace.of_t2Space

/-- The real line `ℝ` is coherent. -/
theorem isCoherentSpace_real : IsCoherentSpace ℝ :=
  IsCoherentSpace.of_t2Space

/-- The real line `ℝ` is strongly well-filtered. -/
theorem isStronglyWellFilteredSpace_real : IsStronglyWellFilteredSpace ℝ :=
  @IsStronglyWellFilteredSpace.of_isCoherentSpace_of_isWellFilteredSpace ℝ _
    isCoherentSpace_real isWellFilteredSpace_real

/-- The cofinite topology on `ℕ` is $T_1$ but not Hausdorff, and hence not weakly Hausdorff. -/
theorem not_weaklyHausdorffSpace_cofinite_nat :
    ¬ WeaklyHausdorffSpace (CofiniteTopology ℕ) := by
  intro hWH
  have hT2 : T2Space (CofiniteTopology ℕ) :=
    t2Space_iff_t1Space_and_weaklyHausdorffSpace.mpr ⟨inferInstance, hWH⟩
  have hpair := @t2_separation (CofiniteTopology ℕ) _ hT2
    (CofiniteTopology.of 0) (CofiniteTopology.of 1)
    (fun h ↦ by cases CofiniteTopology.of.injective h)
  obtain ⟨U, V, hUo, hVo, h0U, h1V, hdisj⟩ := hpair
  have hUc : Uᶜ.Finite := (CofiniteTopology.isOpen_iff.mp hUo) ⟨CofiniteTopology.of 0, h0U⟩
  have hVc : Vᶜ.Finite := (CofiniteTopology.isOpen_iff.mp hVo) ⟨CofiniteTopology.of 1, h1V⟩
  have huniv_fin : (Set.univ : Set (CofiniteTopology ℕ)).Finite := by
    have heq : (Set.univ : Set (CofiniteTopology ℕ)) = Uᶜ ∪ Vᶜ := by
      ext n
      simp only [mem_univ, mem_union, mem_compl_iff, true_iff]
      by_contra! h
      exact hdisj.le_bot ⟨h.1, h.2⟩
    rw [heq]
    exact hUc.union hVc
  have hinf : Infinite (CofiniteTopology ℕ) :=
    Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective
  exact Set.infinite_univ huniv_fin

end Witnesses

end TopologicalSpace
