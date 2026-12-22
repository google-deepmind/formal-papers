module

public import PaperLib.Topology.DomainTopology.HSober

/-!
# Co-Sober Spaces, $k$-Irreducible Sets, and $\mathrm{KC}$/$\mathrm{US}$ Separation

This module develops Escardó–Lawson–Simpson co-sobriety via $k$-irreducible nonempty compact
saturated subsets, the category `CoSobTopCat` ($\mathbf{CoSob}$) of co-sober $T_0$ spaces,
irreducible closed subsets (`irreducibleCloseds`), Wilansky's intermediate separation classes
(`KCSpace`, `USSpace`) and Hoffmann's `AntiHausdorffSpace`, the Künzi–van der Zypen lemma
(`KCSpace.of_frechetUrysohnSpace_usSpace`), the identification of $k$-irreducible sets with
irreducible closed sets in compact $\mathrm{KC}$-spaces, the diagonal join homeomorphism
(`diagonalJoinHomeomorph`), and `[Nontrivial]` separating benchmark witnesses on `ℝ` and
`CofiniteTopology ℕ`.

## Main declarations

- `TopologicalSpace.nonemptyCompactSaturateds`: the family $\mathcal{Q}^*(X)$ (often written
  $Q(X)$) of nonempty compact saturated subsets of $X$.
- `TopologicalSpace.IsKIrreducible`, `TopologicalSpace.kIrreducibles`: $k$-irreducible nonempty
  compact saturated subsets and the family $\mathrm{K\text{-}Irr}(X)$, with point-saturation
  witnesses and transport along homeomorphisms, topological embeddings, and closed embeddings.
- `TopologicalSpace.irreducibleCloseds`: the family $\mathrm{Irr}_c(X)$ of nonempty irreducible
  closed subsets of $X$.
- `TopologicalSpace.CoSoberSpace`, `TopologicalSpace.coSoberProperty`,
  `TopologicalSpace.CoSobTopCat`: co-sober $T_0$ spaces, uniqueness of representing points, the
  $T_1$ singleton criterion, permanence under homeomorphisms, `ULift`, closed embeddings, $T_2$
  spaces, and finite $T_0$ spaces, and the isomorphism-closed full subcategory $\mathbf{CoSob}$ of
  `T0TopCat`.
- `TopologicalSpace.KCSpace`, `TopologicalSpace.USSpace`, `TopologicalSpace.AntiHausdorffSpace`:
  $\mathrm{KC}$-spaces, $\mathrm{US}$-spaces, and anti-Hausdorff spaces, together with Wilansky's
  hierarchy (`instKCSpaceOfT2Space`, `instUSSpaceOfKCSpace`, `instT1SpaceOfUSSpace`,
  `USSpace.t2Space_of_firstCountableTopology`) and `KCSpace.of_frechetUrysohnSpace_usSpace`.
- `TopologicalSpace.isCompact_iff_isClosed`,
  `TopologicalSpace.isKIrreducible_iff_mem_irreducibleCloseds`,
  `TopologicalSpace.kIrreducibles_eq_irreducibleCloseds`: compact $\mathrm{KC}$ equivalences.
- `TopologicalSpace.diagonalJoinHomeomorph`: homeomorphism between `(X, τ₁ ⊓ τ₂)` and the diagonal
  subspace `Set.diagonal X` of `(X, τ₁) × (X, τ₂)`.
- `TopologicalSpace.coSoberSpace_cofinite_nat`, `TopologicalSpace.not_usSpace_cofinite_nat`,
  `TopologicalSpace.not_kcSpace_cofinite_nat`, `TopologicalSpace.not_isKIrreducible_Icc_real`:
  `[Nontrivial]` separating witnesses on `CofiniteTopology ℕ` and `ℝ`.

## References

* Xiaoquan Xu, Wei Ji, *Products of co-sober spaces need not be co-sober*, arXiv:2610.14434
  (2026) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Filter Function Set Topology

universe u

namespace TopologicalSpace

/-! ### 1. Nonempty Compact Saturated Sets, $k$-Irreducibility, and Irreducible Closed Sets -/

section KIrreducible

/-- The family $\mathcal{Q}^*(X)$ (often denoted $Q(X)$) of all nonempty compact saturated subsets
of a topological space $X$. -/
@[expose]
def nonemptyCompactSaturateds (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {K : Set X | K.Nonempty ∧ IsCompactSaturated K}

/-- Explicit set-builder formula for `TopologicalSpace.nonemptyCompactSaturateds`. -/
theorem nonemptyCompactSaturateds_def (X : Type*) [TopologicalSpace X] :
    nonemptyCompactSaturateds X = {K : Set X | K.Nonempty ∧ IsCompactSaturated K} := rfl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Membership characterization for `TopologicalSpace.nonemptyCompactSaturateds`. -/
@[simp, grind =]
theorem mem_nonemptyCompactSaturateds_iff {K : Set X} :
    K ∈ nonemptyCompactSaturateds X ↔ K.Nonempty ∧ IsCompactSaturated K := Iff.rfl

/-- The empty set never belongs to `TopologicalSpace.nonemptyCompactSaturateds X`. -/
theorem empty_notMem_nonemptyCompactSaturateds (X : Type*) [TopologicalSpace X] :
    (∅ : Set X) ∉ nonemptyCompactSaturateds X :=
  fun h ↦ not_nonempty_empty h.1

/-- For any nonempty compact subset $K \subseteq X$, its saturation `nhdsKer K` belongs to
`TopologicalSpace.nonemptyCompactSaturateds X`. -/
theorem nhdsKer_mem_nonemptyCompactSaturateds {K : Set X} (hKne : K.Nonempty) (hK : IsCompact K) :
    nhdsKer K ∈ nonemptyCompactSaturateds X :=
  ⟨hKne.mono subset_nhdsKer, hK.isCompactSaturated_nhdsKer⟩

/-- For every point $x \in X$, the point saturation `nhdsKer {x}` ($\uparrow x$) belongs to
`TopologicalSpace.nonemptyCompactSaturateds X`. -/
theorem nhdsKer_singleton_mem_nonemptyCompactSaturateds (x : X) :
    nhdsKer ({x} : Set X) ∈ nonemptyCompactSaturateds X :=
  nhdsKer_mem_nonemptyCompactSaturateds (singleton_nonempty x) isCompact_singleton

/-- Binary unions preserve `TopologicalSpace.nonemptyCompactSaturateds`. -/
theorem union_mem_nonemptyCompactSaturateds {K₁ K₂ : Set X}
    (h₁ : K₁ ∈ nonemptyCompactSaturateds X) (h₂ : K₂ ∈ nonemptyCompactSaturateds X) :
    K₁ ∪ K₂ ∈ nonemptyCompactSaturateds X :=
  ⟨h₁.1.mono subset_union_left, h₁.2.union h₂.2⟩

/-- In a $T_1$ space, every singleton `{x}` belongs to
`TopologicalSpace.nonemptyCompactSaturateds X`. -/
theorem singleton_mem_nonemptyCompactSaturateds [T1Space X] (x : X) :
    ({x} : Set X) ∈ nonemptyCompactSaturateds X :=
  ⟨singleton_nonempty x, isCompactSaturated_iff_isCompact.mpr isCompact_singleton⟩

/-- In a $T_1$ space, membership in `TopologicalSpace.nonemptyCompactSaturateds X` coincides with
being nonempty and compact. -/
theorem mem_nonemptyCompactSaturateds_iff_isCompact [T1Space X] {K : Set X} :
    K ∈ nonemptyCompactSaturateds X ↔ K.Nonempty ∧ IsCompact K := by
  rw [mem_nonemptyCompactSaturateds_iff, isCompactSaturated_iff_isCompact]

/-- A subset $K \subseteq X$ is *$k$-irreducible* if $K$ is nonempty, compact, and saturated, and
whenever $K = K_1 \cup K_2$ for nonempty compact saturated subsets $K_1, K_2 \subseteq X$, either
$K = K_1$ or $K = K_2$. -/
@[expose]
def IsKIrreducible (K : Set X) : Prop :=
  K ∈ nonemptyCompactSaturateds X ∧
    ∀ ⦃K₁ K₂ : Set X⦄,
      K₁ ∈ nonemptyCompactSaturateds X →
      K₂ ∈ nonemptyCompactSaturateds X →
      K = K₁ ∪ K₂ → K = K₁ ∨ K = K₂

/-- Explicit formula for `TopologicalSpace.IsKIrreducible`. -/
theorem isKIrreducible_def (K : Set X) :
    IsKIrreducible K =
      (K ∈ nonemptyCompactSaturateds X ∧
        ∀ ⦃K₁ K₂ : Set X⦄,
          K₁ ∈ nonemptyCompactSaturateds X →
          K₂ ∈ nonemptyCompactSaturateds X →
          K = K₁ ∪ K₂ → K = K₁ ∨ K = K₂) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsKIrreducible`. -/
@[simp, grind =]
theorem isKIrreducible_iff {K : Set X} :
    IsKIrreducible K ↔
      K ∈ nonemptyCompactSaturateds X ∧
        ∀ ⦃K₁ K₂ : Set X⦄,
          K₁ ∈ nonemptyCompactSaturateds X →
          K₂ ∈ nonemptyCompactSaturateds X →
          K = K₁ ∪ K₂ → K = K₁ ∨ K = K₂ :=
  Iff.rfl

end KIrreducible

/-- The family $\mathrm{K\text{-}Irr}(X)$ of all $k$-irreducible subsets of $X$. -/
@[expose]
def kIrreducibles (X : Type*) [TopologicalSpace X] : Set (Set X) := {K : Set X | IsKIrreducible K}

/-- Explicit set-builder formula for `TopologicalSpace.kIrreducibles`. -/
theorem kIrreducibles_def (X : Type*) [TopologicalSpace X] :
    kIrreducibles X = {K : Set X | IsKIrreducible K} := rfl

section KIrreducibleProps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Membership characterization for `TopologicalSpace.kIrreducibles`. -/
@[simp, grind =]
theorem mem_kIrreducibles_iff {K : Set X} : K ∈ kIrreducibles X ↔ IsKIrreducible K := Iff.rfl

/-- Every $k$-irreducible set belongs to `TopologicalSpace.nonemptyCompactSaturateds X`. -/
theorem IsKIrreducible.mem_nonemptyCompactSaturateds {K : Set X} (hK : IsKIrreducible K) :
    K ∈ nonemptyCompactSaturateds X := hK.1

/-- Every $k$-irreducible set is nonempty. -/
theorem IsKIrreducible.nonempty {K : Set X} (hK : IsKIrreducible K) : K.Nonempty := hK.1.1

/-- Every $k$-irreducible set is compact saturated. -/
theorem IsKIrreducible.isCompactSaturated {K : Set X} (hK : IsKIrreducible K) :
    IsCompactSaturated K := hK.1.2

/-- Every $k$-irreducible set is compact. -/
theorem IsKIrreducible.isCompact {K : Set X} (hK : IsKIrreducible K) : IsCompact K :=
  hK.isCompactSaturated.isCompact

/-- Every $k$-irreducible set is stable under generalization. -/
theorem IsKIrreducible.stableUnderGeneralization {K : Set X} (hK : IsKIrreducible K) :
    StableUnderGeneralization K := hK.isCompactSaturated.stableUnderGeneralization

/-- If a $k$-irreducible set $K$ equals $K_1 \cup K_2$ for arbitrary (possibly empty) compact
saturated sets $K_1, K_2$, then $K = K_1$ or $K = K_2$. -/
theorem IsKIrreducible.eq_or_eq {K K₁ K₂ : Set X} (hK : IsKIrreducible K)
    (hK₁ : IsCompactSaturated K₁) (hK₂ : IsCompactSaturated K₂) (heq : K = K₁ ∪ K₂) :
    K = K₁ ∨ K = K₂ := by
  rcases K₁.eq_empty_or_nonempty with rfl | hne₁
  · exact Or.inr (by simpa using heq)
  · rcases K₂.eq_empty_or_nonempty with rfl | hne₂
    · exact Or.inl (by simpa using heq)
    · exact hK.2 ⟨hne₁, hK₁⟩ ⟨hne₂, hK₂⟩ heq

/-- For a compact saturated set $K$, $k$-irreducibility is equivalent to nonemptiness and
join-indecomposability over all compact saturated subsets. -/
theorem isKIrreducible_iff_of_isCompactSaturated {K : Set X} (hK : IsCompactSaturated K) :
    IsKIrreducible K ↔
      K.Nonempty ∧
        ∀ ⦃K₁ K₂ : Set X⦄,
          IsCompactSaturated K₁ → IsCompactSaturated K₂ → K = K₁ ∪ K₂ → K = K₁ ∨ K = K₂ := by
  refine ⟨fun h ↦ ⟨h.nonempty, fun _ _ h₁ h₂ heq ↦ h.eq_or_eq h₁ h₂ heq⟩, ?_⟩
  rintro ⟨hne, hall⟩
  exact ⟨⟨hne, hK⟩, fun _ _ h₁ h₂ heq ↦ hall h₁.2 h₂.2 heq⟩

/-- In a $T_1$ space, $k$-irreducibility reduces to nonemptiness, compactness, and
join-indecomposability over nonempty compact subsets. -/
theorem isKIrreducible_iff_isCompact [T1Space X] {K : Set X} :
    IsKIrreducible K ↔
      K.Nonempty ∧ IsCompact K ∧
        ∀ ⦃K₁ K₂ : Set X⦄,
          K₁.Nonempty → IsCompact K₁ → K₂.Nonempty → IsCompact K₂ →
            K = K₁ ∪ K₂ → K = K₁ ∨ K = K₂ := by
  simp only [isKIrreducible_iff, mem_nonemptyCompactSaturateds_iff_isCompact]
  exact ⟨fun ⟨⟨hne, hc⟩, hall⟩ ↦ ⟨hne, hc, fun _ _ h₁ hc₁ h₂ hc₂ ↦ hall ⟨h₁, hc₁⟩ ⟨h₂, hc₂⟩⟩,
    fun ⟨hne, hc, hall⟩ ↦ ⟨⟨hne, hc⟩, fun _ _ h₁ h₂ ↦ hall h₁.1 h₁.2 h₂.1 h₂.2⟩⟩

/-- For every $x \in X$, the point saturation `nhdsKer {x}` ($\uparrow x$) is $k$-irreducible. -/
theorem isKIrreducible_nhdsKer_singleton (x : X) : IsKIrreducible (nhdsKer ({x} : Set X)) := by
  refine ⟨nhdsKer_singleton_mem_nonemptyCompactSaturateds x, fun K₁ K₂ hK₁ hK₂ heq ↦ ?_⟩
  have hx : x ∈ K₁ ∪ K₂ := heq ▸ subset_nhdsKer (mem_singleton x)
  rcases hx with hx₁ | hx₂
  · left
    refine Subset.antisymm (fun y hy ↦ ?_) (heq ▸ subset_union_left)
    exact hK₁.2.stableUnderGeneralization (mem_nhdsKer_singleton.mp hy) hx₁
  · right
    refine Subset.antisymm (fun y hy ↦ ?_) (heq ▸ subset_union_right)
    exact hK₂.2.stableUnderGeneralization (mem_nhdsKer_singleton.mp hy) hx₂

private lemma nhdsKer_singleton_eq [T1Space X] (x : X) : nhdsKer ({x} : Set X) = {x} := by
  ext y
  rw [mem_nhdsKer_singleton, specializes_iff_eq, mem_singleton_iff]

/-- In a $T_1$ space, every singleton `{x}` is $k$-irreducible. -/
theorem isKIrreducible_singleton [T1Space X] (x : X) : IsKIrreducible ({x} : Set X) := by
  simpa only [nhdsKer_singleton_eq] using isKIrreducible_nhdsKer_singleton x

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsCompactSaturated` under direct
image. -/
theorem _root_.Homeomorph.isCompactSaturated_image (e : X ≃ₜ Y) {K : Set X} :
    IsCompactSaturated (e '' K) ↔ IsCompactSaturated K := by
  rw [isCompactSaturated_iff, isCompactSaturated_iff, e.isCompact_image,
    PaperLib.TopologicalSpace.Homeomorph.stableUnderGeneralization_image_iff e]

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsCompactSaturated` under preimage. -/
theorem _root_.Homeomorph.isCompactSaturated_preimage (e : X ≃ₜ Y) {K : Set Y} :
    IsCompactSaturated (e ⁻¹' K) ↔ IsCompactSaturated K := by
  rw [← e.image_symm, e.symm.isCompactSaturated_image]

private lemma isKIrreducible_image_of_homeomorph (e : X ≃ₜ Y) {K : Set X}
    (hK : IsKIrreducible K) : IsKIrreducible (e '' K) := by
  refine (isKIrreducible_iff_of_isCompactSaturated
    (e.isCompactSaturated_image.mpr hK.isCompactSaturated)).mpr ⟨hK.nonempty.image e, ?_⟩
  intro K₁ K₂ hK₁ hK₂ heq
  have hpre : K = e ⁻¹' K₁ ∪ e ⁻¹' K₂ := by
    rw [← preimage_union, ← heq, preimage_image_eq K e.injective]
  rcases hK.eq_or_eq (e.isCompactSaturated_preimage.mpr hK₁)
      (e.isCompactSaturated_preimage.mpr hK₂) hpre with h₁ | h₂
  · left; rw [h₁, image_preimage_eq K₁ e.surjective]
  · right; rw [h₂, image_preimage_eq K₂ e.surjective]

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsKIrreducible` under direct image. -/
theorem _root_.Homeomorph.isKIrreducible_image (e : X ≃ₜ Y) {K : Set X} :
    IsKIrreducible (e '' K) ↔ IsKIrreducible K := by
  refine ⟨fun h ↦ ?_, isKIrreducible_image_of_homeomorph e⟩
  simpa only [e.image_symm, preimage_image_eq K e.injective] using
    isKIrreducible_image_of_homeomorph e.symm h

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsKIrreducible` under preimage. -/
theorem _root_.Homeomorph.isKIrreducible_preimage (e : X ≃ₜ Y) {K : Set Y} :
    IsKIrreducible (e ⁻¹' K) ↔ IsKIrreducible K := by
  rw [← e.image_symm, e.symm.isKIrreducible_image]

/-- If $f : Y \to X$ is a topological embedding and $K \subseteq Y$ is $k$-irreducible with
saturated image $f(K)$ in $X$, then $f(K)$ is $k$-irreducible in $X$. -/
theorem _root_.Topology.IsEmbedding.isKIrreducible_image_of_stableUnderGeneralization {f : Y → X}
    (hf : IsEmbedding f) {K : Set Y} (hK : IsKIrreducible K)
    (hsat : StableUnderGeneralization (f '' K)) :
    IsKIrreducible (f '' K) := by
  have hKc : IsCompactSaturated (f '' K) := ⟨hf.isCompact_iff.mp hK.isCompact, hsat⟩
  refine (isKIrreducible_iff_of_isCompactSaturated hKc).mpr ⟨hK.nonempty.image f, ?_⟩
  intro K₁ K₂ hK₁ hK₂ heq
  have hsub₁ : K₁ ⊆ range f :=
    (subset_union_left.trans heq.symm.subset).trans (image_subset_range f K)
  have hsub₂ : K₂ ⊆ range f :=
    (subset_union_right.trans heq.symm.subset).trans (image_subset_range f K)
  have himg₁ : f '' (f ⁻¹' K₁) = K₁ := image_preimage_eq_of_subset hsub₁
  have himg₂ : f '' (f ⁻¹' K₂) = K₂ := image_preimage_eq_of_subset hsub₂
  have hL₁ : IsCompactSaturated (f ⁻¹' K₁) :=
    ⟨hf.isCompact_iff.mpr (himg₁.symm ▸ hK₁.isCompact),
      fun _ _ hxy hy ↦ hK₁.stableUnderGeneralization (hxy.map hf.continuous) hy⟩
  have hL₂ : IsCompactSaturated (f ⁻¹' K₂) :=
    ⟨hf.isCompact_iff.mpr (himg₂.symm ▸ hK₂.isCompact),
      fun _ _ hxy hy ↦ hK₂.stableUnderGeneralization (hxy.map hf.continuous) hy⟩
  have hpre : K = f ⁻¹' K₁ ∪ f ⁻¹' K₂ := by
    rw [← preimage_union, ← heq, preimage_image_eq K hf.injective]
  rcases hK.eq_or_eq hL₁ hL₂ hpre with h₁ | h₂
  · exact Or.inl (by rw [h₁, himg₁])
  · exact Or.inr (by rw [h₂, himg₂])

/-- For any topological embedding $f : Y \to X$ into a $T_1$ space $X$, $f(K)$ is $k$-irreducible
in $X$ if and only if $K$ is $k$-irreducible in $Y$. -/
theorem _root_.Topology.IsEmbedding.isKIrreducible_image_iff [T1Space X] {f : Y → X}
    (hf : IsEmbedding f) {K : Set Y} :
    IsKIrreducible (f '' K) ↔ IsKIrreducible K := by
  have : T1Space Y := hf.t1Space
  refine ⟨fun himg ↦ ?_, fun hK ↦ hf.isKIrreducible_image_of_stableUnderGeneralization hK
    (fun _ _ hxy hx ↦ hxy.eq ▸ hx)⟩
  have hKc : IsCompactSaturated K :=
    isCompactSaturated_iff_isCompact.mpr (hf.isCompact_iff.mpr himg.isCompact)
  refine (isKIrreducible_iff_of_isCompactSaturated hKc).mpr
    ⟨himg.nonempty.of_image, fun L₁ L₂ hL₁ hL₂ heq ↦ ?_⟩
  have h₁ : IsCompactSaturated (f '' L₁) :=
    isCompactSaturated_iff_isCompact.mpr (hf.isCompact_iff.mp hL₁.isCompact)
  have h₂ : IsCompactSaturated (f '' L₂) :=
    isCompactSaturated_iff_isCompact.mpr (hf.isCompact_iff.mp hL₂.isCompact)
  have himg_eq : f '' K = f '' L₁ ∪ f '' L₂ := by rw [heq, image_union]
  rcases himg.eq_or_eq h₁ h₂ himg_eq with h₁' | h₂'
  · exact Or.inl (image_injective.mpr hf.injective h₁')
  · exact Or.inr (image_injective.mpr hf.injective h₂')

/-- In a $T_1$ space $X$, for any subspace $S \subseteq X$ and $K \subseteq S$, `Subtype.val '' K`
is $k$-irreducible in $X$ if and only if $K$ is $k$-irreducible in $S$. -/
theorem isKIrreducible_subtype_image_iff [T1Space X] {S : Set X} {K : Set S} :
    IsKIrreducible ((↑) '' K : Set X) ↔ IsKIrreducible K :=
  IsEmbedding.subtypeVal.isKIrreducible_image_iff

/-- In a $T_1$ space $X$, for any subspace $S \subseteq X$ and $K \subseteq S$, the trace
`Subtype.val ⁻¹' K` is $k$-irreducible in $S$ if and only if $K$ is $k$-irreducible in $X$. -/
theorem isKIrreducible_subtype_preimage_iff [T1Space X] {S K : Set X} (hKS : K ⊆ S) :
    IsKIrreducible ((↑) ⁻¹' K : Set S) ↔ IsKIrreducible K := by
  rw [← isKIrreducible_subtype_image_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hKS]

/-- For any closed embedding $f : Y \to X$ between arbitrary topological spaces and any
$k$-irreducible subset $K \subseteq Y$, the saturated image `nhdsKer (f '' K)` is $k$-irreducible
in $X$. -/
theorem _root_.Topology.IsClosedEmbedding.isKIrreducible_nhdsKer_image {f : Y → X}
    (hf : IsClosedEmbedding f) {K : Set Y} (hK : IsKIrreducible K) :
    IsKIrreducible (nhdsKer (f '' K)) := by
  have hM : IsCompactSaturated (nhdsKer (f '' K)) :=
    (hf.isEmbedding.isCompact_iff.mp hK.isCompact).isCompactSaturated_nhdsKer
  refine (isKIrreducible_iff_of_isCompactSaturated hM).mpr
    ⟨(hK.nonempty.image f).mono subset_nhdsKer, fun K₁ K₂ hK₁ hK₂ heq ↦ ?_⟩
  have hL₁ : IsCompactSaturated (f ⁻¹' K₁) :=
    ⟨hf.isCompact_preimage hK₁.isCompact,
      fun _ _ hxy hy ↦ hK₁.stableUnderGeneralization (hxy.map hf.continuous) hy⟩
  have hL₂ : IsCompactSaturated (f ⁻¹' K₂) :=
    ⟨hf.isCompact_preimage hK₂.isCompact,
      fun _ _ hxy hy ↦ hK₂.stableUnderGeneralization (hxy.map hf.continuous) hy⟩
  have hpre_ker : f ⁻¹' nhdsKer (f '' K) = K := by
    refine Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ subset_nhdsKer (mem_image_of_mem f hy))
    obtain ⟨_, ⟨k, hkK, rfl⟩, hyk⟩ := mem_nhdsKer_iff_specializes.mp hy
    exact hK.stableUnderGeneralization (hf.isInducing.specializes_iff.mp hyk) hkK
  have hpre : K = f ⁻¹' K₁ ∪ f ⁻¹' K₂ := by
    rw [← preimage_union, ← heq, hpre_ker]
  rcases hK.eq_or_eq hL₁ hL₂ hpre with h₁ | h₂
  · left
    refine Subset.antisymm ?_ (heq ▸ subset_union_left)
    exact (PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_subset_iff
      hK₁.stableUnderGeneralization).mpr (h₁ ▸ image_preimage_subset f K₁)
  · right
    refine Subset.antisymm ?_ (heq ▸ subset_union_right)
    exact (PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_subset_iff
      hK₂.stableUnderGeneralization).mpr (h₂ ▸ image_preimage_subset f K₂)

end KIrreducibleProps

/-- The family $\mathrm{Irr}_c(X)$ of all nonempty irreducible closed subsets of $X$. -/
@[expose]
def irreducibleCloseds (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {C : Set X | IsClosed C ∧ IsIrreducible C}

/-- Explicit set-builder formula for `TopologicalSpace.irreducibleCloseds`. -/
theorem irreducibleCloseds_def (X : Type*) [TopologicalSpace X] :
    irreducibleCloseds X = {C : Set X | IsClosed C ∧ IsIrreducible C} := rfl

section IrreducibleCloseds

variable {X : Type*} [TopologicalSpace X]

/-- Membership characterization for `TopologicalSpace.irreducibleCloseds`. -/
@[simp, grind =]
theorem mem_irreducibleCloseds_iff {C : Set X} :
    C ∈ irreducibleCloseds X ↔ IsClosed C ∧ IsIrreducible C := Iff.rfl

/-- For every point $x \in X$, the point closure `closure {x}` belongs to
`TopologicalSpace.irreducibleCloseds X`. -/
theorem closure_singleton_mem_irreducibleCloseds (x : X) :
    closure ({x} : Set X) ∈ irreducibleCloseds X :=
  ⟨isClosed_closure, (_root_.isIrreducible_singleton (x := x)).closure⟩

/-- In a $T_1$ space, every singleton `{x}` belongs to `TopologicalSpace.irreducibleCloseds X`. -/
theorem singleton_mem_irreducibleCloseds [T1Space X] (x : X) :
    ({x} : Set X) ∈ irreducibleCloseds X :=
  ⟨isClosed_singleton, _root_.isIrreducible_singleton⟩

end IrreducibleCloseds

/-! ### 2. Co-Sober Spaces and the Category $\mathbf{CoSob}$ -/

section CoSober

/-- A topological space $X$ is *co-sober* if it is $T_0$ and every $k$-irreducible compact saturated
subset $K \subseteq X$ is the upward saturation `nhdsKer {x}` ($\uparrow x$) of some point
$x \in X$. -/
class CoSoberSpace (X : Type*) [TopologicalSpace X] : Prop extends T0Space X where
  /-- Every $k$-irreducible subset is the neighborhoods kernel of a singleton. -/
  exists_eq_nhdsKer_singleton : ∀ ⦃K : Set X⦄, IsKIrreducible K → ∃ x : X, K = nhdsKer {x}

/-- Unfolding characterization of `TopologicalSpace.CoSoberSpace`. -/
theorem coSoberSpace_iff (X : Type*) [TopologicalSpace X] :
    CoSoberSpace X ↔
      T0Space X ∧ ∀ ⦃K : Set X⦄, IsKIrreducible K → ∃ x : X, K = nhdsKer {x} :=
  ⟨fun h ↦ ⟨h.toT0Space, h.exists_eq_nhdsKer_singleton⟩, fun ⟨_, hex⟩ ↦ ⟨hex⟩⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a co-sober space, every $k$-irreducible subset is the upward saturation `nhdsKer {x}` of a
*unique* point $x \in X$. -/
theorem CoSoberSpace.existsUnique_eq_nhdsKer_singleton [CoSoberSpace X] {K : Set X}
    (hK : IsKIrreducible K) :
    ∃! x : X, K = nhdsKer {x} := by
  obtain ⟨x, hx⟩ := CoSoberSpace.exists_eq_nhdsKer_singleton hK
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hker : nhdsKer ({y} : Set X) = nhdsKer {x} := hy.symm.trans hx
  have hyx : y ⤳ x := mem_nhdsKer_singleton.mp (hker ▸ subset_nhdsKer (mem_singleton y))
  have hxy : x ⤳ y := mem_nhdsKer_singleton.mp (hker.symm ▸ subset_nhdsKer (mem_singleton x))
  exact (hyx.antisymm hxy).eq

/-- In a $T_1$ space, co-sobriety is equivalent to requiring every $k$-irreducible subset to be a
singleton. -/
theorem coSoberSpace_iff_forall_isKIrreducible_eq_singleton [T1Space X] :
    CoSoberSpace X ↔ ∀ ⦃K : Set X⦄, IsKIrreducible K → ∃ x : X, K = {x} := by
  rw [coSoberSpace_iff]
  simp only [nhdsKer_singleton_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Homeomorphisms transport `TopologicalSpace.CoSoberSpace`. -/
protected theorem _root_.Homeomorph.coSoberSpace [CoSoberSpace X] (e : X ≃ₜ Y) :
    CoSoberSpace Y := by
  have : T0Space Y := e.t0Space
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨x, hx⟩ := CoSoberSpace.exists_eq_nhdsKer_singleton (e.isKIrreducible_preimage.mpr hK)
  refine ⟨e x, Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
  · have hx' : e.symm y ∈ e ⁻¹' K := by simpa using hy
    rw [hx, mem_nhdsKer_singleton] at hx'
    exact mem_nhdsKer_singleton.mpr (by simpa using hx'.map e.continuous)
  · have hyx : e.symm y ⤳ x := by
      simpa using (mem_nhdsKer_singleton.mp hy).map e.symm.continuous
    have hmem : e.symm y ∈ e ⁻¹' K := hx ▸ mem_nhdsKer_singleton.mpr hyx
    simpa using hmem

/-- Homeomorphic spaces simultaneously satisfy or fail `TopologicalSpace.CoSoberSpace`. -/
theorem _root_.Homeomorph.coSoberSpace_iff (e : X ≃ₜ Y) :
    CoSoberSpace X ↔ CoSoberSpace Y :=
  ⟨fun _ ↦ e.coSoberSpace, fun _ ↦ e.symm.coSoberSpace⟩

/-- Universe lifting preserves and reflects `TopologicalSpace.CoSoberSpace`. -/
@[simp]
theorem _root_.ULift.coSoberSpace_iff :
    CoSoberSpace (ULift.{u} X) ↔ CoSoberSpace X :=
  Homeomorph.ulift.coSoberSpace_iff

/-- `ULift` of a co-sober space is co-sober. -/
instance instCoSoberSpaceULift [CoSoberSpace X] : CoSoberSpace (ULift.{u} X) :=
  ULift.coSoberSpace_iff.mpr ‹_›

/-- Closed embeddings pull back `TopologicalSpace.CoSoberSpace` from codomain to domain. -/
theorem _root_.Topology.IsClosedEmbedding.coSoberSpace {f : Y → X} (hf : IsClosedEmbedding f)
    [CoSoberSpace X] : CoSoberSpace Y := by
  have : T0Space Y := hf.isEmbedding.t0Space
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨x, hx⟩ := CoSoberSpace.exists_eq_nhdsKer_singleton (hf.isKIrreducible_nhdsKer_image hK)
  have hxmem : x ∈ nhdsKer (f '' K) := hx ▸ subset_nhdsKer (mem_singleton x)
  obtain ⟨_, ⟨y, hyK, rfl⟩, hxfy⟩ := mem_nhdsKer_iff_specializes.mp hxmem
  have hfyx : f y ⤳ x :=
    mem_nhdsKer_singleton.mp (hx ▸ subset_nhdsKer (mem_image_of_mem f hyK))
  have hxeq : x = f y := (hxfy.antisymm hfyx).eq
  refine ⟨y, Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
  · have hfz : f z ∈ nhdsKer ({x} : Set X) :=
      hx ▸ subset_nhdsKer (mem_image_of_mem f hz)
    rw [hxeq, mem_nhdsKer_singleton] at hfz
    exact mem_nhdsKer_singleton.mpr (hf.isInducing.specializes_iff.mp hfz)
  · exact hK.stableUnderGeneralization (mem_nhdsKer_singleton.mp hz) hyK

/-- Every closed subspace of a co-sober space is co-sober. -/
theorem CoSoberSpace.isClosed_subtype [CoSoberSpace X] {F : Set X} (hF : IsClosed F) :
    CoSoberSpace F :=
  hF.isClosedEmbedding_subtypeVal.coSoberSpace

/-- Every Hausdorff ($T_2$) space is co-sober. -/
theorem CoSoberSpace.of_t2Space [T2Space X] : CoSoberSpace X := by
  refine coSoberSpace_iff_forall_isKIrreducible_eq_singleton.mpr fun K hK ↦ ?_
  obtain ⟨x, hx⟩ := hK.nonempty
  refine ⟨x, Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr ?_) (singleton_subset_iff.mpr hx)⟩
  by_contra hyx
  obtain ⟨U, V, hU, hV, hyU, hxV, hdisj⟩ := t2_separation hyx
  have h₁ : IsCompactSaturated (K ∩ Uᶜ) :=
    isCompactSaturated_iff_isCompact.mpr (hK.isCompact.inter_right hU.isClosed_compl)
  have h₂ : IsCompactSaturated (K ∩ Vᶜ) :=
    isCompactSaturated_iff_isCompact.mpr (hK.isCompact.inter_right hV.isClosed_compl)
  have hunion : K = (K ∩ Uᶜ) ∪ (K ∩ Vᶜ) := by
    rw [← inter_union_distrib_left, ← compl_inter, hdisj.inter_eq, compl_empty, inter_univ]
  rcases hK.eq_or_eq h₁ h₂ hunion with heq₁ | heq₂
  · exact (heq₁ ▸ hy).2 hyU
  · exact (heq₂ ▸ hx).2 hxV

/-- Canonical instance: every Hausdorff ($T_2$) space is co-sober. -/
instance (priority := 100) instCoSoberSpaceOfT2Space [T2Space X] : CoSoberSpace X :=
  CoSoberSpace.of_t2Space

/-- Every finite $T_0$ space is co-sober. -/
theorem CoSoberSpace.of_finite [Finite X] [T0Space X] : CoSoberSpace X := by
  classical
  refine ⟨fun K hK ↦ ?_⟩
  have hKfin : K.Finite := toFinite K
  suffices ∀ (T : Finset X), T.Nonempty → K = (⋃ x ∈ T, nhdsKer ({x} : Set X)) →
      ∃ x ∈ T, K = nhdsKer ({x} : Set X) by
    have hKeq : K = ⋃ x ∈ hKfin.toFinset, nhdsKer ({x} : Set X) := by
      refine Subset.antisymm (fun x hx ↦ mem_biUnion (hKfin.mem_toFinset.mpr hx)
        (subset_nhdsKer (mem_singleton x))) (iUnion₂_subset fun x hx ↦ ?_)
      exact PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_singleton_subset
        hK.stableUnderGeneralization (hKfin.mem_toFinset.mp hx)
    obtain ⟨x, _, hx⟩ := this hKfin.toFinset (hKfin.toFinset_nonempty.mpr hK.nonempty) hKeq
    exact ⟨x, hx⟩
  intro T
  induction T using Finset.induction_on with
  | empty => intro hne; exact False.elim (Finset.not_nonempty_empty hne)
  | insert a s _ ih =>
    intro _ hKeq
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, Finset.mem_insert_self a ∅, by simpa using hKeq⟩
    · let K₂ : Set X := ⋃ x ∈ s, nhdsKer ({x} : Set X)
      have hK₂ : IsCompactSaturated K₂ :=
        ⟨(toFinite K₂).isCompact, fun y z hyz hz ↦ by
          obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.mp hz
          exact mem_biUnion hxs
            ((isCompactSaturated_nhdsKer_singleton x).stableUnderGeneralization hyz hzx)⟩
      have hsplit : K = nhdsKer ({a} : Set X) ∪ K₂ := by
        simpa [K₂, Finset.set_biUnion_insert] using hKeq
      rcases hK.eq_or_eq (isCompactSaturated_nhdsKer_singleton a) hK₂ hsplit with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨x, hxs, hx⟩ := ih hsne hs
        exact ⟨x, Finset.mem_insert_of_mem hxs, hx⟩

/-- Canonical instance: every finite $T_0$ space is co-sober. -/
instance (priority := 100) instCoSoberSpaceOfFinite [Finite X] [T0Space X] : CoSoberSpace X :=
  CoSoberSpace.of_finite

/-- The object property on `T0TopCat.{u}` cutting out the co-sober spaces. -/
@[expose]
def coSoberProperty : ObjectProperty T0TopCat.{u} := fun X ↦ CoSoberSpace X.obj

/-- Explicit formula for `TopologicalSpace.coSoberProperty`. -/
theorem coSoberProperty_def (X : T0TopCat.{u}) : coSoberProperty X = CoSoberSpace X.obj := rfl

/-- Membership characterization for `TopologicalSpace.coSoberProperty`. -/
@[simp, grind =]
theorem coSoberProperty_apply (X : T0TopCat.{u}) : coSoberProperty X ↔ CoSoberSpace X.obj :=
  Iff.rfl

/-- The full subcategory $\mathbf{CoSob}$ of `T0TopCat.{u}` consisting of co-sober spaces. -/
abbrev CoSobTopCat := (coSoberProperty.{u}).FullSubcategory

/-- Every object of `CoSobTopCat.{u}` carries its canonical `CoSoberSpace` instance. -/
instance instCoSoberSpaceCoSobTopCatObj (X : CoSobTopCat.{u}) : CoSoberSpace X.obj.obj :=
  X.property

/-- Every object of `CoSobTopCat.{u}` carries its canonical `T0Space` instance. -/
instance instT0SpaceCoSobTopCatObj (X : CoSobTopCat.{u}) : T0Space X.obj.obj := X.obj.property

/-- The property of being co-sober is closed under isomorphisms in `T0TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCoSoberProperty :
    (coSoberProperty.{u}).IsClosedUnderIsomorphisms where
  of_iso {X _} e hX :=
    have : CoSoberSpace (t0Property.ι.obj X) := hX
    (TopCat.homeoOfIso (t0Property.ι.mapIso e)).coSoberSpace

end CoSober

/-! ### 3. $\mathrm{KC}$-Spaces, $\mathrm{US}$-Spaces, Anti-Hausdorff Spaces, and Hierarchies -/

section SeparationClasses

/-- A topological space $X$ is a *$\mathrm{KC}$-space* if every compact subset of $X$ is closed. -/
class KCSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every compact subset of $X$ is closed. -/
  isClosed_of_isCompact : ∀ ⦃K : Set X⦄, IsCompact K → IsClosed K

/-- Unfolding characterization of `TopologicalSpace.KCSpace`. -/
@[simp, grind =]
theorem kcSpace_iff (X : Type*) [TopologicalSpace X] :
    KCSpace X ↔ ∀ ⦃K : Set X⦄, IsCompact K → IsClosed K :=
  ⟨fun h ↦ h.isClosed_of_isCompact, fun h ↦ ⟨h⟩⟩

/-- A topological space $X$ is a *$\mathrm{US}$-space* if every convergent sequence in $X$ has a
unique limit. -/
class USSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Sequential limits in $X$ are unique. -/
  eq_of_tendsto : ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄,
    Tendsto u atTop (𝓝 x) → Tendsto u atTop (𝓝 y) → x = y

/-- Unfolding characterization of `TopologicalSpace.USSpace`. -/
@[simp, grind =]
theorem usSpace_iff (X : Type*) [TopologicalSpace X] :
    USSpace X ↔ ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄,
      Tendsto u atTop (𝓝 x) → Tendsto u atTop (𝓝 y) → x = y :=
  ⟨fun h ↦ h.eq_of_tendsto, fun h ↦ ⟨h⟩⟩

/-- A topological space $X$ is *anti-Hausdorff* if every pair of nonempty open subsets of $X$
has nonempty intersection. -/
class AntiHausdorffSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Any two nonempty open subsets intersect. -/
  inter_nonempty : ∀ ⦃U V : Set X⦄, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    (U ∩ V).Nonempty

/-- Unfolding characterization of `TopologicalSpace.AntiHausdorffSpace`. -/
@[simp, grind =]
theorem antiHausdorffSpace_iff (X : Type*) [TopologicalSpace X] :
    AntiHausdorffSpace X ↔
      ∀ ⦃U V : Set X⦄, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty → (U ∩ V).Nonempty :=
  ⟨fun h ↦ h.inter_nonempty, fun h ↦ ⟨h⟩⟩

/-- Being anti-Hausdorff is equivalent to `PreirreducibleSpace`. -/
theorem antiHausdorffSpace_iff_preirreducibleSpace (X : Type*) [TopologicalSpace X] :
    AntiHausdorffSpace X ↔ PreirreducibleSpace X :=
  ⟨fun h ↦ PreirreducibleSpace.of_forall_nonempty_inter h.inter_nonempty,
    fun _ ↦ ⟨fun _ _ hU hV hUne hVne ↦ nonempty_preirreducible_inter hU hV hUne hVne⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- Every anti-Hausdorff space is preirreducible. -/
theorem AntiHausdorffSpace.preirreducibleSpace [AntiHausdorffSpace X] : PreirreducibleSpace X :=
  (antiHausdorffSpace_iff_preirreducibleSpace X).mp ‹_›

/-- Every nonempty anti-Hausdorff space is an `IrreducibleSpace`. -/
theorem AntiHausdorffSpace.irreducibleSpace [AntiHausdorffSpace X] [Nonempty X] :
    IrreducibleSpace X :=
  { __ := AntiHausdorffSpace.preirreducibleSpace
    toNonempty := ‹_› }

/-- **Wilansky hierarchy ($T_2 \implies \mathrm{KC}$)**: every Hausdorff space is a
$\mathrm{KC}$-space. -/
instance (priority := 100) instKCSpaceOfT2Space [T2Space X] : KCSpace X where
  isClosed_of_isCompact _ hK := hK.isClosed

private lemma isCompact_insert_range_of_tendsto {u : ℕ → X} {x : X}
    (hx : Tendsto u atTop (𝓝 x)) : IsCompact (insert x (range u)) := by
  refine isCompact_of_finite_subcover fun U hUopen hcov ↦ ?_
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov (mem_insert x _))
  have hev : ∀ᶠ n in atTop, u n ∈ U i₀ := hx ((hUopen i₀).mem_nhds hi₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  classical
  have hfin : (u '' Iio N).Finite := (finite_Iio N).image u
  obtain ⟨t, ht⟩ := hfin.isCompact.elim_finite_subcover U hUopen fun y hy ↦ by
    obtain ⟨n, _, rfl⟩ := hy
    exact hcov (mem_insert_of_mem _ ⟨n, rfl⟩)
  refine ⟨insert i₀ t, fun y hy ↦ ?_⟩
  rcases mem_insert_iff.mp hy with rfl | ⟨n, rfl⟩
  · exact mem_biUnion (Finset.mem_insert_self i₀ t) hi₀
  · by_cases hn : N ≤ n
    · exact mem_biUnion (Finset.mem_insert_self i₀ t) (hN n hn)
    · exact (biUnion_mono (Finset.subset_insert i₀ t) fun _ _ ↦ Subset.rfl)
        (ht ⟨n, Nat.lt_of_not_ge hn, rfl⟩)

/-- **Wilansky hierarchy ($\mathrm{KC} \implies \mathrm{US}$)**: every $\mathrm{KC}$-space is a
$\mathrm{US}$-space. -/
instance (priority := 100) instUSSpaceOfKCSpace [KCSpace X] : USSpace X where
  eq_of_tendsto u x y hx hy := by
    by_cases hev : ∀ᶠ n in atTop, u n = y
    · have hcl : IsClosed ({y} : Set X) := KCSpace.isClosed_of_isCompact isCompact_singleton
      exact mem_singleton_iff.mp (hcl.mem_of_tendsto hx hev)
    · obtain ⟨φ, hφ, hne⟩ := extraction_of_frequently_atTop (not_eventually.mp hev)
      let v : ℕ → X := u ∘ φ
      have hvx : Tendsto v atTop (𝓝 x) := hx.comp hφ.tendsto_atTop
      have hvy : Tendsto v atTop (𝓝 y) := hy.comp hφ.tendsto_atTop
      have hKcl : IsClosed (insert x (range v)) :=
        KCSpace.isClosed_of_isCompact (isCompact_insert_range_of_tendsto hvx)
      have hyK : y ∈ insert x (range v) :=
        hKcl.mem_of_tendsto hvy (Eventually.of_forall fun k ↦ mem_insert_of_mem _ ⟨k, rfl⟩)
      rcases mem_insert_iff.mp hyK with rfl | ⟨k, hk⟩
      · rfl
      · exact False.elim (hne k hk)

/-- **Wilansky hierarchy ($\mathrm{US} \implies T_1$)**: every $\mathrm{US}$-space is $T_1$. -/
instance (priority := 100) instT1SpaceOfUSSpace [USSpace X] : T1Space X where
  t1 x := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have hsp : 𝓝 x ≤ 𝓝 y := specializes_iff_nhds.mp (specializes_iff_mem_closure.mpr hy)
    have h1 : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
    have h2 : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 y) := tendsto_const_nhds.mono_right hsp
    exact mem_singleton_iff.mpr (USSpace.eq_of_tendsto h2 h1)

/-- **Wilansky theorem**: every first-countable $\mathrm{US}$-space is Hausdorff ($T_2$). -/
theorem USSpace.t2Space_of_firstCountableTopology [USSpace X] [FirstCountableTopology X] :
    T2Space X := by
  rw [t2Space_iff_disjoint_nhds]
  intro x y hxy
  rcases exists_antitone_basis (𝓝 x) with ⟨U, hUx⟩
  rcases exists_antitone_basis (𝓝 y) with ⟨V, hVy⟩
  by_contra hnot
  have hne : ∀ n : ℕ, (U n ∩ V n).Nonempty := fun n ↦
    not_disjoint_iff_nonempty_inter.mp fun hdisj ↦
      hnot (disjoint_of_disjoint_of_mem hdisj (hUx.mem n) (hVy.mem n))
  choose u huU huV using hne
  have hux : Tendsto u atTop (𝓝 x) := hUx.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
    eventually_atTop.mpr ⟨n, fun m hm ↦ hUx.antitone hm (huU m)⟩
  have huy : Tendsto u atTop (𝓝 y) := hVy.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
    eventually_atTop.mpr ⟨n, fun m hm ↦ hVy.antitone hm (huV m)⟩
  exact hxy (USSpace.eq_of_tendsto hux huy)

/-- **Künzi–van der Zypen Lemma**: every Fréchet–Urysohn $\mathrm{US}$-space is a
$\mathrm{KC}$-space. -/
theorem KCSpace.of_frechetUrysohnSpace_usSpace [FrechetUrysohnSpace X] [USSpace X] :
    KCSpace X where
  isClosed_of_isCompact K hK := by
    rw [← closure_subset_iff_isClosed]
    intro x hxcl
    by_contra hxK
    obtain ⟨u, huK, hux⟩ := mem_closure_iff_seq_limit.mp hxcl
    let S : Set X := range u
    have hSK : S ⊆ K := range_subset_iff.mpr huK
    have hSinf : S.Infinite := by
      intro hfin
      exact hxK (hSK (hfin.isClosed.mem_of_tendsto hux
        (Eventually.of_forall fun n ↦ ⟨n, rfl⟩)))
    have hacc : ∃ y ∈ K, y ∈ closure (S \ {y}) := by
      by_contra! hno
      have hcov : K ⊆ ⋃ y : X, (closure (S \ {y}))ᶜ := fun y hy ↦
        mem_iUnion.mpr ⟨y, hno y hy⟩
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : X ↦ (closure (S \ {y}))ᶜ)
        (fun _ ↦ isClosed_closure.isOpen_compl) hcov
      refine hSinf (t.finite_toSet.subset fun z hz ↦ ?_)
      obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp (ht (hSK hz))
      have hnot : z ∉ S \ {y} := fun h ↦ hzy (subset_closure h)
      have hzy_eq : z = y := by_contra fun hne ↦ hnot ⟨hz, hne⟩
      exact hzy_eq ▸ hyt
    obtain ⟨y, hyK, hycl⟩ := hacc
    obtain ⟨w, hwS, hwy⟩ := mem_closure_iff_seq_limit.mp hycl
    have hmem : ∀ k : ℕ, ∃ m : ℕ, u m = w k := fun k ↦ (hwS k).1
    choose m hm using hmem
    have hm_top : Tendsto m atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun N ↦ ?_
      let F : Set X := (u '' Iic N) \ {y}
      have hFcl : IsClosed F := (((finite_Iic N).image u).sdiff).isClosed
      have hyF : Fᶜ ∈ 𝓝 y := hFcl.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hwy hyF)
      refine ⟨M, fun k hk ↦ ?_⟩
      by_contra! hkN
      have hwk_ne : w k ≠ y := (hwS k).2
      have hwk_in : w k ∈ F := ⟨⟨m k, Nat.le_of_lt hkN, hm k⟩, hwk_ne⟩
      exact hM k hk hwk_in
    have hwx : Tendsto w atTop (𝓝 x) := by
      simpa only [Function.comp_def, hm] using hux.comp hm_top
    exact hxK (USSpace.eq_of_tendsto hwx hwy ▸ hyK)

end SeparationClasses

/-! ### 4. Compact $\mathrm{KC}$ Equivalences and the Diagonal Join Homeomorphism -/

section CompactKCAndDiagonal

variable {X : Type*} [TopologicalSpace X]

/-- In a compact $\mathrm{KC}$-space, a subset is compact if and only if it is closed. -/
theorem isCompact_iff_isClosed [CompactSpace X] [KCSpace X] {K : Set X} :
    IsCompact K ↔ IsClosed K :=
  ⟨fun h ↦ KCSpace.isClosed_of_isCompact h, fun h ↦ h.isCompact⟩

/-- In a compact $\mathrm{KC}$-space, a subset is $k$-irreducible if and only if it is nonempty,
closed, and irreducible (`K ∈ irreducibleCloseds X`). -/
theorem isKIrreducible_iff_mem_irreducibleCloseds [CompactSpace X] [KCSpace X] {K : Set X} :
    IsKIrreducible K ↔ K ∈ irreducibleCloseds X := by
  rw [mem_irreducibleCloseds_iff]
  refine ⟨fun hK ↦ ?_, fun ⟨hKcl, hKirr⟩ ↦ ?_⟩
  · refine ⟨KCSpace.isClosed_of_isCompact hK.isCompact, hK.nonempty,
      isPreirreducible_iff_isClosed_union_isClosed.mpr fun F₁ F₂ hF₁ hF₂ hsub ↦ ?_⟩
    have h₁ : IsCompactSaturated (K ∩ F₁) :=
      isCompactSaturated_iff_isCompact.mpr (hK.isCompact.inter_right hF₁)
    have h₂ : IsCompactSaturated (K ∩ F₂) :=
      isCompactSaturated_iff_isCompact.mpr (hK.isCompact.inter_right hF₂)
    have heq : K = (K ∩ F₁) ∪ (K ∩ F₂) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
    rcases hK.eq_or_eq h₁ h₂ heq with h₁' | h₂'
    · exact Or.inl (h₁' ▸ inter_subset_right)
    · exact Or.inr (h₂' ▸ inter_subset_right)
  · refine (isKIrreducible_iff_of_isCompactSaturated
      (isCompactSaturated_iff_isCompact.mpr hKcl.isCompact)).mpr ⟨hKirr.nonempty, ?_⟩
    intro K₁ K₂ hK₁ hK₂ heq
    have hcl₁ : IsClosed K₁ := KCSpace.isClosed_of_isCompact hK₁.isCompact
    have hcl₂ : IsClosed K₂ := KCSpace.isClosed_of_isCompact hK₂.isCompact
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hKirr.isPreirreducible K₁ K₂ hcl₁ hcl₂
        heq.subset with hsub₁ | hsub₂
    · exact Or.inl (Subset.antisymm hsub₁ (heq ▸ subset_union_left))
    · exact Or.inr (Subset.antisymm hsub₂ (heq ▸ subset_union_right))

/-- In a compact $\mathrm{KC}$-space, $\mathrm{K\text{-}Irr}(X) = \mathrm{Irr}_c(X)$. -/
theorem kIrreducibles_eq_irreducibleCloseds [CompactSpace X] [KCSpace X] :
    kIrreducibles X = irreducibleCloseds X :=
  Set.ext fun _ ↦ isKIrreducible_iff_mem_irreducibleCloseds

end CompactKCAndDiagonal

section DiagonalJoin

private lemma induced_diagonalJoin {X : Type*} (τ₁ τ₂ : TopologicalSpace X) :
    τ₁ ⊓ τ₂ =
      TopologicalSpace.induced (fun x : X ↦ (⟨(x, x), mem_diagonal x⟩ : Set.diagonal X))
        (@instTopologicalSpaceSubtype (X × X) (· ∈ Set.diagonal X)
          (@instTopologicalSpaceProd X X τ₁ τ₂)) := by
  change τ₁ ⊓ τ₂ =
    TopologicalSpace.induced (fun x : X ↦ (⟨(x, x), mem_diagonal x⟩ : Set.diagonal X))
      (TopologicalSpace.induced Subtype.val
        (TopologicalSpace.induced Prod.fst τ₁ ⊓ TopologicalSpace.induced Prod.snd τ₂))
  rw [induced_compose, induced_inf, induced_compose, induced_compose]
  exact (congrArg₂ (· ⊓ ·) (@induced_id X τ₁) (@induced_id X τ₂)).symm

/-- **Diagonal join homeomorphism**: for any two topologies `τ₁` and `τ₂` on a type `X`, the
diagonal map `x ↦ ⟨(x, x), rfl⟩` is a homeomorphism from `(X, τ₁ ⊓ τ₂)` (the join $\tau_1 \vee
\tau_2$ in the lattice of open-set families) onto the subspace `Set.diagonal X` of
`(X, τ₁) × (X, τ₂)`. -/
@[expose]
def diagonalJoinHomeomorph {X : Type*} (τ₁ τ₂ : TopologicalSpace X) :
    @Homeomorph X (Set.diagonal X) (τ₁ ⊓ τ₂)
      (@instTopologicalSpaceSubtype (X × X) (· ∈ Set.diagonal X)
        (@instTopologicalSpaceProd X X τ₁ τ₂)) :=
  @Homeomorph.mk X (Set.diagonal X) (τ₁ ⊓ τ₂)
    (@instTopologicalSpaceSubtype (X × X) (· ∈ Set.diagonal X)
      (@instTopologicalSpaceProd X X τ₁ τ₂))
    { toFun := fun x ↦ ⟨(x, x), mem_diagonal x⟩
      invFun := fun p ↦ p.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl (mem_diagonal_iff.mp h)) }
    (by
      exact continuous_iff_le_induced (t₁ := τ₁ ⊓ τ₂)
        (t₂ := @instTopologicalSpaceSubtype (X × X) (· ∈ Set.diagonal X)
          (@instTopologicalSpaceProd X X τ₁ τ₂)).mpr (induced_diagonalJoin τ₁ τ₂).le)
    (continuous_iff_le_induced
      (t₁ := @instTopologicalSpaceSubtype (X × X) (· ∈ Set.diagonal X)
        (@instTopologicalSpaceProd X X τ₁ τ₂))
      (t₂ := τ₁ ⊓ τ₂).mpr <| by
      rw [induced_diagonalJoin τ₁ τ₂, induced_compose]
      have hcomp : ((fun x : X ↦ (⟨(x, x), mem_diagonal x⟩ : Set.diagonal X)) ∘
          fun p : Set.diagonal X ↦ p.val.1) = id :=
        funext fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl (mem_diagonal_iff.mp h))
      rw [hcomp, @induced_id (Set.diagonal X)
        (@instTopologicalSpaceSubtype (X × X) (· ∈ Set.diagonal X)
          (@instTopologicalSpaceProd X X τ₁ τ₂))])

/-- Evaluation of `TopologicalSpace.diagonalJoinHomeomorph` on `x : X`. -/
@[simp]
theorem diagonalJoinHomeomorph_apply {X : Type*} (τ₁ τ₂ : TopologicalSpace X) (x : X) :
    diagonalJoinHomeomorph τ₁ τ₂ x = ⟨(x, x), mem_diagonal x⟩ :=
  rfl

/-- Evaluation of `(TopologicalSpace.diagonalJoinHomeomorph τ₁ τ₂).symm` on a point of
`Set.diagonal X`. -/
@[simp]
theorem diagonalJoinHomeomorph_symm_apply {X : Type*} (τ₁ τ₂ : TopologicalSpace X)
    (p : Set.diagonal X) :
    (@Homeomorph.symm X (Set.diagonal X) (τ₁ ⊓ τ₂)
      (@instTopologicalSpaceSubtype (X × X) (· ∈ Set.diagonal X)
        (@instTopologicalSpaceProd X X τ₁ τ₂)) (diagonalJoinHomeomorph τ₁ τ₂)) p = p.val.1 :=
  rfl

end DiagonalJoin

/-! ### 5. Separating `[Nontrivial]` Benchmark Witnesses on `ℝ` and `CofiniteTopology ℕ` -/

section BenchmarkWitnesses

/-- Positive `[Nontrivial]` witness: `ℝ` with the Euclidean topology is a $\mathrm{KC}$-space. -/
theorem kcSpace_real : KCSpace ℝ := inferInstance

/-- Positive `[Nontrivial]` witness: `ℝ` with the Euclidean topology is a $\mathrm{US}$-space. -/
theorem usSpace_real : USSpace ℝ := inferInstance

/-- Positive `[Nontrivial]` witness: `ℝ` with the Euclidean topology is co-sober. -/
theorem coSoberSpace_real : CoSoberSpace ℝ := inferInstance

/-- Negative `[Nontrivial]` witness: `ℝ` with the Euclidean topology is not anti-Hausdorff. -/
theorem not_antiHausdorffSpace_real : ¬ AntiHausdorffSpace ℝ := by
  intro h
  obtain ⟨x, hxlt, hxgt⟩ := h.inter_nonempty (U := Iio (0 : ℝ)) (V := Ioi (0 : ℝ))
    isOpen_Iio isOpen_Ioi ⟨(-1 : ℝ), by norm_num⟩ ⟨(1 : ℝ), by norm_num⟩
  exact lt_asymm hxlt hxgt

/-- Positive `[Nontrivial]` witness: the unit interval `Set.Icc (0 : ℝ) 1` belongs to
`TopologicalSpace.nonemptyCompactSaturateds ℝ`. -/
theorem mem_nonemptyCompactSaturateds_Icc_real :
    Set.Icc (0 : ℝ) 1 ∈ nonemptyCompactSaturateds ℝ :=
  ⟨⟨0, by norm_num⟩, isCompactSaturated_Icc_real⟩

/-- Negative `[Nontrivial]` witness: the compact saturated interval `Set.Icc (0 : ℝ) 1` is not
$k$-irreducible in `ℝ`. -/
theorem not_isKIrreducible_Icc_real : ¬ IsKIrreducible (Set.Icc (0 : ℝ) 1) := by
  intro h
  have hK₁ : Set.Icc (0 : ℝ) (1 / 2) ∈ nonemptyCompactSaturateds ℝ :=
    ⟨⟨0, by norm_num⟩, isCompactSaturated_iff_isCompact.mpr isCompact_Icc⟩
  have hK₂ : Set.Icc (1 / 2 : ℝ) 1 ∈ nonemptyCompactSaturateds ℝ :=
    ⟨⟨1, by norm_num⟩, isCompactSaturated_iff_isCompact.mpr isCompact_Icc⟩
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)).symm
  rcases h.2 hK₁ hK₂ hunion with heq₁ | heq₂
  · have hmem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := heq₁ ▸ (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
    have hle : (1 : ℝ) ≤ 1 / 2 := hmem.2
    norm_num at hle
  · have hmem : (0 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := heq₂ ▸ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    have hle : (1 / 2 : ℝ) ≤ 0 := hmem.1
    norm_num at hle

/-- Positive `[Nontrivial]` witness: `CofiniteTopology ℕ` is compact. -/
theorem compactSpace_cofinite_nat : CompactSpace (CofiniteTopology ℕ) := inferInstance

/-- Positive `[Nontrivial]` witness: `CofiniteTopology ℕ` is $T_1$. -/
theorem t1Space_cofinite_nat : T1Space (CofiniteTopology ℕ) := inferInstance

/-- Positive `[Nontrivial]` witness: `CofiniteTopology ℕ` is Fréchet–Urysohn. -/
theorem frechetUrysohnSpace_cofinite_nat : FrechetUrysohnSpace (CofiniteTopology ℕ) := by
  refine ⟨fun s x hxcl ↦ ?_⟩
  by_cases hxs : x ∈ s
  · exact subset_seqClosure hxs
  · have hs_inf : s.Infinite := by
      intro hfin
      have hs_cl : IsClosed s := CofiniteTopology.isClosed_iff.mpr (Or.inr hfin)
      exact hxs (hs_cl.closure_eq ▸ hxcl)
    let f : ℕ ↪ s := hs_inf.natEmbedding
    refine ⟨fun n ↦ (f n).val, fun n ↦ (f n).property, ?_⟩
    rw [CofiniteTopology.nhds_eq, ← Nat.cofinite_eq_atTop]
    have hinj : Injective (fun n : ℕ ↦ (f n).val) := Subtype.val_injective.comp f.injective
    exact hinj.tendsto_cofinite.mono_right le_sup_right

/-- Positive `[Nontrivial]` witness: `CofiniteTopology ℕ` is anti-Hausdorff. -/
theorem antiHausdorffSpace_cofinite_nat : AntiHausdorffSpace (CofiniteTopology ℕ) := by
  have : Infinite (CofiniteTopology ℕ) :=
    (Equiv.infinite_iff CofiniteTopology.of.symm).mpr inferInstance
  exact (antiHausdorffSpace_iff_preirreducibleSpace _).mpr inferInstance

/-- Positive `[Nontrivial]` witness: `CofiniteTopology ℕ` is co-sober. -/
theorem coSoberSpace_cofinite_nat : CoSoberSpace (CofiniteTopology ℕ) := by
  refine coSoberSpace_iff_forall_isKIrreducible_eq_singleton.mpr fun K hK ↦ ?_
  obtain ⟨a, ha⟩ := hK.nonempty
  refine ⟨a, Subset.antisymm (fun b hb ↦ mem_singleton_iff.mpr ?_) (singleton_subset_iff.mpr ha)⟩
  by_contra hba
  have h₁ : ({a} : Set (CofiniteTopology ℕ)) ∈ nonemptyCompactSaturateds (CofiniteTopology ℕ) :=
    singleton_mem_nonemptyCompactSaturateds a
  have h₂ : K \ {a} ∈ nonemptyCompactSaturateds (CofiniteTopology ℕ) :=
    mem_nonemptyCompactSaturateds_iff_isCompact.mpr ⟨⟨b, hb, hba⟩, NoetherianSpace.isCompact _⟩
  have hunion : K = {a} ∪ (K \ {a}) := (union_sdiff_cancel (singleton_subset_iff.mpr ha)).symm
  rcases hK.2 h₁ h₂ hunion with heq₁ | heq₂
  · exact hba (mem_singleton_iff.mp (heq₁ ▸ hb))
  · exact (heq₂ ▸ ha).2 (mem_singleton a)

/-- Negative `[Nontrivial]` witness: `CofiniteTopology ℕ` is not a $\mathrm{US}$-space. -/
theorem not_usSpace_cofinite_nat : ¬ USSpace (CofiniteTopology ℕ) := by
  intro hUS
  let u : ℕ → CofiniteTopology ℕ := fun n ↦ CofiniteTopology.of n
  have hu : ∀ x : CofiniteTopology ℕ, Tendsto u atTop (𝓝 x) := fun x ↦ by
    rw [CofiniteTopology.nhds_eq, ← Nat.cofinite_eq_atTop]
    exact CofiniteTopology.of.injective.tendsto_cofinite.mono_right le_sup_right
  have heq := hUS.eq_of_tendsto (hu (CofiniteTopology.of 0)) (hu (CofiniteTopology.of 1))
  exact zero_ne_one (CofiniteTopology.of.injective heq)

/-- Negative `[Nontrivial]` witness: `CofiniteTopology ℕ` is not a $\mathrm{KC}$-space. -/
theorem not_kcSpace_cofinite_nat : ¬ KCSpace (CofiniteTopology ℕ) :=
  fun hKC ↦ not_usSpace_cofinite_nat (@instUSSpaceOfKCSpace _ _ hKC)

end BenchmarkWitnesses

end TopologicalSpace
